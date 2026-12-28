//! Valid UTF-8 decoding with incremental (streaming) support, following the
//! WHATWG Encoding Standard's UTF-8 decoder.
//!
//! Local compatible implementation of the `utf-8` crate API (upstream
//! repository unreachable from this environment), covering the surface used
//! by tungstenite: [`decode`], [`DecodeError`], and [`Incomplete`].

/// Details of an invalid UTF-8 subsequence.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Error {
    /// Length (in bytes) of the invalidly-encoded subsequence.
    pub error_len: u8,
}

/// Error returned by [`decode`] when the input is not valid UTF-8.
#[derive(Debug)]
pub enum DecodeError<'a> {
    /// The input ends in the middle of a scalar value; the valid prefix is
    /// everything before the incomplete sequence, and `incomplete_suffix`
    /// can be continued with more bytes via [`Incomplete::try_complete`].
    Incomplete {
        /// The longest valid UTF-8 prefix.
        valid_prefix: &'a str,
        /// The incomplete trailing byte sequence.
        incomplete_suffix: Incomplete,
    },
    /// The input contains an invalid byte sequence.
    Invalid {
        /// The longest valid UTF-8 prefix.
        valid_prefix: &'a str,
        /// Details about the invalid subsequence.
        error: Error,
        /// An incomplete sequence that was being completed when the error
        /// occurred (only set when continuing an `Incomplete`), if any.
        incomplete_suffix: Option<Incomplete>,
    },
}

/// A trailing byte sequence that was cut short; feed more bytes with
/// [`Incomplete::try_complete`].
#[derive(Debug, Clone, Copy)]
pub struct Incomplete {
    /// Number of bytes currently buffered.
    pub buffer_len: u8,
    buffer: [u8; 4],
    codepoint_low: u8,
    codepoint_high: u8,
    codepoint: u32,
    bytes_need: u8,
    bytes_seen: u8,
}

#[derive(Clone, Copy)]
struct Decoder {
    codepoint: u32,
    bytes_need: u8,
    bytes_seen: u8,
    lower: u8,
    upper: u8,
}

impl Decoder {
    fn new() -> Self {
        Decoder {
            codepoint: 0,
            bytes_need: 0,
            bytes_seen: 0,
            lower: 0x80,
            upper: 0xBF,
        }
    }

    /// Feed one byte. `Ok(Some(()))` = scalar completed, `Ok(None)` = need
    /// more bytes, `Err(error_len)` = invalid subsequence.
    fn feed(&mut self, byte: u8) -> Result<Option<()>, u8> {
        if self.bytes_need == 0 {
            match byte {
                0x00..=0x7F => Ok(Some(())),
                0xC2..=0xDF => {
                    self.bytes_need = 1;
                    self.codepoint = (byte & 0x1F) as u32;
                    Ok(None)
                }
                0xE0..=0xEF => {
                    if byte == 0xE0 {
                        self.lower = 0xA0;
                    }
                    if byte == 0xED {
                        self.upper = 0x9F;
                    }
                    self.bytes_need = 2;
                    self.codepoint = (byte & 0x0F) as u32;
                    Ok(None)
                }
                0xF0..=0xF4 => {
                    if byte == 0xF0 {
                        self.lower = 0x90;
                    }
                    if byte == 0xF4 {
                        self.upper = 0x8F;
                    }
                    self.bytes_need = 3;
                    self.codepoint = (byte & 0x07) as u32;
                    Ok(None)
                }
                _ => Err(1),
            }
        } else if byte < self.lower || byte > self.upper {
            Err(1 + self.bytes_seen)
        } else {
            self.lower = 0x80;
            self.upper = 0xBF;
            self.codepoint = (self.codepoint << 6) | (byte & 0x3F) as u32;
            self.bytes_seen += 1;
            if self.bytes_seen == self.bytes_need {
                self.codepoint = 0;
                self.bytes_need = 0;
                self.bytes_seen = 0;
                Ok(Some(()))
            } else {
                Ok(None)
            }
        }
    }
}

impl Incomplete {
    /// Try to complete the buffered sequence with more input bytes.
    ///
    /// * `None` — still incomplete after consuming all of `input` (the bytes
    ///   have been absorbed into this `Incomplete`).
    /// * `Some((Ok(text), rest))` — the scalar completed; `text` is the
    ///   completed character and `rest` is the unconsumed remainder.
    /// * `Some((Err(e), rest))` — the completed sequence was invalid.
    pub fn try_complete<'a>(
        &mut self,
        input: &'a [u8],
    ) -> Option<(Result<&str, DecodeError<'a>>, &'a [u8])> {
        let mut dec = Decoder {
            codepoint: self.codepoint,
            bytes_need: self.bytes_need,
            bytes_seen: self.bytes_seen,
            lower: self.codepoint_low,
            upper: self.codepoint_high,
        };
        for (i, &byte) in input.iter().enumerate() {
            match dec.feed(byte) {
                Ok(Some(())) => {
                    let prev = self.buffer_len as usize;
                    self.buffer[prev] = byte;
                    self.buffer_len = (prev + 1) as u8;
                    let text = unsafe {
                        std::str::from_utf8_unchecked(&self.buffer[..self.buffer_len as usize])
                    };
                    return Some((Ok(text), &input[i + 1..]));
                }
                Ok(None) => {
                    let idx = self.buffer_len as usize;
                    self.buffer[idx] = byte;
                    self.buffer_len += 1;
                }
                Err(error_len) => {
                    return Some((
                        Err(DecodeError::Invalid {
                            valid_prefix: "",
                            error: Error { error_len },
                            incomplete_suffix: None,
                        }),
                        &input[i..],
                    ));
                }
            }
        }
        self.codepoint = dec.codepoint;
        self.bytes_need = dec.bytes_need;
        self.bytes_seen = dec.bytes_seen;
        self.codepoint_low = dec.lower;
        self.codepoint_high = dec.upper;
        None
    }
}

/// Decode all of `input` as UTF-8, distinguishing "ends mid-scalar"
/// ([`DecodeError::Incomplete`]) from genuinely invalid input
/// ([`DecodeError::Invalid`]).
pub fn decode(input: &[u8]) -> Result<&str, DecodeError<'_>> {
    let mut dec = Decoder::new();
    let mut seq_start = 0usize;
    for (i, &byte) in input.iter().enumerate() {
        if dec.bytes_need == 0 {
            seq_start = i;
        }
        match dec.feed(byte) {
            Ok(_) => {}
            Err(error_len) => {
                return Err(DecodeError::Invalid {
                    valid_prefix: unsafe { std::str::from_utf8_unchecked(&input[..seq_start]) },
                    error: Error { error_len },
                    incomplete_suffix: None,
                });
            }
        }
    }
    if dec.bytes_need == 0 {
        Ok(unsafe { std::str::from_utf8_unchecked(input) })
    } else {
        let tail = &input[seq_start..];
        let mut buffer = [0u8; 4];
        buffer[..tail.len()].copy_from_slice(tail);
        Err(DecodeError::Incomplete {
            valid_prefix: unsafe { std::str::from_utf8_unchecked(&input[..seq_start]) },
            incomplete_suffix: Incomplete {
                buffer_len: tail.len() as u8,
                buffer,
                codepoint_low: dec.lower,
                codepoint_high: dec.upper,
                codepoint: dec.codepoint,
                bytes_need: dec.bytes_need,
                bytes_seen: dec.bytes_seen,
            },
        })
    }
}
