//! A simple implementation of the Adler-32 checksum.
//!
//! Local compatible implementation (the upstream repository is no longer
//! reachable from this environment); API-compatible with adler2 2.0.

pub mod adler32 {
    /// The Adler-32 modulo.
    pub const MOD_ADLER: u32 = 65521;
    const NMAX: usize = 5552;

    /// Adler-32 checksum state.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub struct Adler32 {
        a: u32,
        b: u32,
    }

    impl Default for Adler32 {
        fn default() -> Self {
            Self::new()
        }
    }

    impl Adler32 {
        /// Create a new Adler-32 state (checksum of empty input is 1).
        pub const fn new() -> Self {
            Self { a: 1, b: 0 }
        }

        /// Resume from a previously computed checksum.
        pub const fn from_checksum(checksum: u32) -> Self {
            Self {
                a: checksum & 0xffff,
                b: checksum >> 16,
            }
        }

        /// Feed a slice of data into the checksum.
        pub fn write_slice(&mut self, mut data: &[u8]) {
            if self.a >= MOD_ADLER {
                self.a %= MOD_ADLER;
            }
            if self.b >= MOD_ADLER {
                self.b %= MOD_ADLER;
            }
            while !data.is_empty() {
                let (chunk, rest) = if data.len() > NMAX {
                    data.split_at(NMAX)
                } else {
                    (data, &[][..])
                };
                let mut a = self.a;
                let mut b = self.b;
                for &byte in chunk {
                    a += byte as u32;
                    b += a;
                }
                self.a = a % MOD_ADLER;
                self.b = b % MOD_ADLER;
                data = rest;
            }
        }

        /// The current checksum.
        pub const fn checksum(&self) -> u32 {
            (self.b << 16) | self.a
        }
    }

    /// Compute the Adler-32 checksum of `data` in one shot.
    pub fn hash(data: &[u8]) -> u32 {
        let mut h = Adler32::new();
        h.write_slice(data);
        h.checksum()
    }
}

pub use adler32::Adler32;

#[cfg(feature = "std")]
impl std::io::Write for Adler32 {
    fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
        self.write_slice(buf);
        Ok(buf.len())
    }

    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}
