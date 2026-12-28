//! Handling sensitive data in a potentially safer way.
//!
//! Local compatible implementation of the `secrecy` 0.8 API (upstream
//! repository unreachable from this environment), covering the surface used
//! by serenity: [`Secret`], [`SecretString`], [`ExposeSecret`], and the
//! [`Zeroize`] re-export.

use std::fmt;

pub use zeroize::Zeroize;

/// A secret value, redacted in `Debug` output and zeroized on drop when the
/// inner type supports it.
pub struct Secret<T: Zeroize> {
    inner: T,
}

impl<T: Zeroize> Secret<T> {
    /// Create a new secret wrapper around `inner`.
    pub fn new(inner: T) -> Self {
        Secret { inner }
    }

    /// Consume the wrapper, returning the inner value without zeroizing it.
    pub fn into_inner(self) -> T {
        let this = std::mem::ManuallyDrop::new(self);
        // SAFETY: `this` won't be dropped (ManuallyDrop), so reading the
        // field out is sound.
        unsafe { std::ptr::read(&this.inner) }
    }
}

/// Trait for types that can expose their secret contents.
pub trait ExposeSecret {
    /// The type of the secret value.
    type Secret: ?Sized;

    /// Expose the secret value.
    fn expose_secret(&self) -> &Self::Secret;
}

impl<T: Zeroize> ExposeSecret for Secret<T> {
    type Secret = T;

    fn expose_secret(&self) -> &T {
        &self.inner
    }
}

impl<T: Clone + Zeroize> Clone for Secret<T> {
    fn clone(&self) -> Self {
        Secret::new(self.inner.clone())
    }
}

impl<T: PartialEq + Zeroize> PartialEq for Secret<T> {
    fn eq(&self, other: &Self) -> bool {
        self.inner == other.inner
    }
}

impl<T: Eq + Zeroize> Eq for Secret<T> {}

impl<T: Default + Zeroize> Default for Secret<T> {
    fn default() -> Self {
        Secret::new(T::default())
    }
}

impl<T: Zeroize> Zeroize for Secret<T> {
    fn zeroize(&mut self) {
        self.inner.zeroize();
    }
}

impl<T: Zeroize> Drop for Secret<T> {
    fn drop(&mut self) {
        self.inner.zeroize();
    }
}

impl<T: Zeroize> fmt::Debug for Secret<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Secret([REDACTED])")
    }
}

/// String secrets.
pub type SecretString = Secret<String>;

impl From<String> for SecretString {
    fn from(s: String) -> Self {
        Secret::new(s)
    }
}

impl From<&str> for SecretString {
    fn from(s: &str) -> Self {
        Secret::new(s.to_owned())
    }
}

impl From<&String> for SecretString {
    fn from(s: &String) -> Self {
        Secret::new(s.clone())
    }
}

#[cfg(feature = "serde")]
impl<T: serde::Serialize + Zeroize> serde::Serialize for Secret<T> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        self.inner.serialize(serializer)
    }
}

#[cfg(feature = "serde")]
impl<'de, T: serde::Deserialize<'de> + Zeroize> serde::Deserialize<'de> for Secret<T> {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        Ok(Secret::new(T::deserialize(deserializer)?))
    }
}
