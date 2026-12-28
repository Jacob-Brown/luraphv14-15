//! Minimal local reimplementation of the `spin` crate (subset used by ring 0.16).
#![no_std]
use core::cell::UnsafeCell;
use core::sync::atomic::{AtomicU8, Ordering, spin_loop_hint};

const INCOMPLETE: u8 = 0;
const RUNNING: u8 = 1;
const COMPLETE: u8 = 2;

/// A synchronization primitive which can be used to initialize data exactly once.
pub struct Once<T> {
    state: AtomicU8,
    data: UnsafeCell<Option<T>>,
}

// SAFETY: Once is Sync if T is Sync.
unsafe impl<T: Sync> Sync for Once<T> {}
unsafe impl<T: Send> Send for Once<T> {}

impl<T> Once<T> {
    pub const fn new() -> Self {
        Once { state: AtomicU8::new(INCOMPLETE), data: UnsafeCell::new(None) }
    }

    pub fn call_once<F: FnOnce() -> T>(&self, f: F) -> &T {
        if self.state.load(Ordering::Acquire) == COMPLETE {
            return unsafe { (*self.data.get()).as_ref().unwrap() };
        }
        // Try to become the initializer.
        if self.state.compare_exchange(INCOMPLETE, RUNNING, Ordering::AcqRel, Ordering::Acquire).is_ok() {
            let val = f();
            unsafe { *self.data.get() = Some(val); }
            self.state.store(COMPLETE, Ordering::Release);
            return unsafe { (*self.data.get()).as_ref().unwrap() };
        }
        // Spin until complete.
        while self.state.load(Ordering::Acquire) != COMPLETE {
            spin_loop_hint();
        }
        unsafe { (*self.data.get()).as_ref().unwrap() }
    }

    pub fn try_call_once<F: FnOnce() -> T>(&self, f: F) -> Option<&T> {
        if self.state.load(Ordering::Acquire) == COMPLETE {
            return Some(unsafe { (*self.data.get()).as_ref().unwrap() });
        }
        if self.state.compare_exchange(INCOMPLETE, RUNNING, Ordering::AcqRel, Ordering::Acquire).is_ok() {
            let val = f();
            unsafe { *self.data.get() = Some(val); }
            self.state.store(COMPLETE, Ordering::Release);
            return Some(unsafe { (*self.data.get()).as_ref().unwrap() });
        }
        None
    }

    pub fn get(&self) -> Option<&T> {
        if self.state.load(Ordering::Acquire) == COMPLETE {
            Some(unsafe { (*self.data.get()).as_ref().unwrap() })
        } else { None }
    }
}

impl<T> Default for Once<T> {
    fn default() -> Self { Once::new() }
}

pub use once_impl::Once as _OnceAlias;
mod once_impl { pub use super::Once; }
