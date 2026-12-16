//! Degeneracy operators, coded as bit sets exactly as in simplicial-sets.lisp.

#[inline(always)]
pub fn mask(n: u32) -> u32 {
    ((1u64 << n) - 1) as u32
}

/// DGOP*DGOP: the bits of `d2` are deposited in the zero bits of `d1`.
#[inline(always)]
pub fn mul(d1: u32, d2: u32) -> u32 {
    if d2 == 0 {
        return d1;
    }
    let (mut ones, mut r) = (d1, d2);
    while ones != 0 {
        let low = (ones & ones.wrapping_neg()) - 1; // the bits below this one
        r = (r & low) | ((r & !low) << 1);
        ones &= ones - 1;
    }
    r | d1
}

#[inline(always)]
pub fn remove_bit(n: u32, i: u32) -> u32 {
    let low = (1u32 << i) - 1;
    (n & low) | ((n >> 1) & !low)
}

/// DGOP/DGOP: remove from `d1` the positions of the bits of `d2`.
#[inline(always)]
pub fn div(mut d1: u32, mut d2: u32) -> u32 {
    while d2 != 0 {
        let i = 31 - d2.leading_zeros();
        d1 = remove_bit(d1, i);
        d2 ^= 1 << i;
    }
    d1
}

/// 1DLOP-DGOP: the i-th face of a degeneracy; `None` if the face is absorbed.
#[inline(always)]
pub fn face(i: u32, d: u32) -> (u32, Option<u32>) {
    if d >> i & 1 == 1 {
        return (remove_bit(d, i), None);
    }
    if i > 0 && d >> (i - 1) & 1 == 1 {
        return (remove_bit(d, i - 1), None);
    }
    (remove_bit(d, i), Some(i - (d & ((1u32 << i) - 1)).count_ones()))
}

/// EXTRACT-COMMON-DGOP
#[inline(always)]
pub fn common(d1: u32, d2: u32) -> (u32, u32, u32) {
    let d = d1 & d2;
    if d == 0 {
        (0, d1, d2)
    } else {
        (d, div(d1, d), div(d2, d))
    }
}

/// 1DGOP*DGOP
#[inline(always)]
pub fn mul1(i: u32, d: u32) -> u32 {
    let low = (1u32 << i) - 1;
    ((d & !low) << 1) | (1 << i) | (d & low)
}

/// SHUFFLE-SIGN: parity of the pairs (one, zero below it).
#[inline(always)]
pub fn shuffle_sign(d: u32) -> i32 {
    let (mut rest, mut n, mut inversions) = (d, 0, 0);
    while rest != 0 {
        inversions += rest.trailing_zeros() - n;
        n += 1;
        rest &= rest - 1;
    }
    if inversions & 1 == 0 { 1 } else { -1 }
}

#[cfg(test)]
mod tests {
    use super::*;
    // Direct transcriptions of the Lisp definitions.
    fn mul_lisp(mut d1: u32, mut d2: u32) -> u32 {
        let (mut d, mut b) = (0, 0);
        loop {
            if d1 == 0 { return d ^ (d2 << b); }
            if d2 == 0 { return d ^ (d1 << b); }
            if d1 & 1 == 0 {
                if d2 & 1 == 1 { d += 1 << b; }
                d2 >>= 1;
            } else {
                d += 1 << b;
            }
            d1 >>= 1;
            b += 1;
        }
    }
    fn sign_lisp(d: u32) -> i32 {
        let mut p = 32 - d.leading_zeros() as i32 - 2;
        let (mut r, mut f) = (1, -1);
        while p >= 0 {
            if d >> p & 1 == 1 { f = -f } else { r *= f }
            p -= 1;
        }
        r
    }
    #[test]
    fn against_lisp_definitions() {
        for a in 0..256u32 {
            assert_eq!(shuffle_sign(a), sign_lisp(a));
            for b in 0..256u32 {
                assert_eq!(mul(a, b), mul_lisp(a, b));
                assert_eq!(div(mul(a, b), a), b);
            }
        }
    }
}
