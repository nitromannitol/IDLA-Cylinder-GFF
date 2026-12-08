module

public import IdlaCyl.Support.Cycle.FourierOrthogonality

@[expose] public section

/-! # Mixed sine and cosine orthogonality on a cycle -/

namespace IdlaCyl.CycleSpectrum

open scoped BigOperators Fin.CommRing

/-- Every normalized sine sum over a cycle is zero. -/
theorem normalized_sine_sum (N : ℕ) [NeZero N] (j : Fin N) :
    (N : ℝ)⁻¹ * ∑ x : Fin N, Real.sin (2 * Real.pi * j.val * x.val / N) = 0 := by
  classical
  have hchar (x : Fin N) : character N (j * x) =
      Complex.exp ((2 * Real.pi * j.val * x.val / N : ℝ) * Complex.I) := by
    have hm : x.val • j = j * x := by
      rw [nsmul_eq_mul]
      have hx : (x.val : Fin N) = x := by
        apply Fin.ext
        simp only [Fin.val_natCast, Nat.mod_eq_of_lt x.isLt]
      rw [hx, mul_comm]
    rw [← hm, AddChar.map_nsmul_eq_pow, character_exp, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h := congrArg Complex.im (normalized_character_sum N j)
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, Complex.im_sum] at h
  simp_rw [hchar, Complex.exp_ofReal_mul_I_im] at h
  split_ifs at h <;> simpa using h

/-- Positive sine and cosine modes below the Nyquist frequency are orthogonal. -/
theorem normalized_sine_cosine_inner (N j k : ℕ) [NeZero N]
    (hj : 0 < j) (hk : 0 < k) (hjN : 2 * j < N) (hkN : 2 * k < N) :
    (N : ℝ)⁻¹ * ∑ x : Fin N,
      (Real.sqrt 2 * Real.sin (2 * Real.pi * j * x.val / N)) *
        (Real.sqrt 2 * Real.cos (2 * Real.pi * k * x.val / N)) = 0 := by
  classical
  have hjlt : j < N := lt_trans (by omega : j < 2 * j) hjN
  have hklt : k < N := lt_trans (by omega : k < 2 * k) hkN
  have hmean (m : ℕ) (hm : m < N) :
      (N : ℝ)⁻¹ * ∑ x : Fin N, Real.sin (2 * Real.pi * m * x.val / N) = 0 := by
    simpa only [Fin.val_mk] using normalized_sine_sum N ⟨m, hm⟩
  have hsum : (N : ℝ)⁻¹ * ∑ x : Fin N,
      Real.sin (2 * Real.pi * (j + k : ℕ) * x.val / N) = 0 :=
    hmean (j + k) (by omega)
  have hdiff : (N : ℝ)⁻¹ * ∑ x : Fin N,
      Real.sin (2 * Real.pi * j * x.val / N - 2 * Real.pi * k * x.val / N) = 0 := by
    by_cases h : k ≤ j
    · have heq (x : Fin N) :
          2 * Real.pi * j * x.val / N - 2 * Real.pi * k * x.val / N =
            2 * Real.pi * (j - k : ℕ) * x.val / N := by
        rw [Nat.cast_sub h]
        ring
      simp_rw [heq]
      exact hmean (j - k) (lt_of_le_of_lt (Nat.sub_le j k) hjlt)
    · have h' : j ≤ k := by omega
      have heq (x : Fin N) :
          2 * Real.pi * j * x.val / N - 2 * Real.pi * k * x.val / N =
            -(2 * Real.pi * (k - j : ℕ) * x.val / N) := by
        rw [Nat.cast_sub h']
        ring
      simp_rw [heq, Real.sin_neg, Finset.sum_neg_distrib, mul_neg, hmean (k - j) (lt_of_le_of_lt (Nat.sub_le k j) hklt), neg_zero]
  have hpoint (x : Fin N) :
      (Real.sqrt 2 * Real.sin (2 * Real.pi * j * x.val / N)) *
          (Real.sqrt 2 * Real.cos (2 * Real.pi * k * x.val / N)) =
        Real.sin (2 * Real.pi * (j + k : ℕ) * x.val / N) +
          Real.sin (2 * Real.pi * j * x.val / N - 2 * Real.pi * k * x.val / N) := by
    have hsqrt : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have ha : 2 * Real.pi * (j + k : ℕ) * x.val / N =
        2 * Real.pi * j * x.val / N + 2 * Real.pi * k * x.val / N := by
      push_cast
      ring
    calc
      _ = (Real.sqrt 2 * Real.sqrt 2) * Real.sin (2 * Real.pi * j * x.val / N) *
          Real.cos (2 * Real.pi * k * x.val / N) := by ring
      _ = _ := by rw [hsqrt, ha, Real.sin_add, Real.sin_sub]; ring
  simp_rw [hpoint, Finset.sum_add_distrib, mul_add, hsum, hdiff, add_zero]

end IdlaCyl.CycleSpectrum
