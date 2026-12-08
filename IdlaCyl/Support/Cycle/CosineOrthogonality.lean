module

public import IdlaCyl.Support.Cycle.FourierOrthogonality

@[expose] public section

/-! # Cosine averages on a cycle -/

namespace IdlaCyl.CycleSpectrum

open scoped BigOperators Fin.CommRing

/-- The normalized cosine sum vanishes away from zero frequency. -/
theorem normalized_cosine_sum (N : ℕ) [NeZero N] (j : Fin N) :
    (N : ℝ)⁻¹ * ∑ x : Fin N, Real.cos (2 * Real.pi * j.val * x.val / N) =
      if j = 0 then 1 else 0 := by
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
  have h := congrArg Complex.re (normalized_character_sum N j)
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum] at h
  simp_rw [hchar, Complex.exp_ofReal_mul_I_re] at h
  split_ifs at h ⊢ <;> simpa using h

/-- Positive cosine modes below the Nyquist frequency are orthonormal. -/
theorem normalized_cosine_inner (N j k : ℕ) [NeZero N]
    (hj : 0 < j) (hk : 0 < k) (hjN : 2 * j < N) (hkN : 2 * k < N) :
    (N : ℝ)⁻¹ * ∑ x : Fin N,
      (Real.sqrt 2 * Real.cos (2 * Real.pi * j * x.val / N)) *
        (Real.sqrt 2 * Real.cos (2 * Real.pi * k * x.val / N)) =
      if j = k then 1 else 0 := by
  classical
  have hmean (m : ℕ) (hm : m < N) :
      (N : ℝ)⁻¹ * ∑ x : Fin N, Real.cos (2 * Real.pi * m * x.val / N) =
        if m = 0 then 1 else 0 := by
    have hf : (⟨m, hm⟩ : Fin N) = 0 ↔ m = 0 := by
      constructor
      · intro h
        simpa using congrArg Fin.val h
      · intro h
        apply Fin.ext
        simpa using h
    simpa only [Fin.val_mk, hf] using normalized_cosine_sum N ⟨m, hm⟩
  have hsumN : j + k < N := by omega
  have hdistN : Nat.dist j k < N := by
    unfold Nat.dist
    omega
  have hsum : (N : ℝ)⁻¹ * ∑ x : Fin N,
      Real.cos (2 * Real.pi * (j + k : ℕ) * x.val / N) = 0 := by
    rw [hmean (j + k) hsumN]
    simp only [show j + k ≠ 0 by omega, ite_false]
  have hdist : (N : ℝ)⁻¹ * ∑ x : Fin N,
      Real.cos (2 * Real.pi * (Nat.dist j k) * x.val / N) =
        if j = k then 1 else 0 := by
    rw [hmean (Nat.dist j k) hdistN]
    by_cases h : j = k
    · subst k
      simp only [Nat.dist_self, ite_true]
    · have hd : Nat.dist j k ≠ 0 := fun hzero => h (Nat.eq_of_dist_eq_zero hzero)
      simp only [hd, h, ite_false]
  have hpoint (x : Fin N) :
      (Real.sqrt 2 * Real.cos (2 * Real.pi * j * x.val / N)) *
        (Real.sqrt 2 * Real.cos (2 * Real.pi * k * x.val / N)) =
      Real.cos (2 * Real.pi * (Nat.dist j k) * x.val / N) +
        Real.cos (2 * Real.pi * (j + k : ℕ) * x.val / N) := by
    have hsqrt : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hd : Real.cos (2 * Real.pi * j * x.val / N -
        2 * Real.pi * k * x.val / N) =
        Real.cos (2 * Real.pi * (Nat.dist j k) * x.val / N) := by
      by_cases h : j ≤ k
      · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h]
        rw [← Real.cos_neg (2 * Real.pi * j * x.val / N -
          2 * Real.pi * k * x.val / N)]
        congr 1
        ring
      · have h' : k ≤ j := by omega
        rw [Nat.dist_eq_sub_of_le_right h', Nat.cast_sub h']
        congr 1
        ring
    have ha : 2 * Real.pi * j * x.val / N + 2 * Real.pi * k * x.val / N =
        2 * Real.pi * (j + k : ℕ) * x.val / N := by push_cast; ring
    calc
      _ = (Real.sqrt 2 * Real.sqrt 2) * Real.cos (2 * Real.pi * j * x.val / N) *
          Real.cos (2 * Real.pi * k * x.val / N) := by ring
      _ = _ := by rw [hsqrt, Real.two_mul_cos_mul_cos, hd, ha]
  simp_rw [hpoint, Finset.sum_add_distrib, mul_add, hdist, hsum, add_zero]

end IdlaCyl.CycleSpectrum
