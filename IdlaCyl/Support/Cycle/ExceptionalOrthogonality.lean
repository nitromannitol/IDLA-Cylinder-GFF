module

public import IdlaCyl.Support.Cycle.CosineOrthogonality
public import IdlaCyl.Support.Cycle.SineCosineOrthogonality
public import IdlaCyl.Support.Cycle.ExceptionalModes

@[expose] public section

/-! # Orthogonality of the exceptional cycle modes -/

namespace IdlaCyl.CycleSpectrum

open scoped BigOperators

private theorem cosine_mean_zero (N m : ℕ) [NeZero N] (hm : 0 < m) (hmN : m < N) :
    (N : ℝ)⁻¹ * ∑ x : Fin N, Real.cos (2 * Real.pi * m * x.val / N) = 0 := by
  have h : (⟨m, hmN⟩ : Fin N) ≠ 0 := by
    intro heq
    have := congrArg Fin.val heq
    simp only [Fin.val_zero] at this
    omega
  simpa only [Fin.val_mk, h, ite_false] using normalized_cosine_sum N ⟨m, hmN⟩

private theorem sine_mean_zero (N m : ℕ) [NeZero N] (hmN : m < N) :
    (N : ℝ)⁻¹ * ∑ x : Fin N, Real.sin (2 * Real.pi * m * x.val / N) = 0 := by
  simpa only [Fin.val_mk] using normalized_sine_sum N ⟨m, hmN⟩

/-- The constant mode is orthogonal to every ordinary cosine mode. -/
theorem normalized_constant_cosine_inner (N j : ℕ) [NeZero N]
    (hj : 0 < j) (hjN : 2 * j < N) :
    (N : ℝ)⁻¹ * ∑ x : Fin N, (1 : ℝ) *
      (Real.sqrt 2 * Real.cos (2 * Real.pi * j * x.val / N)) = 0 := by
  have h := cosine_mean_zero N j hj (by omega)
  simp only [one_mul, ← Finset.mul_sum]
  calc
    _ = Real.sqrt 2 * ((N : ℝ)⁻¹ * ∑ x : Fin N,
      Real.cos (2 * Real.pi * j * x.val / N)) := by ring
    _ = 0 := by rw [h, mul_zero]

/-- The constant mode is orthogonal to every ordinary sine mode. -/
theorem normalized_constant_sine_inner (N j : ℕ) [NeZero N]
    (hj : 0 < j) (hjN : 2 * j < N) :
    (N : ℝ)⁻¹ * ∑ x : Fin N, (1 : ℝ) *
      (Real.sqrt 2 * Real.sin (2 * Real.pi * j * x.val / N)) = 0 := by
  have h := sine_mean_zero N j (by omega)
  simp only [one_mul, ← Finset.mul_sum]
  calc
    _ = Real.sqrt 2 * ((N : ℝ)⁻¹ * ∑ x : Fin N,
      Real.sin (2 * Real.pi * j * x.val / N)) := by ring
    _ = 0 := by rw [h, mul_zero]

/-- The Nyquist mode is orthogonal to the constant mode on an even cycle. -/
theorem normalized_nyquist_constant_inner (N : ℕ) [NeZero N] (heven : Even N) :
    (N : ℝ)⁻¹ * ∑ x : Fin N, (-1 : ℝ) ^ x.val * 1 = 0 := by
  have hN : N ≠ 0 := NeZero.ne N
  have hdiv : 2 * (N / 2) = N := Nat.two_mul_div_two_of_even heven
  have hmean := cosine_mean_zero N (N / 2) (by omega) (by omega)
  simpa only [mul_one, nyquist_cos_eq_neg_one_pow N hN heven] using hmean

/-- The Nyquist mode is orthogonal to every ordinary cosine mode on an even cycle. -/
theorem normalized_nyquist_cosine_inner (N j : ℕ) [NeZero N] (heven : Even N)
    (hj : 0 < j) (hjN : 2 * j < N) :
    (N : ℝ)⁻¹ * ∑ x : Fin N, (-1 : ℝ) ^ x.val *
      (Real.sqrt 2 * Real.cos (2 * Real.pi * j * x.val / N)) = 0 := by
  have hN : N ≠ 0 := NeZero.ne N
  have hdiv : 2 * (N / 2) = N := Nat.two_mul_div_two_of_even heven
  have hjhalf : j < N / 2 := by omega
  have hp := cosine_mean_zero N (N / 2 + j) (by omega) (by omega)
  have hm := cosine_mean_zero N (N / 2 - j) (by omega) (by omega)
  have hpoint (x : Fin N) :
      (-1 : ℝ) ^ x.val * (Real.sqrt 2 * Real.cos (2 * Real.pi * j * x.val / N)) =
      (Real.sqrt 2 / 2) * (Real.cos (2 * Real.pi * (N / 2 + j : ℕ) * x.val / N) +
        Real.cos (2 * Real.pi * (N / 2 - j : ℕ) * x.val / N)) := by
    rw [← nyquist_cos_eq_neg_one_pow N hN heven x]
    have hplus : 2 * Real.pi * ((N / 2 + j : ℕ) : ℝ) * x.val / N =
        2 * Real.pi * (N / 2 : ℕ) * x.val / N + 2 * Real.pi * j * x.val / N := by
      push_cast; ring
    have hminus : 2 * Real.pi * ((N / 2 - j : ℕ) : ℝ) * x.val / N =
        2 * Real.pi * (N / 2 : ℕ) * x.val / N - 2 * Real.pi * j * x.val / N := by
      rw [Nat.cast_sub (by omega : j ≤ N / 2)]
      ring
    rw [hplus, hminus, Real.cos_add, Real.cos_sub]
    ring
  simp_rw [hpoint, ← Finset.mul_sum, Finset.sum_add_distrib]
  calc
    _ = (Real.sqrt 2 / 2) * (((N : ℝ)⁻¹ * ∑ x : Fin N,
        Real.cos (2 * Real.pi * (N / 2 + j : ℕ) * x.val / N)) +
      ((N : ℝ)⁻¹ * ∑ x : Fin N,
        Real.cos (2 * Real.pi * (N / 2 - j : ℕ) * x.val / N))) := by ring
    _ = 0 := by rw [hp, hm]; ring

/-- The Nyquist mode is orthogonal to every ordinary sine mode on an even cycle. -/
theorem normalized_nyquist_sine_inner (N j : ℕ) [NeZero N] (heven : Even N)
    (hj : 0 < j) (hjN : 2 * j < N) :
    (N : ℝ)⁻¹ * ∑ x : Fin N, (-1 : ℝ) ^ x.val *
      (Real.sqrt 2 * Real.sin (2 * Real.pi * j * x.val / N)) = 0 := by
  have hN : N ≠ 0 := NeZero.ne N
  have hdiv : 2 * (N / 2) = N := Nat.two_mul_div_two_of_even heven
  have hjhalf : j < N / 2 := by omega
  have hp := sine_mean_zero N (N / 2 + j) (by omega)
  have hm := sine_mean_zero N (N / 2 - j) (by omega)
  have hpoint (x : Fin N) :
      (-1 : ℝ) ^ x.val * (Real.sqrt 2 * Real.sin (2 * Real.pi * j * x.val / N)) =
      (Real.sqrt 2 / 2) * (Real.sin (2 * Real.pi * (N / 2 + j : ℕ) * x.val / N) -
        Real.sin (2 * Real.pi * (N / 2 - j : ℕ) * x.val / N)) := by
    rw [← nyquist_cos_eq_neg_one_pow N hN heven x]
    have hplus : 2 * Real.pi * ((N / 2 + j : ℕ) : ℝ) * x.val / N =
        2 * Real.pi * (N / 2 : ℕ) * x.val / N + 2 * Real.pi * j * x.val / N := by
      push_cast; ring
    have hminus : 2 * Real.pi * ((N / 2 - j : ℕ) : ℝ) * x.val / N =
        2 * Real.pi * (N / 2 : ℕ) * x.val / N - 2 * Real.pi * j * x.val / N := by
      rw [Nat.cast_sub (by omega : j ≤ N / 2)]
      ring
    rw [hplus, hminus, Real.sin_add, Real.sin_sub]
    ring
  simp_rw [hpoint, ← Finset.mul_sum, Finset.sum_sub_distrib]
  calc
    _ = (Real.sqrt 2 / 2) * (((N : ℝ)⁻¹ * ∑ x : Fin N,
        Real.sin (2 * Real.pi * (N / 2 + j : ℕ) * x.val / N)) -
      ((N : ℝ)⁻¹ * ∑ x : Fin N,
        Real.sin (2 * Real.pi * (N / 2 - j : ℕ) * x.val / N))) := by ring
    _ = 0 := by rw [hp, hm]; ring

end IdlaCyl.CycleSpectrum
