module

public import Mathlib

@[expose] public section

/-! Mean-square normalization of the exceptional real modes on a cycle. -/

namespace IdlaCyl.CycleSpectrum

open scoped BigOperators

/-- The Nyquist cosine is the alternating mode. -/
theorem nyquist_cos_eq_neg_one_pow (N : ℕ) (hN : N ≠ 0) (heven : Even N)
    (x : Fin N) :
    Real.cos (2 * Real.pi * ((N / 2 : ℕ) : ℝ) * (x.val : ℝ) / N) =
      (-1 : ℝ) ^ x.val := by
  have hdiv : 2 * (N / 2) = N := Nat.two_mul_div_two_of_even heven
  have hdiv' : (2 : ℝ) * ((N / 2 : ℕ) : ℝ) = N := by exact_mod_cast hdiv
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have hang : 2 * Real.pi * ((N / 2 : ℕ) : ℝ) * (x.val : ℝ) / N =
      (x.val : ℝ) * Real.pi := by
    field_simp
    rw [← hdiv']
    ring
  rw [hang, Real.cos_nat_mul_pi]

/-- The constant mode has unit mean square on every nonempty cycle. -/
theorem constant_mean_square (N : ℕ) (hN : N ≠ 0) :
    (∑ _x : Fin N, (1 : ℝ) ^ 2) / N = 1 := by
  simp [hN]

/-- The even-cycle Nyquist cosine has unit mean square. -/
theorem nyquist_mean_square (N : ℕ) (hN : N ≠ 0) (heven : Even N) :
    (∑ x : Fin N,
      Real.cos (2 * Real.pi * ((N / 2 : ℕ) : ℝ) * (x.val : ℝ) / N) ^ 2) / N = 1 := by
  have hs (x : Fin N) :
      Real.cos (2 * Real.pi * ((N / 2 : ℕ) : ℝ) * (x.val : ℝ) / N) ^ 2 = 1 := by
    rw [nyquist_cos_eq_neg_one_pow N hN heven, ← pow_mul, mul_comm, pow_mul]
    norm_num
  simp [hs, hN]

end IdlaCyl.CycleSpectrum
