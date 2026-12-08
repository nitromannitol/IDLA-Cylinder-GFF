module

public import IdlaCyl.Support.Cycle.RealModes
public import IdlaCyl.Support.Cycle.ExceptionalModes

@[expose] public section

/-! The eigenvalue of the alternating mode of the lazy cycle kernel. -/

namespace IdlaCyl.CycleSpectrum

open scoped BigOperators

/-- The even-cycle Nyquist frequency has eigenvalue zero. -/
theorem nyquist_value_eq_zero (N : ℕ) (hN : N ≠ 0) (heven : Even N) :
    value N (N / 2) = 0 := by
  have hdiv : 2 * (N / 2) = N := Nat.two_mul_div_two_of_even heven
  have hdiv' : (2 : ℝ) * ((N / 2 : ℕ) : ℝ) = N := by exact_mod_cast hdiv
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have hang : 2 * Real.pi * ((N / 2 : ℕ) : ℝ) / N = Real.pi := by
    field_simp
    rw [← hdiv']
  simp only [value, hang, Real.cos_pi]
  norm_num

/-- The lazy cycle kernel annihilates the alternating function on an even cycle. -/
theorem cycle_kernel_alternating (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (heven : Even N) (x : Fin N) :
    ∑ y : Fin N, (cycleBase N hN).P x y * (-1 : ℝ) ^ y.val = 0 := by
  let j : Fin N := ⟨N / 2, by omega⟩
  have h := (real_fourier_eigen N hN j x).1
  have hne : N ≠ 0 := NeZero.ne N
  have hzero : value N j.val = 0 := nyquist_value_eq_zero N hne heven
  simp only [hzero, zero_mul] at h
  have hcos (y : Fin N) :
      Real.cos (2 * Real.pi * j.val * y.val / N) = (-1 : ℝ) ^ y.val :=
    nyquist_cos_eq_neg_one_pow N hne heven y
  simp only [hcos] at h
  have hs : (∑ y : Fin N, (cycleBase N hN).P x y *
      (Real.sqrt 2 * (-1 : ℝ) ^ y.val)) =
      Real.sqrt 2 * ∑ y : Fin N, (cycleBase N hN).P x y * (-1 : ℝ) ^ y.val := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y hy
    ring
  rw [hs] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

end IdlaCyl.CycleSpectrum
