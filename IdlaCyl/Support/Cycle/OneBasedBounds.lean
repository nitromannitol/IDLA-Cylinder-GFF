module

public import IdlaCyl.Support.Cycle.Ordering

@[expose] public section

/-!
# Bounds for the one-based cycle eigenvalue order

The literal one-based frequency of slot `k` is `k / 2`.
-/

namespace IdlaCyl.CycleSpectrum

/-- The literal one-based cycle values decrease along the slots. -/
theorem oneBased_values_antitone (N j k : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k)
    (hk : k ≤ N) : value N (k / 2) ≤ value N (j / 2) := by
  have h := sorted_values_antitone N (by omega : 0 < N)
    (show (⟨j - 1, by omega⟩ : Fin N) ≤ ⟨k - 1, by omega⟩ from by
      change j - 1 ≤ k - 1
      omega)
  simpa only [Nat.sub_add_cancel hj, Nat.sub_add_cancel (by omega : 1 ≤ k)] using h

/-- The second cycle value is strictly below one. -/
theorem oneBased_second_lt_one (N : ℕ) (hN : 2 ≤ N) : value N (2 / 2) < 1 := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hpos : (0 : ℝ) < N := by linarith
  have hangle : 2 * Real.pi / N ≤ Real.pi := by
    apply (div_le_iff₀ hpos).2
    nlinarith [Real.pi_pos]
  have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0)
    (y := 2 * Real.pi / N) (le_refl 0) hangle (by positivity)
  rw [Real.cos_zero] at hcos
  norm_num only [Nat.reduceDiv, Nat.cast_one, mul_one, value]
  linarith

/-- Every cycle Fourier value is nonnegative. -/
theorem value_nonneg (N m : ℕ) : 0 ≤ value N m := by
  unfold value
  have h := Real.neg_one_le_cos (2 * Real.pi * m / N)
  linarith

/-- The last one-based cycle value is nonnegative. -/
theorem oneBased_last_nonneg (N : ℕ) : 0 ≤ value N (N / 2) :=
  value_nonneg N (N / 2)

/-- The first one-based cycle value equals one. -/
theorem oneBased_first (N : ℕ) : value N (1 / 2) = 1 := by
  simp [value]

end IdlaCyl.CycleSpectrum
