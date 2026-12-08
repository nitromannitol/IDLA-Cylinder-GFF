module

public import IdlaCyl.Support.Cycle.Spectrum

@[expose] public section

/-! # Finite Fourier orthogonality on a cycle -/

namespace IdlaCyl.CycleSpectrum

open scoped BigOperators Fin.CommRing
open AddChar

/-- The normalized sum of a cycle character is one at zero frequency and zero otherwise. -/
theorem normalized_character_sum (N : ℕ) [NeZero N] (j : Fin N) :
    (N : ℂ)⁻¹ * ∑ x : Fin N, character N (j * x) = if j = 0 then 1 else 0 := by
  classical
  have hj : (character N).mulShift j = 1 ↔ j = 0 := by
    constructor
    · intro h
      apply character_injective N
      have h' := congrArg (fun ψ : AddChar (Fin N) ℂ => ψ 1) h
      simpa only [AddChar.mulShift_apply, mul_one, AddChar.one_apply,
        map_zero_eq_one] using h'
    · intro h
      rw [h, AddChar.mulShift_zero]
  by_cases h : j = 0
  · subst j
    simp only [zero_mul, map_zero_eq_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, ite_true]
    exact inv_mul_cancel₀ (show (N : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (NeZero.ne N))
  · have hs : ∑ x : Fin N, character N (j * x) = 0 := by
      exact AddChar.sum_eq_zero_of_ne_one (mt hj.mp h)
    simp only [h, ite_false, hs, mul_zero]

end IdlaCyl.CycleSpectrum
