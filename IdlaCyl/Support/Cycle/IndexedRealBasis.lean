module

public import IdlaCyl.Support.Cycle.IndexedRealModes

@[expose] public section

/-! # Completeness of the real cycle modes

The one-based modes in `tex:475-479` span the real functions on the cycle.
-/

namespace IdlaCyl.CycleSpectrum

open scoped BigOperators

/-- The shifted one-based real modes span all real functions on the cycle. -/
theorem realMode_span_eq_top (N : ℕ) (hN : 2 ≤ N) :
    Submodule.span ℝ (Set.range fun j : Fin N => realMode N (j.val + 1)) = ⊤ := by
  let A : Matrix (Fin N) (Fin N) ℝ := fun x j => realMode N (j.val + 1) x
  have hleft : ((N : ℝ)⁻¹ • A.transpose) * A = 1 := by
    rw [Matrix.smul_mul]
    ext i j
    change (N : ℝ)⁻¹ * (∑ x : Fin N,
      realMode N (i.val + 1) x * realMode N (j.val + 1) x) =
        if i = j then 1 else 0
    have h := realMode_orthonormal N hN (i.val + 1) (j.val + 1)
      (by omega) (by omega) (by omega) (by omega)
    have hij : i.val + 1 = j.val + 1 ↔ i = j := by
      simp only [Nat.add_right_cancel_iff, Fin.val_inj]
    simpa only [hij] using h
  have hunit : IsUnit A := by
    have h := congrArg Matrix.det hleft
    rw [Matrix.det_mul, Matrix.det_one] at h
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr
    intro hz
    rw [hz, mul_zero] at h
    exact zero_ne_one h
  have hli : LinearIndependent ℝ (fun j : Fin N => realMode N (j.val + 1)) := by
    exact Matrix.linearIndependent_cols_iff_isUnit.mpr hunit
  apply hli.span_eq_top_of_card_eq_finrank'
  exact (Module.finrank_fintype_fun_eq_card ℝ).symm

end IdlaCyl.CycleSpectrum
