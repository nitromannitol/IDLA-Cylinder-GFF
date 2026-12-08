module

public import IdlaCyl.Support.Cycle.Spectrum

@[expose] public section

/-! Real sine and cosine eigenfunctions of the lazy cycle kernel. -/

namespace IdlaCyl.CycleSpectrum
open scoped BigOperators Fin.CommRing

/-- The normalized real Fourier modes have the same lazy-cycle eigenvalue. -/
theorem real_fourier_eigen (N : ℕ) [NeZero N] (hN : 3 ≤ N) (j x : Fin N) :
    (∑ y : Fin N, (cycleBase N hN).P x y *
      (Real.sqrt 2 * Real.cos (2 * Real.pi * j.val * y.val / N))) =
      value N j.val * (Real.sqrt 2 * Real.cos (2 * Real.pi * j.val * x.val / N)) ∧
    (∑ y : Fin N, (cycleBase N hN).P x y *
      (Real.sqrt 2 * Real.sin (2 * Real.pi * j.val * y.val / N))) =
      value N j.val * (Real.sqrt 2 * Real.sin (2 * Real.pi * j.val * x.val / N)) := by
  have hexp (y : Fin N) : fourier N y j =
      Complex.exp ((2 * Real.pi * j.val * y.val / N : ℝ) * Complex.I) := by
    have hcast (z : Fin N) : ZMod.finEquiv N z = (z.val : ZMod N) := by
      cases N with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ n => exact (Fin.cast_val_eq_self z).symm
    change ZMod.stdAddChar (ZMod.finEquiv N (j * y)) = _
    rw [map_mul, hcast j, hcast y, ← Nat.cast_mul, ← Int.cast_natCast,
      ZMod.stdAddChar_coe]
    push_cast
    congr 1
    ring
  have h := fourier_eigen N hN j x
  have hr := congrArg Complex.reCLM h
  have hi := congrArg Complex.imCLM h
  simp only [map_sum, Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, hexp, Complex.exp_ofReal_mul_I_re] at hr
  simp only [map_sum, Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, hexp, Complex.exp_ofReal_mul_I_im] at hi
  constructor
  · calc
      _ = Real.sqrt 2 * ∑ y : Fin N, (cycleBase N hN).P x y *
          Real.cos (2 * Real.pi * j.val * y.val / N) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro y hy
            ring
      _ = _ := by rw [hr]; ring
  · calc
      _ = Real.sqrt 2 * ∑ y : Fin N, (cycleBase N hN).P x y *
          Real.sin (2 * Real.pi * j.val * y.val / N) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro y hy
            ring
      _ = _ := by rw [hi]; ring

end IdlaCyl.CycleSpectrum
