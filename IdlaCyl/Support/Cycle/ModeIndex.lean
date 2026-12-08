module

public import Mathlib.Algebra.Group.Nat.Even
public import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
# Indices of the real modes on a cycle

The one-based indices of the constant, ordinary cosine and sine, and even
Nyquist modes partition the indices from 1 to the number of vertices.
-/

namespace IdlaCyl.CycleSpectrum

/-- Every valid index has one of the four real-mode forms, with unique ordinary frequency. -/
theorem mode_index_cases {N k : ℕ} (_hN : 2 ≤ N) (hk : 1 ≤ k) (hkN : k ≤ N) :
    k = 1 ∨
      (∃! j : ℕ, 0 < j ∧ 2 * j < N ∧ k = 2 * j) ∨
      (∃! j : ℕ, 0 < j ∧ 2 * j < N ∧ k = 2 * j + 1) ∨
      (k = N ∧ Even N) := by
  by_cases h : k = 1
  · exact Or.inl h
  · by_cases he : k % 2 = 0
    · by_cases hlast : k = N
      · exact Or.inr (Or.inr (Or.inr ⟨hlast, Nat.even_iff.mpr (hlast ▸ he)⟩))
      · right; left
        refine ⟨k / 2, ?_, ?_⟩
        · omega
        · intro y hy
          omega
    · right; right; left
      refine ⟨k / 2, ?_, ?_⟩
      · omega
      · intro y hy
        omega

/-- The four mode forms are pairwise disjoint on their prescribed frequency ranges. -/
theorem mode_index_disjoint {N j l : ℕ} (hN : 2 ≤ N)
    (hj : 0 < j) (hjN : 2 * j < N) :
    1 ≠ 2 * j ∧ 1 ≠ 2 * j + 1 ∧ 1 ≠ N ∧
      2 * j ≠ 2 * l + 1 ∧ 2 * j ≠ N ∧
      (2 * j + 1 ≠ N ∨ ¬ Even N) := by
  simp only [Nat.even_iff]
  omega

end IdlaCyl.CycleSpectrum
