module

public import IdlaCyl.Support.Cycle.ModeIndex
public import IdlaCyl.Support.Cycle.ExceptionalOrthogonality
public import IdlaCyl.Support.Cycle.SineOrthogonality

@[expose] public section

/-! # Explicit real modes on a finite cycle -/

namespace IdlaCyl.CycleSpectrum

open scoped BigOperators

/-- The one-based real Fourier modes, with the even-cycle Nyquist mode unscaled. -/
noncomputable def realMode (N k : ℕ) (x : Fin N) : ℝ :=
  if k = 1 then 1
  else if k = N ∧ Even N then (-1 : ℝ) ^ x.val
  else if k % 2 = 0 then
    Real.sqrt 2 * Real.cos (2 * Real.pi * (k / 2 : ℕ) * x.val / N)
  else Real.sqrt 2 * Real.sin (2 * Real.pi * (k / 2 : ℕ) * x.val / N)

@[simp] theorem realMode_one (N : ℕ) (x : Fin N) : realMode N 1 x = 1 := by
  simp [realMode]

theorem realMode_cosine (N j : ℕ) (_hj : 0 < j) (hjN : 2 * j < N) (x : Fin N) :
    realMode N (2 * j) x = Real.sqrt 2 * Real.cos (2 * Real.pi * j * x.val / N) := by
  have h1 : 2 * j ≠ 1 := by omega
  have hN : 2 * j ≠ N := by omega
  simp [realMode, h1, hN]

theorem realMode_sine (N j : ℕ) (hj : 0 < j) (_hjN : 2 * j < N) (x : Fin N) :
    realMode N (2 * j + 1) x = Real.sqrt 2 * Real.sin (2 * Real.pi * j * x.val / N) := by
  have h1 : 2 * j + 1 ≠ 1 := by omega
  have hN : ¬ (2 * j + 1 = N ∧ Even N) := by
    rintro ⟨rfl, he⟩
    have := Nat.even_iff.mp he
    omega
  have hdiv : (2 * j + 1) / 2 = j := by omega
  have hmod : (2 * j + 1) % 2 ≠ 0 := by omega
  simp only [realMode, h1, hN, hmod, hdiv, ↓reduceIte]

theorem realMode_nyquist (N : ℕ) (hN : 2 ≤ N) (he : Even N) (x : Fin N) :
    realMode N N x = (-1 : ℝ) ^ x.val := by
  have h1 : N ≠ 1 := by omega
  simp [realMode, h1, he]

/-- The one-based real cycle modes are orthonormal for normalized counting measure. -/
theorem realMode_orthonormal (N : ℕ) (hN : 2 ≤ N) (j k : ℕ)
    (hj : 1 ≤ j) (hjN : j ≤ N) (hk : 1 ≤ k) (hkN : k ≤ N) :
    (N : ℝ)⁻¹ * ∑ x : Fin N, realMode N j x * realMode N k x =
      if j = k then 1 else 0 := by
  let : NeZero N := ⟨by omega⟩
  have hsymm (a b : ℕ) :
      (N : ℝ)⁻¹ * ∑ x : Fin N, realMode N a x * realMode N b x =
        (N : ℝ)⁻¹ * ∑ x : Fin N, realMode N b x * realMode N a x := by
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    exact mul_comm _ _
  rcases mode_index_cases hN hj hjN with h | ⟨a, ⟨ha, haN, h⟩, _⟩ |
    ⟨a, ⟨ha, haN, h⟩, _⟩ | ⟨h, he1⟩ <;> subst j <;>
    rcases mode_index_cases hN hk hkN with h | ⟨b, ⟨hb, hbN, h⟩, _⟩ |
      ⟨b, ⟨hb, hbN, h⟩, _⟩ | ⟨h, he2⟩ <;> subst k
  ·
    simp_rw [realMode_one]
    simpa only [one_mul, pow_two, div_eq_mul_inv, mul_comm, ite_true] using constant_mean_square N (NeZero.ne N)
  ·
    simp_rw [realMode_one, realMode_cosine N b hb hbN]
    simp only [show 1 ≠ 2 * b by omega, ite_false]
    exact normalized_constant_cosine_inner N b hb hbN
  ·
    simp_rw [realMode_one, realMode_sine N b hb hbN]
    simp only [show 1 ≠ 2 * b + 1 by omega, ite_false]
    exact normalized_constant_sine_inner N b hb hbN
  ·
    simp_rw [realMode_one, realMode_nyquist N hN he2]
    simp only [show 1 ≠ N by omega, ite_false]
    simpa only [one_mul, mul_one] using normalized_nyquist_constant_inner N he2
  ·
    rw [hsymm]
    simp_rw [realMode_one, realMode_cosine N a ha haN]
    simp only [show 2 * a ≠ 1 by omega, ite_false]
    exact normalized_constant_cosine_inner N a ha haN
  ·
    simp_rw [realMode_cosine N a ha haN, realMode_cosine N b hb hbN]
    simpa only [show (2 * a = 2 * b) ↔ a = b by omega] using normalized_cosine_inner N a b ha hb haN hbN
  ·
    simp_rw [realMode_cosine N a ha haN, realMode_sine N b hb hbN]
    simp only [show 2 * a ≠ 2 * b + 1 by omega, ite_false]
    simpa only [mul_comm] using normalized_sine_cosine_inner N b a hb ha hbN haN
  ·
    simp_rw [realMode_cosine N a ha haN, realMode_nyquist N hN he2]
    simp only [show 2 * a ≠ N by omega, ite_false]
    simpa only [mul_comm] using normalized_nyquist_cosine_inner N a he2 ha haN
  ·
    rw [hsymm]
    simp_rw [realMode_one, realMode_sine N a ha haN]
    simp only [show 2 * a + 1 ≠ 1 by omega, ite_false]
    exact normalized_constant_sine_inner N a ha haN
  ·
    rw [hsymm]
    simp_rw [realMode_cosine N b hb hbN, realMode_sine N a ha haN]
    simp only [show 2 * a + 1 ≠ 2 * b by omega, ite_false]
    simpa only [mul_comm] using normalized_sine_cosine_inner N a b ha hb haN hbN
  ·
    simp_rw [realMode_sine N a ha haN, realMode_sine N b hb hbN]
    simpa only [show (2 * a + 1 = 2 * b + 1) ↔ a = b by omega] using normalized_sine_inner N a b ha hb haN hbN
  ·
    have hemod := Nat.even_iff.mp he2
    simp_rw [realMode_sine N a ha haN, realMode_nyquist N hN he2]
    simp only [show 2 * a + 1 ≠ N by omega, ite_false]
    simpa only [mul_comm] using normalized_nyquist_sine_inner N a he2 ha haN
  ·
    rw [hsymm]
    simp_rw [realMode_one, realMode_nyquist N hN he1]
    simp only [show N ≠ 1 by omega, ite_false]
    simpa only [one_mul, mul_one] using normalized_nyquist_constant_inner N he1
  ·
    rw [hsymm]
    simp_rw [realMode_cosine N b hb hbN, realMode_nyquist N hN he1]
    simp only [show N ≠ 2 * b by omega, ite_false]
    simpa only [mul_comm] using normalized_nyquist_cosine_inner N b he1 hb hbN
  ·
    rw [hsymm]
    have hemod := Nat.even_iff.mp he1
    simp_rw [realMode_sine N b hb hbN, realMode_nyquist N hN he1]
    simp only [show N ≠ 2 * b + 1 by omega, ite_false]
    simpa only [mul_comm] using normalized_nyquist_sine_inner N b he1 hb hbN
  ·
    simp_rw [realMode_nyquist N hN he1]
    have h := nyquist_mean_square N (NeZero.ne N) he1
    simp_rw [nyquist_cos_eq_neg_one_pow N (NeZero.ne N) he1] at h
    simpa only [pow_two, div_eq_mul_inv, mul_comm, ite_true] using h

end IdlaCyl.CycleSpectrum
