module

public import IdlaCyl.Support.Silvestri.FinalArith

@[expose] public section

/-!
# Uniform one-round bounds

The failure budget and ladder rectangle bounds hold for every nontrivial base.
-/

namespace IdlaCyl.Silvestri

noncomputable section

private theorem half_le_log_card (B : Base) :
    (1 / 2 : ℝ) ≤ Real.log (B.card : ℝ) := by
  have hN : (2 : ℝ) ≤ B.card := by exact_mod_cast B.nontrivial
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hN
  have h2 := Real.log_two_gt_d9
  norm_num at h2
  linarith

private theorem budget_core_all (N L t h m : ℝ) (k : ℕ) (hN : 2 ≤ N)
    (hLN : Real.exp L = N) (ht : 1 ≤ t) (hL : 1 / 2 ≤ L)
    (hm_lo : 10 * (t * L) ≤ m) (hm_hi : m ≤ 12 * (t * L))
    (hh : 169 * (t * L ^ 2) ≤ h ^ 2) (hkL : 10 * L < (k : ℝ) + 1) :
    2 * (Real.exp (-h ^ 2 / (4 * m)) + Real.exp (-m / 2)) + 2 * (1 / 2 : ℝ) ^ k
      ≤ N⁻¹ := by
  have hN0 : 0 < N := by linarith
  have hm10 : 10 * L ≤ m := by
    nlinarith [mul_le_mul_of_nonneg_right ht (by linarith : (0 : ℝ) ≤ L)]
  have hmpos : 0 < 4 * m := by linarith
  have hLlog : Real.log N = L := by rw [← hLN, Real.log_exp]
  have hA : Real.exp (-h ^ 2 / (4 * m)) ≤ Real.exp (L * -3) := by
    apply Real.exp_le_exp.mpr
    rw [div_le_iff₀ hmpos]
    nlinarith [mul_le_mul_of_nonneg_left hm_hi (by linarith : (0 : ℝ) ≤ L),
      mul_nonneg (by linarith : (0 : ℝ) ≤ t) (sq_nonneg L)]
  have hB : Real.exp (-m / 2) ≤ Real.exp (L * -5) := by
    apply Real.exp_le_exp.mpr
    linarith
  have hpow : N ^ 6 ≤ (2 : ℝ) ^ (k + 1) := by
    rw [← Real.log_le_log_iff (pow_pos hN0 6) (pow_pos (by norm_num : (0 : ℝ) < 2) _),
      Real.log_pow, Real.log_pow, hLlog]
    have h2 := Real.log_two_gt_d9
    norm_num at h2
    push_cast
    nlinarith [mul_lt_mul_of_pos_right hkL (by linarith : (0 : ℝ) < Real.log 2),
      mul_le_mul_of_nonneg_left h2.le (by linarith : (0 : ℝ) ≤ L)]
  have hD : 2 * (1 / 2 : ℝ) ^ k ≤ 4 / N ^ 6 := by
    have e : (1 / 2 : ℝ) ^ k = 2 * (1 / (2 : ℝ) ^ (k + 1)) := by
      rw [pow_succ, one_div_pow]
      ring
    rw [e, show (4 : ℝ) / N ^ 6 = 2 * (2 * (1 / N ^ 6)) by ring]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (pow_pos hN0 6) hpow)
        (by norm_num)) (by norm_num)
  have e3 : Real.exp (L * -3) = (N ^ 3)⁻¹ := by
    rw [← hLN, pow_succ, pow_succ, pow_succ, pow_zero, one_mul,
      ← Real.exp_add, ← Real.exp_add, ← Real.exp_neg]
    congr 1
    ring
  have e5 : Real.exp (L * -5) = (N ^ 5)⁻¹ := by
    rw [← hLN, pow_succ, pow_succ, pow_succ, pow_succ, pow_succ, pow_zero, one_mul,
      ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_neg]
    congr 1
    ring
  rw [e3] at hA
  rw [e5] at hB
  have h3 : (N ^ 3)⁻¹ ≤ N⁻¹ / 4 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
    simp only [inv_eq_one_div]
    rw [show (1 / N ^ 3) * 4 = 4 / N ^ 3 by ring]
    have hp : (4 : ℝ) ≤ N ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hN 2
      norm_num at this ⊢
      exact this
    apply (div_le_div_iff₀ (pow_pos hN0 3) hN0).2
    nlinarith [mul_le_mul_of_nonneg_right hp hN0.le]
  have h5 : (N ^ 5)⁻¹ ≤ N⁻¹ / 16 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 16)]
    simp only [inv_eq_one_div]
    rw [show (1 / N ^ 5) * 16 = 16 / N ^ 5 by ring]
    have hp : (16 : ℝ) ≤ N ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hN 4
      norm_num at this ⊢
      exact this
    apply (div_le_div_iff₀ (pow_pos hN0 5) hN0).2
    nlinarith [mul_le_mul_of_nonneg_right hp hN0.le]
  have h6 : 4 / N ^ 6 ≤ N⁻¹ / 8 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8), inv_eq_one_div]
    rw [show (4 / N ^ 6) * 8 = 32 / N ^ 6 by ring]
    have hp : (32 : ℝ) ≤ N ^ 5 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hN 5
      norm_num at this ⊢
      exact this
    apply (div_le_div_iff₀ (pow_pos hN0 6) hN0).2
    nlinarith [mul_le_mul_of_nonneg_right hp hN0.le]
  have hinv : 0 ≤ N⁻¹ := inv_nonneg.mpr hN0.le
  linarith

/-- The one-round failure budget is at most the reciprocal of the base cardinality. -/
theorem holdFail_le_inv_card (B : Base) : holdFail B ≤ (B.card : ℝ)⁻¹ := by
  have hN : (2 : ℝ) ≤ B.card := by exact_mod_cast B.nontrivial
  have hN0 : (0 : ℝ) < B.card := by linarith
  have hτ1 : (1 : ℝ) ≤ (External.silvestriMixingTime B : ℝ) := by exact_mod_cast tau_pos B
  have hτN : 0 < External.silvestriMixingTime B := by have := tau_pos B; omega
  have hL1 := half_le_log_card B
  have hTL : (1 / 2 : ℝ) ≤ (External.silvestriMixingTime B : ℝ) * Real.log (B.card : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_right hτ1 (by linarith : (0 : ℝ) ≤ Real.log (B.card : ℝ))]
  have hm_lo : 10 * ((External.silvestriMixingTime B : ℝ) * Real.log (B.card : ℝ))
      ≤ (holdLen B : ℝ) := by
    unfold holdLen
    exact Nat.le_ceil _
  have hm_hi : (holdLen B : ℝ) ≤ 12 * ((External.silvestriMixingTime B : ℝ) * Real.log (B.card : ℝ)) := by
    unfold holdLen
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 10 * ((External.silvestriMixingTime B : ℝ) *
      Real.log (B.card : ℝ)) by linarith)
    linarith
  have hh : 169 * ((External.silvestriMixingTime B : ℝ) * Real.log (B.card : ℝ) ^ 2)
      ≤ (ladderStep B : ℝ) ^ 2 := by
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ (External.silvestriMixingTime B : ℝ) by linarith)
    have hnn : (0 : ℝ) ≤ 13 * (Real.sqrt (External.silvestriMixingTime B : ℝ) *
        Real.log (B.card : ℝ)) :=
      mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) (by linarith))
    have h13 : 13 * (Real.sqrt (External.silvestriMixingTime B : ℝ) *
        Real.log (B.card : ℝ)) ≤ (ladderStep B : ℝ) := by
      unfold ladderStep
      exact Nat.le_ceil _
    have hsq := pow_le_pow_left₀ hnn h13 2
    calc 169 * ((External.silvestriMixingTime B : ℝ) * Real.log (B.card : ℝ) ^ 2)
        = (13 * (Real.sqrt (External.silvestriMixingTime B : ℝ) * Real.log (B.card : ℝ))) ^ 2 := by
          rw [mul_pow, mul_pow, hs]
          ring
      _ ≤ (ladderStep B : ℝ) ^ 2 := hsq
  have hdiv := Nat.div_add_mod (holdLen B) (External.silvestriMixingTime B)
  have hmod := Nat.mod_lt (holdLen B) hτN
  have hdivR : (External.silvestriMixingTime B : ℝ) *
      ((holdLen B / External.silvestriMixingTime B : ℕ) : ℝ) +
      ((holdLen B % External.silvestriMixingTime B : ℕ) : ℝ) = (holdLen B : ℝ) := by
    exact_mod_cast hdiv
  have hmodR : ((holdLen B % External.silvestriMixingTime B : ℕ) : ℝ) <
      (External.silvestriMixingTime B : ℝ) := by
    exact_mod_cast hmod
  have hkL : 10 * Real.log (B.card : ℝ) <
      ((holdLen B / External.silvestriMixingTime B : ℕ) : ℝ) + 1 := by
    have h1 : (External.silvestriMixingTime B : ℝ) * (10 * Real.log (B.card : ℝ)) <
        (External.silvestriMixingTime B : ℝ) *
          (((holdLen B / External.silvestriMixingTime B : ℕ) : ℝ) + 1) := by
      nlinarith
    exact lt_of_mul_lt_mul_left h1 (by linarith)
  unfold holdFail
  exact budget_core_all (B.card : ℝ) (Real.log (B.card : ℝ))
    (External.silvestriMixingTime B : ℝ) (ladderStep B : ℝ) (holdLen B : ℝ)
    (holdLen B / External.silvestriMixingTime B) hN (Real.exp_log hN0) hτ1 hL1
    hm_lo hm_hi hh hkL

/-- Every ladder level lies in the rectangle with constant fifteen. -/
theorem ladder_rect_all (B : Base) (K : ℕ) :
    R B ((K : ℝ) * ladderStep B) ⊆
      R B (15 * (K : ℝ) * Real.sqrt (External.silvestriMixingTime B) *
        Real.log (B.card : ℝ)) := by
  apply R_mono
  have hτ : (1 : ℝ) ≤ (External.silvestriMixingTime B : ℝ) := by
    exact_mod_cast tau_pos B
  have hl := half_le_log_card B
  have hs : 1 ≤ Real.sqrt (External.silvestriMixingTime B : ℝ) := by
    have := Real.sqrt_le_sqrt hτ
    rwa [Real.sqrt_one] at this
  have hr : (1 / 2 : ℝ) ≤ Real.sqrt (External.silvestriMixingTime B : ℝ) *
      Real.log (B.card : ℝ) := by nlinarith
  have hnn : (0 : ℝ) ≤ 13 * (Real.sqrt (External.silvestriMixingTime B : ℝ) *
      Real.log (B.card : ℝ)) := by linarith
  have hceil := Nat.ceil_lt_add_one hnn
  have hstep : (ladderStep B : ℝ) ≤ 15 * (Real.sqrt (External.silvestriMixingTime B : ℝ) *
      Real.log (B.card : ℝ)) := by
    change (ladderStep B : ℝ) < _ at hceil
    linarith
  have hk : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have h := mul_le_mul_of_nonneg_left hstep hk
  nlinarith

end

end IdlaCyl.Silvestri
