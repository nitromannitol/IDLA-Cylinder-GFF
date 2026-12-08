module

public import IdlaCyl.Support.Silvestri.PairLaw
public import IdlaCyl.Support.Silvestri.BlockPairEnd
public import IdlaCyl.Support.Silvestri.UniformBudget

@[expose] public section

/-!
# Silvestri's Proposition 2 on every manuscript base

For a common initial cluster `R₀ ∪ F`, use `F.card` first-passage rounds in the
pair law. If the cluster contains the rectangle up to the `K`th ladder level,
then `F` contains at least `K` sites. The choice of pair law may therefore use
`F` and is independent of the desired confidence exponent.

Each block couples the horizontal endpoints given the two vertical paths. Once
both walks reach the same endpoint they share a continuation. The per-round
failure budget is at most `1 / N`, and a union bound gives the confidence bound
for agreement of the histories through all `T` releases.
-/

namespace IdlaCyl.External

open MeasureTheory Silvestri
open scoped ENNReal

private theorem rounds_le_seed_card (B : Base) (F : ResumeFinite B) (K : ℕ)
    (hF : R B ((K : ℝ) * ladderStep B) ⊆ resumeSeed B F) : K ≤ F.val.card := by
  classical
  let v : B.V := Classical.choice inferInstance
  let site : ℕ → Site B := fun i => (v, (i : ℤ) + 1)
  have hstep : (1 : ℝ) ≤ ladderStep B := by
    exact_mod_cast (show 1 ≤ ladderStep B by
      have := ladderStep_pos B B.nontrivial
      omega)
  have hmap : Set.MapsTo site (Finset.range K : Set ℕ) (F.val : Set (Site B)) := by
    intro i hi
    have hiK : i + 1 ≤ K := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    have hz : site i ∈ R B ((K : ℝ) * ladderStep B) := by
      rw [mem_R]
      change (((i : ℤ) + 1 : ℤ) : ℝ) ≤ (K : ℝ) * ladderStep B
      push_cast
      calc (i : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hiK
        _ ≤ (K : ℝ) * ladderStep B := le_mul_of_one_le_right (Nat.cast_nonneg K) hstep
    have hn : site i ∉ R B 0 := by
      rw [mem_R]
      change ¬ (((i : ℤ) + 1 : ℤ) : ℝ) ≤ 0
      push_cast
      exact not_le_of_gt (by positivity)
    exact (hF hz).resolve_left hn
  have hinj : Function.Injective site := by
    intro i j hij
    have hs := congrArg Prod.snd hij
    change (i : ℤ) + 1 = (j : ℤ) + 1 at hs
    omega
  simpa only [Finset.card_range] using Finset.card_le_card_of_injOn site hmap hinj.injOn

private theorem total_failure_le (B : Base) (T m K : ℕ) (γ : ℝ)
    (hT : T ≤ B.card ^ m) (hK : (m : ℝ) + γ ≤ K) :
    (T : ℝ) * holdFail B ^ K ≤ (B.card : ℝ) ^ (-γ) := by
  have hN : (1 : ℝ) ≤ B.card := by exact_mod_cast (show 1 ≤ B.card from le_trans (by decide) B.nontrivial)
  have hNpos : (0 : ℝ) < B.card := by linarith
  have hpow : holdFail B ^ K ≤ (B.card : ℝ) ^ (-(K : ℝ)) := by
    rw [Real.rpow_neg hNpos.le, Real.rpow_natCast, ← inv_pow]
    exact pow_le_pow_left₀ (holdFail_nonneg B) (holdFail_le_inv_card B) K
  have hT' : (T : ℝ) ≤ (B.card : ℝ) ^ (m : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hT
  calc (T : ℝ) * holdFail B ^ K
      ≤ (B.card : ℝ) ^ (m : ℝ) * (B.card : ℝ) ^ (-(K : ℝ)) :=
        mul_le_mul hT' hpow (pow_nonneg (holdFail_nonneg B) _) (Real.rpow_nonneg hNpos.le _)
    _ = (B.card : ℝ) ^ ((m : ℝ) - K) := by
      rw [sub_eq_add_neg, Real.rpow_add hNpos]
    _ ≤ (B.card : ℝ) ^ (-γ) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)

/-- Silvestri's Proposition 2 on the vertex-transitive bases of the manuscript. The same
coupling gives the printed confidence bound for every exponent after choosing the rectangle
constant from that exponent and the polynomial horizon exponent. -/
theorem silvestri_prop2_all_bases :
    ∀ m : ℕ, ∃ J : SilvestriCouplings,
      (∀ (B : Base) (T : ℕ), 0 < T → T ≤ B.card ^ m →
        ∀ (F : ResumeFinite B) (s s' : Fin T → Site B),
          SeedConnected B (resumeSeed B F) →
          (∀ i, (s i).2 ≤ 0) → (∀ i, (s' i).2 ≤ 0) →
          (J B T F s s').map Prod.fst = silvestriProcessLaw B T F s ∧
          (J B T F s s').map Prod.snd = silvestriProcessLaw B T F s') ∧
      ∀ γ : ℝ, 0 < γ → ∃ b : ℝ, 0 < b ∧
        ∀ (B : Base) (T : ℕ), 0 < T → T ≤ B.card ^ m →
          ∀ (F : ResumeFinite B) (s s' : Fin T → Site B),
            SeedConnected B (resumeSeed B F) →
            (∀ i, (s i).2 ≤ 0) → (∀ i, (s' i).2 ≤ 0) →
            R B (b * Real.sqrt (silvestriMixingTime B) * Real.log (B.card : ℝ)) ⊆
              resumeSeed B F →
            ENNReal.ofReal (1 - (B.card : ℝ) ^ (-γ)) ≤
              J B T F s s' {p | p.1 = p.2} := by
  intro m
  let Q (B : Base) (F : ResumeFinite B) := pairLawWithRounds B F.val.card
  have hQ (B : Base) (F : ResumeFinite B) := pairLawWithRounds_isProbability B B.nontrivial F.val.card
  refine ⟨fun B T F s s' => silvestriJ B (Q B F) (hQ B F) T F s s', ?_, ?_⟩
  · intro B T _ _ F s s' _ _ _
    exact ⟨silvestriJ_map_fst B (Q B F) (hQ B F)
      (pairLawWithRounds_map_fst B B.nontrivial F.val.card) T F s s',
      silvestriJ_map_snd B (Q B F) (hQ B F)
      (pairLawWithRounds_map_snd B B.nontrivial F.val.card) T F s s'⟩
  · intro γ hγ
    let K : ℕ := ⌈(m : ℝ) + γ⌉₊
    have hK : (m : ℝ) + γ ≤ K := Nat.le_ceil _
    have hKpos : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hK
    refine ⟨15 * (K : ℝ), mul_pos (by norm_num) hKpos, ?_⟩
    intro B T _ hT F s s' _ hs hs' hR
    have hF : R B ((K : ℝ) * ladderStep B) ⊆ resumeSeed B F := (ladder_rect_all B K).trans hR
    have hrounds := rounds_le_seed_card B F K hF
    have hε : ∀ t < T, silvestriPairLaw B (Q B F) T s s' t
        {p | ¬ pairGood B ((K : ℝ) * ladderStep B) p.1 p.2} ≤ ENNReal.ofReal (holdFail B ^ K) := by
      intro t _
      have hp := silvestriStarts_height_le B T s hs t
      have hp' := silvestriStarts_height_le B T s' hs' t
      unfold silvestriPairLaw pairLawTot
      rw [ite_eq_left (And.intro hp hp')]
      exact pairLawWithRounds_fail_le B (fun B hN ℓ p p' hp hp' =>
        blockPair_fail_le B hN ℓ p p' hp hp') B.nontrivial F.val.card K hrounds _ _ hp hp'
    exact (ofReal_one_sub_le_budget (B.card : ℝ) γ (holdFail B ^ K) T
      (pow_nonneg (holdFail_nonneg B) _) (total_failure_le B T m K γ hT hK)).trans
      (silvestriJ_diag_ge B (Q B F) (hQ B F) T F s s' _ hF _ hε)

end IdlaCyl.External
