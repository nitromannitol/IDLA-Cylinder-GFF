module

public import IdlaCyl.Support.CanonicalExchange
public import IdlaCyl.Support.FirstHit

@[expose] public section

set_option autoImplicit false

/-!
# Stability under replacement of an exiting trajectory segment

An exiting path is determined, for growth purposes, by its prefix through the
first exit. Shared particles may have arbitrary continuations after their exit.
-/

namespace IdlaCyl

/-- Paths agreeing through a finite first exit have the same exit time and site. -/
theorem exitTime_exitSite_eq_of_prefix (B : Base) (S : Set (Site B))
    (X Y : ℕ → Site B) (k : ℕ) (hX : exitTime' B S X = (k : ℕ∞))
    (hprefix : ∀ n ≤ k, X n = Y n) :
    exitTime' B S Y = (k : ℕ∞) ∧ exitSite' B S X = exitSite' B S Y := by
  have hx := (exitTime'_eq_coe_iff B S X k).mp hX
  have hy : exitTime' B S Y = (k : ℕ∞) :=
    (exitTime'_eq_coe_iff B S Y k).mpr
      ⟨by rw [← hprefix k le_rfl]; exact hx.1,
        fun n hn => by rw [← hprefix n hn.le]; exact hx.2 n hn⟩
  refine ⟨hy, ?_⟩
  change X (WithTop.untopA (exitTime' B S X)) =
    Y (WithTop.untopA (exitTime' B S Y))
  rw [hX, hy, untopA_natCast]
  exact hprefix k le_rfl

/-- Growth depends only on the consumed prefixes ending at the first exits.
Full equality of a trajectory also covers the non-exiting case. -/
theorem clusterFrom_eq_of_exiting_prefixes (B : Base) (S : Set (Site B))
    (ω ω' : TrajSeq B) (T : ℕ)
    (h : ∀ i < T, ω i = ω' i ∨
      ∃ k : ℕ, exitTime' B (clusterFrom B S ω i) (ω i) = (k : ℕ∞) ∧
        ∀ n ≤ k, ω i n = ω' i n) :
    clusterFrom B S ω T = clusterFrom B S ω' T := by
  induction T with
  | zero => rfl
  | succ t ih =>
    have heq : clusterFrom B S ω t = clusterFrom B S ω' t :=
      ih (fun i hi => h i (by omega))
    rw [clusterFrom_succ, clusterFrom_succ, ← heq]
    rcases h t (by omega) with he | ⟨k, hk, hp⟩
    · rw [he]
    · rw [(exitTime_exitSite_eq_of_prefix B _ _ _ k hk hp).2]

/-- Replacing one particle segment changes the positive cluster by at most two
sites, when every shared particle is specified through its first exit. -/
theorem clusterPlusTraj_symmDiff_encard_le_two_of_exiting_prefixes
    (B : Base) (ω ω' : TrajSeq B) (T j : ℕ)
    (h : ∀ i < T, i ≠ j → ω i = ω' i ∨ ∃ k : ℕ,
      exitTime' B (clusterFrom B (R B 0) ω i) (ω i) = (k : ℕ∞) ∧
        ∀ n ≤ k, ω i n = ω' i n) :
    Set.encard (symmDiff (clusterPlusTraj B ω T) (clusterPlusTraj B ω' T)) ≤ 2 := by
  classical
  let η : TrajSeq B := Function.update ω' j (ω j)
  have heq : clusterFrom B (R B 0) ω T = clusterFrom B (R B 0) η T := by
    apply clusterFrom_eq_of_exiting_prefixes B (R B 0) ω η T
    intro i hi
    by_cases hij : i = j
    · left
      subst i
      simp only [η, Function.update_self]
    · rcases h i hi hij with hsame | ⟨k, hk, hp⟩
      · left
        simpa only [η, Function.update_of_ne hij] using hsame
      right
      refine ⟨k, hk, ?_⟩
      intro n hn
      simpa only [η, Function.update_of_ne hij] using hp n hn
  have hp : clusterPlusTraj B ω T = clusterPlusTraj B η T := by
    change clusterFrom B (R B 0) ω T ∩ _ = clusterFrom B (R B 0) η T ∩ _
    rw [heq]
  rw [hp]
  apply CanonicalExchange.clusterPlusTraj_symmDiff_encard_le_two B η ω' T j
  intro i _ hij
  simp only [η, Function.update_of_ne hij]

end IdlaCyl
