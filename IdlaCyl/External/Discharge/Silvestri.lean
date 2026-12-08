module

public import IdlaCyl.Support.Silvestri.SeedSizedLadder

@[expose] public section

/-!
# Discharge of Silvestri's Proposition 2

The finite ladder in `silvestri_prop2_all_bases` gives the confidence bound on
every manuscript base. Taking the cutoff to be zero supplies the proposition
used by the registered results.
-/

namespace IdlaCyl.External

-- FROZEN-STATEMENT-BEGIN
theorem silvestri_prop2_proved : silvestri_prop2
-- FROZEN-STATEMENT-END
    := by
  intro m
  obtain ⟨J, hJ, hprob⟩ := silvestri_prop2_all_bases m
  refine ⟨J, hJ, ?_⟩
  intro γ hγ
  obtain ⟨b, hb, hbound⟩ := hprob γ hγ
  exact ⟨b, hb, 0, fun B _ => hbound B⟩

end IdlaCyl.External
