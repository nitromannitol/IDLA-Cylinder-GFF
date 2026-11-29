import Mathlib

/-!
Compatibility for the cited input `IdlaCyl/External/SilvestriProp2.lean`, whose frozen statement block
(and with it the proof term of `silvestriProcessLaw_isProbability`) calls
`Measure.isProbabilityMeasure_map`.  Mathlib replaced that lemma by `Measure.isProbabilityMeasure_map_iff`;
this restores it with the same hypotheses, so that the frozen bytes stay as they are.
-/

namespace MeasureTheory.Measure

theorem isProbabilityMeasure_map {α β : Type*} {_ : MeasurableSpace α} {_ : MeasurableSpace β}
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : AEMeasurable f μ) :
    IsProbabilityMeasure (μ.map f) :=
  (isProbabilityMeasure_map_iff hf).2 inferInstance

end MeasureTheory.Measure
