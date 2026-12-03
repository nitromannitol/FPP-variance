module

public import IsotropicVariance.Infra.Instances.DistributionCoding
public import IsotropicVariance.Infra.Instances.Passage
public import IsotropicVariance.Paper.Proofs.Bridge.White
public import Mathlib.Probability.IdentDistrib

/-!
# Passage-time laws on the white-noise configuration space

A white noise on an arbitrary probability space induces a realization on the
standard Borel configuration space. Corresponding passage times have the same law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace IsotropicVariance.Providers

/-- The realization on the configuration space under the law of the given white noise. -/
noncomputable def whiteNoiseConfigurationRealization {m : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → WhiteNoiseConfig (Pt m)} (hW : IsWhiteNoise W P)
    {ρ : WhiteNoiseConfig (Pt m) → Pt m → ℝ}
    (hρ : IsLocalDensity WhiteNoiseConfig.AgreeOn WhiteNoiseConfig.IsMovedBy ρ) :
    Paper.Realization m := by
  let : StandardBorelSpace (WhiteNoiseConfig (Pt m)) :=
    Infra.Instances.standardBorel_whiteNoiseConfig
  let : IsProbabilityMeasure (P.map W) :=
    (Measure.isProbabilityMeasure_map_iff hW.1.aemeasurable).2 inferInstance
  exact { noise := .white
          Ω := WhiteNoiseConfig (Pt m)
          P := P.map W
          config := id
          isLaw := Paper.Proofs.Bridge.isWhiteNoise_id_map hW
          ρ := ρ
          isLocalDensity := hρ }

/-- The original passage time and its configuration-space counterpart have the same law. -/
theorem identDistrib_passageTime_whiteNoiseConfigurationRealization {m : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → WhiteNoiseConfig (Pt m)} (hW : IsWhiteNoise W P)
    {ρ : WhiteNoiseConfig (Pt m) → Pt m → ℝ}
    (hρ : IsLocalDensity WhiteNoiseConfig.AgreeOn WhiteNoiseConfig.IsMovedBy ρ)
    (u v : Pt m) :
    IdentDistrib (fun ω => passageTime (ρ (W ω)) u v)
      (fun ω => passageTime
        ((whiteNoiseConfigurationRealization hW hρ).ρ
          ((whiteNoiseConfigurationRealization hW hρ).config ω)) u v)
      P (whiteNoiseConfigurationRealization hW hρ).P := by
  have hT : AEMeasurable (fun ω : WhiteNoiseConfig (Pt m) => passageTime (ρ ω) u v)
      (P.map W) :=
    Infra.Instances.realization_passageTime_aemeasurable
      (whiteNoiseConfigurationRealization hW hρ) u v
  exact ⟨hT.comp_measurable hW.1, hT,
    (AEMeasurable.map_map_of_aemeasurable hT hW.1.aemeasurable).symm⟩

end IsotropicVariance.Providers
