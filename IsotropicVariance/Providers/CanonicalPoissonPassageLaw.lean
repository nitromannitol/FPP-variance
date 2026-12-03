module

public import IsotropicVariance.Providers.PoissonOnProbabilitySpace
public import IsotropicVariance.Infra.Instances.PoissonRealization
public import IsotropicVariance.Infra.Instances.Passage
public import Mathlib.Probability.IdentDistrib

/-! # Canonical Poisson passage-time laws -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace IsotropicVariance.Providers

/-- The canonical standard Borel realization of a positive-intensity Poisson process. -/
noncomputable def canonicalPoissonRealization {m : ℕ} {lam : ℝ≥0} (hlam : 0 < lam)
    {ρ : Measure (Pt m) → Pt m → ℝ}
    (hρ : IsLocalDensity PoissonConfig.AgreeOn PoissonConfig.IsMovedBy ρ) :
    Paper.Realization.{0} m where
  noise := .poisson lam
  Ω := Infra.Instances.PoissonCarrier m
  P := Infra.Instances.poissonCanonicalLaw m lam
  config := Infra.Instances.poissonCarrierDecode
  isLaw := ⟨hlam, Infra.Instances.isPoissonProcess_poissonCarrierDecode m lam⟩
  ρ := ρ
  isLocalDensity := hρ

/-- A Poisson process lifts to its canonical realization with equal decoded configurations
almost everywhere, and all deterministic passage times have the same law. -/
theorem exists_canonicalPoissonRealization_lift {m : ℕ} {lam : ℝ≥0} (hlam : 0 < lam)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {η : Ω → Measure (Pt m)} (hη : IsPoissonProcess lam η P)
    {ρ : Measure (Pt m) → Pt m → ℝ}
    (hρ : IsLocalDensity PoissonConfig.AgreeOn PoissonConfig.IsMovedBy ρ) :
    let X := canonicalPoissonRealization hlam hρ
    ∃ f : Ω → X.Ω, Measurable f ∧ MeasurePreserving f P X.P ∧
      (fun ω => X.config (f ω)) =ᵐ[P] η ∧
      ∀ u v : Pt m, IdentDistrib (fun ω => passageTime (ρ (η ω)) u v)
        (fun c => passageTime (X.ρ (X.config c)) u v) P X.P := by
  obtain ⟨f, hf, hmp, hdecode⟩ := Infra.Instances.exists_poissonCarrier_lift hη
  refine ⟨f, hf, hmp, hdecode, fun u v => ?_⟩
  let X := canonicalPoissonRealization hlam hρ
  have hmeas : AEMeasurable (fun c => passageTime (X.ρ (X.config c)) u v) X.P :=
    Infra.Instances.realization_passageTime_aemeasurable X u v
  have hcanon : HasLaw (fun c => passageTime (X.ρ (X.config c)) u v)
      (X.P.map fun c => passageTime (X.ρ (X.config c)) u v) X.P := ⟨hmeas, rfl⟩
  have heq : (fun ω => passageTime (ρ (η ω)) u v) =ᵐ[P]
      ((fun c => passageTime (X.ρ (X.config c)) u v) ∘ f) := by
    filter_upwards [hdecode] with ω hω
    exact congrArg (fun ν => passageTime (ρ ν) u v) hω.symm
  have hlaw := (hcanon.comp hmp.hasLaw).congr heq
  exact ⟨hlaw.aemeasurable, hmeas, hlaw.map_eq⟩

end IsotropicVariance.Providers
