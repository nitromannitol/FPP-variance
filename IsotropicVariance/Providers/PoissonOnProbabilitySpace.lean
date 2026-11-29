/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import IsotropicVariance.Providers.LintegralExpPassageTimeLeOfIsPoissonProcess
import IsotropicVariance.Infra.Instances.PoissonRealization
import IsotropicVariance.Infra.Instances.Passage
import IsotropicVariance.Paper.Proofs.Induction.Tools

/-!
# Passage-time moments on the canonical Poisson carrier

A Poisson process lifts to the canonical carrier up to a null set. The lift
preserves the passage-time laws, so the bound and time constant computed on
the carrier apply to the original process.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace IsotropicVariance.Providers

/-- The exponential passage-time bound for a Poisson process on a probability space. -/
theorem lintegral_exp_passageTime_le_of_isPoissonProcess_on_measureSpace
    {m : ℕ} (hm : 1 ≤ m) {lam : ℝ≥0} (hlam : 0 < lam) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {η : Ω → Measure (Pt m)}
    (hη : IsPoissonProcess lam η P) {ρ : Measure (Pt m) → Pt m → ℝ}
    (hρ : IsLocalDensity PoissonConfig.AgreeOn PoissonConfig.IsMovedBy ρ) :
    ∃ μ : ℝ, Tendsto (fun t : ℝ => t⁻¹ * ∫ ω, passageTime (ρ (η ω)) 0 (t • e₁) ∂P) atTop
        (𝓝 μ) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 < C ∧ ∀ x : Pt m, 1 ≤ ‖x‖ →
        AEMeasurable (fun ω => passageTime (ρ (η ω)) 0 x) P ∧
          ∫⁻ ω, ENNReal.ofReal (Real.exp
              (|passageTime (ρ (η ω)) 0 x - μ * ‖x‖| / (C * ‖x‖ ^ ((1 - ε) / 2)))) ∂P ≤ 2 := by
  obtain ⟨f, _, hf, hdecode⟩ := Infra.Instances.exists_poissonCarrier_lift hη
  let Q := Infra.Instances.poissonCanonicalLaw m lam
  let decode := Infra.Instances.poissonCarrierDecode (m := m)
  have hQ : IsPoissonProcess lam decode Q :=
    Infra.Instances.isPoissonProcess_poissonCarrierDecode m lam
  let X : Paper.Realization m :=
    { noise := .poisson lam, Ω := Infra.Instances.PoissonCarrier m, P := Q,
      config := decode, isLaw := ⟨hlam, hQ⟩, ρ := ρ, isLocalDensity := hρ }
  have hMeas (x : Pt m) : AEMeasurable (fun c => passageTime (ρ (decode c)) 0 x) Q :=
    Infra.Instances.realization_passageTime_aemeasurable X 0 x
  have hLaw (x : Pt m) :
      HasLaw (fun ω => passageTime (ρ (η ω)) 0 x)
        (Q.map fun c => passageTime (ρ (decode c)) 0 x) P := by
    have hcanon : HasLaw (fun c => passageTime (ρ (decode c)) 0 x)
        (Q.map fun c => passageTime (ρ (decode c)) 0 x) Q := ⟨hMeas x, rfl⟩
    apply (hcanon.comp hf.hasLaw).congr
    filter_upwards [hdecode] with ω hω
    exact congrArg (fun ν => passageTime (ρ ν) 0 x) hω.symm
  obtain ⟨μ, hμ, ε, hε, C, hC, hbound⟩ :=
    lintegral_exp_passageTime_le_of_isPoissonProcess hm hlam hQ hρ
  refine ⟨μ, hμ.congr (fun t => ?_), ε, hε, C, hC, fun x hx => ?_⟩
  · exact congrArg (t⁻¹ * ·) (Paper.Proofs.Induction.integral_eq_of_map_eq
      (hLaw (t • e₁)).aemeasurable (hMeas (t • e₁)) (hLaw (t • e₁)).map_eq).symm
  · let θ := C * ‖x‖ ^ ((1 - ε) / 2)
    let F : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.exp (|y - μ * ‖x‖| / θ))
    have hF : Measurable F := by
      dsimp [F]
      fun_prop
    refine ⟨(hLaw x).aemeasurable, ?_⟩
    calc
      ∫⁻ ω, F (passageTime (ρ (η ω)) 0 x) ∂P =
          ∫⁻ c, F (passageTime (ρ (decode c)) 0 x) ∂Q :=
        Paper.Proofs.Induction.lintegral_comp_eq_of_map_eq
          (hLaw x).aemeasurable (hMeas x) (hLaw x).map_eq hF
      _ ≤ 2 := (hbound x hx).2

end IsotropicVariance.Providers
