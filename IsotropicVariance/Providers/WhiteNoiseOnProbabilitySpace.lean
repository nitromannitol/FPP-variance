/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import IsotropicVariance.Providers.LintegralExpPassageTimeLeOfIsWhiteNoise
public import IsotropicVariance.Statements.Density.ConvolutionDensity
import IsotropicVariance.Infra.Example.LocalDensity
import IsotropicVariance.Infra.Instances.DistributionCoding
import IsotropicVariance.Infra.Instances.Passage
import IsotropicVariance.Paper.Proofs.Bridge.White

/-!
# Passage-time moments on the law of the white-noise configuration

The law of the configuration is a probability measure on a standard Borel
space. Applying the white-noise bound on that space and transporting the
integrals gives the bound on the original probability space.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped NNReal ENNReal Topology Distributions

namespace IsotropicVariance.Providers

/-- The exponential passage-time bound for Gaussian white noise on a
probability space. The standard Borel configuration space supplies the
measurability of the passage times. -/
theorem lintegral_exp_passageTime_le_of_isWhiteNoise_on_measureSpace
    {m : ℕ} (hm : 1 ≤ m) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → WhiteNoiseConfig (Pt m)} (hW : IsWhiteNoise W P)
    {ρ : WhiteNoiseConfig (Pt m) → Pt m → ℝ}
    (hρ : IsLocalDensity WhiteNoiseConfig.AgreeOn WhiteNoiseConfig.IsMovedBy ρ) :
    ∃ μ : ℝ, Tendsto (fun t : ℝ => t⁻¹ * ∫ ω, passageTime (ρ (W ω)) 0 (t • e₁) ∂P) atTop
        (𝓝 μ) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 < C ∧ ∀ x : Pt m, 1 ≤ ‖x‖ →
        AEMeasurable (fun ω => passageTime (ρ (W ω)) 0 x) P ∧
          ∫⁻ ω, ENNReal.ofReal (Real.exp
              (|passageTime (ρ (W ω)) 0 x - μ * ‖x‖| / (C * ‖x‖ ^ ((1 - ε) / 2)))) ∂P ≤ 2 := by
  let Q := P.map W
  let : StandardBorelSpace (WhiteNoiseConfig (Pt m)) :=
    Infra.Instances.standardBorel_whiteNoiseConfig
  let : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff hW.1.aemeasurable).2 inferInstance
  have hQ : IsWhiteNoise (id : WhiteNoiseConfig (Pt m) → _) Q :=
    Paper.Proofs.Bridge.isWhiteNoise_id_map hW
  let X : Paper.Realization m :=
    { noise := .white, Ω := WhiteNoiseConfig (Pt m), P := Q, config := id, isLaw := hQ,
      ρ := ρ, isLocalDensity := hρ }
  have hMeas (x : Pt m) : AEMeasurable (fun ω => passageTime (ρ ω) 0 x) Q :=
    Infra.Instances.realization_passageTime_aemeasurable X 0 x
  obtain ⟨μ, hμ, ε, hε, C, hC, hbound⟩ :=
    lintegral_exp_passageTime_le_of_isWhiteNoise hm hQ hρ
  refine ⟨μ, hμ.congr (fun t => ?_), ε, hε, C, hC, fun x hx => ?_⟩
  · exact congrArg (t⁻¹ * ·)
      (integral_map hW.1.aemeasurable (hMeas (t • e₁)).aestronglyMeasurable)
  · let θ := C * ‖x‖ ^ ((1 - ε) / 2)
    let F : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.exp (|y - μ * ‖x‖| / θ))
    have hF : Measurable F := by
      dsimp [F]
      fun_prop
    refine ⟨(hMeas x).comp_measurable hW.1, ?_⟩
    calc
      ∫⁻ ω, F (passageTime (ρ (W ω)) 0 x) ∂P =
          ∫⁻ ω, F (passageTime (ρ ω) 0 x) ∂Q :=
        (lintegral_map' (hF.comp_aemeasurable (hMeas x)) hW.1.aemeasurable).symm
      _ ≤ 2 := (hbound x hx).2

/-- The exponential passage-time bound for a convolution density on a probability space. -/
theorem lintegral_exp_passageTime_le_on_measureSpace {m : ℕ} (hm : 1 ≤ m)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → WhiteNoiseConfig (Pt m)} (hW : IsWhiteNoise W P)
    (χ : 𝓓((⊤ : Opens (Pt m)), ℝ)) (hχ_radial : ∀ x y : Pt m, ‖x‖ = ‖y‖ → χ x = χ y)
    (hχ_support : tsupport ⇑χ ⊆ Metric.closedBall 0 1) (ψ : ℝ → ℝ) (hψ : Continuous ψ)
    (a b : ℝ) (ha : 0 < a) (hψ_bounds : ∀ r, a ≤ ψ r ∧ ψ r ≤ b) :
    ∃ μ : ℝ, Tendsto (fun t : ℝ =>
        t⁻¹ * ∫ ω, passageTime (convolutionDensity χ ψ (W ω)) 0 (t • e₁) ∂P) atTop (𝓝 μ) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 < C ∧ ∀ x : Pt m, 1 ≤ ‖x‖ →
        AEMeasurable (fun ω => passageTime (convolutionDensity χ ψ (W ω)) 0 x) P ∧
          ∫⁻ ω, ENNReal.ofReal (Real.exp
              (|passageTime (convolutionDensity χ ψ (W ω)) 0 x - μ * ‖x‖| /
                (C * ‖x‖ ^ ((1 - ε) / 2)))) ∂P ≤ 2 :=
  lintegral_exp_passageTime_le_of_isWhiteNoise_on_measureSpace hm hW
    (Infra.Example.isLocalDensity_convolutionDensity χ hχ_radial hχ_support ψ hψ a b ha hψ_bounds)

end IsotropicVariance.Providers
