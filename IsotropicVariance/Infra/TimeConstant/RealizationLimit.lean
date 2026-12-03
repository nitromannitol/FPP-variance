/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import IsotropicVariance.Infra.TimeConstant.RealizationNormalization
public import IsotropicVariance.Infra.TimeConstant.Limit
public import IsotropicVariance.Paper.Proofs.Bridge.Main
public import IsotropicVariance.Paper.Proofs.Induction.Tools

/-! # The time constant of a realization

The directional mean of the original realization has a positive limiting slope.
Dividing its density by that slope normalizes the mean on the same sample space.
-/

@[expose] public section

open MeasureTheory Filter Topology
universe u

namespace IsotropicVariance.Paper.Realization

/-- The directional passage means of a realization have a positive slope, and
rescaling its density by that slope gives mean slope one on the same carrier. -/
theorem exists_positive_mean_slope {m : ℕ} (X : Realization.{u} m) :
    ∃ μ : ℝ, ∃ hμ : 0 < μ,
      (∀ t : ℝ, Integrable (X.TRV t) X.P) ∧
      Tendsto (fun t : ℝ => (∫ ω, X.TRV t ω ∂X.P) / t) atTop (𝓝 μ) ∧
      (∀ t : ℝ, Integrable ((rescale X μ hμ).TRV t) (rescale X μ hμ).P) ∧
      Tendsto (fun t : ℝ =>
        (∫ ω, (rescale X μ hμ).TRV t ω ∂(rescale X μ hμ).P) / t) atTop (𝓝 1) := by
  obtain ⟨S, hS⟩ := Proofs.Bridge.settingOfRealizationStatement_holds m X
  have heq (t : ℝ) : (∫ ω, X.TRV t ω ∂X.P) = S.mean t := by
    obtain ⟨hf, hg, hlaw⟩ := hS 0 (t • e₁)
    exact Proofs.Induction.integral_eq_of_map_eq hf hg hlaw
  have hint (t : ℝ) : Integrable (X.TRV t) X.P := by
    obtain ⟨hf, hg, hlaw⟩ := hS 0 (t • e₁)
    have hs : Integrable id (S.P.map (S.TRV t)) :=
      (integrable_map_measure aestronglyMeasurable_id hg).2
        (Infra.TimeConstant.integrable_TRV S t)
    change X.P.map (X.TRV t) = S.P.map (S.TRV t) at hlaw
    rw [← hlaw] at hs
    exact (integrable_map_measure aestronglyMeasurable_id hf).1 hs
  let μ := Infra.TimeConstant.timeConstant S
  have hμ : 0 < μ := Infra.TimeConstant.timeConstant_pos S
  refine ⟨μ, hμ, hint, ?_, ?_, ?_⟩
  · simpa only [heq] using Infra.TimeConstant.tendsto_mean_div_timeConstant S
  · intro t
    change Integrable ((rescale X μ hμ).TRV t) X.P
    have hfun : (rescale X μ hμ).TRV t = fun ω => X.TRV t ω / μ :=
      funext (rescale_TRV X hμ t)
    rw [hfun]
    exact (hint t).div_const μ
  · have hlim := (Infra.TimeConstant.tendsto_mean_div_timeConstant S).div_const μ
    have hμne : μ ≠ 0 := ne_of_gt hμ
    rw [div_self hμne] at hlim
    convert hlim using 1
    funext t
    change (∫ ω, (rescale X μ hμ).TRV t ω ∂X.P) / t = S.mean t / t / μ
    simp_rw [rescale_TRV]
    rw [integral_div, heq]
    ring

end IsotropicVariance.Paper.Realization
