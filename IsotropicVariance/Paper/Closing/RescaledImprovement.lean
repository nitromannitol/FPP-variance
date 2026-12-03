/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import IsotropicVariance.Infra.TimeConstant.RealizationLimit
public import IsotropicVariance.Paper.Closing.ImprovementRealization

/-! # Improvement for a rescaled realization

A concrete realization can be normalized by its positive directional mean slope,
after which its passage times satisfy the full-range improvement proposition.
-/

@[expose] public section

open MeasureTheory Filter Topology

universe u

namespace IsotropicVariance.Paper.Closing

/-- The positive mean slope normalizes the density and passage times of the original
realization, and the normalized passage times satisfy the improvement proposition. -/
theorem improvement_of_rescaled_realization {m : ℕ} (h : 1 ≤ m)
    (X : Realization.{u} m) :
    ∃ μ : ℝ, ∃ hμ : 0 < μ,
      (∀ t : ℝ, Integrable (X.TRV t) X.P) ∧
      Tendsto (fun t : ℝ => (∫ ω, X.TRV t ω ∂X.P) / t) atTop (𝓝 μ) ∧
      (∀ ν x, (X.rescale μ hμ).ρ ν x = X.ρ ν x / μ) ∧
      (∀ t : ℝ, ∀ ω : X.Ω, (X.rescale μ hμ).TRV t ω = X.TRV t ω / μ) ∧
      (∀ t : ℝ, Integrable ((X.rescale μ hμ).TRV t) X.P) ∧
      Tendsto (fun t : ℝ => (∫ ω, (X.rescale μ hμ).TRV t ω ∂X.P) / t)
        atTop (𝓝 1) ∧
      ∃ K : ℕ, 10 ≤ K ∧ ∃ N₀ : ℝ, 2 ≤ N₀ ∧ ∀ A N : ℝ, 1 ≤ A → N₀ ≤ N →
        (∀ s : ℝ, 1 ≤ s → s ≤ N / 2 →
          Cited.IsOs X.P 1 (Q K A s) (fun ω => |(X.rescale μ hμ).TRV s ω - s|)) →
        Cited.IsOs X.P 1 (Q K A N / 2) (fun ω => |(X.rescale μ hμ).TRV N ω - N|) := by
  obtain ⟨μ, hμ, hint, hlim, hscaledint, hscaledlim⟩ := X.exists_positive_mean_slope
  refine ⟨μ, hμ, hint, hlim, fun _ _ => rfl, Realization.rescale_TRV X hμ,
    hscaledint, hscaledlim, ?_⟩
  exact improvement_of_realization h (X.rescale μ hμ) hscaledlim

end IsotropicVariance.Paper.Closing
