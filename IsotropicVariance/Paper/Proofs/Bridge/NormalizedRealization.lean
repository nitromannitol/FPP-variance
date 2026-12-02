/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import IsotropicVariance.Paper.Proofs.Bridge.Main
public import IsotropicVariance.Infra.TimeConstant.Mean
public import Mathlib.Probability.IdentDistrib

/-!
# Normalization of the setting associated with a realization

A realization whose passage-time means have asymptotic slope one admits a normalized setting
with the same passage-time laws.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

universe u

namespace IsotropicVariance.Paper.Proofs.Bridge

/-- A normalized realization has a normalized setting with the same passage-time laws. -/
theorem exists_normalized_setting_of_realization {m : ℕ} (X : Realization.{u} m)
    (hX : Tendsto (fun t : ℝ => (∫ ω, X.TRV t ω ∂X.P) / t) atTop (𝓝 1)) :
    ∃ S : Setting.{0} m, S.IsNormalized ∧ (∀ t : ℝ, Integrable (X.TRV t) X.P) ∧
      ∀ u v : Pt m,
        AEMeasurable (fun ω => passageTime (X.ρ (X.config ω)) u v) X.P ∧
          AEMeasurable (fun ω => S.passTime ω u v) S.P ∧
            X.P.map (fun ω => passageTime (X.ρ (X.config ω)) u v) =
              S.P.map (fun ω => S.passTime ω u v) := by
  obtain ⟨S, hS⟩ := settingOfRealizationStatement_holds m X
  have hdist (t : ℝ) : IdentDistrib (X.TRV t) (S.TRV t) X.P S.P := by
    exact ⟨(hS 0 (t • e₁)).1, (hS 0 (t • e₁)).2.1, (hS 0 (t • e₁)).2.2⟩
  have hint (t : ℝ) : Integrable (X.TRV t) X.P :=
    (hdist t).integrable_iff.mpr (Infra.TimeConstant.integrable_TRV S t)
  have hmean (t : ℝ) : (∫ ω, X.TRV t ω ∂X.P) = S.mean t :=
    (hdist t).integral_eq
  refine ⟨S, ?_, hint, hS⟩
  change Tendsto (fun t : ℝ => S.mean t / t) atTop (𝓝 1)
  simpa only [hmean] using hX

end IsotropicVariance.Paper.Proofs.Bridge
