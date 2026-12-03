/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import IsotropicVariance.Paper.Defs.Model
public import IsotropicVariance.Infra.TimeConstant.SettingBounds

/-! # Scaling a concrete realization

Positive division of the local density preserves the noise, sample space and its law, and scales
passage times by the same factor.
-/

@[expose] public section

universe u

namespace IsotropicVariance.Paper.Realization

/-- Divide the density of a realization by a positive constant. -/
noncomputable def rescale {m : ℕ} (X : Realization.{u} m) (c : ℝ) (hc : 0 < c) :
    Realization.{u} m :=
  { X with
    ρ := fun ν x => X.ρ ν x / c
    isLocalDensity := by
      refine ⟨X.isLocalDensity.measurable.div_const c, ?_, ?_, ?_⟩
      · intro x ν ν' h
        rw [X.isLocalDensity.determined x ν ν' h]
      · obtain ⟨a, b, ha, hab⟩ := X.isLocalDensity.bounds
        exact ⟨a / c, b / c, div_pos ha hc, fun ν x =>
          ⟨div_le_div_of_nonneg_right (hab ν x).1 hc.le,
            div_le_div_of_nonneg_right (hab ν x).2 hc.le⟩⟩
      · intro g hg ν ν' h x
        rw [X.isLocalDensity.covariant g hg ν ν' h x] }

/-- Passage times in the scaled realization are divided by the same constant. -/
theorem rescale_passageTime {m : ℕ} (X : Realization.{u} m) {c : ℝ} (hc : 0 < c)
    (ω : X.Ω) (x y : Pt m) :
    passageTime ((rescale X c hc).ρ ((rescale X c hc).config ω)) x y =
      passageTime (X.ρ (X.config ω)) x y / c := by
  change passageTime (fun z => X.ρ (X.config ω) z / c) x y =
    passageTime (X.ρ (X.config ω)) x y / c
  simp only [← Infra.TimeConstant.passage_eq_surface]
  exact Infra.TimeConstant.passage_div _ hc x y

/-- Directional passage times scale pointwise on the original sample space. -/
theorem rescale_TRV {m : ℕ} (X : Realization.{u} m) {c : ℝ} (hc : 0 < c)
    (t : ℝ) (ω : X.Ω) : (rescale X c hc).TRV t ω = X.TRV t ω / c :=
  rescale_passageTime X hc ω 0 (t • e₁)

end IsotropicVariance.Paper.Realization
