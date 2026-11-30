/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import IsotropicVariance.Paper.Proofs.Modulus.ModulusCover

/-!
# Transverse positions for the overview modulus

A point near a segment joining the endpoint cubes has a controlled transverse position when the
centers have slope at most one.
-/

@[expose] public section

open MeasureTheory Set Metric
open scoped RealInnerProductSpace

namespace IsotropicVariance.Paper.Closing

open Proofs Proofs.Modulus

variable {m : ℕ}

/-- A point near a segment between the cubes lies near the interpolated transverse center. -/
theorem overview_transverse_near_segment {p : CubePair m} (hn : 0 < p.dist)
    (hoff : ‖p.offset‖ ≤ p.dist) (h1 : 0 ≤ p.side₁) (h2 : 0 ≤ p.side₂)
    {u v x : Pt m} (hu : u ∈ p.first) (hv : v ∈ p.second) {lam ℓ₀ : ℝ}
    (hx : infDist x (segment ℝ u v) ≤ lam) (hℓ₀ : Pt.lon (p.motion.symm x) = ℓ₀) :
    ‖Pt.tr (p.motion.symm x) - (ℓ₀ / p.dist) • p.offset‖ ≤
      2 * lam + Real.sqrt m * ((p.side₁ + p.side₂) / 2) := by
  obtain ⟨hu0, hu1⟩ := frame_first hu
  obtain ⟨hv0, hv1⟩ := frame_second hv
  set g := p.motion.symm with hg
  obtain ⟨s, hs, hd⟩ := (isCompact_segment' u v).exists_infDist_eq_dist
    ⟨u, left_mem_segment ℝ u v⟩ x
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hs
  have hxs : dist x (a • u + b • v) ≤ lam := hd ▸ hx
  have hgs : g (a • u + b • v) = a • g u + b • g v :=
    Convex.combo_affine_apply (f := g.toAffineEquiv.toAffineMap) hab
  have hdist : ‖g x - (a • g u + b • g v)‖ ≤ lam := by
    rw [← hgs, ← dist_eq_norm, g.dist_map]; exact hxs
  have hlon : |ℓ₀ - b * p.dist| ≤ lam := by
    have := Profiles.abs_lon_le_norm (g x - (a • g u + b • g v))
    rw [Pt.lon_sub, Pt.lon_add, Pt.lon_smul, Pt.lon_smul, hℓ₀, hu0, hv0] at this
    simp only [mul_zero, zero_add] at this
    exact this.trans hdist
  have htr_u : ‖Pt.tr (g u)‖ ≤ Real.sqrt m * (p.side₁ / 2) :=
    Profiles.norm_le_of_abs_le (by positivity) hu1
  have htr_v : ‖Pt.tr (g v) - p.offset‖ ≤ Real.sqrt m * (p.side₂ / 2) :=
    Profiles.norm_le_of_abs_le (by positivity) fun k => by simpa using hv1 k
  have hid : Pt.tr (g x) - (ℓ₀ / p.dist) • p.offset =
      (Pt.tr (g x) - Pt.tr (a • g u + b • g v)) + (a • Pt.tr (g u) +
        b • (Pt.tr (g v) - p.offset)) + ((b - ℓ₀ / p.dist) • p.offset) := by
    simp only [Pt.tr_add, Pt.tr_smul, smul_sub, sub_smul]
    abel
  rw [hid]
  have e1 : ‖Pt.tr (g x) - Pt.tr (a • g u + b • g v)‖ ≤ lam := by
    rw [← Pt.tr_sub]; exact (Profiles.norm_tr_le_norm _).trans hdist
  have e2 : ‖a • Pt.tr (g u) + b • (Pt.tr (g v) - p.offset)‖ ≤
      Real.sqrt m * ((p.side₁ + p.side₂) / 2) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha,
      abs_of_nonneg hb]
    have ha1 : a ≤ 1 := by linarith
    have hb1 : b ≤ 1 := by linarith
    have k1 := mul_le_of_le_one_left (norm_nonneg (Pt.tr (g u))) ha1
    have k2 := mul_le_of_le_one_left (norm_nonneg (Pt.tr (g v) - p.offset)) hb1
    have k3 : Real.sqrt m * ((p.side₁ + p.side₂) / 2) =
        Real.sqrt m * (p.side₁ / 2) + Real.sqrt m * (p.side₂ / 2) := by ring
    linarith
  have e3 : ‖(b - ℓ₀ / p.dist) • p.offset‖ ≤ lam := by
    rw [norm_smul, Real.norm_eq_abs]
    have h3 : |b - ℓ₀ / p.dist| ≤ lam / p.dist := by
      rw [show b - ℓ₀ / p.dist = -(ℓ₀ - b * p.dist) / p.dist by field_simp; ring, abs_div,
        abs_neg, abs_of_pos hn]
      exact div_le_div_of_nonneg_right hlon hn.le
    calc |b - ℓ₀ / p.dist| * ‖p.offset‖ ≤ lam / p.dist * p.dist :=
          mul_le_mul h3 hoff (norm_nonneg _) (by
            have : 0 ≤ lam := infDist_nonneg.trans hx; positivity)
      _ = lam := by field_simp
  calc _ ≤ ‖Pt.tr (g x) - Pt.tr (a • g u + b • g v) + (a • Pt.tr (g u) +
        b • (Pt.tr (g v) - p.offset))‖ + ‖(b - ℓ₀ / p.dist) • p.offset‖ := norm_add_le _ _
    _ ≤ (lam + Real.sqrt m * ((p.side₁ + p.side₂) / 2)) + lam :=
        add_le_add ((norm_add_le _ _).trans (add_le_add e1 e2)) e3
    _ = 2 * lam + Real.sqrt m * ((p.side₁ + p.side₂) / 2) := by ring

end IsotropicVariance.Paper.Closing
