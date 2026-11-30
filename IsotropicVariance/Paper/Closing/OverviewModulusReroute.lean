/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import IsotropicVariance.Paper.Closing.OverviewModulusCover
public import IsotropicVariance.Paper.Proofs.Modulus.ModulusReroute

/-!
# Rerouting for the overview modulus

The pointwise modulus estimate for pairs with center slope at most one, using the original slabs
and the near and far pairs of the short-scale cover.
-/

@[expose] public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace IsotropicVariance.Paper.Closing

open Infra.Slab Infra.Os Proofs.Modulus Proofs

variable {m : ℕ}

/-- Geometric bounds for cutting a pair of slope at most one. -/
structure OverviewCutData (p : CubePair m) (κn σ lam : ℝ) (L : ℕ) : Prop where
  hn : 0 < p.dist
  hoff : ‖p.offset‖ ≤ p.dist
  h1 : 0 ≤ p.side₁
  h2 : 0 ≤ p.side₂
  hκ0 : 0 < κn
  hκ : 2 * κn ≤ p.dist
  hσ : 0 < σ
  hlam : 0 ≤ lam
  hLu : Real.sqrt m * (p.side₁ / 2) / σ + 1 / 2 ≤ L
  hLv : Real.sqrt m * (p.side₂ / 2) / σ + 1 / 2 ≤ L
  hLx : (2 * lam + Real.sqrt m * ((p.side₁ + p.side₂) / 2)) / σ + 1 / 2 ≤ L

/-- A one-sided pointwise modulus bound for a pair with center slope at most one. -/
theorem overview_modulus_one_side_phi (X : Setting m) {b : ℝ} (hb : X.IsUpperBound b) {Bd : ℝ}
    (hBd : ∀ ω x, X.ρ ω x ≤ Bd) (hBd0 : 0 ≤ Bd) {p : CubePair m} {κn σ lam R₀ δ : ℝ} {L : ℕ}
    (H : OverviewCutData p κn σ lam L) (hR₁ : Real.sqrt m * (p.side₁ / 2) ≤ R₀)
    (hR₂ : Real.sqrt m * (p.side₂ / 2) ≤ R₀) (ω : X.Ω)
    (hgood : Contracts.maxSegmentDeviation (p.slab.density b (X.ρ ω)) p.slab.set p.first
      p.second ≤ lam)
    {u u₁ v v₁ : Pt m} (hu : u ∈ p.first) (hu₁ : u₁ ∈ p.first) (hv : v ∈ p.second)
    (hv₁ : v₁ ∈ p.second) (hdu : dist u₁ u ≤ δ) (hdv : dist v₁ v ≤ δ) :
    (X.slabTime b p.slab ω u₁ v₁ - dist u₁ v₁) - (X.slabTime b p.slab ω u v - dist u v) ≤
      4 * max (smallMax X b p κn σ L ω) 0 + 3 +
        (4 * (lam + 2 * R₀) / κn * δ + 8 * R₀ / p.dist * δ) := by
  have hκ0 := H.hκ0
  have hκp : κn ≤ p.dist := by linarith only [H.hκ, hκ0]
  have hσm := Slab.measurable_density p.slab b (Profiles.measurable_ρ_apply X ω)
  have hσB : ∀ x, p.slab.density b (X.ρ ω) x ≤ b := fun x => by
    have := Slab.density_le p.slab b (hb ω) x
    rwa [max_self] at this
  have hρσ : ∀ x, X.ρ ω x ≤ p.slab.density b (X.ρ ω) x := by
    intro x
    unfold Slab.density
    split_ifs
    · exact hb ω x
    · exact le_rfl
  obtain ⟨α, β, hα, hbounds⟩ := X.bounds
  have hgood' := hgood_of_le hα
    (Proofs.Localization.le_slabDensity X hb (fun ω x => (hbounds ω x).1) p.slab ω)
    (fun u hu v hv => slabTime_le_mul_dist X hb p.slab ω hu hv) H.h1 H.h2 hgood
  obtain ⟨γ, hγ⟩ := exists_isOneOptimal_restricted hσB (convex_slab_set p.slab)
    (Profiles.cubePair_first_subset_set p H.hn.le hu)
    (Profiles.cubePair_second_subset_set p H.hn.le hv)
  obtain ⟨hγ0, hγ1, hγS, -⟩ := id hγ
  have hcu : slabCoord p.slab u = 0 := (frame_first hu).1
  have hcv : slabCoord p.slab v = p.dist := (frame_second hv).1
  obtain ⟨t₁, t₂, ht₁, ht₁₂, ht₂, hx, hy⟩ := exists_hits γ (f := slabCoord p.slab)
    (lipschitzWith_slabCoord _).continuous (by rw [hγ0, hcu]) (by rw [hγ1, hcv])
    hκ0.le (show κn ≤ p.dist - κn by linarith only [H.hκ]) (by linarith only [hκ0])
  have hgx := hgood' u hu v hv γ hγ t₁ ⟨ht₁, ht₁₂.trans ht₂⟩
  have hgy := hgood' u hu v hv γ hγ t₂ ⟨ht₁.trans ht₁₂, ht₂⟩
  have n₂ : dist u (γ.toFun t₁) - passageTime (X.ρ ω) u (γ.toFun t₁) ≤
      max (smallMax X b p κn σ L ω) 0 := by
    obtain ⟨a, d, hidx, huq, hxq⟩ := overview_near_mem_smallIndex H.hn H.hoff H.h1 H.h2
      H.hσ H.hLu H.hLx hu hu hv hx hgx
    obtain ⟨C, hC⟩ := pairBound_passTime X hBd hBd0
      (nearPair p κn σ (nearCenter p κn) a d) H.hσ.le H.hσ.le ω
    have hbound : |X.passTime ω u (γ.toFun t₁) - dist u (γ.toFun t₁)| ≤
        max (smallMax X b p κn σ L ω) 0 := by
      refine (le_pairSup hC huq hxq).trans ?_
      have he : pairSup (X.passTime ω) (nearPair p κn σ (nearCenter p κn) a d).first
          (nearPair p κn σ (nearCenter p κn) a d).second = smallFamily X b p κn σ (0, (a, d)) ω := by
        simp [smallFamily]
      rw [he]
      exact (le_smallMax X b p κn σ hidx ω).trans (le_max_left _ _)
    change |passageTime (X.ρ ω) u (γ.toFun t₁) - dist u (γ.toFun t₁)| ≤ _ at hbound
    linarith only [(abs_le.mp hbound).1]
  have f₂ : dist (γ.toFun t₂) v - passageTime (X.ρ ω) (γ.toFun t₂) v ≤
      max (smallMax X b p κn σ L ω) 0 := by
    obtain ⟨d, a, hidx, hyq, hvq⟩ := overview_far_mem_smallIndex H.hn H.hoff H.h1 H.h2
      H.hσ H.hLv H.hLx hu hv hv hy hgy
    obtain ⟨C, hC⟩ := pairBound_passTime X hBd hBd0
      (farPair p κn σ (farCenter p κn) d a) H.hσ.le H.hσ.le ω
    have hbound : |X.passTime ω (γ.toFun t₂) v - dist (γ.toFun t₂) v| ≤
        max (smallMax X b p κn σ L ω) 0 := by
      refine (le_pairSup hC hyq hvq).trans ?_
      have he : pairSup (X.passTime ω) (farPair p κn σ (farCenter p κn) d a).first
          (farPair p κn σ (farCenter p κn) d a).second = smallFamily X b p κn σ (2, (d, a)) ω := by
        simp [smallFamily]
      rw [he]
      exact (le_smallMax X b p κn σ hidx ω).trans (le_max_left _ _)
    change |passageTime (X.ρ ω) (γ.toFun t₂) v - dist (γ.toFun t₂) v| ≤ _ at hbound
    linarith only [(abs_le.mp hbound).1]
  obtain ⟨a, d, hidx, hu₁q, hxq⟩ := overview_near_mem_smallIndex H.hn H.hoff H.h1 H.h2
    H.hσ H.hLu H.hLx hu hu₁ hv hx hgx
  obtain ⟨ha, hd⟩ := Finset.mem_product.mp (Finset.mem_product.mp hidx).2
  obtain ⟨d', a', hidx', hyq, hv₁q⟩ := overview_far_mem_smallIndex H.hn H.hoff H.h1 H.h2
    H.hσ H.hLv H.hLx hu hv hv₁ hy hgy
  obtain ⟨hd', ha'⟩ := Finset.mem_product.mp (Finset.mem_product.mp hidx').2
  have hρb : ∀ y, X.ρ ω y ≤ b := hb ω
  have hsub₁ := near_slab_subset p (σ := σ) (nearCenter p κn) a d hκp
  have hsub₂ := far_slab_subset p (σ := σ) (farCenter p κn) d' a' hκp
  have hpw : 0 < p.slab.width := H.hn
  obtain ⟨π₁, hπ₁⟩ := exists_isOneOptimal_restricted (Slab.density_le _ b hρb)
    (convex_slab_set (nearPair p κn σ (nearCenter p κn) a d).slab)
    (Profiles.cubePair_first_subset_set _ hκ0.le hu₁q)
    (Profiles.cubePair_second_subset_set _ hκ0.le hxq)
  obtain ⟨π₂, hπ₂⟩ := exists_isOneOptimal_restricted (Slab.density_le _ b hρb)
    (convex_slab_set (farPair p κn σ (farCenter p κn) d' a').slab)
    (Profiles.cubePair_first_subset_set _ hκ0.le hyq)
    (Profiles.cubePair_second_subset_set _ hκ0.le hv₁q)
  have hdisp : X.slabTime b p.slab ω u₁ v₁ - X.slabTime b p.slab ω u v ≤
      X.slabTime b (nearPair p κn σ (nearCenter p κn) a d).slab ω u₁ (γ.toFun t₁) -
          passageTime (X.ρ ω) u (γ.toFun t₁) +
        (X.slabTime b (farPair p κn σ (farCenter p κn) d' a').slab ω (γ.toFun t₂) v₁ -
          passageTime (X.ρ ω) (γ.toFun t₂) v) + 3 :=
    reroute_le hσm hσB hρσ hsub₁ hsub₂ (density_le_of_subset hpw hκ0 hsub₁ hρb)
      (density_le_of_subset hpw hκ0 hsub₂ hρb) hγ ht₁ ht₁₂ ht₂ hπ₁ hπ₂
  have n₁ := near_slab_le X hb H.hσ.le hκ0.le ha hd hu₁q hxq ω
  have f₁ := far_slab_le X hb H.hσ.le hκ0.le hd' ha' hyq hv₁q ω
  have hφ := phi_terms_le H.hn hκ0 (fun q hq => (norm_sub_center₁_le H.h1 hq).trans hR₁)
    (fun q hq => (norm_sub_center₂_le H.h2 hq).trans hR₂) hu hu₁ hv hv₁ hx hy hgx hgy hdu hdv
  have hcancel := dist_terms_eq_phi_terms (axis p) u u₁ v v₁ (γ.toFun t₁) (γ.toFun t₂)
  linarith only [hdisp, n₁, n₂, f₁, f₂, hφ, hcancel]


/-- The pointwise modulus bound for pairs with center slope at most one. -/
theorem overview_modulusSup_le_phi (X : Setting m) {b : ℝ} (hb : X.IsUpperBound b) {Bd : ℝ}
    (hBd : ∀ ω x, X.ρ ω x ≤ Bd) (hBd0 : 0 ≤ Bd) {p : CubePair m} {κn σ lam R₀ δ : ℝ} {L : ℕ}
    (H : OverviewCutData p κn σ lam L) (hR₁ : Real.sqrt m * (p.side₁ / 2) ≤ R₀)
    (hR₂ : Real.sqrt m * (p.side₂ / 2) ≤ R₀) (hδ : 0 ≤ δ) (ω : X.Ω)
    (hgood : Contracts.maxSegmentDeviation (p.slab.density b (X.ρ ω)) p.slab.set p.first
      p.second ≤ lam) :
    Contracts.modulusSup (X.slabTime b p.slab ω) p.first p.second δ ≤
      4 * max (smallMax X b p κn σ L ω) 0 + 3 +
        (4 * (lam + 2 * R₀) / κn * δ + 8 * R₀ / p.dist * δ) := by
  have hR₀ : 0 ≤ R₀ := (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg H.h1 zero_le_two)).trans hR₁
  have hc : 0 ≤ 4 * max (smallMax X b p κn σ L ω) 0 + 3 +
      (4 * (lam + 2 * R₀) / κn * δ + 8 * R₀ / p.dist * δ) := by
    have := H.hκ0
    have := H.hn
    have := H.hlam
    have := le_max_right (smallMax X b p κn σ L ω) 0
    positivity
  refine Real.iSup_le (fun u => Real.iSup_le (fun u₁ => Real.iSup_le (fun v =>
    Real.iSup_le (fun v₁ => Real.iSup_le (fun hd => ?_) hc) hc) hc) hc) hc
  rw [abs_le]
  constructor
  · have := overview_modulus_one_side_phi (δ := δ) X hb hBd hBd0 H hR₁ hR₂ ω hgood u.2 u₁.2 v.2 v₁.2
      (by rw [dist_comm]; exact hd.1) (by rw [dist_comm]; exact hd.2)
    linarith only [this]
  · have := overview_modulus_one_side_phi X hb hBd hBd0 H hR₁ hR₂ ω hgood u₁.2 u.2 v₁.2 v.2 hd.1 hd.2
    linarith only [this]


end IsotropicVariance.Paper.Closing
