/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import IsotropicVariance.Paper.Closing.OverviewModulus
public import IsotropicVariance.Paper.Closing.OverviewShortProfiles
public import IsotropicVariance.Paper.Proofs.Modulus.SmallFamily

/-!
# Small-pair covers for the overview modulus

The near and far short pairs have slope at most `3 / 2` when the long pair has slope at most one
and the grid fits in one quarter of the cut distance. The same grid covers the cut points of
localized curves.
-/

@[expose] public section

open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace

universe u

namespace IsotropicVariance.Paper.Closing

open Cited Infra.Os Infra.Slab Proofs.Modulus
open IsotropicVariance.Paper.Proofs.Responses (transverseIntegerPoint)

variable {m : ℕ}

/-- The offsets of the near and far pairs are at most `3κn/2`. -/
lemma overview_small_offset_le {p : CubePair m} {κn σ : ℝ} {L : ℕ} (hn : 0 < p.dist)
    (hoff : ‖p.offset‖ ≤ p.dist) (hκ0 : 0 < κn) (hσ : 0 ≤ σ)
    (hσL : σ * (Real.sqrt m * L) ≤ κn / 4) {a a' : Fin m → ℤ} (ha : a ∈ box m L)
    (ha' : a' ∈ box m L) :
    ‖(nearCenter p κn + σ • transverseIntegerPoint a') - σ • transverseIntegerPoint a‖ ≤ 3 / 2 * κn ∧
      ‖(p.offset + σ • transverseIntegerPoint a) -
          (farCenter p κn + σ • transverseIntegerPoint a')‖ ≤ 3 / 2 * κn := by
  have hc : ‖nearCenter p κn‖ ≤ κn := by
    rw [nearCenter, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc κn / p.dist * ‖p.offset‖ ≤ κn / p.dist * p.dist :=
          mul_le_mul_of_nonneg_left hoff (by positivity)
      _ = κn := by field_simp
  have hb : ∀ b ∈ box m L, ‖σ • transverseIntegerPoint b‖ ≤ κn / 4 := by
    intro b hb
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hσ]
    exact (mul_le_mul_of_nonneg_left (norm_intVec_le hb) hσ).trans hσL
  have hfar : (p.offset + σ • transverseIntegerPoint a) -
      (farCenter p κn + σ • transverseIntegerPoint a') =
      (nearCenter p κn + σ • transverseIntegerPoint a) - σ • transverseIntegerPoint a' := by
    have : farCenter p κn = p.offset - nearCenter p κn := by
      rw [farCenter, nearCenter, show (p.dist - κn) / p.dist = 1 - κn / p.dist by
        field_simp, sub_smul, one_smul]
    rw [this]
    abel
  have ha1 := hb a ha
  have ha2 := hb a' ha'
  constructor
  · calc ‖(nearCenter p κn + σ • transverseIntegerPoint a') - σ • transverseIntegerPoint a‖ ≤
          ‖nearCenter p κn + σ • transverseIntegerPoint a'‖ + ‖σ • transverseIntegerPoint a‖ :=
            norm_sub_le _ _
      _ ≤ ‖nearCenter p κn‖ + ‖σ • transverseIntegerPoint a'‖ + ‖σ • transverseIntegerPoint a‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ 3 / 2 * κn := by linarith only [hc, ha1, ha2]
  · rw [hfar]
    calc ‖(nearCenter p κn + σ • transverseIntegerPoint a) - σ • transverseIntegerPoint a'‖ ≤
          ‖nearCenter p κn + σ • transverseIntegerPoint a‖ + ‖σ • transverseIntegerPoint a'‖ :=
            norm_sub_le _ _
      _ ≤ ‖nearCenter p κn‖ + ‖σ • transverseIntegerPoint a‖ + ‖σ • transverseIntegerPoint a'‖ := by
          gcongr; exact norm_add_le _ _
      _ ≤ 3 / 2 * κn := by linarith only [hc, ha1, ha2]



/-- The four whole-space and thin-slab profiles of each small pair obey the same bound. -/
lemma overview_isOs_smallFamily (X : Setting m) (b : ℝ) {p : CubePair m} {κn σ Wκ θ : ℝ} {L : ℕ}
    (hn : 0 < p.dist) (hoff : ‖p.offset‖ ≤ p.dist) (hκ0 : 0 < κn) (hσ : 0 ≤ σ)
    (hσW : σ ≤ 4 * Wκ) (hσL : σ * (Real.sqrt m * L) ≤ κn / 4)
    (hprof : ∀ q : CubePair m, q.IsAdmissible κn Wκ (3 / 2) →
      IsOs X.P 1 θ (fun ω => pairSup (X.passTime ω) q.first q.second) ∧
        IsOs X.P 1 θ (fun ω => pairSup (X.slabTime b q.slab ω) q.first q.second)) :
    ∀ q ∈ smallIndex m L, IsOs X.P 1 θ (smallFamily X b p κn σ q) := by
  rintro ⟨i, a, a'⟩ hq
  obtain ⟨-, hq2⟩ := Finset.mem_product.mp hq
  obtain ⟨ha, ha'⟩ := Finset.mem_product.mp hq2
  have hnear := (overview_small_offset_le hn hoff hκ0 hσ hσL ha ha').1
  have hfar := (overview_small_offset_le hn hoff hκ0 hσ hσL ha' ha).2
  have hN : (nearPair p κn σ (nearCenter p κn) a a').IsAdmissible κn Wκ (3 / 2) := by
    refine ⟨rfl, hσ, hσW, hσ, hσW, ?_⟩
    exact (div_le_iff₀ hκ0).2 hnear
  have hF : (farPair p κn σ (farCenter p κn) a a').IsAdmissible κn Wκ (3 / 2) := by
    refine ⟨rfl, hσ, hσW, hσ, hσW, ?_⟩
    exact (div_le_iff₀ hκ0).2 hfar
  have hN' := hprof _ hN
  have hF' := hprof _ hF
  fin_cases i
  · exact hN'.1
  · exact hN'.2
  · exact hF'.1
  · exact hF'.2

/-- The small-pair family bound at the short scales of the profile theorem. -/
theorem overview_smallFamily_profiles :
    ∀ (m : ℕ), 1 ≤ m → ∀ X : Setting.{u} m, X.IsNormalized → ∀ b : ℝ, X.IsUpperBound b →
      ∀ Cstar : ℝ, 0 < Cstar → ∃ C : ℝ, 0 < C ∧ ∀ c₁ : ℝ, 0 < c₁ → ∀ K : ℕ,
        ∃ N₀ : ℝ, ∀ A N : ℝ, N₀ ≤ N → Standing X Cstar K A N → ∀ s : ℝ,
          c₁ * N ≤ s → s ≤ N / 4 → ∀ p : CubePair m, 0 < p.dist → ‖p.offset‖ ≤ p.dist →
            ∀ (σ : ℝ) (L : ℕ), 0 ≤ σ → σ ≤ 4 * W K A s →
              σ * (Real.sqrt m * L) ≤ s / 4 →
              ∀ q ∈ smallIndex m L,
                IsOs X.P 1 (C * Q K A s) (smallFamily X b p s σ q) := by
  intro m hm X hX b hb Cstar hCstar
  obtain ⟨C, hC, hprof⟩ := overview_short_profiles m hm X hX b hb Cstar hCstar
  refine ⟨C, hC, fun c₁ hc₁ K => ?_⟩
  obtain ⟨N₀, hN₀⟩ := hprof c₁ hc₁ K
  refine ⟨N₀, fun A N hN hS s hs hsN p hn hoff σ L hσ hσW hσL => ?_⟩
  have hNpos : 0 < N := by
    obtain ⟨_, _, hN2, _, _⟩ := hS
    linarith only [hN2]
  have hspos : 0 < s := (mul_pos hc₁ hNpos).trans_le hs
  exact overview_isOs_smallFamily X b hn hoff hspos hσ hσW hσL
    (fun q hq => hN₀ A N hN hS s hs hsN q hq)

/-- A near cut point of a localized curve and an endpoint belong to a near pair in the grid. -/
theorem overview_near_mem_smallIndex {p : CubePair m} {κn σ lam : ℝ} {L : ℕ}
    (hn : 0 < p.dist) (hoff : ‖p.offset‖ ≤ p.dist) (h1 : 0 ≤ p.side₁) (h2 : 0 ≤ p.side₂)
    (hσ : 0 < σ) (hLu : Real.sqrt m * (p.side₁ / 2) / σ + 1 / 2 ≤ L)
    (hLx : (2 * lam + Real.sqrt m * ((p.side₁ + p.side₂) / 2)) / σ + 1 / 2 ≤ L)
    {u u₁ v x : Pt m} (hu : u ∈ p.first) (hu₁ : u₁ ∈ p.first) (hv : v ∈ p.second)
    (hx : slabCoord p.slab x = κn) (hdev : infDist x (segment ℝ u v) ≤ lam) :
    ∃ a b : Fin m → ℤ, (0, (a, b)) ∈ smallIndex m L ∧
      u₁ ∈ (nearPair p κn σ (nearCenter p κn) a b).first ∧
      x ∈ (nearPair p κn σ (nearCenter p κn) a b).second := by
  have hxt : ‖Pt.tr (p.motion.symm x) - nearCenter p κn‖ ≤
      2 * lam + Real.sqrt m * ((p.side₁ + p.side₂) / 2) := by
    exact overview_transverse_near_segment hn hoff h1 h2 hu hv hdev hx
  obtain ⟨a, b, ha, hb, hu', hx'⟩ := near_mem hσ h1 hLu hLx hu₁ hx hxt
  exact ⟨a, b, mem_smallIndex 0 ha hb, hu', hx'⟩

/-- A far cut point of a localized curve and an endpoint belong to a far pair in the grid. -/
theorem overview_far_mem_smallIndex {p : CubePair m} {κn σ lam : ℝ} {L : ℕ}
    (hn : 0 < p.dist) (hoff : ‖p.offset‖ ≤ p.dist) (h1 : 0 ≤ p.side₁) (h2 : 0 ≤ p.side₂)
    (hσ : 0 < σ) (hLv : Real.sqrt m * (p.side₂ / 2) / σ + 1 / 2 ≤ L)
    (hLy : (2 * lam + Real.sqrt m * ((p.side₁ + p.side₂) / 2)) / σ + 1 / 2 ≤ L)
    {u v v₁ y : Pt m} (hu : u ∈ p.first) (hv : v ∈ p.second) (hv₁ : v₁ ∈ p.second)
    (hy : slabCoord p.slab y = p.dist - κn) (hdev : infDist y (segment ℝ u v) ≤ lam) :
    ∃ b a : Fin m → ℤ, (2, (b, a)) ∈ smallIndex m L ∧
      y ∈ (farPair p κn σ (farCenter p κn) b a).first ∧
      v₁ ∈ (farPair p κn σ (farCenter p κn) b a).second := by
  have hyt : ‖Pt.tr (p.motion.symm y) - farCenter p κn‖ ≤
      2 * lam + Real.sqrt m * ((p.side₁ + p.side₂) / 2) := by
    exact overview_transverse_near_segment hn hoff h1 h2 hu hv hdev hy
  obtain ⟨b, a, hb, ha, hy', hv'⟩ := far_mem hσ h2 hLv hLy hy hyt hv₁
  exact ⟨b, a, mem_smallIndex 2 hb ha, hy', hv'⟩

end IsotropicVariance.Paper.Closing
