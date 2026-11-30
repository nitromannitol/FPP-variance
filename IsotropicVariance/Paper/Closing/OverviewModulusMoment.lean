/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import IsotropicVariance.Paper.Closing.OverviewModulusReroute
public import IsotropicVariance.Paper.Closing.Overview
public import IsotropicVariance.Paper.Proofs.Modulus.ModulusFinal

/-!
# Moment bounds for the overview modulus

Moment estimates for the endpoint modulus of pairs whose centers have slope at most one.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

universe u

namespace IsotropicVariance.Paper.Closing

open Cited Infra.Os Proofs.Modulus Proofs

variable {m : ℕ}

/-- The moment bound for an admissible grid of short pairs. -/
theorem overview_eLpNorm_modulus_phi_le (X : Setting m) {b : ℝ} (hb : X.IsUpperBound b) {CP CL γ A n : ℝ}
    {K : ℕ} {p : CubePair m} {L : ℕ} (hCP : 0 < CP) (hCL : 0 < CL) (hγ : 0 < γ)
    (hA : 1 ≤ A) (hn : 2 < n) (hp : p.IsAdmissible n (W K A n) 1)
    (H : OverviewCutData p (γ * n) (W K A (γ * n)) (γ⁻¹ * W K A n) L)
    (hσL : W K A (γ * n) * (Real.sqrt m * L) ≤ γ * n / 4)
    (hprofκ : ∀ q : CubePair m, q.IsAdmissible (γ * n) (W K A (γ * n)) (3 / 2) →
      IsOs X.P 1 (CP * Q K A (γ * n)) (fun ω => pairSup (X.passTime ω) q.first q.second) ∧
        IsOs X.P 1 (CP * Q K A (γ * n))
          (fun ω => pairSup (X.slabTime b q.slab ω) q.first q.second))
    (hprofn : IsOs X.P 1 (CP * Q K A n)
      (fun ω => pairSup (X.slabTime b p.slab ω) p.first p.second))
    (hlocn : IsOs X.P 2 CL (fun ω => (W K A n)⁻¹ *
      Contracts.maxSegmentDeviation (p.slab.density b (X.ρ ω)) p.slab.set p.first p.second))
    {k : ℕ} (hk : 1 ≤ k) :
    eLpNorm (fun ω => Contracts.modulusSup (X.slabTime b p.slab ω) p.first p.second
        (γ ^ 3 * W K A n)) k X.P ≤
      ENNReal.ofReal (4 * (momentConst 1 k * (2 / Real.log 2 * (CP * Q K A (γ * n)) *
          Real.log (2 + 4 * ((box m (L)).card : ℝ) ^ 2))) +
        (3 + (4 * (γ⁻¹ * W K A n + 2 * (2 * Real.sqrt m * W K A n)) / (γ * n) *
            (γ ^ 3 * W K A n) + 8 * (2 * Real.sqrt m * W K A n) / n * (γ ^ 3 * W K A n))) +
        2 * (momentConst 1 (2 * k) * (CP * Q K A n)) *
          (2 * Real.exp (-(γ⁻¹ / CL) ^ 2)) ^ (1 / (2 * (k : ℝ)))) := by
  have hn0 : 0 < n := by linarith only [hn]
  have hA0 : 0 < A := by linarith only [hA]
  have hh : 0 < γ ^ 3 := pow_pos hγ 3
  have hγn : 0 < γ * n := mul_pos hγ hn0
  have hWn : 0 < W K A n := Real.sqrt_pos.mpr (mul_pos hn0 (Profiles.Q_pos hA0 hn0))
  have hσ : 0 < W K A (γ * n) := Real.sqrt_pos.mpr (mul_pos hγn (Profiles.Q_pos hA0 hγn))
  have hQn := Profiles.Q_pos (K := K) hA0 hn0
  have hQγ := Profiles.Q_pos (K := K) hA0 hγn
  have hfam := overview_isOs_smallFamily X b H.hn H.hoff H.hκ0 hσ.le (by linarith only [hσ]) hσL hprofκ
  have hU := isOs_smallMax X b p (γ * n) (W K A (γ * n)) (L) (mul_pos hCP hQγ) hfam
  have hG : 0 < Real.log (2 + 4 * ((box m (L)).card : ℝ) ^ 2) :=
    Real.log_pos (by
      have := sq_nonneg ((box m (L)).card : ℝ)
      linarith only [this])
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨Bd, hBd0, hBd⟩ := Profiles.exists_upperBound X
  obtain ⟨hd, -, h1W, -, h2W, -⟩ := id hp
  have hsq := Real.sqrt_nonneg (m : ℝ)
  have hR₁ : Real.sqrt m * (p.side₁ / 2) ≤ 2 * Real.sqrt m * W K A n := by
    linarith only [mul_le_mul_of_nonneg_left h1W hsq]
  have hR₂ : Real.sqrt m * (p.side₂ / 2) ≤ 2 * Real.sqrt m * W K A n := by
    linarith only [mul_le_mul_of_nonneg_left h2W hsq]
  have hδ : 0 ≤ γ ^ 3 * W K A n := mul_nonneg hh.le hWn.le
  have hZm : AEMeasurable (fun ω => Contracts.modulusSup (X.slabTime b p.slab ω) p.first p.second
      (γ ^ 3 * W K A n)) X.P :=
    Localization.aemeasurable_modulusSup_slabTime X hb p.slab
      (Profiles.isCompact_of_isRectBox (Profiles.cubePair_isRectBox_first p H.h1))
      (Profiles.isCompact_of_isRectBox (Profiles.cubePair_isRectBox_second p H.h2))
      (Profiles.cubePair_first_subset_set p H.hn.le) (Profiles.cubePair_second_subset_set p H.hn.le)
      _
  have hc : 0 ≤ 3 + (4 * (γ⁻¹ * W K A n + 2 * (2 * Real.sqrt m * W K A n)) / (γ * n) *
      (γ ^ 3 * W K A n) + 8 * (2 * Real.sqrt m * W K A n) / n * (γ ^ 3 * W K A n)) :=
    by positivity
  refine eLpNorm_le_of_off_event hZm hU hprofn hlocn
    (mul_pos (mul_pos (div_pos two_pos hl2) (mul_pos hCP hQγ)) hG) (mul_pos hCP hQn) hCL hc
    (div_pos (inv_pos.2 hγ) hCL).le (fun ω => pairSup_nonneg _ _ _)
    (fun ω => Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ =>
      Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => abs_nonneg _)
    (fun ω => ?_) (fun ω hω => ?_) hk
  · obtain ⟨c, hc'⟩ := pairBound_slabTime X hb p H.h1 H.h2 H.hn.le ω
    exact modulusSup_le_two_mul hc' _
  · rw [mul_div_cancel₀ _ hCL.ne', inv_mul_lt_iff₀ hWn] at hω
    have hgood : Contracts.maxSegmentDeviation (p.slab.density b (X.ρ ω)) p.slab.set p.first
        p.second ≤ γ⁻¹ * W K A n := by
      rw [mul_comm]
      exact hω.le
    have := overview_modulusSup_le_phi X hb hBd hBd0.le H hR₁ hR₂ hδ ω hgood
    rw [hd] at this
    linarith only [this]



/-- Twice the standard grid radius covers the cut points for a pair of slope at most one. -/
lemma overview_cutData_of {p : CubePair m} {n Wn σ h : ℝ} (hp : p.IsAdmissible n Wn 1)
    (hn : 2 < n) (hh : 0 < h) (h8 : h ≤ 1 / 8) (hσ : 0 < σ)
    (hWσ : Wn ≤ cutRatio h ^ (-(3 / 4 : ℝ)) * σ) :
    OverviewCutData p (cutRatio h * n) σ (tubeRatio h * Wn) (2 * boxRadius m h) := by
  obtain ⟨hd, h1, h1W, h2, h2W, hsl⟩ := hp
  let p₀ : CubePair m := ⟨p.motion, p.dist, p.side₁, p.side₂, 0⟩
  have hp₀ : p₀.IsAdmissible n Wn (1 / 2) := by
    refine ⟨hd, h1, h1W, h2, h2W, ?_⟩
    simp [CubePair.centerSlope, p₀]
  have H₀ := cutData_of hp₀ hn hh h8 hσ hWσ
  have hn0 : 0 < p.dist := H₀.hn
  have hoff : ‖p.offset‖ ≤ p.dist := by
    unfold CubePair.centerSlope at hsl
    exact (div_le_one hn0).mp hsl
  have hlam : 0 ≤ tubeRatio h * Wn := H₀.hlam
  have hsum : 0 ≤ Real.sqrt m * ((p.side₁ + p.side₂) / 2) := by positivity
  have hR : 2 * (tubeRatio h * Wn) + Real.sqrt m * ((p.side₁ + p.side₂) / 2) ≤
      2 * (3 / 2 * (tubeRatio h * Wn) + Real.sqrt m * ((p.side₁ + p.side₂) / 2)) := by
    linarith only [hlam, hsum]
  have hRdiv : (2 * (tubeRatio h * Wn) + Real.sqrt m * ((p.side₁ + p.side₂) / 2)) / σ ≤
      2 * ((3 / 2 * (tubeRatio h * Wn) + Real.sqrt m * ((p.side₁ + p.side₂) / 2)) / σ) := by
    calc _ ≤ (2 * (3 / 2 * (tubeRatio h * Wn) +
        Real.sqrt m * ((p.side₁ + p.side₂) / 2))) / σ := div_le_div_of_nonneg_right hR hσ.le
      _ = _ := by ring
  have hLcast : ((2 * boxRadius m h : ℕ) : ℝ) = 2 * (boxRadius m h : ℝ) := by push_cast; ring
  refine ⟨hn0, hoff, h1, h2, H₀.hκ0, H₀.hκ, hσ, hlam, ?_, ?_, ?_⟩
  · rw [hLcast]
    have hbound := H₀.hLu
    have hL : (0 : ℝ) ≤ boxRadius m h := Nat.cast_nonneg _
    linarith only [hbound, hL]
  · rw [hLcast]
    have hbound := H₀.hLv
    have hL : (0 : ℝ) ≤ boxRadius m h := Nat.cast_nonneg _
    linarith only [hbound, hL]
  · rw [hLcast]
    have h := H₀.hLx
    linarith only [hRdiv, h]


/-- The doubled grid retains a logarithmic bound in the inverse cut ratio. -/
lemma overview_log_card_box_le_log (m : ℕ) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ ≤ 1 / 2) :
    Real.log (2 + 4 * ((box m (2 * boxRadius m (γ ^ 3))).card : ℝ) ^ 2) ≤
      (2 * logConst m) * Real.log (2 / γ) := by
  let L := boxRadius m (γ ^ 3)
  have hc₁ : ((box m L).card : ℝ) = (2 * (L : ℝ) + 1) ^ m := by
    rw [card_box]
    push_cast
    ring
  have hc₂ : ((box m (2 * L)).card : ℝ) = (2 * (2 * (L : ℝ)) + 1) ^ m := by
    rw [card_box]
    push_cast
    ring
  have hbase : 2 * (2 * (L : ℝ)) + 1 ≤ (2 * (L : ℝ) + 1) ^ 2 := by
    nlinarith only [sq_nonneg (L : ℝ)]
  have hcard : ((box m (2 * L)).card : ℝ) ≤ ((box m L).card : ℝ) ^ 2 := by
    rw [hc₁, hc₂]
    calc (2 * (2 * (L : ℝ)) + 1) ^ m ≤ ((2 * (L : ℝ) + 1) ^ 2) ^ m :=
          pow_le_pow_left₀ (by positivity) hbase m
      _ = ((2 * (L : ℝ) + 1) ^ m) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm 2 m]
  have hcard2 := pow_le_pow_left₀ (Nat.cast_nonneg (box m (2 * L)).card) hcard 2
  have hG : 2 + 4 * ((box m (2 * L)).card : ℝ) ^ 2 ≤
      (2 + 4 * ((box m L).card : ℝ) ^ 2) ^ 2 := by
    nlinarith only [hcard2, sq_nonneg ((box m L).card : ℝ),
      sq_nonneg (((box m L).card : ℝ) ^ 2)]
  have hh : 0 < γ ^ 3 := pow_pos hγ 3
  have h8 : γ ^ 3 ≤ 1 / 8 := (pow_le_pow_left₀ hγ.le hγ2 3).trans_eq (by norm_num)
  have hold := log_card_box_le_log m hh h8
  rw [cutRatio_cube hγ] at hold
  calc Real.log (2 + 4 * ((box m (2 * L)).card : ℝ) ^ 2)
      ≤ Real.log ((2 + 4 * ((box m L).card : ℝ) ^ 2) ^ 2) :=
        Real.log_le_log (by positivity) hG
    _ = 2 * Real.log (2 + 4 * ((box m L).card : ℝ) ^ 2) := by rw [Real.log_pow]; norm_num
    _ ≤ 2 * (logConst m * Real.log (2 / γ)) := mul_le_mul_of_nonneg_left hold (by norm_num)
    _ = (2 * logConst m) * Real.log (2 / γ) := by ring


/-- The second-moment estimate for one pair, after choosing the cut ratio. -/
theorem overview_modulus_pair_le_eta (X : Setting m) {b : ℝ} (hb : X.IsUpperBound b) {CP CL γ η A n : ℝ}
    {K : ℕ} {p : CubePair m} (hCP : 0 < CP) (hCL : 0 < CL) (hγ : 0 < γ) (hγ4 : γ < 1 / 4)
    (hK : 10 ≤ K) (hA : 1 ≤ A) (hn : 2 < n) (hp : p.IsAdmissible n (W K A n) 1)
    (H : OverviewCutData p (γ * n) (W K A (γ * n)) (γ⁻¹ * W K A n)
      (2 * boxRadius m (γ ^ 3)))
    (hσL : W K A (γ * n) * (Real.sqrt m * ((2 * boxRadius m (γ ^ 3) : ℕ) : ℝ)) ≤ γ * n / 4)
    (hQ1 : 1 ≤ γ * Q K A n)
    (hprofκ : ∀ q : CubePair m, q.IsAdmissible (γ * n) (W K A (γ * n)) (3 / 2) →
      IsOs X.P 1 (CP * Q K A (γ * n)) (fun ω => pairSup (X.passTime ω) q.first q.second) ∧
        IsOs X.P 1 (CP * Q K A (γ * n))
          (fun ω => pairSup (X.slabTime b q.slab ω) q.first q.second))
    (hprofn : IsOs X.P 1 (CP * Q K A n)
      (fun ω => pairSup (X.slabTime b p.slab ω) p.first p.second))
    (hlocn : IsOs X.P 2 CL (fun ω => (W K A n)⁻¹ *
      Contracts.maxSegmentDeviation (p.slab.density b (X.ρ ω)) p.slab.set p.first p.second))
    (hγη : (4 * momentConst 1 (2) * (2 / Real.log 2) * CP * (2 * logConst m) +
        4 * momentConst 1 (2 * (2)) * CP + (7 + 32 * Real.sqrt m)) *
        (Real.exp (-(1 / (2 * ((2 : ℕ) : ℝ) * CL ^ 2) * γ⁻¹ ^ 2)) +
          γ ^ (2 / 5 : ℝ) * Real.log (2 / γ) + γ) ≤ η) :
    eLpNorm (fun ω => Contracts.modulusSup (X.slabTime b p.slab ω) p.first p.second
        (γ ^ 3 * W K A n)) (2 : ℝ≥0∞) X.P ≤ ENNReal.ofReal (η * Q K A n) := by
  have hn0 : 0 < n := by linarith only [hn]
  have hA0 : 0 < A := by linarith only [hA]
  have hγ1 : γ ≤ 1 := by linarith only [hγ4]
  have hγ2 : γ ≤ 1 / 2 := by linarith only [hγ4]
  have hγn : 0 < γ * n := mul_pos hγ hn0
  have hQn := Profiles.Q_pos (K := K) hA0 hn0
  have hmain := overview_eLpNorm_modulus_phi_le X hb hCP hCL hγ hA hn hp H hσL hprofκ hprofn hlocn (k := 2) (by omega)
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  set k : ℕ := 2
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm1 := momentConst_pos 1 k
  have hm2 := momentConst_pos 1 (2 * k)
  have hG0 : 0 ≤ Real.log (2 + 4 * ((box m ((2 * boxRadius m (γ ^ 3)))).card : ℝ) ^ 2) :=
    Real.log_nonneg (by
      have := sq_nonneg ((box m ((2 * boxRadius m (γ ^ 3)))).card : ℝ)
      linarith only [this])
  have hlog : 0 ≤ Real.log (2 / γ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hγ]; linarith only [hγ1])
  have hG : Real.log (2 + 4 * ((box m (2 * boxRadius m (γ ^ 3))).card : ℝ) ^ 2) ≤
      (2 * logConst m) * Real.log (2 / γ) := overview_log_card_box_le_log m hγ hγ2
  have hlc : 0 ≤ 2 * logConst m := by
    have hsq := Real.sqrt_nonneg (m : ℝ)
    have hlogc : 0 ≤ Real.log (2 * (3 / 2 + 4 * Real.sqrt m + 2) + 1) :=
      Real.log_nonneg (by linarith only [hsq])
    have h6 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
    unfold logConst
    positivity
  have hr : 0 ≤ γ ^ (2 / 5 : ℝ) := Real.rpow_nonneg hγ.le _
  have hQ := Profiles.Q_le_rpow_mul (K := K) hK hA0.le hγn.le hn0.le hγ hγ1 le_rfl
  have t₂ := euclid_terms_le hγ hγ1 hn0 (Real.sqrt_nonneg (m : ℝ)) hQn.le
    (Profiles.W_sq (K := K) (A := A) hA0.le hn0.le) hQ1
  have hc₁ : 0 ≤ 4 * momentConst 1 k * (2 / Real.log 2) * CP :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hm1.le) (div_nonneg zero_le_two hl2.le)) hCP.le
  have t₁ := union_term_le hc₁ hG0 hQn.le hr hQ hG
  have hk' : 1 ≤ k := by omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk'
  set x := Real.exp (-(1 / (2 * (k : ℝ) * CL ^ 2) * γ⁻¹ ^ 2)) with hxdef
  have hx0 : 0 ≤ x := (Real.exp_pos _).le
  have htail : (2 * Real.exp (-(γ⁻¹ / CL) ^ 2)) ^ (1 / (2 * (k : ℝ))) ≤ 2 * x := by
    refine (tail_le _ hk').trans_eq ?_
    rw [hxdef, show (γ⁻¹ / CL) ^ 2 / (2 * (k : ℝ)) = 1 / (2 * (k : ℝ) * CL ^ 2) * γ⁻¹ ^ 2 by
      field_simp]
  have t₃ := mul_le_mul_of_nonneg_left htail
    (mul_nonneg zero_le_two (mul_nonneg hm2.le (mul_pos hCP hQn).le))
  have hfin := final_le (Q := Q K A n) (mul_nonneg hc₁ hlc)
    (mul_nonneg (mul_nonneg (by norm_num) hm2.le) hCP.le)
    (add_nonneg (by norm_num) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
    hx0 (mul_nonneg hr hlog) hγ.le hQn.le hγη
  have e₁ : 4 * (momentConst 1 k * (2 / Real.log 2 * (CP * Q K A (γ * n)) *
      Real.log (2 + 4 * ((box m ((2 * boxRadius m (γ ^ 3)))).card : ℝ) ^ 2))) =
      4 * momentConst 1 k * (2 / Real.log 2) * CP *
        (Q K A (γ * n) * Real.log (2 + 4 * ((box m ((2 * boxRadius m (γ ^ 3)))).card : ℝ) ^ 2)) := by
    ring
  exact (add_le_add (add_le_add (e₁.le.trans t₁) t₂) (t₃.trans_eq (by ring))).trans hfin

end IsotropicVariance.Paper.Closing
