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

end IsotropicVariance.Paper.Closing
