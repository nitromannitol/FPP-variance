/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import IsotropicVariance.Paper.Closing.Main
public import IsotropicVariance.Paper.Proofs.Bridge.NormalizedRealization
public import IsotropicVariance.Paper.Proofs.Induction.Tools

/-!
# Improvement for concrete realizations

The improvement proposition holds for the passage times of a normalized realization.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

universe u v

namespace IsotropicVariance.Paper.Closing

private theorem isOs_abs_sub_of_identDistrib {Ω : Type u} {Ω' : Type v}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {f : Ω → ℝ} {g : Ω' → ℝ} (hfg : IdentDistrib f g P P') (t θ : ℝ)
    (h : Cited.IsOs P 1 θ (fun ω => |f ω - t|)) :
    Cited.IsOs P' 1 θ (fun ω => |g ω - t|) := by
  refine ⟨continuous_abs.measurable.comp_aemeasurable (hfg.aemeasurable_snd.sub_const t), ?_⟩
  have hF : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (|x - t| / θ))) := by
    fun_prop
  have heq := Proofs.Induction.lintegral_comp_eq_of_map_eq hfg.aemeasurable_fst
    hfg.aemeasurable_snd hfg.map_eq hF
  simpa only [max_eq_left (abs_nonneg (_ : ℝ)), Real.rpow_one] using heq.symm.le.trans (by
    simpa only [max_eq_left (abs_nonneg (_ : ℝ)), Real.rpow_one] using h.2)

/-- Proposition `prop:induction` for the passage times of a normalized realization. -/
theorem improvement_of_realization {m : ℕ} (hm : 1 ≤ m) (X : Realization.{u} m)
    (hX : Tendsto (fun t : ℝ => (∫ ω, X.TRV t ω ∂X.P) / t) atTop (𝓝 1)) :
    ∃ K : ℕ, 10 ≤ K ∧ ∃ N₀ : ℝ, 2 ≤ N₀ ∧ ∀ A N : ℝ, 1 ≤ A → N₀ ≤ N →
      (∀ s : ℝ, 1 ≤ s → s ≤ N / 2 →
        Cited.IsOs X.P 1 (Q K A s) (fun ω => |X.TRV s ω - s|)) →
      Cited.IsOs X.P 1 (Q K A N / 2) (fun ω => |X.TRV N ω - N|) := by
  obtain ⟨S, hS, _, hlaw⟩ := Proofs.Bridge.exists_normalized_setting_of_realization X hX
  have hdist (t : ℝ) : IdentDistrib (X.TRV t) (S.TRV t) X.P S.P :=
    ⟨(hlaw 0 (t • e₁)).1, (hlaw 0 (t • e₁)).2.1, (hlaw 0 (t • e₁)).2.2⟩
  obtain ⟨K, hK, N₀, hN₀, himp⟩ := improvementStatement_holds m hm S hS
  refine ⟨K, hK, N₀, hN₀, ?_⟩
  intro A N hA hN hpre
  have hpreS : Premise S K A N := by
    intro s hs hsN
    exact isOs_abs_sub_of_identDistrib (hdist s) s (Q K A s) (hpre s hs hsN)
  exact isOs_abs_sub_of_identDistrib (hdist N).symm N (Q K A N / 2)
    (himp A N hA hN hpreS)

end IsotropicVariance.Paper.Closing
