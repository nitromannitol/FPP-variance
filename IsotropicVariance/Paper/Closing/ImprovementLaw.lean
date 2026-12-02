/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import IsotropicVariance.Paper.Closing.Main
public import IsotropicVariance.Paper.Proofs.Induction.Tools

/-!
# Uniform improvement under equality of passage laws

The constants of the improvement proposition for a normalized reference setting apply to every
setting with the same one-time passage distributions at all real scales at least one.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

universe u v

namespace IsotropicVariance.Paper.Closing

private theorem isOs_abs_sub_of_map_eq {Ω : Type u} {Ω' : Type v}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {f : Ω → ℝ} {g : Ω' → ℝ} (hf : AEMeasurable f P) (hg : AEMeasurable g P')
    (hlaw : P.map f = P'.map g) (t θ : ℝ)
    (h : Cited.IsOs P 1 θ (fun ω => |f ω - t|)) :
    Cited.IsOs P' 1 θ (fun ω => |g ω - t|) := by
  refine ⟨continuous_abs.measurable.comp_aemeasurable (hg.sub_const t), ?_⟩
  have hF : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (|x - t| / θ))) := by
    fun_prop
  have heq := Proofs.Induction.lintegral_comp_eq_of_map_eq hf hg hlaw hF
  simpa only [max_eq_left (abs_nonneg (_ : ℝ)), Real.rpow_one] using heq.symm.le.trans (by
    simpa only [max_eq_left (abs_nonneg (_ : ℝ)), Real.rpow_one] using h.2)

/-- The constants of the improvement proposition depend only on the reference passage laws. -/
theorem improvement_of_passage_law_eq {m : ℕ} (hm : 1 ≤ m)
    (X : Setting.{u} m) (hX : X.IsNormalized) :
    ∃ K : ℕ, 10 ≤ K ∧ ∃ N₀ : ℝ, 2 ≤ N₀ ∧ ∀ Y : Setting.{v} m,
      (∀ s : ℝ, 1 ≤ s → X.P.map (X.TRV s) = Y.P.map (Y.TRV s)) →
      ∀ A N : ℝ, 1 ≤ A → N₀ ≤ N → Premise Y K A N →
        Cited.IsOs Y.P 1 (Q K A N / 2) (fun ω => |Y.TRV N ω - N|) := by
  obtain ⟨K, hK, N₀, hN₀, hImp⟩ := improvementStatement_holds m hm X hX
  refine ⟨K, hK, N₀, hN₀, ?_⟩
  intro Y hlaw A N hA hN hPre
  have hPreX : Premise X K A N := by
    intro s hs hsN
    exact isOs_abs_sub_of_map_eq (Infra.TimeConstant.integrable_TRV Y s).aemeasurable
      (Infra.TimeConstant.integrable_TRV X s).aemeasurable (hlaw s hs).symm s (Q K A s)
      (hPre s hs hsN)
  have hN1 : 1 ≤ N := le_trans (by norm_num : (1 : ℝ) ≤ 2) (le_trans hN₀ hN)
  exact isOs_abs_sub_of_map_eq (Infra.TimeConstant.integrable_TRV X N).aemeasurable
    (Infra.TimeConstant.integrable_TRV Y N).aemeasurable (hlaw N hN1) N (Q K A N / 2)
    (hImp A N hA hN hPreX)

end IsotropicVariance.Paper.Closing
