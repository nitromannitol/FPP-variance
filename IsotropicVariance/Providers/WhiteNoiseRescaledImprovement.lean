module

public import IsotropicVariance.Providers.WhiteNoisePassageLaw
public import IsotropicVariance.Paper.Closing.RescaledImprovement
public import Mathlib.Probability.IdentDistrib

/-! # Rescaled improvement on white-noise probability spaces

The positive mean slope and the continuum improvement proposition transfer from the
configuration realization to any probability space carrying white noise.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace IsotropicVariance.Providers

/-- Identically distributed real random variables satisfy the same exponential moment bound. -/
theorem isOs_one_of_identDistrib {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {f : Ω → ℝ} {g : Ω' → ℝ}
    (hfg : IdentDistrib f g P P') {θ : ℝ} (hf : Cited.IsOs P 1 θ f) :
    Cited.IsOs P' 1 θ g := by
  refine ⟨hfg.aemeasurable_snd, ?_⟩
  have hF : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (max x 0 / θ))) := by
    fun_prop
  have heq : (∫⁻ ω, ENNReal.ofReal (Real.exp (max (f ω) 0 / θ)) ∂P) =
      ∫⁻ ω, ENNReal.ofReal (Real.exp (max (g ω) 0 / θ)) ∂P' := by
    simpa only [Function.comp_apply] using (hfg.comp hF).lintegral_eq
  simpa only [Real.rpow_one] using heq.symm.le.trans (by
    simpa only [Real.rpow_one] using hf.2)

/-- Dividing a white-noise density by its positive directional mean slope gives normalized
passage means and the full-range continuum improvement proposition. -/
theorem improvement_of_rescaled_whiteNoise {m : ℕ} (hm : 1 ≤ m)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → WhiteNoiseConfig (Pt m)} (hW : IsWhiteNoise W P)
    {ρ : WhiteNoiseConfig (Pt m) → Pt m → ℝ}
    (hρ : IsLocalDensity WhiteNoiseConfig.AgreeOn WhiteNoiseConfig.IsMovedBy ρ) :
    ∃ μ : ℝ, 0 < μ ∧
      (∀ t : ℝ, Integrable (fun ω => passageTime (ρ (W ω)) 0 (t • e₁)) P) ∧
      Tendsto (fun t : ℝ => (∫ ω, passageTime (ρ (W ω)) 0 (t • e₁) ∂P) / t)
        atTop (𝓝 μ) ∧
      (∀ ω x y, passageTime (fun z => ρ (W ω) z / μ) x y =
        passageTime (ρ (W ω)) x y / μ) ∧
      (∀ t : ℝ, Integrable (fun ω => passageTime (ρ (W ω)) 0 (t • e₁) / μ) P) ∧
      Tendsto (fun t : ℝ => (∫ ω, passageTime (ρ (W ω)) 0 (t • e₁) / μ ∂P) / t)
        atTop (𝓝 1) ∧
      ∃ K : ℕ, 10 ≤ K ∧ ∃ N₀ : ℝ, 2 ≤ N₀ ∧ ∀ A N : ℝ, 1 ≤ A → N₀ ≤ N →
        (∀ s : ℝ, 1 ≤ s → s ≤ N / 2 →
          Cited.IsOs P 1 (Paper.Q K A s)
            (fun ω => |passageTime (ρ (W ω)) 0 (s • e₁) / μ - s|)) →
        Cited.IsOs P 1 (Paper.Q K A N / 2)
          (fun ω => |passageTime (ρ (W ω)) 0 (N • e₁) / μ - N|) := by
  let X := whiteNoiseConfigurationRealization hW hρ
  have hdist (t : ℝ) : IdentDistrib (fun ω => passageTime (ρ (W ω)) 0 (t • e₁))
      (X.TRV t) P X.P :=
    identDistrib_passageTime_whiteNoiseConfigurationRealization hW hρ 0 (t • e₁)
  obtain ⟨μ, hμ, hint, hlim, _, hscaled, hscaledint, hscaledlim, K, hK, N₀, hN₀, himp⟩ :=
    Paper.Closing.improvement_of_rescaled_realization hm X
  have hnorm (t : ℝ) : IdentDistrib
      (fun ω => passageTime (ρ (W ω)) 0 (t • e₁) / μ)
      ((X.rescale μ hμ).TRV t) P X.P := by
    have h := (hdist t).comp (measurable_id.div_const μ)
    have heq : (X.rescale μ hμ).TRV t = fun ω => X.TRV t ω / μ :=
      funext (hscaled t)
    rw [heq]
    change IdentDistrib (fun ω => passageTime (ρ (W ω)) 0 (t • e₁) / μ)
      (fun ω => X.TRV t ω / μ) P X.P at h
    exact h
  have hmean (t : ℝ) : (∫ ω, passageTime (ρ (W ω)) 0 (t • e₁) ∂P) =
      ∫ ω, X.TRV t ω ∂X.P := (hdist t).integral_eq
  have hnormmean (t : ℝ) :
      (∫ ω, passageTime (ρ (W ω)) 0 (t • e₁) / μ ∂P) =
        ∫ ω, (X.rescale μ hμ).TRV t ω ∂X.P := (hnorm t).integral_eq
  refine ⟨μ, hμ, fun t => (hdist t).integrable_iff.mpr (hint t), ?_, ?_,
    fun t => (hnorm t).integrable_iff.mpr (hscaledint t), ?_, K, hK, N₀, hN₀, ?_⟩
  · simpa only [hmean] using hlim
  · intro ω x y
    simp only [← Infra.TimeConstant.passage_eq_surface]
    exact Infra.TimeConstant.passage_div _ hμ x y
  · simpa only [hnormmean] using hscaledlim
  · intro A N hA hN hpre
    have hcenter (t : ℝ) : IdentDistrib
        (fun ω => |passageTime (ρ (W ω)) 0 (t • e₁) / μ - t|)
        (fun ω => |(X.rescale μ hμ).TRV t ω - t|) P X.P := by
      have h := (hnorm t).comp (continuous_abs.measurable.comp (measurable_id.sub_const t))
      change IdentDistrib (fun ω => |passageTime (ρ (W ω)) 0 (t • e₁) / μ - t|)
        (fun ω => |(X.rescale μ hμ).TRV t ω - t|) P X.P at h
      exact h
    apply isOs_one_of_identDistrib (hcenter N).symm
    apply himp A N hA hN
    intro s hs hsN
    exact isOs_one_of_identDistrib (hcenter s) (hpre s hs hsN)

end IsotropicVariance.Providers
