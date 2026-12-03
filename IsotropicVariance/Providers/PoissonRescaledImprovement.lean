module

public import IsotropicVariance.Providers.CanonicalPoissonPassageLaw
public import IsotropicVariance.Providers.WhiteNoiseRescaledImprovement
public import IsotropicVariance.Paper.Closing.RescaledImprovement

/-! # Rescaled improvement for Poisson processes

The continuum improvement proposition holds on any probability space carrying a
positive-intensity Poisson process after normalizing its passage-time slope.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace IsotropicVariance.Providers

/-- Dividing a Poisson density by its positive directional mean slope gives normalized
passage means and the full-range continuum improvement proposition. -/
theorem improvement_of_rescaled_poisson {m : ℕ} (hm : 1 ≤ m)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {lam : ℝ≥0} (hlam : 0 < lam)
    {η : Ω → Measure (Pt m)} (hη : IsPoissonProcess lam η P)
    {ρ : Measure (Pt m) → Pt m → ℝ}
    (hρ : IsLocalDensity PoissonConfig.AgreeOn PoissonConfig.IsMovedBy ρ) :
    ∃ μ : ℝ, 0 < μ ∧
      (∀ t : ℝ, Integrable (fun ω => passageTime (ρ (η ω)) 0 (t • e₁)) P) ∧
      Tendsto (fun t : ℝ => (∫ ω, passageTime (ρ (η ω)) 0 (t • e₁) ∂P) / t)
        atTop (𝓝 μ) ∧
      (∀ ω x y, passageTime (fun z => ρ (η ω) z / μ) x y =
        passageTime (ρ (η ω)) x y / μ) ∧
      (∀ t : ℝ, Integrable (fun ω => passageTime (ρ (η ω)) 0 (t • e₁) / μ) P) ∧
      Tendsto (fun t : ℝ => (∫ ω, passageTime (ρ (η ω)) 0 (t • e₁) / μ ∂P) / t)
        atTop (𝓝 1) ∧
      ∃ K : ℕ, 10 ≤ K ∧ ∃ N₀ : ℝ, 2 ≤ N₀ ∧ ∀ A N : ℝ, 1 ≤ A → N₀ ≤ N →
        (∀ s : ℝ, 1 ≤ s → s ≤ N / 2 →
          Cited.IsOs P 1 (Paper.Q K A s)
            (fun ω => |passageTime (ρ (η ω)) 0 (s • e₁) / μ - s|)) →
        Cited.IsOs P 1 (Paper.Q K A N / 2)
          (fun ω => |passageTime (ρ (η ω)) 0 (N • e₁) / μ - N|) := by
  let X := canonicalPoissonRealization hlam hρ
  obtain ⟨_, _, _, _, hlaw⟩ := exists_canonicalPoissonRealization_lift hlam hη hρ
  have hdist (t : ℝ) : IdentDistrib (fun ω => passageTime (ρ (η ω)) 0 (t • e₁))
      (X.TRV t) P X.P :=
    hlaw 0 (t • e₁)
  obtain ⟨μ, hμ, hint, hlim, _, hscaled, hscaledint, hscaledlim, K, hK, N₀, hN₀, himp⟩ :=
    Paper.Closing.improvement_of_rescaled_realization hm X
  have hnorm (t : ℝ) : IdentDistrib
      (fun ω => passageTime (ρ (η ω)) 0 (t • e₁) / μ)
      ((X.rescale μ hμ).TRV t) P X.P := by
    have h := (hdist t).comp (measurable_id.div_const μ)
    have heq : (X.rescale μ hμ).TRV t = fun ω => X.TRV t ω / μ :=
      funext (hscaled t)
    rw [heq]
    change IdentDistrib (fun ω => passageTime (ρ (η ω)) 0 (t • e₁) / μ)
      (fun ω => X.TRV t ω / μ) P X.P at h
    exact h
  have hmean (t : ℝ) : (∫ ω, passageTime (ρ (η ω)) 0 (t • e₁) ∂P) =
      ∫ ω, X.TRV t ω ∂X.P := (hdist t).integral_eq
  have hnormmean (t : ℝ) :
      (∫ ω, passageTime (ρ (η ω)) 0 (t • e₁) / μ ∂P) =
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
        (fun ω => |passageTime (ρ (η ω)) 0 (t • e₁) / μ - t|)
        (fun ω => |(X.rescale μ hμ).TRV t ω - t|) P X.P := by
      have h := (hnorm t).comp (continuous_abs.measurable.comp (measurable_id.sub_const t))
      change IdentDistrib (fun ω => |passageTime (ρ (η ω)) 0 (t • e₁) / μ - t|)
        (fun ω => |(X.rescale μ hμ).TRV t ω - t|) P X.P at h
      exact h
    apply isOs_one_of_identDistrib (hcenter N).symm
    apply himp A N hA hN
    intro s hs hsN
    exact isOs_one_of_identDistrib (hcenter s) (hpre s hs hsN)

end IsotropicVariance.Providers
