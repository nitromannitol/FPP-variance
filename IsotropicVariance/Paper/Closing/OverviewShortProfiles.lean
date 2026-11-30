/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import IsotropicVariance.Paper.Closing.Main
public import IsotropicVariance.Paper.Proofs.Profiles.ProfilesShort
import IsotropicVariance.Paper.Proofs.Profiles.TreeBound

/-!
# Short profiles for wider transverse offsets

Bounds on whole-space and slab passage times for short pairs of transverse cubes whose centers
have slope at most `3 / 2`.
-/

@[expose] public section

open MeasureTheory Set Metric
open scoped RealInnerProductSpace

universe u

namespace IsotropicVariance.Paper.Closing

open Cited Infra.Os Infra.Slab Proofs.Profiles

variable {m : ℕ}

/-- The whole-space profile bound for pairs of slope at most `3 / 2`. -/
theorem overview_profile_passTime (X : Setting m) {Bd : ℝ} (hBd : ∀ ω x, X.ρ ω x ≤ Bd) (hBd0 : 0 ≤ Bd)
    {K : ℕ} (hK : 10 ≤ K) {A : ℝ} (hA : 1 ≤ A) {s Ct Cl : ℝ} (hs : 256 ≤ s) (hCt : 0 < Ct)
    (hCl : 0 < Cl) (hW : 4 * Real.sqrt m * W K A s ≤ s / 128)
    (htree : ∀ x e : Pt m, ‖e‖ = 1 → ∀ B : Set (Pt m), IsRectBox B (x + (s / 16) • e) →
      (∀ z ∈ B, ∀ z' ∈ B, dist z z' ≤ s / 16 / 8) →
      (∀ z ∈ B, infDist z (range fun r : ℝ => x + r • e) ≤
        16 * Real.sqrt (m + 1) * W K A (s / 16)) →
      IsOs X.P 1 (Ct * Q K A (s / 16))
        fun ω => ⨆ z : B, (X.passTime ω x z - ⟪(z : Pt m) - x, e⟫))
    (hline : ∀ a b : Pt m, 7 / 8 * s ≤ dist a b → dist a b ≤ 2 * s →
      IsOs X.P 1 (Cl * Q K A s) fun ω => |X.passTime ω a b - dist a b|)
    (p : CubePair m) (hp : p.IsAdmissible s (W K A s) (3 / 2)) :
    IsOs X.P 1 (profileConst m Ct Cl * Q K A s) fun ω =>
      ⨆ (u : p.first) (v : p.second), |X.passTime ω u v - dist (u : Pt m) v| := by
  obtain ⟨hdist, h1₀, h1, h2₀, h2, hslope⟩ := hp
  have hspos : 0 < s := by linarith only [hs]
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hQs : 1 ≤ Q K A s := one_le_Q hK hA (by linarith only [hs])
  have hQ16 : Q K A (s / 16) ≤ Q K A s :=
    Q_mono hK (by linarith only [hA]) (by positivity) (by linarith only [hs])
  have hQ16p : 0 < Q K A (s / 16) := Q_pos (by linarith only [hA]) (by positivity)
  have hWnn := W_nonneg K A s
  have hsqm := Real.sqrt_nonneg (m : ℝ)
  have hoff : ‖p.offset‖ ≤ 3 / 2 * s := by
    have : ‖p.offset‖ / p.dist ≤ 3 / 2 := hslope
    rw [hdist, div_le_iff₀ hspos] at this
    exact this
  have hr_eq : dist p.center₁ p.center₂ = Real.sqrt (s ^ 2 + ‖p.offset‖ ^ 2) := by
    rw [cubePair_dist_centers, hdist]
  have hrs : s ≤ dist p.center₁ p.center₂ := by
    rw [hr_eq]; exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hr15 : dist p.center₁ p.center₂ ≤ 15 / 8 * s := by
    rw [hr_eq, Real.sqrt_le_left (by positivity)]
    have h := pow_le_pow_left₀ (norm_nonneg _) hoff 2
    nlinarith only [h, sq_nonneg s]
  obtain ⟨e, a, b, a', b', he, hc21, hdab, hdab', hinab, hinab', hca, hca', hcb, hcb',
    hdac, hdac', hdbc, hdbc'⟩ := exists_profile_points hspos hrs
  have hne : ‖-e‖ = 1 := by rw [norm_neg, he]
  have hu_c : ∀ u ∈ p.first, dist u p.center₁ ≤ 2 * Real.sqrt m * W K A s := fun u hu =>
    (cubePair_dist_center₁_le p hu h1₀).trans ((mul_le_mul_of_nonneg_left
      (show p.side₁ / 2 ≤ 2 * W K A s by linarith only [h1]) hsqm).trans_eq (by ring))
  have hv_c : ∀ v ∈ p.second, dist v p.center₂ ≤ 2 * Real.sqrt m * W K A s := fun v hv =>
    (cubePair_dist_center₂_le p hv h2₀).trans ((mul_le_mul_of_nonneg_left
      (show p.side₂ / 2 ≤ 2 * W K A s by linarith only [h2]) hsqm).trans_eq (by ring))
  have hW16 := W_div16_ge hK (A := A) (s := s) (by linarith only [hA]) hspos.le
  have hsqm1 : Real.sqrt m ≤ Real.sqrt (m + 1) :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_right zero_le_one)
  have hdiamI : ∀ B : Set (Pt m), ∀ c : Pt m, (∀ z ∈ B, dist z c ≤ 2 * Real.sqrt m * W K A s) →
      ∀ z ∈ B, ∀ z' ∈ B, dist z z' ≤ s / 16 / 8 := fun B c hB z hz z' hz' => by
    have := dist_triangle_right z z' c
    linarith only [this, hB z hz, hB z' hz', hW]
  have hlineI : ∀ B : Set (Pt m), ∀ c x f : Pt m, c ∈ range (fun r : ℝ => x + r • f) →
      (∀ z ∈ B, dist z c ≤ 2 * Real.sqrt m * W K A s) →
      ∀ z ∈ B, infDist z (range fun r : ℝ => x + r • f) ≤
        16 * Real.sqrt (m + 1) * W K A (s / 16) := fun B c x f hc hB z hz => by
    refine (infDist_le_dist_of_mem hc).trans ((hB z hz).trans ?_)
    calc 2 * Real.sqrt m * W K A s ≤ 2 * Real.sqrt (m + 1) * W K A s :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqm1 (by norm_num)) hWnn
      _ = 16 * Real.sqrt (m + 1) * (W K A s / 8) := by ring
      _ ≤ 16 * Real.sqrt (m + 1) * W K A (s / 16) :=
          mul_le_mul_of_nonneg_left hW16 (by positivity)
  have HZa := htree a e he p.first (hca ▸ cubePair_isRectBox_first p h1₀)
    (hdiamI _ _ hu_c) (hlineI _ _ a e ⟨s / 16, hca⟩ hu_c)
  have HZa' := htree a' (-e) hne p.first (hca' ▸ cubePair_isRectBox_first p h1₀)
    (hdiamI _ _ hu_c) (hlineI _ _ a' (-e) ⟨s / 16, hca'⟩ hu_c)
  have HZb := htree b (-e) hne p.second (hcb ▸ cubePair_isRectBox_second p h2₀)
    (hdiamI _ _ hv_c) (hlineI _ _ b (-e) ⟨s / 16, hcb⟩ hv_c)
  have HZb' := htree b' e he p.second (hcb' ▸ cubePair_isRectBox_second p h2₀)
    (hdiamI _ _ hv_c) (hlineI _ _ b' e ⟨s / 16, hcb'⟩ hv_c)
  have HY1 := hline a b (by rw [hdab]; linarith only [hrs, hspos])
    (by rw [hdab]; linarith only [hr15, hspos])
  have HY2 := hline a' b' (by rw [hdab']; linarith only [hrs])
    (by rw [hdab']; linarith only [hr15, hspos])
  have hRI : ∀ x : Pt m, dist x p.center₁ = s / 16 → ∀ z ∈ p.first, dist x z ≤ s :=
    fun x hx z hz => by
      have := dist_triangle_right x z p.center₁; linarith only [this, hx, hu_c z hz, hW, hspos]
  have hRI' : ∀ x : Pt m, dist x p.center₂ = s / 16 → ∀ z ∈ p.second, dist x z ≤ s :=
    fun x hx z hz => by
      have := dist_triangle_right x z p.center₂; linarith only [this, hx, hv_c z hz, hW, hspos]
  have hCtQ : 0 < Ct * Q K A (s / 16) := by positivity
  have hClQ : 0 < Cl * Q K A s := by positivity
  let s' := max s (2 * dist p.center₁ p.center₂ / 3)
  have hss' : s ≤ s' := le_max_left _ _
  have hs'pos : 0 < s' := hspos.trans_le hss'
  have hrs' : s' ≤ dist p.center₁ p.center₂ := by
    apply max_le hrs
    linarith only [hrs, hspos]
  have hr32' : dist p.center₁ p.center₂ ≤ 3 / 2 * s' := by
    have := le_max_right s (2 * dist p.center₁ p.center₂ / 3)
    linarith only [this]
  have H := profile_conclude hBd hBd0 hs'pos (cubePair_center₁_mem p h1₀)
    (cubePair_center₂_mem p h2₀) hu_c hv_c he hc21 hrs' hr32'
    (by linarith only [hW, hss', hspos]) hinab hinab'
    (fun z hz => (hRI a hdac z hz).trans hss')
    (fun z hz => (hRI a' hdac' z hz).trans hss')
    (fun z hz => (hRI' b hdbc z hz).trans hss')
    (fun z hz => (hRI' b' hdbc' z hz).trans hss') hCtQ hCtQ hCtQ hCtQ hClQ hClQ
    HZa HZa' HZb HZb' HY1 HY2
  refine IsOs.mono_scale H zero_le_one (by positivity) ?_
  unfold profileConst
  have hδ2 : 4 * (2 * Real.sqrt m * W K A s) ^ 2 / s = 16 * m * Q K A s := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), W_sq (by linarith) hspos.le]
    field_simp; ring
  have hδle : 4 * (2 * Real.sqrt m * W K A s) ^ 2 / s' ≤
      4 * (2 * Real.sqrt m * W K A s) ^ 2 / s :=
    div_le_div_of_nonneg_left (by positivity) hspos hss'
  rw [hδ2] at hδle
  have hδlog : (4 * (2 * Real.sqrt m * W K A s) ^ 2 / s' + 1) / Real.log 2 ≤
      (16 * m * Q K A s + 1) / Real.log 2 := by
    apply div_le_div_of_nonneg_right _ hl.le
    linarith only [hδle]
  have h16 : (16 * (m : ℝ) + 1) * Q K A s = 16 * m * Q K A s + Q K A s := by ring
  have h3 : (16 * m * Q K A s + 1) / Real.log 2 ≤ (16 * m + 1) / Real.log 2 * Q K A s := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) hl.le
  have h4 : Ct * Q K A (s / 16) ≤ Ct * Q K A s := mul_le_mul_of_nonneg_left hQ16 hCt.le
  have h5 : (4 * Ct + 2 * Cl + (16 * m + 1) / Real.log 2) * Q K A s = 4 * (Ct * Q K A s) +
      2 * (Cl * Q K A s) + (16 * m + 1) / Real.log 2 * Q K A s := by ring
  rw [h5]
  linarith only [h3, h4, hδlog]


/-- Distances between cubes whose centers have slope at most `3 / 2`. -/
lemma overview_cubePair_dists {p : CubePair m} {s W : ℝ} (hp : p.IsAdmissible s W (3 / 2)) (hs : 0 < s)
    (hW : 4 * Real.sqrt m * W ≤ s / 128) :
    (∀ u ∈ p.first, dist u p.center₁ ≤ s / 256) ∧ (∀ v ∈ p.second, dist v p.center₂ ≤ s / 256) ∧
      s ≤ dist p.center₁ p.center₂ ∧ dist p.center₁ p.center₂ ≤ 15 / 8 * s := by
  obtain ⟨hdist, h1₀, h1, h2₀, h2, hslope⟩ := hp
  have hsqm := Real.sqrt_nonneg (m : ℝ)
  have hoff : ‖p.offset‖ ≤ 3 / 2 * s := by
    have : ‖p.offset‖ / p.dist ≤ 3 / 2 := hslope
    rw [hdist, div_le_iff₀ hs] at this
    exact this
  have hr_eq : dist p.center₁ p.center₂ = Real.sqrt (s ^ 2 + ‖p.offset‖ ^ 2) := by
    rw [cubePair_dist_centers, hdist]
  refine ⟨fun u hu => ?_, fun v hv => ?_, ?_, ?_⟩
  · refine (cubePair_dist_center₁_le p hu h1₀).trans ?_
    have := mul_le_mul_of_nonneg_left h1 hsqm
    linarith only [this, hW]
  · refine (cubePair_dist_center₂_le p hv h2₀).trans ?_
    have := mul_le_mul_of_nonneg_left h2 hsqm
    linarith only [this, hW]
  · rw [hr_eq]; exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  · rw [hr_eq, Real.sqrt_le_left (by positivity)]
    have h := pow_le_pow_left₀ (norm_nonneg _) hoff 2
    nlinarith only [h, sq_nonneg s]

/-- Whole-space and original-slab profile bounds for pairs of slope at most `3 / 2`. -/
theorem overview_profile_bounds_of (X : Setting.{u} m) {b : ℝ} (hb : X.IsUpperBound b) {Bd : ℝ}
    (hBd : ∀ ω x, X.ρ ω x ≤ Bd) (hBd0 : 0 ≤ Bd) {CS : ℝ} (hCS : 0 < CS)
    (hslab : ∀ (sl : Slab m) (z : Pt m), 2 < sl.width →
      (∀ ω, ∀ x y : Pt m, Contracts.IsSlabPair sl z x y →
        0 ≤ X.slabTime b sl ω x y - X.passTime ω x y) ∧
      Cited.IsOs X.P 1 (CS * Real.log (2 + sl.width) ^ 2) (fun ω =>
        ⨆ p : {p : Pt m × Pt m // Contracts.IsSlabPair sl z p.1 p.2},
          (X.slabTime b sl ω p.1.1 p.1.2 - X.passTime ω p.1.1 p.1.2)))
    {K : ℕ} (hK : 10 ≤ K) {A : ℝ} (hA : 1 ≤ A) {Ct Cl s : ℝ} (hs : 256 ≤ s) (hCt : 0 < Ct)
    (hCl : 0 < Cl) (hW : 4 * Real.sqrt m * W K A s ≤ s / 128)
    (hlog : CS * Real.log (2 + s) ^ 2 ≤ Q K A s)
    (htree : ∀ x e : Pt m, ‖e‖ = 1 → ∀ B : Set (Pt m), IsRectBox B (x + (s / 16) • e) →
      (∀ z ∈ B, ∀ z' ∈ B, dist z z' ≤ s / 16 / 8) →
      (∀ z ∈ B, infDist z (range fun r : ℝ => x + r • e) ≤
        16 * Real.sqrt (m + 1) * W K A (s / 16)) →
      IsOs X.P 1 (Ct * Q K A (s / 16))
        fun ω => ⨆ z : B, (X.passTime ω x z - ⟪(z : Pt m) - x, e⟫))
    (hline : ∀ a c : Pt m, 7 / 8 * s ≤ dist a c → dist a c ≤ 2 * s →
      IsOs X.P 1 (Cl * Q K A s) fun ω => |X.passTime ω a c - dist a c|)
    (p : CubePair m) (hp : p.IsAdmissible s (W K A s) (3 / 2)) :
    IsOs X.P 1 (profileConst m Ct Cl * Q K A s)
        (fun ω => ⨆ (u : p.first) (v : p.second), |X.passTime ω u v - dist (u : Pt m) v|) ∧
      IsOs X.P 1 ((profileConst m Ct Cl + 1) * Q K A s)
        (fun ω => ⨆ (u : p.first) (v : p.second),
          |X.slabTime b p.slab ω u v - dist (u : Pt m) v|) := by
  have hspos : 0 < s := by linarith only [hs]
  have hQ : 0 < Q K A s := Q_pos (by linarith only [hA]) hspos
  have hPC : 0 < profileConst m Ct Cl := by
    unfold profileConst
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  have HT := overview_profile_passTime X hBd hBd0 hK hA hs hCt hCl hW htree hline p hp
  refine ⟨HT, ?_⟩
  obtain ⟨hu_c, hv_c, hrs, hr32⟩ := overview_cubePair_dists hp hspos hW
  obtain ⟨hdist, h1₀, -, h2₀, -, -⟩ := hp
  have hwidth : p.slab.width = s := hdist
  have hduv : ∀ u ∈ p.first, ∀ v ∈ p.second, dist u v ≤ 2 * s := fun u hu v hv => by
    have h := dist_triangle4 u p.center₁ p.center₂ v
    rw [dist_comm p.center₂ v] at h
    linarith only [h, hu_c u hu, hv_c v hv, hr32, hspos]
  have hsqrt5 : 2 ≤ Real.sqrt 5 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hpair : ∀ u ∈ p.first, ∀ v ∈ p.second, Contracts.IsSlabPair p.slab p.center₁ u v :=
    fun u hu v hv => ⟨Or.inl ⟨cubePair_first_subset_face₀ p hu, cubePair_second_subset_face₁ p hv⟩,
      by
        rw [← dist_eq_norm, hwidth]
        linarith only [hu_c u hu, hspos],
      by
        rw [← dist_eq_norm, dist_comm, hwidth]
        have := mul_le_mul_of_nonneg_right hsqrt5 hspos.le
        linarith only [this, hduv u hu v hv]⟩
  obtain ⟨hnn, HS⟩ := hslab p.slab p.center₁ (by rw [hwidth]; linarith only [hs])
  rw [hwidth] at HS
  have hlogpos : 0 < Real.log (2 + s) := Real.log_pos (by linarith only [hspos])
  have HD := profile_slabTime hb hBd hBd0 p.slab
    (cubePair_first_subset_set p (by rw [hdist]; exact hspos.le))
    (cubePair_second_subset_set p (by rw [hdist]; exact hspos.le))
    ⟨_, cubePair_center₁_mem p h1₀⟩ ⟨_, cubePair_center₂_mem p h2₀⟩ hduv
    (by positivity) (by positivity) HT HS
    fun ω u hu v hv =>
      ⟨le_iSup_slabPair hb p.slab p.center₁ (by rw [hwidth]; exact hspos.le) ω (hpair u hu v hv),
        hnn ω u v (hpair u hu v hv)⟩
  refine IsOs.mono_scale HD zero_le_one (by positivity) ?_
  have e1 : (profileConst m Ct Cl + 1) * Q K A s =
      profileConst m Ct Cl * Q K A s + Q K A s := by ring
  rw [e1]
  linarith only [hlog]

/-- The short profile estimate, from the tree bound and slab comparison. -/
theorem overview_short_profiles_of (hT : Contracts.TreeStatement.{u})
    (hS : Contracts.SlabStatement.{u}) :
    ∀ (m : ℕ), 1 ≤ m → ∀ X : Setting.{u} m, X.IsNormalized → ∀ b : ℝ, X.IsUpperBound b →
      ∀ Cstar : ℝ, 0 < Cstar → ∃ C : ℝ, 0 < C ∧ ∀ c₁ : ℝ, 0 < c₁ → ∀ K : ℕ,
        ∃ N₀ : ℝ, ∀ A N : ℝ, N₀ ≤ N → Standing X Cstar K A N → ∀ s : ℝ,
          c₁ * N ≤ s → s ≤ N / 4 → ∀ p : CubePair m, p.IsAdmissible s (W K A s) (3 / 2) →
            Cited.IsOs X.P 1 (C * Q K A s) (fun ω =>
              ⨆ (u : p.first) (v : p.second), |X.passTime ω u v - dist (u : Pt m) v|) ∧
            Cited.IsOs X.P 1 (C * Q K A s) (fun ω =>
              ⨆ (u : p.first) (v : p.second),
                |X.slabTime b p.slab ω u v - dist (u : Pt m) v|) := by
  intro m hm X hX b hb Cstar _
  obtain ⟨Bd, hBd0, hBd⟩ := exists_upperBound X
  obtain ⟨Ct, hCt, hT'⟩ := hT m hm X hX
  obtain ⟨CS, hCS, hS', -⟩ := hS m hm X hX b hb
  have hC : 0 < profileConst m Ct 2 := by
    unfold profileConst
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  refine ⟨profileConst m Ct 2 + 1, by positivity, fun c₁ hc₁ K => ?_⟩
  obtain ⟨N₀, hN₀⟩ := exists_profile_thresholds m Cstar CS c₁ hc₁
  refine ⟨N₀, fun A N hN hst s hs1 hs2 p hp => ?_⟩
  obtain ⟨hK, hA, hN2, hP, hReg⟩ := hst
  obtain ⟨hs256, hW, hlog⟩ := hN₀ K hK A N hA hN hReg s hs1 (by linarith only [hs2, hN2])
  obtain ⟨HT, HD⟩ := overview_profile_bounds_of X hb hBd hBd0.le hCS hS' hK hA hs256 hCt two_pos hW hlog
    (fun x e he B hB hdiam hline => hT' K A N hK hA hN2 hP (s / 16) (by linarith only [hs256])
      (by linarith only [hs2, hs256]) x e he B hB hdiam hline)
    (line_of_premise hm hK hA hP (by linarith only [hs256]) hs2) p hp
  have hQ : 0 < Q K A s := Q_pos (by linarith only [hA]) (by linarith only [hs256])
  exact ⟨HT.mono_scale zero_le_one (by positivity) (by linarith only [hQ]), HD⟩

/-- The short profile estimate for wider offsets. -/
theorem overview_short_profiles :
    ∀ (m : ℕ), 1 ≤ m → ∀ X : Setting.{u} m, X.IsNormalized → ∀ b : ℝ, X.IsUpperBound b →
      ∀ Cstar : ℝ, 0 < Cstar → ∃ C : ℝ, 0 < C ∧ ∀ c₁ : ℝ, 0 < c₁ → ∀ K : ℕ,
        ∃ N₀ : ℝ, ∀ A N : ℝ, N₀ ≤ N → Standing X Cstar K A N → ∀ s : ℝ,
          c₁ * N ≤ s → s ≤ N / 4 → ∀ p : CubePair m, p.IsAdmissible s (W K A s) (3 / 2) →
            Cited.IsOs X.P 1 (C * Q K A s) (fun ω =>
              ⨆ (u : p.first) (v : p.second), |X.passTime ω u v - dist (u : Pt m) v|) ∧
            Cited.IsOs X.P 1 (C * Q K A s) (fun ω =>
              ⨆ (u : p.first) (v : p.second),
                |X.slabTime b p.slab ω u v - dist (u : Pt m) v|) :=
  overview_short_profiles_of Proofs.Profiles.treeStatement_holds slabStatement_holds

end IsotropicVariance.Paper.Closing
