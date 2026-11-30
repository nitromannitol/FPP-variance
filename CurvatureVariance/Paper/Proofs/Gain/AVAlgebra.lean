/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import CurvatureVariance.Paper.Defs.Gain
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Data.Set.Card
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic.Positivity

/-!
# The counting of translates

An elementary piece of the proof of Lemma `lem:fewtranslates`, **counting translates met by a
tube**: the projection onto the `e₂` axis of the fine cubes within index distance `r` of the
segment `[j, k]` meets at most `2 + (|j − k| + 2r)/L ≤ 3 + |k − j| + 2r` of the translates of a
block by multiples of `L w e₂` (`encard_translates_meet_tube_le`).
-/

@[expose] public section

open Set
open scoped NNReal ENNReal

namespace CurvatureVariance.Paper.Gain

variable {m : ℕ}

/-! ### Counting the translates of a block met by a tube -/

/-- A point of the segment `[x, y]` of `ℝ^{d−1}` has its coordinates between those of `x` and
`y`. -/
theorem coord_mem_uIcc_of_mem_segment {x y p : EuclideanSpace ℝ (Fin m)}
    (hp : p ∈ segment ℝ x y) (c : Fin m) : p c ∈ uIcc (x c) (y c) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
  have h : (a • x + b • y) c = a * x c + b * y c := by simp
  rw [h, mem_uIcc]
  have hb' : a = 1 - b := by linarith
  subst hb'
  rcases le_total (x c) (y c) with hxy | hxy
  · left
    constructor <;> nlinarith [mul_nonneg hb (sub_nonneg.2 hxy), mul_nonneg ha (sub_nonneg.2 hxy)]
  · right
    constructor <;> nlinarith [mul_nonneg hb (sub_nonneg.2 hxy), mul_nonneg ha (sub_nonneg.2 hxy)]

/-- **The projection of a tube**: an index within distance `r` of the segment `[j, k]` has its
coordinate `c` within `r` of the interval between `j c` and `k c`. -/
theorem coord_bounds_of_mem_tubeIndices {j k j' : Fin m → ℤ} {r : ℝ} (hr : 0 ≤ r)
    (hj' : j' ∈ tubeIndices j k (ENNReal.ofReal r)) (c : Fin m) :
    min (j c : ℝ) (k c) - r ≤ j' c ∧ (j' c : ℝ) ≤ max (j c : ℝ) (k c) + r := by
  have hd : Metric.infDist (transversePoint j')
      (segment ℝ (transversePoint j) (transversePoint k)) ≤ r :=
    (ENNReal.ofReal_le_ofReal_iff hr).1 hj'
  have hne : (segment ℝ (transversePoint j) (transversePoint k)).Nonempty :=
    ⟨_, left_mem_segment ℝ _ _⟩
  have key : ∀ ε > 0, min (j c : ℝ) (k c) - r - ε < j' c ∧
      (j' c : ℝ) < max (j c : ℝ) (k c) + r + ε := by
    intro ε hε
    obtain ⟨p, hp, hdp⟩ := (Metric.infDist_lt_iff hne).1 (show _ < r + ε by linarith)
    have hpc := coord_mem_uIcc_of_mem_segment hp c
    have hcoord : |(transversePoint j' c) - p c| ≤ dist (transversePoint j') p := by
      rw [EuclideanSpace.dist_eq]
      have h1 : |(transversePoint j' c) - p c| = Real.sqrt (((transversePoint j' c) - p c) ^ 2) :=
        (Real.sqrt_sq_eq_abs _).symm
      rw [h1]
      refine Real.sqrt_le_sqrt ?_
      have h2 : ((transversePoint j' c) - p c) ^ 2 = dist (transversePoint j' c) (p c) ^ 2 := by
        rw [Real.dist_eq, sq_abs]
      rw [h2]
      exact Finset.single_le_sum (f := fun i => dist (transversePoint j' i) (p i) ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ c)
    have hj'c : transversePoint j' c = (j' c : ℝ) := rfl
    have hjc : transversePoint j c = (j c : ℝ) := rfl
    have hkc : transversePoint k c = (k c : ℝ) := rfl
    rw [hj'c] at hcoord
    rw [mem_uIcc, hjc, hkc] at hpc
    have habs := abs_lt.1 (hcoord.trans_lt hdp)
    rcases hpc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · constructor
      · linarith [min_le_left (j c : ℝ) (k c)]
      · linarith [le_max_right (j c : ℝ) (k c)]
    · constructor
      · linarith [min_le_right (j c : ℝ) (k c)]
      · linarith [le_max_left (j c : ℝ) (k c)]
  constructor
  · refine le_of_forall_pos_lt_add fun ε hε => ?_
    linarith [(key ε hε).1]
  · refine le_of_forall_pos_lt_add fun ε hε => ?_
    linarith [(key ε hε).2]

/-- The integers `s` with `α < L s ≤ β` number at most `(β − α)/L + 1`. -/
theorem card_filter_mul_mem_Ioc_le {L : ℕ} (hL : 1 ≤ L) {α β : ℝ} (hαβ : α ≤ β) (S : Finset ℤ)
    (hS : ∀ s ∈ S, α < (L : ℝ) * s ∧ (L : ℝ) * s ≤ β) :
    (S.card : ℝ) ≤ (β - α) / L + 1 := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hsub : S ⊆ Finset.Ioc ⌊α / L⌋ ⌊β / L⌋ := by
    intro s hs
    obtain ⟨h1, h2⟩ := hS s hs
    rw [Finset.mem_Ioc]
    constructor
    · rw [Int.floor_lt, div_lt_iff₀ hL0]
      linarith
    · rw [Int.le_floor, le_div_iff₀ hL0]
      linarith
  have hcard := Finset.card_le_card hsub
  rw [Int.card_Ioc] at hcard
  have h1 : ((S.card : ℕ) : ℝ) ≤ ((⌊β / L⌋ - ⌊α / L⌋).toNat : ℝ) := by exact_mod_cast hcard
  have h2 : ((⌊β / L⌋ - ⌊α / L⌋).toNat : ℝ) ≤ max ((⌊β / L⌋ : ℝ) - ⌊α / L⌋) 0 := by
    rcases le_total 0 (⌊β / L⌋ - ⌊α / L⌋) with h | h
    · have e : (((⌊β / L⌋ - ⌊α / L⌋).toNat : ℕ) : ℝ) = ((⌊β / L⌋ - ⌊α / L⌋ : ℤ) : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg h]
      rw [e]
      push_cast
      exact le_max_left _ _
    · rw [Int.toNat_eq_zero.2 h]
      simp
  have h3 : (⌊β / L⌋ : ℝ) ≤ β / L := Int.floor_le _
  have h4 : α / L - 1 < (⌊α / L⌋ : ℝ) := Int.sub_one_lt_floor _
  have h5 : (β - α) / L = β / L - α / L := sub_div _ _ _
  refine h1.trans (h2.trans (max_le ?_ ?_))
  · linarith
  · have : 0 ≤ (β - α) / L := div_nonneg (by linarith) hL0.le
    linarith

/-- The translate count in the proof of Lemma 6.4. For all integer shifts by the block width,
the number of translates meeting the tube is at most `2 + (|k − j| + 2r)/L`. -/
theorem encard_translates_meet_tube_le (hm : 1 ≤ m) {L : ℕ} (hL : 1 ≤ L) (o g j k : Fin m → ℤ)
    (r : ℝ≥0∞) :
    ({v : ℤ | ∃ j' ∈ tubeIndices j k r, ∀ c : Fin m,
        (L : ℤ) * (g - v • transverseUnit m) c + o c ≤ j' c ∧
          j' c < (L : ℤ) * (g - v • transverseUnit m) c + o c + L}.encard : ℝ≥0∞) ≤
      2 + (ENNReal.ofReal ‖transversePoint (k - j)‖ + 2 * r) / L := by
  classical
  rcases eq_or_ne r ⊤ with hr | hr
  · simp [hr, ENNReal.top_div_of_ne_top]
  set r₀ := r.toReal with hr₀
  have hr0 : 0 ≤ r₀ := ENNReal.toReal_nonneg
  have hrr : r = ENNReal.ofReal r₀ := (ENNReal.ofReal_toReal hr).symm
  set c₀ : Fin m := ⟨0, hm⟩
  set lo : ℝ := min (j c₀ : ℝ) (k c₀)
  set hi : ℝ := max (j c₀ : ℝ) (k c₀)
  set shifts : Set ℤ := {v | ∃ j' ∈ tubeIndices j k r, ∀ c : Fin m,
    (L : ℤ) * (g - v • transverseUnit m) c + o c ≤ j' c ∧
      j' c < (L : ℤ) * (g - v • transverseUnit m) c + o c + L}
  set origins := (fun v : ℤ => g c₀ - v) '' shifts
  set lower : ℝ := lo - r₀ - o c₀ - L
  set upper : ℝ := hi + r₀ - o c₀
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hlohi : lo ≤ hi := min_le_max
  have hinj : Function.Injective (fun v : ℤ => g c₀ - v) := by
    intro v w h
    exact sub_right_inj.mp h
  have hinterval : ∀ s ∈ origins, lower < (L : ℝ) * s ∧ (L : ℝ) * s ≤ upper := by
    rintro s ⟨v, ⟨j', hj', hbox⟩, rfl⟩
    have hproj := coord_bounds_of_mem_tubeIndices hr0 (hrr ▸ hj') c₀
    obtain ⟨h1, h2⟩ := hbox c₀
    have hunit : (v • transverseUnit m) c₀ = v := by
      simp [transverseUnit, c₀]
    simp only [Pi.sub_apply, hunit] at h1 h2
    have h1' : (L : ℝ) * ((g c₀ : ℝ) - v) + o c₀ ≤ j' c₀ := by exact_mod_cast h1
    have h2' : (j' c₀ : ℝ) < (L : ℝ) * ((g c₀ : ℝ) - v) + o c₀ + L := by exact_mod_cast h2
    dsimp only [lower, upper]
    push_cast
    constructor <;> linarith [hproj.1, hproj.2]
  have hfinite : origins.Finite := by
    refine (Finset.finite_toSet (Finset.Ioc ⌊lower / L⌋ ⌊upper / L⌋)).subset ?_
    intro s hs
    obtain ⟨h1, h2⟩ := hinterval s hs
    rw [Finset.mem_coe, Finset.mem_Ioc, Int.floor_lt, Int.le_floor,
      div_lt_iff₀ hL0, le_div_iff₀ hL0]
    exact ⟨by simpa [mul_comm] using h1, by simpa [mul_comm] using h2⟩
  have hordered : lower ≤ upper := by dsimp only [lower, upper]; linarith
  have hbound := card_filter_mul_mem_Ioc_le hL hordered hfinite.toFinset
    (fun s hs => hinterval s (hfinite.mem_toFinset.1 hs))
  have hkj : |((k c₀ : ℝ) - j c₀)| ≤ ‖transversePoint (k - j)‖ := by
    have hc : transversePoint (k - j) c₀ = (k c₀ : ℝ) - j c₀ := by
      simp [transversePoint]
    rw [← hc, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le _ _
  have hhilo : hi - lo ≤ ‖transversePoint (k - j)‖ := by
    have h := abs_le.1 hkj
    simp only [hi, lo]
    rcases le_total (j c₀ : ℝ) (k c₀) with h' | h'
    · rw [max_eq_right h', min_eq_left h']
      linarith [h.2]
    · rw [max_eq_left h', min_eq_right h']
      linarith [h.1]
  have hdiv : (upper - lower) / L ≤ (‖transversePoint (k - j)‖ + 2 * r₀) / L + 1 := by
    rw [div_le_iff₀ hL0]
    dsimp only [lower, upper]
    rw [add_mul, div_mul_cancel₀ _ hL0.ne', one_mul]
    linarith
  have hreal : (hfinite.toFinset.card : ℝ) ≤
      2 + (‖transversePoint (k - j)‖ + 2 * r₀) / L := by linarith
  rw [← hinj.encard_image shifts, hfinite.encard_eq_coe_toFinset_card, ENat.toENNReal_coe]
  calc
    (hfinite.toFinset.card : ℝ≥0∞) = ENNReal.ofReal (hfinite.toFinset.card : ℝ) := by simp
    _ ≤ ENNReal.ofReal (2 + (‖transversePoint (k - j)‖ + 2 * r₀) / L) :=
      ENNReal.ofReal_le_ofReal hreal
    _ = _ := by
      rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_div_of_pos hL0,
        ENNReal.ofReal_add (norm_nonneg _) (by positivity), ENNReal.ofReal_mul (by norm_num), ← hrr]
      norm_num

open Classical in
/-- A bound on the count of translates meeting the tube in a finite range of shifts. -/
theorem card_translates_meet_tube_le (hm : 1 ≤ m) {L : ℕ} (hL : 1 ≤ L) (o g j k : Fin m → ℤ)
    (r : ℝ≥0∞) (V : ℕ) :
    (({v ∈ Finset.range V | ∃ j' ∈ tubeIndices j k r, ∀ c : Fin m,
        (L : ℤ) * (g - ((v : ℕ) : ℤ) • transverseUnit m) c + o c ≤ j' c ∧
          j' c < (L : ℤ) * (g - ((v : ℕ) : ℤ) • transverseUnit m) c + o c + L}).card : ℝ≥0∞) ≤
      3 + ENNReal.ofReal ‖transversePoint (k - j)‖ + 2 * r := by
  set selected := {v ∈ Finset.range V | ∃ j' ∈ tubeIndices j k r, ∀ c : Fin m,
      (L : ℤ) * (g - ((v : ℕ) : ℤ) • transverseUnit m) c + o c ≤ j' c ∧
        j' c < (L : ℤ) * (g - ((v : ℕ) : ℤ) • transverseUnit m) c + o c + L}
  have hsub : Int.ofNat '' (selected : Set ℕ) ⊆ {v : ℤ | ∃ j' ∈ tubeIndices j k r, ∀ c : Fin m,
      (L : ℤ) * (g - v • transverseUnit m) c + o c ≤ j' c ∧
        j' c < (L : ℤ) * (g - v • transverseUnit m) c + o c + L} := by
    rintro v ⟨n, hn, rfl⟩
    exact (Finset.mem_filter.1 hn).2
  have hcount := ENat.toENNReal_mono (Set.encard_le_encard hsub)
  rw [Int.ofNat_injective.encard_image, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe] at hcount
  refine hcount.trans ((encard_translates_meet_tube_le hm hL o g j k r).trans ?_)
  have hL1 : (1 : ℝ≥0∞) ≤ L := by exact_mod_cast hL
  have hdiv : (ENNReal.ofReal ‖transversePoint (k - j)‖ + 2 * r) / (L : ℝ≥0∞) ≤
      ENNReal.ofReal ‖transversePoint (k - j)‖ + 2 * r := by
    simpa only [div_one] using ENNReal.div_le_div_left hL1
      (ENNReal.ofReal ‖transversePoint (k - j)‖ + 2 * r)
  calc
    _ ≤ 2 + (ENNReal.ofReal ‖transversePoint (k - j)‖ + 2 * r) := add_le_add_right hdiv 2
    _ ≤ _ := by
      rw [add_assoc]
      exact add_le_add_left (by norm_num : (2 : ℝ≥0∞) ≤ 3) _

end CurvatureVariance.Paper.Gain
