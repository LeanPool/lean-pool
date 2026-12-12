/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.ClippedHullSecantSoundness
public import LeanPool.BlaschkeLebesgue.Certificates.ClippedHullSixEdges
public import LeanPool.BlaschkeLebesgue.Certificates.ShortHullComputation
public import LeanPool.BlaschkeLebesgue.Certificates.CompletionBudgetSoundness

/-! Coverage of radius and squared-edge intervals and their geometric lower bounds. -/

@[expose] public noncomputable section

namespace BlaschkeLebesgue.Certificates.ShortHull

open FixedPoint ClippedHull CompletionBudget ClippedDifferential

/-- The clipped edge derivative and its two partial derivatives have the required signs on a
tile. -/
def EdgeOn (u v l r : ℚ) : Prop :=
  ∀ {R x : ℝ}, 0 ≤ R → (u : ℝ) ≤ R^2 → R^2 ≤ (v : ℝ) → (l : ℝ) ≤ x → x ≤ (r : ℝ) →
    combinedDx R x < 0 ∧ (∃ d, HasDerivAt (combinedDx R) d x ∧ d < 0) ∧
    (∃ d, HasDerivAt (fun t ↦ combinedDx t x) d R ∧ 0 < d)

/-- Rational grid endpoint for the squared edge length subdivision. -/
def edgeCut (i n : ℕ) : ℚ := 1 - (2 / 25 : ℚ) * i / n

theorem edgeTile {i nr j ne : ℕ} (hc : edgeSignCheck 64 10 i j nr ne = true)
    (hs : (rationalInterval 64 (radiusSquaredCut i nr) (radiusSquaredCut (i + 1) nr)).sqrtCheck =
      true) :
    EdgeOn (radiusSquaredCut i nr) (radiusSquaredCut (i + 1) nr) (edgeCut (j + 1) ne) (edgeCut j
      ne) :=
      by
  intro R x hn hR hS hx hy
  exact edgeSigns_sound hc (radiusInterval_contains hn hR hS hs) (edgeSquaredInterval_contains (by
      simpa only [edgeCut, Nat.cast_add, Nat.cast_one] using hx) hy)

theorem joinR {u m v l r : ℚ} (a : EdgeOn u m l r) (b : EdgeOn m v l r) : EdgeOn u v l r := by
  intro R x hn hu hv hl hr
  rcases le_total (R^2) (m : ℝ) with h | h
  · exact a hn hu h hl hr
  · exact b hn h hv hl hr

theorem joinE {u v l m r : ℚ} (a : EdgeOn u v l m) (b : EdgeOn u v m r) : EdgeOn u v l r := by
  intro R x hn hu hv hl hr
  rcases le_total x (m : ℝ) with h | h
  · exact a hn hu hv hl h
  · exact b hn hu hv h hr

theorem edgeSigns (h : EdgeOn radiusSquaredLow (3 / 8) (23 / 25) 1) : EdgeSigns := by
  intro R x hR hS hl hr
  have hn : 0 ≤ R := by linarith
  apply h hn
  · push_cast [radiusSquaredLow]
    nlinarith
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using hS
  · simpa only [Rat.cast_div, Rat.cast_ofNat] using hl
  · simpa only [Rat.cast_one] using hr

theorem baselineSigns (hc : ∀ i : Fin 32, baselineSignCheck 128 8 i 32 = true) : BaselineSigns := by
  intro R hR hS
  obtain ⟨i, hi⟩ := radius_grid_cover hR hS
  exact baselineSign_sound (hc i) hi (by linarith)

/-- Every squared radius in the given interval belongs to a successful radius-check tile. -/
def Radii (u v : ℚ) : Prop := ∀ z : ℝ, (u : ℝ) ≤ z → z ≤ (v : ℝ) →
  ∃ i n : ℕ, radiusCheck i n = true ∧ (radiusSquaredCut i n : ℝ) ≤ z ∧ z ≤ (radiusSquaredCut (i + 1)
      n : ℝ)

theorem radiusTile {i n : ℕ} (hc : radiusCheck i n = true) :
    Radii (radiusSquaredCut i n) (radiusSquaredCut (i + 1) n) :=
  fun _ hl hr ↦ ⟨i,n,hc,hl,hr⟩

theorem joinRadii {u m v : ℚ} (a : Radii u m) (b : Radii m v) : Radii u v := by
  intro z hl hr
  rcases le_total z (m : ℝ) with h | h
  · exact a z hl h
  · exact b z h hr

/-- Rectangle and interval addresses have dyadic denominators. These reindexing
lemmas prove each shared endpoint once for arbitrarily deep subdivisions. -/
def EdgeBox (i nr j ne : ℕ) : Prop :=
  EdgeOn (radiusSquaredCut i nr) (radiusSquaredCut (i + 1) nr) (edgeCut (j + 1) ne) (edgeCut j ne)

/-- The radius cover property restricted to one address of the dyadic subdivision. -/
def RadiusBox (i n : ℕ) : Prop := Radii (radiusSquaredCut i n) (radiusSquaredCut (i + 1) n)

private theorem double_radius_cut (i n : ℕ) :
    radiusSquaredCut (2 * i) (2 * n) = radiusSquaredCut i n := by
  by_cases hn : n = 0
  · simp [radiusSquaredCut, hn]
  · have h : (n : ℚ) ≠ 0 := by exact_mod_cast hn
    push_cast [radiusSquaredCut]
    field_simp

private theorem double_edge_cut (i n : ℕ) : edgeCut (2 * i) (2 * n) = edgeCut i n := by
  by_cases hn : n = 0
  · simp [edgeCut, hn]
  · have h : (n : ℚ) ≠ 0 := by exact_mod_cast hn
    push_cast [edgeCut]
    field_simp

theorem bisectRadius (i nr j ne : ℕ)
    (left : EdgeBox (2 * i) (2 * nr) j ne) (right : EdgeBox (2 * i + 1) (2 * nr) j ne) :
    EdgeBox i nr j ne := by
  have bounds : EdgeOn (radiusSquaredCut (2 * i) (2 * nr)) (radiusSquaredCut (2 * i + 1 + 1) (2 *
    nr))
      (edgeCut (j + 1) ne) (edgeCut j ne) := joinR left right
  simp only [show 2 * i + 1 + 1 = 2 * (i + 1) by omega, double_radius_cut] at bounds
  exact @bounds

theorem bisectEdge (i nr j ne : ℕ)
    (left : EdgeBox i nr (2 * j) (2 * ne)) (right : EdgeBox i nr (2 * j + 1) (2 * ne)) :
    EdgeBox i nr j ne := by
  have bounds : EdgeOn (radiusSquaredCut i nr) (radiusSquaredCut (i + 1) nr)
      (edgeCut (2 * j + 1 + 1) (2 * ne)) (edgeCut (2 * j) (2 * ne)) := joinE right left
  simp only [show 2 * j + 1 + 1 = 2 * (j + 1) by omega, double_edge_cut] at bounds
  exact @bounds

theorem bisectRadii (i n : ℕ)
    (left : RadiusBox (2 * i) (2 * n)) (right : RadiusBox (2 * i + 1) (2 * n)) : RadiusBox i n := by
  have bounds : Radii (radiusSquaredCut (2 * i) (2 * n)) (radiusSquaredCut (2 * i + 1 + 1) (2 * n))
    :=
    joinRadii left right
  simp only [show 2 * i + 1 + 1 = 2 * (i + 1) by omega, double_radius_cut] at bounds
  exact @bounds

private theorem radius_cut_zero : radiusSquaredCut 0 1 = radiusSquaredLow := by
  simp [radiusSquaredCut]

private theorem radius_cut_one : radiusSquaredCut 1 1 = 3 / 8 := by simp [radiusSquaredCut]

theorem edgeDomain (h : EdgeBox 0 1 0 1) : EdgeSigns := by
  change EdgeOn (radiusSquaredCut 0 1) (radiusSquaredCut 1 1) (edgeCut 1 1) (edgeCut 0 1) at h
  rw [radius_cut_zero, radius_cut_one, show edgeCut 1 1 = 23 / 25 by norm_num [edgeCut],
    show edgeCut 0 1 = 1 by norm_num [edgeCut]] at h
  exact edgeSigns @h

theorem radiusDomain (h : RadiusBox 0 1) : Radii radiusSquaredLow (3 / 8) := by
  change Radii (radiusSquaredCut 0 1) (radiusSquaredCut 1 1) at h
  rwa [radius_cut_zero, radius_cut_one] at h

theorem hull_budget (edges : EdgeSigns) (bases : BaselineSigns) (radii : Radii radiusSquaredLow
    (3 / 8))
    (c : BalancedContacts 4 Space) (hR : 60849 / 100000 ≤ c.radius)
    {hne : (clippedOuter c.radius (Set.range c.point)).Nonempty} (hR1 : c.radius ≤ 1) :
    259 / 625 < (47 * bodyVolume (clippedInnerBody c.radius (Set.range c.point) hne hR1) -
      bodyVolume (clippedOuterBody c.radius (Set.range c.point) hne)) / 46 +
      24 / 23 * averageReal c.totalDeficit := by
  have hlow : (radiusSquaredLow : ℝ) ≤ c.radius^2 := by
    push_cast [radiusSquaredLow]
    nlinarith
  have hhigh : c.radius^2 ≤ ((3 / 8 : ℚ) : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using c.radius_sq_le (by decide)
  obtain ⟨i,n,hcheck,hlo,hhi⟩ := radii _ hlow hhigh
  unfold radiusCheck at hcheck
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨hparam,hs0⟩,hs1⟩,heval⟩ := hcheck
  obtain ⟨hz,hquarter,_,hupper,hE0,hE1⟩ := hparam
  cases he : secantEvaluation 64 8 i n with
  | none => simp [he] at heval
  | some result =>
    rcases result with ⟨s,m⟩
    simp only [he, Bool.and_eq_true, decide_eq_true_eq] at heval
    obtain ⟨hslope,hmargin⟩ := secantEvaluation_sound he hs0 hs1
    have hsmall : (1 / 4 : ℝ) < (radiusSquaredCut i n : ℝ) := by
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).2
        hquarter
    have hupper' : (radiusSquaredCut (i + 1) n : ℝ) ≤ 3 / 8 := by
      simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 hupper
    have hz' : (60849 / 100000 : ℝ)^2 ≤ (radiusSquaredCut i n : ℝ) := by
      simpa only [radiusSquaredLow, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le
        (K := ℝ)).2 hz
    have hE : 0 < (secantBudget i n : ℝ) := (Rat.cast_pos (K := ℝ)).2 hE0
    have hEt : (secantBudget i n : ℝ) ≤ 2 / 25 := by
      simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 hE1
    have hLoS := Real.sq_sqrt (show 0 ≤ (radiusSquaredCut i n : ℝ) by linarith)
    have hHiS := Real.sq_sqrt (show 0 ≤ (radiusSquaredCut (i + 1) n : ℝ) by nlinarith)
    have hLoR : 60849 / 100000 ≤ Real.sqrt (radiusSquaredCut i n : ℝ) := by
      nlinarith [Real.sqrt_nonneg (radiusSquaredCut i n : ℝ)]
    have hHiR : c.radius ≤ Real.sqrt (radiusSquaredCut (i + 1) n : ℝ) := by
      nlinarith [Real.sqrt_nonneg (radiusSquaredCut (i + 1) n : ℝ)]
    have hLA : 16 * (3 / 8 - (radiusSquaredCut (i + 1) n : ℝ)) ≤ c.totalDeficit := by
      linarith [c.deficit_lower]
    have hAE : c.totalDeficit ≤ (secantBudget i n : ℝ) := by
      unfold secantBudget
      push_cast
      apply (le_div_iff₀ (show 0 < 1 - 8 * (3 / 8 - (radiusSquaredCut i n : ℝ)) by linarith)).2
      nlinarith [c.deficit_upper_mul, mul_nonneg c.totalDeficit_nonneg (sub_nonneg.mpr hlo)]
    have hsl := (Interval.pos_of_positiveCheck hslope heval.1).le
    rw [secantSlope_manuscript (by linarith : 1 / 2 < Real.sqrt (radiusSquaredCut (i + 1) n : ℝ))
      (by
      linarith)] at hsl
    have hv := c.clipped_volume_combination_ge_bucket_of_signs (hne := hne) edges bases hLoR
      ((Real.sqrt_le_iff).2 ⟨by linarith, hlo⟩) hHiR (hHiS.trans_le hupper') hE hEt hAE hLA hsl hR1
    have hm : secantResponse i n - 24 / 23 * average (16 * (3 / 8 - radiusSquaredCut (i + 1) n)) <
      dyadic 64
      m.lo := by
      simpa only [secantResponse, mul_assoc] using heval.2
    have hmargin' := (Rat.cast_lt (K := ℝ)).2 hm
    push_cast [dyadic_cast, average_cast] at hmargin'
    have hnumeric := hmargin.1
    rw [secantBound_manuscript (by linarith : 1 / 2 < Real.sqrt (radiusSquaredCut i n : ℝ)),
        secantSlope_manuscript (by linarith : 1 / 2 < Real.sqrt (radiusSquaredCut (i + 1) n : ℝ))
          (by
          linarith)] at hnumeric
    linarith only [hv, hnumeric, hmargin', averageReal_mono hLA]

end BlaschkeLebesgue.Certificates.ShortHull
