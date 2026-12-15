/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowPinCore
import LeanPool.FPPFluctuations.Lattice.Planar.StripCrossing
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Data.EReal.Operations
import Mathlib.Tactic.Linarith

/-!
The planar strip inequality gives monotonicity of the difference of two strip costs and convexity
of the mean sequence (power.tex lines 396–417). It also persists after penalizing the terminal
height and taking the infimum (lines 546–561).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

private theorem pow_monge_start_mem {n : ℕ} (k : ℤ) : InStrip 0 n (vtx 0 k) :=
  ⟨le_rfl, Int.natCast_nonneg n⟩

private theorem pow_monge_end_mem {n : ℕ} (y : ℤ) : InStrip 0 n (vtx n y) :=
  ⟨Int.natCast_nonneg n, le_rfl⟩

private theorem pow_monge_strip_ne_top {n : ℕ} (hn : 2 ≤ n) (ω : Config 1) (k y : ℤ) :
    stripTime 0 n ω (vtx 0 k) (vtx n y) ≠ ⊤ :=
  (stripTime_lt_top (by exact_mod_cast hn) ω (pow_monge_start_mem k) (pow_monge_end_mem y)).ne

/-- The planar inequality on the two faces, expressed in real passage times. -/
theorem pow_stripTime_toReal_add_le_of_lt {n : ℕ} (hn : 2 ≤ n) (ω : Config 1)
    {i j a b : ℤ} (hij : i < j) (hab : a < b) :
    (stripTime 0 n ω (vtx 0 i) (vtx n a)).toReal + (stripTime 0 n ω (vtx 0 j) (vtx n b)).toReal ≤
      (stripTime 0 n ω (vtx 0 i) (vtx n b)).toReal + (stripTime 0 n ω (vtx 0 j) (vtx n a)).toReal
        := by
  have h := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨pow_monge_strip_ne_top hn ω i b, pow_monge_strip_ne_top hn ω j a⟩)
    (stripTime_add_stripTime_le_of_lt 0 n ω hij hab)
  rwa [ENNReal.toReal_add (pow_monge_strip_ne_top hn ω i a) (pow_monge_strip_ne_top hn ω j b),
    ENNReal.toReal_add (pow_monge_strip_ne_top hn ω i b) (pow_monge_strip_ne_top hn ω j a)] at h

/-- The difference between the costs from ordered starts is nondecreasing in the terminal height. -/
theorem pow_monotone_stripTime_toReal_sub {n : ℕ} (hn : 2 ≤ n) (ω : Config 1)
    {i j : ℤ} (hij : i < j) :
    Monotone fun y : ℤ =>
      (stripTime 0 n ω (vtx 0 i) (vtx n y)).toReal -
        (stripTime 0 n ω (vtx 0 j) (vtx n y)).toReal := by
  intro a b hab
  rcases hab.lt_or_eq with hab | rfl
  · have h := pow_stripTime_toReal_add_le_of_lt hn ω hij hab
    dsimp only
    linarith only [h]
  · exact le_rfl

-- The absolute-value difference grows linearly between the centers and is constant outside.
private theorem pow_abs_sub_abs_eq_clamp {a b : ℝ} (hab : a ≤ b) (y : ℝ) :
    |y - a| - |y - b| = 2 * max a (min b y) - a - b := by
  rcases le_total y a with hya | hay
  · have hyb := hya.trans hab
    rw [min_eq_right hyb, max_eq_left hya,
      abs_of_nonpos (sub_nonpos.mpr hya), abs_of_nonpos (sub_nonpos.mpr hyb)]
    ring
  · rcases le_total y b with hyb | hby
    · rw [min_eq_right hyb, max_eq_right hay,
        abs_of_nonneg (sub_nonneg.mpr hay), abs_of_nonpos (sub_nonpos.mpr hyb)]
      ring
    · rw [min_eq_left hby, max_eq_right hab,
        abs_of_nonneg (sub_nonneg.mpr hay), abs_of_nonneg (sub_nonneg.mpr hby)]
      ring

private theorem pow_penalty_add_le {lam a b x y : ℝ}
    (hlam : 0 ≤ lam) (hab : a ≤ b) (hxy : x ≤ y) :
    lam * |x - a| + lam * |y - b| ≤ lam * |x - b| + lam * |y - a| := by
  have h : |x - a| - |x - b| ≤ |y - a| - |y - b| := by
    rw [pow_abs_sub_abs_eq_clamp hab, pow_abs_sub_abs_eq_clamp hab]
    gcongr
  linarith only [mul_le_mul_of_nonneg_left h hlam]

private noncomputable def powPinPrice (μ : PtNorm 1) (n : ℕ) (t p lam : ℝ)
    (ω : Config 1) (k a y : ℤ) : ℝ :=
  (stripTime 0 n ω (vtx 0 k) (vtx n y)).toReal +
    (-(n * slopeCost μ t) - p * ((y : ℝ) - k - n * t) + lam * |(y : ℝ) - a|)

private theorem pow_pinCost_eq_iInf_price (μ : PtNorm 1) {n : ℕ} (hn : 2 ≤ n)
    (t p lam : ℝ) (ω : Config 1) (k a : ℤ) :
    powPinCost μ n t p lam k a ω =
      ⨅ y : ℤ, (powPinPrice μ n t p lam ω k a y : EReal) := by
  unfold powPinCost termCost
  congr 1
  funext y
  rw [powPinPrice]
  conv_rhs =>
    rw [EReal.coe_add, EReal.coe_ennreal_toReal (pow_monge_strip_ne_top hn ω k y)]

private theorem pow_finite_iInf_le_and_exists_lt {f : ℤ → ℝ} {m : EReal}
    (hm : m = ⨅ y : ℤ, (f y : EReal)) (hfinite : ∃ b : ℝ, m = b) :
    (∀ y, m.toReal ≤ f y) ∧ ∀ ε : ℝ, 0 < ε → ∃ y, f y < m.toReal + ε := by
  obtain ⟨r, hr⟩ := hfinite
  rw [hr, EReal.toReal_coe]
  refine ⟨fun y => EReal.coe_le_coe_iff.mp ?_, fun ε hε => ?_⟩
  · rw [← hr, hm]
    exact iInf_le _ y
  · have hlt : m < ((r + ε : ℝ) : EReal) := by
      rw [hr, EReal.coe_lt_coe_iff]
      linarith only [hε]
    rw [hm, iInf_lt_iff] at hlt
    obtain ⟨y, hy⟩ := hlt
    exact ⟨y, EReal.coe_lt_coe_iff.mp hy⟩

/-- The difference of adjusted pin costs from two ordered starts is nondecreasing in the center. -/
theorem pow_pin_monge
    (μ : PtNorm 1) (n : ℕ) (hn : 2 ≤ n) (t p lam : ℝ) (hlam : 0 ≤ lam) (ω : Config 1)
    (hfinite : ∀ k a : ℤ, ∃ b : ℝ, powPinCost μ n t p lam k a ω = b) :
    ∀ i j a b : ℤ, i < j → a < b →
      (powPinCost μ n t p lam i a ω).toReal - (powPinCost μ n t p lam j a ω).toReal ≤
      (powPinCost μ n t p lam i b ω).toReal - (powPinCost μ n t p lam j b ω).toReal := by
  intro i j a b hij hab
  let m k c := (powPinCost μ n t p lam k c ω).toReal
  let price := powPinPrice μ n t p lam ω
  have hbounds (k c : ℤ) := pow_finite_iInf_le_and_exists_lt
    (pow_pinCost_eq_iInf_price μ hn t p lam ω k c) (hfinite k c)
  change m i a - m j a ≤ m i b - m j b
  suffices h : m i a + m j b ≤ m i b + m j a by linarith only [h]
  by_contra! h
  let ε := (m i a + m j b - (m i b + m j a)) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith only [h]
  obtain ⟨x, hx⟩ := (hbounds i b).2 ε hε
  obtain ⟨y, hy⟩ := (hbounds j a).2 ε hε
  change price i b x < m i b + ε at hx
  change price j a y < m j a + ε at hy
  have hbudget : price i b x + price j a y < m i a + m j b := by
    dsimp [ε] at hx hy
    linarith only [hx, hy]
  rcases le_or_gt x y with hxy | hyx
  · -- Keep the starts and switch the terminal penalties.
    have hpen := pow_penalty_add_le hlam
      (show (a : ℝ) ≤ b by exact_mod_cast hab.le) (show (x : ℝ) ≤ y by exact_mod_cast hxy)
    have hprice : price i a x + price j b y ≤ price i b x + price j a y := by
      dsimp only [price, powPinPrice]
      linarith only [hpen]
    exact hbudget.not_ge ((add_le_add ((hbounds i a).1 x) ((hbounds j b).1 y)).trans hprice)
  · -- Switch the starts and keep each terminal penalty paired with its height.
    have hstrip := pow_stripTime_toReal_add_le_of_lt hn ω hij hyx
    have hprice : price i a y + price j b x ≤ price i b x + price j a y := by
      dsimp only [price, powPinPrice]
      linarith only [hstrip]
    exact hbudget.not_ge ((add_le_add ((hbounds i a).1 y) ((hbounds j b).1 x)).trans hprice)

private theorem pow_pinPrice_sub_le (μ : PtNorm 1) (n : ℕ) (t p lam : ℝ) (hlam : 0 ≤ lam)
    (ω : Config 1) (k a b y : ℤ) :
    powPinPrice μ n t p lam ω k a y - powPinPrice μ n t p lam ω k b y ≤
      lam * |(a : ℝ) - b| := by
  have h := le_abs_self (|(y : ℝ) - a| - |(y : ℝ) - b|)
  have habs := h.trans (abs_abs_sub_abs_le_abs_sub ((y : ℝ) - a) ((y : ℝ) - b))
  have he : (y : ℝ) - a - ((y : ℝ) - b) = -(↑a - ↑b) := by ring
  rw [he, abs_neg] at habs
  unfold powPinPrice
  linarith only [mul_le_mul_of_nonneg_left habs hlam]

/-- At each start, changing the pin center changes the finite cost by at most
the penalty slope times the center displacement. -/
theorem pow_pin_cost_abs_sub_le (μ : PtNorm 1) (n : ℕ) (hn : 2 ≤ n) (t p lam : ℝ)
    (hlam : 0 ≤ lam) (ω : Config 1) (k a b : ℤ)
    (ha : ∃ r : ℝ, powPinCost μ n t p lam k a ω = r)
    (hb : ∃ r : ℝ, powPinCost μ n t p lam k b ω = r) :
    |(powPinCost μ n t p lam k a ω).toReal - (powPinCost μ n t p lam k b ω).toReal| ≤
      lam * |(a : ℝ) - b| := by
  let m c := (powPinCost μ n t p lam k c ω).toReal
  change |m a - m b| ≤ lam * |(a : ℝ) - b|
  have hle (c d : ℤ)
      (hc : ∃ r : ℝ, powPinCost μ n t p lam k c ω = r)
      (hd : ∃ r : ℝ, powPinCost μ n t p lam k d ω = r) :
      m c - m d ≤ lam * |(c : ℝ) - d| := by
    have hlow := (pow_finite_iInf_le_and_exists_lt
      (pow_pinCost_eq_iInf_price μ hn t p lam ω k c) hc).1
    have hnear := (pow_finite_iInf_le_and_exists_lt
      (pow_pinCost_eq_iInf_price μ hn t p lam ω k d) hd).2
    by_contra! h
    obtain ⟨y, hy⟩ := hnear (m c - m d - lam * |(c : ℝ) - d|) (sub_pos.mpr h)
    change powPinPrice μ n t p lam ω k d y < m d + (m c - m d - lam * |(c : ℝ) - d|) at hy
    exact (not_lt_of_ge (hlow y)) (by
      linarith only [hy, pow_pinPrice_sub_le μ n t p lam hlam ω k c d y])
  refine abs_le.mpr ⟨?_, hle a b ha hb⟩
  have h := hle b a hb ha
  rw [abs_sub_comm (b : ℝ) a] at h
  linarith only [h]

/-- A deterministic strip walk dominates the strip time and has integrable cost
under the first-moment assumption on the edge law. -/
theorem pow_integrable_stripTime_toReal (F : Measure ℝ≥0)
    (hF : Integrable (fun x : ℝ≥0 => (x : ℝ)) F)
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    {n : ℕ} (hn : 2 ≤ n) (k y : ℤ) :
    Integrable (fun ω => (stripTime 0 n ω (vtx 0 k) (vtx n y)).toReal) P := by
  obtain ⟨γ, hγ, _, _⟩ := exists_isStripWalk_isPath_length_le
    (by exact_mod_cast hn : (0 : ℤ) + 2 ≤ (n : ℤ))
    (pow_monge_start_mem k) (pow_monge_end_mem y)
  refine (IsIIDWeights.integrable_walkCost hP γ hF).mono'
    (measurable_stripTime 0 n (vtx 0 k) (vtx n y)).ennreal_toReal.aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  simpa only [ENNReal.coe_toReal] using
    ENNReal.toReal_mono ENNReal.coe_ne_top (stripTime_le_walkCost 0 n ω γ hγ)

private theorem pow_vtx_add_vertical (x y k : ℤ) :
    vtx x y + vtx 0 k = vtx x (y + k) := by
  apply Prod.ext
  · exact add_zero x
  · rfl

/-- The mean strip time depends on the difference of terminal and initial heights. -/
theorem pow_integral_stripTime_toReal_eq (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (n : ℕ) (k y : ℤ) :
    (∫ ω, (stripTime 0 n ω (vtx 0 k) (vtx n y)).toReal ∂P) =
      ∫ ω, (stripTime 0 n ω (vtx 0 0) (vtx n (y - k))).toReal ∂P := by
  have h := identDistrib_stripTime_add F P hP 0 n (vtx 0 k)
  have heval : Measurable (fun f : Vertex 1 × Vertex 1 → ℝ≥0∞ =>
      (f (vtx 0 0, vtx n (y - k))).toReal) :=
    (measurable_pi_apply _).ennreal_toReal
  have hint := (h.comp heval).integral_eq
  change (∫ ω, (stripTime (0 + 0) ((n : ℤ) + 0) ω
    (vtx 0 0 + vtx 0 k) (vtx n (y - k) + vtx 0 k)).toReal ∂P) =
      (∫ ω, (stripTime 0 n ω (vtx 0 0) (vtx n (y - k))).toReal ∂P) at hint
  simpa only [add_zero, pow_vtx_add_vertical, zero_add, sub_add_cancel] using hint

/-- The mean strip time from height zero is discretely convex. Its adjacent increments
are nondecreasing, by the planar inequality at starts zero and one and vertical stationarity. -/
theorem pow_mean_stripTime_convex (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : Integrable (fun x : ℝ≥0 => (x : ℝ)) F)
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    {n : ℕ} (hn : 2 ≤ n) :
    Monotone fun y : ℤ =>
      (∫ ω, (stripTime 0 n ω (vtx 0 0) (vtx n (y + 1))).toReal ∂P) -
        ∫ ω, (stripTime 0 n ω (vtx 0 0) (vtx n y)).toReal ∂P := by
  apply monotone_int_of_le_succ
  intro y
  have hi (k z : ℤ) := pow_integrable_stripTime_toReal F hF P hP hn k z
  have horder : y + 1 < y + 1 + 1 := by omega
  have hmean := integral_mono
    ((hi 0 (y + 1)).add (hi 1 (y + 1 + 1)))
    ((hi 0 (y + 1 + 1)).add (hi 1 (y + 1)))
    (fun ω => pow_stripTime_toReal_add_le_of_lt hn ω (by decide : (0 : ℤ) < 1) horder)
  simp only [Pi.add_apply] at hmean
  rw [integral_add (hi 0 (y + 1)) (hi 1 (y + 1 + 1)),
    integral_add (hi 0 (y + 1 + 1)) (hi 1 (y + 1)),
    pow_integral_stripTime_toReal_eq F P hP n 1 (y + 1 + 1),
    pow_integral_stripTime_toReal_eq F P hP n 1 (y + 1)] at hmean
  simp only [add_sub_cancel_right] at hmean
  linarith only [hmean]

end FPPLattice
