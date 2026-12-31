/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScPen.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Order.Basic
public import LeanPool.FPPFluctuations.Lattice.Planar.Defs
import LeanPool.FPPFluctuations.Lattice.ScPen.Gap
import LeanPool.FPPFluctuations.Lattice.ScWidth.Spec
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.Planar.Monge
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Estimates for the two endpoint penalties

The square-root penalty has a strictly positive second derivative bounded
in terms of the smoothing parameter. The asymmetric linear term cancels the
secant contribution when the endpoint derivative is put in physical units.
-/

public section

namespace FPPLattice

open CurvatureVariance Filter Set
open scoped Topology

private theorem sc_pen_width_pos (c : ScStripFrame) (μ : PtNorm 1) : 0 < c.width μ :=
  (scWidth_spec μ (by exact_mod_cast (zero_lt_one.trans_le c.hn)) c.hQ c.t).1

private theorem sc_pen_abs_secant_add_ratio_le (c : ScStripFrame) (μ : PtNorm 1) :
    |c.secant μ| + c.Q / c.width μ ≤ μ.val (pt2 0 1) := by
  have hn : 0 < (c.n : ℝ) := by exact_mod_cast (zero_lt_one.trans_le c.hn)
  have ⟨hw, hspec⟩ := scWidth_spec μ hn c.hQ c.t
  let u := c.width μ / c.n
  have hu : 0 < u := div_pos hw hn
  have hq : c.Q / c.width μ = secondDiff μ c.t u / u := by
    change c.Q / c.width μ = secondDiff μ c.t u / (c.width μ / c.n)
    rw [← hspec]
    change (c.n : ℝ) * secondDiff μ c.t u / c.width μ = _
    field_simp [hw.ne', hn.ne']
  have hp := (le_abs_self _).trans (abs_slopeCost_sub_le μ (c.t + u) c.t)
  have hm := (le_abs_self _).trans (abs_slopeCost_sub_le μ (c.t - u) c.t)
  rw [add_sub_cancel_left, abs_of_pos hu] at hp
  rw [sub_sub_cancel_left, abs_neg, abs_of_pos hu] at hm
  have hplus : symmSecant μ c.t u + secondDiff μ c.t u / u =
      (slopeCost μ (c.t + u) - slopeCost μ c.t) / u := by
    unfold symmSecant secondDiff
    field_simp
    ring
  have hminus : -symmSecant μ c.t u + secondDiff μ c.t u / u =
      (slopeCost μ (c.t - u) - slopeCost μ c.t) / u := by
    unfold symmSecant secondDiff
    field_simp
    ring
  have hleft := (div_le_iff₀ hu).mpr hm
  have hright := (div_le_iff₀ hu).mpr hp
  rw [← hminus] at hleft
  rw [← hplus] at hright
  rw [hq, ← le_sub_iff_add_le, abs_le]
  change -(μ.val (pt2 0 1) - secondDiff μ c.t u / u) ≤ symmSecant μ c.t u ∧
    symmSecant μ c.t u ≤ μ.val (pt2 0 1) - secondDiff μ c.t u / u
  exact ⟨by linarith only [hleft], by linarith only [hright]⟩

private theorem sc_pen_sqrt_pos {lam : ℝ} (hlam : 0 < lam) (s : ℝ) :
    0 < Real.sqrt (lam ^ 2 + s ^ 2) :=
  Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (sq_pos_of_pos hlam) (sq_nonneg _))

private theorem sc_pen_abs_le_sqrt (lam s : ℝ) : |s| ≤ Real.sqrt (lam ^ 2 + s ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

private theorem sc_pen_abs_div_sqrt_le_one {lam : ℝ} (hlam : 0 < lam) (s : ℝ) :
    |s / Real.sqrt (lam ^ 2 + s ^ 2)| ≤ 1 := by
  rw [abs_div, abs_of_pos (sc_pen_sqrt_pos hlam s)]
  exact (div_le_one (sc_pen_sqrt_pos hlam s)).mpr (sc_pen_abs_le_sqrt lam s)

private theorem sc_pen_sqrt_hasDerivAt {lam : ℝ} (hlam : 0 < lam) (s : ℝ) :
    HasDerivAt (fun x : ℝ => Real.sqrt (lam ^ 2 + x ^ 2)) (s / Real.sqrt (lam ^ 2 + s ^ 2)) s := by
  have hsq := ((hasDerivAt_id s).pow 2).const_add (lam ^ 2)
  have h := hsq.sqrt (show lam ^ 2 + s ^ 2 ≠ 0 from
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos hlam) (sq_nonneg _)).ne')
  convert h using 1
  · funext x
    simp only [Pi.pow_apply, id_eq]
  · simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    field_simp [(sc_pen_sqrt_pos hlam s).ne']

private theorem sc_pen_ratio_hasDerivAt {lam : ℝ} (hlam : 0 < lam) (s : ℝ) :
    HasDerivAt (fun x : ℝ => x / Real.sqrt (lam ^ 2 + x ^ 2))
      (lam ^ 2 / Real.sqrt (lam ^ 2 + s ^ 2) ^ 3) s := by
  let R := Real.sqrt (lam ^ 2 + s ^ 2)
  have hR : 0 < R := sc_pen_sqrt_pos hlam s
  have hR2 : R ^ 2 = lam ^ 2 + s ^ 2 := Real.sq_sqrt (by positivity)
  have h := (hasDerivAt_id s).div (sc_pen_sqrt_hasDerivAt hlam s) hR.ne'
  convert h using 1
  · rfl
  · change lam ^ 2 / R ^ 3 = (1 * R - s * (s / R)) / R ^ 2
    field_simp
    nlinarith only [hR2]

private theorem sc_pen_ratio_deriv_le {lam : ℝ} (hlam : 0 < lam) (s : ℝ) :
    lam ^ 2 / Real.sqrt (lam ^ 2 + s ^ 2) ^ 3 ≤ 1 / lam := by
  have hR := sc_pen_sqrt_pos hlam s
  have hlamR : lam ≤ Real.sqrt (lam ^ 2 + s ^ 2) := by
    have h := sc_pen_abs_le_sqrt s lam
    rwa [abs_of_pos hlam, add_comm] at h
  have hc := pow_le_pow_left₀ hlam.le hlamR 3
  apply (div_le_div_iff₀ (pow_pos hR 3) hlam).mpr
  rw [one_mul]
  simpa only [pow_succ _ 2] using hc

private theorem sc_pen_affine_sqrt_deriv {lam A B : ℝ} (hlam : 0 < lam) (s : ℝ) :
    HasDerivAt (fun x => A * Real.sqrt (lam ^ 2 + x ^ 2) + B * x)
      (A * (s / Real.sqrt (lam ^ 2 + s ^ 2)) + B) s :=
  ((sc_pen_sqrt_hasDerivAt hlam s).const_mul A).add (hasDerivAt_const_mul B)

private theorem sc_pen_affine_sqrt_lower {lam A B : ℝ} (hA : 0 ≤ A)
    (hAB : 1 / 2 ≤ A - |B|) (s : ℝ) :
    |s| / 2 ≤ A * Real.sqrt (lam ^ 2 + s ^ 2) + B * s := by
  have h := (neg_abs_le (B * s))
  rw [abs_mul] at h
  calc
    |s| / 2 = 1 / 2 * |s| := by ring
    _ ≤ (A - |B|) * |s| := mul_le_mul_of_nonneg_right hAB (abs_nonneg _)
    _ = A * |s| + -(|B| * |s|) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (sc_pen_abs_le_sqrt lam s) hA) h

private theorem sc_pen_affine_sqrt_estimates {lam A B L H : ℝ} (hlam : 0 < lam)
    (hA : 0 < A) (hL : A + |B| ≤ L) (hH : A / lam ≤ H) :
    StrictConvexOn ℝ univ (fun x => A * Real.sqrt (lam ^ 2 + x ^ 2) + B * x) ∧
      (∀ s : ℝ, |deriv (fun x => A * Real.sqrt (lam ^ 2 + x ^ 2) + B * x) s| ≤ L) ∧
      ∀ s r : ℝ, |deriv (fun x => A * Real.sqrt (lam ^ 2 + x ^ 2) + B * x) s -
        deriv (fun x => A * Real.sqrt (lam ^ 2 + x ^ 2) + B * x) r| ≤ H * |s - r| := by
  let F : ℝ → ℝ := fun x => A * Real.sqrt (lam ^ 2 + x ^ 2) + B * x
  have hD (s : ℝ) := sc_pen_affine_sqrt_deriv (A := A) (B := B) hlam s
  have hD' : deriv F = fun s => A * (s / Real.sqrt (lam ^ 2 + s ^ 2)) + B :=
    funext fun s => (hD s).deriv
  have hD2 (s : ℝ) : HasDerivAt (deriv F)
      (A * (lam ^ 2 / Real.sqrt (lam ^ 2 + s ^ 2) ^ 3)) s := by
    rw [hD']
    exact ((sc_pen_ratio_hasDerivAt hlam s).const_mul A).add_const B
  change StrictConvexOn ℝ univ F ∧ (∀ s, |deriv F s| ≤ L) ∧
    ∀ s r, |deriv F s - deriv F r| ≤ H * |s - r|
  refine ⟨?_, ?_, ?_⟩
  · apply strictConvexOn_univ_of_deriv2_pos (show Continuous F from
      continuous_iff_continuousAt.mpr fun x => (hD x).continuousAt)
    intro s
    change 0 < deriv (deriv F) s
    rw [(hD2 s).deriv]
    exact mul_pos hA (div_pos (sq_pos_of_pos hlam) (pow_pos (sc_pen_sqrt_pos hlam s) _))
  · intro s
    rw [hD']
    refine (abs_add_le _ _).trans ((add_le_add_left ?_ _).trans hL)
    rw [abs_mul, abs_of_pos hA]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (sc_pen_abs_div_sqrt_le_one hlam s) hA.le
  · intro s r
    have hdif (x : ℝ) (_ : x ∈ (univ : Set ℝ)) := (hD2 x).differentiableAt
    have hbound (x : ℝ) (_ : x ∈ (univ : Set ℝ)) : ‖deriv (deriv F) x‖ ≤ H := by
      rw [(hD2 x).deriv, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left (sc_pen_ratio_deriv_le hlam x) hA.le).trans
        (by rwa [mul_one_div])
    simpa only [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_deriv_le hdif hbound convex_univ (mem_univ r) (mem_univ s)

private theorem sc_pen_symm_estimates {M lam p w mv k : ℝ} (hM : 1 ≤ M) (hlam : 0 < lam)
    (hw : 0 ≤ w) (hp : |p| ≤ mv - k) (hm : M * w ≤ k / 2) (i : Fin 2) :
    StrictConvexOn ℝ univ (scPenSym M lam) ∧
      (∀ s : ℝ, |s| / 2 ≤ scPenSym M lam s ∧ HasDerivAt (scPenSym M lam)
        (deriv (scPenSym M lam) s) s ∧ |deriv (scPenSym M lam) s| ≤ M ∧
        |(if i = 0 then p else -p) + w * deriv (scPenSym M lam) s| ≤ mv - k / 2) ∧
      ∀ s r : ℝ, |deriv (scPenSym M lam) s - deriv (scPenSym M lam) r| ≤ (M / lam) * |s - r| := by
  have hMp := zero_lt_one.trans_le hM
  have hL : M + |(0 : ℝ)| ≤ M := by simp
  obtain ⟨hc, hD, hLip⟩ := sc_pen_affine_sqrt_estimates (H := M / lam) hlam hMp hL le_rfl
  simp only [zero_mul, add_zero] at hc hD hLip
  refine ⟨hc, fun s => ?_, hLip⟩
  have hl := sc_pen_affine_sqrt_lower (lam := lam) hMp.le (B := 0)
    (by simpa only [abs_zero, sub_zero] using (by linarith only [hM] : 1 / 2 ≤ M)) s
  simp only [zero_mul, add_zero] at hl
  have hd : HasDerivAt (scPenSym M lam) _ s :=
    (sc_pen_sqrt_hasDerivAt hlam s).const_mul M
  refine ⟨hl, hd.deriv ▸ hd, hD s, ?_⟩
  have he : |(if i = 0 then p else -p)| = |p| := by split <;> simp only [abs_neg]
  refine (abs_add_le _ _).trans ?_
  rw [he, abs_mul, abs_of_nonneg hw]
  have h := mul_le_mul_of_nonneg_left (hD s) hw
  change w * |deriv (scPenSym M lam) s| ≤ _ at h
  rw [mul_comm w M] at h
  linarith only [hp, h.trans hm]

private theorem sc_pen_asymm_estimates {mv δ lam p w d : ℝ} (hlam : 0 < lam)
    (hδ : 0 < δ) (hd : 0 < d) (hw : 0 < w) (hwd : d / 2 ≤ w)
    (hwδ : 4 * δ ≤ w) (hp : |p| + w ≤ mv) (i : Fin 2) :
    StrictConvexOn ℝ univ (scPenAsym mv δ lam p (1 / w) (if i = 0 then 1 else -1)) ∧
      (∀ s : ℝ, let φ := scPenAsym mv δ lam p (1 / w) (if i = 0 then 1 else -1)
        |s| / 2 ≤ φ s ∧ HasDerivAt φ (deriv φ s) s ∧
        |deriv φ s| ≤ max 1 ((2 / d) * (mv + mv)) ∧
        |(if i = 0 then p else -p) + w * deriv φ s| ≤ mv - δ) ∧
      ∀ s r : ℝ, let φ := scPenAsym mv δ lam p (1 / w) (if i = 0 then 1 else -1)
        |deriv φ s - deriv φ r| ≤ ((2 / d) * mv / lam) * |s - r| := by
  let e : ℝ := if i = 0 then 1 else -1
  let A := (1 / w) * (mv - δ)
  let B := -((1 / w) * (e * p))
  let φ := scPenAsym mv δ lam p (1 / w) e
  have hφ : φ = fun s => A * Real.sqrt (lam ^ 2 + s ^ 2) + B * s := by
    funext s
    dsimp only [φ, scPenAsym, A, B]
    ring
  have he : |e| = 1 := by dsimp only [e]; split <;> norm_num
  have hep : e * p = (if i = 0 then p else -p) := by
    dsimp only [e]
    split <;> simp only [one_mul, neg_one_mul]
  have hinv : 1 / w ≤ 2 / d := by
    apply (div_le_div_iff₀ hw hd).mpr
    linarith only [hwd]
  have hpos : 0 < mv - δ := by linarith only [hp, hwδ, hδ, abs_nonneg p]
  have hmv : 0 < mv := by linarith only [hpos, hδ]
  have hB : |B| = (1 / w) * |p| := by
    rw [show B = -(1 / w * (e * p)) from rfl, abs_neg, abs_mul, abs_mul,
      abs_of_pos (one_div_pos.mpr hw), he, one_mul]
  have hA : 0 < A := mul_pos (one_div_pos.mpr hw) hpos
  have hAm : A ≤ (2 / d) * mv :=
    mul_le_mul hinv (sub_le_self _ hδ.le) hpos.le (by positivity)
  have hBm : |B| ≤ (2 / d) * mv := by
    rw [hB]
    exact mul_le_mul hinv (by linarith only [hp, hw]) (abs_nonneg _) (by positivity)
  have hL : A + |B| ≤ max 1 ((2 / d) * (mv + mv)) := by
    rw [mul_add]
    exact (add_le_add hAm hBm).trans (le_max_right _ _)
  have hH := div_le_div_of_nonneg_right hAm hlam.le
  have hlower : 1 / 2 ≤ A - |B| := by
    rw [hB, show A = 1 / w * (mv - δ) from rfl, ← mul_sub, one_div_mul_eq_div]
    apply (le_div_iff₀ hw).mpr
    linarith only [hp, hwδ, hw]
  obtain ⟨hc, hD, hLip⟩ := sc_pen_affine_sqrt_estimates hlam hA hL hH
  change StrictConvexOn ℝ univ φ ∧ (∀ s, |s| / 2 ≤ φ s ∧ HasDerivAt φ (deriv φ s) s ∧
      |deriv φ s| ≤ max 1 ((2 / d) * (mv + mv)) ∧
      |(if i = 0 then p else -p) + w * deriv φ s| ≤ mv - δ) ∧
    ∀ s r, |deriv φ s - deriv φ r| ≤ ((2 / d) * mv / lam) * |s - r|
  rw [hφ]
  refine ⟨hc, fun s => ?_, hLip⟩
  have hdφ := sc_pen_affine_sqrt_deriv (A := A) (B := B) hlam s
  refine ⟨sc_pen_affine_sqrt_lower hA.le hlower s, hdφ.deriv ▸ hdφ, hD s, ?_⟩
  rw [hdφ.deriv, ← hep]
  have hcancel : e * p + w * (A * (s / Real.sqrt (lam ^ 2 + s ^ 2)) + B) =
      (mv - δ) * (s / Real.sqrt (lam ^ 2 + s ^ 2)) := by
    dsimp only [A, B]
    have hmul : w * (1 / w) = 1 := by rw [mul_one_div_cancel hw.ne']
    rw [mul_add, ← mul_assoc w, ← mul_assoc w, hmul, one_mul, ← neg_mul_eq_mul_neg,
      ← mul_assoc, hmul, one_mul]
    ring
  rw [hcancel, abs_mul, abs_of_pos hpos]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (sc_pen_abs_div_sqrt_le_one hlam s) hpos.le

theorem sc_penalty_estimates (μ : PtNorm 1) (hS : StrictConvex ℝ {z : Pt 1 | μ.val z ≤ 1})
    (c : ℕ → ScStripFrame) (ht : ∀ j, |(c j).t| ≤ 2)
    (hu : Tendsto (fun j => (c j).width μ / (c j).n) atTop (𝓝 0))
    (d : ℝ) (hd : Tendsto (fun j => (c j).Q / (c j).width μ) atTop (𝓝 d))
    (mode : ScPenaltyChoice) (lam : ℝ) (hlam : 0 < lam) (_hlam₁ : lam ≤ 1)
    (hmode : match mode with
      | .symm M => 1 ≤ M ∧ d = 0
      | .asymm δ => 0 < δ ∧ 4 * δ < d) :
    ∃ κ L H : ℝ, 0 < κ ∧ 1 ≤ L ∧ 0 < H ∧
      ∀ᶠ j in atTop,
        let φ := (c j).penalty μ mode lam
        let p := (c j).secant μ
        let wQ := (c j).Q / (c j).width μ
        ∀ i : Fin 2, StrictConvexOn ℝ univ (φ i) ∧
          (∀ s : ℝ, |s| / 2 ≤ φ i s ∧ HasDerivAt (φ i) (deriv (φ i) s) s ∧
            |deriv (φ i) s| ≤ L ∧
            |(if i = 0 then p else -p) + wQ * deriv (φ i) s| ≤ μ.val (pt2 0 1) - κ) ∧
          (∀ s r : ℝ, |deriv (φ i) s - deriv (φ i) r| ≤ H * |s - r|) := by
  let mv := μ.val (pt2 0 1)
  have hw (j : ℕ) := sc_pen_width_pos (c j) μ
  have hratio (j : ℕ) := div_pos (c j).hQ (hw j)
  cases mode with
  | symm M =>
      obtain ⟨hM, rfl⟩ := hmode
      obtain ⟨k, u₀, hk, hu₀, hgap⟩ := sc_exists_secant_gap μ hS
      have hMul : Tendsto (fun j => M * ((c j).Q / (c j).width μ)) atTop (𝓝 0) := by
        simpa only [mul_zero] using tendsto_const_nhds.mul hd
      refine ⟨k / 2, M, M / lam, half_pos hk, hM, div_pos (zero_lt_one.trans_le hM) hlam, ?_⟩
      filter_upwards [hu.eventually_lt_const hu₀, hMul.eventually_lt_const (half_pos hk)]
        with j hju hjM
      have hn : 0 < ((c j).n : ℝ) := by exact_mod_cast (zero_lt_one.trans_le (c j).hn)
      exact fun i => sc_pen_symm_estimates hM hlam (hratio j).le
        (hgap _ _ (ht j) (div_pos (hw j) hn) hju.le) hjM.le i
  | asymm δ =>
      obtain ⟨hδ, hδd⟩ := hmode
      have hdpos : 0 < d := by linarith only [hδ, hδd]
      have hdmv : d ≤ mv := le_of_tendsto hd (.of_forall fun j => by
        have h := sc_pen_abs_secant_add_ratio_le (c j) μ
        linarith only [h, abs_nonneg ((c j).secant μ)])
      refine ⟨δ, max 1 ((2 / d) * (mv + mv)), (2 / d) * mv / lam, hδ,
        le_max_left _ _, div_pos (mul_pos (by positivity) (hdpos.trans_le hdmv)) hlam, ?_⟩
      filter_upwards [hd.eventually_const_lt (half_lt_self hdpos), hd.eventually_const_lt hδd]
        with j hjd hjδ
      dsimp only
      intro i
      have hinv : 1 / ((c j).Q / (c j).width μ) = (c j).width μ / (c j).Q := by
        rw [one_div_div]
      rw [show (c j).penalty μ (.asymm δ) lam i =
          scPenAsym mv δ lam ((c j).secant μ) ((c j).width μ / (c j).Q)
            (if i = 0 then 1 else -1) from rfl, ← hinv]
      exact sc_pen_asymm_estimates hlam hδ hdpos (hratio j) hjd.le hjδ.le
        (sc_pen_abs_secant_add_ratio_le (c j) μ) i

theorem sc_penalty_at_zero_tendsto (μ : PtNorm 1) (c : ℕ → ScStripFrame)
    (d : ℝ) (hd : Tendsto (fun j => (c j).Q / (c j).width μ) atTop (𝓝 d))
    (mode : ScPenaltyChoice) (lam : ℝ) (hlam : 0 < lam)
    (hmode : match mode with
      | .symm M => 1 ≤ M ∧ d = 0
      | .asymm δ => 0 < δ ∧ 4 * δ < d) :
    ∀ i : Fin 2, Tendsto (fun j => (c j).penalty μ mode lam i 0) atTop
      (𝓝 (match mode with
        | .symm M => M * lam
        | .asymm δ => (μ.val (pt2 0 1) - δ) * lam / d)) := by
  intro i
  have hroot : Real.sqrt (lam ^ 2 + (0 : ℝ) ^ 2) = lam := by
    rw [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Real.sqrt_sq hlam.le]
  cases mode with
  | symm M =>
      simpa only [ScStripFrame.penalty, scPenSym, hroot] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => M * lam) atTop (𝓝 (M * lam)))
  | asymm δ =>
      obtain ⟨hδ, hδd⟩ := hmode
      have hdpos : 0 < d := by linarith only [hδ, hδd]
      let V := (μ.val (pt2 0 1) - δ) * lam
      have hval (j : ℕ) : (c j).penalty μ (.asymm δ) lam i 0 =
          V / ((c j).Q / (c j).width μ) := by
        simp only [ScStripFrame.penalty, scPenAsym, hroot, mul_zero, sub_zero, V]
        rw [div_div_eq_mul_div, mul_comm, mul_div_assoc]
      simp_rw [hval]
      exact tendsto_const_nhds.div hd hdpos.ne'

/-- Reflecting the transverse coordinate exchanges the two penalty functions. -/
theorem sc_penalty_reflect (c : ScStripFrame) (μ : PtNorm 1) (mode : ScPenaltyChoice)
    (lam s : ℝ) : c.penalty μ mode lam 0 s = c.penalty μ mode lam 1 (-s) := by
  cases mode with
  | symm M => simp only [ScStripFrame.penalty, scPenSym, neg_sq]
  | asymm δ =>
      have h : (1 : Fin 2) ≠ 0 := by decide
      simp only [ScStripFrame.penalty, scPenAsym, neg_sq, ↓reduceIte, h, one_mul,
        neg_one_mul, neg_mul_neg]

/-- Each convex endpoint offer supplies a Monge factor for min-plus composition. -/
theorem sc_penalty_isMonge (c : ScStripFrame) (μ : PtNorm 1) (mode : ScPenaltyChoice)
    (lam : ℝ) (i : Fin 2) (hφ : ConvexOn ℝ univ (c.penalty μ mode lam i)) :
    IsMonge fun a X : ℝ => c.penalty μ mode lam i (X - a) :=
  isMonge_comp_sub hφ

end FPPLattice
