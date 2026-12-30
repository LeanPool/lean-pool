/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.IsC1HolderOnCircle
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.SecondDiff
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.SlopeCost
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.Vtx
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import LeanPool.FPPFluctuations.Curvature.Lower.Dual.Forward
import LeanPool.FPPFluctuations.Curvature.Lower.Strip.Direction
import LeanPool.FPPFluctuations.Lattice.ApGeom.AngleChart
import LeanPool.FPPFluctuations.Lattice.Dual.Support
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPFluctuations.Lattice.StripCompare.Boxes
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing
import LeanPool.FPPFluctuations.Lattice.StripCompare.LocalTests
import LeanPool.FPPFluctuations.Lattice.StripCompare.PathTests
import LeanPool.FPPFluctuations.Lattice.Symm
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Strip versus free passage time for opposite-face endpoints in the interior derivative band. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open CurvatureVariance FPPLattice CurvatureVariance.Infra.FPP SimpleGraph

namespace FPPCurvature

private theorem strip_chord_eq_smul {n : ℕ} (hn : 0 < (n : ℝ)) (a i z : ℤ) :
    point (vtx (a + n) z) - point (vtx a i) =
      (n : ℝ) • pt2 1 (((z : ℝ) - i) / n) := by
  rw [apGeom_pt2_smul, mul_one, mul_div_cancel₀ _ hn.ne']
  apply WithLp.ofLp_injective
  apply Prod.ext
  · change ((a + (n : ℤ) : ℤ) : ℝ) - (a : ℝ) = n
    push_cast
    ring
  · apply PiLp.ext
    intro k
    rfl

private theorem strip_fderiv_neg (μ : PtNorm 1) (w : Pt 1) :
    fderiv ℝ (fun v => μ.val v) (-w) = -fderiv ℝ (fun v => μ.val v) w := by
  have h := fderiv_comp_smul (f := fun v => μ.val v) (x := w) (-1 : ℝ)
  simp only [neg_one_smul] at h
  have hnorm : (fun v : Pt 1 => μ.val (-v)) = (fun v : Pt 1 => μ.val v) :=
    funext (map_neg_eq_map μ.val)
  rw [hnorm] at h
  rw [h, neg_neg]

private theorem strip_crossing_bound {a b : ℤ} {ω : Config 1} {x y : Vertex 1}
    (hx : x.1 = a) (hy : y.1 = b) (hab : a < b)
    {R A : ℝ} (hA : 0 ≤ A * R)
    (p : (latticeGraph 1).Walk x y) (hp : walkCost ω p = passageTime ω x y)
    (hleft : ∀ u ∈ p.support, u.1 = a → ‖point u - point x‖ ≤ R)
    (hright : ∀ v ∈ p.support, v.1 = b → ‖point v - point y‖ ≤ R)
    (hcx : ∀ u ∈ p.support, InStrip a b u → ‖point u - point x‖ ≤ R →
      stripTime a b ω x u ≤ ENNReal.ofReal (A * R))
    (hcy : ∀ v ∈ p.support, InStrip a b v → ‖point v - point y‖ ≤ R →
      stripTime a b ω y v ≤ ENNReal.ofReal (A * R)) :
    stripTime a b ω x y ≤ (passageTime ω x y : ℝ≥0∞) + ENNReal.ofReal (2 * A * R) := by
  obtain ⟨u, hu, v, hv, hua, hvb, q, hq, hcost⟩ :=
    exists_stripCrossing_walkCost_le (ω := ω) p (by omega)
  rw [hx, hy] at hq
  rw [hx] at hua
  rw [hy] at hvb
  have hxu := hcx u hu ⟨by omega, by omega⟩ (hleft u hu hua)
  have hyv := hcy v hv ⟨by omega, by omega⟩ (hright v hv hvb)
  rw [stripTime_symm a b ω y v] at hyv
  have huv := (stripTime_le_walkCost a b ω q hq).trans (ENNReal.coe_le_coe.mpr (hcost.trans_eq hp))
  calc
    _ ≤ stripTime a b ω x u + stripTime a b ω u v + stripTime a b ω v y :=
      (stripTime_triangle a b ω x v y).trans
        (add_le_add_left (stripTime_triangle a b ω x u v) _)
    _ ≤ ENNReal.ofReal (A * R) + (passageTime ω x y : ℝ≥0∞) + ENNReal.ofReal (A * R) :=
      add_le_add (add_le_add hxu huv) hyv
    _ = _ := by
      rw [add_comm (ENNReal.ofReal (A * R)), add_assoc, ← ENNReal.ofReal_add hA hA]
      congr 2
      ring

/-- At cutoff `R`, poor comparison can occur only through geodesic length, free time-constant
tests in a box of radius proportional to `n`, or failed connections to one of the two faces. -/
private theorem exists_strip_measure_add_radius_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hW : AssumptionW 1 F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (hC1 : IsC1HolderOnCircle μ (1 / 4)) (κ : ℝ) (hκ : 0 < κ) :
    ∃ R₀ A D c : ℝ, 1 ≤ R₀ ∧ 0 < A ∧ 0 < D ∧ 0 < c ∧
      ∀ (R : ℝ), R₀ ≤ R → ∀ (n : ℕ), 2 ≤ n → ∀ a i z : ℤ,
        |deriv (slopeCost μ) (((z : ℝ) - i) / n)| ≤ μ.val (pt2 0 1) - κ →
        P {ω | (passageTime ω (vtx a i) (vtx (a + n) z) : ℝ≥0∞) + ENNReal.ofReal (A * R) <
          stripTime a (a + n) ω (vtx a i) (vtx (a + n) z)} ≤
            ENNReal.ofReal (D * ((n : ℝ) ^ 4 * Real.exp (-Real.sqrt R) +
              (n : ℝ) ^ 2 * Real.exp (-(c * R)) + Real.exp (-(c * n)))) := by
  classical
  have hrefl := timeConstant_refl F P hP μ hμ
  have hα : (0 : ℝ) < 1 / 4 := by norm_num
  obtain ⟨L, _hL, hslope⟩ := exists_deriv_slopeCost_eq_bounded μ hα hC1 hrefl κ hκ
  obtain ⟨β, hβ, hforward⟩ := exists_fst_ge_of_fderiv_close μ hα hC1 hrefl κ hκ
  obtain ⟨K, hK, htest⟩ := measure_exists_abs_passageTime_sub_timeConstant_gt_of_mem_finset_le F hW
  obtain ⟨M, B, b, _, hB, hb, hloc⟩ := exists_measure_no_short_geodesic_le F hW L
  obtain ⟨A, C, c, hA, hC, hc, hconn⟩ := exists_measure_stripTime_gt_of_mem_finset_le F hW
  obtain ⟨R₀, hR₀, hdir⟩ := exists_strip_geodesic_support_close μ hC1 hK hβ
  let J := (2 * (M : ℝ) + 1) ^ 2
  let D := J ^ 2 + 2 * J * C + B
  let d := min b c
  have hJ : 0 ≤ J := sq_nonneg _
  have hD₁ : J ^ 2 ≤ D := by
    have hnonneg : 0 ≤ 2 * J * C := by positivity
    dsimp [D]
    linarith only [hB, hnonneg]
  have hD₂ : 2 * J * C ≤ D := by dsimp [D]; linarith only [sq_nonneg J, hB]
  have hD₃ : B ≤ D := le_add_of_nonneg_left (add_nonneg (sq_nonneg J) (by positivity))
  refine ⟨R₀, 2 * A, D, d, hR₀, by positivity, hB.trans_le hD₃, lt_min hb hc, ?_⟩
  intro R hR n hn a i z hder
  let t := ((z : ℝ) - i) / n
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ht := (hslope (deriv (slopeCost μ) t) hder).2 t rfl
  have hs : |(z : ℝ) - i| ≤ L * n := by
    change |((z : ℝ) - i) / n| ≤ L at ht
    rw [abs_div, abs_of_pos hnpos] at ht
    exact (div_le_iff₀ hnpos).mp ht
  let x := vtx a i
  let y := vtx (a + n) z
  let S := stripCompareBox x (M * n)
  have hab : a + 2 ≤ a + (n : ℤ) := by omega
  have hx : InStrip a (a + n) x := ⟨le_rfl, by change a ≤ a + (n : ℤ); omega⟩
  have hy : InStrip a (a + n) y := ⟨by change a ≤ a + (n : ℤ); omega, le_rfl⟩
  have hR₁ := hR₀.trans hR
  let G : Set (Config 1) := {ω | ¬ ∃ p : (latticeGraph 1).Walk x y,
    walkCost ω p = passageTime ω x y ∧ p.length ≤ M * n}
  let T : Set (Config 1) := {ω | ∃ u ∈ S, ∃ v ∈ S,
    K * (max R ‖point v - point u‖) ^ (3 / 4 : ℝ) <
      |(passageTime ω u v : ℝ) - μ.val (point v - point u)|}
  let E (v : Vertex 1) : Set (Config 1) := {ω | ∃ u ∈ S, InStrip a (a + n) u ∧
    ‖point u - point v‖ ≤ R ∧ ENNReal.ofReal (A * R) < stripTime a (a + n) ω v u}
  have hG := hloc P hP n a i z hs
  have hT := htest P hP μ hμ R hR₁ S
  have hEx := hconn P hP a (a + n) hab x hx R hR₁ S
  have hEy := hconn P hP a (a + n) hab y hy R hR₁ S
  have hsub : {ω | (passageTime ω x y : ℝ≥0∞) + ENNReal.ofReal (2 * A * R) <
      stripTime a (a + n) ω x y} ⊆ ((E x ∪ E y) ∪ T) ∪ G := by
    intro ω hω
    by_contra hgood
    rw [mem_union, not_or, mem_union, not_or, mem_union, not_or] at hgood
    obtain ⟨p, hp, hlen⟩ : ∃ p : (latticeGraph 1).Walk x y,
        walkCost ω p = passageTime ω x y ∧ p.length ≤ M * n := not_not.mp hgood.2
    have hmem {u : Vertex 1} (hu : u ∈ p.support) : u ∈ S :=
      stripCompare_mem_box ((norm_point_sub_le_length_of_mem p hu).trans (by exact_mod_cast hlen))
    have hlocal (u v : Vertex 1) (hu : u ∈ S) (hv : v ∈ S) :
        |(passageTime ω u v : ℝ) - μ.val (point v - point u)| ≤
          K * (max R ‖point v - point u‖) ^ (3 / 4 : ℝ) :=
      le_of_not_gt fun h => hgood.1.2 ⟨u, hu, v, hv, h⟩
    have hchord : point y - point x = (n : ℝ) • pt2 1 t :=
      strip_chord_eq_smul hnpos a i z
    have hface (w : Pt 1) (hw : R ≤ ‖w‖)
        (hclose : ‖fderiv ℝ (fun v => μ.val v) w -
          fderiv ℝ (fun v => μ.val v) (point y - point x)‖ ≤ β) :
        w.fst ≠ 0 := by
      have hnorm : 0 < ‖w‖ := zero_lt_one.trans_le (hR₁.trans hw)
      let e : Pt 1 := ‖w‖⁻¹ • w
      have he : ‖e‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.mp hnorm)
      rw [hchord, fderiv_smul_eq μ hnpos] at hclose
      have hclose' : ‖fderiv ℝ (fun v => μ.val v) e -
          fderiv ℝ (fun v => μ.val v) (pt2 1 t)‖ ≤ β := by
        dsimp only [e]
        rwa [fderiv_smul_eq μ (inv_pos.mpr hnorm)]
      have hpos := hforward t e he hder hclose'
      intro hwzero
      change β ≤ ‖w‖⁻¹ * w.fst at hpos
      rw [hwzero, mul_zero] at hpos
      exact hβ.not_ge hpos
    have hnear (u : Vertex 1) (hu : u ∈ p.support) (he : u.1 = a) :
        ‖point u - point x‖ ≤ R := by
      by_contra! hdist
      have hclose := hdir R hR ω p hp
        (fun v hv w hw => hlocal v w (hmem hv) (hmem hw)) u hu hdist.le
      apply hface _ hdist.le hclose
      change (u.1 : ℝ) - (a : ℝ) = 0
      rw [he, sub_self]
    -- Reverse the walk at the right face, then orient its chord toward the right.
    have hpRev : walkCost ω p.reverse = passageTime ω y x := by
      rw [walkCost_reverse, hp, CurvatureVariance.Infra.FPP.passageTime_symm ω x y]
    have hfar (u : Vertex 1) (hu : u ∈ p.support) (he : u.1 = a + (n : ℤ)) :
        ‖point u - point y‖ ≤ R := by
      by_contra! hdist
      have hmem' {v : Vertex 1} (hv : v ∈ p.reverse.support) : v ∈ S :=
        hmem (by simpa only [Walk.support_reverse, List.mem_reverse] using hv)
      have hu' : u ∈ p.reverse.support := by simpa only [Walk.support_reverse, List.mem_reverse]
      using hu
      have hclose := hdir R hR ω p.reverse hpRev
        (fun v hv w hw => hlocal v w (hmem' hv) (hmem' hw)) u hu' hdist.le
      have hclose' : ‖fderiv ℝ (fun v => μ.val v) (-(point u - point y)) -
          fderiv ℝ (fun v => μ.val v) (point y - point x)‖ ≤ β := by
        rw [show point x - point y = -(point y - point x) from (neg_sub _ _).symm,
          strip_fderiv_neg, sub_neg_eq_add] at hclose
        rwa [strip_fderiv_neg, sub_eq_add_neg, ← neg_add, norm_neg]
      have hnorm : R ≤ ‖-(point u - point y)‖ := by
        simpa only [norm_neg] using hdist.le
      apply hface _ hnorm hclose'
      change -((u.1 : ℝ) - ((a + (n : ℤ) : ℤ) : ℝ)) = 0
      rw [he, sub_self, neg_zero]
    exact (not_lt_of_ge (strip_crossing_bound (a := a) (b := a + n) rfl rfl
      (by omega) (by linarith only [hR₁, mul_nonneg hA.le (by linarith : 0 ≤ R)])
      p hp hnear hfar
      (fun u hu hf hd => le_of_not_gt fun hh => hgood.1.1.1 ⟨u, hmem hu, hf, hd, hh⟩)
      (fun u hu hf hd => le_of_not_gt fun hh => hgood.1.1.2 ⟨u, hmem hu, hf, hd, hh⟩))) hω
  have hcard : (S.card : ℝ) ≤ J * (n : ℝ) ^ 2 := by
    have hcast : (S.card : ℝ) ≤ (2 * ((M * n : ℕ) : ℝ) + 1) ^ 2 := by
      exact_mod_cast stripCompare_card_box_le x (M * n)
    refine hcast.trans ?_
    dsimp [J]
    push_cast
    rw [← mul_pow]
    gcongr
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    linarith only [hn']
  have hsmallExp : Real.exp (-(c * R)) ≤ Real.exp (-(d * R)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)))
  have hlargeExp : Real.exp (-(b * n)) ≤ Real.exp (-(d * n)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg
    _)))
  calc
    _ ≤ (P (E x) + P (E y)) + P T + P G := (measure_mono hsub).trans
      ((measure_union_le _ _).trans (add_le_add_left ((measure_union_le _ _).trans
        (add_le_add_left (measure_union_le _ _) _)) _))
    _ ≤ (ENNReal.ofReal ((S.card : ℝ) * C * Real.exp (-(c * R))) +
          ENNReal.ofReal ((S.card : ℝ) * C * Real.exp (-(c * R)))) +
        ENNReal.ofReal ((S.card : ℝ) ^ 2 * Real.exp (-Real.sqrt R)) +
        ENNReal.ofReal (B * Real.exp (-(b * n))) :=
      add_le_add (add_le_add (add_le_add hEx hEy) hT) hG
    _ ≤ _ := by
      have hcard₀ : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
      have hE₀ := mul_nonneg (mul_nonneg hcard₀ hC.le) (Real.exp_nonneg (-(c * R)))
      have hT₀ := mul_nonneg (sq_nonneg (S.card : ℝ)) (Real.exp_nonneg (-Real.sqrt R))
      have hG₀ := mul_nonneg hB.le (Real.exp_nonneg (-(b * n)))
      rw [← ENNReal.ofReal_add hE₀ hE₀,
        ← ENNReal.ofReal_add (add_nonneg hE₀ hE₀) hT₀,
        ← ENNReal.ofReal_add (add_nonneg (add_nonneg hE₀ hE₀) hT₀) hG₀]
      apply ENNReal.ofReal_le_ofReal
      have hex : (S.card : ℝ) * C * Real.exp (-(c * R)) ≤
          J * (n : ℝ) ^ 2 * C * Real.exp (-(d * R)) := by gcongr
      have het : (S.card : ℝ) ^ 2 * Real.exp (-Real.sqrt R) ≤
          (J * (n : ℝ) ^ 2) ^ 2 * Real.exp (-Real.sqrt R) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hcard₀ hcard _) (Real.exp_nonneg _)
      have heg : B * Real.exp (-(b * n)) ≤ D * Real.exp (-(d * n)) := by gcongr
      have hcoef₁ := mul_le_mul_of_nonneg_right hD₁
        (show 0 ≤ (n : ℝ) ^ 4 * Real.exp (-Real.sqrt R) by positivity)
      have hcoef₂ := mul_le_mul_of_nonneg_right hD₂
        (show 0 ≤ (n : ℝ) ^ 2 * Real.exp (-(d * R)) by positivity)
      linarith only [hex, het, heg, hcoef₁, hcoef₂]

private theorem strip_eventually_tail {c R₀ : ℝ} (hc : 0 < c) (hR₀ : 1 ≤ R₀) (p : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let R := R₀ * Real.log n ^ (4 : ℕ)
      1 ≤ Real.log n ∧
        (n : ℝ) ^ 4 * Real.exp (-Real.sqrt R) + (n : ℝ) ^ 2 * Real.exp (-(c * R)) +
          Real.exp (-(c * n)) ≤ 3 * (n : ℝ) ^ (-p) := by
  let q := max p 0 + 4
  have hq : 0 < q := by dsimp [q]; linarith only [le_max_right p 0]
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop := by
    simpa only [Real.sqrt_eq_rpow, Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop (max 1 (max q (q / c))),
    hsqrt.eventually_ge_atTop (2 * q / c), eventually_ge_atTop 2] with n hlogn hsqrtn hn
  let s := Real.log n
  let R := R₀ * s ^ (4 : ℕ)
  have hs : 1 ≤ s := (le_max_left _ _).trans hlogn
  have hs₀ : 0 ≤ s := by linarith
  have hsn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hs₁ : q ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hlogn
  have hs₂ : q ≤ c * s := by
    have hh := ((le_max_right q (q / c)).trans (le_max_right 1 _)).trans hlogn
    linarith only [(div_le_iff₀ hc).mp hh]
  have hsR : s ^ 2 ≤ Real.sqrt R := by
    rw [← Real.sqrt_sq (sq_nonneg s)]
    apply Real.sqrt_le_sqrt
    dsimp [R]
    rw [← pow_mul]
    exact le_mul_of_one_le_left (by positivity) hR₀
  have hsR' : s ^ 2 ≤ R := by
    calc
      _ ≤ s ^ 4 := pow_le_pow_right₀ hs (by norm_num)
      _ ≤ R := le_mul_of_one_le_left (by positivity) hR₀
  have hR₁ : q * s ≤ Real.sqrt R := (mul_le_mul_of_nonneg_right hs₁ hs₀).trans (by simpa only
  [pow_two] using hsR)
  have hR₂ : q * s ≤ c * R := by
    calc
      _ ≤ c * s * s := mul_le_mul_of_nonneg_right hs₂ hs₀
      _ ≤ c * R := by rw [mul_assoc, ← pow_two]; exact mul_le_mul_of_nonneg_left hsR' hc.le
  have hR₃ : q * s ≤ c * n := by
    have hlogBound : s ≤ 2 * Real.sqrt n := by
      have hh := Real.log_le_rpow_div (Nat.cast_nonneg n) (ε := 1 / 2) (by norm_num)
      rw [← Real.sqrt_eq_rpow] at hh
      linarith only [hh]
    have hsc : 2 * q ≤ c * Real.sqrt n := by
      linarith only [(div_le_iff₀ hc).mp hsqrtn]
    calc
      _ ≤ q * (2 * Real.sqrt n) := mul_le_mul_of_nonneg_left hlogBound hq.le
      _ = (2 * q) * Real.sqrt n := by ring
      _ ≤ (c * Real.sqrt n) * Real.sqrt n := mul_le_mul_of_nonneg_right hsc (Real.sqrt_nonneg _)
      _ = _ := by rw [mul_assoc, ← pow_two, Real.sq_sqrt (Nat.cast_nonneg n)]
  have he {t : ℝ} (ht : q * s ≤ t) : Real.exp (-t) ≤ (n : ℝ) ^ (-q) := by
    rw [Real.rpow_def_of_pos hsn]
    apply Real.exp_le_exp.mpr
    change -t ≤ s * -q
    linarith only [ht]
  have hpq : 4 - q ≤ -p := by dsimp [q]; linarith only [le_max_left p 0]
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hterm (k : ℕ) (hk : k ≤ 4) {t : ℝ} (ht : q * s ≤ t) :
      (n : ℝ) ^ k * Real.exp (-t) ≤ (n : ℝ) ^ (-p) := by
    calc
      _ ≤ (n : ℝ) ^ k * (n : ℝ) ^ (-q) := mul_le_mul_of_nonneg_left (he ht) (by positivity)
      _ = (n : ℝ) ^ ((k : ℝ) + -q) := by rw [Real.rpow_add hsn, Real.rpow_natCast]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn' (by
        have hk' : (k : ℝ) ≤ 4 := by exact_mod_cast hk
        linarith only [hk', hpq])
  have ht₃ := hterm 0 (by decide) hR₃
  simp only [pow_zero, one_mul] at ht₃
  exact ⟨hs, by linarith only [hterm 4 le_rfl hR₁, hterm 2 (by decide) hR₂, ht₃]⟩

/-- `s:strip` / `s:stripbd` (pl:1315–1324): strip versus free passage time, under a slope bound on
`g'` instead of strict convexity. (The lower half `T ≤ D` is the landed
  `passageTime_le_stripTime`.) -/
theorem measure_stripTime_gt_passageTime_add_le_of_useful_of_inputs
    (h_secondDiff_le_rpow_and_isC1HolderOnCircle : ∀ (F : Measure ℝ≥0)
      [IsProbabilityMeasure F] (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (ε : ℝ) (_hε : 0 < ε)
      (_hε' : ε < 1 / 2),
      (∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ u : ℝ, 0 < u → u ≤ 1 →
        secondDiff μ t u ≤ C * u ^ ((3 : ℝ) / 2 - ε)) ∧
      IsC1HolderOnCircle μ (1 / 2 - ε) ∧
      (∀ t : ℝ, DifferentiableAt ℝ (slopeCost μ) t) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
        |deriv (slopeCost μ) s - deriv (slopeCost μ) t| ≤ C * |s - t| ^ ((1 : ℝ) / 2 - ε))
    (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hU : UsefulLaw F) (P : Measure (Config 1))
    [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, ∃ Cq : ℝ, 0 < Cq ∧ ∀ n : ℕ, 2 ≤ n → ∀ a i z : ℤ,
      |deriv (slopeCost μ) (((z : ℝ) - i) / n)| ≤ μ.val (pt2 0 1) - κ →
        P {ω | (passageTime ω (vtx a i) (vtx (a + n) z) : ℝ≥0∞) +
              ENNReal.ofReal (C * Real.log n ^ C) <
            stripTime a (a + n) ω (vtx a i) (vtx (a + n) z)} ≤
          ENNReal.ofReal (Cq * (n : ℝ) ^ (-q)) := by
  have hC1 : IsC1HolderOnCircle μ (1 / 4) := by
    have h := (h_secondDiff_le_rpow_and_isC1HolderOnCircle F hU P hP μ hμ
      (1 / 4) (by norm_num) (by norm_num)).2.1
    rwa [show (1 : ℝ) / 2 - 1 / 4 = 1 / 4 by norm_num] at h
  obtain ⟨R₀, A, D, c, hR₀, hA, hD, hc, hcomp⟩ :=
    exists_strip_measure_add_radius_le F hU.assumptionW P hP μ hμ hC1 κ hκ
  let C := max 4 (A * R₀)
  refine ⟨C, (by norm_num : (0 : ℝ) < 4).trans_le (le_max_left _ _), fun q => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (strip_eventually_tail hc hR₀ q)
  let N' := max N 2
  let Cq := 3 * D + (N' : ℝ) ^ max q 0
  have hCq : 0 < Cq := by dsimp [Cq]; positivity
  refine ⟨Cq, hCq, fun n hn a i z hs => ?_⟩
  by_cases hnN : N' ≤ n
  · obtain ⟨hlog, hprob⟩ := hN n ((le_max_left _ _).trans hnN)
    let R := R₀ * Real.log n ^ (4 : ℕ)
    have hR : R₀ ≤ R := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hlog)
    have hcut : A * R ≤ C * Real.log n ^ C := by
      dsimp [R]
      rw [← mul_assoc, ← Real.rpow_natCast]
      apply mul_le_mul (le_max_right _ _) _ (by positivity) (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le hlog
      exact le_max_left _ _
    refine (measure_mono ?_).trans ((hcomp R hR n hn a i z hs).trans (ENNReal.ofReal_le_ofReal ?_))
    · intro ω hω
      exact (add_le_add_right (ENNReal.ofReal_le_ofReal hcut) _).trans_lt hω
    · calc
        _ ≤ D * (3 * (n : ℝ) ^ (-q)) := mul_le_mul_of_nonneg_left hprob hD.le
        _ = 3 * D * (n : ℝ) ^ (-q) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hn₀ : (0 : ℝ) < n := by linarith
    have hnmax : (n : ℝ) ≤ N' := by exact_mod_cast (le_of_lt (lt_of_not_ge hnN))
    have hpow : (n : ℝ) ^ q ≤ Cq :=
      (Real.rpow_le_rpow_of_exponent_le hn' (le_max_left _ _)).trans
        ((Real.rpow_le_rpow hn₀.le hnmax (le_max_right _ _)).trans (le_add_of_nonneg_left (by
        positivity)))
    have h₁ : 1 ≤ Cq * (n : ℝ) ^ (-q) := by
      rw [Real.rpow_neg hn₀.le, ← div_eq_mul_inv]
      exact (one_le_div (Real.rpow_pos_of_pos hn₀ q)).mpr hpow
    exact prob_le_one.trans (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal h₁)

end FPPCurvature
