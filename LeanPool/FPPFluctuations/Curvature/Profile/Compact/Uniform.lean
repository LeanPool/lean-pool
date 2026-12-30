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
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.ReducedCost
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Basic
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Profile.Compact.Geometry
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.Classical.Paths
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.Convex.Strict
import LeanPool.FPPFluctuations.Lattice.Scale
import LeanPool.FPPFluctuations.Lattice.Strip.Geometry
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform tails over compact windows of crossing endpoints (pl:2492–2496). -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology BigOperators

private theorem compact_scaleR_le_of_scaleU_gt (μ : PtNorm 1) {t s ε δ : ℝ} (hs : 0 < s)
    (hε : 0 < ε) (hδ : 0 < δ) (hd : δ ≤ secondDiff μ t ε) (hu : ε < scaleU μ s t) :
    scaleR μ s t ≤ ε / δ := by
  let U := scaleU μ s t
  let Q := scaleR μ s t
  have hU := scaleU_pos μ hs t
  have hQ := (FPPLattice.Provider.scaleR_spec μ hs t).1
  have hr : 1 ≤ U / ε := (le_div_iff₀ hε).2 (by simpa only [one_mul] using hu.le)
  have heq : U / (U / ε) = ε := by
    rw [div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ _ hU.ne']
  have hd' := secondDiff_div_le μ t hU.le hr
  rw [heq] at hd'
  have h := (le_div_iff₀ (div_pos hU hε)).mp (hd.trans hd')
  have heU : U * s = Q ^ 2 := div_mul_cancel₀ _ hs.ne'
  have heQ := mul_secondDiff_scaleU μ hs t
  have hineq : δ * Q ^ 2 ≤ ε * Q := by
    have hh := (div_le_iff₀ hε).mp (show δ * U / ε ≤ secondDiff μ t U by
      convert h using 1; ring)
    calc
      _ = (δ * U) * s := by rw [mul_assoc, heU]
      _ ≤ (secondDiff μ t U * ε) * s := mul_le_mul_of_nonneg_right hh hs.le
      _ = ε * Q := by rw [show secondDiff μ t U * ε * s = ε * (s * secondDiff μ t U) by ring, heQ]
  apply (le_div_iff₀ hδ).2
  apply (le_of_mul_le_mul_right ?_ hQ)
  convert hineq using 1; ring

private theorem compact_scaleU_eventually (μ : PtNorm 1)
    (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}) (ε : ℝ) (hε : 0 < ε) :
    ∃ S : ℝ, 2 ≤ S ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, S ≤ s → scaleU μ s t ≤ ε := by
  obtain ⟨δ, hδ, hd⟩ := exists_le_secondDiff_of_strictConvex μ hS (5 / 4) ε hε
  refine ⟨max 2 ((ε / δ) ^ 2 / ε), le_max_left .., fun t ht s hs => ?_⟩
  have hs₀ : 0 < s := lt_of_lt_of_le (by norm_num) ((le_max_left 2 _).trans hs)
  by_contra! hU
  have hQ := compact_scaleR_le_of_scaleU_gt μ hs₀ hε hδ (hd t ht) hU
  have hsq := pow_le_pow_left₀ (FPPLattice.Provider.scaleR_spec μ hs₀ t).1.le hQ 2
  have hs' := (div_le_iff₀ hε).mp ((le_max_right 2 _).trans hs)
  exact hU.not_ge ((div_le_iff₀ hs₀).2 (hsq.trans (by rwa [mul_comm])))

private theorem compact_scaleW_bounded (μ : PtNorm 1) (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (S : ℝ) :
    ∃ W : ℝ, 0 ≤ W ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, 0 < s → s ≤ S → scaleW μ s t ≤ W := by
  obtain ⟨δ, hδ, hd⟩ := exists_le_secondDiff_of_strictConvex μ hS (5 / 4) 1 one_pos
  refine ⟨max S ((1 / δ) ^ 2), le_trans (sq_nonneg _) (le_max_right ..), ?_⟩
  intro t ht s hs hS'
  by_cases hu : scaleU μ s t ≤ 1
  · have hh := (div_le_iff₀ hs).mp hu
    rw [one_mul] at hh
    exact hh.trans (hS'.trans (le_max_left ..))
  · exact (pow_le_pow_left₀ (FPPLattice.Provider.scaleR_spec μ hs t).1.le
      (compact_scaleR_le_of_scaleU_gt μ hs one_pos hδ (hd t ht) (lt_of_not_ge hu)) 2).trans
      (le_max_right ..)

private theorem compact_pair_offset (t h B W : ℝ) (x y : Vertex 1)
    (hx : |lineOffset t h x| ≤ B * W) (hy : |lineOffset t h y| ≤ B * W) :
    |lineOffset t 0 (y - x)| ≤ 2 * B * W := by
  rw [← lineOffset_sub t h x y]
  linarith only [abs_sub (lineOffset t h y) (lineOffset t h x), hx, hy]

private theorem compact_bound_of_window {D K C Q z l X Y : ℝ}
    (hC : 0 < C) (hQ : 0 < Q) (hz : 1 ≤ z) (hl : 0 ≤ l) (hlD : l ≤ D)
    (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hxy : X ≤ Y) (hX : -C * (z + l) ^ C * Q ≤ X)
    (hY : Y ≤ 2 * K * Q + C * (z + l) ^ C * Q) :
    |X| + |Y| ≤ (4 * K + 2 * C * (1 + D) ^ C) * z ^ C * Q := by
  have hp := Real.one_le_rpow hz hC.le
  have hr : (z + l) ^ C ≤ (1 + D) ^ C * z ^ C := by
    rw [← Real.mul_rpow (by positivity : 0 ≤ 1 + D) (by linarith : 0 ≤ z)]
    apply Real.rpow_le_rpow (by linarith) _ hC.le
    nlinarith only [hlD, mul_le_mul_of_nonneg_left hD (sub_nonneg.mpr hz)]
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hC.le) hQ.le
  have hk := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hK) hQ.le
  have hbound : |X| ≤ 2 * K * Q + C * (z + l) ^ C * Q := by
    apply abs_le.mpr
    constructor <;> linarith only [hX, hxy, hY, mul_nonneg hK hQ.le]
  have hbound' : |Y| ≤ 2 * K * Q + C * (z + l) ^ C * Q := by
    apply abs_le.mpr
    constructor <;> linarith only [hX, hxy, hY, mul_nonneg hK hQ.le]
  linarith only [hbound, hbound', he, hk]

private theorem compact_tail_of_power (P : Measure (Config 1)) [IsProbabilityMeasure P]
    {C c θ A d : ℝ} (hc : 0 < c) (hθ : 0 < θ) (hA : 1 ≤ A) (hd : 0 < d)
    (E : ℝ → Set (Config 1)) (Z : Config 1 → ℝ)
    (htail : ∀ w : ℝ, 1 ≤ w → P {ω | w < Z ω} ≤ ENNReal.ofReal (C * Real.exp (-(c * w ^ θ))))
    (hsub : ∀ v w : ℝ, 1 ≤ w → A * w ^ d ≤ v → E v ≤ᵐ[P] {ω | w < Z ω}) :
    ∀ v : ℝ, 1 ≤ v →
      P (E v) ≤ ENNReal.ofReal
        ((max C (Real.exp c)) * Real.exp (-(c / A ^ (θ / d) * v ^ (θ / d)))) := by
  intro v hv
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  have hv₀ : 0 < v := zero_lt_one.trans_le hv
  have he : 0 < θ / d := div_pos hθ hd
  have hid : c / A ^ (θ / d) * v ^ (θ / d) = c * (v / A) ^ (θ / d) := by
    rw [Real.div_rpow hv₀.le hA₀.le]
    ring
  rw [hid]
  by_cases hvA : A ≤ v
  · let w := (v / A) ^ (1 / d)
    have hw : 1 ≤ w := Real.one_le_rpow ((one_le_div hA₀).2 hvA) (by positivity)
    have hwd : A * w ^ d = v := by
      dsimp [w]
      rw [← Real.rpow_mul (by positivity : 0 ≤ v / A), one_div_mul_cancel hd.ne',
        Real.rpow_one, mul_comm, div_mul_cancel₀ _ hA₀.ne']
    have hwθ : w ^ θ = (v / A) ^ (θ / d) := by
      dsimp [w]
      rw [← Real.rpow_mul (by positivity : 0 ≤ v / A), one_div_mul_eq_div]
    refine (measure_mono_ae (hsub v w hw hwd.le)).trans ((htail w hw).trans ?_)
    rw [hwθ]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.exp_nonneg _))
  · have hsmall : (v / A) ^ (θ / d) ≤ 1 := by
      simpa only [Real.one_rpow] using
        (Real.rpow_le_rpow (by positivity : 0 ≤ v / A) ((div_le_one hA₀).2 (le_of_not_ge hvA))
          he.le)
    refine prob_le_one.trans ?_
    apply ENNReal.one_le_ofReal.mpr
    calc
      1 = Real.exp c * Real.exp (-c) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ ≤ _ := mul_le_mul (le_max_right ..)
        (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hsmall hc.le]))
        (Real.exp_nonneg _) ((Real.exp_pos c).le.trans (le_max_right ..))

private theorem compact_small_crossing (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) {k : ℝ} (hk : 0 < k) (B W S : ℝ) (hB : 0 ≤ B) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, 2 ≤ s →
      (s : ℝ) ≤ S → k ≤ scaleR μ s t → scaleW μ s t ≤ W →
      ∀ a : ℤ, ∀ h v : ℝ, 1 ≤ v →
      P {ω | ∃ x y : Vertex 1, x.1 = a ∧ y.1 = a + s ∧
          |lineOffset t h x| ≤ B * scaleW μ s t ∧ |lineOffset t h y| ≤ B * scaleW μ s t ∧
          v * scaleR μ s t <
            |(stripTime x.1 y.1 ω x y).toReal - tangentLine μ t (deriv (slopeCost μ) t) (y - x)| +
            |(passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x)|} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v))) := by
  classical
  obtain ⟨C₀, c₀, hC₀, hc₀, hpath⟩ := measure_walkCost_gt_le F hU.exp_moment
  let J := slopeCost μ 0 + 4 * μ.val (pt2 0 1)
  have hJ : 0 ≤ J := add_nonneg (apply_nonneg _ _) (mul_nonneg (by norm_num) (apply_nonneg _ _))
  let D := (1 + 5 / 4) * S + 2 * B * W
  let M := C₀ * (D + 2) + J * D
  let c := c₀ * k / 2
  have hc : 0 < c := by dsimp [c]; positivity
  let j := ⌈B * W + 1⌉₊
  let T := Fin (2 * j + 1)
  let C := (Fintype.card (T × T) : ℝ) * max 1 C₀ * Real.exp (c₀ * M)
  have hC : 0 < C := by dsimp [C, T]; positivity
  refine ⟨C, c, hC, hc, fun t ht s hs hsS hkQ hWW a h v hv => ?_⟩
  let u := round (t * a + h)
  let w := round (t * ((a : ℝ) + s) + h)
  let x (i : T) := vtx a (u + i.val - j)
  let y (i : T) := vtx (a + s) (w + i.val - j)
  let E (i : T × T) := {ω |
    |lineOffset t h (x i.1)| ≤ B * scaleW μ s t ∧ |lineOffset t h (y i.2)| ≤ B * scaleW μ s t ∧
    v * scaleR μ s t <
      |(stripTime a (a + s) ω (x i.1) (y i.2)).toReal -
        tangentLine μ t (deriv (slopeCost μ) t) (y i.2 - x i.1)| +
      |(passageTime ω (x i.1) (y i.2) : ℝ) -
        tangentLine μ t (deriv (slopeCost μ) t) (y i.2 - x i.1)|}
  have hindex (z : ℝ) (q : ℤ) (hq : |(q : ℝ) - z| ≤ B * W) :
      ∃ i : T, q = round z + i.val - j := by
    have hh := (abs_sub_le (q : ℝ) z (round z : ℝ)).trans
      (add_le_add hq (abs_sub_round z))
    have hj : B * W + 1 ≤ (j : ℝ) := Nat.le_ceil _
    have hq' : |q - round z| ≤ (j : ℤ) := by
      exact_mod_cast (show |(q : ℝ) - round z| ≤ (j : ℝ) by linarith only [hh, hj])
    let n := (q - round z + j).toNat
    obtain ⟨hl, hu⟩ := abs_le.mp hq'
    have hn : (n : ℤ) = q - round z + j := Int.toNat_of_nonneg (by omega)
    exact ⟨⟨n, by omega⟩, by dsimp; omega⟩
  have hcover : {ω | ∃ x y : Vertex 1, x.1 = a ∧ y.1 = a + s ∧
          |lineOffset t h x| ≤ B * scaleW μ s t ∧ |lineOffset t h y| ≤ B * scaleW μ s t ∧
          v * scaleR μ s t <
            |(stripTime x.1 y.1 ω x y).toReal - tangentLine μ t (deriv (slopeCost μ) t) (y - x)| +
            |(passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x)|} ⊆
        ⋃ i, E i := by
    rintro ω ⟨q, r, hq, hr, hqO, hrO, hbad⟩
    have hqa := hqO.trans (mul_le_mul_of_nonneg_left hWW hB)
    have hra := hrO.trans (mul_le_mul_of_nonneg_left hWW hB)
    unfold lineOffset at hqa hra
    rw [hq, show (q.2 0 : ℝ) - h - t * a = (q.2 0 : ℝ) - (t * a + h) by ring] at hqa
    have heq : (r.2 0 : ℝ) - h - t * ((a : ℝ) + s) = (r.2 0 : ℝ) - (t * ((a : ℝ) + s) + h) := by
      ring
    rw [hr, Int.cast_add, Int.cast_natCast, heq] at hra
    obtain ⟨i, hi⟩ := hindex _ _ hqa
    obtain ⟨j', hj'⟩ := hindex _ _ hra
    have eqx : q = x i := Prod.ext hq (funext fun k => by
      simpa only [x, u, vtx, Fin.fin_one_eq_zero k] using hi)
    have eqy : r = y j' := Prod.ext hr (funext fun k => by
      simpa only [y, w, vtx, Fin.fin_one_eq_zero k] using hj')
    subst q r
    exact mem_iUnion.mpr ⟨(i, j'), hqO, hrO, hbad⟩
  have hpairs (i : T × T) : P (E i) ≤ ENNReal.ofReal (max 1 C₀ * Real.exp (c₀ * M) * Real.exp (-(c
    * v))) := by
    by_cases hwin : |lineOffset t h (x i.1)| ≤ B * scaleW μ s t ∧
        |lineOffset t h (y i.2)| ≤ B * scaleW μ s t
    · let q := x i.1
      let r := y i.2
      have hqr : (r.1 : ℝ) - q.1 = s := by change (↑(a + (s : ℤ)) : ℝ) - a = s; push_cast; ring
      have hlength : (l1Norm (r - q) : ℝ) ≤ D := by
        have hO := compact_pair_offset t h B (scaleW μ s t) q r hwin.1 hwin.2
        change |↑(r.2 0 - q.2 0) - 0 - t * ↑(r.1 - q.1)| ≤ _ at hO
        push_cast at hO
        rw [sub_zero, hqr] at hO
        have hvert := (abs_sub_le (↑(r.2 0) - ↑(q.2 0) : ℝ) (t * s) 0)
        rw [sub_zero, sub_zero, abs_mul, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ s)] at hvert
        rw [compact_l1Norm_sub, hqr, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ s)]
        dsimp only [D]
        linarith only [hvert, hO, mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α := ℝ) s),
          mul_le_mul_of_nonneg_left hWW (show 0 ≤ 2 * B by positivity), hsS]
      have hwidth : a + 2 ≤ a + (s : ℤ) := add_le_add_right (show (2 : ℤ) ≤ s by exact_mod_cast hs)
        a
      obtain ⟨γ, hγ, hsimple, hlen⟩ := exists_isStripWalk_isPath_length_le hwidth
        (show InStrip a (a+s) q from ⟨le_rfl, le_add_of_nonneg_right (Int.natCast_nonneg _)⟩)
        (show InStrip a (a+s) r from ⟨le_add_of_nonneg_right (Int.natCast_nonneg _), le_rfl⟩)
      have hlen' : (γ.length : ℝ) ≤ D + 2 := by
        have he : (γ.length : ℝ) ≤ (l1Norm (r - q) : ℝ) + 2 := by exact_mod_cast hlen
        linarith only [he, hlength]
      have htang := (compact_tangentLine_sub_bound μ ht q r).trans
        (mul_le_mul_of_nonneg_left hlength hJ)
      let L := max (k * v / 2 - M) 0
      by_cases hL : 0 ≤ k * v / 2 - M
      · have hinc : E i ⊆ {ω | C₀ * γ.length + L < (walkCost ω γ : ℝ)} := by
          intro ω hω
          have hd : (stripTime a (a + s) ω q r).toReal ≤ (walkCost ω γ : ℝ) :=
            ENNReal.toReal_mono ENNReal.coe_ne_top (stripTime_le_walkCost a (a+s) ω γ hγ)
          have hf : (passageTime ω q r : ℝ) ≤ (walkCost ω γ : ℝ) := by
            exact_mod_cast CurvatureVariance.Infra.FPP.passageTime_le_walkCost ω γ
          have ha := abs_sub (stripTime a (a+s) ω q r).toReal
            (tangentLine μ t (deriv (slopeCost μ) t) (r - q))
          have hb := abs_sub (passageTime ω q r : ℝ)
            (tangentLine μ t (deriv (slopeCost μ) t) (r - q))
          rw [abs_of_nonneg ENNReal.toReal_nonneg] at ha
          rw [abs_of_nonneg (NNReal.coe_nonneg _)] at hb
          have hvQ := mul_le_mul_of_nonneg_left hkQ (zero_le_one.trans hv)
          have hbad := hω.2.2
          change C₀ * γ.length + max (k * v / 2 - M) 0 < _
          rw [max_eq_left hL]
          dsimp only [M]
          linarith only [hbad, ha, hb, hd, hf, hvQ, htang,
            mul_le_mul_of_nonneg_left hlen' hC₀.le]
        refine (measure_mono hinc).trans ((hpath P hP γ hsimple.isTrail L (le_max_right ..)).trans
          (ENNReal.ofReal_le_ofReal ?_))
        rw [mul_assoc, ← Real.exp_add]
        apply mul_le_mul (le_max_right ..) _ (Real.exp_nonneg _) (by positivity)
        apply Real.exp_le_exp.mpr
        dsimp only [L, c]
        rw [max_eq_left hL]
        nlinarith only [mul_nonneg hc₀.le (Nat.cast_nonneg (α := ℝ) γ.length)]
      · refine prob_le_one.trans ?_
        rw [mul_assoc, ← Real.exp_add]
        apply ENNReal.one_le_ofReal.mpr
        exact one_le_mul_of_one_le_of_one_le (le_max_left ..) (Real.one_le_exp_iff.mpr (by
          dsimp only [c]
          have he : 0 ≤ M - k * v / 2 := by linarith only [lt_of_not_ge hL]
          nlinarith only [mul_nonneg hc₀.le he]))
    · have hE : E i = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hω => hwin ⟨hω.1, hω.2.1⟩
      rw [hE, measure_empty]
      exact bot_le
  refine (measure_mono hcover).trans ((measure_iUnion_le E).trans ?_)
  refine (tsum_le_tsum hpairs).trans (le_of_eq ?_)
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  dsimp only [C]
  ring

/-- The cost deviations have a uniform stretched exponential tail on compact endpoint windows. -/
theorem profile_compact_of_useful_of_inputs
    (h_profile_cost_window_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ uₛ : ℝ, 0 < uₛ ∧ ∀ ε : ℝ, 0 < ε →
          ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, 2 ≤ s →
          ∀ a h : ℝ, ∃ Z : Config 1 → ℝ, Measurable Z ∧ (∀ ω, 1 ≤ Z ω) ∧
            (∀ v : ℝ, 1 ≤ v → P {ω | v < Z ω} ≤ ENNReal.ofReal (C * Real.exp (-(c * v ^ θ)))) ∧
            ∀ᵐ ω ∂P, ∀ x y : Vertex 1, a ≤ x.1 → (y.1 : ℝ) ≤ a + 8 * s →
              s ≤ ((y.1 - x.1 : ℤ) : ℝ) → ((y.1 - x.1 : ℤ) : ℝ) ≤ 4 * s →
              (1 - ε) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) -
                  C * (Z ω + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t ≤
                (passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ∧
              (|lineOffset t 0 (y - x)| ≤ uₛ * ((y.1 - x.1 : ℤ) : ℝ) →
                (stripTime x.1 y.1 ω x y).toReal - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ≤
                  (1 + ε) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) +
                    C * (Z ω + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t ∧
                (passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x) ≤
                  (1 + ε) * profileK μ t ((y.1 - x.1 : ℤ) : ℝ) (lineOffset t 0 (y - x)) +
                    C * (Z ω + Real.log (profileH μ t h s x y)) ^ C * scaleR μ s t))
    (h_profileE_profileK_bounds_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ p₀ p₁ c C u₀ : ℝ, 1 < p₀ ∧ p₀ ≤ p₁ ∧ 0 < c ∧ 0 < C ∧ 0 < u₀ ∧
          ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, 1 ≤ s →
            (∀ B : ℝ, 1 ≤ B → B * scaleU μ s t ≤ u₀ →
              c * B ^ p₀ * scaleR μ s t ≤ profileE μ t s B ∧
              profileE μ t s B ≤ C * B ^ p₁ * scaleR μ s t) ∧
            (∀ y : ℝ, 0 ≤ profileK μ t s y ∧
              profileK μ t s y ≤ C * (1 + |y| / scaleW μ s t) ^ p₁ * scaleR μ s t))
    (h_strictConvex_timeConstant_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (h_scaleR_growth :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P
          F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
        ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
          c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
          scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
          c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (B : ℝ) :
    ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℕ, 2 ≤ s →
      ∀ a : ℤ, ∀ h v : ℝ, 1 ≤ v →
      P {ω | ∃ x y : Vertex 1, x.1 = a ∧ y.1 = a + s ∧
          |lineOffset t h x| ≤ B * scaleW μ s t ∧ |lineOffset t h y| ≤ B * scaleW μ s t ∧
          v * scaleR μ s t <
            |(stripTime x.1 y.1 ω x y).toReal - tangentLine μ t (deriv (slopeCost μ) t) (y - x)| +
            |(passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x)|} ≤
        ENNReal.ofReal (C * Real.exp (-(c * v ^ θ))) := by
  by_cases hB : 0 ≤ B
  swap
  · have hB' : B < 0 := lt_of_not_ge hB
    refine ⟨1, 1, 1, one_pos, one_pos, one_pos, fun t _ s hs a h v _ => ?_⟩
    have hW := scaleW_pos μ (show (0 : ℝ) < s by exact_mod_cast (show 0 < s by omega)) t
    have hempty : {ω | ∃ x y : Vertex 1, x.1 = a ∧ y.1 = a + s ∧
          |lineOffset t h x| ≤ B * scaleW μ s t ∧ |lineOffset t h y| ≤ B * scaleW μ s t ∧
          v * scaleR μ s t <
            |(stripTime x.1 y.1 ω x y).toReal - tangentLine μ t (deriv (slopeCost μ) t) (y - x)| +
            |(passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x)|} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro ω ⟨x, y, _, _, hx, _, _⟩
      exact (mul_neg_of_neg_of_pos hB' hW).not_ge ((abs_nonneg _).trans hx)
    rw [hempty, measure_empty]
    exact bot_le
  let B₀ := max 1 B
  have hB₀ : 0 < B₀ := zero_lt_one.trans_le (le_max_left ..)
  obtain ⟨u, hu, hcost⟩ := h_profile_cost_window_of_useful F hU P hP μ hμ
  obtain ⟨c, C, θ, hc, hC, hθ, hcost⟩ := hcost 1 one_pos
  obtain ⟨_, p₁, _, C₁, _, hp₀, hp₁, _, hC₁, _, hprofile⟩ :=
    h_profileE_profileK_bounds_of_useful F hU P hP μ hμ
  have hp : 0 ≤ p₁ := (zero_lt_one.trans (hp₀.trans_le hp₁)).le
  have hstrict := h_strictConvex_timeConstant_of_useful F hU P hP μ hμ
  obtain ⟨S, _, hlarge⟩ := compact_scaleU_eventually μ hstrict (u / (2 * B₀)) (by positivity)
  obtain ⟨W, _, hsmall⟩ := compact_scaleW_bounded μ hstrict S
  obtain ⟨k, hk, hgrowth⟩ := h_scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  obtain ⟨Cb, cb, hCb, hcb, hbounded⟩ := compact_small_crossing F hU P hP μ hk B W S hB
  let D := Real.log (2 + 2 * B₀)
  let K := C₁ * (1 + 2 * B₀) ^ p₁
  let A := max 1 (4 * K + 2 * C * (1 + D) ^ C)
  let α := min 1 (θ / C)
  let b := min cb (c / A ^ (θ / C))
  let M := max Cb (max C (Real.exp c))
  have hD : 0 ≤ D := Real.log_nonneg (by linarith only [hB₀])
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hA : 1 ≤ A := le_max_left ..
  have ha : 0 < α := lt_min one_pos (div_pos hθ hC)
  have hb : 0 < b := lt_min hcb (by positivity)
  refine ⟨b, M, α, hb, hCb.trans_le (le_max_left ..), ha, ?_⟩
  intro t ht s hs a h v hv
  have hs₀ : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hs₂ : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hQ := (FPPLattice.Provider.scaleR_spec μ hs₀ t).1
  have hW₀ := scaleW_pos μ hs₀ t
  let E (v : ℝ) := {ω | ∃ x y : Vertex 1, x.1 = a ∧ y.1 = a + s ∧
    |lineOffset t h x| ≤ B * scaleW μ s t ∧ |lineOffset t h y| ≤ B * scaleW μ s t ∧
    v * scaleR μ s t <
      |(stripTime x.1 y.1 ω x y).toReal - tangentLine μ t (deriv (slopeCost μ) t) (y - x)| +
      |(passageTime ω x y : ℝ) - tangentLine μ t (deriv (slopeCost μ) t) (y - x)|}
  change P (E v) ≤ _
  by_cases hsS : S ≤ (s : ℝ)
  · obtain ⟨Z, _, hZ, htail, hae⟩ := hcost t ht s hs₂ a h
    have hu' := hlarge t ht s hsS
    have hinc (v w : ℝ) (hw : 1 ≤ w) (hvw : A * w ^ C ≤ v) :
        E v ≤ᵐ[P] {ω | w < Z ω} := by
      filter_upwards [hae] with ω hω hmem
      obtain ⟨x, y, hx, hy, hxO, hyO, hbad⟩ := hmem
      have hxy : ((y.1 - x.1 : ℤ) : ℝ) = s := by rw [hx, hy, add_sub_cancel_left, Int.cast_natCast]
      have hloc := hω x y (by rw [hx]) (by
        rw [hy, Int.cast_add, Int.cast_natCast]
        linarith only [hs₀]) hxy.ge (by rw [hxy]; linarith only [hs₀])
      rw [hxy] at hloc
      have hxO' := hxO.trans (mul_le_mul_of_nonneg_right (le_max_right 1 B) hW₀.le)
      have hyO' := hyO.trans (mul_le_mul_of_nonneg_right (le_max_right 1 B) hW₀.le)
      have hO := compact_pair_offset t h B₀ (scaleW μ s t) x y hxO' hyO'
      have hO' : |lineOffset t 0 (y - x)| ≤ u * s := by
        apply hO.trans
        have hh := mul_le_mul_of_nonneg_left hu' (show 0 ≤ 2 * B₀ by positivity)
        change 2 * B₀ * (scaleW μ s t / s) ≤ 2 * B₀ * (u / (2 * B₀)) at hh
        rw [← mul_div_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ (show (2 : ℝ) * B₀ ≠ 0 by
          positivity)] at hh
        exact (div_le_iff₀ hs₀).mp hh
      have hab : x.1 + 2 ≤ y.1 := by
        rw [hx, hy]
        have hs' : (2 : ℤ) ≤ s := by exact_mod_cast hs
        exact add_le_add_right hs' a
      have hsfin := stripTime_lt_top hab ω
        (u := x) (v := y) (show InStrip x.1 y.1 x from ⟨le_rfl, by omega⟩)
          (show InStrip x.1 y.1 y from ⟨by omega, le_rfl⟩)
      have hordered : (passageTime ω x y : ℝ) ≤ (stripTime x.1 y.1 ω x y).toReal := by
        have hh := ENNReal.toReal_mono hsfin.ne (passageTime_le_stripTime x.1 y.1 ω x y)
        simpa only [ENNReal.coe_toReal] using hh
      have hkbound := (hprofile t ht s (by linarith only [hs₂])).2 (lineOffset t 0 (y - x))
      have hkupper : profileK μ t s (lineOffset t 0 (y - x)) ≤ K * scaleR μ s t := by
        refine hkbound.2.trans ?_
        have hratio := (div_le_iff₀ hW₀).2 hO
        have hh := Real.rpow_le_rpow (show 0 ≤ 1 + |lineOffset t 0 (y - x)| / scaleW μ s t by
          positivity)
          (add_le_add_right hratio 1) hp
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hC₁.le) hQ.le
      have hHlo : 1 ≤ profileH μ t h s x y := by
        unfold profileH
        linarith only [div_nonneg (add_nonneg (abs_nonneg (lineOffset t h x))
          (abs_nonneg (lineOffset t h y))) hW₀.le]
      have hHhi : profileH μ t h s x y ≤ 2 + 2 * B₀ := by
        unfold profileH
        apply add_le_add_right
        apply (div_le_iff₀ hW₀).2
        linarith only [hxO', hyO']
      let ℓ := tangentLine μ t (deriv (slopeCost μ) t) (y - x)
      have hb₁ := hloc.1
      have hb₂ := (hloc.2 hO').1
      have hup := compact_bound_of_window hC hQ (hZ ω) (Real.log_nonneg hHlo)
        (Real.log_le_log (zero_lt_one.trans_le hHlo) hHhi) hK hD
        (sub_le_sub_right hordered ℓ) (by linarith only [hb₁]) (by
          have hh := mul_le_mul_of_nonneg_right hkupper (show (0 : ℝ) ≤ 2 by norm_num)
          linarith only [hb₂, hh])
      by_contra! hnot
      have hZw := Real.rpow_le_rpow (show 0 ≤ Z ω from zero_le_one.trans (hZ ω)) hnot hC.le
      have hh := calc
        (4 * K + 2 * C * (1 + D) ^ C) * Z ω ^ C * scaleR μ s t
          ≤ A * Z ω ^ C * scaleR μ s t :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..)
              (Real.rpow_nonneg (zero_le_one.trans (hZ ω)) _)) hQ.le
        _ ≤ A * w ^ C * scaleR μ s t :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZw (zero_le_one.trans hA)) hQ.le
        _ ≤ v * scaleR μ s t := mul_le_mul_of_nonneg_right hvw hQ.le
      linarith only [hbad, hup, hh]
    refine (compact_tail_of_power P hc hθ hA hC E Z htail hinc v hv).trans
      (ENNReal.ofReal_le_ofReal ?_)
    apply mul_le_mul (le_max_right ..) _ (Real.exp_nonneg _) (hCb.trans_le (le_max_left ..)).le
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    exact mul_le_mul (min_le_right ..) (Real.rpow_le_rpow_of_exponent_le hv (min_le_right ..))
      (Real.rpow_nonneg (zero_le_one.trans hv) _) (by positivity)
  · have hs₁ : (1 : ℝ) ≤ s := by linarith only [hs₂]
    have hkQ := (hgrowth t ht 1 s le_rfl hs₁).2.2
    have hkQ' := (le_mul_of_one_le_right hk.le (Real.one_le_rpow hs₁ (by norm_num))).trans hkQ
    refine (hbounded t ht s hs (le_of_not_ge hsS) hkQ'
      (hsmall t ht s hs₀ (le_of_not_ge hsS)) a h v hv).trans (ENNReal.ofReal_le_ofReal ?_)
    apply mul_le_mul (le_max_left ..) _ (Real.exp_nonneg _) (hCb.trans_le (le_max_left ..)).le
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    have hvα : v ^ α ≤ v := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hv (min_le_left 1 (θ / C))
    exact mul_le_mul (min_le_left ..) hvα (Real.rpow_nonneg (zero_le_one.trans hv) _) hcb.le

end FPPCurvature
