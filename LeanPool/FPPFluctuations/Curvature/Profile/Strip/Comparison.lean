/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Lattice.Dual
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import LeanPool.FPPFluctuations.Curvature.Profile.Strip.Direction
import LeanPool.FPPFluctuations.Curvature.Profile.Strip.Tests
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing
import LeanPool.FPPFluctuations.Lattice.StripCompare.PathTests
import LeanPool.FPPFluctuations.Lattice.StripCompare.Boxes
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Inputs.AeExistsIsPathWalkCostEqPassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! A free geodesic supplies a strip crossing once its face contacts have been localized
by the endpoint tests. Prescribed connections then bound the extra strip cost. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice SimpleGraph

private theorem profileStrip_face_displacements {L : ℝ} (hL : 0 < L)
    {x y : Vertex 1} (hxy : x.1 < y.1)
    (hs : |((y.2 0 - x.2 0 : ℤ) : ℝ)| ≤ L * ((y.1 - x.1 : ℤ) : ℝ)) :
    let w := point y - point x
    w ≠ 0 ∧ 1 / (2 * (1 + L)) < |w.fst| / ‖w‖ ∧
      1 / (2 * (1 + L)) < |(-w).fst| / ‖-w‖ := by
  dsimp only
  let w := point y - point x
  let n := (y.1 - x.1).toNat
  have hn : (↑n : ℤ) = y.1 - x.1 := Int.toNat_of_nonneg (by omega)
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hx : vtx x.1 (x.2 0) = x :=
    Prod.ext rfl (funext fun j => congrArg x.2 (Subsingleton.elim 0 j))
  have hy : vtx (x.1 + n) (y.2 0) = y :=
    Prod.ext (show x.1 + (n : ℤ) = y.1 by omega)
      (funext fun j => congrArg y.2 (Subsingleton.elim 0 j))
  have hs' : |(y.2 0 : ℝ) - x.2 0| ≤ L * n := by
    rwa [← hn, Int.cast_natCast, Int.cast_sub] at hs
  have hnorm := stripCompare_norm_chord_le (a := x.1) hs'
  rw [hx, hy] at hnorm
  have hwfst : w.fst = n := by
    change (y.1 : ℝ) - (x.1 : ℝ) = n
    exact_mod_cast hn.symm
  have hw : w ≠ 0 := by
    intro he
    rw [he] at hwfst
    exact hn₀.ne' hwfst.symm
  have hratio : 1 / (2 * (1 + L)) < |w.fst| / ‖w‖ := by
    rw [hwfst, abs_of_pos hn₀]
    apply (lt_div_iff₀ (norm_pos_iff.mpr hw)).mpr
    calc
      _ ≤ (1 / (2 * (1 + L))) * ((1 + L) * n) :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = (n : ℝ) / 2 := by field_simp
      _ < _ := by linarith
  refine ⟨hw, hratio, ?_⟩
  rw [norm_neg]
  change _ < |-w.fst| / ‖w‖
  rwa [abs_neg]

private theorem profileStrip_crossing_bound {ω : Config 1} {x y : Vertex 1}
    (hxy : x.1 < y.1) {R A : ℝ} (hA : 0 ≤ A * R)
    (p : (latticeGraph 1).Walk x y) (hp : walkCost ω p = passageTime ω x y)
    (hleft : ∀ u ∈ p.support, u.1 = x.1 → ‖point u - point x‖ ≤ R)
    (hright : ∀ v ∈ p.support, v.1 = y.1 → ‖point v - point y‖ ≤ R)
    (hcx : ∀ u : Vertex 1, InStrip x.1 y.1 u → ‖point u - point x‖ ≤ R →
      stripTime x.1 y.1 ω x u ≤ ENNReal.ofReal (A * R))
    (hcy : ∀ v : Vertex 1, InStrip x.1 y.1 v → ‖point v - point y‖ ≤ R →
      stripTime x.1 y.1 ω y v ≤ ENNReal.ofReal (A * R)) :
    stripTime x.1 y.1 ω x y ≤ (passageTime ω x y : ℝ≥0∞) + ENNReal.ofReal (2 * A * R) := by
  obtain ⟨u, hu, v, hv, hua, hvb, q, hq, hcost⟩ :=
    exists_stripCrossing_walkCost_le (ω := ω) p hxy
  have hxu := hcx u ⟨by omega, by omega⟩ (hleft u hu hua)
  have hyv := hcy v ⟨by omega, by omega⟩ (hright v hv hvb)
  rw [stripTime_symm x.1 y.1 ω y v] at hyv
  have huv := (stripTime_le_walkCost x.1 y.1 ω q hq).trans (ENNReal.coe_le_coe.mpr (hcost.trans_eq
    hp))
  calc
    _ ≤ stripTime x.1 y.1 ω x u + stripTime x.1 y.1 ω u v + stripTime x.1 y.1 ω v y :=
      (stripTime_triangle x.1 y.1 ω x v y).trans
        (add_le_add_left (stripTime_triangle x.1 y.1 ω x u v) _)
    _ ≤ ENNReal.ofReal (A * R) + (passageTime ω x y : ℝ≥0∞) + ENNReal.ofReal (A * R) :=
      add_le_add (add_le_add hxu huv) hyv
    _ = _ := by
      rw [add_comm (ENNReal.ofReal (A * R)), add_assoc, ← ENNReal.ofReal_add hA hA]
      congr 2
      ring

private theorem profileStrip_connection_decay {b : ℝ} (hb : 0 < b) :
    ∃ B R : ℝ, 0 < B ∧ ∀ m : ℕ, R ≤ m → 1 ≤ m →
      (2 * (m : ℝ) + 1) ^ 2 * Real.exp (-(b * m)) ≤
        B * Real.exp (-((b / 2) * (m : ℝ) ^ (3 / 5 : ℝ))) := by
  have hlim := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (b / 2) (by positivity)
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    (hlim.eventually (eventually_le_nhds (show (0 : ℝ) < 1 by norm_num)))
  refine ⟨9, R, by norm_num, fun m hm hm₁ => ?_⟩
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm₁
  have hpoly : (2 * (m : ℝ) + 1) ^ 2 ≤ 9 * (m : ℝ) ^ 2 := by
    calc
      _ ≤ (3 * (m : ℝ)) ^ 2 := by gcongr; linarith
      _ = _ := by ring
  have hpower : (m : ℝ) ^ (3 / 5 : ℝ) ≤ m := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hm' (by norm_num : (3 / 5 :
      ℝ) ≤ 1)
  have htail := hR _ hm
  rw [Real.rpow_two] at htail
  calc
    _ ≤ (9 * (m : ℝ) ^ 2) * Real.exp (-(b * m)) := mul_le_mul_of_nonneg_right hpoly (by positivity)
    _ = (9 * ((m : ℝ) ^ 2 * Real.exp (-(b / 2) * m))) * Real.exp (-(b / 2) * m) := by
      simp only [mul_assoc, ← Real.exp_add]
      congr 3
      ring
    _ ≤ 9 * Real.exp (-(b / 2) * m) := by
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left htail (by norm_num)).trans_eq
        (mul_one _))
        (Real.exp_nonneg _)
    _ ≤ 9 * Real.exp (-((b / 2) * (m : ℝ) ^ (3 / 5 : ℝ))) := by
      rw [neg_mul]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hpower (by positivity)))) (by
          norm_num)

/-- The probability of excess strip cost at a fixed integer cutoff, uniform in the face
separation. The crossing subwalk uses the last left contact before the first right contact. -/
theorem exists_measure_profileStrip_add_cutoff_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}) (hC1 : IsC1HolderOnCircle μ (1 / 2))
    (L : ℝ) (hL : 0 < L) :
    ∃ (m₀ : ℕ) (A c C : ℝ), 1 ≤ m₀ ∧ 0 < A ∧ 0 < c ∧ 0 < C ∧
      ∀ (m : ℕ), m₀ ≤ m → ∀ x y : Vertex 1, x.1 + 2 ≤ y.1 →
        |((y.2 0 - x.2 0 : ℤ) : ℝ)| ≤ L * ((y.1 - x.1 : ℤ) : ℝ) →
        P {ω | A * m < (stripTime x.1 y.1 ω x y).toReal - (passageTime ω x y : ℝ)} ≤
          ENNReal.ofReal (C * Real.exp (-(c * (m : ℝ) ^ (3 / 5 : ℝ)))) := by
  obtain ⟨mT, B, c, C, hmT, hB, hc, hC, htest⟩ :=
    exists_measure_profileStrip_radial_test_fail F hU P hP μ hμ
  obtain ⟨A, D, d, hA, hD, hd, hconn⟩ :=
    exists_measure_stripTime_gt_of_mem_finset_le F hU.assumptionW
  obtain ⟨J, U, hJ, hdecay⟩ := profileStrip_connection_decay hd
  let ε := 1 / (2 * (1 + L))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨R, _, hdir⟩ :=
    exists_profileStrip_geodesic_direction μ hS (by norm_num) (by norm_num) hC1 hB hε
  let m₀ := max mT ⌈max R U⌉₊
  let c' := min c (d / 2)
  have hc' : 0 < c' := lt_min hc (by positivity)
  refine ⟨m₀, 2 * A, c', 2 * (C + D * J), hmT.trans (le_max_left _ _),
    by positivity, hc', by positivity, ?_⟩
  intro m hm x y hxy hs
  have hmT' : mT ≤ m := (le_max_left _ _).trans hm
  have hm₁ : 1 ≤ m := hmT.trans hmT'
  have hm₁' : (1 : ℝ) ≤ m := by exact_mod_cast hm₁
  have hm' : max R U ≤ (m : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (show ⌈max R U⌉₊ ≤ m from (le_max_right _ _).trans hm))
  have hx : InStrip x.1 y.1 x := ⟨le_rfl, by omega⟩
  have hy : InStrip x.1 y.1 y := ⟨by omega, le_rfl⟩
  let T (z : Vertex 1) : Set (Config 1) := {ω | ¬ ∀ u v : Vertex 1,
    |(passageTime ω u v : ℝ) - μ.val (point v - point u)| ≤
      B * (max (m : ℝ) (‖point u - point z‖ + ‖point v - point z‖)) ^ (9 / 10 : ℝ)}
  let E (z : Vertex 1) : Set (Config 1) := {ω | ∃ w ∈ stripCompareBox z m,
    InStrip x.1 y.1 w ∧ ‖point w - point z‖ ≤ m ∧
      ENNReal.ofReal (A * m) < stripTime x.1 y.1 ω z w}
  have hE (z : Vertex 1) (hz : InStrip x.1 y.1 z) :
      P (E z) ≤ ENNReal.ofReal (D * J * Real.exp (-(c' * (m : ℝ) ^ (3 / 5 : ℝ)))) := by
    refine (hconn P hP x.1 y.1 hxy z hz m hm₁' _).trans (ENNReal.ofReal_le_ofReal ?_)
    have hcard : ((stripCompareBox z m).card : ℝ) ≤ (2 * (m : ℝ) + 1) ^ 2 := by
      exact_mod_cast stripCompare_card_box_le z m
    calc
      _ ≤ D * ((2 * (m : ℝ) + 1) ^ 2 * Real.exp (-(d * m))) := by
        rw [← mul_assoc, mul_comm D]
        gcongr
      _ ≤ D * (J * Real.exp (-((d / 2) * (m : ℝ) ^ (3 / 5 : ℝ)))) :=
        mul_le_mul_of_nonneg_left (hdecay m ((le_max_right _ _).trans hm') hm₁) hD.le
      _ ≤ _ := by
        rw [← mul_assoc]
        gcongr
        exact min_le_right _ _
  have hT (z : Vertex 1) :
      P (T z) ≤ ENNReal.ofReal (C * Real.exp (-(c' * (m : ℝ) ^ (3 / 5 : ℝ)))) := by
    refine (htest m hmT' z).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    exact min_le_left _ _
  have hsub : {ω | (2 * A) * m <
      (stripTime x.1 y.1 ω x y).toReal - (passageTime ω x y : ℝ)} ≤ᵐ[P]
      (T x ∪ T y) ∪ (E x ∪ E y) := by
    filter_upwards [ae_exists_isPath_walkCost_eq_passageTime le_rfl F hU.assumptionW.2 P hP]
      with ω hgeo hω
    by_contra hgood
    rw [mem_union, not_or, mem_union, not_or, mem_union, not_or] at hgood
    obtain ⟨p, _, hp⟩ := hgeo x y
    obtain ⟨hchord, hleft, hright⟩ := profileStrip_face_displacements hL (by omega) hs
    have hnear (u : Vertex 1) (hu : u ∈ p.support) (he : u.1 = x.1) :
        ‖point u - point x‖ ≤ m := by
      by_contra! hdist
      have h := hdir m ((le_max_left _ _).trans hm') ω hchord p hp
        (fun v _ w _ => not_not.mp hgood.1.1 v w) u hu hdist.le
      apply stripCompare_fst_ne_zero_of_direction hleft h
      change (u.1 : ℝ) - (x.1 : ℝ) = 0
      rw [he, sub_self]
    have hpRev : walkCost ω p.reverse = passageTime ω y x := by
      rw [walkCost_reverse, hp, CurvatureVariance.Infra.FPP.passageTime_symm ω x y]
    have hyx : point x - point y ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.mpr hchord
    have hright' : ε < |(point x - point y).fst| / ‖point x - point y‖ := by
      rwa [← neg_sub]
    have hfar (u : Vertex 1) (hu : u ∈ p.support) (he : u.1 = y.1) :
        ‖point u - point y‖ ≤ m := by
      by_contra! hdist
      have hu' : u ∈ p.reverse.support := by simpa only [Walk.support_reverse, List.mem_reverse]
      using hu
      have h := hdir m ((le_max_left _ _).trans hm') ω hyx p.reverse hpRev
        (fun v _ w _ => not_not.mp hgood.1.2 v w) u hu' hdist.le
      apply stripCompare_fst_ne_zero_of_direction hright' h
      change (u.1 : ℝ) - (y.1 : ℝ) = 0
      rw [he, sub_self]
    have hcross := profileStrip_crossing_bound (by omega : x.1 < y.1)
      (mul_nonneg hA.le (Nat.cast_nonneg m)) p hp hnear hfar
      (fun u hf hd => le_of_not_gt fun hh => hgood.2.1 ⟨u, stripCompare_mem_box hd, hf, hd, hh⟩)
      (fun u hf hd => le_of_not_gt fun hh => hgood.2.2 ⟨u, stripCompare_mem_box hd, hf, hd, hh⟩)
    have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨ENNReal.coe_ne_top, ENNReal.ofReal_ne_top⟩) hcross
    rw [ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.ofReal_ne_top, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal (by positivity)] at hreal
    exact (not_lt_of_ge (sub_le_iff_le_add.mpr (hreal.trans_eq (add_comm _ _)))) hω
  calc
    _ ≤ (P (T x) + P (T y)) + (P (E x) + P (E y)) :=
      (measure_mono_ae hsub).trans ((measure_union_le _ _).trans
        (add_le_add (measure_union_le _ _) (measure_union_le _ _)))
    _ ≤ _ := by
      refine (add_le_add (add_le_add (hT x) (hT y)) (add_le_add (hE x hx) (hE y hy))).trans_eq ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end FPPCurvature

end
