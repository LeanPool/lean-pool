/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import LeanPool.FPPFluctuations.Lattice.Defs
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
import LeanPool.FPPFluctuations.Lattice.StripCompare.Crossing
import LeanPool.FPPFluctuations.Lattice.StripCompare.Boxes
import LeanPool.FPPFluctuations.Lattice.StripCompare.LocalTests
import LeanPool.FPPFluctuations.Lattice.StripCompare.GeodesicDirection
import LeanPool.FPPFluctuations.Lattice.StripCompare.PathTests
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! The quantitative strip comparison at a free cutoff radius. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

private theorem stripCompare_face_displacements {L : ℝ} (hL : 0 < L)
    {n : ℕ} (hn : 0 < n) {a i z : ℤ} (hs : |(z : ℝ) - i| ≤ L * n) :
    let x := vtx a i
    let y := vtx (a + n) z
    let w := point y - point x
    w ≠ 0 ∧ (1 / (2 * (1 + L))) < |w.fst| / ‖w‖ ∧
      (1 / (2 * (1 + L))) < |(-w).fst| / ‖-w‖ := by
  dsimp only
  let w := point (vtx (a + n) z) - point (vtx a i)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hwfst : w.fst = n := by
    change ((a + (n : ℤ) : ℤ) : ℝ) - (a : ℝ) = n
    push_cast
    ring
  have hw : w ≠ 0 := by
    intro he
    rw [he] at hwfst
    exact hn'.ne' hwfst.symm
  have hnorm := stripCompare_norm_chord_le (a := a) hs
  change ‖w‖ ≤ _ at hnorm
  have hden : 0 < 2 * (1 + L) := by positivity
  have hratio : 1 / (2 * (1 + L)) < |w.fst| / ‖w‖ := by
    rw [hwfst, abs_of_pos hn']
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

private theorem stripCompare_crossing_bound {a b : ℤ} {ω : Config 1} {x y : Vertex 1}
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
theorem exists_stripCompare_measure_add_radius_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hW : AssumptionW 1 F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}) {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1)
    (hC1 : IsC1HolderOnCircle μ α) (L : ℝ) (hL : 0 < L) :
    ∃ R₀ A D c : ℝ, 1 ≤ R₀ ∧ 0 < A ∧ 0 < D ∧ 0 < c ∧
      ∀ (R : ℝ), R₀ ≤ R → ∀ (n : ℕ), 2 ≤ n → ∀ a i z : ℤ, |(z : ℝ) - i| ≤ L * n →
        P {ω | (passageTime ω (vtx a i) (vtx (a + n) z) : ℝ≥0∞) + ENNReal.ofReal (A * R) <
          stripTime a (a + n) ω (vtx a i) (vtx (a + n) z)} ≤
            ENNReal.ofReal (D * ((n : ℝ) ^ 4 * Real.exp (-Real.sqrt R) +
              (n : ℝ) ^ 2 * Real.exp (-(c * R)) + Real.exp (-(c * n)))) := by
  classical
  obtain ⟨K, hK, htest⟩ := measure_exists_abs_passageTime_sub_timeConstant_gt_of_mem_finset_le F hW
  obtain ⟨M, B, b, _, hB, hb, hloc⟩ := exists_measure_no_short_geodesic_le F hW L
  obtain ⟨A, C, c, hA, hC, hc, hconn⟩ := exists_measure_stripTime_gt_of_mem_finset_le F hW
  let ε := 1 / (2 * (1 + L))
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨R₀, hR₀, hdir⟩ := exists_stripCompare_geodesic_direction μ hS hα hα₁ hC1 hK hε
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
  intro R hR n hn a i z hs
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
    obtain ⟨hxy, hleft, hright⟩ := stripCompare_face_displacements hL (by omega : 0 < n) hs
    have hnear (u : Vertex 1) (hu : u ∈ p.support) (he : u.1 = a) :
        ‖point u - point x‖ ≤ R := by
      by_contra! hdist
      have h := hdir R hR ω hxy p hp (fun v hv w hw => hlocal v w (hmem hv) (hmem hw)) u hu hdist.le
      apply stripCompare_fst_ne_zero_of_direction hleft h
      change (u.1 : ℝ) - (a : ℝ) = 0
      rw [he, sub_self]
    have hpRev : walkCost ω p.reverse = passageTime ω y x := by
      rw [walkCost_reverse, hp, CurvatureVariance.Infra.FPP.passageTime_symm ω x y]
    have hyx : point x - point y ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.mpr hxy
    have hright' : ε < |(point x - point y).fst| / ‖point x - point y‖ := by
      rwa [← neg_sub]
    have hfar (u : Vertex 1) (hu : u ∈ p.support) (he : u.1 = a + (n : ℤ)) :
        ‖point u - point y‖ ≤ R := by
      by_contra! hdist
      have hmem' {v : Vertex 1} (hv : v ∈ p.reverse.support) : v ∈ S :=
        hmem (by simpa only [Walk.support_reverse, List.mem_reverse] using hv)
      have hu' : u ∈ p.reverse.support := by simpa only [Walk.support_reverse, List.mem_reverse]
      using hu
      have h := hdir R hR ω hyx p.reverse hpRev
        (fun v hv w hw => hlocal v w (hmem' hv) (hmem' hw)) u hu' hdist.le
      apply stripCompare_fst_ne_zero_of_direction hright' h
      change (u.1 : ℝ) - ((a + (n : ℤ) : ℤ) : ℝ) = 0
      rw [he, sub_self]
    exact (not_lt_of_ge (stripCompare_crossing_bound (a := a) (b := a + n) rfl rfl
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
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hex : (S.card : ℝ) * C * Real.exp (-(c * R)) ≤
          J * (n : ℝ) ^ 2 * C * Real.exp (-(d * R)) := by gcongr
      have het : (S.card : ℝ) ^ 2 * Real.exp (-Real.sqrt R) ≤
          (J * (n : ℝ) ^ 2) ^ 2 * Real.exp (-Real.sqrt R) := by gcongr
      have heg : B * Real.exp (-(b * n)) ≤ D * Real.exp (-(d * n)) := by gcongr
      have hcoef₁ := mul_le_mul_of_nonneg_right hD₁
        (show 0 ≤ (n : ℝ) ^ 4 * Real.exp (-Real.sqrt R) by positivity)
      have hcoef₂ := mul_le_mul_of_nonneg_right hD₂
        (show 0 ≤ (n : ℝ) ^ 2 * Real.exp (-(d * R)) by positivity)
      linarith only [hex, het, heg, hcoef₁, hcoef₂]

end FPPLattice

end
