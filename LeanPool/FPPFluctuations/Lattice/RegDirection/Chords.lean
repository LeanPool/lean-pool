/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
import LeanPool.FPPFluctuations.Lattice.StripCompare.GeodesicDirection
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Direction control for all ordered chords of a free minimizing walk. -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance SimpleGraph
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

open CurvatureVariance.Infra.FPP

private theorem reg_direction_split {x y : Vertex 1} {ω : Config 1}
    (w : (latticeGraph 1).Walk x y) (hw : walkCost ω w = passageTime ω x y) (i : ℕ) :
    walkCost ω (w.take i) = passageTime ω x (w.getVert i) ∧
    walkCost ω (w.drop i) = passageTime ω (w.getVert i) y ∧
    passageTime ω x (w.getVert i) + passageTime ω (w.getVert i) y = passageTime ω x y := by
  have ht := CurvatureVariance.Infra.FPP.passageTime_le_walkCost ω (w.take i)
  have hd := CurvatureVariance.Infra.FPP.passageTime_le_walkCost ω (w.drop i)
  have hc : walkCost ω (w.take i) + walkCost ω (w.drop i) = passageTime ω x y := by
    rw [← walkCost_append, w.append_take_drop_eq, hw]
  have hsum : passageTime ω x (w.getVert i) + passageTime ω (w.getVert i) y = passageTime ω x y :=
    ((add_le_add ht hd).trans_eq hc).antisymm
      (CurvatureVariance.Infra.FPP.passageTime_triangle ω x (w.getVert i) y)
  have ht' : walkCost ω (w.take i) = passageTime ω x (w.getVert i) :=
    ht.antisymm' (le_of_add_le_add_right (calc
      walkCost ω (w.take i) + passageTime ω (w.getVert i) y ≤
          walkCost ω (w.take i) + walkCost ω (w.drop i) := add_le_add le_rfl hd
      _ = passageTime ω x (w.getVert i) + passageTime ω (w.getVert i) y := hc.trans hsum.symm))
  rw [ht', ← hsum] at hc
  exact ⟨ht', add_left_cancel hc, hsum⟩

private noncomputable def regChordUnit (v : Pt 1) : Pt 1 := ‖v‖⁻¹ • v

private theorem reg_chord_unit_neg (v : Pt 1) : regChordUnit (-v) = -regChordUnit v := by
  rw [regChordUnit, norm_neg, smul_neg, regChordUnit]

private theorem reg_direction_reverse {x y : Vertex 1} {ω : Config 1}
    (w : (latticeGraph 1).Walk x y) (hw : walkCost ω w = passageTime ω x y) :
    walkCost ω w.reverse = passageTime ω y x := by
  rw [walkCost_reverse, hw, CurvatureVariance.Infra.FPP.passageTime_symm]

/-- A uniform gap at the support of the endpoint displacement gives a direction
estimate on the unit circle. -/
private theorem reg_direction_exists_unit_gap (μ : PtNorm 1)
    (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}) (hC : IsC1HolderOnCircle μ (1 / 2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d v : Pt 1, d ≠ 0 → v ≠ 0 →
      (μ.val d - fderiv ℝ (fun z => μ.val z) v d) / ‖d‖ ≤ δ →
      ‖regChordUnit d - regChordUnit v‖ ≤ ε := by
  obtain ⟨η, hη, hinv⟩ := exists_norm_sub_le_of_norm_fderiv_sub_le μ hS hC.1 hε
  obtain ⟨A, hA, hdual⟩ := exists_norm_fderiv_sub_le_rpow μ (by norm_num) (by norm_num) hC
  refine ⟨(η / A) ^ (3 : ℕ), by positivity, ?_⟩
  intro d v hd hv hgap
  have hdu : ‖regChordUnit d‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hd
  have hvu : ‖regChordUnit v‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hv
  have hscale : μ.val (regChordUnit d) - fderiv ℝ (fun z => μ.val z) (regChordUnit v)
      (regChordUnit d) = (μ.val d - fderiv ℝ (fun z => μ.val z) v d) / ‖d‖ := by
    rw [regChordUnit, regChordUnit, fderiv_smul_eq μ (inv_pos.mpr (norm_pos_iff.mpr hv)),
      map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg d)),
      map_smul, smul_eq_mul, ← mul_sub, div_eq_inv_mul]
  have hnon := sub_nonneg.mpr (fderiv_apply_le_norm μ hv (hC.1 _ hv) d)
  apply hinv _ _ hdu hvu
  refine (hdual _ _ hdu hvu).trans ?_
  rw [hscale, show (1 / 2 : ℝ) / (1 + 1 / 2) = (1 / 3 : ℝ) by norm_num]
  calc
    _ ≤ A * ((η / A) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg hnon (norm_nonneg d)) hgap
        (by norm_num)) hA.le
    _ = η := by
      rw [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num,
        Real.pow_rpow_inv_natCast (div_nonneg hη.le hA.le) (by decide : (3 : ℕ) ≠ 0)]
      exact mul_div_cancel₀ η hA.ne'

private theorem reg_direction_three_costs {x y : Vertex 1} {ω : Config 1}
    (w : (latticeGraph 1).Walk x y) (hw : walkCost ω w = passageTime ω x y)
    {i j : ℕ} (hij : i ≤ j) :
    (passageTime ω x (w.getVert i) : ℝ) + passageTime ω (w.getVert i) (w.getVert j) +
      passageTime ω (w.getVert j) y = passageTime ω x y := by
  have hi := reg_direction_split w hw i
  have hj := (reg_direction_split (w.drop i) hi.2.1 (j - i)).2.2
  rw [Walk.drop_getVert, Nat.add_sub_of_le hij] at hj
  exact_mod_cast (add_assoc _ _ _).trans ((congrArg (passageTime ω x (w.getVert i) + ·) hj).trans
  hi.2.2)

private theorem reg_direction_macro_gap (μ : PtNorm 1)
    (hC : IsC1HolderOnCircle μ (1 / 2)) {x y : Vertex 1} {ω : Config 1}
    (w : (latticeGraph 1).Walk x y) (hw : walkCost ω w = passageTime ω x y)
    (hv : point y - point x ≠ 0) {E : ℝ}
    (hfit : ∀ a ∈ w.support, ∀ b ∈ w.support,
      |(passageTime ω a b : ℝ) - μ.val (point b - point a)| ≤ E)
    {i j : ℕ} (hij : i ≤ j) :
    let d := point (w.getVert j) - point (w.getVert i)
    μ.val d - fderiv ℝ (fun z => μ.val z) (point y - point x) d ≤ 4 * E := by
  let v := point y - point x
  let a := point (w.getVert i) - point x
  let d := point (w.getVert j) - point (w.getVert i)
  let b := point y - point (w.getVert j)
  let L := fderiv ℝ (fun z => μ.val z) v
  have hL : ∀ z, L z ≤ μ.val z := fderiv_apply_le_norm μ hv (hC.1 _ hv)
  have hLv : L v = μ.val v := fderiv_apply_self μ hv (hC.1 _ hv)
  have heq : v = a + d + b := by dsimp [v, a, d, b]; abel
  have hsum : L v = L a + L d + L b := by rw [heq, map_add, map_add]
  have hi := w.getVert_mem_support i
  have hj := w.getVert_mem_support j
  change μ.val d - L d ≤ 4 * E
  linarith only [(abs_le.mp (hfit x w.start_mem_support _ hi)).1,
    (abs_le.mp (hfit _ hi _ hj)).1, (abs_le.mp (hfit _ hj y w.end_mem_support)).1,
    (abs_le.mp (hfit x w.start_mem_support y w.end_mem_support)).2,
    reg_direction_three_costs w hw hij, hsum, hLv, hL a, hL b]

private theorem reg_direction_macro_error {K B r s : ℝ}
    (hK : 0 < K) (hB : 1 ≤ B) (hr : 0 < r) (hs : r / 2 ≤ s) :
    (4 * (K * (B * r) ^ (3 / 4 : ℝ))) / s ≤
      (8 * K * B ^ (3 / 4 : ℝ)) * r ^ (-(1 / 4) : ℝ) := by
  calc
    _ ≤ (4 * (K * (B * r) ^ (3 / 4 : ℝ))) / (r / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hs
    _ = (8 * K * B ^ (3 / 4 : ℝ)) * r ^ (-(1 / 4) : ℝ) := by
      rw [Real.mul_rpow (zero_le_one.trans hB) hr.le,
        show (-(1 / 4) : ℝ) = 3 / 4 - 1 by norm_num, Real.rpow_sub_one hr.ne']
      ring

private theorem reg_direction_chord_of_long_side (μ : PtNorm 1) {R K ε : ℝ} {ω : Config 1}
    (hend : ∀ {x y : Vertex 1}, point y - point x ≠ 0 →
      ∀ (w : (latticeGraph 1).Walk x y), walkCost ω w = passageTime ω x y →
        (∀ u ∈ w.support, ∀ v ∈ w.support, |(passageTime ω u v : ℝ) - μ.val (point v - point u)| ≤
          K * (max R ‖point v - point u‖) ^ (3 / 4 : ℝ)) →
        ∀ z ∈ w.support, R ≤ ‖point z - point x‖ →
          ‖regChordUnit (point z - point x) - regChordUnit (point y - point x)‖ ≤ ε / 2)
    {x y : Vertex 1} (w : (latticeGraph 1).Walk x y)
    (hv : 0 < ‖point y - point x‖) (hcut : R ≤ ‖point y - point x‖ / 4)
    (hw : walkCost ω w = passageTime ω x y)
    (hfit : ∀ u ∈ w.support, ∀ v ∈ w.support, |(passageTime ω u v : ℝ) - μ.val
        (point v - point u)| ≤
      K * (max R ‖point v - point u‖) ^ (3 / 4 : ℝ))
    {i j : ℕ} (hij : i ≤ j) (hd : R ≤ ‖point (w.getVert j) - point (w.getVert i)‖)
    (hlong : ‖point y - point x‖ / 4 ≤ ‖point y - point (w.getVert i)‖ ∨
      ‖point y - point x‖ / 4 ≤ ‖point (w.getVert j) - point x‖) :
    ‖regChordUnit (point (w.getVert j) - point (w.getVert i)) -
      regChordUnit (point y - point x)‖ ≤ ε := by
  let v := point y - point x
  let a := point y - point (w.getVert i)
  let b := point (w.getVert j) - point x
  let d := point (w.getVert j) - point (w.getVert i)
  have hv₀ := norm_pos_iff.mp hv
  change ‖regChordUnit d - regChordUnit v‖ ≤ ε
  have htests {u z : Vertex 1} (p : (latticeGraph 1).Walk u z)
      (hsub : ∀ q ∈ p.support, q ∈ w.support) :=
    fun s hs t ht => hfit s (hsub s hs) t (hsub t ht)
  rcases hlong with ha | hb
  · have ha₀ : a ≠ 0 := norm_pos_iff.mp (by linarith only [ha, hv])
    have hj : w.getVert j ∈ (w.drop i).support := by
      have hh := (w.drop i).getVert_mem_support (j - i)
      rwa [Walk.drop_getVert, Nat.add_sub_of_le hij] at hh
    have hda : ‖regChordUnit d - regChordUnit a‖ ≤ ε / 2 :=
      hend (x := w.getVert i) (y := y) ha₀ (w.drop i) (reg_direction_split w hw i).2.1
        (htests _ fun q hq => by
          rw [Walk.drop_support_eq_support_drop_min] at hq
          exact List.mem_of_mem_drop hq) _ hj hd
    have ha_neg : point (w.getVert i) - point y = -a := (neg_sub _ _).symm
    have hv_neg : point x - point y = -v := (neg_sub _ _).symm
    have hv_rev : point x - point y ≠ 0 := hv_neg.symm ▸ neg_ne_zero.mpr hv₀
    have ha_rev : R ≤ ‖point (w.getVert i) - point y‖ := by
      rw [ha_neg, norm_neg]
      exact hcut.trans ha
    have hav := hend (x := y) (y := x) hv_rev w.reverse (reg_direction_reverse w hw)
      (htests w.reverse fun q hq => by simpa only [Walk.support_reverse, List.mem_reverse] using hq)
      (w.getVert i) (by simpa only [Walk.support_reverse, List.mem_reverse] using
      w.getVert_mem_support i)
      ha_rev
    rw [ha_neg, hv_neg, reg_chord_unit_neg, reg_chord_unit_neg, neg_sub_neg, norm_sub_rev] at hav
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (by linarith only [hda, hav])
  · have hb₀ : b ≠ 0 := norm_pos_iff.mp (by linarith only [hb, hv])
    have hi : w.getVert i ∈ (w.take j).support := by
      have hh := (w.take j).getVert_mem_support i
      rwa [Walk.take_getVert, min_eq_right hij] at hh
    have hd_neg : point (w.getVert i) - point (w.getVert j) = -d := (neg_sub _ _).symm
    have hb_neg : point x - point (w.getVert j) = -b := (neg_sub _ _).symm
    have hb_rev : point x - point (w.getVert j) ≠ 0 := hb_neg.symm ▸ neg_ne_zero.mpr hb₀
    have hd_rev : R ≤ ‖point (w.getVert i) - point (w.getVert j)‖ := by
      rw [hd_neg, norm_neg]
      exact hd
    have hdb := hend (x := w.getVert j) (y := x) hb_rev
      (w.take j).reverse (reg_direction_reverse _ (reg_direction_split w hw j).1)
      (htests (w.take j).reverse fun q hq => by
        rw [Walk.support_reverse, List.mem_reverse, Walk.support_take] at hq
        exact List.mem_of_mem_take hq)
      (w.getVert i) (by rwa [Walk.support_reverse, List.mem_reverse]) hd_rev
    rw [hd_neg, hb_neg, reg_chord_unit_neg, reg_chord_unit_neg, neg_sub_neg, norm_sub_rev] at hdb
    have hbv : ‖regChordUnit b - regChordUnit v‖ ≤ ε / 2 :=
      hend (x := x) (y := y) hv₀ w hw hfit _ (w.getVert_mem_support j) (hcut.trans hb)
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (by linarith only [hdb, hbv])

/-- Uniform local tests control travel-order chords of any minimizing walk with
bounded diameter relative to its endpoint separation. -/
theorem exists_reg_geodesic_chord_direction (μ : PtNorm 1)
    (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}) (hC : IsC1HolderOnCircle μ (1 / 2))
    {K B ε : ℝ} (hK : 0 < K) (hB : 1 ≤ B) (hε : 0 < ε) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ R : ℝ, T ≤ R →
      ∀ (ω : Config 1) {x y : Vertex 1} (w : (latticeGraph 1).Walk x y),
        0 < ‖point y - point x‖ → R ≤ ‖point y - point x‖ / 4 →
        walkCost ω w = passageTime ω x y →
        (∀ u ∈ w.support, ∀ v ∈ w.support, ‖point v - point u‖ ≤ B * ‖point y - point x‖) →
        (∀ u ∈ w.support, ∀ v ∈ w.support, |(passageTime ω u v : ℝ) - μ.val (point v - point u)| ≤
          K * (max R ‖point v - point u‖) ^ (3 / 4 : ℝ)) →
        ∀ i j : ℕ, i ≤ j → R ≤ ‖point (w.getVert j) - point (w.getVert i)‖ →
          ‖‖point (w.getVert j) - point (w.getVert i)‖⁻¹ •
              (point (w.getVert j) - point (w.getVert i)) -
            ‖point y - point x‖⁻¹ • (point y - point x)‖ ≤ ε := by
  obtain ⟨T, hT, hanchored⟩ :=
    exists_stripCompare_geodesic_direction μ hS (by norm_num) (by norm_num) hC hK
      (show 0 < ε / 2 by positivity)
  obtain ⟨δ, hδ, hgap⟩ := reg_direction_exists_unit_gap μ hS hC hε
  let A := 8 * K * B ^ (3 / 4 : ℝ)
  have hlim : Tendsto (fun r : ℝ => A * r ^ (-(1 / 4) : ℝ)) atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul A
  obtain ⟨U, hU⟩ := eventually_atTop.mp (hlim.eventually (eventually_lt_nhds hδ))
  refine ⟨max T U, hT.trans (le_max_left _ _), ?_⟩
  intro R hR ω x y w hv hcut hw hbox hfit i j hij hd
  let v := point y - point x
  let a := point y - point (w.getVert i)
  let b := point (w.getVert j) - point x
  let d := point (w.getVert j) - point (w.getVert i)
  have hv₀ := norm_pos_iff.mp hv
  change ‖regChordUnit d - regChordUnit v‖ ≤ ε
  by_cases hlong : ‖v‖ / 4 ≤ ‖a‖ ∨ ‖v‖ / 4 ≤ ‖b‖
  · exact reg_direction_chord_of_long_side μ (@hanchored R ((le_max_left T U).trans hR) ω)
      w hv hcut hw hfit hij hd hlong
  push Not at hlong
  have heq : v = a + b - d := by dsimp [v, a, b, d]; abel
  have hlarge : ‖v‖ / 2 ≤ ‖d‖ := by
    have hh := norm_sub_le (a + b) d
    rw [← heq] at hh
    linarith only [hh, norm_add_le a b, hlong.1, hlong.2]
  have hdpos : 0 < ‖d‖ := by linarith only [hlarge, hv]
  have hBR : R ≤ B * ‖v‖ := hcut.trans
    (by linarith only [le_mul_of_one_le_left hv.le hB, hv])
  have hfit' (u : Vertex 1) (hu : u ∈ w.support) (z : Vertex 1) (hz : z ∈ w.support) :
      |(passageTime ω u z : ℝ) - μ.val (point z - point u)| ≤ K * (B * ‖v‖) ^ (3 / 4 : ℝ) :=
    (hfit u hu z hz).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      ((norm_nonneg _).trans (le_max_right _ _)) (max_le hBR (hbox u hu z hz)) (by norm_num)) hK.le)
  apply hgap d v (norm_pos_iff.mp hdpos) hv₀
  refine (div_le_div_of_nonneg_right (reg_direction_macro_gap μ hC w hw hv₀ hfit' hij)
    hdpos.le).trans ((reg_direction_macro_error hK hB hv hlarge).trans ?_)
  exact (hU ‖v‖ (((le_max_right T U).trans hR).trans (hcut.trans (by linarith only [hv])))).le

end FPPLattice
