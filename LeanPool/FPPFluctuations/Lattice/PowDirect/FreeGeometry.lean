/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowDirect
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
import LeanPool.FPPFluctuations.Lattice.PowDirect.Support
import LeanPool.FPPFluctuations.Lattice.StripCompare.GeodesicDirection
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Free time-constant tests control the direction of interior chords of a minimizing walk. -/

public section

open scoped NNReal
open Filter

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

private theorem pow_direct_free_split {x y : Vertex 1} {ω : Config 1}
    (γ : (latticeGraph 1).Walk x y) (hγ : walkCost ω γ = passageTime ω x y) (i : ℕ) :
    walkCost ω (γ.take i) = passageTime ω x (γ.getVert i) ∧
    walkCost ω (γ.drop i) = passageTime ω (γ.getVert i) y ∧
    passageTime ω x (γ.getVert i) + passageTime ω (γ.getVert i) y = passageTime ω x y := by
  have ht := CurvatureVariance.Infra.FPP.passageTime_le_walkCost ω (γ.take i)
  have hd := CurvatureVariance.Infra.FPP.passageTime_le_walkCost ω (γ.drop i)
  have hsum : walkCost ω (γ.take i) + walkCost ω (γ.drop i) = passageTime ω x y := by
    rw [← walkCost_append, γ.append_take_drop_eq, hγ]
  have htri := CurvatureVariance.Infra.FPP.passageTime_triangle ω x (γ.getVert i) y
  have he := htri.antisymm ((add_le_add ht hd).trans_eq hsum)
  have hle : walkCost ω (γ.take i) + passageTime ω (γ.getVert i) y ≤
      passageTime ω x (γ.getVert i) + passageTime ω (γ.getVert i) y :=
    (add_le_add le_rfl hd).trans (hsum.trans he).le
  have hte : walkCost ω (γ.take i) = passageTime ω x (γ.getVert i) :=
    ht.antisymm' (le_of_add_le_add_right hle)
  have hde : walkCost ω (γ.drop i) = passageTime ω (γ.getVert i) y := by
    rw [hte, he] at hsum
    exact add_left_cancel hsum
  exact ⟨hte, hde, he.symm⟩

private noncomputable def powDirectUnit (v : Pt 1) : Pt 1 := ‖v‖⁻¹ • v

private theorem pow_direct_unit_neg (v : Pt 1) : powDirectUnit (-v) = -powDirectUnit v := by
  simp only [powDirectUnit, norm_neg, smul_neg]

private theorem pow_direct_free_suffix_direction (μ : PtNorm 1) {R K ε : ℝ}
    (hdir : ∀ (ω : Config 1) {x y : Vertex 1}, point y - point x ≠ 0 →
      ∀ (p : (latticeGraph 1).Walk x y), walkCost ω p = passageTime ω x y →
        (∀ u ∈ p.support, ∀ v ∈ p.support, |(passageTime ω u v : ℝ) - μ.val (point v - point u)| ≤
          K * (max R ‖point v - point u‖) ^ (3 / 4 : ℝ)) →
        ∀ z ∈ p.support, R ≤ ‖point z - point x‖ →
          ‖powDirectUnit (point z - point x) - powDirectUnit (point y - point x)‖ ≤ ε / 2)
    (ω : Config 1) {x y : Vertex 1} (γ : (latticeGraph 1).Walk x y)
    (hγ : walkCost ω γ = passageTime ω x y)
    (hfit : ∀ u ∈ γ.support, ∀ v ∈ γ.support, |(passageTime ω u v : ℝ) - μ.val
        (point v - point u)| ≤
      K * (max R ‖point v - point u‖) ^ (3 / 4 : ℝ))
    (i j : ℕ) (hij : i ≤ j) (hw : point y - point x ≠ 0)
    (ha : R ≤ ‖point y - point (γ.getVert i)‖)
    (ha₀ : point y - point (γ.getVert i) ≠ 0)
    (hd : R ≤ ‖point (γ.getVert j) - point (γ.getVert i)‖) :
    ‖powDirectUnit (point (γ.getVert j) - point (γ.getVert i)) -
      powDirectUnit (point y - point x)‖ ≤ ε := by
  let a := point y - point (γ.getVert i)
  let d := point (γ.getVert j) - point (γ.getVert i)
  let w := point y - point x
  have hrev {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
      (hp : walkCost ω p = passageTime ω u v) : walkCost ω p.reverse = passageTime ω v u := by
    rw [walkCost_reverse, hp, CurvatureVariance.Infra.FPP.passageTime_symm]
  have hmem : γ.getVert j ∈ (γ.drop i).support := by
    have hh := (γ.drop i).getVert_mem_support (j - i)
    rwa [Walk.drop_getVert, Nat.add_sub_of_le hij] at hh
  have hdrop (u : Vertex 1) (hu : u ∈ (γ.drop i).support) : u ∈ γ.support := by
    rw [Walk.drop_support_eq_support_drop_min] at hu
    exact List.mem_of_mem_drop hu
  have hda : ‖powDirectUnit d - powDirectUnit a‖ ≤ ε / 2 :=
    hdir ω ha₀ (γ.drop i) (pow_direct_free_split γ hγ i).2.1
      (fun u hu v hv => hfit u (hdrop u hu) v (hdrop v hv)) (γ.getVert j) hmem hd
  have hfrom : point x - point y ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.mpr hw
  have hnext : R ≤ ‖point (γ.getVert i) - point y‖ := by rwa [norm_sub_rev]
  have hback (u : Vertex 1) : u ∈ γ.reverse.support ↔ u ∈ γ.support := by
    rw [Walk.support_reverse, List.mem_reverse]
  have hdirRev := hdir ω hfrom γ.reverse (hrev γ hγ)
    (fun u hu v hv => hfit u ((hback u).mp hu) v ((hback v).mp hv))
    (γ.getVert i) ((hback _).mpr (γ.getVert_mem_support i)) hnext
  have hwa : ‖powDirectUnit a - powDirectUnit w‖ ≤ ε / 2 := by
    have hna : -a = point (γ.getVert i) - point y := by dsimp [a]; abel
    have hnw : -w = point x - point y := by dsimp [w]; abel
    rw [← hna, ← hnw, pow_direct_unit_neg, pow_direct_unit_neg, neg_sub_neg, norm_sub_rev]
      at hdirRev
    exact hdirRev
  exact (norm_sub_le_norm_sub_add_norm_sub (powDirectUnit d) (powDirectUnit a) (powDirectUnit
    w)).trans
    (by linarith only [hda, hwa])

private theorem pow_direct_exists_free_macro_direction (μ : PtNorm 1)
    (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}) (hC1 : IsC1HolderOnCircle μ (1 / 4))
    {K B ε : ℝ} (hK : 0 < K) (hB : 1 ≤ B) (hε : 0 < ε) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ (R : ℝ), T ≤ R →
      ∀ (ω : Config 1) {x y : Vertex 1} (γ : (latticeGraph 1).Walk x y),
        0 < ‖point y - point x‖ → R ≤ ‖point y - point x‖ / 4 →
        walkCost ω γ = passageTime ω x y →
        (∀ u ∈ γ.support, ∀ v ∈ γ.support, ‖point v - point u‖ ≤ B * ‖point y - point x‖) →
        (∀ u ∈ γ.support, ∀ v ∈ γ.support, |(passageTime ω u v : ℝ) - μ.val (point v - point u)| ≤
          K * (max R ‖point v - point u‖) ^ (3 / 4 : ℝ)) →
        ∀ i j : ℕ, i ≤ j → ‖point y - point x‖ / 2 ≤ ‖point (γ.getVert j) - point (γ.getVert i)‖ →
          ‖‖point (γ.getVert j) - point (γ.getVert i)‖⁻¹ •
              (point (γ.getVert j) - point (γ.getVert i)) -
            ‖point y - point x‖⁻¹ • (point y - point x)‖ ≤ ε := by
  obtain ⟨C, hC, hgap⟩ := exists_pow_direct_support_le_of_gap μ hC1
  obtain ⟨η, hη, hinv⟩ := exists_norm_sub_le_of_norm_fderiv_sub_le μ hS hC1.1 hε
  let δ := (η / C) ^ (5 : ℕ)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let A := 16 * K * B ^ (3 / 4 : ℝ)
  have hlim : Tendsto (fun r : ℝ => A * r ^ (-(1 / 4) : ℝ)) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul A
  obtain ⟨U, hU⟩ := eventually_atTop.mp (hlim.eventually (eventually_lt_nhds hδ))
  refine ⟨max 1 U, le_max_left _ _, ?_⟩
  intro R hR ω x y γ hl hcut hγ hbox hfit i j hij hdl
  let w := point y - point x
  let d := point (γ.getVert j) - point (γ.getVert i)
  have hw : w ≠ 0 := norm_pos_iff.mp hl
  change ‖powDirectUnit d - powDirectUnit w‖ ≤ ε
  let L := fderiv ℝ (fun z => μ.val z) w
  have hL : ∀ z, L z ≤ μ.val z := fderiv_apply_le_norm μ hw (hC1.1 _ hw)
  have hLw : L w = μ.val w := fderiv_apply_self μ hw (hC1.1 _ hw)
  let E := K * (B * ‖w‖) ^ (3 / 4 : ℝ)
  have hfit' (u : Vertex 1) (hu : u ∈ γ.support) (v : Vertex 1) (hv : v ∈ γ.support) :
      |(passageTime ω u v : ℝ) - μ.val (point v - point u)| ≤ E := by
    have hBR : R ≤ B * ‖w‖ :=
      hcut.trans (by linarith only [le_mul_of_one_le_left hl.le hB, hl])
    exact (hfit u hu v hv).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      ((norm_nonneg _).trans (le_max_right _ _)) (max_le hBR (hbox u hu v hv)) (by norm_num)) hK.le)
  let p := point (γ.getVert i) - point x
  let s := point y - point (γ.getVert j)
  have hwps : w = p + d + s := by dsimp [w, p, d, s]; abel
  have hcost : (passageTime ω x (γ.getVert i) : ℝ) +
      (passageTime ω (γ.getVert i) (γ.getVert j) : ℝ) +
      (passageTime ω (γ.getVert j) y : ℝ) = passageTime ω x y := by
    have hi := pow_direct_free_split γ hγ i
    have hj := (pow_direct_free_split (γ.drop i) hi.2.1 (j - i)).2.2
    rw [Walk.drop_getVert, Nat.add_sub_of_le hij] at hj
    exact_mod_cast (add_assoc _ _ _).trans ((congrArg (passageTime ω x (γ.getVert i) + ·) hj).trans
      hi.2.2)
  have hdef : μ.val d - L d ≤ 4 * E := by
    have hsum : L w = L p + L d + L s := by rw [hwps, map_add, map_add]
    linarith only [(abs_le.mp (hfit' x γ.start_mem_support _ (γ.getVert_mem_support i))).1,
      (abs_le.mp (hfit' _ (γ.getVert_mem_support i) _ (γ.getVert_mem_support j))).1,
      (abs_le.mp (hfit' _ (γ.getVert_mem_support j) y γ.end_mem_support)).1,
      (abs_le.mp (hfit' x γ.start_mem_support y γ.end_mem_support)).2, hcost, hsum, hLw, hL p, hL s]
  have hd₀ : 0 < ‖d‖ := by linarith only [hdl, hl]
  have hdne := norm_pos_iff.mp hd₀
  have hratio : (μ.val d - L d) / ‖d‖ ≤ A * ‖w‖ ^ (-(1 / 4) : ℝ) := by
    calc
      _ ≤ (4 * E) / (‖w‖ / 2) :=
        (div_le_div_of_nonneg_right hdef hd₀.le).trans (div_le_div_of_nonneg_left
          ((sub_nonneg.mpr (hL d)).trans hdef) (by positivity) hdl)
      _ ≤ _ := by
        dsimp only [E, A]
        rw [Real.mul_rpow (by linarith only [hB]) hl.le, Real.rpow_neg hl.le]
        have heq : ‖w‖ ^ (3 / 4 : ℝ) * ‖w‖ ^ (1 / 4 : ℝ) = ‖w‖ := by
          rw [← Real.rpow_add hl, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one]
        rw [← div_eq_mul_inv]
        apply (div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hl _)).mpr
        rw [show 4 * (K * (B ^ (3 / 4 : ℝ) * ‖w‖ ^ (3 / 4 : ℝ))) * ‖w‖ ^ (1 / 4 : ℝ) =
          4 * K * B ^ (3 / 4 : ℝ) * (‖w‖ ^ (3 / 4 : ℝ) * ‖w‖ ^ (1 / 4 : ℝ)) by ring, heq]
        nlinarith only [mul_nonneg (mul_nonneg hK.le (Real.rpow_nonneg (by linarith only [hB]) (3 /
          4))) hl.le]
  have hsmall := hU ‖w‖ (((le_max_right 1 U).trans hR).trans (hcut.trans (by linarith only [hl])))
  refine hinv (‖d‖⁻¹ • d) (‖w‖⁻¹ • w)
    (norm_smul_inv_norm (𝕜 := ℝ) hdne) (norm_smul_inv_norm (𝕜 := ℝ) hw) ?_
  rw [fderiv_smul_eq μ (inv_pos.mpr hd₀), fderiv_smul_eq μ (inv_pos.mpr hl)]
  refine (hgap d w hdne hw).trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (div_nonneg (sub_nonneg.mpr (hL d)) hd₀.le) (hratio.trans hsmall.le) (by norm_num))
      hC.le).trans_eq ?_)
  dsimp only [δ]
  rw [show (1 / 5 : ℝ) = ((5 : ℕ) : ℝ)⁻¹ by norm_num,
    Real.pow_rpow_inv_natCast (by positivity : 0 ≤ η / C) (by decide : (5 : ℕ) ≠ 0)]
  field_simp

/-- A common test over the support gives a direction estimate for every sufficiently long
travel-order chord. The box diameter bound is measured relative to the endpoint displacement. -/
theorem exists_pow_direct_free_chord_direction (μ : PtNorm 1)
    (hS : StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}) (hC1 : IsC1HolderOnCircle μ (1 / 4))
    {K B ε : ℝ} (hK : 0 < K) (hB : 1 ≤ B) (hε : 0 < ε) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ (R : ℝ), T ≤ R →
      ∀ (ω : Config 1) {x y : Vertex 1} (γ : (latticeGraph 1).Walk x y),
        0 < ‖point y - point x‖ → R ≤ ‖point y - point x‖ / 4 →
        walkCost ω γ = passageTime ω x y →
        (∀ u ∈ γ.support, ∀ v ∈ γ.support, ‖point v - point u‖ ≤ B * ‖point y - point x‖) →
        (∀ u ∈ γ.support, ∀ v ∈ γ.support, |(passageTime ω u v : ℝ) - μ.val (point v - point u)| ≤
          K * (max R ‖point v - point u‖) ^ (3 / 4 : ℝ)) →
        ∀ i j : ℕ, i ≤ j → j ≤ γ.length → R ≤ ‖point (γ.getVert j) - point (γ.getVert i)‖ →
          ‖‖point (γ.getVert j) - point (γ.getVert i)‖⁻¹ •
              (point (γ.getVert j) - point (γ.getVert i)) -
            ‖point y - point x‖⁻¹ • (point y - point x)‖ ≤ ε := by
  have he : 0 < ε / 2 := by positivity
  obtain ⟨T, hT, hdir⟩ :=
    exists_stripCompare_geodesic_direction μ hS (by norm_num) (by norm_num) hC1 hK he
  obtain ⟨U, hU, hmacro⟩ := pow_direct_exists_free_macro_direction μ hS hC1 hK hB hε
  refine ⟨max T U, hT.trans (le_max_left _ _), ?_⟩
  intro R hR ω x y γ hl hcut hγ hbox hfit i j hij hjN hd
  let w := point y - point x
  let d := point (γ.getVert j) - point (γ.getVert i)
  let a := point y - point (γ.getVert i)
  let b := point (γ.getVert j) - point x
  have hw : w ≠ 0 := norm_pos_iff.mp hl
  have hR₁ : 1 ≤ R := hT.trans ((le_max_left T U).trans hR)
  have hendpoint := hdir R ((le_max_left T U).trans hR)
  change ‖powDirectUnit d - powDirectUnit w‖ ≤ ε
  by_cases ha : R ≤ ‖a‖
  · exact pow_direct_free_suffix_direction μ hendpoint ω γ hγ hfit i j hij hw ha
      (norm_pos_iff.mp (by linarith only [hR₁, ha])) hd
  by_cases hb : R ≤ ‖b‖
  · have hrev : walkCost ω γ.reverse = passageTime ω y x := by
      rw [walkCost_reverse, hγ, CurvatureVariance.Infra.FPP.passageTime_symm]
    have htest (u : Vertex 1) (hu : u ∈ γ.reverse.support) (v : Vertex 1)
        (hv : v ∈ γ.reverse.support) :=
      hfit u (by simpa only [Walk.support_reverse, List.mem_reverse] using hu)
        v (by simpa only [Walk.support_reverse, List.mem_reverse] using hv)
    have hri : γ.reverse.getVert (γ.length - i) = γ.getVert i := by
      rw [Walk.getVert_reverse, show γ.length - (γ.length - i) = i by omega]
    have hrj : γ.reverse.getVert (γ.length - j) = γ.getVert j := by
      rw [Walk.getVert_reverse, show γ.length - (γ.length - j) = j by omega]
    have hnegw : point x - point y = -w := by dsimp [w]; abel
    have hnegb : point x - point (γ.getVert j) = -b := by dsimp [b]; abel
    have hnegd : point (γ.getVert i) - point (γ.getVert j) = -d := by dsimp [d]; abel
    have hb₀ : b ≠ 0 := norm_pos_iff.mp (by linarith only [hR₁, hb])
    have hh := pow_direct_free_suffix_direction μ hendpoint ω γ.reverse hrev htest
      (γ.length - j) (γ.length - i) (by omega)
      (by rw [hnegw]; exact neg_ne_zero.mpr hw)
      (by rwa [hrj, hnegb, norm_neg])
      (by rw [hrj, hnegb]; exact neg_ne_zero.mpr hb₀)
      (by rwa [hri, hrj, hnegd, norm_neg])
    rw [hri, hrj, hnegd, hnegw, pow_direct_unit_neg, pow_direct_unit_neg, neg_sub_neg, norm_sub_rev]
    at hh
    exact hh
  have hwEq : w = a + b - d := by dsimp [w, a, b, d]; abel
  have hdl : ‖w‖ / 2 ≤ ‖d‖ := by
    have hh := norm_sub_le (a + b) d
    rw [← hwEq] at hh
    linarith only [hh, norm_add_le a b, lt_of_not_ge ha, lt_of_not_ge hb, hcut]
  exact hmacro R ((le_max_right T U).trans hR) ω γ hl hcut hγ hbox hfit i j hij hdl

end FPPLattice
