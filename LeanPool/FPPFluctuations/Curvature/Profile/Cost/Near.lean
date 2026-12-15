/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Profile.Cost.AnchorComparison
import LeanPool.FPPFluctuations.Curvature.Profile.Cost.WindowIndex
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform free cost comparisons in the near-slope regime of the window. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Union bound for the two cap failures and a chord failure in each anchor orientation. -/
theorem profileCost_measure_near (P : Measure (Config 1)) (μ : PtNorm 1)
    {A θ U D L : ℝ} (hA : 0 < A) (hA' : A ≤ 1 / 100) (hθ : 0 < θ) (hθ' : θ ≤ 1 / 32)
    (hU : 0 < U) (hD : 0 < D) :
    ∃ Btail C : ℝ, 0 < Btail ∧ 0 < C ∧
    ∀ {s n t a h z : ℝ}, 1 ≤ s → s ≤ n → |t| ≤ 5 / 4 → 1 ≤ z →
    let q := scaleR μ n t
    let w := scaleW μ n t
    ∀ (hq : 0 < q), scaleW μ s t ≤ w → w ≤ n →
    1 ≤ θ * (A * n) → 1 ≤ θ * (A * w) →
    ∀ b : ℝ, |b - deriv (slopeCost μ) t| ≤ q / w →
    (∀ x : Vertex 1, ∀ v : ℝ, 1 ≤ v →
      P (profileCostCapEvent μ t b q hq (A * n) (A * w) θ (U * v ^ 2) x) ≤ ENNReal.ofReal (U *
        Real.exp (-v))) →
    (∀ v : ℝ, 1 ≤ v → ∀ u v' : Vertex 1,
      P (profileCostChordEvent μ t n w (D * q * v ^ 2) u v') ≤ ENNReal.ofReal (Real.exp (-v))) →
    ∀ δ : ℝ,
    (∀ B : ℝ, 1 ≤ B → B * scaleU μ n t ≤ δ → ∀ l r l' r' : ℝ,
      n / 2 ≤ l → l ≤ 4 * n → |r| ≤ B * w →
      |l' - l| ≤ 3 * A * n → |r' - r| ≤ 3 * A * B * w →
      |profileK μ t l' r' - profileK μ t l r| ≤ L * (3 * A) * profileE μ t n B) →
    P {ω | ∃ x y : Vertex 1, a ≤ x.1 ∧ (y.1 : ℝ) ≤ a + 8 * s ∧
      n / 2 ≤ ((y - x).1 : ℝ) ∧ ((y - x).1 : ℝ) ≤ 4 * n ∧
      |lineOffset t 0 (y - x)| ≤ 1 / 16 * ((y - x).1 : ℝ) ∧
      let B := max 1 (|lineOffset t 0 (y - x)| / w)
      B * scaleU μ n t ≤ δ ∧
      L * (3 * A) * profileE μ t n B +
        C * (z + Real.log (profileH μ t h s x y)) ^ 2 * Real.sqrt B * q <
      |profileCostFree μ t ω x y - profileK μ t ((y - x).1 : ℝ) (lineOffset t 0 (y - x))|} ≤
      ENNReal.ofReal (Btail * Real.exp (-z)) := by
  classical
  obtain ⟨K, hK, hcount⟩ := profileCost_measure_union_pairs P
  obtain ⟨G, hG, hlog⟩ := profileCost_mesh_log_bound μ hA (half_pos hθ)
  let J := 5 * D + 2 * (U + 1)
  have hJ : 0 < J := by dsimp [J]; positivity
  refine ⟨K * (2 * (2 * U + 1)), J * G ^ 2, by positivity, by positivity, ?_⟩
  intro s n t a h z hs hsn ht hz q w hq hW hwn htime hheight b hb hcap hchord δ hlip
  have hn := (zero_lt_one.trans_le hs).trans_le hsn
  have hw : 0 < w := scaleW_pos μ hn t
  let V (i j : ℤ × ℤ) := z + profileCostLogWeight i + profileCostLogWeight j
  have hV (i j : ℤ × ℤ) : 1 ≤ V i j := by
    dsimp [V]
    linarith only [hz, profileCostLogWeight_nonneg i, profileCostLogWeight_nonneg j]
  let anchor := profileCostMeshAnchor ⌊a⌋ h t (A * n) (A * w) (θ / 2)
  let E (i j : ℤ × ℤ) (back : Bool) :=
    let v := V i j
    let u := anchor i back
    let z' := anchor j (!back)
    (profileCostCapEvent μ t b q hq (A * n) (A * w) θ (U * v ^ 2) u ∪
      profileCostCapEvent μ t b q hq (A * n) (A * w) θ (U * v ^ 2) z') ∪
      profileCostChordEvent μ t n w (D * q * v ^ 2) u z'
  have hE (i j : ℤ × ℤ) (back : Bool) :
      P (E i j back) ≤ ENNReal.ofReal ((2 * U + 1) * Real.exp (-(V i j))) := by
    have hc₁ := hcap (anchor i back) (V i j) (hV i j)
    have hc₂ := hcap (anchor j (!back)) (V i j) (hV i j)
    have hd := hchord (V i j) (hV i j) (anchor i back) (anchor j (!back))
    dsimp only [E]
    refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add hc₁
      hc₂)) hd) |>.trans_eq ?_
    have hnon : 0 ≤ U * Real.exp (-(V i j)) := by positivity
    rw [← ENNReal.ofReal_add hnon hnon, ← ENNReal.ofReal_add (add_nonneg hnon hnon) (Real.exp_pos
      _).le]
    congr 1
    ring
  let Test (i j : ℤ × ℤ) := E i j true ∪ E i j false
  have hTest (i j : ℤ × ℤ) :
      P (Test i j) ≤ ENNReal.ofReal ((2 * (2 * U + 1)) *
        Real.exp (-(z + profileCostLogWeight i + profileCostLogWeight j))) := by
    refine (measure_union_le _ _).trans (add_le_add (hE i j true) (hE i j false)) |>.trans_eq ?_
    have hnon : 0 ≤ (2 * U + 1) * Real.exp (-(V i j)) := by positivity
    rw [← ENNReal.ofReal_add hnon hnon]
    dsimp only [V]
    congr 1
    ring
  refine (measure_mono (t := ⋃ i, ⋃ j, Test i j) ?_).trans (hcount Test _ z (by positivity) hTest)
  rintro ω ⟨x, y, hx, hy, hl, hLx, hnear, hBδ, hbad⟩
  let l := ((y - x).1 : ℝ)
  let r := lineOffset t 0 (y - x)
  let B := max 1 (|r| / w)
  let ix := profileCostMeshIndex ⌊a⌋ h t (A * n) (A * w) (θ / 2) x
  let iy := profileCostMeshIndex ⌊a⌋ h t (A * n) (A * w) (θ / 2) y
  let v := V ix iy
  have hv := hV ix iy
  have hB : 1 ≤ B := le_max_left _ _
  have hBW : |r| ≤ B * w := (div_le_iff₀ hw).mp (le_max_right _ _)
  have hxy : (x.1 : ℝ) ≤ y.1 := by
    have H : l = (y.1 : ℝ) - x.1 := by simp only [l, Prod.fst_sub, Int.cast_sub]
    linarith only [H, hl, hn]
  have hvle : v ≤ G * (z + Real.log (profileH μ t h s x y)) := hlog hs hsn hz hW x y hx hxy hy
  have hqv : 0 ≤ v := zero_le_one.trans hv
  have hsum : (U * v ^ 2 + θ * A) * q + (U * v ^ 2 + θ * A) * q +
      D * q * v ^ 2 * (5 * Real.sqrt B) ≤ J * v ^ 2 * Real.sqrt B * q := by
    have hf : 1 ≤ Real.sqrt B := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hB
    have hv₂ : 1 ≤ v ^ 2 := one_le_pow₀ hv
    have hθA : θ * A ≤ 1 := by
      exact (mul_le_mul hθ' hA' hA.le (by norm_num)).trans (by norm_num)
    have he : θ * A ≤ v ^ 2 * Real.sqrt B :=
      hθA.trans (one_le_mul_of_one_le_of_one_le hv₂ hf)
    have hu : U * v ^ 2 ≤ U * (v ^ 2 * Real.sqrt B) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (sq_nonneg _) hf) hU.le
    have hpositive := mul_le_mul_of_nonneg_right (add_le_add hu he) hq.le
    dsimp [J]
    nlinarith only [hpositive]
  have htotal : J * v ^ 2 * Real.sqrt B * q ≤
      J * G ^ 2 * (z + Real.log (profileH μ t h s x y)) ^ 2 * Real.sqrt B * q := calc
    _ ≤ J * (G * (z + Real.log (profileH μ t h s x y))) ^ 2 * Real.sqrt B * q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hqv hvle 2) hJ.le) (Real.sqrt_nonneg _)) hq.le
    _ = _ := by ring
  refine mem_iUnion.mpr ⟨ix, mem_iUnion.mpr ⟨iy, ?_⟩⟩
  by_contra hbTest
  have hgood (back : Bool) : ω ∉ E ix iy back := by
    cases back
    · exact fun H => hbTest (Or.inr H)
    · exact fun H => hbTest (Or.inl H)
  have hbound (back : Bool) :
      let u := anchor ix back
      let z' := anchor iy (!back)
      |profileCostFree μ t ω u z' - profileK μ t l r| ≤
        L * (3 * A) * profileE μ t n B + D * q * v ^ 2 * (5 * Real.sqrt B) := by
    dsimp only
    let u := anchor ix back
    let z' := anchor iy (!back)
    obtain ⟨hℓ, hδr, hslope, hf⟩ := profileCost_anchor_geometry μ hn hA hA' hθ hθ'
      hwn ht htime hheight ⌊a⌋ h x y back hl hLx hnear hB hBW
    change 0 < (z' - u).1 ∧ _ at hslope
    have htest : ω ∉ profileCostChordEvent μ t n w (D * q * v ^ 2) u z' :=
      fun hh => hgood back (Or.inr hh)
    have hmain : |profileCostFree μ t ω u z' -
        profileK μ t ((z' - u).1 : ℝ) (lineOffset t 0 (z' - u))| ≤
        D * q * v ^ 2 * (5 * Real.sqrt B) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left hf (by positivity))
      by_contra! hfail
      apply htest
      rw [profileCostChordEvent, ite_eq_left hslope]
      exact hfail
    have hK := hlip B hB hBδ l r _ _ hl hLx hBW hℓ hδr
    have hh := abs_add_le (profileCostFree μ t ω u z' -
        profileK μ t ((z' - u).1 : ℝ) (lineOffset t 0 (z' - u)))
      (profileK μ t ((z' - u).1 : ℝ) (lineOffset t 0 (z' - u)) - profileK μ t l r)
    rw [sub_add_sub_cancel] at hh
    linarith only [hh, hmain, hK]
  have hleft (back : Bool) :
      (if back then profileCostFree μ t ω (anchor ix back) x
        else profileCostFree μ t ω x (anchor ix back)) ≤ (U * v ^ 2 + θ * A) * q :=
    profileCost_mesh_cap μ (mul_pos hA hn) hw hA hθ hq htime hheight hb ⌊a⌋ h ω x back
      (fun hh => hgood back (Or.inl (Or.inl hh)))
  have hright (back : Bool) :
      (if !back then profileCostFree μ t ω (anchor iy (!back)) y
        else profileCostFree μ t ω y (anchor iy (!back))) ≤ (U * v ^ 2 + θ * A) * q :=
    profileCost_mesh_cap μ (mul_pos hA hn) hw hA hθ hq htime hheight hb ⌊a⌋ h ω y (!back)
      (fun hh => hgood back (Or.inl (Or.inr hh)))
  have hout₁ := profileCost_free_triangle μ t ω (anchor ix true) x y
  have hout₂ := profileCost_free_triangle μ t ω (anchor ix true) y (anchor iy false)
  have hin₁ := profileCost_free_triangle μ t ω x (anchor ix false) (anchor iy true)
  have hin₂ := profileCost_free_triangle μ t ω x (anchor iy true) y
  have hlo := (abs_le.mp (hbound true)).1
  have hup := (abs_le.mp (hbound false)).2
  have hlefto : profileCostFree μ t ω (anchor ix true) x ≤ _ := hleft true
  have hlefti : profileCostFree μ t ω x (anchor ix false) ≤ _ := hleft false
  have hrighto : profileCostFree μ t ω y (anchor iy false) ≤ _ := hright true
  have hrighti : profileCostFree μ t ω (anchor iy true) y ≤ _ := hright false
  simp only [Bool.not_true] at hlo
  simp only [Bool.not_false] at hup
  change L * (3 * A) * profileE μ t n B +
    J * G ^ 2 * (z + Real.log (profileH μ t h s x y)) ^ 2 * Real.sqrt B * q <
      |profileCostFree μ t ω x y - profileK μ t l r| at hbad
  apply (not_lt_of_ge (abs_le.mpr ⟨?_, ?_⟩)) hbad
  · linarith only [hlo, hout₁, hout₂, hlefto, hrighto, hsum, htotal]
  · linarith only [hup, hin₁, hin₂, hlefti, hrighti, hsum, htotal]

end FPPCurvature
