/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Estimates
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Scale
import Mathlib.Tactic.Linarith
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Crossing
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.LayeredValue
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.API

/-! Bounds and ordering for approaching witness functions (pl:4706–4725). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem sep_ordered_cuts {L : ℕ} (hL : 0 < L) (o : Site) {r u : ℝ}
    (hr : 0 < r) (hmesh : (L : ℝ) / r ≤ 1 / 128) (hulo : -2 ≤ u) (huhi : u ≤ -1 / 2) :
    let τ (c : ℤ) := (((c - o.1 : ℤ) : ℝ) * (L : ℝ)) / r
    let a := scaledCut L r o u
    let s := scaledCut L r o (u + 1 / 8)
    let left := scaledCut L r o (-1 / 4)
    let right := scaledCut L r o (-1 / 8)
    a ≤ s ∧ s ≤ left ∧ right ≤ (o.1 : ℤ) ∧ s ≤ (o.1 : ℤ) ∧
      |τ a| ≤ 8 ∧ |τ s| ≤ 8 ∧ |τ o.1| ≤ 8 := by
  intro τ a s left right
  have hmono {p q : ℤ} (h : τ p ≤ τ q) : p ≤ q := by
    have hLpos : 0 < (L : ℝ) := by exact_mod_cast hL
    have hh := le_of_mul_le_mul_right ((div_le_div_iff_of_pos_right hr).mp h) hLpos
    have hh' : p - (o.1 : ℤ) ≤ q - o.1 := by exact_mod_cast hh
    omega
  have hzero : τ o.1 = 0 := by simp [τ]
  have ha := sep_scaledCut_bounds hL o hr u
  have hs := sep_scaledCut_bounds hL o hr (u + 1 / 8)
  have hleft := sep_scaledCut_bounds hL o hr (-1 / 4)
  have hright := sep_scaledCut_bounds hL o hr (-1 / 8)
  change u - (L : ℝ) / r < τ a ∧ τ a ≤ u at ha
  change u + 1 / 8 - (L : ℝ) / r < τ s ∧ τ s ≤ u + 1 / 8 at hs
  change -1 / 4 - (L : ℝ) / r < τ left ∧ τ left ≤ -1 / 4 at hleft
  change -1 / 8 - (L : ℝ) / r < τ right ∧ τ right ≤ -1 / 8 at hright
  refine ⟨hmono ?_, hmono ?_, hmono ?_, hmono ?_, abs_le.mpr ⟨?_, ?_⟩,
    abs_le.mpr ⟨?_, ?_⟩, ?_⟩
  · linarith only [ha.2, hs.1, hmesh]
  · linarith only [hs.2, hleft.1, huhi, hmesh]
  · rw [hzero]
    linarith only [hright.2]
  · rw [hzero]
    linarith only [hs.2, huhi]
  · linarith only [ha.1, hulo, hmesh]
  · linarith only [ha.2, huhi]
  · linarith only [hs.1, hulo, hmesh]
  · linarith only [hs.2, huhi]
  · rw [hzero, abs_zero]
    norm_num

private theorem sep_cut_sharing_interval {L : ℕ} (hL : 0 < L) (d : ℕ) (o : Site)
    {r : ℝ} (hr : 0 < r) (hmesh : (L : ℝ) / r ≤ 1 / 128) :
    let x := siteVertex L d o
    let left := scaledCut L r o (-1 / 4)
    let right := scaledCut L r o (-1 / 8)
    (x.1 : ℝ) - 4 * r ≤ ((left * (L : ℤ) : ℤ) : ℝ) ∧
      ((right * (L : ℤ) : ℤ) : ℝ) ≤ (x.1 : ℝ) + 4 * r ∧
      (1 / 16 : ℝ) * r ≤ (((right - left) * (L : ℤ) : ℤ) : ℝ) := by
  intro x left right
  let τ (c : ℤ) := (((c - o.1 : ℤ) : ℝ) * (L : ℝ)) / r
  have hlτ := sep_scaledCut_bounds hL o hr (-1 / 4)
  have hrτ := sep_scaledCut_bounds hL o hr (-1 / 8)
  change -1 / 4 - (L : ℝ) / r < τ left ∧ τ left ≤ -1 / 4 at hlτ
  change -1 / 8 - (L : ℝ) / r < τ right ∧ τ right ≤ -1 / 8 at hrτ
  refine ⟨?_, ?_, ?_⟩
  · have hh := (lt_div_iff₀ hr).mp hlτ.1
    change ((-1 / 4 : ℝ) - L / r) * r < _ at hh
    rw [sub_mul, div_mul_cancel₀ _ hr.ne'] at hh
    have hLsmall := (div_le_iff₀ hr).mp hmesh
    simp only [x, siteVertex, cutSite, vtx, Int.cast_mul, Int.cast_sub, Int.cast_natCast, sub_mul]
      at hh ⊢
    nlinarith only [hh, hLsmall, hr]
  · have hh := (div_le_iff₀ hr).mp hrτ.2
    simp only [x, siteVertex, cutSite, vtx, Int.cast_mul, Int.cast_sub, Int.cast_natCast, sub_mul]
      at hh ⊢
    linarith only [hh, hr]
  · have hΔ : (1 / 16 : ℝ) ≤ τ right - τ left := by linarith only [hlτ.2, hrτ.1, hmesh]
    have hident : τ right - τ left = (((right - left) * (L : ℤ) : ℤ) : ℝ) / r := by
      simp only [τ, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
      ring
    rw [hident] at hΔ
    exact (le_div_iff₀ hr).mp hΔ

private theorem sep_small_displacement {C ξ : ℝ} (hC : 0 < C) (hξ : 0 < ξ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 128 ∧ η ≤ ξ / 8 ∧
      C * (3 * η) ^ (1 / 20 : ℝ) ≤ ξ / 8 := by
  obtain ⟨η₀, hη₀, hη₀le, hsmall₀⟩ := sep_small_power hC (show 0 < ξ / 8 by positivity)
  let η := min η₀ (ξ / 8)
  have hη : 0 < η := lt_min hη₀ (by positivity)
  refine ⟨η, hη, (min_le_left ..).trans hη₀le, min_le_right .., ?_⟩
  refine le_trans ?_ hsmall₀
  gcongr
  exact min_le_left ..

private theorem sep_pass_test_of_full_walk {L j : ℕ} (μ : PtNorm 1) (t ξ D r : ℝ)
    (pr : LayerProblem) (x : Vertex 1) (w : Config 1) (V : FullWalk L pr.m)
    (hV : V.y₀ ∈ pr.grp .A) (hr : 0 < r) (hW : 0 < scaleW μ r t)
    (hrad : r = ((2 ^ j : ℕ) : ℝ) * L)
    (hprice : pricedCost μ t L 0 pr.m (problemInitPrice μ t pr 0) (problemFinalPrice μ t pr 0) w
      V.walk = fullValue μ t L pr .A w V)
    (hmin : layeredValue μ t L 0 pr.m (problemInitPrice μ t pr 0) (problemFinalPrice μ t pr 0) w =
      levelMin μ t L pr .A w)
    (hcost : fullValue μ t L pr .A w V ≤ levelMin μ t L pr .A w + (ξ * scaleR μ r t : ℝ))
    (hheight : ∀ i ≤ V.walk.length, |scaledU x r (V.walk.getVert i)| ≤ 8 →
      |scaledY μ t x r (V.walk.getVert i)| ≤ D) :
    IsPassTestWalk μ t L 0 pr.m (problemInitPrice μ t pr 0) (problemFinalPrice μ t pr 0)
      ξ D 4 (2 ^ j) x w V.walk := by
  refine ⟨V.layered, ?_, ?_, ?_, ?_⟩
  · rw [hprice, sep_fullValue_coe _ _ _ _ _ _ hV]
    exact EReal.coe_ne_top _
  · rw [hprice, sep_fullValue_coe _ _ _ _ _ _ hV]
    exact EReal.coe_ne_bot _
  · rw [hprice, hmin, ← hrad]
    exact hcost
  · intro v hv htimev
    rw [← hrad] at htimev ⊢
    obtain ⟨i, hi, hilen⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    have htime' : |scaledU x r (V.walk.getVert i)| ≤ 8 := by
      rw [hi, scaledU, abs_div, abs_of_pos hr, div_le_iff₀ hr]
      norm_num at htimev
      simpa only [Int.cast_sub] using htimev
    have hbnd := hheight _ hilen htime'
    rw [hi, scaledY, abs_div, abs_of_pos hW, div_le_iff₀ hW] at hbnd
    exact hbnd

private theorem sep_no_shared_edge_before_center {L m : ℕ} (π : Cls → FullWalk L m)
    (V : FullWalk L m) {center left right : ℤ}
    (hEarlier : ∀ a ∈ (π .A).walk.darts, ∀ b ∈ (π .B).walk.darts, a.edge = b.edge →
      center ≤ layerOf L ⟨a.edge, a.edge_mem⟩)
    (hSuffix : ∀ d ∈ V.walk.darts, left ≤ layerOf L ⟨d.edge, d.edge_mem⟩ →
      d ∈ (π .B).walk.darts)
    (hBefore : right ≤ center) (e : Edge 1)
    (heA : e.1 ∈ (π .A).walk.darts.map (fun d => d.edge))
    (heV : e.1 ∈ V.walk.darts.map (fun d => d.edge))
    (hel : left ≤ layerOf L e) (her : layerOf L e < right) : False := by
  obtain ⟨dA, hdA, heA'⟩ := List.mem_map.mp heA
  obtain ⟨dV, hdV, heV'⟩ := List.mem_map.mp heV
  have heV'' : (⟨dV.edge, dV.edge_mem⟩ : Edge 1) = e := Subtype.ext heV'
  have heA'' : (⟨dA.edge, dA.edge_mem⟩ : Edge 1) = e := Subtype.ext heA'
  have hBd := hSuffix dV hdV (heV'' ▸ hel)
  have heq : dA.edge = dV.edge := heA'.trans heV'.symm
  exact (not_lt_of_ge (hEarlier dA hdA dV hBd heq)) ((heA'' ▸ her).trans_le hBefore)

/-- The witness estimates for one original sample. -/
theorem witness_sep_of_useful_of_inputs
    (h_compact_and_short_of_shellZ_le : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ → ∀ B : ℝ, 2 ≤ B → ∃ CB : ℝ, 0 < CB ∧ ∃ k₀ : ℕ,
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ r : ℝ, ((k : ℝ) ^ 19) ≤ r →
      r ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) / (2 * B) → ∀ (i₀ y₀ : ℤ) (ω : Config 1) (Z : ℝ),
        0 ≤ Z →
      shellZ μ t (y₀ - t * (i₀ * (k ^ 19))) ((k ^ 19)) ((4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ))) c₁
        uStar ε Cε lam i₀ r ω ≤
        ENNReal.ofReal Z →
      let o := cutSite ((k ^ 19)) i₀ y₀
      let Cst := CB * (1 + Z) ^ CB
      let InSq := fun x : Vertex 1 => |scaledU o r x| ≤ B ∧ |scaledY μ t o r x| ≤ B
      -- (1) minimum costs between cuts, and their continuity in the transverse endpoints
      (∀ i j y w : ℤ, InSq (cutSite ((k ^ 19)) i y) → InSq (cutSite ((k ^ 19)) j w) →
        1 / B ≤ ((j - i) * (k ^ 19) : ℝ) / r →
          (∃ S : ℝ, cutReduced μ t ((k ^ 19)) ω i j y w = (S : EReal) ∧
            |S| ≤ Cst * scaleR μ r t) ∧
          (∀ y' w' : ℤ, InSq (cutSite ((k ^ 19)) i y') → InSq (cutSite ((k ^ 19)) j w') →
            ∀ v : ℝ, v ≤ 1 →
              |scaledY μ t o r (cutSite ((k ^ 19)) i y') - scaledY μ t o r (cutSite ((k ^ 19)) i
                y)| ≤ v →
              |scaledY μ t o r (cutSite ((k ^ 19)) j w') - scaledY μ t o r (cutSite ((k ^ 19)) j
                w)| ≤ v →
              ∀ S S' : ℝ, cutReduced μ t ((k ^ 19)) ω i j y w = (S : EReal) →
                cutReduced μ t ((k ^ 19)) ω i j y' w' = (S' : EReal) →
                |S' - S| ≤ Cst * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ) * scaleR μ r t)) ∧
      -- (2) walks of scaled cost at most `B`: heights, subwalk costs, motion
      (∀ (a b : ℤ) (x y : Vertex 1) (π : (latticeGraph 1).Walk x y), IsLayeredWalk ((k ^ 19)) a b π
        →
        InSq x → InSq y → reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ B * scaleR μ r t →
          (∀ v ∈ π.support, |scaledY μ t o r v| ≤ Cst) ∧
          (∀ i j : ℕ, i ≤ j → j ≤ π.length →
            |segmentReduced μ t ω π i j| ≤ Cst * scaleR μ r t) ∧
          (∀ i j : ℕ, i ≤ π.length → j ≤ π.length → ∀ v : ℝ, v ≤ 1 →
            |scaledU o r (π.getVert j) - scaledU o r (π.getVert i)| ≤ v →
              |scaledY μ t o r (π.getVert j) - scaledY μ t o r (π.getVert i)| ≤
                Cst * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ))) ∧
      -- (l:short) lower bounds on walks between sites of the square
      (∀ (a b : ℤ) (x y : Vertex 1) (π : (latticeGraph 1).Walk x y), IsLayeredWalk ((k ^ 19)) a b π
        →
        InSq x → InSq y →
          -(Cst * scaleR μ r t) ≤ reducedCost μ t (deriv (slopeCost μ) t) ω π ∧
          ∀ v : ℝ, v ≤ 1 → |scaledU o r y - scaledU o r x| ≤ v →
            -(Cst * (v + (k ^ 19) / r) ^ (1 / 20 : ℝ) * scaleR μ r t) ≤
              reducedCost μ t (deriv (slopeCost μ) t) ω π))
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (h_kernelPrice_eq_tangentLine : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (t : ℝ) (_ht : |t| ≤ 5 / 4) (z : Vertex 1),
    kernelPrice μ t z = tangentLine μ t (deriv (slopeCost μ) t) z)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∀ c₁ uStar : ℝ, 0 < c₁ → 0 < uStar → uStar ≤ 1 / 4 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ Cε : ℝ, 0 < Cε → ∃ lam₀ : ℝ, 0 < lam₀ ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
    ∀ h₀ : ℝ, 0 < h₀ → h₀ < 1 / 10000 → ∀ Cpl Bpl : ℝ, 0 < Cpl → 0 < Bpl →
    ∀ Z : ℝ, 1 ≤ Z → ∀ D₁ : ℝ, 1 ≤ D₁ →
    ∀ D₀ ξ : ℝ, D₁ ≤ D₀ → 0 < ξ → ξ ≤ 1 →
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 1 → ∀ r ∈ markRadii h₀ k,
    ∀ pr : LayerProblem, respLayers (h₀ / 100) k ≤ pr.m → pr.m < 2 * respLayers (h₀ / 100) k →
    ∀ o ∈ siteSet h₀ (k ^ 20) (k ^ 19) (respShift μ k t) pr.m,
    ∀ (ξ' b : ℝ) (ω : RSample) (π : Cls → FullWalk (k ^ 19) pr.m),
      (∀ y ∈ pr.grp .A, ∀ y' ∈ pr.grp .B, y < y') →
      SampleInput μ t k pr c₁ uStar ε Cε lam Z Cpl Bpl D₁ D₀ ξ ξ' b r o ω →
      IsApproachWitness μ t (k ^ 19) (respShift μ k t) pr o
        (Cpl * Real.log ((k : ℝ) ^ 20) ^ Bpl * scaleR μ (k ^ 19 : ℕ) t)
        (Cpl * Real.log ((k : ℝ) ^ 20) ^ Bpl * scaleW μ (k ^ 19 : ℕ) t) ω π →
      ∀ u : ℝ, (u = -2 ∨ u = -1 / 2) →
        δ₁ ≤ witY μ t (k ^ 19) (respShift μ k t) pr o r π .B (scaledCut (k ^ 19) r o u) -
          witY μ t (k ^ 19) (respShift μ k t) pr o r π .A (scaledCut (k ^ 19) r o u) := by
  obtain ⟨g, hg, hgrowth⟩ := h_scaleR_growth F hU P hP μ hμ 1 le_rfl
  intro c₁ uStar hc₁ huStar hu
  obtain ⟨ε₀, hε₀, hε⟩ := h_compact_and_short_of_shellZ_le F hU P hP μ hμ c₁ uStar hc₁ huStar hu
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hεp hεlt Cε hCε
  obtain ⟨lam₀, hlam₀, hlam⟩ := hε ε hεp hεlt Cε hCε
  refine ⟨lam₀, hlam₀, ?_⟩
  intro lam hlamp hlamle h₀ hh₀ hh₀' Cpl Bpl hCpl _hBpl Z hZ D₁ hD₁ D₀ ξ hD₀ hξ hξle
  let B := max 16 D₁
  have hB : 16 ≤ B := le_max_left ..
  obtain ⟨CB, hCB, kC, hcompact⟩ := hlam lam hlamp hlamle B (by linarith)
  let C := CB * (1 + Z) ^ CB
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨η, hη, hηle, hηξ, hsmall⟩ := sep_small_displacement hC hξ
  refine ⟨η, hη, ?_⟩
  have herr := sep_mark_polylog μ h₀ Cpl Bpl η g hh₀ hh₀' hCpl hη hg
    (fun t ht l s hl hls => ⟨(hgrowth t ht l s hl hls).1, (hgrowth t ht l s hl hls).2.2⟩)
  have he : ∀ᶠ k : ℕ in atTop, kC ≤ k ∧
      (2 ≤ k ∧ ∀ r ∈ markRadii h₀ k, ((k : ℝ) ^ 19) ≤ r ∧
        ((k : ℝ) ^ 19) / r ≤ η ∧
        r ≤ (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) / (2 * B) ∧
        ∀ (m d : ℕ) (o : Site), o ∈ siteSet h₀ (k ^ 20) (k ^ 19) d m →
          8 * r ≤ (o.1 : ℝ) * ((k : ℝ) ^ 19) ∧
          (o.1 : ℝ) * ((k : ℝ) ^ 19) + 8 * r ≤ (m : ℝ) * ((k : ℝ) ^ 19)) ∧ _ :=
    (eventually_ge_atTop kC).and ((sep_mark_window h₀ B η hh₀ hh₀' (by linarith) hη).and herr)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp he
  refine ⟨k₀, ?_⟩
  intro k hk t ht r hr pr _hm _hm' o ho ξ' b ω π horder hInput hπ u hu
  obtain ⟨hkc, ⟨hk₂, hmarks⟩, herr⟩ := hk₀ k hk
  let L := k ^ 19
  let d := respShift μ k t
  let Q := scaleR μ r t
  let w := primaryField ω
  let x := siteVertex L d o
  let a := scaledCut L r o u
  let s := scaledCut L r o (u + 1 / 8)
  let left := scaledCut L r o (-1 / 4)
  let right := scaledCut L r o (-1 / 8)
  have hL : 0 < L := pow_pos (by omega : 0 < k) _
  have hL' : 1 ≤ L := hL
  have hLr' : ((L : ℕ) : ℝ) = (k : ℝ) ^ 19 := by simp [L]
  obtain ⟨hLr, hratio, hrN, hmargin⟩ := hmarks r hr
  rw [← hLr'] at hLr hratio
  obtain ⟨ha, hb⟩ := hmargin pr.m d o ho
  rw [← hLr'] at ha hb
  obtain ⟨hQ, hW, hεQ, hεW⟩ := herr t ht r hr
  have hrp : 0 < (r : ℝ) := (by exact_mod_cast hL : (0 : ℝ) < L).trans_le hLr
  have ht' : |t| ≤ 5 / 4 := ht.trans (by norm_num)
  have htangent : ∀ v, kernelPrice μ t v = tangentLine μ t (deriv (slopeCost μ) t) v :=
    h_kernelPrice_eq_tangentLine F hU P hP μ hμ t ht'
  obtain ⟨hShell, hfinite, _, _, _, hCenter, _, ⟨j, hj, hshare, _⟩⟩ := hInput
  have hshell := sep_shellZ_le hL hrp μ t _ c₁ uStar ε Cε lam Z o ω hShell
  have hcut := (hcompact k hkc t ht' r (hLr' ▸ hLr) hrN o.1 (o.2 * d) w
    Z (by linarith) (by simpa only [Int.cast_natCast, ← hLr'] using hshell)).1
  let τ (c : ℤ) := (((c - o.1 : ℤ) : ℝ) * (L : ℝ)) / (r : ℝ)
  let y (K : Cls) (c : ℤ) := walkCutHeight L c (π K).walk
  have htime (c z : ℤ) : scaledU x r (cutSite L c z) = τ c := sep_scaledU_cutSite o r c z
  have hmesh := hratio.trans hηle
  have haτ := sep_scaledCut_bounds hL o hrp u
  have hsτ := sep_scaledCut_bounds hL o hrp (u + 1 / 8)
  have hua : -2 ≤ u := by rcases hu with rfl | rfl <;> norm_num
  have hub : u ≤ -1 / 2 := by rcases hu with rfl | rfl <;> norm_num
  obtain ⟨has, hsl, hro, hso, ha8, hs8, ho8⟩ := sep_ordered_cuts hL o hrp hmesh hua hub
  have hal : a ≤ left := has.trans hsl
  have hin (c : ℤ) (h : |τ c| ≤ 8) := sep_cut_in_problem hL o hrp ha hb h
  have hain := hin a ha8
  have hsin := hin s hs8
  have hom : o.1 ≤ pr.m := by exact_mod_cast (hin o.1 ho8).2
  have hpoint (K : Cls) (c : ℤ) (h : |τ c| ≤ 8) :
      cutPoint L c (π K).walk = cutSite L c (y K c) :=
    sep_cutPoint_eq hL' (π K) (hin c h).1 (hin c h).2
  have hslack (K : Cls) :
      fullValue μ t L pr K w (π K) ≤ levelMin μ t L pr K w + ((η * Q : ℝ) : EReal) :=
    (hπ.1 K).1.trans (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr hεQ))
  have hstart (K : Cls) : (π K).y₀ ∈ pr.grp K :=
    sep_start_mem_of_slack μ t pr K w (π K) _ (hfinite K).2.2 (hslack K)
  have hreal (K : Cls) (V : FullWalk L pr.m) (hV : V.y₀ ∈ pr.grp K) :=
    sep_real_slack hL' μ t pr K w V hV (hfinite K).2.1 (hfinite K).2.2
  have hnear (K : Cls) := (hreal K (π K) (hstart K)).2 _ |>.mp (hslack K)
  have hcentralHeight (K : Cls) : |scaledY μ t x r (cutPoint L o.1 (π K).walk)| ≤ η :=
    sep_center_height μ t o hW ((hπ.1 K).2.trans hεW)
  have hηone : η ≤ 1 := hηle.trans (by norm_num)
  have hctr (K : Cls) := sep_center_visit hL' hrp μ t pr o ω D₁ hom K (π K) hCenter
    ((hslack K).trans (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr
      (mul_le_of_le_one_left hQ.le hηone))))
    ((hcentralHeight K).trans hηone)
  have hh (K : Cls) (c : ℤ) (h : |τ c| ≤ 8) :
      |scaledY μ t x r (cutPoint L c (π K).walk)| ≤ D₁ := by
    apply (hctr K).1 _ (sep_cutIndex_le_length _ _)
    change |scaledU x r (cutPoint L c (π K).walk)| ≤ 8
    rwa [hpoint K c h, htime]
  have hbox (K : Cls) (c : ℤ) (h : |τ c| ≤ 8) :
      |scaledU x r (cutSite L c (y K c))| ≤ B ∧
        |scaledY μ t x r (cutSite L c (y K c))| ≤ B :=
    ⟨(htime c _ ▸ h).trans (by linarith), (hpoint K c h ▸ hh K c h).trans (le_max_right ..)⟩
  have hrad : (r : ℝ) = ((2 ^ j : ℕ) : ℝ) * L := by
    conv_lhs => rw [hj, Nat.cast_mul]
  have hpval (V : FullWalk L pr.m) :
      pricedCost μ t L 0 pr.m (problemInitPrice μ t pr 0) (problemFinalPrice μ t pr 0) w V.walk =
        fullValue μ t L pr .A w V :=
    pricedCost_eq_fullValue_of_inputs h_kernelPrice_eq_tangentLine F hU P hP μ hμ t ht' L pr 0 w V
  have hlval :
      layeredValue μ t L 0 pr.m (problemInitPrice μ t pr 0) (problemFinalPrice μ t pr 0) w =
        levelMin μ t L pr .A w :=
    layeredValue_eq_levelMin_of_inputs h_kernelPrice_eq_tangentLine F hU P hP μ hμ t ht'
      L hL' pr 0 ⟨_, hstart .A⟩ w
  have htest (V : FullWalk L pr.m) (hV : V.y₀ ∈ pr.grp .A)
      (hVcost : fullValue μ t L pr .A w V ≤ levelMin μ t L pr .A w + ((ξ * Q : ℝ) : EReal))
      (hVheight : |scaledY μ t x r (cutPoint L o.1 V.walk)| ≤ 1) :
      IsPassTestWalk μ t L 0 pr.m (problemInitPrice μ t pr 0) (problemFinalPrice μ t pr 0)
        ξ D₀ 4 (2 ^ j) x w V.walk := by
    refine sep_pass_test_of_full_walk μ t ξ D₀ r pr x w V hV hrp hW hrad (hpval V) hlval hVcost ?_
    have hVcost' := hVcost.trans (add_le_add le_rfl
      (EReal.coe_le_coe_iff.mpr (mul_le_of_le_one_left hQ.le hξle)))
    have hCV := (sep_center_visit hL' hrp μ t pr o ω D₁ hom .A V hCenter hVcost' hVheight).1
    exact fun i hi htime => (hCV i hi htime).trans hD₀
  have hfail (V : FullWalk L pr.m) (hV : V.y₀ = (π .A).y₀)
      (hVcost : fullValue μ t L pr .A w V ≤ levelMin μ t L pr .A w + ((ξ * Q : ℝ) : EReal))
      (hVpoint : cutPoint L o.1 V.walk = cutPoint L o.1 (π .B).walk)
      (hVedge : ∀ d ∈ V.walk.darts, left ≤ layerOf L ⟨d.edge, d.edge_mem⟩ → d ∈ (π .B).walk.darts) :
      False := by
    have hf : IsPassTestWalk μ t L 0 pr.m (problemInitPrice μ t pr 0) (problemFinalPrice μ t pr 0)
        ξ D₀ 4 (2 ^ j) x w (π .A).walk :=
      htest (π .A) (hstart .A) ((hslack .A).trans (add_le_add le_rfl (EReal.coe_le_coe_iff.mpr
        (mul_le_mul_of_nonneg_right (by linarith only [hηξ, hξ]) hQ.le))))
        ((hcentralHeight .A).trans hηone)
    have hg' := htest V (hV ▸ hstart .A) hVcost
      (by rw [hVpoint]; exact (hcentralHeight .B).trans hηone)
    obtain ⟨hleft, hright, hwidth⟩ := sep_cut_sharing_interval hL d o hrp hmesh
    obtain ⟨e, heA, heV, hel, her⟩ := hshare 0 _ _ _ _ _ _ hf hg' left right
      (by rwa [← hrad]) (by rwa [← hrad]) (by rwa [← hrad])
    exact sep_no_shared_edge_before_center π V hπ.2 hVedge hro e heA heV hel her
  by_contra! hgap
  change witY μ t L d pr o r π .B a - witY μ t L d pr o r π .A a < η at hgap
  by_cases hrev : y .B a ≤ y .A a
  · obtain ⟨A', B', hA', hB', hpoint', hedge', hsum⟩ :=
      sep_exchange_of_reversed_order hL' μ t pr w (π .A) (π .B) hain.1 hain.2
        (horder _ (hstart .A) _ (hstart .B)) hrev
    have hA := hreal .A A' (hA' ▸ hstart .A)
    have hB := (hreal .B B' (hB' ▸ hstart .B)).1
    have hε := mul_le_mul_of_nonneg_right hηξ hQ.le
    have hcost := (hA.2 (ξ * Q)).mpr (by
      nlinarith only [hsum, hB, hnear .A, hnear .B, hε, mul_nonneg hξ.le hQ.le])
    exact hfail A' hA' hcost (hpoint' _ (has.trans hso))
      (fun d hd hl => hedge' d hd (hal.trans hl))
  · have hpos : 0 ≤ witY μ t L d pr o r π .B a - witY μ t L d pr o r π .A a := by
      rw [witY, witY, hpoint .B _ ha8, hpoint .A _ ha8]
      apply sub_nonneg.mpr
      unfold scaledY
      apply div_le_div_of_nonneg_right _ hW.le
      simp only [lineOffset, cutSite, vtx, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub]
      have hyy : ((y .A a : ℤ) : ℝ) ≤ (y .B a : ℤ) := by exact_mod_cast (lt_of_not_ge hrev).le
      linarith only [hyy]
    have hdist (K K' : Cls) : |scaledY μ t x r (cutSite L a (y K a)) -
        scaledY μ t x r (cutSite L a (y K' a))| ≤ η := by
      rw [← hpoint K _ ha8, ← hpoint K' _ ha8]
      cases K <;> cases K'
      · rw [sub_self, abs_zero]; exact hη.le
      · rw [abs_sub_comm]; exact (abs_of_nonneg hpos).trans_le hgap.le
      · exact (abs_of_nonneg hpos).trans_le hgap.le
      · rw [sub_self, abs_zero]; exact hη.le
    have htspan : 1 / B ≤ ((s : ℝ) - (a : ℝ)) * (k : ℝ) ^ 19 / r := by
      have he : τ s - τ a = ((s : ℝ) - (a : ℝ)) * (k : ℝ) ^ 19 / r := by
        simp only [τ, Int.cast_sub, Int.cast_natCast, hLr']
        ring
      rw [← he]
      exact (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 16) hB).trans
        (by linarith only [hsτ.1, haτ.2, hratio, hηle])
    have hex (K K' : Cls) :
        ∃ V : FullWalk L pr.m, V.y₀ = (π K).y₀ ∧
          (∀ c : ℤ, s ≤ c → cutPoint L c V.walk = cutPoint L c (π K').walk) ∧
          (∀ d ∈ V.walk.darts, s ≤ layerOf L ⟨d.edge, d.edge_mem⟩ → d ∈ (π K').walk.darts) ∧
          sepRealValue μ t pr K w V ≤ sepRealValue μ t pr K w (π K) +
            witSuffix μ t L pr w (π K') a - witSuffix μ t L pr w (π K) a +
            ((ξ / 8) * Q + (ξ / 8) * Q) := by
      have hbase := hcut a s (y K' a) (y K' s) (hbox K' _ ha8) (hbox K' _ hs8) htspan
      obtain ⟨S, hS, _⟩ := hbase.1
      obtain ⟨S', hS', _⟩ :=
        (hcut a s (y K a) (y K' s) (hbox K _ ha8) (hbox K' _ hs8) htspan).1
      have hdiff := hbase.2 (y K a) (y K' s) (hbox K _ ha8) (hbox K' _ hs8)
        η hηone (hdist K K') (by rw [sub_self, abs_zero]; exact hη.le) S S' hS hS'
      have hE : C * (η + (L : ℝ) / r) ^ (1 / 20 : ℝ) ≤ ξ / 8 := calc
        _ ≤ C * (3 * η) ^ (1 / 20 : ℝ) := by
          gcongr
          linarith only [hη, hratio]
        _ ≤ _ := hsmall
      rw [hLr'] at hE
      have hchange : S' - S ≤ ξ / 8 * Q :=
        (le_abs_self _).trans (hdiff.trans (mul_le_mul_of_nonneg_right hE hQ.le))
      exact sep_exchange_cut hL' μ t pr K w (π K) (π K') hain.1 has hsin.2 htangent
        (by positivity) hS hS' hchange
    obtain ⟨A', hA', hpoint', hedge', hcostA⟩ := hex .A .B
    obtain ⟨B', hB', _, _, hcostB⟩ := hex .B .A
    have hA := hreal .A A' (hA' ▸ hstart .A)
    have hB := (hreal .B B' (hB' ▸ hstart .B)).1
    have hε := mul_le_mul_of_nonneg_right hηξ hQ.le
    have hcost := (hA.2 (ξ * Q)).mpr (by
      nlinarith only [hcostA, hcostB, hB, hnear .A, hnear .B, hε, mul_nonneg hξ.le hQ.le])
    exact hfail A' hA' hcost (hpoint' _ hso) (fun d hd hl => hedge' d hd (hsl.trans hl))

end FPPCurvature
