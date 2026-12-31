/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.ScPen.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import LeanPool.FPPFluctuations.Lattice.ScTrim.Tail
import LeanPool.FPPFluctuations.Lattice.ScTrim.Walk
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPFluctuations.Lattice.ThmD
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! Removing excursions at the two faces in the penalized strip comparison
from scales.tex, lines 410–424. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory Set
open scoped NNReal ENNReal

private theorem sc_trim_physical_offer_le (φ : ℝ → ℝ)
    (Q w p d z M : ℝ) (hφ : ∀ s, DifferentiableAt ℝ φ s)
    (hderiv : ∀ s, |p + Q / w * deriv φ s| ≤ M) (x y : ℝ) :
    p * y + Q * φ ((y - d) / w - z) - (p * x + Q * φ ((x - d) / w - z)) ≤
      M * |y - x| := by
  let g (s : ℝ) := (s - d) / w - z
  let f (s : ℝ) := p * s + Q * φ (g s)
  have hg (s : ℝ) : HasDerivAt g (1 / w) s :=
    (((hasDerivAt_id' s).sub_const d).div_const w).sub_const z
  have hf (s : ℝ) : HasDerivAt f (p + Q / w * deriv φ (g s)) s := by
    have h := ((hasDerivAt_id' s).const_mul p).add
      ((HasDerivAt.comp s (hφ (g s)).hasDerivAt (hg s)).const_mul Q)
    convert h using 1 <;> first | rfl | ring
  have hnorm (s : ℝ) (_ : s ∈ (univ : Set ℝ)) : ‖deriv f s‖ ≤ M := by
    rw [Real.norm_eq_abs, (hf s).deriv]
    exact hderiv (g s)
  exact (le_abs_self (f y - f x)).trans (by
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
      (fun s _ => (hf s).differentiableAt) hnorm convex_univ (mem_univ x) (mem_univ y))

private theorem sc_trim_column_vertex (o x : Vertex 1) (k : ℤ)
    (hx : x.1 = o.1 + k) :
    o + vtx k ((x - o).2 0) = x := by
  apply Prod.ext hx.symm
  funext l
  have hl : l = 0 := Subsingleton.elim _ _
  subst l
  change o.2 0 + (x.2 0 - o.2 0) = x.2 0
  omega

private theorem sc_trim_vertex_sub (o : Vertex 1) (N i j : ℤ) :
    o + vtx N j - (o + vtx 0 i) = vtx N (j - i) := by
  rw [add_sub_add_left_eq_sub]
  exact Prod.ext (sub_zero N) rfl

private theorem sc_trim_linear_vtx (μ : PtNorm 1) (t b : ℝ) (N i j : ℤ) :
    scLinear μ t b (vtx N (j - i)) =
      (N : ℝ) * slopeCost μ t - b * (t * N) + b * (j : ℝ) - b * (i : ℝ) := by
  change (N : ℝ) * slopeCost μ t + b * (((j - i : ℤ) : ℝ) - t * N) = _
  rw [Int.cast_sub]
  ring

private theorem sc_trim_penalized_le (c : ScStripFrame) (μ : PtNorm 1)
    (o : Vertex 1) (N : ℕ) (φ : Fin 2 → ℝ → ℝ) (ω : Config 1)
    (z : EuclideanSpace ℝ (Fin 2)) {i j i' j' : ℤ}
    (p : (latticeGraph 1).Walk (o + vtx 0 i) (o + vtx N j))
    (l : (latticeGraph 1).Walk (o + vtx 0 i) (o + vtx 0 i'))
    (m : (latticeGraph 1).Walk (o + vtx 0 i') (o + vtx N j'))
    (r : (latticeGraph 1).Walk (o + vtx N j') (o + vtx N j))
    (hm : IsStripWalk o.1 (o.1 + (N : ℤ)) m)
    (hcost : walkCost ω p = walkCost ω l + walkCost ω m + walkCost ω r)
    (hφ : ∀ i s, DifferentiableAt ℝ (φ i) s)
    (κ E : ℝ)
    (hderiv : ∀ i s, |(if i = 0 then c.secant μ else -c.secant μ) +
          c.Q / c.width μ * deriv (φ i) s| ≤ μ.val (pt2 0 1) - κ)
    (hlower : (μ.val (pt2 0 1) - κ) * |(i' : ℝ) - i| - E ≤ (walkCost ω l : ℝ))
    (hrlower : (μ.val (pt2 0 1) - κ) * |(j : ℝ) - j'| - E ≤ (walkCost ω r : ℝ)) :
    c.penalized μ o N φ ω z ≤
      ((c.reduced μ (o + vtx 0 i) (o + vtx N j) (walkCost ω p : ℝ) +
        φ 0 (c.startHeight μ i - z 0) + φ 1 (c.endHeight μ N j - z 1) + 2 * E / c.Q : ℝ) :
        EReal) := by
  let T := stripTime o.1 (o.1 + (N : ℤ)) ω (o + vtx 0 i') (o + vtx N j')
  have hT : T ≤ (walkCost ω m : ℝ≥0∞) := stripTime_le_walkCost _ _ ω m hm
  have hTf := ne_top_of_le_ne_top ENNReal.coe_ne_top hT
  have hTreal : T.toReal ≤ (walkCost ω m : ℝ) := ENNReal.toReal_mono ENNReal.coe_ne_top hT
  have hTc : (T.toReal : EReal) = (T : EReal) := by
    rw [← EReal.toReal_coe_ennreal]
    exact EReal.coe_toReal (EReal.coe_ennreal_eq_top_iff.not.mpr hTf) (EReal.coe_ennreal_ne_bot _)
  have hleft := sc_trim_physical_offer_le (φ 0) c.Q (c.width μ) (c.secant μ) 0 (z 0)
    (μ.val (pt2 0 1) - κ) (hφ 0) (by simpa only [ite_true] using hderiv 0) i i'
  have hone : (1 : Fin 2) ≠ 0 := by decide
  have hright := sc_trim_physical_offer_le (φ 1) c.Q (c.width μ) (-c.secant μ) (c.t * N) (z 1)
    (μ.val (pt2 0 1) - κ) (hφ 1) (by simpa only [ite_eq_right hone] using hderiv 1) j j'
  have hright' : (μ.val (pt2 0 1) - κ) * |(j' : ℝ) - j| - E ≤ (walkCost ω r : ℝ) := by
    rwa [abs_sub_comm (j' : ℝ) j]
  have hl : c.secant μ * (i' : ℝ) + c.Q * φ 0 (c.startHeight μ i' - z 0) -
      (c.secant μ * (i : ℝ) + c.Q * φ 0 (c.startHeight μ i - z 0)) ≤
      (walkCost ω l : ℝ) + E := by
    simpa only [sub_zero, ScStripFrame.startHeight] using
      hleft.trans (sub_le_iff_le_add.mp hlower)
  have hr : -c.secant μ * (j' : ℝ) + c.Q * φ 1 (c.endHeight μ N j' - z 1) -
      (-c.secant μ * (j : ℝ) + c.Q * φ 1 (c.endHeight μ N j - z 1)) ≤
      (walkCost ω r : ℝ) + E :=
    hright.trans (sub_le_iff_le_add.mp hright')
  have hp : (walkCost ω p : ℝ) = (walkCost ω l : ℝ) + (walkCost ω m : ℝ) +
      (walkCost ω r : ℝ) := by rw [hcost, NNReal.coe_add, NNReal.coe_add]
  refine (iInf₂_le i' j').trans ?_
  unfold ScStripFrame.penaltyPair ScStripFrame.stripKernel
  rw [← show (T : EReal) = _ from rfl, ← hTc, ← EReal.coe_sub, ← EReal.coe_mul,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  unfold ScStripFrame.reduced
  rw [sc_trim_vertex_sub, mul_one_div]
  apply le_of_mul_le_mul_left _ c.hQ
  simp only [mul_add, mul_div_cancel₀ _ c.hQ.ne', sc_trim_linear_vtx]
  rw [hp]
  linear_combination hl + hr + hTreal

/-- The probability of failure of the uniform trimming inequality in a polynomial box. -/
theorem sc_measure_trim_bad_le_of_atom_lt_half
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (κ : ℝ) (hκ : 0 < κ) (D : ℕ) (_hD : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ScStripFrame, ∀ (o : Vertex 1) (N : ℕ), 2 ≤ N →
      ∀ (φ : Fin 2 → ℝ → ℝ), (∀ i s, DifferentiableAt ℝ (φ i) s) →
        (∀ i s, |(if i = 0 then c.secant μ else -c.secant μ) +
          c.Q / c.width μ * deriv (φ i) s| ≤ μ.val (pt2 0 1) - κ) →
      P {ω | ∃ (i j : ℤ) (γ : (latticeGraph 1).Walk (o + vtx 0 i) (o + vtx N j)),
          (∀ q ∈ γ.support, |((q - o).1 : ℝ)| ≤ (2 + (c.n : ℝ)) ^ D ∧
            |((q - o).2 0 : ℝ)| ≤ (2 + (c.n : ℝ)) ^ D) ∧
          ∃ z : EuclideanSpace ℝ (Fin 2),
            ( (c.reduced μ (o + vtx 0 i) (o + vtx N j) (walkCost ω γ : ℝ) +
                φ 0 (c.startHeight μ i - z 0) + φ 1 (c.endHeight μ N j - z 1) +
                C * Real.log (2 + c.n) ^ 2 / c.Q : ℝ) : EReal) <
              c.penalized μ o N φ ω z} ≤ ENNReal.ofReal ((2 + c.n)⁻¹) := by
  have hW := (⟨hexp, hzero⟩ : AssumptionW 1 F)
  obtain ⟨K, hK, htail⟩ := sc_trim_measure_face_failure_le F hW P hP μ hμ κ hκ D
  refine ⟨2 * K, by positivity, fun c o N hN φ hφ hderiv =>
    (measure_mono ?_).trans (htail c.n c.hn o N)⟩
  rintro ω ⟨i, j, γ, hbox, z, hbad⟩
  by_contra hb
  have hab : o.1 < o.1 + (N : ℤ) := by omega
  obtain ⟨x, y, l, m, r, hx, hy, hxmem, hymem, hm, hc⟩ :=
    sc_trim_walk_split hab (add_zero o.1) rfl γ ω
  let i' := (x - o).2 0
  let j' := (y - o).2 0
  have hxi : o + vtx 0 i' = x := sc_trim_column_vertex o x 0 (hx.trans (add_zero _).symm)
  have hyj : o + vtx N j' = y := sc_trim_column_vertex o y N hy
  have hb₀ (k : ℤ) (hk : k = 0 ∨ k = (N : ℤ)) (u v : ℤ)
      (hu : |(u : ℝ)| ≤ (2 + (c.n : ℝ)) ^ D) (hv : |(v : ℝ)| ≤ (2 + (c.n : ℝ)) ^ D) :
      (μ.val (pt2 0 1) - κ) * |(v : ℝ) - u| - K * Real.log (2 + c.n) ^ 2 ≤
        (passageTime ω (o + vtx k u) (o + vtx k v) : ℝ) :=
    le_of_not_gt fun h => hb ⟨k, u, v, hk, hu, hv, h⟩
  have hcoord (k u : ℤ) : (o + vtx k u - o).2 0 = u := by
    rw [add_comm o (vtx k u), add_sub_cancel_right]
    rfl
  have hi := (hbox _ γ.start_mem_support).2
  have hj := (hbox _ γ.end_mem_support).2
  rw [hcoord] at hi hj
  have hil := hb₀ 0 (Or.inl rfl) i i' hi (hbox x hxmem).2
  have hjr := hb₀ N (Or.inr rfl) j' j (hbox y hymem).2 hj
  -- Express the certified cut vertices in the strip kernel's endpoint coordinates.
  generalize he₁ : i' = u at hxi hil
  generalize he₂ : j' = v at hyj hjr
  subst x
  subst y
  have hleft := hil.trans (NNReal.coe_le_coe.mpr (passageTime_le_walkCost ω l))
  have hright := hjr.trans (NNReal.coe_le_coe.mpr (passageTime_le_walkCost ω r))
  have hgood := sc_trim_penalized_le c μ o N φ ω z γ l m r hm hc hφ κ
    (K * Real.log (2 + c.n) ^ 2) hderiv hleft hright
  rw [← mul_assoc] at hgood
  exact hbad.not_ge hgood

end FPPLattice
