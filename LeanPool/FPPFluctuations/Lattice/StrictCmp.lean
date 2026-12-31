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
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Space.Point
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPFluctuations.Lattice.Defs
public import LeanPool.FPPFluctuations.Lattice.Classical.Bump
import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
import LeanPool.FPPFluctuations.Lattice.StrictCmp.Geodesic
import LeanPool.FPPFluctuations.Lattice.StrictCmp.Passage
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Algebra.Order.Archimedean
import LeanPool.FPPFluctuations.Lattice.StrictCmp.Gap

/-!
# Strict comparison and the uniform gap in the D regime

The high-edge estimate applies to every long simple path at the chosen threshold.
This controls the increase of passage times and also raises the lower cost per step
above the essential infimum. The estimates on lattice rays extend to real directions
by positive homogeneity and continuity.
-/

public section

open MeasureTheory CurvatureVariance CurvatureVariance.Infra.FPP Set
open scoped NNReal ENNReal

namespace FPPLattice

private theorem strictCmp_pt2_coords (p : Pt 1) : pt2 p.fst (p.snd 0) = p := by
  refine pt_ext ?_ ?_
  · rfl
  · ext j
    change p.snd 0 = p.snd j
    rw [Subsingleton.elim j 0]

private theorem strictCmp_point_coords (z : Vertex 1) : pt2 z.1 (z.2 0) = point z := by
  simpa only [point_fst, point_snd, transversePoint_apply] using strictCmp_pt2_coords (point z)

private theorem strictCmp_pt2_mul (t a b : ℝ) : pt2 (t * a) (t * b) = t • pt2 a b := by
  refine pt_ext ?_ ?_
  · rfl
  · ext j
    rfl

private theorem strictCmp_continuous_pt2 : Continuous (fun q : ℝ × ℝ => pt2 q.1 q.2) := by
  have h : Continuous (fun q : ℝ × ℝ => fun _ : Fin 1 => q.2) :=
    continuous_pi fun _ => continuous_snd
  have h' : Continuous (fun q : ℝ × ℝ => WithLp.toLp 2 (fun _ : Fin 1 => q.2)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp h
  exact (WithLp.prod_continuous_toLp 2 ℝ (EuclideanSpace ℝ (Fin 1))).comp
    (continuous_fst.prodMk h')

private theorem strictCmp_continuous_norm (μ : PtNorm 1) : Continuous (fun x => μ.val x) :=
  continuousOn_univ.mp (μ.val.convexOn.continuousOn isOpen_univ)

-- A common denominator scales each rational pair to a lattice point.
private theorem strictCmp_le_of_lattice (f g : ℝ → ℝ → ℝ)
    (hf : Continuous (fun q : ℝ × ℝ => f q.1 q.2)) (hg : Continuous (fun q : ℝ × ℝ => g q.1 q.2))
    (hfmul : ∀ t a b, 0 < t → f (t * a) (t * b) = t * f a b)
    (hgmul : ∀ t a b, 0 < t → g (t * a) (t * b) = t * g a b)
    (h : ∀ a b : ℤ, f a b ≤ g a b) : ∀ a b : ℝ, f a b ≤ g a b := by
  intro a b
  refine DenseRange.induction_on₂ (p := fun a b => f a b ≤ g a b)
    (Rat.denseRange_cast (𝕜 := ℝ)) (isClosed_le hf hg) ?_ a b
  intro u w
  let t : ℝ := (u.den : ℝ) * (w.den : ℝ)
  have hu : 0 < (u.den : ℝ) := Nat.cast_pos.mpr u.den_pos
  have hw : 0 < (w.den : ℝ) := Nat.cast_pos.mpr w.den_pos
  have ht : 0 < t := mul_pos hu hw
  have htu : t * (u : ℝ) = ((u.num * (w.den : ℤ) : ℤ) : ℝ) := by
    dsimp [t]
    rw [Rat.cast_def, Int.cast_mul, Int.cast_natCast]
    field_simp
  have htw : t * (w : ℝ) = ((w.num * (u.den : ℤ) : ℤ) : ℝ) := by
    dsimp [t]
    rw [Rat.cast_def, Int.cast_mul, Int.cast_natCast]
    field_simp
  apply le_of_mul_le_mul_left _ ht
  rw [← hfmul _ _ _ ht, ← hgmul _ _ _ ht, htu, htw]
  exact h _ _

private theorem timeConstant_add_norm_le_of_l1Dist {θ : ℝ} (hθ : 0 ≤ θ)
    {μ μp : PtNorm 1}
    (h : ∀ z : Vertex 1, μ.val (point z) + θ * (l1Dist 0 z : ℝ) ≤ μp.val (point z)) :
    ∀ x : Pt 1, μ.val x + θ * ‖x‖ ≤ μp.val x := by
  let f (a b : ℝ) := μ.val (pt2 a b) + θ * ‖pt2 a b‖
  let g (a b : ℝ) := μp.val (pt2 a b)
  have hle : ∀ a b : ℝ, f a b ≤ g a b := by
    refine strictCmp_le_of_lattice f g
      (((strictCmp_continuous_norm μ).comp strictCmp_continuous_pt2).add
        (continuous_const.mul strictCmp_continuous_pt2.norm))
      ((strictCmp_continuous_norm μp).comp strictCmp_continuous_pt2) ?_ ?_ ?_
    · intro t a b ht
      dsimp [f]
      rw [strictCmp_pt2_mul, map_smul_eq_mul, norm_smul, Real.norm_of_nonneg ht.le]
      ring
    · intro t a b ht
      dsimp [g]
      rw [strictCmp_pt2_mul, map_smul_eq_mul, Real.norm_of_nonneg ht.le]
    · intro a b
      let z := vtx a b
      change μ.val (pt2 z.1 (z.2 0)) + θ * ‖pt2 z.1 (z.2 0)‖ ≤ μp.val (pt2 z.1 (z.2 0))
      rw [strictCmp_point_coords]
      exact (add_le_add_right (mul_le_mul_of_nonneg_left (strictCmp_norm_point_le_l1Dist z) hθ)
        _).trans
        (h z)
  intro x
  simpa only [f, g, strictCmp_pt2_coords] using hle x.fst (x.snd 0)

private theorem mul_abs_add_le_timeConstant_of_l1Dist {k : ℝ} {μ : PtNorm 1}
    (h : ∀ z : Vertex 1, k * (l1Dist 0 z : ℝ) ≤ μ.val (point z)) :
    ∀ a b : ℝ, k * (|a| + |b|) ≤ μ.val (pt2 a b) := by
  refine strictCmp_le_of_lattice (fun a b => k * (|a| + |b|)) (fun a b => μ.val (pt2 a b))
    (continuous_const.mul (continuous_fst.abs.add continuous_snd.abs))
    ((strictCmp_continuous_norm μ).comp strictCmp_continuous_pt2) ?_ ?_ ?_
  · intro t a b ht
    rw [abs_mul, abs_mul, abs_of_nonneg ht.le]
    ring
  · intro t a b ht
    rw [strictCmp_pt2_mul, map_smul_eq_mul, Real.norm_of_nonneg ht.le]
  · intro a b
    let z := vtx a b
    change k * (|(z.1 : ℝ)| + |(z.2 0 : ℝ)|) ≤ μ.val (pt2 z.1 (z.2 0))
    rw [strictCmp_point_coords, ← strictCmp_l1Dist_eq]
    exact h z

private theorem strictCmp_assumptionW_of_atom_lt_half (F : Measure ℝ≥0)
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) : AssumptionW 1 F :=
  ⟨hexp, zero_atom_lt_bondCriticalProb_of_minWeight hatom⟩

/-- **Strict comparison in the D regime** (corridors.tex l.145–150; lattice.tex eq. `strict`;
power.tex
l.144–147): one threshold `v_* > τ_*` with `ν([v_*, ∞)) > 0` such that long self-avoiding paths
  carry
a proportion `θ` of edges of weight `≥ v_*`, increasing those weights by one increases the time
  constant
by at least `θ‖x‖`, and geodesics from `0` to `z` have at most `C‖z‖` edges, at least `θ‖z‖` of
  them heavy,
outside probability `C e^{−c‖z‖}`. -/
theorem exists_strictComparison_of_atom_lt_half (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) :
    ∃ v : ℝ≥0, minWeight F < v ∧ 0 < F (Ici v) ∧
      ∃ θ c C : ℝ, 0 < θ ∧ 0 < c ∧ 0 < C ∧
        ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
          (∀ (V : Finset (Vertex 1)) (m : ℕ), 1 ≤ m →
            P {ω | ∃ x ∈ V, ∃ (y : Vertex 1) (γ : (latticeGraph 1).Walk x y), γ.IsPath ∧
                m ≤ γ.length ∧ (heavyCount v ω γ : ℝ) < θ * γ.length} ≤
              ENNReal.ofReal (C * V.card * Real.exp (-(c * m)))) ∧
          (∀ μ μp : PtNorm 1, IsTimeConstant P μ → IsTimeConstant (P.map (bumpConfig v)) μp →
            ∀ x : Pt 1, μ.val x + θ * ‖x‖ ≤ μp.val x) ∧
          (∀ z : Vertex 1, z ≠ 0 →
            P {ω | ∃ γ : (latticeGraph 1).Walk 0 z, γ.IsPath ∧
                walkCost ω γ = passageTime ω 0 z ∧
                (C * ‖point z‖ < γ.length ∨ (heavyCount v ω γ : ℝ) < θ * ‖point z‖)} ≤
              ENNReal.ofReal (C * Real.exp (-(c * ‖point z‖)))) := by
  obtain ⟨v, hv, hmass, θ, c₀, C₀, hθ, hc₀, hC₀, hbound⟩ := exists_fewHeavy_bound F hatom
  have hW := strictCmp_assumptionW_of_atom_lt_half F hexp hatom
  obtain ⟨c, C, hc, hcc₀, hC, hCC₀, htail⟩ :=
    exists_geodesic_tail_of_fewHeavy F hW.1 hW.2 hθ.le hc₀ hC₀ hbound
  refine ⟨v, hv, hmass, θ, c, C, hθ, hc, hC, fun P _ hP => ⟨?_, ?_, htail P hP⟩⟩
  · intro V m hm
    refine (hbound P hP V m hm).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
  · intro μ μp hμ hμp
    apply timeConstant_add_norm_le_of_l1Dist hθ.le
    apply timeConstant_add_l1Dist_le_of_fewHeavy hθ.le hc₀ hC₀.le _ hμ hμp
    intro m hm
    simpa only [Finset.card_singleton, Nat.cast_one, mul_one] using hbound P hP {0} m hm

/-- **The gap** (corridors.tex eq. `gap` l.153, power.tex eq. `gap` l.148): `μ(a,b) ≥ (τ_* + c)(|a|
+ |b|)`.
-/
theorem exists_gap_of_atom_lt_half (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hatom : F {minWeight F} < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P F →
      ∀ μ : PtNorm 1, IsTimeConstant P μ → ∀ a b : ℝ,
        ((minWeight F : ℝ) + c) * (|a| + |b|) ≤ μ.val (pt2 a b) := by
  obtain ⟨v, hv, _, θ, c₀, C₀, hθ, hc₀, hC₀, hbound⟩ := exists_fewHeavy_bound F hatom
  refine ⟨θ * ((v : ℝ) - minWeight F), mul_pos hθ (sub_pos.mpr (NNReal.coe_lt_coe.mpr hv)),
    fun P _ hP μ hμ => ?_⟩
  apply mul_abs_add_le_timeConstant_of_l1Dist
  apply l1Dist_mul_le_timeConstant_of_fewHeavy hv.le hθ.le hc₀ hC₀.le _ (ae_minWeight_le_config hP)
    hμ
  intro m hm
  simpa only [Finset.card_singleton, Nat.cast_one, mul_one] using hbound P hP {0} m hm

/-- The gap at every direction, in the form of aperture.tex l.80–82 / lattice.tex eq. `gap`
(the hypothesis `hgap` of the A-L5 roots): `g(t₀) > τ_*(1 + |t₀|)`. -/
theorem minWeight_mul_lt_slopeCost_of_atom_lt_half (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ : ℝ) :
    (minWeight F : ℝ) * (1 + |t₀|) < slopeCost μ t₀ := by
  exact minWeight_mul_lt_slopeCost_of_gap F (exists_gap_of_atom_lt_half F hatom) P hP μ hμ t₀

end FPPLattice
