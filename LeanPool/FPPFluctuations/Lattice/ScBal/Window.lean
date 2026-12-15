/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.ScPen.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.Probability.Independence.Basic
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.EfronStein.Coordinates
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPFluctuations.Lattice.IntLocalEvent
import LeanPool.FPPFluctuations.Lattice.ScTight.Minimum
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import Mathlib.Algebra.Order.Floor.Ring

/-! Localized penalized costs and independence in vertically separated windows. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private noncomputable def scBalWalkValue (b : ScStripFrame) (μ : PtNorm 1) (N : ℕ)
    (φ : Fin 2 → ℝ → ℝ) (ω : Config 1) (z : Plane) (i k : ℤ)
    (p : (latticeGraph 1).Walk (vtx 0 i) (vtx N k)) : ℝ :=
  b.reduced μ (vtx 0 i) (vtx N k) (walkCost ω p : ℝ) +
    (φ 0 (b.startHeight μ i - z 0) + φ 1 (b.endHeight μ N k - z 1))

/-- The window cost is the infimum of normalized costs over strip walks within the band. -/
noncomputable def scBalWindowCost (b : ScStripFrame) (μ : PtNorm 1) (N : ℕ)
    (φ : Fin 2 → ℝ → ℝ) (z : Plane) (L : ℝ) (ω : Config 1) : EReal :=
  ⨅ (i : ℤ) (k : ℤ) (p : (latticeGraph 1).Walk (vtx 0 i) (vtx N k))
    (_ : intWindowWalk 0 N b.t (b.width μ) L 0 (b.sc_tight_width_pos μ) p),
    (scBalWalkValue b μ N φ ω z i k p : EReal)

theorem sc_bal_measurable_windowCost (b : ScStripFrame) (μ : PtNorm 1) (N : ℕ)
    (φ : Fin 2 → ℝ → ℝ) (z : Plane) (L : ℝ) :
    Measurable (scBalWindowCost b μ N φ z L) := by
  refine Measurable.iInf fun i => Measurable.iInf fun k => Measurable.iInf fun p =>
    Measurable.iInf fun _ => ?_
  exact (((((measurable_walkCost p).coe_nnreal_real).sub_const _).div_const _).add_const
    _).coe_real_ereal

theorem sc_bal_windowCost_eq (b : ScStripFrame) (μ : PtNorm 1) (N : ℕ) (hN : 2 ≤ N)
    (φ : Fin 2 → ℝ → ℝ) (z : Plane) (L : ℝ) (ω : Config 1) (i k : ℤ)
    (hmin : b.penaltyPair μ 0 N φ ω z i k = b.penalized μ 0 N φ ω z)
    (p : (latticeGraph 1).Walk (vtx 0 i) (vtx N k)) (hp : IsStripWalk 0 N p)
    (hgeo : (walkCost ω p : ℝ≥0∞) = stripTime 0 N ω (vtx 0 i) (vtx N k))
    (hband : ∀ q ∈ p.support, |scCoordY b.t (b.width μ) q| ≤ L) :
    scBalWindowCost b μ N φ z L ω = b.penalized μ 0 N φ ω z := by
  have hw : intWindowWalk 0 N b.t (b.width μ) L 0 (b.sc_tight_width_pos μ) p :=
    ⟨hp, fun q hq => by simpa only [intSpace, scCoordY, vtx, sub_zero] using hband q hq⟩
  apply le_antisymm
  · have hval : (scBalWalkValue b μ N φ ω z i k p : EReal) =
        b.penaltyPair μ 0 N φ ω z i k := by
      rw [b.sc_tight_penaltyPair_eq μ N hN, ← hgeo, ENNReal.coe_toReal]
      rfl
    exact (iInf_le_of_le i (iInf_le_of_le k (iInf_le_of_le p (iInf_le _ hw)))).trans (hval.trans
      hmin).le
  · refine le_iInf fun i' => le_iInf fun k' => le_iInf fun p' => le_iInf fun hp' => ?_
    refine (b.sc_tight_penalized_le_pair μ N φ ω z i' k').trans ?_
    rw [b.sc_tight_penaltyPair_eq μ N hN, EReal.coe_le_coe_iff]
    have h := ENNReal.toReal_mono ENNReal.coe_ne_top (stripTime_le_walkCost 0 N ω p' hp'.1)
    rw [ENNReal.coe_toReal] at h
    exact add_le_add_left (div_le_div_of_nonneg_right (sub_le_sub_right h _) b.hQ.le) _

private noncomputable def scBalExtend (S : Set (Edge 1)) (ξ : S → ℝ≥0) : Config 1 := by
  classical
  exact fun e => if he : e ∈ S then ξ ⟨e, he⟩ else 0

private theorem sc_bal_measurable_extend (S : Set (Edge 1)) :
    Measurable (scBalExtend S) := by
  classical
  refine measurable_pi_iff.mpr fun e => ?_
  by_cases he : e ∈ S
  · simpa only [scBalExtend, dite_eq_left he] using measurable_pi_apply (⟨e, he⟩ : S)
  · simpa only [scBalExtend, dite_eq_right he] using (measurable_const (a := (0 : ℝ≥0)))

private theorem sc_bal_window_congr (b : ScStripFrame) (μ : PtNorm 1) (N : ℕ)
    (φ : Fin 2 → ℝ → ℝ) (z : Plane) (L : ℝ) {ω η : Config 1}
    (h : ∀ e ∈ intWindowEdgeSet 0 N b.t (b.width μ) L 0 (b.sc_tight_width_pos μ), ω e = η e) :
    scBalWindowCost b μ N φ z L ω = scBalWindowCost b μ N φ z L η := by
  unfold scBalWindowCost
  apply iInf_congr
  intro i
  apply iInf_congr
  intro k
  apply iInf_congr
  intro p
  apply iInf_congr
  intro hp
  unfold scBalWalkValue
  rw [walkCost_congr ω p (fun e he => h e (intWindowWalk_mem_edgeSet hp he))]

private theorem sc_bal_coord_translate (t w : ℝ) (q : Vertex 1) (m : ℤ) :
    scCoordY t w (q + vtx 0 m) = scCoordY t w q + (m : ℝ) / w := by
  simp only [scCoordY, vtx, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_zero, Int.cast_add]
  rw [← add_div]
  congr 1
  ring

theorem sc_bal_indep_windowCost (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    (b : ScStripFrame) (μ : PtNorm 1) (N : ℕ) (φ : Fin 2 → ℝ → ℝ)
    (z : Plane) (L : ℝ) (m : ℤ) (hm : 2 * L < (m : ℝ) / b.width μ) :
    IndepFun (scBalWindowCost b μ N φ z L)
      (scBalWindowCost b μ N φ z L ∘ translate (vtx 0 m)) P := by
  classical
  let S := intWindowEdgeSet 0 N b.t (b.width μ) L 0 (b.sc_tight_width_pos μ)
  let eShift := (CurvatureVariance.Infra.Percolation.latticeShift (vtx 0 m)).mapEdgeSet
  let T := eShift '' S
  have hdis : Disjoint S T := by
    refine disjoint_left.mpr ?_
    rintro e he ⟨e', he', rfl⟩
    have hne : ∃ q, q ∈ e'.val := by
      induction e'.val using Sym2.inductionOn with
      | _ u v => exact ⟨u, Sym2.mem_mk_left u v⟩
    obtain ⟨q, hq⟩ := hne
    have hq' : q + vtx 0 m ∈ (eShift e').val := by
      rw [coe_latticeShift_mapEdgeSet]
      exact Sym2.mem_map.mpr ⟨q, hq, rfl⟩
    have hl := (abs_le.mp (he'.2 q hq)).1
    have hr := (abs_le.mp (he.2 (q + vtx 0 m) hq')).2
    change -L ≤ scCoordY b.t (b.width μ) q - 0 at hl
    change scCoordY b.t (b.width μ) (q + vtx 0 m) - 0 ≤ L at hr
    rw [sc_bal_coord_translate] at hr
    linarith only [hm, hl, hr]
  let r (ξ : T → ℝ≥0) (e : S) := ξ ⟨eShift e, ⟨e, e.property, rfl⟩⟩
  have hr : Measurable r := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  let f := scBalWindowCost b μ N φ z L ∘ scBalExtend S
  have hf : Measurable f := (sc_bal_measurable_windowCost b μ N φ z L).comp
    (sc_bal_measurable_extend S)
  have heq : scBalWindowCost b μ N φ z L = fun ω => f (fun e : S => ω e) := by
    funext ω
    apply sc_bal_window_congr
    intro e he
    simp only [scBalExtend, dite_eq_left (show e ∈ S from he)]
  have heq' : scBalWindowCost b μ N φ z L ∘ translate (vtx 0 m) =
      fun ω => f (r (fun e : T => ω e)) := by
    funext ω
    exact congrFun heq (translate (vtx 0 m) ω)
  rw [heq', heq, IsIIDWeights.eq_infinitePi hP]
  exact (Infra.EfronStein.indepFun_restrict_infinitePi (fun _ : Edge 1 => F) S T hdis).comp
    hf (hf.comp hr)

theorem sc_bal_penalized_translate (b : ScStripFrame) (μ : PtNorm 1) (N : ℕ)
    (φ : Fin 2 → ℝ → ℝ) (z : Plane) (ω : Config 1) (m : ℤ) :
    b.penalized μ 0 N φ (translate (vtx 0 m) ω) z =
      b.penalized μ 0 N φ ω
        (z + ((m : ℝ) / b.width μ) • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)) := by
  let s := (m : ℝ) / b.width μ
  let z' := z + s • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)
  have hz (i : Fin 2) : z' i = z i + s := by
    fin_cases i <;> simp [z', PiLp.add_apply, PiLp.smul_apply]
  have hpair (i k : ℤ) : b.penaltyPair μ 0 N φ (translate (vtx 0 m) ω) z i k =
      b.penaltyPair μ 0 N φ ω z' (i + m) (k + m) := by
    have hs : b.startHeight μ (i + m) - z' 0 = b.startHeight μ i - z 0 := by
      rw [hz]
      simp only [ScStripFrame.startHeight, Int.cast_add, add_div, s]
      ring
    have he : b.endHeight μ N (k + m) - z' 1 = b.endHeight μ N k - z 1 := by
      rw [hz]
      simp only [ScStripFrame.endHeight, Int.cast_add, s]
      rw [show (k : ℝ) + m - b.t * N = ((k : ℝ) - b.t * N) + m by ring, add_div]
      ring
    simp only [ScStripFrame.penaltyPair, ScStripFrame.stripKernel, hs, he, zero_add,
      stripTime_translate, vtx, Prod.fst_zero, add_zero]
    rw [show k + m - (i + m) = k - i by omega]
    rfl
  change (⨅ i : ℤ, ⨅ k : ℤ, _) = ⨅ i : ℤ, ⨅ k : ℤ, b.penaltyPair μ 0 N φ ω z' i k
  simp_rw [hpair]
  have hsur : Function.Surjective fun i : ℤ => i + m := fun i => ⟨i - m, sub_add_cancel i m⟩
  simp_rw [hsur.iInf_comp]
  exact hsur.iInf_comp (fun i => ⨅ k, b.penaltyPair μ 0 N φ ω z' i k)

end FPPLattice
