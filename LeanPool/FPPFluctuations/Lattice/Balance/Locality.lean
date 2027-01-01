/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.ApTight.Penalty
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Translation
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import Mathlib.Probability.Independence.Basic
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.Probability.Independence.InfinitePi

/-! Localized aperture costs and independence under transverse translation. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory ProbabilityTheory Filter Set
open CurvatureVariance.Infra.Percolation (latticeShift)
open scoped NNReal ENNReal Topology BigOperators

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The same infimum with endpoints and paths confined to the indicated tilted transverse window. -/
@[expose] noncomputable def ApertureChart.penalizedIn (c : ApertureChart) (μ : PtNorm 1) (N : ℤ)
    (M lam L : ℝ) (ω : Config 1) (z : EuclideanSpace ℝ (Fin 2)) : EReal :=
  ⨅ i : ℤ, ⨅ j : ℤ, ⨅ γ : (latticeGraph 1).Walk (vtx 0 i) (vtx N j),
    ⨅ (_ : IsStripWalk 0 N γ ∧ ∀ x ∈ γ.support, |(c.coords μ x).2| ≤ L),
      ((c.reduced μ (c.secant μ) (vtx 0 i) (vtx N j) (walkCost ω γ : ℝ) +
        aperturePenalty M lam ((c.coords μ (vtx 0 i)).2 - z 0) +
        aperturePenalty M lam ((c.coords μ (vtx N j)).2 - z 1) : ℝ) : EReal)

theorem ApertureChart.measurable_penalizedIn (c : ApertureChart) (μ : PtNorm 1) (N : ℤ)
    (M lam L : ℝ) (z : Plane) :
    Measurable fun ω => c.penalizedIn μ N M lam L ω z := by
  refine Measurable.iInf fun i => Measurable.iInf fun j => Measurable.iInf fun γ =>
    Measurable.iInf fun _ => ?_
  apply measurable_coe_real_ereal.comp
  unfold ApertureChart.reduced
  exact ((((measurable_walkCost γ).coe_nnreal_real.sub_const _).div_const _).add_const _).add_const
    _

theorem ApertureChart.penalized_eq_penalizedIn_of_optimal_walk (c : ApertureChart)
    (μ : PtNorm 1) {N : ℤ} (hN : 2 ≤ N) (M lam L : ℝ) (ω : Config 1) (z : Plane)
    {i j : ℤ} (hij : c.penaltyPair μ N M lam ω z i j = c.penalized μ N M lam ω z)
    (γ : (latticeGraph 1).Walk (vtx 0 i) (vtx N j)) (hγ : IsStripWalk 0 N γ)
    (hc : (walkCost ω γ : ℝ≥0∞) = stripTime 0 N ω (vtx 0 i) (vtx N j))
    (hwin : ∀ x ∈ γ.support, |(c.coords μ x).2| ≤ L) :
    c.penalized μ N M lam ω z = c.penalizedIn μ N M lam L ω z := by
  apply le_antisymm
  · refine le_iInf₂ fun k l => le_iInf₂ fun p hp =>
      (c.penalized_le_penaltyPair μ N M lam ω z k l).trans ?_
    have htime := ENNReal.toReal_mono ENNReal.coe_ne_top (stripTime_le_walkCost 0 N ω p hp.1)
    rw [ENNReal.coe_toReal] at htime
    rw [c.penaltyPair_eq_coe μ hN, c.stripKernel_eq_coe_reduced μ hN, EReal.toReal_coe,
      EReal.coe_le_coe_iff, ← add_assoc]
    exact add_le_add_left (add_le_add_left
      (div_le_div_of_nonneg_right (sub_le_sub_right htime _) c.Q_pos.le) _) _
  · unfold ApertureChart.penalizedIn
    refine (iInf_le_of_le i (iInf_le_of_le j (iInf_le_of_le γ
      (iInf_le_of_le ⟨hγ, hwin⟩ ?_))))
    rw [← hij, c.penaltyPair_eq_coe μ hN, c.stripKernel_eq_coe_reduced μ hN,
      EReal.toReal_coe, ← hc, ENNReal.coe_toReal, add_assoc]

private def apertureBalanceWindowEdges (c : ApertureChart) (μ : PtNorm 1) (L : ℝ) :
    Set (Edge 1) :=
  {e | ∀ x ∈ e.val, |(c.coords μ x).2| ≤ L}

private theorem aperture_balance_penalizedIn_congr (c : ApertureChart) (μ : PtNorm 1) (N : ℤ)
    (M lam L : ℝ) (z : Plane) {ω ω' : Config 1}
    (h : ∀ e ∈ apertureBalanceWindowEdges c μ L, ω e = ω' e) :
    c.penalizedIn μ N M lam L ω z = c.penalizedIn μ N M lam L ω' z := by
  unfold ApertureChart.penalizedIn
  congr 1
  funext i
  congr 1
  funext j
  congr 1
  funext γ
  congr 1
  funext hγ
  have hc : walkCost ω γ = walkCost ω' γ := by
    apply CurvatureVariance.Infra.FPP.walkCost_congr
    intro e he
    apply h e
    intro x hx
    apply hγ.2 x
    obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hx
    exact γ.fst_mem_support_of_mem_edges (hy ▸ he)
  rw [hc]

private noncomputable def apertureBalanceExtend (E : Set (Edge 1)) (v : E → ℝ≥0) :
    Config 1 := by
  classical
  exact fun e => if he : e ∈ E then v ⟨e, he⟩ else 0

private theorem aperture_balance_extend_measurable (E : Set (Edge 1)) :
    Measurable (apertureBalanceExtend E) := by
  classical
  refine measurable_pi_iff.mpr fun e => ?_
  by_cases he : e ∈ E
  · simpa only [apertureBalanceExtend, dite_eq_left he] using measurable_pi_apply (⟨e, he⟩ : E)
  · simpa only [apertureBalanceExtend, dite_eq_right he] using measurable_const (a := (0 : ℝ≥0))

private theorem aperture_balance_coord_translate (c : ApertureChart) (μ : PtNorm 1)
    (x : Vertex 1) (m : ℤ) :
    (c.coords μ (x + vtx 0 m)).2 = (c.coords μ x).2 + (m : ℝ) / c.width μ := by
  simp only [ApertureChart.coords, vtx, vtxY, Prod.fst_add, Prod.snd_add, Pi.add_apply,
    Int.cast_add, add_zero, ← add_div]
  congr 1
  ring

private theorem aperture_balance_vtx_translate (a i m : ℤ) :
    vtx a i + vtx 0 m = vtx a (i + m) := by
  apply Prod.ext
  · exact add_zero _
  · funext k
    rfl

theorem aperture_balance_diag_apply (z : Plane) (s : ℝ) (i : Fin 2) :
    ((z + s • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1) : Plane) i) = z i + s := by
  fin_cases i <;> simp [PiLp.add_apply, PiLp.smul_apply]

theorem ApertureChart.penalized_translate (c : ApertureChart) (μ : PtNorm 1)
    (N : ℤ) (M lam : ℝ) (ω : Config 1) (z : Plane) (m : ℤ) :
    c.penalized μ N M lam (translate (vtx 0 m) ω) z =
      c.penalized μ N M lam ω
        (z + ((m : ℝ) / c.width μ) • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)) := by
  let e : ℤ ≃ ℤ := Equiv.addRight m
  let s := (m : ℝ) / c.width μ
  let z' := z + s • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)
  have he (a i : ℤ) : vtx a (e i) = vtx a i + vtx 0 m :=
    (aperture_balance_vtx_translate a i m).symm
  have hp (i j : ℤ) :
      c.penaltyPair μ N M lam (translate (vtx 0 m) ω) z i j =
        c.penaltyPair μ N M lam ω z' (e i) (e j) := by
    have hlin :
        c.linear μ (c.secant μ) (vtx 0 (e i)) (vtx N (e j)) =
          c.linear μ (c.secant μ) (vtx 0 i) (vtx N j) := by
      have he' (i : ℤ) : e i = i + m := rfl
      simp only [ApertureChart.linear, he', vtx, vtxY, Int.cast_add]
      ring
    have ht := stripTime_translate 0 N ω (vtx 0 m) (vtx 0 i) (vtx N j)
    change stripTime 0 N (translate (vtx 0 m) ω) _ _ =
      stripTime 0 (N + 0) ω _ _ at ht
    rw [add_zero, ← he, ← he] at ht
    have hcoord (a i : ℤ) (k : Fin 2) :
        (c.coords μ (vtx a (e i))).2 - z' k = (c.coords μ (vtx a i)).2 - z k := by
      rw [he, aperture_balance_coord_translate, aperture_balance_diag_apply]
      exact add_sub_add_right_eq_sub _ _ s
    simp only [ApertureChart.penaltyPair, ApertureChart.stripKernel, ht, hlin, hcoord]
  unfold ApertureChart.penalized
  simp_rw [hp]
  change (⨅ i, ⨅ j, c.penaltyPair μ N M lam ω z' (e i) (e j)) =
    ⨅ i, ⨅ j, c.penaltyPair μ N M lam ω z' i j
  have hin (i : ℤ) := e.surjective.iInf_comp (fun j => c.penaltyPair μ N M lam ω z' (e i) j)
  simp_rw [hin]
  exact e.surjective.iInf_comp (fun i => ⨅ j, c.penaltyPair μ N M lam ω z' i j)

private theorem aperture_balance_window_edge_disjoint (c : ApertureChart) (μ : PtNorm 1)
    (L : ℝ) (m : ℤ) (hm : 2 * L < (m : ℝ) / c.width μ)
    (e f : apertureBalanceWindowEdges c μ L) :
    e.val ≠ (latticeShift (vtx 0 m)).mapEdgeSet f.val := by
  intro hef
  have hex : ∃ x, x ∈ f.val.val :=
    f.val.val.inductionOn fun x y => ⟨x, Sym2.mem_mk_left x y⟩
  obtain ⟨x, hx⟩ := hex
  have hx' : x + vtx 0 m ∈ e.val.val := by
    rw [hef, coe_latticeShift_mapEdgeSet]
    exact Sym2.mem_map.mpr ⟨x, hx, rfl⟩
  have h₁ := (abs_le.mp (e.property _ hx')).2
  rw [aperture_balance_coord_translate] at h₁
  have h₂ := (abs_le.mp (f.property _ hx)).1
  linarith only [hm, h₁, h₂]

theorem ApertureChart.indepFun_penalizedIn_translate (c : ApertureChart) (μ : PtNorm 1)
    (N : ℤ) (M lam L : ℝ) (z : Plane) (m : ℤ) (hm : 2 * L < (m : ℝ) / c.width μ)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F) :
    IndepFun (fun ω => c.penalizedIn μ N M lam L ω z)
      (fun ω => c.penalizedIn μ N M lam L (translate (vtx 0 m) ω) z) P := by
  let E := apertureBalanceWindowEdges c μ L
  let edge (b : Bool) (x : E) : Edge 1 :=
    if b then (latticeShift (vtx 0 m)).mapEdgeSet x.val else x.val
  have hinj : Function.Injective (fun k : Bool × E => edge k.1 k.2) := by
    rintro ⟨b, e⟩ ⟨d, f⟩ h
    cases b <;> cases d
    · exact congrArg (Prod.mk false) (Subtype.ext h)
    · exact (aperture_balance_window_edge_disjoint c μ L m hm e f h).elim
    · exact (aperture_balance_window_edge_disjoint c μ L m hm f e h.symm).elim
    · exact congrArg (Prod.mk true) (Subtype.ext ((latticeShift (vtx 0 m)).mapEdgeSet.injective h))
  let R (b : Bool) (ω : Config 1) (x : E) := ω (edge b x)
  have hind : iIndepFun R P := by
    rw [IsIIDWeights.eq_infinitePi hP]
    have hcurry := (MeasurableEquiv.piCurry (fun (_ : Bool) (_ : E) => ℝ≥0)).measurable
    -- Use the dependent product to group the two independent coordinate sets.
    let es (k : (b : Bool) × E) := edge k.1 k.2
    have hes : Function.Injective es := by
      intro k l hkl
      exact (Equiv.sigmaEquivProd Bool E).injective (hinj hkl)
    have hfm : Measurable (fun ω : Config 1 => fun k => ω (es k)) :=
      measurable_pi_iff.mpr fun _ => measurable_pi_apply _
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map
      (fun b => measurable_pi_iff.mpr fun x => measurable_pi_apply (edge b x))]
    change Measure.map ((MeasurableEquiv.piCurry (fun (_ : Bool) (_ : E) => ℝ≥0)) ∘
      (fun (ω : Config 1) k => ω (es k))) _ = _
    rw [← Measure.map_map hcurry hfm, Measure.map_infinitePi_infinitePi_of_inj hes,
      Measure.infinitePi_map_piCurry (fun (_ : Bool) (_ : E) => F)]
    congr 1
    funext b
    apply Eq.symm
    exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Edge 1 => F)
      (f := edge b) (fun e f h => congrArg Prod.snd (hinj (a₁ := (b, e)) (a₂ := (b, f)) h))
  let G (v : E → ℝ≥0) := c.penalizedIn μ N M lam L (apertureBalanceExtend E v) z
  have hG : Measurable G :=
    (c.measurable_penalizedIn μ N M lam L z).comp (aperture_balance_extend_measurable E)
  have heq (b : Bool) (ω : Config 1) :
      G (R b ω) = c.penalizedIn μ N M lam L
        (if b then translate (vtx 0 m) ω else ω) z := by
    classical
    apply aperture_balance_penalizedIn_congr
    intro x hx
    have hxE : x ∈ E := hx
    cases b <;> simp [R, edge, apertureBalanceExtend, hxE, translate_apply]
  have hi := (hind.indepFun (show false ≠ true by decide)).comp hG hG
  change IndepFun (fun ω => G (R false ω)) (fun ω => G (R true ω)) P at hi
  simpa only [heq, Bool.false_eq_true, ite_false, ite_true] using hi

end FPPLattice
