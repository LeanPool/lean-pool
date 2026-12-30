/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Percolation.Harris.PlanarDualityBasic
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Percolation.Harris.PercolationProofs
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Percolation.Harris.BondPercolationSymmetry
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Percolation.Harris.SetBernoulliSubtype
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! # Identifying the two planar Bernoulli percolation models -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace AhlbergHoffman.Strict.Percolation

/-- The two integer coordinates of FPPVariance's planar lattice. -/
def vertexEquiv : CurvatureVariance.Vertex 1 ≃ LatticeModels.Site 2 where
  toFun x := ![x.1, x.2 0]
  invFun y := (y 0, fun _ => y 1)
  left_inv x := by
    refine Prod.ext rfl (funext fun i => ?_)
    exact congrArg x.2 (Subsingleton.elim _ _)
  right_inv y := by ext i; fin_cases i <;> rfl

@[simp] theorem vertexEquiv_zero : vertexEquiv 0 = 0 := by ext i; fin_cases i <;> rfl

/-- The coordinate identification preserves exactly the nearest-neighbour edges. -/
def latticeIso : CurvatureVariance.latticeGraph 1 ≃g LatticeModels.zdGraph 2 where
  toEquiv := vertexEquiv
  map_rel_iff' := by
    intro x y
    rw [zdGraph_two_adj_iff]
    simp only [vertexEquiv, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      CurvatureVariance.latticeGraph, SimpleGraph.fromRel_adj,
      Prod.ext_iff, funext_iff, Fin.forall_fin_one, Fin.exists_fin_one,
      Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.zero_apply, Pi.single_eq_same]
    constructor
    · intro h
      constructor
      · intro heq
        subst y
        rcases h with h | h | h | h <;> omega
      · rcases h with h | h | h | h
        · exact Or.inl (Or.inl (by constructor <;> omega))
        · exact Or.inr (Or.inl (by constructor <;> omega))
        · exact Or.inl (Or.inr (by constructor <;> omega))
        · exact Or.inr (Or.inr (by constructor <;> omega))
    · rintro ⟨_, h | h⟩ <;> rcases h with h | h
      · exact Or.inl (by constructor <;> omega)
      · exact Or.inr (Or.inr (Or.inl (by constructor <;> omega)))
      · exact Or.inr (Or.inl (by constructor <;> omega))
      · exact Or.inr (Or.inr (Or.inr (by constructor <;> omega)))

/-- Relabelling an open configuration preserves the infinite-cluster event. -/
theorem percolatesAt_relabel_iff {V W : Type*} (e : V ≃ W)
    (S : BondConfig V) (x : V) :
    BondConfig.relabel (sym2Equiv e) S ∈ percolatesAt (e x) ↔ S ∈ percolatesAt x := by
  let φ : openGraph S ≃g openGraph (BondConfig.relabel (sym2Equiv e) S) :=
    { toEquiv := e, map_rel_iff' := openGraph_relabel_adj_iff e S _ _ }
  have heq : openCluster (BondConfig.relabel (sym2Equiv e) S) (e x) =
      e '' openCluster S x := by
    ext y
    obtain ⟨z, rfl⟩ := e.surjective y
    simp only [openCluster, Set.mem_ofPred_eq, Set.mem_image, e.injective.eq_iff,
      exists_eq_right]
    exact φ.reachable_iff
  change (openCluster _ _).Infinite ↔ (openCluster _ _).Infinite
  rw [heq, Set.infinite_image_iff e.injective.injOn]

/-- The percolation probability is invariant under graph isomorphisms. -/
theorem theta_iso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (φ : G ≃g G') (x : V) (p : unitInterval) :
    theta G' (φ x) p = theta G x p := by
  rw [theta, ← bondPercolation_real_preimage_relabel_iso φ p]
  congr 1
  ext S
  exact percolatesAt_relabel_iff φ.toEquiv S x

/-- The edge-subtype and all-pairs definitions have the same percolation probability. -/
theorem percolationProb_toReal_eq_theta (p : unitInterval) :
    (CurvatureVariance.percolationProb 1 p).toReal =
      theta (LatticeModels.zdGraph 2) 0 p := by
  have hz : latticeIso 0 = 0 := vertexEquiv_zero
  rw [← hz, theta_iso latticeIso 0 p]
  unfold theta bondPercolation
  rw [← setBernoulli_map_subtype_image, measureReal_def,
    Measure.map_apply (measurable_subtype_image _) (measurableSet_percolatesAt_holds 0)]
  rfl

/-- In particular, vanishing percolation probabilities agree, including at the endpoint. -/
theorem percolationProb_eq_zero_iff (p : unitInterval) :
    CurvatureVariance.percolationProb 1 p = 0 ↔
      theta (LatticeModels.zdGraph 2) 0 p = 0 := by
  rw [← percolationProb_toReal_eq_theta]
  exact ((ENNReal.toReal_eq_zero_iff _).trans (or_iff_left (measure_ne_top _ _))).symm

/-- For a monotone percolation probability, the infimum of positive parameters equals
 the supremum of zero parameters, with the same endpoint conventions. -/
theorem criticalProb_eq_sSup_theta_zero {V : Type*} [Countable V]
    (G : SimpleGraph V) (x : V) :
    criticalProb G x = sSup (Subtype.val '' {p : unitInterval | theta G x p = 0}) := by
  let Z : Set ℝ := Subtype.val '' {p : unitInterval | theta G x p = 0}
  have hzero : (0 : ℝ) ∈ Z := ⟨0, theta_bot G x, rfl⟩
  have hbdd : BddAbove Z := ⟨1, by rintro q ⟨p, _, rfl⟩; exact p.property.2⟩
  apply le_antisymm
  · by_contra h
    have hlt : sSup Z < criticalProb G x := lt_of_not_ge h
    obtain ⟨q, hq0, hq1⟩ := exists_between hlt
    have hq : q ∈ unitInterval :=
      ⟨(le_csSup hbdd hzero).trans hq0.le, hq1.le.trans (criticalProb_mem_Icc G x).2⟩
    have hz : theta G x ⟨q, hq⟩ = 0 :=
      theta_eq_zero_of_lt_criticalProb_holds G x ⟨q, hq⟩ hq1
    have hle : q ≤ sSup Z := le_csSup hbdd ⟨⟨q, hq⟩, hz, rfl⟩
    exact (not_lt_of_ge hle) hq0
  · apply csSup_le ⟨0, hzero⟩
    rintro q ⟨p, hp, rfl⟩
    refine le_csInf ⟨1, Or.inr rfl⟩ ?_
    rintro t (⟨ht, hpos⟩ | ht)
    · by_contra h
      have htp : (⟨t, ht⟩ : unitInterval) ≤ p := (not_le.mp h).le
      have hmono := theta_mono_holds G x htp
      rw [hp] at hmono
      exact (not_lt_of_ge hmono) hpos
    · rw [Set.mem_singleton_iff] at ht
      rw [ht]
      exact p.property.2

/-- FPPVariance's planar threshold equals the threshold in Harris's theorem. -/
theorem bondCriticalProb_eq_criticalProb :
    CurvatureVariance.bondCriticalProb 1 = criticalProb (LatticeModels.zdGraph 2) 0 := by
  rw [CurvatureVariance.bondCriticalProb, criticalProb_eq_sSup_theta_zero]
  congr 2
  ext p
  exact percolationProb_eq_zero_iff p

end AhlbergHoffman.Strict.Percolation
