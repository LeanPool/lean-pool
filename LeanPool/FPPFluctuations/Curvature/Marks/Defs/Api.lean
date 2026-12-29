/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Marks.Defs.Boxes
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Locality, finiteness and monotonicity of the channel box changes. -/

public section

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice
open scoped NNReal

theorem walkCost_mono {ω ω' : Config 1} (h : ω ≤ ω') {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) : walkCost ω p ≤ walkCost ω' p := by
  induction p with
  | nil => exact le_rfl
  | cons hadj p ih =>
    rw [walkCost_cons, walkCost_cons]
    exact add_le_add (h _) ih

theorem strengthEvent_isLowerSet (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i₀ y₀ : ℤ) (ℓ K j : ℕ) (g : ℤ)
    (w R h : ℝ) : IsLowerSet (strengthEvent μ t L i₀ y₀ ℓ K j g w R h) := by
  intro ω' ω hle hω'
  obtain ⟨p, hp, hbox, hcost⟩ := hω'
  refine ⟨p, hp, hbox, le_trans ?_ hcost⟩
  exact sub_le_sub_right (NNReal.coe_le_coe.mpr (walkCost_mono hle p)) _

private theorem mark_walkCost_eq_of_darts {ω ω' : Config 1} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v)
    (h : ∀ d ∈ p.darts, ω ⟨d.edge, d.edge_mem⟩ = ω' ⟨d.edge, d.edge_mem⟩) :
    walkCost ω p = walkCost ω' p := by
  unfold walkCost
  congr 1
  exact List.map_congr_left h

theorem strengthEvent_congr (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i₀ y₀ : ℤ) (ℓ K j : ℕ) (g : ℤ)
    (w R h : ℝ) {ω ω' : Config 1}
    (hωω' : ∀ e ∈ edgesWithin L (candidateBox t L i₀ y₀ ℓ K j g w R), ω e = ω' e) :
    ω ∈ strengthEvent μ t L i₀ y₀ ℓ K j g w R h ↔ ω' ∈ strengthEvent μ t L i₀ y₀ ℓ K j g w R h := by
  have hcost {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
      (hp : ∀ d ∈ p.darts, (⟨d.edge, d.edge_mem⟩ : Edge 1) ∈
        edgesWithin L (candidateBox t L i₀ y₀ ℓ K j g w R)) :
      reducedCost μ t (deriv (slopeCost μ) t) ω p =
        reducedCost μ t (deriv (slopeCost μ) t) ω' p := by
    unfold reducedCost
    rw [mark_walkCost_eq_of_darts p fun d hd => hωω' _ (hp d hd)]
  constructor
  · rintro ⟨p, hp, hb, hle⟩
    exact ⟨p, hp, hb, (hcost p hb) ▸ hle⟩
  · rintro ⟨p, hp, hb, hle⟩
    exact ⟨p, hp, hb, (hcost p hb).symm ▸ hle⟩

private theorem mark_candidateBox_finite (t : ℝ) (L : ℕ) (i₀ y₀ : ℤ) (ℓ K j : ℕ) (g : ℤ)
    (w R : ℝ) : (candidateBox t L i₀ y₀ ℓ K j g w R).Finite := by
  let center (x : ℤ) : ℝ := y₀ + t * ((x - i₀ * L : ℤ) : ℝ) + g * ⌊w⌋
  let heights (x : ℤ) : Set ℤ := Set.Icc ⌈center x - R⌉ ⌊center x + R⌋
  have hfinite : (⋃ x ∈ Set.Icc (boxLo L i₀ ℓ K j) (boxHi L i₀ ℓ K j),
      vtx x '' heights x).Finite :=
    (Set.finite_Icc _ _).biUnion fun x _ => (Set.finite_Icc _ _).image (vtx x)
  refine hfinite.subset ?_
  intro v hv
  obtain ⟨hlo, hhi, habs⟩ := hv
  have hheight : (v.2 0 : ℝ) - center v.1 =
      chanOffset t L i₀ y₀ v - g * ⌊w⌋ := by
    unfold center chanOffset lineOffset cutSite vtx
    change (v.2 0 : ℝ) - (↑y₀ + t * ↑(v.1 - i₀ * (L : ℤ)) + g * ⌊w⌋) =
      (↑(v.2 0 - y₀) - 0 - t * ↑(v.1 - i₀ * (L : ℤ))) - g * ⌊w⌋
    push_cast
    ring
  have hbounds := abs_le.mp (hheight.symm ▸ habs)
  refine Set.mem_iUnion₂.mpr ⟨v.1, ⟨hlo, hhi⟩, v.2 0, ?_, ?_⟩
  · exact ⟨Int.ceil_le.mpr (by linarith only [hbounds.1]),
      Int.le_floor.mpr (by linarith only [hbounds.2])⟩
  · exact Prod.ext rfl (funext fun i => congrArg v.2 (Subsingleton.elim 0 i))

theorem finite_edgesWithin_candidateBox (t : ℝ) (L : ℕ) (_hL : 1 ≤ L) (i₀ y₀ : ℤ) (ℓ K j : ℕ) (g :
  ℤ)
    (w R : ℝ) : (edgesWithin L (candidateBox t L i₀ y₀ ℓ K j g w R)).Finite := by
  let V := candidateBox t L i₀ y₀ ℓ K j g w R
  have hV : V.Finite := mark_candidateBox_finite t L i₀ y₀ ℓ K j g w R
  let pairEdge (p : Vertex 1 × Vertex 1) := Sym2.mk p.1 p.2
  have hfinite := (hV.prod hV).image pairEdge
  refine (hfinite.preimage Subtype.val_injective.injOn).subset ?_
  intro e he
  change (e : Sym2 (Vertex 1)) ∈ pairEdge '' (V ×ˢ V)
  have he' : ∀ v ∈ (e : Sym2 (Vertex 1)), v ∈ V := he.2
  generalize heq : (e : Sym2 (Vertex 1)) = s at he' ⊢
  induction s using Sym2.ind with
  | mk u v =>
    exact ⟨(u, v), ⟨he' _ (Sym2.mem_mk_left _ _), he' _ (Sym2.mem_mk_right _ _)⟩, rfl⟩

theorem gluedField_apply_of_mem (t : ℝ) (L : ℕ) (i₀ y₀ : ℤ) (ℓ K : ℕ) (w R : ℝ) (ω : Config 1)
    (ω' : ℕ × ℤ × Fin 2 → Config 1) (A : Finset (ℕ × ℤ × Fin 2))
    (hA : (A : Set (ℕ × ℤ × Fin 2)).PairwiseDisjoint
      (fun c => edgesWithin L (candidateBox t L i₀ y₀ ℓ K c.1 c.2.1 w R)))
    {c : ℕ × ℤ × Fin 2} (hc : c ∈ A) {e : Edge 1}
    (he : e ∈ edgesWithin L (candidateBox t L i₀ y₀ ℓ K c.1 c.2.1 w R)) :
    gluedField t L i₀ y₀ ℓ K w R ω ω' A e = ω' c e := by
  classical
  have h : ∃ c ∈ A, e ∈ edgesWithin L (candidateBox t L i₀ y₀ ℓ K c.1 c.2.1 w R) :=
    ⟨c, hc, he⟩
  simp only [gluedField, dite_eq_left h]
  have hchoose : h.choose = c := by
    by_contra hne
    exact Set.disjoint_left.mp (hA h.choose_spec.1 hc hne) h.choose_spec.2 he
  rw [hchoose]

theorem gluedField_apply_of_notMem (t : ℝ) (L : ℕ) (i₀ y₀ : ℤ) (ℓ K : ℕ) (w R : ℝ) (ω : Config 1)
    (ω' : ℕ × ℤ × Fin 2 → Config 1) (A : Finset (ℕ × ℤ × Fin 2)) {e : Edge 1}
    (he : ∀ c ∈ A, e ∉ edgesWithin L (candidateBox t L i₀ y₀ ℓ K c.1 c.2.1 w R)) :
    gluedField t L i₀ y₀ ℓ K w R ω ω' A e = ω e := by
  classical
  unfold gluedField
  exact dite_eq_right (fun ⟨c, hc, hce⟩ => he c hc hce)

end FPPCurvature
