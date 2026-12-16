/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegLocal.Defs
public import LeanPool.FPPFluctuations.Lattice.RegStop.Count
import LeanPool.FPPFluctuations.Lattice.RegLocal.Geometry

/-! # Cells and disjoint strict witnesses

The mesh is attached to the vertices of the finite partition. Bad pieces
witness the strict local tests using their own edge finsets.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open CurvatureVariance.Infra.FPP
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

private theorem regStop_cell_index_bound {i j : ℤ} {u v w R : ℝ} (hw : 0 < w)
    (hu : u ∈ Ico ((i : ℝ) * w) (((i : ℝ) + 1) * w))
    (hv : v ∈ Ico ((j : ℝ) * w) (((j : ℝ) + 1) * w))
    (hd : |v - u| ≤ R * w) :
    |(j : ℝ) - i| ≤ 1 + R := by
  obtain ⟨hl, hr⟩ := abs_le.mp hd
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h : (-(1 + R) - ((j : ℝ) - i)) * w ≤ 0 :=
      by linarith only [hu.1, hv.2, hl]
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_left h hw)
  · have h : ((j : ℝ) - i - (1 + R)) * w ≤ 0 :=
      by linarith only [hv.1, hu.2, hr]
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_left h hw)

private theorem regStop_cell_step {μ : PtNorm 1} {t θ D : ℝ} {m : ℕ}
    (hm : 0 < (m : ℝ)) (hq : 0 < scaleR μ m t) (hθ : 0 < θ)
    {x y : Vertex 1} {c d : ℤ × ℤ}
    (hx : regInCell m μ t θ c x) (hy : regInCell m μ t θ d y)
    (h₁ : |regStopDx x y| ≤ m)
    (h₂ : |regTransverse t x y| ≤ (D + 1) * scaleR μ m t ^ 2) :
    |(d.1 : ℝ) - c.1| ≤ 1 + 1 / θ ∧ |(d.2 : ℝ) - c.2| ≤ 1 + (D + 1) / θ := by
  refine ⟨regStop_cell_index_bound (mul_pos hm hθ) hx.1 hy.1 ?_,
    regStop_cell_index_bound (mul_pos (sq_pos_of_pos hq) hθ) hx.2 hy.2 ?_⟩
  · change |regStopDx x y| ≤ 1 / θ * ((m : ℝ) * θ)
    rwa [show 1 / θ * ((m : ℝ) * θ) = m by field_simp]
  · rw [show regTransverse t 0 y - regTransverse t 0 x = regTransverse t x y by
      rw [regLocal_transverse_add t 0 x y, add_sub_cancel_left]]
    convert h₂ using 1
    field_simp

variable {μ : PtNorm 1} {t b D θ : ℝ} {ω : Config 1} {m : ℕ}
  {x y : Vertex 1} {p : (latticeGraph 1).Walk x y}

local notation "Q" => scaleR μ m t
local notation "A" => D ^ (4 / 5 : ℝ) * Q

private theorem regStop_bad_witness
    (T : RegStopPartition μ t b ω m D (Q ^ 2) A p) (hA : 0 < A)
    (l : Fin T.size) (hl : regStopBad T l) {c : ℤ × ℤ}
    (hc : regInCell m μ t θ c (T.site l.castSucc)) :
    ∃ β : ℝ, (walkEdgeFinset (T.piece l), β) ∈ regCheapWitnesses μ t b θ D m c ∧
      ∑ e ∈ walkEdgeFinset (T.piece l), (ω e : ℝ) < β := by
  classical
  let u := T.site l.castSucc
  let v := T.site l.succ
  let γ := T.piece l
  have hn := walkCost_eq_sum_walkEdgeFinset ω γ (T.isPath l)
  have hw (β : ℝ)
      (ht : β = regLinear μ t b u v - (D ^ (4 / 5 : ℝ) / 2) * Q ∨
        (regStopSide t (Q ^ 2) D m u v ∧ β = regLinear μ t b u v + 10 * D ^ (4 / 5 : ℝ) * Q)) :
      (walkEdgeFinset γ, β) ∈ regCheapWitnesses μ t b θ D m c :=
    ⟨u, v, γ, T.isPath l, hc, T.longitudinal l, T.transverse l, rfl, ht⟩
  rcases hl with hneg | ⟨hs, hcheap⟩
  · refine ⟨_, hw _ (Or.inl rfl), ?_⟩
    rw [← hn]
    change (walkCost ω γ : ℝ) - regLinear μ t b u v ≤ -A at hneg
    linarith only [hneg, hA, show (D ^ (4 / 5 : ℝ) / 2) * Q = A / 2 by ring]
  · refine ⟨_, hw _ (Or.inr ⟨hs, rfl⟩), ?_⟩
    rw [← hn]
    change (walkCost ω γ : ℝ) - regLinear μ t b u v < 10 * A at hcheap
    linarith only [hcheap, show 10 * D ^ (4 / 5 : ℝ) * Q = 10 * A by ring]

/-- Every bad piece gives a strict local witness and their edge sets are disjoint. -/
theorem regStop_partition_witnesses
    (T : RegStopPartition μ t b ω m D (Q ^ 2) A p)
    (hm : 0 < (m : ℝ)) (hq : 0 < Q) (hθ : 0 < θ) (hA : 0 < A) :
    ∃ cells : Fin (T.size + 1) → ℤ × ℤ,
      regInCell m μ t θ (cells 0) x ∧
      (∀ l : Fin T.size,
        |((cells l.succ).1 : ℝ) - (cells l.castSucc).1| ≤ 1 + 1 / θ ∧
        |((cells l.succ).2 : ℝ) - (cells l.castSucc).2| ≤ 1 + (D + 1) / θ) ∧
      ω ∈ disjointWitnessEvent (fun l : Fin (regStopBadIndices T).card =>
        regCheapWitnesses μ t b θ D m
          (cells (((regStopBadIndices T).orderIsoOfFin rfl l).val).castSucc)) := by
  classical
  let cells (l : Fin (T.size + 1)) :=
    (⌊((T.site l).1 : ℝ) / (m * θ)⌋, ⌊regTransverse t 0 (T.site l) / (Q ^ 2 * θ)⌋)
  have hc (l : Fin (T.size + 1)) : regInCell m μ t θ (cells l) (T.site l) :=
    regLocal_mem_floor_cell m μ t θ (T.site l) hm hq hθ
  have hfirst := hc 0
  rw [T.first] at hfirst
  refine ⟨cells, hfirst, fun l => regStop_cell_step hm hq hθ
    (hc l.castSucc) (hc l.succ) (T.longitudinal l) (T.transverse l), ?_⟩
  let J := regStopBadIndices T
  let index (l : Fin J.card) : Fin T.size := (J.orderIsoOfFin rfl l).val
  have hi (l : Fin J.card) : regStopBad T (index l) :=
    (regStop_mem_badIndices T _).mp (J.orderIsoOfFin rfl l).property
  have hβ (l : Fin J.card) := regStop_bad_witness T hA (index l) (hi l) (hc (index l).castSucc)
  choose β hmem hcost using hβ
  refine ⟨fun l => (walkEdgeFinset (T.piece (index l)), β l), hmem, ?_, hcost⟩
  intro l r hlr
  apply T.disjoint
  intro he
  apply hlr
  apply (J.orderIsoOfFin rfl).injective
  exact Subtype.ext he

end FPPLattice
