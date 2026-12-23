/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Basic.ProblemCarrier
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Paper.Pure.PureEq.UnitBump
public import Mathlib.MeasureTheory.VectorMeasure.Operations
import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
import LeanPool.SolaUnique.Paper.Pure.PureEq.UnitBump.Spec
import Mathlib.Order.Disjointed

/-! # Pure: Eq Jh -/

public section

open MeasureTheory Set Topology
open scoped BigOperators

namespace PLaplace.Paper

/-- `eq:Jh`: for a positive scale `h`, choose a finite Borel partition
of the closure, nearby interior centers, and unit bumps supported in the corresponding
interior balls. The choices specify the same summation formula for every input measure.
The pushforward along `Subtype.val` evaluates each cell on the measure extended by zero
from its carrier. The Neumann carrier gives the formula for all measures on the closure. -/
noncomputable def smoothMeasureDiscretization {n : ℕ}
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (h : ℝ) (hh : 0 < h) :
    { J : (P : Problem) → SignedMeasure ↥(P.carrier Ω) → (Fin n → ℝ) → ℝ //
      ∃ (I : ℕ) (E : Fin I → Set (Fin n → ℝ)) (y : Fin I → Ω)
        (ρ : Fin I → (Fin n → ℝ) → ℝ),
        (⋃ i, E i) = closure (Ω : Set (Fin n → ℝ)) ∧
        Pairwise (Function.onFun Disjoint E) ∧
        (∀ i, (E i).Nonempty ∧ MeasurableSet (E i) ∧
          (∀ x ∈ E i, ∀ z ∈ E i, len (x - z) ≤ h) ∧
          (∃ z ∈ E i, len ((y i : Fin n → ℝ) - z) < h) ∧
          IsUnitBump Ω (ρ i) ∧ tsupport (ρ i) ⊆ (euclidBall (y i).val h : Set (Fin n → ℝ))) ∧
        ∀ (P : Problem) (α : SignedMeasure ↥(P.carrier Ω)) (x : Fin n → ℝ),
          J P α x = ∑ i, (α.map Subtype.val) (E i) * ρ i x } := by
  classical
  refine Classical.choice ?_
  let K := closure (Ω : Set (Fin n → ℝ))
  let U (y : Ω) : Set (Fin n → ℝ) := (euclidBall y.val (h / 2) : Set (Fin n → ℝ))
  have hopen (y : Ω) : IsOpen (U y) := (euclidBall y.val (h / 2)).isOpen
  have hcover : K ⊆ ⋃ y, U y := by
    intro x hx
    have hball : x ∈ (euclidBall x (h / 2) : Set (Fin n → ℝ)) := by
      change len (x - x) < h / 2
      simpa only [sub_self, len_zero] using half_pos hh
    obtain ⟨y, hy⟩ := mem_closure_iff_nhds'.1 hx _
      ((euclidBall x (h / 2)).isOpen.mem_nhds hball)
    apply mem_iUnion.2 ⟨y, ?_⟩
    change len (x - y.val) < h / 2
    rw [len_sub_comm]
    exact hy
  obtain ⟨s, hs⟩ := hΩ.isCompact_closure.elim_finite_subcover U hopen hcover
  let centers : Fin (Fintype.card ↥s) ≃ ↥s := (Fintype.equivFin ↥s).symm
  let V (i : Fin (Fintype.card ↥s)) : Set (Fin n → ℝ) := K ∩ U (centers i).val
  let D := disjointed V
  have hDsubset (i : Fin (Fintype.card ↥s)) : D i ⊆ V i := disjointed_subset V i
  have hDcover : (⋃ i, D i) = K := by
    rw [iUnion_disjointed]
    apply Subset.antisymm
    · exact iUnion_subset fun _ => inter_subset_left
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hs hx)
      exact mem_iUnion.2 ⟨centers.symm ⟨y, hy⟩, hx, by simpa using hxy⟩
  have hDmeas (i : Fin (Fintype.card ↥s)) : MeasurableSet (D i) := by
    rw [show D i = V i ∩ (⋂ j < i, (V j)ᶜ) from disjointed_eq_inter_compl V i]
    exact (isClosed_closure.measurableSet.inter (hopen (centers i).val).measurableSet).inter
      (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        (isClosed_closure.measurableSet.inter (hopen (centers j).val).measurableSet).compl)
  let A := {i // (D i).Nonempty}
  let e : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
  let E (i : Fin (Fintype.card A)) := D (e i).val
  let y (i : Fin (Fintype.card A)) : Ω := (centers (e i).val).val
  have hEcover : (⋃ i, E i) = K := by
    rw [← hDcover]
    apply Subset.antisymm
    · exact iUnion_subset fun i => subset_iUnion D (e i).val
    · intro x hx
      obtain ⟨i, hxi⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨e.symm ⟨i, x, hxi⟩, by simpa [E] using hxi⟩
  have hbump (i : Fin (Fintype.card A)) :
      ∃ ρ : (Fin n → ℝ) → ℝ, IsUnitBump Ω ρ ∧ tsupport ρ ⊆ (euclidBall (y i).val h : Set (Fin n
          → ℝ)) := by
    let W := Ω ⊓ euclidBall (y i).val h
    have hy : (y i : Fin n → ℝ) ∈ (W : Set (Fin n → ℝ)) := by
      refine ⟨(y i).property, ?_⟩
      change len ((y i : Fin n → ℝ) - (y i : Fin n → ℝ)) < h
      simpa only [sub_self, len_zero] using hh
    obtain ⟨ρ, hdiff, hcompact, hsupp, hnonneg, hint⟩ := exists_isUnitBump W ⟨y i, hy⟩
    have hsuppΩ : tsupport ρ ⊆ (Ω : Set (Fin n → ℝ)) := fun x hx => (hsupp hx).1
    refine ⟨ρ, ⟨hdiff, hcompact, hsuppΩ, hnonneg, ?_⟩, fun x hx => (hsupp hx).2⟩
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hsuppΩ h)))]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hsupp h)))] at hint
    exact hint
  choose ρ hρ using hbump
  refine ⟨⟨fun P α x => ∑ i, (α.map Subtype.val) (E i) * ρ i x,
    ⟨Fintype.card A, E, y, ρ, hEcover, ?_, ?_, fun _ _ _ => rfl⟩⟩⟩
  · intro i j hij
    apply disjoint_disjointed V
    intro he
    exact hij (e.injective (Subtype.ext he))
  · intro i
    have hEi : (E i).Nonempty := (e i).property
    have hsmall {z : Fin n → ℝ} (hz : z ∈ E i) : len (z - (y i : Fin n → ℝ)) < h / 2 :=
      (hDsubset (e i).val hz).2
    refine ⟨hEi, hDmeas (e i).val, ?_, ?_, hρ i⟩
    · intro x hx z hz
      have hzx : len ((y i : Fin n → ℝ) - z) < h / 2 := by
        rw [len_sub_comm]
        exact hsmall hz
      calc
        len (x - z) = len ((x - (y i : Fin n → ℝ)) + ((y i : Fin n → ℝ) - z)) := by
          congr 1
          abel
        _ ≤ len (x - (y i : Fin n → ℝ)) + len ((y i : Fin n → ℝ) - z) := len_add_le _ _
        _ ≤ h := by linarith [hsmall hx, hzx]
    · obtain ⟨z, hz⟩ := hEi
      refine ⟨z, hz, ?_⟩
      rw [len_sub_comm]
      exact (hsmall hz).trans (half_lt_self hh)

end PLaplace.Paper

end
