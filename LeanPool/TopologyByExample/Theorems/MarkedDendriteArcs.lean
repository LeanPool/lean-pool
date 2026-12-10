/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.DenseIntervalHomeomorphisms
public import LeanPool.TopologyByExample.Theorems.FiniteArcCovers

/-!
# Matching prescribed countable sets along arcs

A set meeting every nondegenerate subcontinuum meets every open subarc.
Consequently its inverse image along an embedded interval is dense, even
after both endpoints are removed. A countable set of prescribed interior
parameters can be augmented to a countable dense set and carried into these
ports by an endpoint-preserving homeomorphism.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology unitInterval

namespace TopologyByExample.DendriteTheory

variable {X : Type*} [TopologicalSpace X]

/-- A set meets every nondegenerate compact connected subset. -/
def MeetsSubcontinua (P : Set X) : Prop :=
  ∀ C : Set X, IsCompact C → IsPreconnected C → ¬C.Subsingleton → (C ∩ P).Nonempty

/-- The interior ports of an embedded interval are dense in the whole interval. -/
theorem MeetsSubcontinua.dense_arc_preimage {P : Set X} (hP : MeetsSubcontinua P)
    (f : C(I, X)) (hf : Function.Injective f) : Dense (f ⁻¹' P ∩ Ioo 0 1) := by
  apply dense_iff_exists_between.mpr
  intro a b hab
  obtain ⟨u, hau, hub⟩ := exists_between hab
  obtain ⟨v, huv, hvb⟩ := exists_between hub
  have hnon : ¬(f '' Icc u v).Subsingleton := by
    intro hs
    have he := hf (hs (mem_image_of_mem f (left_mem_Icc.mpr huv.le))
      (mem_image_of_mem f (right_mem_Icc.mpr huv.le)))
    exact (ne_of_lt huv) he
  obtain ⟨x, ⟨t, ht, rfl⟩, hxP⟩ := hP (f '' Icc u v)
    (isCompact_Icc.image f.continuous) (isPreconnected_Icc.image f f.continuous.continuousOn)
      hnon
  have hat : a < t := hau.trans_le ht.1
  have htb : t < b := ht.2.trans_lt hvb
  exact ⟨t, ⟨hxP, lt_of_le_of_lt a.property.1 hat,
    lt_of_lt_of_le htb b.property.2⟩, hat, htb⟩

/-- Prescribed countably many interior parameters can all be mapped to ports. -/
theorem MeetsSubcontinua.exists_arc_reparametrization {P : Set X}
    (hP : MeetsSubcontinua P) (hPc : P.Countable) (f : C(I, X))
    (hf : Function.Injective f) {D : Set I} (hD : D.Countable)
    (hDint : D ⊆ Ioo 0 1) :
    ∃ e : I ≃ₜ I, e 0 = 0 ∧ e 1 = 1 ∧ ∀ t ∈ D, f (e t) ∈ P := by
  obtain ⟨Q, hQc, hQd⟩ := TopologicalSpace.exists_countable_dense I
  let E := Q ∩ Ioo (0 : I) 1
  have hEd : Dense E := by
    apply dense_iff_exists_between.mpr
    intro a b hab
    obtain ⟨t, ht, hat, htb⟩ := hQd.exists_between hab
    exact ⟨t, ⟨ht, lt_of_le_of_lt a.property.1 hat,
      lt_of_lt_of_le htb b.property.2⟩, hat, htb⟩
  obtain ⟨e, he0, he1, he⟩ := exists_interval_homeomorph_countable_dense
    (hD.union (hQc.mono inter_subset_left))
    ((hPc.preimage hf).mono inter_subset_left) (hEd.mono subset_union_right)
    (hP.dense_arc_preimage f hf)
    (fun t ht ↦ ht.elim (fun ht ↦ hDint ht) (fun ht ↦ ht.2))
    (fun _ ht ↦ ht.2)
  refine ⟨e, he0, he1, ?_⟩
  intro t ht
  have ht' : e t ∈ f ⁻¹' P ∩ Ioo 0 1 := he ▸ mem_image_of_mem e (Or.inl ht)
  exact ht'.1

end TopologyByExample.DendriteTheory
