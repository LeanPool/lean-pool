/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import LeanPool.LeeApex.Copies
public import Mathlib.Data.Fintype.CardEmbedding

/-! Labelled cone maps split into a base map and a choice of ordered apices.
If at least one apex is present, membership in the positive - index pool
already implies injectivity on the base. -/

@[expose] public section

noncomputable section
namespace Apex
open Finset

variable {n t : ℕ} {G : Host n}

open scoped Classical in
/-- A map sending each edge of the cone over the loose triangle to a host edge. -/
def ConeMap (G : Host n) (f : Fin 9 ⊕ Fin t → Fin n) : Prop :=
  ∀ e ∈ triangle, ∀ j, insert (f (.inr j)) (e.image fun i => f (.inl i)) ∈ G

open scoped Classical in
/-- Number of cone homomorphisms into the host. -/
def homs (G : Host n) (t : ℕ) : ℕ :=
  (univ.filter fun f : Fin 9 ⊕ Fin t → Fin n => ConeMap G f).card

open scoped Classical in
/-- Number of cone embeddings with all base and apex vertices distinct. -/
def injections (G : Host n) (t : ℕ) : ℕ :=
  (univ.filter fun f : Fin 9 ⊕ Fin t → Fin n => ConeMap G f ∧ Function.Injective f).card

open scoped Classical in
private theorem by_base (P : (Fin 9 ⊕ Fin t → Fin n) → Prop) [DecidablePred P] :
    (univ.filter P).card = ∑ f : Fin 9 → Fin n,
      Fintype.card {g : Fin t → Fin n // P (Sum.elim f g)} := by
  let e := Equiv.sumArrowEquivProdArrow (Fin 9) (Fin t) (Fin n)
  let Q (f : Fin 9 → Fin n) (g : Fin t → Fin n) := P (e.symm (f, g))
  let d : {h // P h} ≃ {p : (Fin 9 → Fin n) × (Fin t → Fin n) // Q p.1 p.2} :=
    e.subtypeEquiv fun h => by simp only [Q, Prod.mk.eta, Equiv.symm_apply_apply]
  rw [← Fintype.card_subtype, Fintype.card_congr (d.trans (Equiv.subtypeProdEquivSigmaSubtype Q)),
    Fintype.card_sigma]
  rfl

open scoped Classical in
private def hom_fibre (hu : Uniform 5 G) (f : Fin 9 → Fin n) :
    {g : Fin t → Fin n // ConeMap G (Sum.elim f g)} ≃ (Fin t → apices G 0 f) where
  toFun h j := ⟨h.val j, by
    have he : ∀ e ∈ triangle, insert (h.val j) (e.image f) ∈ G :=
      fun e he => h.property e he j
    simpa [triangle, apices, Fits, veto, Fresh, E] using he⟩
  invFun g := ⟨fun j => (g j).val, fun e he j =>
    ((mem_apices hu 0 f _).mp (g j).property).2.2 e he⟩
  left_inv _ := rfl
  right_inv _ := rfl

open scoped Classical in
private def inj_fibre (hu : Uniform 5 G) (ht : 0 < t) (f : Fin 9 → Fin n) :
    {g : Fin t → Fin n // ConeMap G (Sum.elim f g) ∧ Function.Injective (Sum.elim f g)} ≃
      (Fin t ↪ apices G 1 f) where
  toFun h := by
    have hi := Sum.elim_injective.mp h.property.2
    refine ⟨fun j => ⟨h.val j, (mem_apices hu 1 f _).mpr ⟨fun _ => hi.1, fun i => hi.2.2 i j,
      fun e he => h.property.1 e he j⟩⟩, ?_⟩
    exact fun _ _ he => hi.2.1 (congrArg Subtype.val he)
  invFun g := by
    have hm (j : Fin t) := (mem_apices hu 1 f _).mp (g j).property
    exact ⟨fun j => (g j).val, fun e he j => (hm j).2.2 e he,
      Sum.elim_injective.mpr ⟨(hm ⟨0, ht⟩).1 one_ne_zero, Subtype.val_injective.comp g.injective,
        fun i j => (hm j).2.1 i⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

open scoped Classical in
theorem homs_eq (hu : Uniform 5 G) (_ht : 0 < t) :
    homs G t = ∑ f, (apices G 0 f).card ^ t := by
  rw [homs, by_base]
  refine sum_congr rfl fun f _ => ?_
  rw [Fintype.card_congr (hom_fibre hu f), Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]

open scoped Classical in
theorem injections_eq (hu : Uniform 5 G) (ht : 0 < t) :
    injections G t = ∑ f, (apices G 1 f).card.descFactorial t := by
  rw [injections, by_base]
  refine sum_congr rfl fun f _ => ?_
  rw [Fintype.card_congr (inj_fibre hu ht f), Fintype.card_embedding_eq, Fintype.card_coe,
    Fintype.card_fin]

end Apex
