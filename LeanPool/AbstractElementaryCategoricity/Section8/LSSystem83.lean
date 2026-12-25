/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section2.FiniteHull
public import LeanPool.AbstractElementaryCategoricity.Section2.Results

/-!
# Lemma 8.3: a coherent finite-subset Löwenheim–Skolem system

Port of `AEC.Section2.FiniteHull` (the hull recursion on finite subsets of `Fin n`) to finite
subsets of an arbitrary index type: for `M ∈ K` and `base : α → M`, strong submodels `N_s`
for nonempty finite `s ⊆ α`, containing `base '' s`, of size at most `LS(K)`, with strong
factor maps `N_t → N_s` for `t ⊊ s`.  This is the directed system behind the LS witness
expansion (`infra_83_vertex_ls_expansion`).
-/

@[expose] public section

namespace AEC
namespace LS83

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}}

variable {M : Model K.τ} (ch : ∀ A : Set M.carrier, ChosenHull K M A)

/-- The nonempty subsets of `s` of strictly smaller cardinality. -/
def properSubs {α : Type u} (s : Finset α) : Finset (Finset α) :=
  s.powerset.filter fun t => t.Nonempty ∧ t.card < s.card

theorem mem_properSubs {α : Type u} {s t : Finset α} :
    t ∈ properSubs s ↔ t ⊆ s ∧ t.Nonempty ∧ t.card < s.card := by
  classical
  simp [properSubs, Finset.mem_filter, Finset.mem_powerset]

variable {α : Type u} (base : α → M.carrier)

/-- The displayed elements of `s`. -/
def displayed (s : {t : Finset α // t.Nonempty}) : Set M.carrier :=
  base '' (s.val : Set α)

/-- The ranges of the hulls of the nonempty proper subsets of `s`. -/
def lowerRanges (s : {t : Finset α // t.Nonempty})
    (rec : ∀ t : {t : Finset α // t.Nonempty}, t.val.card < s.val.card →
      Σ A : Set M.carrier, ChosenHull K M A) : Set M.carrier :=
  Set.iUnion fun t : ULift.{u} ↥(properSubs s.val) =>
    let ht := mem_properSubs.mp t.down.property
    Set.range (rec ⟨t.down.val, ht.2.1⟩ ht.2.2).2.incl

/-- One step of the hull recursion: the displayed elements of `s`, together with the ranges
of the hulls of its nonempty proper subsets. -/
noncomputable def subHullStep (s : {t : Finset α // t.Nonempty})
    (rec : ∀ t : {t : Finset α // t.Nonempty}, t.val.card < s.val.card →
      Σ A : Set M.carrier, ChosenHull K M A) :
    Σ A : Set M.carrier, ChosenHull K M A :=
  ⟨displayed base s ∪ lowerRanges s rec, ch (displayed base s ∪ lowerRanges s rec)⟩

theorem cardRel_wf :
    WellFounded (fun a b : {t : Finset α // t.Nonempty} => a.val.card < b.val.card) :=
  InvImage.wf (fun s : {t : Finset α // t.Nonempty} => s.val.card) Nat.lt_wfRel.wf

/-- Hulls of the nonempty subsets of a finite set of displayed elements, built by recursion
on the size of the subset. -/
noncomputable def subHull :
    (s : {t : Finset α // t.Nonempty}) → Σ A : Set M.carrier, ChosenHull K M A :=
  WellFounded.fix cardRel_wf (subHullStep ch base)

theorem subHull_eq (s : {t : Finset α // t.Nonempty}) :
    subHull ch base s =
      subHullStep ch base s fun t _ => subHull ch base t :=
  WellFounded.fix_eq _ _ _

/-- The strong submodel assigned to a nonempty finite set of displayed elements. -/
noncomputable def subModel (s : {t : Finset α // t.Nonempty}) : Model K.τ :=
  (subHull ch base s).2.obj

/-- Embed the nonempty finite support back into the ambient order. -/
noncomputable def subIncl (s : {t : Finset α // t.Nonempty}) :
    Language.Embedding K.τ (subModel ch base s).carrier M.carrier :=
  (subHull ch base s).2.incl

theorem subModel_mem (s : {t : Finset α // t.Nonempty}) :
    K.Mem (subModel ch base s) :=
  (subHull ch base s).2.mem

theorem subIncl_strong (s : {t : Finset α // t.Nonempty}) :
    K.Strong (subIncl ch base s) :=
  (subHull ch base s).2.strong

theorem subIncl_covers (s : {t : Finset α // t.Nonempty})
    {a : M.carrier} (ha : a ∈ (subHull ch base s).1) :
    ∃ x, subIncl ch base s x = a :=
  (subHull ch base s).2.covers a ha

/-- A smaller hull sits inside a larger one. The two inclusions into `M` determine the
factor, and coherence makes that factor strong. -/
noncomputable def subInclFactor
    (t s : {t : Finset α // t.Nonempty})
    (hsub : t.val ⊆ s.val) (hlt : t.val.card < s.val.card) :
    Language.Embedding K.τ (subModel ch base t).carrier (subModel ch base s).carrier :=
  factorEmbedding (subIncl ch base t) (subIncl ch base s) fun x => by
    have htmem : t.val ∈ properSubs s.val := mem_properSubs.mpr ⟨hsub, t.property, hlt⟩
    have hrange : subIncl ch base t x ∈ (subHull ch base s).1 := by
      rw [subHull_eq ch base s]
      refine Or.inr ?_
      refine Set.mem_iUnion.mpr ?_
      refine ⟨ULift.up ⟨t.val, htmem⟩, ?_⟩
      exact ⟨x, rfl⟩
    exact subIncl_covers ch base s hrange

theorem subInclFactor_comp (t s : {t : Finset α // t.Nonempty})
    (hsub : t.val ⊆ s.val) (hlt : t.val.card < s.val.card) :
    (subIncl ch base s).comp (subInclFactor ch base t s hsub hlt) = subIncl ch base t :=
  factorEmbedding_comp _ _ _


/-- Finitely many smaller hulls, each of size at most `LS(K)`, still have size at most `LS(K)`. -/
theorem subModel_card (s : {t : Finset α // t.Nonempty}) :
    Model.card (subModel ch base s) ≤ ls K := by
  refine WellFounded.induction
    (C := fun s => Model.card (subModel ch base s) ≤ ls K) cardRel_wf s ?_
  intro s ih
  have hall : aleph0 ≤ ls K := (isLSBound_ls K).1
  have hle : Model.card (subModel ch base s) ≤ mk (subHull ch base s).1 + ls K :=
    (subHull ch base s).2.card_le
  have hA : mk (subHull ch base s).1 ≤ ls K := by
    rw [subHull_eq ch base s]
    have hset :
        (subHullStep ch base s (fun t _ => subHull ch base t)).1 =
          displayed base s ∪ lowerRanges s (fun t _ => subHull ch base t) := rfl
    rw [hset]
    refine (mk_union_le _ _).trans ?_
    have himg : mk (displayed base s) ≤ ls K := by
      have hfin : (displayed base s).Finite := (s.val.finite_toSet).image base
      exact (mk_le_aleph0_iff.mpr hfin.countable).trans hall
    let recs : ∀ t : {t : Finset α // t.Nonempty}, t.val.card < s.val.card →
        Σ A : Set M.carrier, ChosenHull K M A := fun t _ => subHull ch base t
    have hpieces : mk (lowerRanges s recs) ≤ ls K := by
      let pieceSet : ULift.{u} ↥(properSubs s.val) → Set M.carrier := fun t =>
        let ht := mem_properSubs.mp t.down.property
        Set.range (recs ⟨t.down.val, ht.2.1⟩ ht.2.2).2.incl
      have hunion : lowerRanges s recs = Set.iUnion pieceSet := rfl
      rw [hunion]
      refine (mk_iUnion_le pieceSet).trans ?_
      have hone (t : ULift.{u} ↥(properSubs s.val)) : #(pieceSet t) ≤ ls K := by
        unfold pieceSet
        let ht := mem_properSubs.mp t.down.property
        refine mk_range_le.trans ?_
        exact ih ⟨t.down.val, ht.2.1⟩ ht.2.2
      have hsup : (⨆ t, #(pieceSet t)) ≤ ls K := ciSup_le' hone
      refine (mul_le_mul' mk_le_aleph0 hsup).trans ?_
      rw [aleph0_mul_eq hall]
    exact (add_le_add himg hpieces).trans <| by
      rw [add_eq_max hall, max_self]
  calc Model.card (subModel ch base s)
      ≤ mk (subHull ch base s).1 + ls K := hle
    _ = ls K + mk (subHull ch base s).1 := add_comm _ _
    _ = max (ls K) (mk (subHull ch base s).1) := add_eq_max hall
    _ = ls K := max_eq_left hA


theorem mem_of_ch (ch : ∀ A : Set M.carrier, ChosenHull K M A) : K.Mem M :=
  K.strong_mem_cod _ (ch ∅).strong

section System

variable {α : Type u} (base : α → M.carrier)

theorem subIncl_covers_sub (t s : {t : Finset α // t.Nonempty}) (hts : t.val ⊆ s.val)
    (x : (subModel ch base t).carrier) : ∃ y, subIncl ch base s y = subIncl ch base t x := by
  by_cases hlt : t.val.card < s.val.card
  · exact ⟨subInclFactor ch base t s hts hlt x,
      congrFun (congrArg (⇑) (subInclFactor_comp ch base t s hts hlt)) x⟩
  · have hst : t = s := Subtype.ext (Finset.eq_of_subset_of_card_le hts (not_lt.mp hlt))
    subst hst
    exact ⟨x, rfl⟩

/-- The maps of the finite-subset system. -/
noncomputable def sysMap (t s : {t : Finset α // t.Nonempty}) (hts : t.val ⊆ s.val) :
    (subModel ch base t).carrier ↪[K.τ] (subModel ch base s).carrier :=
  factorEmbedding (subIncl ch base t) (subIncl ch base s) (subIncl_covers_sub ch base t s hts)

theorem sysMap_spec (t s : {t : Finset α // t.Nonempty}) (hts : t.val ⊆ s.val) (x) :
    subIncl ch base s (sysMap ch base t s hts x) = subIncl ch base t x :=
  congrFun (congrArg (⇑) (factorEmbedding_comp _ _ (subIncl_covers_sub ch base t s hts))) x


end System

/-- **Directed covers are strong.**  If a model `A` embedded in `N ∈ K` is covered by the
images of a directed system of models of `K` with strong maps, each strong in `N` through
`A`, then `A` is strong in `N` (Lemma 2.1 and isomorphism invariance).  This turns the
directed LS system into strongness of the closure under the witness functions. -/
theorem strong_of_directed_cover (S : DirectedSystem K.τ) (hmem : ∀ i, K.Mem (S.obj i))
    (hstrong : ∀ {i j} (hij : S.rel i j), K.Strong (S.map hij)) {A N : Model K.τ}
    (hN : K.Mem N) (incl : A.carrier ↪[K.τ] N.carrier)
    (g : ∀ i, (S.obj i).carrier ↪[K.τ] A.carrier)
    (hg : ∀ i, K.Strong (incl.comp (g i)))
    (hcompat : ∀ {i j} (hij : S.rel i j), (g j).comp (S.map hij) = g i)
    (hcover : ∀ a, ∃ i y, g i y = a) : K.Strong incl := by
  obtain ⟨L, hL, hcanon, huniv⟩ := lemma_2_1 K S hmem hstrong
  obtain ⟨f, hf, hfc⟩ := huniv N (fun i => incl.comp (g i)) hN hg (fun {i j} hij => by
    rw [Language.Embedding.comp_assoc, hcompat hij])
  have hrange : ∀ a, ∃ y, f y = incl a := fun a => by
    obtain ⟨i, y, rfl⟩ := hcover a
    exact ⟨L.canon i y, by
      have := congrFun (congrArg (⇑) (hfc i)) y
      simpa using this⟩
  let φ := factorEmbedding incl f hrange
  have hφ : f.comp φ = incl := factorEmbedding_comp incl f hrange
  have hsurj : Function.Surjective φ := fun x => by
    obtain ⟨i, y, rfl⟩ := L.joint x
    refine ⟨g i y, f.injective ?_⟩
    have h1 := congrFun (congrArg (⇑) hφ) (g i y)
    have h2 := congrFun (congrArg (⇑) (hfc i)) y
    simp only [Language.Embedding.comp_apply] at h1 h2
    rw [h1, h2]
  let e : A.carrier ≃[K.τ] L.obj.carrier :=
    { toEquiv := Equiv.ofBijective φ ⟨φ.injective, hsurj⟩
      map_fun' := fun F x => φ.map_fun F x
      map_rel' := fun r x => φ.map_rel r x }
  have hA : K.Mem A := K.iso_closed ⟨e.symm⟩ hL
  have he : K.Strong e.toEmbedding :=
    K.transport_strong (Language.Embedding.refl K.τ _) e (K.strong_refl _ hA)
  have : incl = f.comp e.toEmbedding := by
    rw [← hφ]; rfl
  rw [this]
  exact K.strong_trans _ _ he hf


end LS83
end AEC
