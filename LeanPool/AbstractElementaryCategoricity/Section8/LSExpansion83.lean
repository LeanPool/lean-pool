/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.LSSystem83
public import LeanPool.AbstractElementaryCategoricity.Section8.HullReduct83
public import LeanPool.AbstractElementaryCategoricity.Section2.Enumeration

/-!
# Lemma 8.3: the LS witness expansion

For `M ∈ K` we expand `M` by `LS(K)`-many functions of every positive arity (the witness
language `lsW K`, indexed by `Enum K`): on a tuple `x` the witness functions enumerate the LS
hull `N_s` of the finite set `s` of entries of `x` (`AEC.LS83.subModel`).  A nonempty subset
closed under the witness functions contains every such hull, so by the directed-cover
argument (`LS83.strong_of_directed_cover`) its reduct is a strong submodel.
-/

@[expose] public section

namespace AEC
namespace LS83

universe u

open FirstOrder FirstOrder.Language Cardinal

variable {K : AbstractElementaryClass.{u}}

/-- The LS witness language: `LS(K)`-many function symbols of each positive arity. -/
def lsW (K : AbstractElementaryClass.{u}) : Language.{u, u} where
  Functions n := match n with
    | 0 => PEmpty
    | _ + 1 => Enum K
  Relations _ := PEmpty

/-- The expanded language `τ(K) + lsW K`. -/
abbrev lsLang (K : AbstractElementaryClass.{u}) : Language.{u, u} := K.τ.sum (lsW K)


section Pull

variable {M : Model K.τ} (ch : ∀ A : Set M.carrier, ChosenHull K M A)
variable {A : Model K.τ} (incl : A.carrier ↪[K.τ] M.carrier)

/-- The image in `M` of a nonempty finite set of elements of `A`. -/
def mapS (t : {t : Finset A.carrier // t.Nonempty}) : {t : Finset M.carrier // t.Nonempty} :=
  ⟨t.val.map incl.toEmbedding, t.property.map⟩

theorem mapS_mono {t s : {t : Finset A.carrier // t.Nonempty}} (h : t.val ⊆ s.val) :
    (mapS incl t).val ⊆ (mapS incl s).val :=
  Finset.map_subset_map.mpr h

/-- The `M`-indexed LS system pulled back to the nonempty finite subsets of `A`. -/
noncomputable def pullSystem [Nonempty A.carrier] : DirectedSystem K.τ where
  ι := {t : Finset A.carrier // t.Nonempty}
  nonempty := ⟨⟨{Classical.arbitrary A.carrier}, Finset.singleton_nonempty _⟩⟩
  rel t s := t.val ⊆ s.val
  refl t := Finset.Subset.refl _
  trans h h' := h.trans h'
  directed t s := by
    classical
    exact ⟨⟨t.val ∪ s.val, t.property.mono Finset.subset_union_left⟩,
      Finset.subset_union_left, Finset.subset_union_right⟩
  obj t := subModel ch id (mapS incl t)
  map {t s} h := sysMap ch id (mapS incl t) (mapS incl s)
    (show (mapS incl t).val ⊆ (mapS incl s).val from Finset.map_subset_map.mpr h)
  map_refl t := by
    ext x
    exact (subIncl ch id _).injective (sysMap_spec ch id _ _ _ x)
  map_trans {t s r} h h' := by
    ext x
    apply (subIncl ch id (mapS incl r)).injective
    rw [sysMap_spec]
    simp only [Language.Embedding.comp_apply]
    rw [sysMap_spec, sysMap_spec]

theorem pullSystem_strong [Nonempty A.carrier] {t s : (pullSystem ch incl).ι}
    (h : (pullSystem ch incl).rel t s) : K.Strong ((pullSystem ch incl).map h) :=
  K.coherence _ (subIncl ch id (mapS incl t)) (subIncl ch id (mapS incl s))
    (subIncl_strong ch id _) (subIncl_strong ch id _)
    (by ext x; exact sysMap_spec ch id _ _ (mapS_mono incl h) x)

/-- **Hull-closed submodels are strong** (hulls computed in `M`).  If `A` embedded in `M ∈ K`
contains the `M`-hull `N_s` of the image of every nonempty finite set of its elements, then
the embedding is strong. -/
theorem strong_of_hull_closed' [Nonempty A.carrier]
    (hcl : ∀ (s : {t : Finset A.carrier // t.Nonempty})
      (x : (subModel ch id (mapS incl s)).carrier),
      ∃ a, incl a = subIncl ch id (mapS incl s) x) :
    K.Strong incl := by
  let S := pullSystem ch incl
  let g : ∀ s : S.ι, (S.obj s).carrier ↪[K.τ] A.carrier := fun s =>
    factorEmbedding (subIncl ch id (mapS incl s)) incl (hcl s)
  have hg : ∀ s, incl.comp (g s) = subIncl ch id (mapS incl s) := fun s =>
    factorEmbedding_comp _ _ (hcl s)
  refine strong_of_directed_cover S (fun s => subModel_mem ch id _)
    (fun h => pullSystem_strong ch incl h) (mem_of_ch ch) incl g
    (fun s => by rw [hg]; exact subIncl_strong ch id _) (fun {s t} hst => ?_) (fun a => ?_)
  · ext x
    apply incl.injective
    have h1 := congrFun (congrArg (⇑) (hg t)) (S.map hst x)
    have h2 := congrFun (congrArg (⇑) (hg s)) x
    exact h1.trans ((sysMap_spec ch id _ _ (mapS_mono incl hst) x).trans h2.symm)
  · let s : S.ι := ⟨{a}, Finset.singleton_nonempty a⟩
    have hmem : incl a ∈ (subHull ch id (mapS incl s)).1 := by
      rw [subHull_eq ch id (mapS incl s)]
      refine Or.inl ⟨incl a, ?_, rfl⟩
      exact Finset.mem_map_of_mem _ (Finset.mem_singleton_self a)
    obtain ⟨x, hx⟩ := subIncl_covers ch id (mapS incl s) hmem
    refine ⟨s, x, incl.injective ?_⟩
    exact (congrFun (congrArg (⇑) (hg s)) x).trans hx

end Pull

section Witness

variable {M : Model K.τ} (ch : ∀ A : Set M.carrier, ChosenHull K M A)

/-- The finite set of entries of a tuple. -/
def entries [DecidableEq M.carrier] {n : ℕ} (x : Fin (n + 1) → M.carrier) :
    {t : Finset M.carrier // t.Nonempty} :=
  ⟨Finset.univ.image x, Finset.univ_nonempty.image _⟩

theorem subModel_nonempty (s : {t : Finset M.carrier // t.Nonempty}) :
    Nonempty (subModel ch id s).carrier := by
  obtain ⟨a, ha⟩ := s.property
  have hmem : a ∈ (subHull ch id s).1 := by
    rw [subHull_eq ch id s]
    exact Or.inl ⟨a, ha, rfl⟩
  obtain ⟨x, -⟩ := subIncl_covers ch id s hmem
  exact ⟨x⟩

/-- An injection of a hull into `Enum K` (hulls have size at most `LS(K)`). -/
noncomputable def hullEnum (s : {t : Finset M.carrier // t.Nonempty}) :
    (subModel ch id s).carrier ↪ Enum K :=
  Classical.choice <| by
    rw [← Cardinal.le_def, enum_card]
    exact subModel_card ch id s

/-- Enumerate a hull by `Enum K`. -/
noncomputable def hullPt (s : {t : Finset M.carrier // t.Nonempty}) (η : Enum K) :
    (subModel ch id s).carrier :=
  haveI := subModel_nonempty ch s
  Function.invFun (hullEnum ch s) η

theorem hullPt_surj (s : {t : Finset M.carrier // t.Nonempty})
    (y : (subModel ch id s).carrier) : ∃ η, hullPt ch s η = y := by
  have := subModel_nonempty ch s
  exact ⟨hullEnum ch s y, Function.leftInverse_invFun (hullEnum ch s).injective y⟩

variable [DecidableEq M.carrier]

/-- The witness function `η` of arity `n + 1`: the `η`-th element of the hull of the
entries. -/
noncomputable def witFun {n : ℕ} (η : Enum K) (x : Fin (n + 1) → M.carrier) : M.carrier :=
  subIncl ch id (entries x) (hullPt ch (entries x) η)

theorem witFun_onto {n : ℕ} (x : Fin (n + 1) → M.carrier) (s : {t : Finset M.carrier // t.Nonempty})
    (hs : entries x = s) (y : (subModel ch id s).carrier) :
    ∃ η, witFun ch η x = subIncl ch id s y := by
  subst hs
  obtain ⟨η, hη⟩ := hullPt_surj ch (entries x) y
  exact ⟨η, by rw [witFun, hη]⟩

/-- The witness structure on `M`. -/
@[instance_reducible]
noncomputable def witStr : (lsW K).Structure M.carrier where
  funMap := fun {n} => match n with
    | 0 => fun f => PEmpty.elim f
    | _ + 1 => fun η x => witFun ch η x
  RelMap := fun r => PEmpty.elim r

/-- **Witness-closed submodels are strong.** -/
theorem strong_of_witness_closed {A : Model K.τ} [Nonempty A.carrier]
    (incl : A.carrier ↪[K.τ] M.carrier)
    (hcl : ∀ (n : ℕ) (η : Enum K) (x : Fin (n + 1) → A.carrier),
      ∃ a, incl a = witFun ch η (fun i => incl (x i))) :
    K.Strong incl := by
  refine strong_of_hull_closed' ch incl fun t y => ?_
  obtain ⟨k, hk⟩ : ∃ k, t.val.card = k + 1 :=
    Nat.exists_eq_succ_of_ne_zero ((Finset.card_pos.mpr t.property).ne')
  let x : Fin (k + 1) → A.carrier := fun i => (t.val.equivFin.symm (Fin.cast hk.symm i)).val
  have himg : entries (fun i => incl (x i)) = mapS incl t := by
    apply Subtype.ext
    ext b
    simp only [entries, mapS, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨x i, (t.val.equivFin.symm (Fin.cast hk.symm i)).property, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      refine ⟨Fin.cast hk (t.val.equivFin ⟨a, ha⟩), ?_⟩
      simp [x]
      rfl
  obtain ⟨η, hη⟩ := witFun_onto ch _ _ himg y
  obtain ⟨a, ha⟩ := hcl k η x
  exact ⟨a, ha.trans hη⟩

end Witness


section Expansion

open Hull83

/-- The language inclusion `τ(K) → τ(K) + lsW K`. -/
abbrev lsInl (K : AbstractElementaryClass.{u}) : K.τ →ᴸ lsLang K := LHom.sumInl

/-- **LS-closed expansions.**  An `lsLang K`-structure whose `τ(K)`-reduct is in `K` and in
which the reduct of every nonempty substructure (a nonempty set closed under the `τ(K)`
functions and the witness functions) is a strong submodel. -/
def LSClosed (N : Type u) [(lsLang K).Structure N] : Prop :=
  K.Mem (red (lsInl K) N) ∧
    ∀ A : (lsLang K).Substructure N, (A : Set N).Nonempty →
      K.Strong (redEmb (lsInl K) A.subtype)


end Expansion

end LS83
end AEC
