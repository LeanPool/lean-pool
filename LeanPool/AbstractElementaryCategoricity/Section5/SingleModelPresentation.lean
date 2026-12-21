/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section5.SingleModelPackage
public import LeanPool.AbstractElementaryCategoricity.Section5.PresentationClause
import Mathlib.Tactic.Linter.Style

/-!
# Definition 5.2(2) for the single-model scheme (Proposition 5.6)

The order presentation `E` is the finite-support term data of `P.template`; `E(I)` coded on
the carrier of `#I` is the presentation object; `E(f)` transported along the codings is an
arrow (all strong maps are permitted); and by categoricity every object at `μ` is
isomorphic to the presentation on the well-order `μ.ord.ToType`.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}}

namespace SingleModelData

variable {P : SingleModelData K}

/-- The order presentation `E` as finite-support term data of the one-vertex template. -/
noncomputable def templateFiniteSupport (P : SingleModelData K) :
    P.scheme.template.FiniteSupport where
  Lab := fun _ => P.E.lab
  arity := fun _ => P.E.arity
  realize := fun _ t => P.E.realize t
  realize_surjective := fun _ => P.E.realize_surjective
  realize_map := fun f _ t => P.E.realize_map f t
  pattern_vertex := fun _ => P.E.pattern_determines
  pattern_edge := fun h => h.elim

/-- **Definition 5.2(3) for the single-model scheme: naturality of term-list diagrams.** Paper,
  aec.tex
2387: "On term lists diagrams are natural: they depend only on labels and the order and equality
pattern of
all positions used, including in comparisons between eligible levels." Amalgamate `I` and `J` over
the
positions `U` (moved by `ρ`), keep the union of the two images (cardinality `max μ ν`); both term
lists map to
the same list of `E(L)` under the strong maps `E(F)`, `E(H)` (Proposition 4.2). -/
theorem term_natural (P : SingleModelData K) {μ ν : Cardinal.{u}} (hμ : μ ∈ P.eligible)
    (hν : ν ∈ P.eligible) (I J : Type u) [LinearOrder I] [Nonempty I] [LinearOrder J] [Nonempty J]
    (hI : #I = μ) (hJ : #J = ν) {α : Type u} (hαμ : #α < μ) (hαν : #α < ν)
    (t : α → SupportTerm P.E.lab P.E.arity I) (U : Set I) (hU : ∀ i a, (t i).pos a ∈ U)
    (ρ : ↥U ↪o J) :
    P.D.SameD (P.E.obj I) (P.E.obj J) (fun i => P.E.realize (t i))
      (fun i => P.E.realize ⟨(t i).label, fun a => ρ ⟨(t i).pos a, hU i a⟩,
        fun _ _ h => ρ.strictMono ((t i).increasing h)⟩) := by
  classical
  obtain ⟨L0, _, F0, H0, hFH⟩ := exists_linearOrder_amalgam
    (OrderEmbedding.subtype (fun x : I => x ∈ U)) ρ
  let L : Set L0 := Set.range F0 ∪ Set.range H0
  have : Nonempty ↥L := ⟨⟨F0 (Classical.arbitrary I), Or.inl ⟨_, rfl⟩⟩⟩
  let F : I ↪o ↥L :=
    OrderEmbedding.ofStrictMono (fun x => ⟨F0 x, Or.inl ⟨x, rfl⟩⟩) (fun _ _ h => F0.strictMono h)
  let H : J ↪o ↥L :=
    OrderEmbedding.ofStrictMono (fun x => ⟨H0 x, Or.inr ⟨x, rfl⟩⟩) (fun _ _ h => H0.strictMono h)
  have hρ := max_mem hμ hν
  have hL : #↥L = max μ ν := by
    apply le_antisymm
    · calc #↥L ≤ #I + #J := (mk_union_le _ _).trans (add_le_add mk_range_le mk_range_le)
        _ = max μ ν := by
          rw [hI, hJ]; exact Cardinal.add_eq_max (aleph0_le hμ)
    · rcases le_total μ ν with h | h
      · rw [max_eq_right h, ← hJ]; exact Cardinal.mk_le_of_injective H.injective
      · rw [max_eq_left h, ← hI]; exact Cardinal.mk_le_of_injective F.injective
  have hcL := card_obj_eq hρ ↥L hL
  have hαρ : #α < max μ ν := hαμ.trans_le (le_max_left _ _)
  let t' : α → SupportTerm P.E.lab P.E.arity J := fun i => ⟨(t i).label,
    fun a => ρ ⟨(t i).pos a, hU i a⟩, fun _ _ h => ρ.strictMono ((t i).increasing h)⟩
  have h1 := sameD_of_strong hμ hρ (card_obj_eq hμ I hI) hcL (P.E.map F) (P.E.map_strong F)
    (fun i => P.E.realize (t i)) _ (fun i => P.E.realize_map F (t i)) hαμ hαρ
  have h2 := sameD_of_strong hν hρ (card_obj_eq hν J hJ) hcL (P.E.map H) (P.E.map_strong H)
    (fun i => P.E.realize (t' i)) _ (fun i => P.E.realize_map H (t' i)) hαν hαρ
  have heq : (fun i => P.E.realize (⟨(t' i).label, H ∘ (t' i).pos,
      H.strictMono.comp (t' i).increasing⟩ : SupportTerm P.E.lab P.E.arity ↥L)) =
      fun i => P.E.realize ⟨(t i).label, F ∘ (t i).pos, F.strictMono.comp (t i).increasing⟩ := by
    funext i
    congr 1
    refine SupportTerm.ext_of_label_eq rfl (fun a => ?_)
    exact Subtype.ext (hFH ⟨(t i).pos a, hU i a⟩).symm
  rw [heq] at h2
  exact h1.trans h2.symm

/-- **Definition 5.2(2) for the single-model scheme.** -/
theorem hasTermPresentations (P : SingleModelData K) : HasTermPresentations P.scheme where
  finiteSupport := ⟨P.templateFiniteSupport⟩
  present := by
    refine ⟨P.templateFiniteSupport, fun {μ} hμ I _ _ _ hI =>
        SMObject.ofModel (P.E.obj I) (P.hE I) (card_obj_eq hμ I hI),
      fun {μ} hμ I _ _ _ hI _ => SMObject.ofModelEquiv (P.E.obj I) (P.hE I)
        (card_obj_eq hμ I hI), ?_, ?_, ?_, ?_⟩
    · intro μ hμ I _ _ _ hI i j h
      exact h.elim
    · intro μ ν hμ hν I J _ _ _ _ _ _ hI hJ f
      let eI := SMObject.ofModelEquiv (P.E.obj I) (P.hE I) (card_obj_eq hμ I hI)
      let eJ := SMObject.ofModelEquiv (P.E.obj J) (P.hE J) (card_obj_eq hν J hJ)
      refine ⟨oneVertexArrow (eJ.toEmbedding.comp ((P.E.map f).comp eI.symm.toEmbedding))
        (K.strong_trans _ _
          (K.strong_trans _ _ (strong_of_equiv K eI.symm (SMObject.mem _)) (P.E.map_strong f))
          (strong_of_equiv K eJ (P.hE J))), trivial, ?_⟩
      intro v x
      change eJ (P.E.map f (eI.symm (eI x))) = eJ (P.E.map f x)
      exact congrArg (fun y => eJ (P.E.map f y)) (eI.symm_apply_apply x)
    · intro μ hμ X
      have hμ1 : ℵ₀ ≤ μ := P.aleph0_le hμ
      obtain ⟨e⟩ := exists_present_equiv hμ X (lvlOrder μ) (mk_lvlOrder hμ1)
      let eI := SMObject.ofModelEquiv (P.E.obj (lvlOrder μ)) (P.hE _)
        (card_obj_eq hμ (lvlOrder μ) (mk_lvlOrder hμ1))
      refine ⟨lvlOrder μ, inferInstance, inferInstance, inferInstance, mk_lvlOrder hμ1,
        oneVertexArrow (e.toEmbedding.comp eI.symm.toEmbedding)
          (strong_of_equiv K (e.comp eI.symm) (SMObject.mem _)), ?_⟩
      intro v
      exact (e.comp eI.symm).bijective
    · intro μ ν hμ hν I J _ _ _ _ _ _ hI hJ α hαμ hαν v t U hU ρ
      refine (diagramEq_iff_sameD hμ hν _ _ _ _ hαμ hαν).2 ?_
      let eI := SMObject.ofModelEquiv (P.E.obj I) (P.hE I) (card_obj_eq hμ I hI)
      let eJ := SMObject.ofModelEquiv (P.E.obj J) (P.hE J) (card_obj_eq hν J hJ)
      have h := P.term_natural hμ hν I J hI hJ hαμ hαν t U hU ρ
      have hI' := sameD_of_strong hμ hμ (card_obj_eq hμ I hI) (SMObject.card _) eI.toEmbedding
        (strong_of_equiv K eI (P.hE I)) (fun i => P.E.realize (t i)) _ (fun _ => rfl) hαμ hαμ
      have hJ' := sameD_of_strong hν hν (card_obj_eq hν J hJ) (SMObject.card _) eJ.toEmbedding
        (strong_of_equiv K eJ (P.hE J))
        (fun i => P.E.realize ⟨(t i).label, fun a => ρ ⟨(t i).pos a, hU i a⟩,
          fun _ _ h => ρ.strictMono ((t i).increasing h)⟩) _ (fun _ => rfl) hαν hαν
      exact hI'.symm.trans (h.trans hJ')

/-- **Proposition 5.6.** The single-model scheme is a working package (Definition 5.2,
including the presentation clause 5.2(2)). -/
theorem isWorkingPackage (P : SingleModelData K) : IsWorkingPackage P.scheme :=
  isWorkingPackage_of_core P.isWorkingPackageCore P.hasTermPresentations

end SingleModelData

end
end AEC
