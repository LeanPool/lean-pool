/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.DoubledCubeScheme

/-! # Doubled cube presentation -/

@[expose] public section

namespace AEC.CubeScheme.Doubling

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {n : ℕ} {F : TermTemplate K (cubeShape n).doubled}

/-- Two pairs of position lists with the same joint pattern are images of the same
lists in a common nonempty order. For two nullary labels use the ambient order itself. -/
private theorem positions {I : Type u} [LinearOrder I] [Nonempty I] {k m : ℕ}
    (p p' : Fin k → I) (q q' : Fin m → I) (hp : StrictMono p) (hp' : StrictMono p')
    (hq : StrictMono q) (hq' : StrictMono q')
    (pat : ∀ i j, (p i = q j ↔ p' i = q' j) ∧ (p i < q j ↔ p' i < q' j) ∧
      (q j < p i ↔ q' j < p' i)) :
    ∃ (J : Type u) (_ : LinearOrder J) (_ : Nonempty J) (e e' : J ↪o I)
      (a : Fin k → J) (b : Fin m → J), StrictMono a ∧ StrictMono b ∧
      e ∘ a = p ∧ e ∘ b = q ∧ e' ∘ a = p' ∧ e' ∘ b = q' := by
  classical
  let x := Sum.elim p q
  let y := Sum.elim p' q'
  by_cases ne : Nonempty (Fin k ⊕ Fin m)
  · let J := Set.range x
    let rep (v : J) := v.property.choose
    have spec (v : J) : x (rep v) = v.val := v.property.choose_spec
    have lt (i j) : x i < x j ↔ y i < y j := by
      rcases i with i | i <;> rcases j with j | j
      · exact hp.lt_iff_lt.trans hp'.lt_iff_lt.symm
      · exact (pat i j).2.1
      · exact (pat j i).2.2
      · exact hq.lt_iff_lt.trans hq'.lt_iff_lt.symm
    let e := OrderEmbedding.subtype (· ∈ Set.range x)
    let e' : J ↪o I := OrderEmbedding.ofStrictMono (fun v => y (rep v)) (by
      intro v w h
      exact (lt _ _).mp (by rwa [spec, spec]))
    let z (i) : J := ⟨x i, Set.mem_range_self i⟩
    have name (i) : e' (z i) = y i := by
      apply le_antisymm <;> apply le_of_not_gt <;> intro h
      · exact (lt_irrefl (x i)) (by simpa only [spec] using (lt i (rep (z i))).mpr h)
      · exact (lt_irrefl (x i)) (by simpa only [spec] using (lt (rep (z i)) i).mpr h)
    exact ⟨J, inferInstance, ⟨z ne.some⟩, e, e', fun i => z (.inl i), fun j => z (.inr j),
      fun _ _ h => hp h, fun _ _ h => hq h, rfl, rfl, funext fun i => name (.inl i),
      funext fun j => name (.inr j)⟩
  · exact ⟨I, inferInstance, inferInstance, (OrderIso.refl I).toOrderEmbedding,
      (OrderIso.refl I).toOrderEmbedding, p, q, hp, hq, rfl, rfl,
      funext fun i => (ne ⟨.inl i⟩).elim, funext fun j => (ne ⟨.inr j⟩).elim⟩

/-- Carry the finite-support presentation along the equivalence of the two shapes. -/
noncomputable def finiteSupport (fs : F.FiniteSupport) : (template F).FiniteSupport where
  Lab s := fs.Lab ((doubledFaceEquiv n).symm s)
  arity s := fs.arity ((doubledFaceEquiv n).symm s)
  realize s := fs.realize ((doubledFaceEquiv n).symm s)
  realize_surjective s := fs.realize_surjective ((doubledFaceEquiv n).symm s)
  realize_map f s := fs.realize_map f ((doubledFaceEquiv n).symm s)
  pattern_vertex s := fs.pattern_vertex ((doubledFaceEquiv n).symm s)
  pattern_edge := by
    intro I _ _ s t h a b p p' q q' hp hp' hq hq' pat
    obtain ⟨J, lo, ne, e, e', a₀, b₀, ha, hb, rfl, rfl, rfl, rfl⟩ :=
      positions p p' q q' hp hp' hq hq' pat
    let i := (doubledFaceEquiv n).symm s
    let j := (doubledFaceEquiv n).symm t
    let x := fs.realize i (I := J) ⟨a, a₀, ha⟩
    let y := fs.realize j (I := J) ⟨b, b₀, hb⟩
    have test (u : J ↪o I) :
        ((template F).present I).edge (i := s) (j := t) h
          (fs.realize i ⟨a, u ∘ a₀, u.strictMono.comp ha⟩) =
          fs.realize j ⟨b, u ∘ b₀, u.strictMono.comp hb⟩ ↔
        ((template F).present J).edge (i := s) (j := t) h x = y := by
      rw [← fs.realize_map u i ⟨a, a₀, ha⟩, ← fs.realize_map u j ⟨b, b₀, hb⟩]
      have sq := DFunLike.congr_fun ((template F).onOrder u |>.comm (i := s) (j := t) h) x
      exact (congrArg (· = (F.onOrder u).onVertex j y) sq.symm).to_iff.trans
        ((F.onOrder u).onVertex j).injective.eq_iff
    exact (test e).trans (test e').symm

variable (W : WorkingScheme K (cubeShape n).doubled)

theorem package (hw : IsWorkingPackage W) : IsWorkingPackage (scheme W) := by
  obtain ⟨N⟩ := hw.presentations.exists_data
  apply isWorkingPackage_of_core (core W hw.core)
  refine ⟨⟨finiteSupport N.fs⟩, finiteSupport N.fs, N.pres,
    fun hμ I _ _ _ hI s => N.e hμ I hI ((doubledFaceEquiv n).symm s), ?_, ?_, ?_, ?_⟩
  · intro μ hμ I _ _ _ hI s t h x
    let a : SystemArrow K _ (W.template.present I) (W.asSystem hμ (N.pres hμ I hI)) :=
      { onVertex v := (N.e hμ I hI v).toEmbedding
        onVertex_strong v := strong_of_equiv K _ ((W.template.present I).inK v)
        comm := fun h => by ext y; exact (N.e_edge hμ I hI h y).symm }
    exact (DFunLike.congr_fun ((arrow a).comm (i := s) (j := t) h) x).symm
  · intro μ ν hμ hν I J _ _ _ _ _ _ hI hJ g
    obtain ⟨f, hf, he⟩ := N.arrow hμ hν I J hI hJ g
    exact ⟨arrow f, permitted_arrow W hf, fun s => he ((doubledFaceEquiv n).symm s)⟩
  · intro μ hμ X
    obtain ⟨I, lo, wf, ne, hI, f, hf⟩ := N.onto hμ X
    exact ⟨I, lo, wf, ne, hI, arrow f, (congrArg (W.IsStructIso _ _) (drop_arrow f)).mpr hf⟩
  · intro μ ν hμ hν I J _ _ _ _ _ _ hI hJ α ha hb v t U ht ρ
    exact N.natural hμ hν I J hI hJ ha hb (fun i => (doubledFaceEquiv n).symm (v i)) t U ht ρ

end AEC.CubeScheme.Doubling
