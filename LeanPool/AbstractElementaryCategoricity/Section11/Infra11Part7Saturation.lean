/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part7DiagramsScheme

/-!
- result: Proposition 5.8, first route (used for Proposition 11.7, Stage B8): saturation
- source: source/openai-tex/build/sections/05-working-schemes.tex:508-534
- excerpt: "A prescribed bounded extension is realized over an actual list in a sufficiently
  high same-level object by placing a witness and the actual list into objects of one common
  eligible size and using the reversible comparison to map the witness list to the actual one.
  This gives the joint extension as well." ... "The same smaller-level construction realizes a
  possible bounded extension diagram over an actual tuple."
- clause: Definition 5.2(3): "A possible joint diagram of bounded length extending the diagram
  of an actual bounded list is realized over that list at its level. Here "possible" includes a
  diagram witnessed at any larger eligible level, provided the total requested length is bounded
  at the receiving level."

**Organisation.**
- `RouteScheme.exists_realization`: the witness list and the actual list are put into
  subobjects of one common input level `κ`; the reversible comparison gives an arrow from a
  section containing the whole witness into a section of the object of the actual list, and the
  image of the witness is the realization. It lies in the given object, so no extension of the
  object is needed.
- `Receiving.scheme_saturated`: the clause `IsSaturated` for the scheme of the first route.

**Fidelity.** `IsSaturated` quantifies over a witness in an object of any eligible level `ν`,
also `ν` smaller than the receiving level `μ`, where the witness list (of length below `μ`) need
not be bounded at `ν`; the text only speaks of witnesses at larger levels. The statement is
proved as it stands: the witness is first moved along the fixed arrow `Y → lift Y` used in the
definition of the diagrams, which is where diagrams of unbounded lists are read.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}

namespace RouteScheme

variable {A : RouteScheme K S}

/-- **Realization of a possible extension** at a common input level `κ` below both objects and
above the threshold of the witness list. -/
theorem exists_realization {μ ν : Cardinal.{u}} {hμ : μ ∈ A.eligible} {hν : ν ∈ A.eligible}
    (X : A.Object μ hμ) (Y : A.Object ν hν) {α β : Type u}
    (xs : α → Occurrence K S (A.asSystem hμ X))
    (ext : α ⊕ β → Occurrence K S (A.asSystem hν Y))
    (h : A.SCmp X Y xs (fun a => ext (Sum.inl a))) {κ : Cardinal.{u}} (hκ : κ ∈ A.eligible)
    (hκμ : κ ≤ μ) (hκν : κ ≤ ν) (hθ : A.Theta #(Set.range ext) ≤ κ) :
    ∃ zs : α ⊕ β → Occurrence K S (A.asSystem hμ X),
      (∀ a, zs (Sum.inl a) = xs a) ∧ A.Cmp hκ X Y zs ext := by
  have hsub : #(Set.range (fun a => ext (Sum.inl a))) ≤ #(Set.range ext) := by
    refine Cardinal.mk_le_mk_of_subset ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨Sum.inl a, rfl⟩
  have hwx : #(Set.range xs) ≤ #(Set.range ext) := h.mk_range_eq.le.trans hsub
  have hrev : A.revBound #(Set.range ext) ≤ κ := (A.revBound_le_Theta le_rfl).trans hθ
  have hwκ : #(Set.range ext) ≤ κ := (A.le_Theta _).trans hθ
  have c : A.Cmp hκ X Y xs (fun a => ext (Sum.inl a)) :=
    h.cmp hκ ((A.Theta_mono hwx).trans hθ) hκμ hκν
  obtain ⟨Y₁, X₁, j₁, i₁, h₁, bs, hj₁, hi₁, hh₁, hb, hx⟩ := Cmp.symm hrev hwx c
  obtain ⟨Y₂, f₂, g₁, -, hf₂, hg₁, -, hgf, -, hcov⟩ :=
    A.common_section hν hκ Y Y₁ Y₁ j₁ j₁ hj₁ hj₁ (Set.range ext) (fun o => o.val) hκν hwκ
  choose pre hpre using hcov
  let e₂ : α ⊕ β → Occurrence K S (A.asSystem hκ Y₂) := fun k => pre ⟨ext k, k, rfl⟩
  have he₂ : ∀ k, ext k = f₂.occImage (e₂ k) := fun k => hpre ⟨ext k, k, rfl⟩
  have hmeet : ∀ a, e₂ (Sum.inl a) = g₁.occImage (bs a) := by
    intro a
    apply f₂.occImage_injective
    have e : f₂.occImage (g₁.occImage (bs a)) = j₁.occImage (bs a) :=
      congrArg (fun q : SystemArrow K S _ _ => q.occImage (bs a)) hgf
    rw [e, ← he₂ (Sum.inl a)]
    exact hb a
  have hwb : #(Set.range bs) ≤ #(Set.range ext) := by
    have e : (fun a => ext (Sum.inl a)) = fun a => j₁.occImage (bs a) := funext hb
    rw [e, mk_range_comp_inj j₁.occImage_injective bs] at hsub
    exact hsub
  obtain ⟨r, hr, hrg⟩ := A.reverse hrev g₁ hg₁ bs hwb
  let H : SystemArrow K S (A.asSystem hκ Y₂) (A.asSystem hκ X₁) := SystemArrow.comp r h₁
  let zs : α ⊕ β → Occurrence K S (A.asSystem hμ X) := fun k => i₁.occImage (H.occImage (e₂ k))
  have hzs : ∀ a, zs (Sum.inl a) = xs a := by
    intro a
    change i₁.occImage (h₁.occImage (r.occImage (e₂ (Sum.inl a)))) = xs a
    rw [hmeet a, hrg a]
    exact (hx a).symm
  have c' : A.Cmp hκ Y X ext zs :=
    ⟨Y₂, X₁, f₂, i₁, H, e₂, hf₂, hi₁, A.comp r h₁ hr hh₁, he₂, fun _ => rfl⟩
  exact ⟨zs, hzs, Cmp.symm hrev le_rfl c'⟩

namespace Receiving

variable (E : Receiving A)

/-- **Saturation** (Definition 5.2(3)) for the scheme of the first route. The realization is
found in the given object itself. -/
theorem scheme_saturated (F : TermTemplate K S) : IsSaturated (E.scheme F) where
  saturated := by
    intro μ ν hμ hν α β X Y xs base ext hα hβ hext hdiag
    have hinf : ℵ₀ ≤ μ := A.eligible_infinite μ (E.sub hμ)
    have hαβ : #(α ⊕ β) < μ := by
      rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
      exact Cardinal.add_lt_of_lt hinf hα hβ
    obtain rfl : base = fun a => ext (Sum.inl a) := funext fun a => (hext a).symm
    let ext' : α ⊕ β → Occurrence K S (A.asSystem (E.up_mem ν hν) (E.lift hν Y)) :=
      fun k => (E.liftArrow hν Y).occImage (ext k)
    have hwext : #(Set.range ext') = #(Set.range ext) :=
      mk_range_comp_inj (E.liftArrow hν Y).occImage_injective ext
    have hw₁ : #(Set.range ext') < μ := Cardinal.mk_range_le.trans_lt hαβ
    have hw₂ : #(Set.range ext') ≤ ν := by
      rw [hwext]
      exact (Cardinal.mk_set_le _).trans (A.mk_occurrence_le (E.sub hν) Y)
    have hs : A.SCmp X (E.lift hν Y) xs (fun a => ext' (Sum.inl a)) :=
      (E.tame hμ X xs (Cardinal.mk_range_le.trans_lt hα)).trans hdiag
    have hreal : ∃ zs : α ⊕ β → Occurrence K S (A.asSystem (E.sub hμ) X),
        (∀ a, zs (Sum.inl a) = xs a) ∧ A.SCmp X (E.lift hν Y) zs ext' := by
      rcases le_total μ (E.up ν) with hle | hle
      · obtain ⟨zs, hzs, hc⟩ := exists_realization X (E.lift hν Y) xs ext' hs (E.sub hμ)
          le_rfl hle (E.Theta_lt hμ hw₁).le
        exact ⟨zs, hzs, μ, E.sub hμ, hc.mk_range_eq ▸ (E.Theta_lt hμ hw₁).le, le_rfl, hle, hc⟩
      · have hθ : A.Theta #(Set.range ext') ≤ E.up ν :=
          (A.Theta_mono hw₂).trans (E.Theta_up ν hν)
        obtain ⟨zs, hzs, hc⟩ := exists_realization X (E.lift hν Y) xs ext' hs (E.up_mem ν hν)
          hle le_rfl hθ
        exact ⟨zs, hzs, E.up ν, E.up_mem ν hν, hc.mk_range_eq ▸ hθ, hle, le_rfl, hc⟩
    obtain ⟨zs, hzs, hc⟩ := hreal
    have hwz : #(Set.range zs) < μ := Cardinal.mk_range_le.trans_lt hαβ
    exact ⟨X, SystemArrow.refl _, zs, A.permitted_refl X, hzs,
      (E.tame hμ X zs hwz).symm.trans hc⟩

end Receiving

end RouteScheme

end
end AEC
