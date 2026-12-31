/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section8.OrderColimit83
public import LeanPool.AbstractElementaryCategoricity.Section8.LSSystem83

/-!
# A template on a chart colimit: embeddings from compatible finite-level embeddings

Model-independent (used for `X_H → Y_H → L_H`, aec.tex 3364-3368). If `F` has finite support,
every point of `F(J_I)` (`J_I` the colimit of `H` over the finite supports of `I`) comes from one
`F(H_k)`; compatible `τ`-embeddings `θ_k : F(H_k) → F(H'_k)` followed by compatible order maps
`κ_s : H'_k → T` glue to one `τ`-embedding `F(J_I) → F(T)`. Compatible maps of sets on the finite
levels descend to `F(J_I)` (`template_desc`, used for the occurrences of `Y_H` in `EH`).
-/

@[expose] public section

namespace AEC
namespace OCol83

universe u

open FirstOrder Cardinal

/-- An embedding whose image lies in the image of another factors through it. -/
theorem emb_factor {L : FirstOrder.Language.{u, u}} {A B C : Type u} [L.Structure A] [L.Structure B]
    [L.Structure C] (φ : A ↪[L] C) (ψ : B ↪[L] C) (h : ∀ a, ∃ b, ψ b = φ a) :
    ∃ θ : A ↪[L] B, ∀ a, ψ (θ a) = φ a := by
  choose θ hθ using h
  refine ⟨⟨⟨θ, fun a b hab => φ.injective (by rw [← hθ, ← hθ, hab])⟩, ?_, ?_⟩, hθ⟩
  · intro n f x
    apply ψ.injective
    change ψ (θ _) = _
    rw [hθ, Language.Embedding.map_fun, Language.Embedding.map_fun]
    congr 1
    funext i
    exact (hθ (x i)).symm
  · intro n r x
    change Language.Structure.RelMap r (θ ∘ x) ↔ _
    rw [← ψ.map_rel r (θ ∘ x), ← φ.map_rel r x]
    have : ψ ∘ (θ ∘ x) = φ ∘ x := funext fun i => hθ (x i)
    rw [this]

section Glue

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} (F : TermTemplate K S)
  (fs : F.FiniteSupport)
  {H : ℕ → Type u} [∀ k, LinearOrder (H k)] [∀ k, Nonempty (H k)]
  (h : ∀ {k l : ℕ}, (Fin (k + 1) ↪o Fin (l + 1)) → H k ↪o H l)
  (hid : ∀ k (p : H k), h (idEmb (α := Fin (k + 1))) p = p)
  (hcomp : ∀ {k l m : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) (f : Fin (l + 1) ↪o Fin (m + 1))
    (p : H k), h (e.trans f) p = h f (h e p))
  (I : Type u) [LinearOrder I] [Nonempty I] (v : S.Vertex)

/-- The colimit order carries its order instance. -/
noncomputable abbrev ColH : Type u := Col (phiH h I) (phiH_comp h hcomp I)

noncomputable instance instLOColH : LinearOrder (ColH h hcomp I) :=
  instLinearOrderCol (phiH h I) (phiH_comp h hcomp I)

instance instNeColH : Nonempty (ColH h hcomp I) :=
  instNonemptyCol (phiH h I) (phiH_comp h hcomp I)

include fs in
/-- Points of `F(J_I)` come from one finite level (finite support and `exists_common`). -/
theorem template_cover (x : ((F.present (ColH h hcomp I)).obj v).carrier) :
    ∃ (s : Idx I) (y : ((F.present (H s.val.card.pred)).obj v).carrier),
      (F.onOrder (iota (phiH h I) (phiH_comp h hcomp I) (phiH_id h hid I) s)).onVertex v y = x := by
  obtain ⟨t, rfl⟩ := fs.realize_surjective v x
  obtain ⟨s, p, hp⟩ := exists_common (phiH h I) (phiH_comp h hcomp I) (phiH_id h hid I) t.pos
  have hmono : StrictMono p := fun a b hab =>
    (iota (phiH h I) (phiH_comp h hcomp I) (phiH_id h hid I) s).lt_iff_lt.1
      (by rw [hp, hp]; exact t.increasing hab)
  refine ⟨s, fs.realize v ⟨t.label, p, hmono⟩, ?_⟩
  rw [fs.realize_map]
  congr 1
  exact SupportTerm.ext rfl (heq_of_eq (funext fun a => hp a))

/-- Moving a finite-level point to a bigger support. -/
theorem template_lift {s t : Idx I} (hst : s.val ⊆ t.val)
    (y : ((F.present (H s.val.card.pred)).obj v).carrier) :
    (F.onOrder (iota (phiH h I) (phiH_comp h hcomp I) (phiH_id h hid I) t)).onVertex v
        ((F.onOrder (phiH h I hst)).onVertex v y) =
      (F.onOrder (iota (phiH h I) (phiH_comp h hcomp I) (phiH_id h hid I) s)).onVertex v y := by
  rw [← F.onOrder_comp, iota_compat]

include fs in
/-- Finitely many points of `F(J_I)` come from one finite level. -/
theorem template_common {n : ℕ} (x : Fin n → ((F.present (ColH h hcomp I)).obj v).carrier) :
    ∃ (U : Idx I) (y : Fin n → ((F.present (H U.val.card.pred)).obj v).carrier),
      ∀ i, (F.onOrder (iota (phiH h I) (phiH_comp h hcomp I) (phiH_id h hid I) U)).onVertex v
        (y i) = x i := by
  classical
  choose s y hy using fun i => template_cover F fs h hid hcomp I v (x i)
  let U : Idx I := ⟨insert (Classical.arbitrary I) (Finset.univ.sup fun i => (s i).val),
    Finset.insert_nonempty _ _⟩
  have hsub : ∀ i, (s i).val ⊆ U.val := fun i =>
    (Finset.le_sup (f := fun i => (s i).val) (Finset.mem_univ i)).trans (Finset.subset_insert _ _)
  exact ⟨U, fun i => (F.onOrder (phiH h I (hsub i))).onVertex v (y i), fun i => by
    rw [template_lift F h hid hcomp I v (hsub i), hy]⟩

include fs in
/-- **Maps out of `F` of a chart colimit** (model-independent): a family of maps on the finite
levels, compatible along inclusions of supports, descends to `F(J_I)`. -/
theorem template_desc {X : Type*}
    (f : ∀ s : Idx I, ((F.present (H s.val.card.pred)).obj v).carrier → X)
    (hf : ∀ {s t : Idx I} (hst : s.val ⊆ t.val) y,
      f t ((F.onOrder (phiH h I hst)).onVertex v y) = f s y) :
    ∃ g : ((F.present (ColH h hcomp I)).obj v).carrier → X, ∀ (s : Idx I) y,
      g ((F.onOrder (iota (phiH h I) (phiH_comp h hcomp I) (phiH_id h hid I) s)).onVertex v y) =
        f s y := by
  classical
  let io := fun s : Idx I => F.onOrder (iota (phiH h I) (phiH_comp h hcomp I) (phiH_id h hid I) s)
  choose sx yx hyx using fun x => template_cover F fs h hid hcomp I v x
  refine ⟨fun x => f (sx x) (yx x), fun s y => ?_⟩
  let x := (io s).onVertex v y
  let U : Idx I := up s (sx x)
  have h1 : s.val ⊆ U.val := Finset.subset_union_left
  have h2 : (sx x).val ⊆ U.val := Finset.subset_union_right
  have e : (F.onOrder (phiH h I h1)).onVertex v y = (F.onOrder (phiH h I h2)).onVertex v (yx x)
    := by
    apply ((io U).onVertex v).injective
    show (io U).onVertex v _ = (io U).onVertex v _
    rw [template_lift F h hid hcomp I v h1, template_lift F h hid hcomp I v h2, hyx]
  change f (sx x) (yx x) = _
  rw [← hf h2, ← e, hf h1]

variable {H' : ℕ → Type u} [∀ k, LinearOrder (H' k)] [∀ k, Nonempty (H' k)]
  (h' : ∀ {k l : ℕ}, (Fin (k + 1) ↪o Fin (l + 1)) → H' k ↪o H' l)
  (T : Type u) [LinearOrder T] [Nonempty T]
  (κ : ∀ s : Idx I, H' s.val.card.pred ↪o T)
  (hκ : ∀ {s t : Idx I} (hst : s.val ⊆ t.val),
    (h' (placeSucc hst s.property t.property)).trans (κ t) = κ s)
  (θ : ∀ k, ((F.present (H k)).obj v).carrier ↪[K.τ] ((F.present (H' k)).obj v).carrier)
  (hθ : ∀ {k l : ℕ} (e : Fin (k + 1) ↪o Fin (l + 1)) x,
    θ l ((F.onOrder (h e)).onVertex v x) = (F.onOrder (h' e)).onVertex v (θ k x))

include fs hκ hθ in
/-- **Gluing compatible finite-level embeddings** over the chart colimit. -/
theorem template_glue :
    ∃ ι : ((F.present (ColH h hcomp I)).obj v).carrier ↪[K.τ] ((F.present T).obj v).carrier,
      ∀ (s : Idx I) y, ι ((F.onOrder (iota (phiH h I) (phiH_comp h hcomp I)
        (phiH_id h hid I) s)).onVertex
        v y) = (F.onOrder (κ s)).onVertex v (θ _ y) := by
  classical
  let io := fun s : Idx I => F.onOrder (iota (phiH h I) (phiH_comp h hcomp I) (phiH_id h hid I) s)
  choose sx yx hyx using fun x => template_cover F fs h hid hcomp I v x
  let f0 : ((F.present (ColH h hcomp I)).obj v).carrier → ((F.present T).obj v).carrier :=
    fun x => (F.onOrder (κ (sx x))).onVertex v (θ _ (yx x))
  -- moving the right-hand side to a bigger support
  have hR : ∀ {s t : Idx I} (hst : s.val ⊆ t.val) y,
      (F.onOrder (κ t)).onVertex v (θ _ ((F.onOrder (phiH h I hst)).onVertex v y)) =
        (F.onOrder (κ s)).onVertex v (θ _ y) := by
    intro s t hst y
    change (F.onOrder (κ t)).onVertex v
        (θ _ ((F.onOrder (h (placeSucc hst s.property t.property))).onVertex v y)) = _
    rw [hθ, ← F.onOrder_comp, hκ]
  have key : ∀ (s : Idx I) y, f0 ((io s).onVertex v y) = (F.onOrder (κ s)).onVertex v (θ _ y) := by
    intro s y
    let x := (io s).onVertex v y
    let U : Idx I := up s (sx x)
    have h1 : s.val ⊆ U.val := Finset.subset_union_left
    have h2 : (sx x).val ⊆ U.val := Finset.subset_union_right
    have e : (F.onOrder (phiH h I h1)).onVertex v y = (F.onOrder (phiH h I h2)).onVertex v (yx x)
      := by
      apply ((io U).onVertex v).injective
      show (io U).onVertex v _ = (io U).onVertex v _
      rw [template_lift F h hid hcomp I v h1, template_lift F h hid hcomp I v h2, hyx]
    change (F.onOrder (κ (sx x))).onVertex v (θ _ (yx x)) = _
    rw [← hR h2, ← e, hR h1]
  have common : ∀ {n : ℕ} (x : Fin n → ((F.present (ColH h hcomp I)).obj v).carrier),
      ∃ (U : Idx I) (y : Fin n → _), ∀ i, (io U).onVertex v (y i) = x i :=
    fun x => template_common F fs h hid hcomp I v x
  refine ⟨⟨⟨f0, ?_⟩, ?_, ?_⟩, key⟩
  · intro a b hab
    obtain ⟨U, y, hy⟩ := common ![a, b]
    have ha := hy 0
    have hb := hy 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha hb
    rw [← ha, ← hb] at hab ⊢
    rw [key, key] at hab
    exact congrArg _ (((F.onOrder (κ U)).onVertex v).injective hab |> (θ _).injective)
  · intro n fn x
    obtain ⟨U, y, hy⟩ := common x
    have hx : x = fun i => (io U).onVertex v (y i) := funext fun i => (hy i).symm
    subst hx
    change f0 (Language.Structure.funMap fn fun i => (io U).onVertex v (y i)) =
      Language.Structure.funMap fn fun i => f0 ((io U).onVertex v (y i))
    simp only [key]
    rw [show (fun i => (io U).onVertex v (y i)) = (io U).onVertex v ∘ y from rfl,
      ← Language.Embedding.map_fun, key, Language.Embedding.map_fun, Language.Embedding.map_fun]
    rfl
  · intro n r x
    obtain ⟨U, y, hy⟩ := common x
    have hx : x = fun i => (io U).onVertex v (y i) := funext fun i => (hy i).symm
    subst hx
    change Language.Structure.RelMap r (fun i => f0 ((io U).onVertex v (y i))) ↔ _
    simp only [key]
    have e1 := ((F.onOrder (κ U)).onVertex v).map_rel r (fun i => θ _ (y i))
    have e2 := (θ U.val.card.pred).map_rel r y
    have e3 := ((io U).onVertex v).map_rel r y
    exact e1.trans (e2.trans e3.symm)

/-- The finite levels `F(H_k)` over the finite supports of `I` at vertex `v`, as a directed system
(shared by `template_glue_strong` and `template_level_cover`). -/
noncomputable abbrev levelSys : DirectedSystem K.τ :=
  { ι := Idx I
    nonempty := ⟨⟨{Classical.arbitrary I}, Finset.singleton_nonempty _⟩⟩
    rel := fun s t => s.val ⊆ t.val
    refl := fun s => Finset.Subset.refl _
    trans := fun h1 h2 => h1.trans h2
    directed := fun s t => ⟨up s t, Finset.subset_union_left, Finset.subset_union_right⟩
    obj := fun s => (F.present (H s.val.card.pred)).obj v
    map := fun {s t} hst => (F.onOrder (phiH h I hst)).onVertex v
    map_refl := fun s => by
      ext x
      have e : phiH h I (Finset.Subset.refl s.val) = (OrderIso.refl _).toOrderEmbedding :=
        RelEmbedding.ext fun y => phiH_id h hid I s y
      change (F.onOrder (phiH h I (Finset.Subset.refl s.val))).onVertex v x = x
      rw [e]
      exact F.onOrder_id v x
    map_trans := fun {s t u} h1 h2 => by
      ext x
      have e : phiH h I (h1.trans h2) = (phiH h I h1).trans (phiH h I h2) :=
        RelEmbedding.ext fun y => phiH_comp h hcomp I h1 h2 y
      change (F.onOrder (phiH h I (h1.trans h2))).onVertex v x = _
      rw [e]
      exact F.onOrder_comp _ _ v x }

include fs in
/-- **The finite levels cover `F(J_I)`** (3368-3370 "the full component map is a directed union of
these strong maps"): for a copy `e` of `F(J_I)` and a map `f` that is strong on every finite level,
the finite levels are a directed system of strong maps covering the copy. -/
theorem template_level_cover {A B : Model K.τ}
    (e : ((F.present (ColH h hcomp I)).obj v).carrier ≃[K.τ] A.carrier)
    (f : A.carrier ↪[K.τ] B.carrier)
    (hf : ∀ s : Idx I, K.Strong (f.comp (e.toEmbedding.comp
      ((F.onOrder (iota (phiH h I) (phiH_comp h hcomp I) (phiH_id h hid I) s)).onVertex v)))) :
    ∃ (Sys : DirectedSystem K.τ) (g : ∀ i, (Sys.obj i).carrier ↪[K.τ] A.carrier),
      (∀ i, K.Mem (Sys.obj i)) ∧ (∀ {i j} (hij : Sys.rel i j), K.Strong (Sys.map hij)) ∧
      (∀ i, K.Strong (f.comp (g i))) ∧ (∀ {i j} (hij : Sys.rel i j),
        (g j).comp (Sys.map hij) = g i) ∧
      ∀ a, ∃ i y, g i y = a := by
  refine ⟨levelSys F h hid hcomp I v, fun s => e.toEmbedding.comp
    ((F.onOrder (iota (phiH h I) (phiH_comp h hcomp I) (phiH_id h hid I) s)).onVertex v),
    fun s => (F.present _).inK v, fun hst => (F.onOrder _).onVertex_strong v, hf,
    fun {s t} hst => ?_, fun a => ?_⟩
  · ext y
    change e _ = e _
    exact congrArg e (template_lift F h hid hcomp I v hst y)
  · obtain ⟨s, y, hy⟩ := template_cover F fs h hid hcomp I v (e.symm a)
    exact ⟨s, y, by
      change e _ = a
      rw [hy, Language.Equiv.apply_symm_apply]⟩

include fs in
/-- **The glued embedding is strong** when the finite-level embeddings are (3368-3370 "the full
component map is a directed union of these strong maps"; `LS83.strong_of_directed_cover`). -/
theorem template_glue_strong
    (ι : ((F.present (ColH h hcomp I)).obj v).carrier ↪[K.τ] ((F.present T).obj v).carrier)
    (hι : ∀ (s : Idx I) y, ι ((F.onOrder (iota (phiH h I) (phiH_comp h hcomp I)
      (phiH_id h hid I) s)).onVertex
        v y) = (F.onOrder (κ s)).onVertex v (θ _ y))
    (hθs : ∀ k, K.Strong (θ k)) : K.Strong ι := by
  let Sys : DirectedSystem K.τ := levelSys F h hid hcomp I v
  refine LS83.strong_of_directed_cover Sys (fun s => (F.present _).inK v)
    (fun hst => (F.onOrder _).onVertex_strong v) ((F.present T).inK v) ι
    (fun s => (F.onOrder (iota (phiH h I) (phiH_comp h hcomp I) (phiH_id h hid I) s)).onVertex v)
    (fun s => ?_) (fun {s t} hst => ?_) (fun a => template_cover F fs h hid hcomp I v a)
  · have e : ι.comp ((F.onOrder (iota (phiH h I) (phiH_comp h hcomp I)
    (phiH_id h hid I) s)).onVertex v) =
        ((F.onOrder (κ s)).onVertex v).comp (θ _) := by
      ext y
      exact hι s y
    rw [e]
    exact K.strong_trans _ _ (hθs _) ((F.onOrder _).onVertex_strong v)
  · ext y
    exact template_lift F h hid hcomp I v hst y

end Glue

end OCol83
end AEC
