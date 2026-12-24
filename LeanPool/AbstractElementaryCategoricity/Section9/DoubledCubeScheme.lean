/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section9.DoubledCube

/-! # Doubled cube scheme -/

@[expose] public section

namespace AEC.CubeScheme.Doubling

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {n : ℕ}
  {X Y Z : SystemObject K (cubeShape n).doubled}

/-- Read a system arrow on the higher-dimensional cube as an arrow on the doubled shape. -/
noncomputable abbrev drop (f : SystemArrow K _ (system X) (system Y)) := arrowEquiv.symm f

@[simp] theorem drop_arrow (f : SystemArrow K _ X Y) : drop (arrow f) = f :=
  arrowEquiv.symm_apply_apply f

@[simp] theorem arrow_drop (f : SystemArrow K _ (system X) (system Y)) : arrow (drop f) = f :=
  arrowEquiv.apply_symm_apply f

@[simp] theorem drop_refl (X : SystemObject K (cubeShape n).doubled) :
    drop (SystemArrow.refl (system X)) = SystemArrow.refl X := drop_arrow (SystemArrow.refl X)

@[simp] theorem drop_comp (f : SystemArrow K _ (system X) (system Y))
    (g : SystemArrow K _ (system Y) (system Z)) : drop (f.comp g) = (drop f).comp (drop g) := by
  obtain ⟨f, rfl⟩ := arrowEquiv.surjective f
  obtain ⟨g, rfl⟩ := arrowEquiv.surjective g
  exact (drop_arrow (f.comp g)).trans (congrArg₂ SystemArrow.comp (drop_arrow f).symm (drop_arrow
    g).symm)

theorem bijective_iff (f : SystemArrow K _ (system X) (system Y)) :
    (∀ v, Function.Bijective ((drop f).onVertex v)) ↔ ∀ s, Function.Bijective (f.onVertex s) := by
  obtain ⟨g, rfl⟩ := arrowEquiv.surjective f
  change (∀ v, Function.Bijective ((drop (arrow g)).onVertex v)) ↔ _
  rw [drop_arrow]
  exact (doubledFaceEquiv n).forall_congr_left

theorem occ_drop (f : SystemArrow K _ (system X) (system Y)) (x : Occurrence K _ (system X)) :
    occEquiv Y (f.mapOcc x) = (drop f).mapOcc (occEquiv X x) := by
  rw [← occ_arrow, arrow_drop]

theorem drop_vertex (f : SystemArrow K _ (system X) (system Y)) (s) :
    (drop f).onVertex ((doubledFaceEquiv n).symm s) = f.onVertex s :=
  congrArg (fun a => a.onVertex s) (arrow_drop f)

variable (W : WorkingScheme K (cubeShape n).doubled)

/-- Read the same objects, arrows and bounded diagrams in subset coordinates. -/
noncomputable def scheme : WorkingScheme K (cubeShape (n + 1)) where
  eligible := W.eligible
  eligible_unbounded := W.eligible_unbounded
  eligible_infinite := W.eligible_infinite
  Object := W.Object
  asSystem := fun hμ X => system (W.asSystem hμ X)
  vertex_card := fun hμ X s => W.vertex_card hμ X ((doubledFaceEquiv n).symm s)
  template := template W.template
  permitted := fun X Y f => W.permitted X Y (drop f)
  IsStructIso := fun X Y f => W.IsStructIso X Y (drop f)
  isStructIso_bijective X Y f hi := (bijective_iff f).mp (W.isStructIso_bijective X Y _ hi)
  isStructIso_refl X := by rw [drop_refl]; exact W.isStructIso_refl X
  structural_iso X Y f hi := W.structural_iso X Y _ hi
  comp f g hf hg := by rw [drop_comp]; exact W.comp _ _ hf hg
  coherent := by
    intro μ ν ρ hμ hν hρ X Y Z xy xz yz hxz hyz hs
    apply W.coherent (drop xy) (drop xz) (drop yz) hxz hyz
    intro v
    exact congrArg (fun a => a.onVertex v)
      ((drop_comp xy yz).symm.trans (congrArg drop (SystemArrow.ext hs)))
  DiagramEq := fun X Y xs ys => W.DiagramEq X Y (fun i => occEquiv _ (xs i)) (fun i =>
    occEquiv _ (ys i))
  diagram_refl X xs := W.diagram_refl X _
  diagram_symm X Y xs ys := W.diagram_symm X Y _ _
  diagram_trans X Y Z xs ys zs := W.diagram_trans X Y Z _ _ _
  diagram_empty X Y := by
    convert W.diagram_empty X Y using 1 <;> exact funext fun i => i.elim
  diagram_preserved := by
    intro α μ ν hμ hν X Y f hf xs hα hβ
    let xs' := fun i => occEquiv _ (xs i)
    have d := W.diagram_preserved X Y (drop f) hf xs' hα hβ
    exact (congrArg (W.DiagramEq X Y xs') (funext fun i => (occ_drop f (xs i)).symm)).mp d
  diagram_reindex X Y e xs ys := W.diagram_reindex X Y e _ _
  diagram_restrict := by
    intro α β μ ν hμ hν X Y xs ys us vs h
    apply W.diagram_restrict X Y _ _ _ _
    convert h using 1 <;> (funext i; cases i <;> rfl)
  diagram_iso := by
    intro α μ hμ X Y xs ys hb
    rw [W.diagram_iso _ _ _ _ hb]
    constructor
    · rintro ⟨g, hg, hm⟩
      refine ⟨arrow g, (drop_arrow g).symm ▸ hg, fun i => (occEquiv _).injective ?_⟩
      exact hm i
    · rintro ⟨f, hf, hm⟩
      exact ⟨drop f, hf, fun i => (congrArg (occEquiv _) (hm i)).trans (occ_drop f _)⟩
  diagram_count_bound := by
    intro α
    obtain ⟨b, hb⟩ := W.diagram_count_bound α
    exact ⟨b, fun μ hμ X xs => hb μ hμ X (fun i j => occEquiv _ (xs i j))⟩

theorem componentwiseIso (h : ComponentwiseIso W) : ComponentwiseIso (scheme W) := by
  intro μ hμ X Y f
  change W.IsStructIso X Y (drop f) ↔ W.permitted X Y (drop f) ∧ _
  exact (h X Y (drop f)).trans (and_congr_right fun _ => bijective_iff f)

theorem permitted_arrow {μ ν} {hμ : μ ∈ W.eligible} {hν : ν ∈ W.eligible}
    {X : W.Object μ hμ} {Y : W.Object ν hν}
    {f : SystemArrow K _ (W.asSystem hμ X) (W.asSystem hν Y)} (hf : W.permitted X Y f) :
    (scheme W).permitted X Y (arrow f) :=
  (congrArg (W.permitted X Y) (drop_arrow f)).mpr hf

theorem core (hw : IsWorkingPackageCore W) : IsWorkingPackageCore (scheme W) := by
  let e := doubledFaceEquiv.{u} n
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · intro μ hμ I _ _ A le permitted id comp cov
    let g i j h := drop (le i j h)
    have hg i j k hij hjk : (g i j hij).comp (g j k hjk) = g i k (hij.trans hjk) :=
      (drop_comp ..).symm.trans (congrArg drop (comp i j k hij hjk))
    have hcov (v) : ∃ T : Set (Σ i, ((W.asSystem hμ (A i)).obj v).carrier), #T ≤ μ ∧
        ∀ i x, ∃ d ∈ T, ∃ k hik hdk, (g i k hik).onVertex v x = (g d.1 k hdk).onVertex v d.2 := by
      obtain ⟨s, rfl⟩ := e.symm.surjective v
      obtain ⟨T, ht, hc⟩ := cov s
      refine ⟨T, ht, fun i x => ?_⟩
      obtain ⟨d, hd, k, hi, hj, he⟩ := hc i x
      exact ⟨d, hd, k, hi, hj, (DFunLike.congr_fun (drop_vertex (le i k hi) s) x).trans
        (he.trans (DFunLike.congr_fun (drop_vertex (le d.1 k hj) s) d.2).symm)⟩
    obtain ⟨U, inc, hp, hc, onto, univ⟩ := hw.1.union hμ I A g permitted
      (fun i => (congrArg drop (id i)).trans (drop_refl _)) hg hcov
    refine ⟨U, fun i => arrow (inc i), fun i => permitted_arrow W (hp i), ?_,
      fun s x => onto (e.symm s) x, ?_⟩
    · intro i j h
      exact (congrArg₂ SystemArrow.comp (arrow_drop (le i j h)).symm rfl).trans
        (congrArg arrow (hc i j h))
    · intro ν hν Z z pz cocone hle
      obtain ⟨u, hu, hc⟩ := univ hν Z (fun i => drop (z i)) pz
        (fun i j h => (drop_comp ..).symm.trans (congrArg drop (cocone i j h))) hle
      exact ⟨arrow u, permitted_arrow W hu, fun i =>
        (congrArg arrow (hc i)).trans (arrow_drop _)⟩
  · intro μ ν hμ hν X ι xs hνμ hb
    obtain ⟨Y, g, hg, cov⟩ := hw.2.1.downward hμ hν X ι (fun i => occEquiv _ (xs i)) hνμ hb
    refine ⟨Y, arrow g, permitted_arrow W hg, fun i => ?_⟩
    obtain ⟨y, hy⟩ := cov i
    refine ⟨(occEquiv _).symm y, (occEquiv _).injective ?_⟩
    exact hy.trans (congrArg g.mapOcc ((occEquiv _).apply_symm_apply y).symm)
  · intro μ ν hμ hν α β X Y xs base ext ha hb he hd
    obtain ⟨Z, g, zs, hg, hz, hD⟩ := hw.2.2.1.saturated X Y
      (fun i => occEquiv _ (xs i)) (fun i => occEquiv _ (base i)) (fun i => occEquiv _ (ext i))
      ha hb (fun i => congrArg (occEquiv _) (he i)) hd
    refine ⟨Z, arrow g, fun i => (occEquiv _).symm (zs i), permitted_arrow W hg,
      fun i => (occEquiv _).injective (((occEquiv _).apply_symm_apply _).trans (hz i)), ?_⟩
    simpa only [scheme, Equiv.apply_symm_apply] using hD
  · intro μ hμ X Y f α xs hb mono cover diag
    apply hw.2.2.2.exhaustion X Y (drop f) (fun n i => occEquiv _ (xs n i)) hb
    · intro n
      obtain ⟨j, hj⟩ := mono n
      exact ⟨j, fun i => congrArg (occEquiv _) (hj i)⟩
    · intro o
      obtain ⟨n, i, hi⟩ := cover ((occEquiv _).symm o)
      exact ⟨n, i, (congrArg (occEquiv _) hi).trans ((occEquiv _).apply_symm_apply o)⟩
    · intro n
      exact (congrArg (W.DiagramEq X Y _) (funext fun i => occ_drop f (xs n i))).mp (diag n)

end AEC.CubeScheme.Doubling
