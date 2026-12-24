/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralIsolation

/-!
# The retraction-closed pair in Theorem 7.9

The mixed downward and chain union clauses suffice for this step for any finite
system shape. The input is an upper pair and its family of approximate retractions;
no isolation or freeness hypothesis is used in constructing the lower pair.
-/

@[expose] public section

namespace AEC.General

universe u
open Cardinal FirstOrder

variable {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}} {W : WorkingScheme K S}
  {ν lam : Cardinal.{u}} {hν : ν ∈ W.eligible} {hlam : lam ∈ W.eligible}

/-- A level-`ν` object embedded in a fixed level-`lam` object. -/
structure LevelSubobject (hν : ν ∈ W.eligible) (X : W.Object lam hlam) where
  /-- The object at the smaller eligible level. -/
  obj : W.Object ν hν
  /-- The arrow exhibiting the smaller object inside the ambient scheme object. -/
  into : ObjectArrow obj X
  permitted : W.permitted obj X into

/-- The occurrences in the ambient system lying in the image of the subobject. -/
def LevelSubobject.image {X : W.Object lam hlam} (A : LevelSubobject hν X) :
    Set (Occurrence K S (W.asSystem hlam X)) :=
  Set.range A.into.mapOcc

theorem LevelSubobject.card_image_le {X : W.Object lam hlam} (A : LevelSubobject hν X) :
    #A.image ≤ ν :=
  mk_range_le.trans (cardOcc A.obj)

private theorem exists_cover (hdown : HasMixedDownward W) (hνlam : ν ≤ lam)
    {X : W.Object lam hlam} (s : Set (Occurrence K S (W.asSystem hlam X))) (hs : #s ≤ ν) :
    ∃ A : LevelSubobject hν X, s ⊆ A.image := by
  obtain ⟨A, i, hi, hcov⟩ := hdown.downward hlam hν X s Subtype.val hνlam hs
  exact ⟨⟨A, i, hi⟩, fun x hx => let ⟨y, hy⟩ := hcov ⟨x, hx⟩; ⟨y, hy.symm⟩⟩

private theorem cancel_comp {X Y Z : SystemObject K S} {f g : SystemArrow K S X Y}
    (i : SystemArrow K S Y Z) (h : f.comp i = g.comp i) : f = g := by
  apply SystemArrow.ext
  intro v
  ext x
  exact (i.onVertex v).injective (DFunLike.congr_fun (congrArg (fun a => a.onVertex v) h) x)

/-- The chain union has exactly the union of the stage images in the common ambient. -/
private theorem exists_image_union (hu : HasChainUnions W) (hνlam : ν ≤ lam)
    {X : W.Object lam hlam} (A : ℕ → LevelSubobject hν X) (hA : Monotone fun n => (A n).image) :
    ∃ U : LevelSubobject hν X, U.image = ⋃ n, (A n).image := by
  classical
  let obj (n : ULift.{u} ℕ) := (A n.down).obj
  let toX (n : ULift.{u} ℕ) := (A n.down).into
  have fac (i j : ULift.{u} ℕ) (hij : i ≤ j) :
      ∃ g : ObjectArrow (obj i) (obj j), W.permitted (obj i) (obj j) g ∧
        g.comp (toX j) = toX i := by
    exact factorImage (toX i) (toX j) (A i.down).permitted (A j.down).permitted
      fun a => by
        obtain ⟨b, hb⟩ := hA hij (Set.mem_range_self a)
        exact ⟨b, hb.symm⟩
  choose g hg hcomp using fac
  have hrefl (i : ULift.{u} ℕ) : g i i le_rfl = SystemArrow.refl _ := by
    apply cancel_comp (toX i)
    rw [hcomp]
    rfl
  have htrans (i j k : ULift.{u} ℕ) (hij : i ≤ j) (hjk : j ≤ k) :
      (g i j hij).comp (g j k hjk) = g i k (hij.trans hjk) := by
    apply cancel_comp (toX k)
    rw [SystemArrow.comp_assoc, hcomp, hcomp, hcomp]
  obtain ⟨U, inc, _, _, hcover, hfactor⟩ := hu.union hν (ULift.{u} ℕ) obj g hg hrefl htrans (by
    intro v
    refine ⟨Set.univ, ?_, fun i x => ⟨⟨i, x⟩, Set.mem_univ _, i, le_rfl, le_rfl, rfl⟩⟩
    have hω : #(ULift.{u} ℕ) ≤ ν := by
      simpa [mk_uLift, mk_nat, lift_aleph0] using W.eligible_infinite ν hν
    have hcard : #(ULift.{u} ℕ) * ν ≤ ν :=
      mul_le_of_le (W.eligible_infinite _ hν) hω le_rfl
    simpa [mk_univ, mk_sigma, show (fun n => #((W.asSystem hν (obj n)).obj v).carrier) =
      fun _ => ν from funext (fun n => W.vertex_card hν (obj n) v),
      sum_const, lift_id, mk_uLift, mk_nat, lift_aleph0] using hcard)
  obtain ⟨iU, hiU, hU⟩ := hfactor hlam X toX (fun i => (A i.down).permitted) hcomp hνlam
  refine ⟨⟨U, iU, hiU⟩, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨⟨v, x⟩, rfl⟩
    obtain ⟨i, y, hy⟩ := hcover v x
    have heq : (inc i).mapOcc ⟨v, y⟩ = ⟨v, x⟩ := congrArg (Sigma.mk v) hy
    exact Set.mem_iUnion.mpr ⟨i.down, ⟨⟨v, y⟩, by
      change (toX i).mapOcc _ = _
      rw [← hU i, SystemArrow.mapOcc_comp, heq]⟩⟩
  · intro x hx
    obtain ⟨n, ⟨a, ha⟩⟩ := Set.mem_iUnion.mp hx
    refine ⟨(inc (ULift.up n)).mapOcc a, ?_⟩
    exact (congrArg (fun f => f.mapOcc a) (hU (ULift.up n))).trans ha

/-- The mixed-level square in Theorem 7.9, with anchors in the base and the mark
in the top. Each selected retraction sends the whole lower top into the lower base,
not just each bounded tuple contained in a single stage of the construction. -/
theorem exists_retraction_closed_pair (hdown : HasMixedDownward W) (hu : HasChainUnions W)
    (hνlam : ν ≤ lam) {B U : W.Object lam hlam} (f : ObjectArrow B U) (hf : W.permitted B U f)
    {ι : Type u} (hι : #ι ≤ ν) (r : ι → ObjectArrow U B)
    (s : Set (Occurrence K S (W.asSystem hlam B))) (hs : #s ≤ ν)
    (t : Set (Occurrence K S (W.asSystem hlam U))) (ht : #t ≤ ν) :
    ∃ (A : LevelSubobject hν B) (V : LevelSubobject hν U) (g : ObjectArrow A.obj V.obj),
      W.permitted A.obj V.obj g ∧ g.comp V.into = A.into.comp f ∧
      s ⊆ A.image ∧ t ⊆ V.image ∧ ∀ i, (r i).mapOcc '' V.image ⊆ A.image := by
  classical
  have hν0 := W.eligible_infinite ν hν
  have hunion {α : Type u} (x y : Set α) (hx : #x ≤ ν) (hy : #y ≤ ν) :
      #(x ∪ y : Set α) ≤ ν :=
    (mk_union_le _ _).trans ((add_le_add hx hy).trans (add_eq_self hν0).le)
  have pair (s' : Set (Occurrence K S (W.asSystem hlam B))) (hs' : #s' ≤ ν)
      (t' : Set (Occurrence K S (W.asSystem hlam U))) (ht' : #t' ≤ ν) :
      ∃ (A : LevelSubobject hν B) (V : LevelSubobject hν U),
        s' ⊆ A.image ∧ t' ⊆ V.image ∧ f.mapOcc '' A.image ⊆ V.image := by
    obtain ⟨A, hA⟩ := exists_cover hdown hνlam s' hs'
    obtain ⟨V, hV⟩ := exists_cover hdown hνlam (t' ∪ f.mapOcc '' A.image)
      (hunion _ _ ht' (mk_image_le.trans A.card_image_le))
    exact ⟨A, V, hA, fun _ hx => hV (Or.inl hx), fun _ hx => hV (Or.inr hx)⟩
  choose nextA nextV hA hV hfAV using pair
  let step (A : LevelSubobject hν B) (V : LevelSubobject hν U) :=
    A.image ∪ ⋃ i, (r i).mapOcc '' V.image
  have hstep (A : LevelSubobject hν B) (V : LevelSubobject hν U) : #(step A V) ≤ ν := by
    apply hunion _ _ A.card_image_le
    apply (mk_iUnion_le _).trans
    exact (mul_le_mul' hι (ciSup_le' fun i => mk_image_le.trans V.card_image_le)).trans
      (mul_eq_self hν0).le
  let stages : ℕ → LevelSubobject hν B × LevelSubobject hν U :=
    Nat.rec (nextA s hs t ht, nextV s hs t ht) fun _ p =>
      (nextA (step p.1 p.2) (hstep p.1 p.2) p.2.image p.2.card_image_le,
        nextV (step p.1 p.2) (hstep p.1 p.2) p.2.image p.2.card_image_le)
  let A (n : ℕ) := (stages n).1
  let V (n : ℕ) := (stages n).2
  have ls (n : ℕ) : step (A n) (V n) ⊆ (A (n + 1)).image :=
    hA _ _ _ _
  have hAV (n : ℕ) : f.mapOcc '' (A n).image ⊆ (V n).image := by
    cases n
    · exact hfAV _ _ _ _
    · exact hfAV _ _ _ _
  obtain ⟨A', hA'⟩ := exists_image_union hu hνlam A
    (monotone_nat_of_le_succ fun n x hx => ls n (Or.inl hx))
  obtain ⟨V', hV'⟩ := exists_image_union hu hνlam V (monotone_nat_of_le_succ fun _ => hV _ _ _ _)
  have hrange : f.mapOcc '' A'.image ⊆ V'.image := by
    rw [hA', hV']
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ha
    exact Set.mem_iUnion.mpr ⟨n, hAV n ⟨a, hn, rfl⟩⟩
  obtain ⟨g, hg, hsq⟩ := factorImage (A'.into.comp f) V'.into
    (W.comp _ _ A'.permitted hf) V'.permitted (fun a => by
      obtain ⟨v, hv⟩ := hrange ⟨_, Set.mem_range_self a, rfl⟩
      exact ⟨v, hv.symm⟩)
  refine ⟨A', V', g, hg, hsq, ?_, ?_, fun i => ?_⟩
  · rw [hA']
    exact fun x hx => Set.mem_iUnion.mpr ⟨0, hA s hs t ht hx⟩
  · rw [hV']
    exact fun x hx => Set.mem_iUnion.mpr ⟨0, hV s hs t ht hx⟩
  · rw [hV', hA']
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨n + 1, ls n (Or.inr (Set.mem_iUnion.mpr ⟨i, ⟨x, hn, rfl⟩⟩))⟩


end AEC.General
