/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.PlateBuild.Line

/-! # Slugs, stamps and trays of letters -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.PlateBuild
open OAI.NumberTheory.RankCircuits NSA Growth Engine HX Little

open Scale
attribute [local implicit_reducible] Knobs.prod Knobs.pi font
variable {D G : Scale} {kx : Sig G} {C : HX G kx} {h : D ≤ G} {X : C.Obj}
variable {p : Plate h X}
variable {A B R T : Wire D}

section
variable (I : Type)

open scoped Classical in
/-- The font key with number `n`. -/
def address (n : ℕ) : font.Key := ⟨.unit,0,⟨⟨0,0,n,.inl 0⟩,.inl 0⟩⟩

open scoped Classical in
/-- Assign distinct keys in finite case. -/
def slug : I → font.Key :=
  if h : Finite I then
    letI := h; letI := Fintype.ofFinite I
    fun i => address (Fintype.equivFin I i)
  else fun _ => address 0

open scoped Classical in
lemma slug_inj [Finite I] : Function.Injective (slug I) := by
  let := Fintype.ofFinite I
  intro i j e
  simp only [slug, show Finite I from inferInstance, ↓reduceDIte, address, Alphabet.Key.mk.injEq,
    true_and] at e
  exact (Fintype.equivFin I).injective
    (Fin.ext (congrArg (fun key => key.owner.nonce) e))

open scoped Classical in
/-- Standard construction of generic output using those keys. -/
def plate : font.Expr I :=
  if h : Finite I then
    letI := h; letI := Fintype.ofFinite I
    ⟨fun k i => if slug I i = k then 1 else 0,
     Trunc.mk ⟨Finset.univ.val.map (slug I),by
       intro k
       simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and]
       apply or_iff_not_imp_left.mpr; intro h
       funext i
       exact ite_eq_right (fun e => h ⟨i,e⟩)⟩⟩
  else 0

end

open scoped Classical in
/-- The internal map `slug I` from `I` to keys. -/
@[internal] def lettersAt (I : NSA.Obj.{0}) : I ⟶ᵢ keys letters := ★(slug I)

open scoped Classical in
/-- The internal expression `plate I` on the target of `I`. -/
@[internal] def stamp (I : NSA.Obj.{0}) : Expr (tgt I) := ★(plate I)

variable {I : NSA.Obj.{0}}

open scoped Classical in
lemma stamp_dot [hi : HFinite I] (k t j) (i : I) :
    dot ((stamp I).row k t j) i ∈ D.intRing := by
  have e : dot ((stamp I).row k t j) i = 0 ∨ dot ((stamp I).row k t j) i = 1 := by
    standardize with hi
    rw [plate,dite_eq_left (inferInstance : Finite I)]
    change (if _ then _ else _) = _ ∨ (if _ then _ else _) = _
    split <;> simp
  rcases e with h|h <;> simp [h]

open scoped Classical in
lemma stamp_entry [hi : HFinite I] (k : Key letters) (i : I) :
    dot ((stamp I).row k.tag k.time k.store) i =
      if lettersAt I i = k then 1 else 0 := by
  standardize with hi
  rw [plate,dite_eq_left hi]
  rfl

open scoped Classical in
lemma stamp_support [HFinite I] (k : Key letters) (m : k ∈ (stamp I).support) :
    ∃ i, lettersAt I i = k := by
  by_contra! e
  apply Expr.mem_support.mp m
  exact coef_ext (fun i => by simp [stamp_entry,e])

open scoped Classical in
lemma time_at (i : I) : Key.time (lettersAt I i) = 0 := by
  standardize; unfold slug; split <;> rfl

open scoped Classical in
lemma letters_inj [hi : HFinite I] : Function.Injective (lettersAt I) := by
  intro x y e; standardize with hi e; exact slug_inj I e

open scoped Classical in
/-- The singleton set of the slug of each element. -/
@[internal] def trays (I : NSA.Obj.{0}) : I ⟶ᵢ HFinset (keys letters) :=
  ★(fun i => {slug I i})

open scoped Classical in
lemma trays_eq (i : I) : trays I i = {lettersAt I i} := by standardize; rfl

open scoped Classical in
lemma stamp_light [D.Small I] : D.Light (stamp I).support := by
  have := D.small_hFinite I
  refine light_mono (light_gather (f := trays I) (fun _ => by rw [trays_eq]; infer_instance)) ?_
  intro k m
  obtain ⟨i,rfl⟩ := stamp_support k m
  exact (mem_gather inferInstance).mpr ⟨i,by simp [trays_eq]⟩

open scoped Classical in
/-- Budgeted expression with identity scan on `selfLine`. -/
def generic (p : Plate h X) (A : Wire D) : Sigil p A :=
  ⟨stamp A.ix,by
    have := D.small_hFinite A.ix
    refine ⟨⟨stamp_light,?_⟩,fun k t j => small_dot.mpr (stamp_dot k t j)⟩
    intro k m
    obtain ⟨i,rfl⟩ := stamp_support k m
    exact ⟨trivial,by rw [time_at]; trop⟩⟩

open scoped Classical in
@[legal] lemma legal_generic : Legal (generic p) := by unfold generic; legal

open scoped Classical in
/-- The line given by the letters of the wire itself. -/
abbrev selfLine (A : Wire D) : Line A := lettersAt A.ix

open scoped Classical in
lemma scan_generic :
    scan (selfLine A) (generic p A) = Hom.id _ := by
  have := D.small_hFinite A.ix
  suffices form (selfLine A) (generic p A) = Little.id A by rw [scan,this,run_id]
  refine MatZ.eq_of_entries fun i j => Subtype.ext ?_
  simp [form_apply,selfLine,generic,stamp_entry,letters_inj.eq_iff,Little.id,
    MatZ.id_entry,apply_ite]

end OAI.NumberTheory.EllipticRank.PlateBuild
