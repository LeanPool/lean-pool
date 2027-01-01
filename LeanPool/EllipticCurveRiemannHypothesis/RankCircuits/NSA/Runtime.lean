/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: bounded-history NSA model. -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.Boot

/-!
# Low-level primitives for the `standardize` tactic and ★ syntax

Runtime for the internal-value quotation `★(t)`. The term elaborator encodes
the internal values of captures in a dependent environment (`Γ`), pushes
expressions of the standard variables along this environment. This behavior
can be recovered when transferring out of the ultrapower, using
the compatibility lemmas in this file. There are junk values on malformed
environments; as usual the declarations *actually elaborated*, rather than
the elaboration algorithm, are checked, and all transfers have to type-check
(including type compatibility through the environment). No claims about
verification of the metaprogram. Intermediate machinery of our proof, not
for use in stating the final target.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter ShelfModel
variable {j : Stage}

/-- Reducibility barrier for implementation-heavy primitives. -/
noncomputable def sealImpl {α : Sort u} (a : α) : {x // x = a} := Classical.choice ⟨⟨a,rfl⟩⟩

/-- The value `a` obtained through the sealed wrapper `sealImpl`, so that it does not unfold to `a`
definitionally. -/
def sealOp {α : Sort u} (a : α) : α := (sealImpl a).val

theorem sealOp_eq {α : Sort u} (a : α) : sealOp a = a := (sealImpl a).property

/-- Like `std (α:=Prop)` but transfers the proposition. -/
def truthData (p : Prop) := std p

namespace Transfer

/-- Proposition transfers with the indicated meaning. -/
def Tr (j : Stage) (p : Prop) (q : Sample → Prop) := p ↔ ∀ᶠ i in base j, q i

/-- The identity function on propositions, used as a marker wrapper around `p`. -/
def Use (p : Prop) := p

theorem Tr.use {p : Prop} : Tr j (Use p) (fun _ => p) :=
  eventually_const.symm

theorem finish (p : Prop) (q : Sample → Prop) (t : Tr j p q) (h : ∀ i, q i) : p :=
  t.mpr (Filter.Eventually.of_forall h)

/-- During closure over captures, continuation need only apply if the
current stage is large enough ('b ≤ j', with threshold 'b' depending on
supports of pending fixed-type captures). This allows an optimization
keeping the stage and avoiding reindexing in 'dischargeFixed'. -/
def Need (j b : Stage) (p : Prop) := b ≤ j → p

theorem doneBase (j : Stage) (p : Prop) (h : p) : Need j .first p := fun _ => h

theorem doneClose (b : Stage) (p : Prop) (h : ∀ j, Need j b p) : p := h b le_rfl

/-- The stage obtained by joining `b` with the support of the payload of the element `x` of `I`. -/
def charge (b : Stage) (I : Obj.{u}) (x : I) :=
  b.joint (GermKit.support (payload x))

/-- Discharge a data capture by introducing its shadow. -/
theorem discharge (b : Stage) (p : Prop) (I : Obj.{u}) (x : I) (a : Sample → Type u)
    (t : Rep j I a)
    (f : ∀ (r : Reidx j) (y : ∀ i, a (r i)), Rep r.stage x y → Need r.stage b p) :
    Need j b p :=
  let ⟨r,y,h⟩ := t.exists_rep x
  fun e => f r y h (e.trans r.le)

/-- Optimization for fixed type families. -/
theorem dischargeFixed (b : Stage) (p : Prop) (I : Obj.{u}) (x : I) (a : Type u)
    (t : Rep j I (fun _ => a))
    (f : ∀ (y : Sample → a), Rep j x y → Need j b p) :
    Need j (charge b I x) p := by
  intro e
  obtain ⟨r,hr,y,hy⟩ := GermKit.exists_pay_here
    ((tok_payload x).trans (rep_obj.mp t)) ((Stage.le_joint_right ..).trans e)
  have : Rep r.stage x y := hy.symm
  rw [hr] at this
  exact f y this ((Stage.le_joint_left ..).trans e)

theorem dischargeProof (b : Stage) (p q : Prop) (h : q) (a : Sample → Prop)
    (t : Tr j q a)
    (f : ∀ (r : Reidx j), (∀ i, a (r i)) → Need r.stage b p) :
    Need j b p :=
  let ⟨r,_,g⟩ := reindex_of_eventually (t.mp h)
  fun e => f r g (e.trans r.le)

theorem tr_const (p : Prop) : Tr j p (fun _ => p) :=
  eventually_const.symm

theorem tr_std (α : Type u) (x : α) : Rep j (std x) (fun _ => x) := rep_std j _

theorem tr_eq (I : Obj.{u}) (a : Sample → Type u) (x y : I)
    (x' y' : ∀ i, a i) (h : Rep j x x') (g : Rep j y y') :
    Tr j (x=y) (fun i => x' i = y' i) :=
  h.eq_iff g

theorem tr_and (p q : Prop) (p' q' : Sample → Prop) (h : Tr j p p') (g : Tr j q q') :
    Tr j (p ∧ q) (fun i => p' i ∧ q' i) :=
  (and_congr h g).trans eventually_and.symm

theorem tr_or (p q : Prop) (p' q' : Sample → Prop) (h : Tr j p p') (g : Tr j q q') :
    Tr j (p ∨ q) (fun i => p' i ∨ q' i) :=
  (or_congr h g).trans Ultrafilter.eventually_or.symm

theorem tr_not (p : Prop) (p' : Sample → Prop) (h : Tr j p p') :
    Tr j (¬ p) (fun i => ¬ p' i) :=
  (not_congr h).trans Ultrafilter.eventually_not.symm

theorem tr_arrow (p q : Prop) (p' q' : Sample → Prop) (h : Tr j p p') (g : Tr j q q') :
    Tr j (p → q) (fun i => p' i → q' i) := by
  simpa [imp_iff_not_or] using tr_or _ _ _ _ (tr_not _ _ h) g

theorem tr_iff (p q : Prop) (p' q' : Sample → Prop) (h : Tr j p p') (g : Tr j q q') :
    Tr j (p ↔ q) (fun i => p' i ↔ q' i) := by
  have u : ∀ᶠ i in base j, (p ↔ p' i) := by
    by_cases hp : p
    · exact (h.mp hp).mono fun _ hi => iff_of_true hp hi
    · exact ((tr_not _ _ h).mp hp).mono fun _ hi => iff_of_false hp hi
  have v : ∀ᶠ i in base j, (q ↔ q' i) := by
    by_cases hq : q
    · exact (g.mp hq).mono fun _ hi => iff_of_true hq hi
    · exact ((tr_not _ _ g).mp hq).mono fun _ hi => iff_of_false hq hi
  exact eventually_const.symm.trans
    (eventually_congr ((u.and v).mono fun _ h => iff_congr h.1 h.2))

private theorem reidx_ev (r : Reidx j) {p : Sample → Prop} :
    (∀ᶠ i in base r.stage, p (r i)) ↔ ∀ᶠ i in base j, p i :=
  eventually_congr (r.eqv.mono fun _ h => iff_of_eq (congrArg p h))

theorem tr_ex (I : Obj.{u}) (a : Sample → Type u) (p : I → Prop) (q : ∀ i, a i → Prop)
    (h : Rep j I a)
    (f : ∀ (x : I) (r : Reidx j) (y : ∀ i, a (r i)), Rep r.stage x y →
      Tr r.stage (p x) (fun i => q (r i) (y i))) :
    Tr j (∃ x, p x) (fun i => ∃ y, q i y) := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨r,y,e⟩ := h.exists_rep x
    apply (reidx_ev r).mp
    exact ((f x r y e).mp hx).mono fun i hi => ⟨y i,hi⟩
  · intro he
    obtain ⟨r,_,hr⟩ := reindex_of_eventually he
    let y := fun i => (hr i).choose
    obtain ⟨x,hxy⟩ := (h.reidx r).exists_represented y
    exact ⟨x,(f x r y hxy).mpr (Filter.Eventually.of_forall fun i => (hr i).choose_spec)⟩

theorem tr_fact (p : Prop) (q : Sample → Prop) (h : Tr j p q) :
    Tr j (Fact p) q := fact_iff.trans h

theorem tr_nonempty (I : Obj.{u}) (a : Sample → Type u) (h : Rep j I a) :
    Tr j (Nonempty I) (fun i => Nonempty (a i)) := by
  simpa using tr_ex I a (fun _ => True) (fun _ _ => True) h
    (fun _ _ _ _ => tr_const True)

theorem tr_all (I : Obj.{u}) (a : Sample → Type u) (p : I → Prop) (q : ∀ i, a i → Prop)
    (h : Rep j I a)
    (f : ∀ (x : I) (r : Reidx j) (y : ∀ i, a (r i)), Rep r.stage x y →
      Tr r.stage (p x) (fun i => q (r i) (y i))) :
    Tr j (∀ x, p x) (fun i => ∀ y, q i y) := by
  have t := tr_not _ _ (tr_ex I a (fun x => ¬ p x) (fun i y => ¬ q i y) h
    (fun x r y g => tr_not _ _ (f x r y g)))
  simpa using t

theorem tr_imp (p : Prop) (q : Sample → Prop) (b : p → Prop) (c : ∀ i, q i → Prop)
    (h : Tr j p q)
    (f : ∀ (x : p) (r : Reidx j) (y : ∀ i, q (r i)), Tr r.stage (b x) (fun i => c (r i) (y i))) :
    Tr j (∀ x, b x) (fun i => ∀ y, c i y) := by
  by_cases hp : p
  · obtain ⟨r,_,hr⟩ := reindex_of_eventually (h.mp hp)
    exact (forall_prop_of_true hp).trans (((f hp r hr).trans
      (eventually_congr (Filter.Eventually.of_forall fun i =>
          (forall_prop_of_true (hr i)).symm))).trans
        (reidx_ev r (p:=fun i => ∀ y, c i y)))
  · exact iff_of_true (fun x => (hp x).elim)
      (((tr_not _ _ h).mp hp).mono fun _ hi y => (hi y).elim)

theorem rep_truthData (p : Prop) (q : Sample → Prop) (h : Tr j p q) :
    Rep j (truthData p) q := by
  apply rep_hy.mpr
  change GermKit.g j (fun _ => p) = GermKit.g j q
  apply GermKit.geq.mpr
  change ∀ᶠ i in base j, p = q i
  simpa [eq_iff_iff] using (tr_iff _ _ _ _ (tr_const p) h).mp Iff.rfl

theorem rep_rewrite (I : Obj.{u}) (x y : I) (h : x = y)
    (a : Sample → Type u) (s : ∀ i, a i) (p : Rep j y s) : Rep j x s :=
  h.symm ▸ p

theorem tr_rewrite (x y : Prop) (h : x = y)
    (s : Sample → Prop) (p : Tr j y s) : Tr j x s :=
  h.symm ▸ p

namespace Prog

open GermKit

/-- Environment encoded with an extra invalid-state value. -/
abbrev Env (Γ : Type u) := Hy (Option Γ)

/-- Valid environment representing a sequence. -/
def Models (j : Stage) {Γ : Type u} (e : Env Γ) (s : Sample → Γ) :=
  germEquiv _ e = g j (fun i => some (s i))

/-- The empty internal environment, the standard copy of `some ()`. -/
def empty : Env Unit := std (some ())

theorem models_empty : Models j empty (fun _ => ()) := rfl

/-- Extends an optional environment by a dynamically typed value `d`, giving `none` if its type is
not the expected `α s`. -/
def pushDyn {Γ : Type u} (α : Γ → Type v) (γ : Option Γ) (d : D) :
    Option (Sigma α) :=
  γ.bind fun s => by
    classical
    exact if h : d.type = α s then some ⟨s,cast h d.val⟩ else none

theorem pushDyn_some {Γ : Type u} (α : Γ → Type v) (s : Γ) (y : α s) :
    pushDyn α (some s) ⟨_,y⟩ = some ⟨s,y⟩ := by
  simp [pushDyn]

/-- Extend environment by an internal datum. Decoded using its own payload;
tell the runner the expected standard type family. -/
def pushImpl (Γ : Type u) (α : Γ → Type v) (I : Obj.{v})
    (e : Env Γ) (x : I) : Env (Sigma α) :=
  (germEquiv _).symm
    (G.map₂ (pushDyn α) (germEquiv _ e) (payload x))

/-- The sealed form of `pushImpl`, extending an internal environment with a value. -/
def push := sealOp pushImpl.{u,v}

theorem push_impl : push.{u,v} = pushImpl := sealOp_eq _

theorem models_push (Γ : Type u) (α : Γ → Type v) (I : Obj.{v})
    (e : Env Γ) (x : I) (s : Sample → Γ) (y : ∀ i, α (s i))
    (t : Models j e s) (h : Rep j x y) :
    Models j (push Γ α I e x) (fun i => ⟨s i, y i⟩) := by
  rw [push_impl]
  unfold Models pushImpl
  rw [Equiv.apply_symm_apply, h, t]
  exact geq.mpr (Filter.Eventually.of_forall fun i => pushDyn_some α (s i) (y i))

/-- Restricts an optional environment to the subtype where `P` holds, giving `none` when `P` fails.
-/
def assertDyn {Γ : Type u} (P : Γ → Prop) (γ : Option Γ) : Option (Subtype P) :=
  γ.bind fun s => by classical exact if h : P s then some ⟨s,h⟩ else none

/-- Extend by proof. The extra arguments serve as hints for transfer. -/
def assumeProofImpl (Γ : Type u) (P : Γ → Prop) (_p : Prop)
    (e : Env Γ) (_x : _p) : Env (Subtype P) :=
  (germEquiv _).symm (G.map (assertDyn P) (germEquiv _ e))

/-- The sealed form of `assumeProofImpl`, the environment operation recording an assumed proof. -/
def assumeProof := sealOp assumeProofImpl.{u}

theorem assumeProof_impl : assumeProof.{u} = assumeProofImpl := sealOp_eq _

theorem models_assumeProof (Γ : Type u) (P : Γ → Prop) (p : Prop)
    (e : Env Γ) (x : p)
    (s : Sample → Γ) (y : ∀ i, P (s i))
    (t : Models j e s) :
    Models j (assumeProof Γ P p e x) (fun i => ⟨s i,y i⟩) := by
  rw [assumeProof_impl]
  unfold Models assumeProofImpl
  rw [Equiv.apply_symm_apply, t]
  change g j (fun i => assertDyn P (some (s i))) = _
  exact geq.mpr (Filter.Eventually.of_forall fun i => by
    simp [assertDyn, y i])

theorem Models.reidx {Γ : Type u} {e : Env Γ} {s : Sample → Γ}
    (t : Models j e s) (r : Reidx j) :
    Models r.stage e (fun i => s (r i)) := t.trans (g_reidx _ _).symm

/-- Evaluate type family at environment. -/
def readTypeImpl (Γ : Type u) (F : Γ → Type v) (e : Env Γ) : Obj.{v} :=
  (germEquiv _).symm
    (G.map (fun γ => Option.elim γ PEmpty F) (germEquiv _ e))

/-- The sealed form of `readTypeImpl`, reading an internal type out of an environment. -/
def readType := sealOp readTypeImpl.{u,v}

theorem readType_impl : readType.{u,v} = readTypeImpl := sealOp_eq _

theorem rep_readType (Γ : Type u) (F : Γ → Type v)
    (e : Env Γ) (s : Sample → Γ) (t : Models j e s) :
    Rep j (readType Γ F e) (fun i => F (s i)) := by
  apply rep_hy.mpr
  rw [readType_impl]
  unfold readTypeImpl
  rw [Equiv.apply_symm_apply, t]
  rfl

/-- The proposition that the germ of the family `F` of predicates holds along the environment `e`,
false where empty. -/
def readPropImpl (Γ : Type u) (F : Γ → Prop) (e : Env Γ) :=
  Germ.LiftPred (fun γ => Option.elim γ False F) (germEquiv _ e).val

/-- The sealed form of `readPropImpl`, reading a proposition out of an environment. -/
def readProp := sealOp readPropImpl.{u}

theorem readProp_impl : readProp.{u} = readPropImpl := sealOp_eq _

theorem tr_readProp (Γ : Type u) (F : Γ → Prop)
    (e : Env Γ) (s : Sample → Γ) (t : Models j e s) :
    Tr j (readProp Γ F e) (fun i => F (s i)) := by
  rw [readProp_impl]
  unfold readPropImpl
  rw [t]
  exact Iff.rfl

/-- The germ of dynamically typed values obtained by applying `f` along the environment `e`, with a
unit default. -/
def result {Γ : Type u} {α : Γ → Type v} (f : ∀ s, α s)
    (e : Env Γ) : G D :=
  G.map (fun γ => Option.elim γ ⟨PUnit, PUnit.unit⟩ (fun s => ⟨_,f s⟩)) (germEquiv _ e)

theorem result_ok {Γ : Type u} {α : Γ → Type v} (f : ∀ s, α s)
    {e : Env Γ} {s : Sample → Γ} (t : Models j e s) :
    result f e = pay j (fun i => f (s i)) := by
  unfold result
  rw [t]
  rfl

/-- The condition that the germ of values of `f` along `e` has the token of the object `I`. -/
def Fits (Γ : Type u) (α : Γ → Type v) (f : ∀ s, α s)
    (e : Env Γ) (I : Obj.{v}) :=
  tok (result f e) = I.token

theorem fits (Γ : Type u) (α : Γ → Type v) (f : ∀ s, α s)
    (e : Env Γ) (I : Obj.{v})
    (s : Sample → Γ) (t : Models j e s)
    (ti : Rep j I (fun i => α (s i))) :
    Fits Γ α f e I := by
  unfold Fits
  rw [result_ok f t, tok_pay, rep_obj.mp ti]

/-- The element of `I` whose payload is the value of `f` along `e`, given that this value fits `I`.
-/
def readImpl (Γ : Type u) (α : Γ → Type v) (f : ∀ s, α s)
    (e : Env Γ) (I : Obj.{v})
    (h : Fits Γ α f e I) : I :=
  fromPayload I (result f e) h

/-- The sealed form of `readImpl`, reading an element of an internal type out of an environment. -/
def read := sealOp readImpl.{u,v}

theorem read_impl : read.{u,v} = readImpl := sealOp_eq _

theorem rep_read (Γ : Type u) (α : Γ → Type v) (f : ∀ s, α s)
    (e : Env Γ) (I : Obj.{v}) (h : Fits Γ α f e I)
    (s : Sample → Γ) (t : Models j e s) :
    Rep j (read Γ α f e I h) (fun i => f (s i)) := by
  rw [read_impl]
  exact (payload_fromPayload ..).trans (result_ok f t)

end Prog
end Transfer
end OAI.NumberTheory.RankCircuits.NSA
