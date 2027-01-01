/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Low.SpliceProd

/-! # Morphisms of cables -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA
    OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX

attribute [local instance] topSmall

section
variable {I : NSA.Obj.{0}} {G : Scale} [G.Small I]

open IPred

/-- The internal conjunction of two predicates on `I`. -/
@[internal] def restrictPredicate (q p : IPred I) : IPred I :=
  ★(fun i => q i ∧ p i)

theorem telescope_to (q : IPred I) (μ : IPred I → G.R)
    (h : ∀ p i, i ∉ p → μ (plus i p) ≤ μ p)
    (hm : Legal μ := by legal) :
    μ q ≤ μ emptyP := by
  have := G.small_hFinite I
  have left : restrictPredicate q fullP = q := by standardize; simp
  have right : restrictPredicate q emptyP = emptyP := by standardize; simp
  conv_lhs => rw [← left]
  rw [← right]
  refine ipred_telescope (fun p => μ (restrictPredicate q p)) ?_
  intro p i hi
  have : restrictPredicate q (plus i p) = restrictPredicate q p ∨
      restrictPredicate q (plus i p) = plus i (restrictPredicate q p) := by
    standardize
    by_cases s : q i
    · right; ext; grind
    · left; ext; grind
  rcases this with e|e
  · exact le_of_eq (congrArg μ e)
  · rw [e]
    exact h _ _ (by standardize with hi; simp [hi])

open Zone

/-- Generalizing OAI.NumberTheory.RankCircuits.HX.Codiag by adapting its proof. -/
theorem image_subtotal_le {K : Sig G} {C : HX G K} {A : K.Wire} (U : C.Zone A)
    (q : IPred I) :
    (pi (fun _ : I => U)).image (Knobs.subtotal A q) ≤ U := by
  have := G.small_hFinite I
  let P := pi (fun _ : I => U)
  let Z (p : IPred I) := U ⊔ P.image (Knobs.subtotal A p)
  have step (p : IPred I) (i : I) (hi : i ∉ p) : Z (IPred.plus i p) ≤ Z p := by
    apply sup_le le_sup_left
    rw [image_le_iff]
    intro x hx
    rw [Knobs.Coherent.subtotal_plus A hi, act_add_map, Pin.act_eval]
    exact mem_sup.mpr ⟨_,eval_mem hx i,_,act_mem_image _ hx,rfl⟩
  have bot : Z IPred.emptyP ≤ U := by
    apply sup_le le_rfl
    rw [image_le_iff]
    simp
  have eq : U = Z q := by
    apply eq_of_le_of_dim_ge le_sup_left
    exact (telescope_to q (fun p => (Z p).dim)
      (fun p i hi => dim_mono (step p i hi))).trans (dim_mono bot)
  exact le_trans (b := Z q) le_sup_right eq.ge

end

namespace Cable

variable {r : Reel} {a b c : Cable r} {I : NSA.Obj.{0}}

/-- Arrow admissibility at both ends. -/
def Takes (a b : Cable r) (f : r.K.Arr a.w b.w) : Prop :=
  ∀ Z : r.C.Zone r.tape.wire, Z = r.tape.num ∨ Z = r.tape.den →
    ∀ x : r.C.Pin ⊤ a.w, x ∈ₕ a.edge Z → r.C.act f x ∈ₕ b.edge Z

/-- The additive subgroup of wire arrows `a.w → b.w` that carry the edges of cable `a` into those of
cable `b`. -/
def taking (a b : Cable r) : AddSubgroup (r.K.Arr a.w b.w) where
  carrier := { f | Takes a b f }
  zero_mem' := by intro Z h x hx; simp
  add_mem' {f g} hf hg Z h x hx := by
    rw [HX.act_add_map]
    exact Zone.add_mem _ (hf Z h x hx) (hg Z h x hx)
  neg_mem' {f} hf Z h x hx := by
    simpa using (hf Z h x hx)

/-- The type of morphisms of cables, namely the arrows in `taking a b`. -/
abbrev Link (a b : Cable r) : Type := taking a b

/-- The underlying wire arrow of a cable morphism. -/
def baseMap (f : Link a b) : r.K.Arr a.w b.w := f.val

theorem baseTakes (f : Link a b) : Takes a b (baseMap f) := f.property

theorem byBase {f g : Link a b} (e : baseMap f = baseMap g) :
    f = g := Subtype.ext e

@[legal] theorem legal_base : Legal (@baseMap r) := by unfold baseMap; legal

theorem plotLink {P : Probe} {a b : P → Cable r} {f : ∀ p, Link (a p) (b p)}
    (h : Plot (fun p => baseMap (f p))) : Plot f := h

theorem mem_taking {f : r.K.Arr a.w b.w} (h : Takes a b f) : f ∈ taking a b := h

/-- The cable morphism given by an arrow `f` that satisfies `Takes`. -/
def clasp (a b : Cable r) (f : r.K.Arr a.w b.w) (h : Takes a b f) : Link a b := ⟨f,mem_taking h⟩

@[legal] theorem legal_clasp : Legal (@clasp r) := by unfold clasp; legal

/-- The identity morphism of a cable. -/
def id (a : Cable r) : Link a a :=
  clasp _ _ (Knobs.id _) (by intro Z h x hx; simpa)

/-- The composite of cable morphisms. -/
def comp (g : Link b c) (f : Link a b) : Link a c :=
  clasp _ _ ((baseMap g).comp (baseMap f)) (by
    intro Z h x hx; rw [HX.act_comp]; exact baseTakes g Z h _ (baseTakes f Z h x hx))

theorem prod_w (a b : Cable r) : (prod a b).w = Knobs.prod a.w b.w := rfl
theorem pi_w (c : I → Cable r) : (pi c).w = Knobs.pi (fun i => (c i).w) := rfl

/-- The pairing of two cable morphisms into the product cable. -/
def pair (f : Link c a) (g : Link c b) : Link c (prod a b) :=
  clasp _ _ ((baseMap f).pair (baseMap g)) (by
    intro Z h x hx
    rw [prod_edge]
    dsimp only [prod_w]
    simpa using And.intro (baseTakes f Z h x hx) (baseTakes g Z h x hx))

/-- The first projection from the product cable. -/
def fst (a b : Cable r) : Link (prod a b) a :=
  clasp _ _ (Knobs.fst a.w b.w)
      (by intro Z h x hx; rw [prod_edge] at hx; exact (Zone.mem_prod.mp hx).1)

/-- The second projection from the product cable. -/
def snd (a b : Cable r) : Link (prod a b) b :=
  clasp _ _ (Knobs.snd a.w b.w)
      (by intro Z h x hx; rw [prod_edge] at hx; exact (Zone.mem_prod.mp hx).2)

/-- The left inclusion into the product cable. -/
def inl (a b : Cable r) : Link a (prod a b) :=
  clasp _ _ (Knobs.inl a.w b.w) (by intro Z h x hx; rw [prod_edge]; dsimp only [prod_w]; simpa)
/-- The right inclusion into the product cable. -/
def inr (a b : Cable r) : Link b (prod a b) :=
  clasp _ _ (Knobs.inr a.w b.w) (by intro Z h x hx; rw [prod_edge]; dsimp only [prod_w]; simpa)

open Classical in
/-- The arrow `f` as a cable morphism if it satisfies `Takes`, and zero otherwise. -/
def touch (a b : Cable r) (f : r.K.Arr a.w b.w) : Link a b :=
  if h : Takes a b f then clasp a b f h else 0

theorem touch_map {f} (h : Takes a b f) : baseMap (touch a b f) = f := by
  rw [touch,dite_eq_left h]; rfl

variable {A : I → Cable r}

/-- The morphism into the product of cables assembled from a family of morphisms. -/
def tuple (f : ∀ i, Link a (A i)) : Link a (pi A) :=
  touch _ _ (Knobs.tuple (fun i => baseMap (f i)))

/-- The projection from the product of a family of cables to its `i`-th factor. -/
def eval (A : I → Cable r) (i : I) : Link (pi A) (A i) :=
  touch _ _ (Knobs.eval (fun i => (A i).w) i)

/-- The inclusion of the `i`-th factor into the product of a family of cables. -/
def single (A : I → Cable r) (i : I) : Link (A i) (pi A) :=
  touch _ _ (Knobs.single (fun i => (A i).w) i)

/-- The diagonal morphism from a cable to its `I`-fold power. -/
def diag (I : NSA.Obj.{0}) (a : Cable r) : Link a (pi (fun _ : I => a)) :=
  touch _ _ (Knobs.diag I _)

/-- The partial sum morphism from the `I`-fold power of `a` to `a` over the predicate `p`. -/
def subtotal (a : Cable r) (p : IPred I) : Link (pi (fun _ : I => a)) a :=
  touch _ _ (Knobs.subtotal a.w p)

variable [r.L.Small I]

theorem tuple_map {f : ∀ i, Link a (A i)} (hA : Legal A) (hf : Legal f) :
    baseMap (tuple f) = Knobs.tuple (fun i => baseMap (f i)) := by
  refine touch_map ?_
  intro Z h x hx
  rw [pi_edge _ hA]
  dsimp only [pi_w]
  rw [Zone.mem_pi]
  intro i
  rw [Pin.eval_act_tuple]
  exact baseTakes (f i) Z h x hx

theorem eval_map (hA : Legal A) (i : I) :
    baseMap (eval A i) = Knobs.eval (fun i => (A i).w) i := by
  refine touch_map ?_
  intro Z h x hx
  rw [pi_edge _ hA] at hx
  exact Zone.eval_mem hx i

theorem single_map (hA : Legal A) (i : I) :
    baseMap (single A i) = Knobs.single (fun i => (A i).w) i := by
  refine touch_map ?_
  intro Z h x hx
  rw [pi_edge _ hA]
  dsimp only [pi_w]
  rw [Zone.mem_pi]
  intro j
  by_cases e : j = i
  · subst j
    rw [Pin.eval_act_single_self]
    exact hx
  · rw [Pin.eval_act_single_of_ne e]
    simp

theorem diag_map : baseMap (diag I a) = Knobs.diag I a.w := by
  refine touch_map ?_
  intro Z h x hx
  rw [pi_edge _ (by legal)]
  dsimp only [pi_w]
  rw [Zone.mem_pi]
  intro i
  rwa [← Pin.act_eval, ← HX.act_comp, Knobs.Coherent.eval_diag, HX.act_id]

theorem subtotal_map (p : IPred I) :
    baseMap (subtotal a p) = Knobs.subtotal a.w p := by
  refine touch_map ?_
  intro Z h x hx
  rw [pi_edge _ (by legal)] at hx
  exact image_subtotal_le _ p (Zone.act_mem_image _ hx)

end Cable

end OAI.NumberTheory.EllipticRank.Low
