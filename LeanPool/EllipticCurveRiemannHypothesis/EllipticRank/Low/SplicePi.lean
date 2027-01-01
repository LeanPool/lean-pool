/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Low.Cable
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HX.WirePi
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.RSumMore

/-! # Products of families of cables -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA
    OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX

theorem topSmall {G : Scale} {I : NSA.Obj} [h : G.Small I] : (⊤ : Obs G).q.Small I := h

attribute [local instance] topSmall

namespace Cable
variable {r : Reel}

/-- Force underlying wire defeq. -/
def force (a : Cable r) (w : r.K.Wire) (e : a.w = w) : Cable r :=
  ⟨w,a.J,e ▸ a.plug⟩

theorem force_eq (a : Cable r) (w) (e : a.w = w) : a.force w e = a := by
  subst w; rfl

@[legal] theorem legal_force : Legal (@force r) := by
  legal_intro P a ha w hw e he
  simpa only [force_eq] using ha

/-- The internal transport of an element along an equality of types. -/
@[internal] def icast (A B : NSA.Obj.{0}) (e : A = B) (x : A) : B :=
  ★(cast e x)

theorem icast_back {A B : NSA.Obj.{0}} (e : A = B) (x : A) :
    icast B A e.symm (icast A B e x) = x := by
  subst B; standardize; rfl

variable {I : NSA.Obj.{0}} (a : I → Cable r)

section Valid

variable [r.L.Small I]

/-- The internal family of index types of the cables `a i`. -/
abbrev strips : I ⟶ᵢ fixed (Type) :=
  opack (fun i => (a i).J)

theorem strips_eq (ha : Legal a) (i : I) : strips a i = (a i).J :=
  opack_apply (by legal) i

/-- The sigma type of the index types of a family of cables. -/
def fabric (_ha : Legal a) : NSA.Obj.{0} := ISigma (strips a)

instance fabric_small (ha : Legal a) : r.L.Small (fabric a ha) := by
  have (i : I) : r.L.Small (strips a i) := strips_eq a ha i ▸ (a i).small
  unfold fabric
  infer_instance

@[legal] theorem legal_fabric :
    Legal (fun I [r.L.Small I] => @fabric r I) := by unfold fabric strips; legal

/-- The element of the sigma type corresponding to index `j` of the `i`-th cable. -/
def locate (ha : Legal a) (i : I) (j : (a i).J) : fabric a ha :=
  ISigma.mk i (icast _ _ (strips_eq a ha i).symm j)

@[legal] theorem legal_locate : Legal (@locate r) := by unfold locate strips; legal

/-- The wire arrow selecting from the sigma-indexed tape power the coordinates belonging to cable
`i`. -/
def comb (ha : Legal a) (i : I) :
    r.K.Arr (Knobs.pi fun _ : fabric a ha => r.tape.wire)
      (Knobs.pi fun _ : (a i).J => r.tape.wire) :=
  Knobs.tuple fun j => Knobs.eval _ (locate a ha i j)

@[legal] theorem legal_comb : Legal (@comb r) := by unfold comb; legal

/-- The cable for a legal family: product wire, sigma index type and the combined plug. -/
def stitched (ha : Legal a) : Cable r :=
  ⟨Knobs.pi (fun i => (a i).w), fabric a ha,
    Knobs.tuple fun i => (a i).plug.comp (comb a ha i)⟩

@[legal] theorem legal_stitched : Legal (@stitched r) := by unfold stitched; legal

theorem stitched_edge (ha : Legal a) (Z) :
    (stitched a ha).edge Z = Zone.pi (fun i => (a i).edge Z) := by
  dsimp only [edge,stitched]
  ext y
  rw [Zone.mem_image, Zone.mem_pi]
  constructor
  · rintro ⟨x,hx,rfl⟩ i
    rw [Pin.eval_act_tuple, HX.act_comp, Zone.mem_image]
    refine ⟨_, ?_,rfl⟩
    rw [Zone.mem_pi]
    intro j
    rw [comb,Pin.eval_act_tuple,Pin.act_eval]
    exact Zone.eval_mem hx _
  · intro h
    obtain ⟨x,hx,b⟩ := Zone.lift_image (fun i => Zone.pi (fun _ => Z))
      (fun i => (a i).plug) y.eval h
    let read i j := (x i).eval (icast _ _ (strips_eq a ha i) j)
    let z (p : fabric a ha) := read (ISigma.fst p) (ISigma.snd p)
    have hz : Legal z := by unfold z read fabric strips; legal
    refine ⟨Pin.pi z,?_,?_⟩
    · rw [Zone.mem_pi]
      intro k
      rw [Pin.eval_pi]
      exact Zone.eval_mem (b _).1 _
    · refine Pin.pi_ext ?_
      intro i
      rw [Pin.eval_act_tuple, HX.act_comp, ← (b i).2]
      congr 1
      refine Pin.pi_ext ?_
      intro j
      rw [comb,Pin.eval_act_tuple,Pin.act_eval,Pin.eval_pi]
      unfold z locate
      rw [ISigma.apply_mk read]
      exact congrArg (x i).eval (icast_back (strips_eq a ha i).symm _)

end Valid

open Classical in
/-- The stitched cable when `I` is small and the family legal, and otherwise a zero-plug cable on
the product wire. -/
def draft : Cable r :=
  if h : r.L.Small I ∧ Legal a then
    letI := h.1
    stitched a h.2
  else ⟨Knobs.pi (fun i => (a i).w),fixed Unit,0⟩

theorem draft_w : (draft a).w = Knobs.pi (fun i => (a i).w) := by
  unfold draft; split <;> rfl

/-- The product of a family of cables, with wire forced to be the product of their wires. -/
def pi : Cable r :=
  (draft a).force _ (draft_w a)

theorem pi_eq [r.L.Small I] (ha : Legal a) :
    pi a = stitched a ha := by
  rw [pi,force_eq,draft,dite_eq_left ⟨inferInstance,ha⟩]

@[legal] theorem legal_pi : Legal (fun I [r.L.Small I] => @pi r I) := by
  legal_intro P I hI hsm _hsm a ha
  simp only [pi_eq _ (ha.legal _)]
  legal

/-- Compare edges avoiding casts along definitionally equal wires. -/
theorem edge_congr (x y : Cable r) (e : x = y) (Z) :
    HEq (x.edge Z) (y.edge Z) := by cases e; rfl

theorem pi_edge [r.L.Small I] (ha : Legal a) (Z) :
    (pi a).edge Z = Zone.pi (fun i => (a i).edge Z) :=
  (eq_of_heq (edge_congr _ _ (pi_eq a ha) Z)).trans (stitched_edge a ha Z)

end Cable

end OAI.NumberTheory.EllipticRank.Low
