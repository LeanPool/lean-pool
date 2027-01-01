/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HX.Pi
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.HX.Image

/-!
# Product subspaces and meets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {I : NSA.Obj.{0}} [G.Small I]
variable {X Y Z : C.Obj} {A B : I → C.Obj}

namespace Obj.Sub

/-- Product of subspaces. -/
def pi (U : ∀ i, (A i).Sub) : (Πₕ i, A i).Sub :=
  (Πₕ i, A i).hull (Zone.pi fun i => (U i).zone)

@[legal] theorem legal_pi : Legal (@pi G kx C) := by unfold pi; legal

variable {U V : ∀ i, (A i).Sub}

theorem zone_pi (hA : Legal A := by legal) (hU : Legal U := by legal) :
    (pi U).zone = Zone.pi fun i => (U i).zone := by
  simp only [pi,hull]
  rw [piNum, ite_eq_left hA, inf_eq_left.mpr, sup_eq_left.mpr]
  · exact Zone.pi_mono (fun i => (U i).lo)
  · exact Zone.pi_mono (fun i => (U i).hi)

theorem eval_mem {x : (Πₕ i, A i).El s} (h : x ∈ₕ pi U) (i : I) : x.eval i ∈ₕ U i := by
  rw [pi,Obj.mem_hull] at h
  obtain ⟨p,k,hp,rfl⟩ := h
  rw [El.eval_view]
  exact view_mem.mpr (Zone.eval_mem k i)

@[simp] theorem mem_pi [s.q.Small I] {x : (Πₕ i, A i).El s}
    (hA : Legal A := by legal) (hU : Legal U := by legal) :
    x ∈ₕ pi U ↔ ∀ i, x.eval i ∈ₕ U i := by
  induction x using El.ind with | view p hp =>
  refine view_mem.trans ?_
  rw [zone_pi, Zone.mem_pi]
  refine forall_congr' fun i => ?_
  rw [El.eval_view]
  exact view_mem.symm

theorem pi_mono (h : ∀ i, U i ≤ V i)
    (hA : Legal A := by legal) (hV : Legal V := by legal) :
    pi U ≤ pi V := by
  rw [le_iff]; intro x hx
  rw [mem_pi]
  exact fun i => h i (eval_mem hx i)

@[simp] theorem pi_bot :
    pi (fun i => (⊥ : (A i).Sub)) = ⊥ := by
  rw [eq_bot_iff,le_iff]
  intro x hx
  rw [mem_bot]
  ext i
  simpa using eval_mem hx i

@[simp] theorem pi_top (hA : Legal A := by legal) :
    pi (fun i => (⊤ : (A i).Sub)) = ⊤ := by
  ext; simp (disch := licit)

theorem pi_inf
    (hA : Legal A := by legal) (hU : Legal U := by legal) (hV : Legal V := by legal) :
    pi (fun i => U i ⊓ V i) = pi U ⊓ pi V := by
  ext; simp (disch := licit) [forall_and]

end Obj.Sub

theorem Descends.diag (I : NSA.Obj.{0}) [G.Small I] (X : C.Obj) :
    Descends X (Πₕ _ : I, X) (Knobs.diag I X.wire) := by
  apply Descends.mk'
  · rw [Obj.pi_num]
    intro p hp
    rw [Zone.mem_pi]
    intro i
    rwa [Pin.eval, ← act_comp, Knobs.Coherent.eval_diag, act_id]
  · rw [Obj.pi_den]
    intro p hp
    rw [Zone.mem_pi]
    intro i
    rwa [Pin.eval, ← act_comp, Knobs.Coherent.eval_diag, act_id]

namespace Hom

/-- The diagonal map from `X` to the hyperproduct of `I` copies of `X`. -/
def diag (I : NSA.Obj.{0}) [G.Small I] (X : C.Obj) : X ⟶ₕ (Πₕ _ : I, X) :=
  (Descends.diag I X).hom

@[legal] theorem legal_diag : Legal (@diag G kx C) := by unfold diag; legal

@[simp] theorem eval_diag (x : X.El s) (i : I) : (diag I X x).eval i = x := by
  induction x using Obj.El.ind with | view p hp =>
  simp [diag]
  simp [Pin.eval, ← act_comp,Knobs.Coherent.eval_diag]

end Hom

/-- The meet of a family of subobjects: the preimage of their product under the diagonal. -/
def Obj.Sub.meet (U : I → X.Sub) : X.Sub :=
  (Hom.diag I X).preimage (pi U)

/-- `⋀ₕ i, U i` is notation for `Obj.Sub.meet`, the meet of a family of subobjects. -/
scoped notation3 "⋀ₕ " (...) ", " r:60:(scoped f => Obj.Sub.meet f) => r

namespace Obj.Sub

@[legal] theorem legal_meet : Legal (@meet G kx C) := by unfold meet; legal

variable {U V : I → X.Sub}

@[simp] theorem mem_meet [s.q.Small I] {x : X.El s}
    (hU : Legal U := by legal) :
    x ∈ₕ (⋀ₕ i, U i) ↔ ∀ i, x ∈ₕ U i := by
  simp (disch := licit) [meet]

theorem meet_le (U : I → X.Sub) (i : I) : (⋀ₕ j, U j) ≤ U i := by
  intro s x hx
  rw [meet,Hom.mem_preimage] at hx
  simpa using eval_mem hx i

theorem le_meet {W : X.Sub} (h : ∀ i, W ≤ U i)
    (hU : Legal U := by legal) :
    W ≤ ⋀ₕ i, U i := by
  rw [le_iff]; intro x hx; rw [mem_meet]; exact fun i => h i hx

theorem le_meet_iff {W : X.Sub} (hU : Legal U := by legal) :
    (W ≤ ⋀ₕ i, U i) ↔ ∀ i, W ≤ U i :=
  ⟨fun h i => h.trans (meet_le U i), fun h => le_meet h⟩

theorem meet_mono (h : ∀ i, U i ≤ V i) (hV : Legal V := by legal) :
    (⋀ₕ i, U i) ≤ ⋀ₕ i, V i :=
  le_meet fun i => (meet_le U i).trans (h i)

theorem leAt_meet_iff [s.q.Small I] {W : X.Sub}
    (hU : Legal U := by legal) :
    (W ⊆[s] ⋀ₕ i, U i) ↔ ∀ i, W ⊆[s] U i := by
  simp only [leAt_iff,mem_meet hU]; exact ⟨fun h i _ hx => h hx i, fun h _ hx i => h i hx⟩

@[simp] theorem meet_top : (⋀ₕ _ : I, (⊤ : X.Sub)) = ⊤ := by
  ext; simp (disch := licit)

theorem meet_inf (hU : Legal U := by legal) (hV : Legal V := by legal) :
    (⋀ₕ i, (U i ⊓ V i)) = (⋀ₕ i, U i) ⊓ (⋀ₕ i, V i) := by
  ext; simp (disch := licit) [forall_and]

theorem pi_eq_meet {U : ∀ i, (A i).Sub}
    (hA : Legal A := by legal) (hU : Legal U := by legal) :
    pi U = ⋀ₕ i, (Hom.eval A i).preimage (U i) := by
  ext; simp (disch := licit)

end Obj.Sub

theorem Hom.preimage_meet (f : X ⟶ₕ Y) {U : I → Y.Sub}
    (hU : Legal U := by legal) :
    f.preimage (⋀ₕ i, U i) = ⋀ₕ i, f.preimage (U i) := by
  ext; simp (disch := licit)

end OAI.NumberTheory.RankCircuits.HX
