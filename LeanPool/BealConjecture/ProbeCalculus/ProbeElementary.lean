/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module
public import LeanPool.BealConjecture.ProbeCalculus.ProbeBasic
public import LeanPool.BealConjecture.Cone.Costs

/-! # Probe Elementary in the Probe Calculus development -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {W : World L}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector} {a b c : Plane} {s t : ι → Plane}
variable {x x' : W.Val X} {y : W.Val Y}
variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
variable [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y i)]

variable {P : Probe L I X}

namespace Probe

open scoped Classical in
/-- The tap seq for the probe model, given by `mk I (Raw.tap s)`. -/
def tapSeq (s : ι → Plane) : Probe L I X :=
  mk I (Raw.tap s)

open scoped Classical in
/-- The tap request for the probe model, given by `tapSeq (fun _ => a)`. -/
def tap (a : Plane) : Probe L I X :=
  tapSeq (fun _ => a)

open scoped Classical in
/-- The res for the probe model, given by `mk J P.rep`. -/
def res (P : Probe L I X) (J : Sector) : Probe L J X :=
  mk J P.rep

open scoped Classical in
/-- The product for the probe model, given by `mk I (P.rep.prod Q.rep)`. -/
def prod (P : Probe L I X) (Q : Probe L I Y) :
    Probe L I (fun i => X i × Y i) :=
  mk I (P.rep.prod Q.rep)

open scoped Classical in
/-- The indexed product for the probe model, given by `letI := Fintype.ofFinite κ mk I (Raw.pi
  (fun j => (Q j).rep))`. -/
def pi {κ : Type} [Finite κ] {Y : κ → ι → Type}
    [∀ j i, Finite (Y j i)] [∀ j i, AddCommGroup (Y j i)]
    (Q : ∀ j, Probe L I (Y j)) : Probe L I (fun i => ∀ j, Y j i) :=
  letI := Fintype.ofFinite κ
  mk I (Raw.pi (fun j => (Q j).rep))

open scoped Classical in
/-- The of body for the probe model, given by `if h : Valid L b then mk I (Raw.ofBody h) else
  tap 0`. -/
def ofBody (L : Series u) (I : Sector) {X : ι → Type}
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (b : ∀ i, Body (L.lab i) (X i)) : Probe L I X :=
  if h : Valid L b then mk I (Raw.ofBody h) else tap 0

open scoped Classical in
/-- The shift seq for the probe model, given by `mk I (P.rep.shift s)`. -/
def shiftSeq (P : Probe L I X) (s : ι → Plane) : Probe L I X :=
  mk I (P.rep.shift s)

open scoped Classical in
/-- The translation for the probe model, given by `P.shiftSeq (fun _ => a)`. -/
def shift (P : Probe L I X) (a : Plane) : Probe L I X :=
  P.shiftSeq (fun _ => a)

open scoped Classical in
theorem mk_tap (s : ι → Plane) : mk I (Raw.tap s) = (tapSeq s : Probe L I X) := rfl

open scoped Classical in
theorem mk_ofBody {b : ∀ i, Body (L.lab i) (X i)} (h : Valid L b) :
    mk I (Raw.ofBody h) = ofBody L I b := by rw [ofBody, dite_eq_left h]

end Probe

namespace World

open scoped Classical in
theorem has_res (h : J ≤ I) :
    W.Has (P.res J) x ↔ W.Typed J x ∧ W.Has P x := by
  rw [Probe.res, has_mk, has_iff (P := P)]
  exact ⟨fun hx => ⟨hx.1,hx.1.mono h,hx.2⟩, fun hx => ⟨hx.1,hx.2.2⟩⟩

end World

open scoped Classical in
theorem Probe.mk_res (P : Raw L X) (h : J ≤ I) :
    mk J P = (mk I P).res J := by
  refine ext fun W x => ?_
  rw [World.has_res h, World.has_mk, World.has_mk]
  exact ⟨fun hx => ⟨hx.1,hx.1.mono h,hx.2⟩, fun hx => ⟨hx.1,hx.2.2⟩⟩

open scoped Classical in
theorem World.shiftSeq_surjective (s : ι → Plane) :
    Function.Surjective (fun W : World L => W.shiftSeq s) :=
  fun W => ⟨W.shiftSeq (-s), by simp [shiftSeq_shiftSeq]⟩

namespace World

open scoped Classical in
theorem has_tapSeq :
    W.Has (Probe.tapSeq s : Probe L I X) x ↔ W.Typed I x ∧ W.AtSeq s x := by
  rw [Probe.tapSeq, has_mk, supplies_tap]

open scoped Classical in
theorem has_tap :
    W.Has (Probe.tap a : Probe L I X) x ↔ W.Typed I x ∧ W.At a x :=
  has_tapSeq

open scoped Classical in
theorem has_shiftSeq :
    (W.shiftSeq s).Has (P.shiftSeq s) x ↔ W.Has P x := by
  rw [Probe.shiftSeq, has_mk, shiftSeq_typed, supplies_shift]
  exact has_iff.symm

open scoped Classical in
theorem has_shift :
    (W.shift a).Has (P.shift a) x ↔ W.Has P x :=
  has_shiftSeq

open scoped Classical in
theorem has_mk_prod {P : Raw L X} {Q : Raw L Y} {z : W.Val (fun i => X i × Y i)} :
    W.Has (Probe.mk I (P.prod Q)) z ↔
      W.Has (Probe.mk I P) (fun i w => (z i w).1) ∧
        W.Has (Probe.mk I Q) (fun i w => (z i w).2) := by
  simp only [has_mk]
  rw [and_and_and_comm]
  exact and_congr
    ⟨fun h => ⟨h.map _, h.map _⟩, fun h => h.1.pair h.2⟩
    supplies_prod

open scoped Classical in
theorem has_mk_pi {κ : Type} [Fintype κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]
    {P : ∀ j, Raw L (X j)} {x : W.Val (fun i => ∀ j, X j i)} :
    W.Has (Probe.mk I (Raw.pi P)) x ↔
      ∀ j, W.Has (Probe.mk I (P j)) (fun i w => x i w j) := by
  simp only [has_mk]
  rw [typed_pi, supplies_pi, forall_and]

open scoped Classical in
theorem has_prod {Q : Probe L I Y} {z : W.Val (fun i => X i × Y i)} :
    W.Has (P.prod Q) z ↔
      W.Has P (fun i w => (z i w).1) ∧ W.Has Q (fun i w => (z i w).2) := by
  rw [Probe.prod, has_mk_prod, Probe.mk_rep, Probe.mk_rep]

open scoped Classical in
theorem has_pi {κ : Type} [Finite κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]
    {P : ∀ j, Probe L I (X j)} {x : W.Val (fun i => ∀ j, X j i)} :
    W.Has (Probe.pi P) x ↔ ∀ j, W.Has (P j) (fun i w => x i w j) := by
  simp only [Probe.pi, has_mk_pi, Probe.mk_rep]

open scoped Classical in
theorem has_ofBody {b : ∀ i, Body (L.lab i) (X i)} (h : Valid L b) :
    W.Has (Probe.ofBody L I b) x ↔ W.Typed I x ∧ W.Free b x := by
  rw [← Probe.mk_ofBody h, has_mk, supplies_ofBody]

end World

namespace Probe

open World

open scoped Classical in
theorem mk_shift (P : Raw L X) (s : ι → Plane) :
    mk I (P.shift s) = (mk I P).shiftSeq s := by
  refine ext fun W x => ?_
  obtain ⟨W,rfl⟩ := shiftSeq_surjective s W
  rw [has_shiftSeq, has_mk, has_mk, shiftSeq_typed, supplies_shift]

open scoped Classical in
theorem mk_prod (P : Raw L X) (Q : Raw L Y) :
    mk I (P.prod Q) = (mk I P).prod (mk I Q) :=
  ext fun _ _ => has_mk_prod.trans has_prod.symm

open scoped Classical in
theorem mk_pi {κ : Type} [Fintype κ] {X : κ → ι → Type}
    [∀ j i, Finite (X j i)] [∀ j i, AddCommGroup (X j i)]
    (P : ∀ j, Raw L (X j)) :
    mk I (Raw.pi P) = pi (fun j => mk I (P j)) :=
  ext fun _ _ => has_mk_pi.trans has_pi.symm

end Probe
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
