/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Label.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.ArrMetric
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Tensor.Defs

/-! # Events and projections of labels on sheet objects -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Label
open Sheet OAI.NumberTheory.HeckeWeil.AR
variable {C : Sheet} [C.Length] [C.Ranked] {X Y Z : C.Ob}
  {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

variable (L : Label X.End α)

open scoped Classical in
/-- Arrow projecting to an event. -/
def proj (s : Set α) : C.Arr := (L.event s).arr

open scoped Classical in
/-- Image of the event projector. -/
def cut (s : Set α) : C.Cut := (L.proj s).im

open scoped Classical in
/-- Cut stable by all event projectors. -/
structure Stable (U : C.Cut) : Prop where
  le_full : U ≤ X.full
  map_le (s) : (L.proj s).map U ≤ U

open scoped Classical in
/-- Arrow intertwines all event projectors. -/
structure Intertwines (M : Label Y.End α) (f : C.Arr) : Prop where
  on : f :ₒ X ⟶ Y
  comm (s) : f ⊚ L.proj s = M.proj s ⊚ f

open scoped Classical in
/-- Heterogeneous equality (across object index). -/
structure Same (M : Label Y.End α) : Prop where
  obj : X = Y
  proj_eq (s) : L.proj s = M.proj s

section Ops
variable [Nonempty α]

open scoped Classical in
/-- Transfer along equality X = Y, otherwise unspecified. -/
def rehost (Y : C.Ob) : Label Y.End α :=
  pick (fun J ↦ L.Same J) (fun _ ↦ inferInstance)

open scoped Classical in
/-- Pull back along a mono with stable image, otherwise unspecified. -/
def pull (Y : C.Ob) (f : C.Arr) : Label Y.End α :=
  pick (fun J ↦ J.Intertwines L f) (fun _ ↦ inferInstance)

open scoped Classical in
/-- Push along an epi with stable kernel, otherwise unspecified.
Also use this to transport by an iso. -/
def push (Y : C.Ob) (f : C.Arr) : Label Y.End α :=
  pick (fun J ↦ L.Intertwines J f) (fun _ ↦ inferInstance)

open scoped Classical in
/-- Restrict to stable cut. -/
def sub [C.Reg] (U : C.Cut) : Label (X.sub U).End α :=
  L.pull _ (X.incl U)

open scoped Classical in
/-- Induce modulo stable cut. -/
def quot [C.Coker] (U : C.Cut) : Label (X.quot U).End α :=
  L.push _ (X.proj U)

open scoped Classical in
/-- Induce on a cell with stable endpoints. -/
def cell [C.Ab] (lo hi : C.Cut) : Label (X.cell lo hi).End α :=
  (L.sub hi).quot ((X.incl hi).comap lo)

open scoped Classical in
/-- Cylinder on tensor product, appending a factor on the right.
Use with multiplicative length. -/
def tensorRight [C.Tensor] (Y : C.Ob) : Label (X * Y).End α :=
  pick (fun J ↦ ∀ s, J.proj s = L.proj s * Y.id) (fun _ ↦ inferInstance)

open scoped Classical in
/-- Cylinder on tensor product, appending a factor on the left.
Use with multiplicative length. -/
def tensorLeft [C.Tensor] (Y : C.Ob) : Label (Y * X).End α :=
  pick (fun J ↦ ∀ s, J.proj s = Y.id * L.proj s) (fun _ ↦ inferInstance)

open scoped Classical in
/-- Pair of cylinder labels, one from each factor.
Use with multiplicative length and assuming completeness and standard Borel. -/
def tensor [C.Tensor] [Nonempty β] (M : Label Y.End β) : Label (X * Y).End (α × β) :=
  (L.tensorRight Y).pair (M.tensorLeft X)

end Ops

open scoped Classical in
@[simp] lemma arr_event (s) : (L.event s).arr = L.proj s := rfl
open scoped Classical in
lemma on_proj (s) : L.proj s :ₒ X ⟶ X := (L.event s).on
open scoped Classical in
@[simp] lemma src_proj (s) : (L.proj s).src = X := (L.on_proj s).src
open scoped Classical in
@[simp] lemma tgt_proj (s) : (L.proj s).tgt = X := (L.on_proj s).tgt
open scoped Classical in
@[simp] lemma im_proj (s) : (L.proj s).im = L.cut s := rfl

open scoped Classical in
lemma ext_proj {L M : Label X.End α}
    (h : ∀ s, MeasurableSet s → L.proj s = M.proj s) : L = M :=
  ext fun s hs ↦ Ob.Hom.ext (h s hs)

open scoped Classical in
lemma ext_proj' {L M : Label X.End α}
    (h : ∀ s, L.proj s = M.proj s) : L = M :=
  ext_proj fun s _ ↦ h s

namespace Same

open scoped Classical in
@[refl] lemma refl : L.Same L := ⟨rfl, fun _ ↦ rfl⟩

variable {L} {M : Label Y.End α} {N : Label Z.End α}

open scoped Classical in
@[symm] lemma symm (h : L.Same M) : M.Same L :=
  ⟨h.obj.symm, fun _ ↦ (h.proj_eq _).symm⟩

open scoped Classical in
lemma trans (h : L.Same M) (h' : M.Same N) : L.Same N :=
  ⟨h.obj.trans h'.obj, fun _ ↦ (h.proj_eq _).trans (h'.proj_eq _)⟩

open scoped Classical in
instance : Trans (Same (X := X) (Y := Y) (α := α)) (Same (Y := Z)) Same := ⟨trans⟩

open scoped Classical in
lemma eq {M : Label X.End α} (h : L.Same M) : L = M := ext_proj' h.proj_eq

open scoped Classical in
lemma of_eq {M : Label X.End α} (h : L = M) : L.Same M := h ▸ refl _

open scoped Classical in
@[simp] lemma iff_eq {M : Label X.End α} : L.Same M ↔ L = M :=
  ⟨eq, of_eq⟩

open scoped Classical in
lemma mk' (h : ∀ s, MeasurableSet s → L.proj s = M.proj s) : L.Same M := by
  have : X = Y := by simpa using congrArg Arr.src (h _ .univ)
  subst Y
  exact of_eq (ext_proj h)

open scoped Classical in
lemma cut_eq (h : L.Same M) (s) : L.cut s = M.cut s :=
  congrArg Arr.im (h.proj_eq _)

open scoped Classical in
lemma law_eq (h : L.Same M) : L.law = M.law := by
  cases h.obj
  rw [h.eq]

open scoped Classical in
@[elab_as_elim] lemma recRefl
    {motive : (Y : C.Ob) → (M : Label Y.End α) → L.Same M → Prop}
    (refl : motive X L (.refl _)) (h : L.Same M) : motive Y M h := by
  cases h.obj
  cases h.eq
  exact refl

end Same

variable [Nonempty α]

open scoped Classical in
lemma rehost_same (h : X = Y) : (L.rehost Y).Same L := by
  subst Y
  apply Same.symm
  exact pick_spec ⟨L, .refl _⟩

open scoped Classical in
lemma proj_rehost (h : X = Y) (s) : (L.rehost Y).proj s = L.proj s :=
  (L.rehost_same h).proj_eq s

open scoped Classical in
@[simp] lemma rehost_self : L.rehost X = L := (L.rehost_same rfl).eq

end Label
end OAI.NumberTheory.BSD.RADCOM
