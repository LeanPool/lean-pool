/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module
public import LeanPool.BealConjecture.ProbeCalculus.SaturationChart

/-! # Saturation World in the Probe Calculus development -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector}
open Saturation

namespace Saturation.Chart

open scoped Classical in
/-- The section map for the probe model, given by `(c.proj.surj i t).choose`. -/
def sectionMap (c : Chart L) (i : ι) (t : c.C i) : Samples L :=
  (c.proj.surj i t).choose

open scoped Classical in
@[simp] theorem map_sectionMap (c : Chart L) (i : ι) (t : c.C i) :
    c.proj.map i (c.sectionMap i t) = t :=
  (c.proj.surj i t).choose_spec

open scoped Classical in
/-- Evaluate a world value in chart coordinates. -/
def eval (c : Chart L) (x : ∀ i, Samples L → X i) (i : ι) (t : c.C i) : X i :=
  x i (c.sectionMap i t)

open scoped Classical in
/-- Evaluation specializes back to the original value (eventually). -/
def Recovers (c : Chart L) (x : ∀ i, Samples L → X i) : Prop :=
  ∀ᶠ i in u, ∀ ω, c.eval x i (c.proj.map i ω) = x i ω

open scoped Classical in
/-- Lift a chart value to the sample space. -/
def lift (c : Chart L) (x : ∀ i, c.C i → X i) (i : ι) (ω : Samples L) : X i :=
  x i (c.proj.map i ω)

open scoped Classical in
theorem eval_lift (c : Chart L) (x : ∀ i, c.C i → X i) :
    c.eval (c.lift x) = x := by funext; simp [eval, lift]

open scoped Classical in
theorem recovers_lift (c : Chart L) (x : ∀ i, c.C i → X i) :
    c.Recovers (c.lift x) := by
  unfold Recovers
  rw [eval_lift]
  exact .of_forall fun _ _ => rfl

end Saturation.Chart

open scoped Classical in
/-- A chart determines a saturated world. -/
structure World (L : Series u) where
  /-- The root of `World`, of type `Chart L`. -/
  root : Chart L
  /-- The offset of `World`, of type `ι → Plane`. -/
  offset : ι → Plane

namespace World

open scoped Classical in
/-- The of ctx of type `World L` used in the probe model. -/
def ofCtx (Γ : Ctx L C) : World L :=
  ⟨Chart.root Γ, 0⟩

open scoped Classical in
/-- The shift seq of type `World L` used in the probe model. -/
def shiftSeq (W : World L) (s : ι → Plane) : World L :=
  ⟨W.root, W.offset + s⟩

open scoped Classical in
/-- The translation for the probe model, given by `W.shiftSeq (fun _ => a)`. -/
def shift (W : World L) (a : Plane) : World L :=
  W.shiftSeq (fun _ => a)

open scoped Classical in
/-- The ω for the probe model, given by `Samples L`. -/
abbrev Ω (_W : World L) := Samples L

open scoped Classical in
/-- The val for the probe model, given by `∀ i, W.Ω → X i`. -/
abbrev Val (W : World L) (X : ι → Type) := ∀ i, W.Ω → X i

open scoped Classical in
/-- The generic for the probe model, given by `(ofCtx Γ).root.proj.map`. -/
def generic (Γ : Ctx L C) : (ofCtx Γ).Val C :=
  (ofCtx Γ).root.proj.map

open scoped Classical in
/-- Filter of sufficiently large charts. -/
def charts (W : World L) : Filter (Chart L) :=
  map (Subtype.val : Set.Ici W.root → _) atTop

open scoped Classical in
/-- The ctx for the probe model, given by `c.ctx.shift W.offset`. -/
def ctx (W : World L) (c : Chart L) : Ctx L c.C :=
  c.ctx.shift W.offset

open scoped Classical in
/-- The adm condition, expressed by `∀ᶠ c in W.charts, c.Recovers x`. -/
def Adm (W : World L) (x : W.Val X) : Prop :=
  ∀ᶠ c in W.charts, c.Recovers x

open scoped Classical in
/-- The typed condition, expressed by `W.Adm x ∧ ∀ᶠ c in W.charts, (W.ctx c).Typed I (c.eval
  x)`. -/
def Typed (W : World L) (I : Sector) (x : W.Val X) : Prop :=
  W.Adm x ∧ ∀ᶠ c in W.charts, (W.ctx c).Typed I (c.eval x)

open scoped Classical in
/-- The local condition, expressed by `W.Adm x ∧ ∀ᶠ c in W.charts, (W.ctx c).Local A (c.eval
  x)`. -/
def Local (W : World L) (A : ∀ i, Env (X i)) (x : W.Val X) : Prop :=
  W.Adm x ∧ ∀ᶠ c in W.charts, (W.ctx c).Local A (c.eval x)

open scoped Classical in
/-- The at seq condition, expressed by `W.Adm x ∧ ∀ᶠ c in W.charts, (W.ctx c).At s (c.eval x)`. -/
def AtSeq (W : World L) (s : ι → Plane) (x : W.Val X) : Prop :=
  W.Adm x ∧ ∀ᶠ c in W.charts, (W.ctx c).At s (c.eval x)

open scoped Classical in
/-- The at condition, expressed by `W.AtSeq (fun _ => a) x`. -/
def At (W : World L) (a : Plane) (x : W.Val X) : Prop :=
  W.AtSeq (fun _ => a) x

open scoped Classical in
/-- The assigns condition, expressed by `W.Adm x ∧ ∀ᶠ c in W.charts, (W.ctx c).Assigns A
  (c.eval x)`. -/
def Assigns (W : World L) (A : ∀ i, Env (X i)) (x : W.Val X) : Prop :=
  W.Adm x ∧ ∀ᶠ c in W.charts, (W.ctx c).Assigns A (c.eval x)

open scoped Classical in
/-- The supplies condition, expressed by `W.Adm x ∧ ∀ᶠ c in W.charts, (W.ctx c).Supplies P
  (c.eval x)`. -/
def Supplies [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (W : World L) (P : Raw L X) (x : W.Val X) : Prop :=
  W.Adm x ∧ ∀ᶠ c in W.charts, (W.ctx c).Supplies P (c.eval x)

open scoped Classical in
/-- A body is free on a given value (occurrence). -/
def Free (W : World L) (b : ∀ i, Body (L.lab i) (X i)) (x : W.Val X) : Prop :=
  W.Adm x ∧ ∀ᶠ c in W.charts, (W.ctx c).Free (fun i => (b i).comap (c.eval x i))

end World
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
