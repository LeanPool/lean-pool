/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module
public import LeanPool.BealConjecture.ProbeCalculus.SaturationSamples
public import LeanPool.BealConjecture.ProbeCalculus.RawProbes

/-! # Saturation Chart in the Probe Calculus development -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {I J K : Sector}

namespace Saturation

open scoped Classical in
/-- Tag of a witness request: a raw probe. -/
structure Tag (L : Series u) where
  /-- The underlying type of `Tag`, of type `ι → Type`. -/
  X : ι → Type
  [fin : ∀ i, Finite (X i)]
  [grp : ∀ i, AddCommGroup (X i)]
  /-- The probe of `Tag`, of type `Raw L X`. -/
  probe : Raw L X

attribute [instance] Tag.fin Tag.grp

open scoped Classical in
/-- The args for the probe model, given by `Tag.X`. -/
abbrev Args (L : Series u) : Tag L → ι → Type := Tag.X

end Saturation

open scoped Classical in
/-- The samples for the probe model, given by `Saturation.Sample (Saturation.Args L)`. -/
abbrev Samples (L : Series u) := Saturation.Sample (Saturation.Args L)

namespace Saturation

open scoped Classical in
/-- Chart: context plus projection of the samples. -/
structure Chart (L : Series u) where
  /-- The c of `Chart`, of type `ι → Type`. -/
  C : ι → Type
  [fin : ∀ i, Finite (C i)]
  [ne : ∀ i, Nonempty (C i)]
  /-- The ctx of `Chart`, of type `Ctx L C`. -/
  ctx : Ctx L C
  /-- The projection of `Chart`, of type `Projection (Args L) C`. -/
  proj : Projection (Args L) C

attribute [instance] Chart.fin Chart.ne

open scoped Classical in
/-- The root for the probe model, given by `C ctx := Γ proj := Projection.root C`. -/
def Chart.root (Γ : Ctx L C) : Chart L where
  C := C
  ctx := Γ
  proj := Projection.root C

open scoped Classical in
/-- An edge between charts in the saturation construction. -/
structure Edge (c : Chart L) where
  /-- The tag of `Edge`, of type `Tag L`. -/
  tag : Tag L
  /-- The `x` input of `Edge`, of type `∀ i, c.C i → tag.X i`. -/
  x : ∀ i, c.C i → tag.X i
  supplies : c.ctx.Supplies tag.probe x
  /-- The addr of `Edge`, of type `Address (Args L`. -/
  addr : Address (Args L)
  fresh : addr ∉ c.proj.supp
  request : addr.request = some ⟨tag, fun i ω => x i (c.proj.map i ω)⟩

variable {c d e : Chart L}

open scoped Classical in
theorem Edge.addr_injective : Function.Injective (Edge.addr (c := c)) := by
  rintro ⟨t,x,_,a,_,hx⟩ ⟨t',x',_,a',_,hx'⟩ h
  obtain rfl : a = a' := h
  obtain rfl : t = t' := congrArg Sigma.fst (Option.some.inj (hx.symm.trans hx'))
  have hmap := eq_of_heq (Sigma.mk.inj (Option.some.inj (hx.symm.trans hx'))).2
  obtain rfl : x = x' := by
    funext i b
    obtain ⟨ω,rfl⟩ := c.proj.surj i b
    exact congrFun (congrFun hmap i) ω
  rfl

open scoped Classical in
/-- The target of type `Chart L where C i` used in the probe model. -/
def Edge.target (f : Edge c) : Chart L where
  C i := c.C i × f.tag.probe.Y i
  ctx := c.ctx.att f.tag.probe f.x
  proj := c.proj.fresh f.tag.probe.Y f.addr f.fresh

open scoped Classical in
/-- An isomorphism between charts in the saturation construction. -/
structure Iso (c d : Chart L) where
  /-- The `e` parameter of `Iso`, of type `∀ i, d.C i ≃ c.C i`. -/
  e : ∀ i, d.C i ≃ c.C i
  ctx : c.ctx.Iso d.ctx e
  map : ∀ i ω, e i (d.proj.map i ω) = c.proj.map i ω
  supp : c.proj.supp = d.proj.supp

open scoped Classical in
/-- The step alternatives for the probe model: `iso`, `edge`. -/
inductive Step (c : Chart L) : Chart L → Prop where
  | iso {d : Chart L} : Iso c d → Step c d
  | edge (f : Edge c) : Step c f.target

open scoped Classical in
instance : Preorder (Chart L) where
  le := Relation.ReflTransGen Step
  le_refl _ := .refl
  le_trans _ _ _ := Relation.ReflTransGen.trans

open scoped Classical in
theorem Step.le (h : Step c d) : c ≤ d :=
  Relation.ReflTransGen.single h

open scoped Classical in
/-- Attach a supplied probe using a fresh address in the sample space. -/
theorem exists_att [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]
    (P : Raw L X) (x : ∀ i, c.C i → X i)
    (h : c.ctx.Supplies P x) :
    ∃ p : Projection (Args L) (fun i => c.C i × P.Y i),
      c ≤ (⟨_, c.ctx.att P x, p⟩ : Chart L) ∧
      ∀ i ω, (p.map i ω).1 = c.proj.map i ω := by
  let t : Tag L := ⟨_, P⟩
  obtain ⟨a,ha,hr⟩ := c.proj.exists_address t x
  exact ⟨_, (Step.edge ⟨t,x,h,a,ha,hr⟩).le, fun _ _ => rfl⟩

end Saturation
end OAI.NumberTheory.Beal.ProbeCalculus.Internal
