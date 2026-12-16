/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module
public import LeanPool.BealConjecture.ProbeCalculus.SeriesProducts
public import LeanPool.BealConjecture.Cone.Costs
public import LeanPool.BealConjecture.ProbeCalculus.Partition

/-! # Raw Probes in the Probe Calculus development -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.ProbeCalculus.Internal
open OAI.NumberTheory.Beal.Cone Filter

variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
variable {X Y Z : ι → Type}
variable {A : ∀ i, Env (X i)} {B : ∀ i, Env (Y i)}
variable {C : ι → Type} [∀ i, Finite (C i)] [∀ i, Nonempty (C i)]
variable {D : ι → Type} [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
variable {E : ι → Type} [∀ i, Finite (E i)] [∀ i, Nonempty (E i)]

/-- A context with assignment sequence `C`. -/
@[ext] structure Ctx (L : Series u) (C : ι → Type)
    [∀ i, Finite (C i)] [∀ i, Nonempty (C i)] where
  /-- The `A` parameter of `Ctx`, of type `∀ i, Env (C i`. -/
  A : ∀ i, Env (C i)
  /-- The `b` parameter of `Ctx`, of type `∀ i, Body (L.lab i) (C i`. -/
  b : ∀ i, Body (L.lab i) (C i)
  sep : ∀ᶠ i in u, (b i).Sep

namespace Ctx

/-- The price for the probe model, given by `Asymptotic.mk u fun i => (Γ.b i).cost (Γ.A i)`. -/
def price (Γ : Ctx L C) : Asymptotic u :=
  Asymptotic.mk u fun i => (Γ.b i).cost (Γ.A i)

/-- Combine two probe contexts into a context over pairs. -/
@[simps]
def prod (Γ : Ctx L C) (Δ : Ctx L D) : Ctx L (fun i => C i × D i) where
  A i := (Γ.A i).prod (Δ.A i)
  b i := (Γ.b i).comap Prod.fst + (Δ.b i).comap Prod.snd
  sep := by
    filter_upwards [Γ.sep, Δ.sep] with i hg hd using hg.prod hd

/-- Extend the context with additional inputs. -/
@[simps]
def more (Γ : Ctx L C) (b : ∀ i, Body (L.lab i) (C i)) : Ctx L C where
  A := Γ.A
  b i := Γ.b i + b i
  sep := Γ.sep.mono fun _ h => h.add_right _

/-- Translate the context along the shift in the ambient plane. -/
@[simps]
def shift (Γ : Ctx L C) (s : ι → Plane) : Ctx L C where
  A := Γ.A
  b i := (Γ.b i).shift (s i)
  sep := Γ.sep.mono fun _ h => h.shift _

/-- The typed condition, expressed by `∀ᶠ i in u, (Γ.A i).Typed I (x i)`. -/
def Typed (Γ : Ctx L C) (I : Sector) (x : ∀ i, C i → X i) : Prop :=
  ∀ᶠ i in u, (Γ.A i).Typed I (x i)

/-- The local condition, expressed by `∀ᶠ i in u, (Γ.A i).Local (A i) (x i)`. -/
def Local (Γ : Ctx L C) (A : ∀ i, Env (X i)) (x : ∀ i, C i → X i) : Prop :=
  ∀ᶠ i in u, (Γ.A i).Local (A i) (x i)

/-- An extension of the worlds and cover data of a probe context. -/
structure Ext (Γ : Ctx L C) (Δ : Ctx L D) (f : ∀ i, D i → C i) : Prop where
  local' : Δ.Local Γ.A f
  more : ∀ᶠ i in u, ∃ b', Δ.b i = (Γ.b i).comap (f i) + b'

/-- An isomorphism of probe contexts. -/
structure Iso (Γ : Ctx L C) (Δ : Ctx L D) (e : ∀ i, D i ≃ C i) : Prop where
  env : ∀ᶠ i in u, (Δ.A i).IsIso (Γ.A i) (e i)
  body : ∀ᶠ i in u, Δ.b i = (Γ.b i).comap (e i)

/-- Free: adding a body in any extension doesn't change price. -/
def Free (Γ : Ctx L C) (b : ∀ i, Body (L.lab i) (C i)) : Prop :=
  ∀ ⦃D : ι → Type⦄ [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    ⦃Δ : Ctx L D⦄ ⦃f : ∀ i, D i → C i⦄, Γ.Ext Δ f →
    (Δ.more (fun i => (b i).comap (f i))).price = Δ.price

/-- The at condition, expressed by `Γ.Free (fun i => Body.tap (L.lab i) (s i) (x i))`. -/
def At (Γ : Ctx L C) (s : ι → Plane) (x : ∀ i, C i → X i) : Prop :=
  Γ.Free (fun i => Body.tap (L.lab i) (s i) (x i))

/-- The assigns condition, expressed by `Γ.Local A x ∧ Γ.At 0 x`. -/
def Assigns (Γ : Ctx L C) (A : ∀ i, Env (X i)) (x : ∀ i, C i → X i) : Prop :=
  Γ.Local A x ∧ Γ.At 0 x

end Ctx

/-- An additive ambient environment for the raw probe operations. -/
structure AdditiveEnv {X : Type} [AddCommGroup X] (A : Env X) : Prop where
  add : ∀ ⦃I x x' y y'⦄, A.rel I x x' → A.rel I y y' → A.rel I (x + y) (x' + y')
  neg : ∀ ⦃I x x'⦄, A.rel I x x' → A.rel I (-x) (-x')

/-- Raw probe, sector-independent. The port space `X` and auxiliary
seed space `Y` are both sequences of finite abelian groups. One body on
(port × seed), satisfying the validity axioms; no parsing into
generator probes needed. -/
structure Raw (L : Series u) (X : ι → Type)
    [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)] where
  /-- The underlying type of `Raw`, of type `ι → Type`. -/
  Y : ι → Type
  [fin : ∀ i, Finite (Y i)]
  [grp : ∀ i, AddCommGroup (Y i)]
  /-- The `B` parameter of `Raw`, of type `∀ i, Env (Y i`. -/
  B : ∀ i, Env (Y i)
  addB : ∀ i, AdditiveEnv (B i)
  /-- The `b` parameter of `Raw`, of type `∀ i, Body (L.lab i) (X i × Y i`. -/
  b : ∀ i, Body (L.lab i) (X i × Y i)
  valid : Valid L b

attribute [instance] Raw.fin Raw.grp

variable [∀ i, Finite (X i)] [∀ i, AddCommGroup (X i)]

theorem valid_sep {b : ∀ i, Body (L.lab i) (X i)}
    (h : Valid L b) : ∀ᶠ i in u, (b i).Sep :=
  (h _ one_pos).mono fun _ g => g.sep

theorem Raw.sep (P : Raw L X) : ∀ᶠ i in u, (P.b i).Sep :=
  valid_sep P.valid

/-- Seed context: attach on port zero. -/
@[simps]
def Raw.seed (P : Raw L X) : Ctx L P.Y where
  A := P.B
  b i := (P.b i).comap fun y => (0, y)
  sep := P.sep.mono fun _ h => h.comap (fun _ _ e => congrArg Prod.snd e)

namespace Ctx

/-- Attach a probe on a value (with no sector typing requirement). -/
@[simps]
def att (Γ : Ctx L C) (P : Raw L X) (x : ∀ i, C i → X i) :
    Ctx L (fun i => C i × P.Y i) where
  A i := (Γ.A i).prod (P.B i)
  b i := (Γ.b i).comap Prod.fst + (P.b i).comap (fun p => (x i p.1, p.2))
  sep := by
    filter_upwards [Γ.sep, P.sep] with i hg hp
    have h : ((P.b i).comap (fun p => (x i p.1, p.2))).Encodes Prod.snd :=
      (hp.encodes_comap _).mono fun _ _ e => (Prod.mk.inj e).2
    exact ((hg.encodes_comap _).add_right _).pair (h.add_left _)

/-- Increment on attaching. -/
def inc (Γ : Ctx L C) (P : Raw L X) (x : ∀ i, C i → X i) : Asymptotic u :=
  (Γ.att P x).price - Γ.price - P.seed.price

/-- Supply: universal vanishing of the increment. -/
def Supplies (Γ : Ctx L C) (P : Raw L X) (x : ∀ i, C i → X i) : Prop :=
  ∀ ⦃D : ι → Type⦄ [∀ i, Finite (D i)] [∀ i, Nonempty (D i)]
    ⦃Δ : Ctx L D⦄ ⦃f : ∀ i, D i → C i⦄, Γ.Ext Δ f →
    Δ.inc P (fun i d => x i (f i d)) = 0

/-- Occurrence: a strengthening of supply with an actual seed witness in
the context. -/
def Occurs (Γ : Ctx L C) (P : Raw L X) (x : ∀ i, C i → X i) : Prop :=
  ∃ y : ∀ i, C i → P.Y i, Γ.Local P.B y ∧
    Γ.Free (fun i => (P.b i).comap fun c => (x i c, y i c))

end Ctx

namespace Raw

variable {κ : Type} {v : Ultrafilter κ}

/-- Pack. -/
abbrev pack (u : Ultrafilter ι) {L : ι → Series v} {X : ι → κ → Type}
    [∀ i j, Finite (X i j)] [∀ i j, AddCommGroup (X i j)]
    (P : ∀ i, Raw (L i) (X i)) :
    Raw (Series.pack u L) (fun z => X z.1 z.2) where
  Y z := (P z.1).Y z.2
  B z := (P z.1).B z.2
  addB z := (P z.1).addB z.2
  b z := (P z.1).b z.2
  valid := valid_pack (Eventually.of_forall fun i => (P i).valid)

end Raw

end OAI.NumberTheory.Beal.ProbeCalculus.Internal
