/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Enlarge.Grove
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Enlarge.Exhibit
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Window.Defs

/-! # Gray expansions -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Enlarge

open OAI.NumberTheory.HeckeWeil G AR C02 Mark

variable {F : Frame} [Copies F] {S : Signals F}
  {τ : Type} {σ : Type 1}
  {D : τ → Slots}

open Exp Layout

/-- At each sample, display the expanded web. -/
structure Gray [Full F] {r : σ → Meter S τ} (g : Grove r D) (a : σ) where
  /-- The expanded web displayed at the sample. -/
  V : Web (Exp.frame F D)
  [lat : Lat V]
  [blocks : Blocks V]
  center : TrivialCenter V
  windows : V.Windows
  /-- The exhibit of the meter's web inside the expanded web `V`. -/
  e : Exhibit (r a).W V
  see_zero (X) : e.see (0 : V X) = g.apex X a
  see_len {X} (x : V X) : len x = len (e.see x) - len (g.apex X a)
  see_shift {X} (x : V X) (t : ℝ) : e.see (shift x t) = shift (e.see x) t
  see_sup {X} (x y : V X) : e.see (x ⊔ y) = e.see x ⊔ e.see y
  see_stack (I : Slots) {X} (x : I → V X) :
    e.see (stack I x) = lstk I (fun i => e.see (x i))
  see_mix (I : Slots) {X} (h : I.GLQ) (x : V ((Exp.frame F D).copy I ▣ X)) :
    e.see (mix I h x) = lmix I (A := face X) h (e.see x)
  see_full (X) [Subsingleton X.lay.idx] :
    Function.Surjective (e.see (X := X))

attribute [instance] Gray.lat Gray.blocks

section

variable {W : Web (Mark.frame F τ)} [LooseData W]

/-- The stack of an `I`-family of core elements, rearranged into core form over `F.copy I ▣ A`. -/
def coreStack (I : Slots) {A : F} {L : Layout τ} (x : I → W (core D A L)) :
    W (core D (F.copy I ▣ A) L) :=
  (coreArray D I A L)⁻¹ᵍ ▷ᵍ lstk I x

/-- The stack of the copies of `x` transported along the layout maps `h i`. -/
def ruffle (I : Slots) {A : F} {L M : Layout τ}
    (h : I → Hom L M) (x : W (core D A L)) :
    W (core D (F.copy I ▣ A) M) :=
  coreStack I (fun i => coreGate D (F.id A) (h i) ▷ᵍ x)

end

variable [Full F] {r : σ → Meter S τ} {g : Grove r D}

/-- The element of the meter's web on the heart of `X` obtained from `s.e.see x`. -/
def Gray.reveal {a} (s : Gray g a) {X} (x : s.V X) : (r a).W (heart X) :=
  (fit X)⁻¹ᵍ ▷ᵍ s.e.see x

/-- Uniform recipes in core coordinates. -/
structure Recipes (s : ∀ a, Gray g a) : Prop where
  act {X Y : Exp.frame F D} (u : X ⟶ᵍ Y) :
    ∃ (v : X.spine ⟶ᵍ Y.spine) (h : Hom X.lay Y.lay),
      ∀ (a) (x : (s a).V X),
        (s a).reveal (u ▷ᵍ x) = coreGate D v h ▷ᵍ (s a).reveal x
  ten (X Y : Exp.frame F D) :
    ∃ (I : Slots) (h : I → Hom (X.lay ++ₗ Y.lay) (X ▣ Y).lay)
      (v : (F.copy I ▣ X.spine ▣ Y.spine) ⟶ᵍ (X ▣ Y).spine),
      ∀ (a) (x : (s a).V X) (y : (s a).V Y),
        (s a).reveal (x ⊗ᵍ y) =
          coreGate D v (.refl _) ▷ᵍ
            ruffle I h (coreZip D _ _ _ _ ▷ᵍ ((s a).reveal x ⊗ᵍ (s a).reveal y))

/-- Interface producing `Gray` expansions with recipes for every grove over meters with the required
properties. -/
class Assignment : Prop where
  build {F : Frame} [Copies F] [Full F] {S : Signals F}
    {τ : Type} {σ : Type 1} {r : σ → Meter S τ}
    (hc : ∀ a, TrivialCenter (r a).W) (ht : ∀ a, AllTight (r a).W)
    (hw : ∀ a, LooseWindow (r a).W) (hf : ∀ a, FuseMix (r a).W)
    {D : τ → Slots} (g : Grove r D) :
    ∃ s : ∀ a, Gray g a, Recipes s

end OAI.NumberTheory.BSD.RADCOM.Enlarge
