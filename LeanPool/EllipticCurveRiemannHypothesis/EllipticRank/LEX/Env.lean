/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.DeskTheory.Kit

/-!
# Environments for splitting declarations

The price system, colors and names of splitting keys.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

/-- The price system and menu of splitting declarations. -/
structure Env where
  /-- The base number field of the price system. -/
  K : Type
  [field : Field K]
  [num : NumberField K]
  /-- The scene over which costs and splitting declarations are formed. -/
  S : Scene
  /-- The cost configuration for the scene `S` over the field `K`. -/
  C : Config.Costs S K
  /-- The kit of type `Kit C` associated with the cost configuration. -/
  kit : Kit C
  /-- Unit of depth. -/
  D : ℝ
  D_pos : 0 < D
  /-- Unit of price. -/
  Z : ℝ
  Z_pos : 0 < Z
  /-- The type of kinds of splitting declarations. -/
  Kind : Type
  /-- The type of arguments for splitting declarations of a given kind. -/
  Arg : Kind → Type
  /-- The type of padding data for each kind of declaration. -/
  Pad : Kind → Type
  /-- The station on the padding type `Pad k` for each kind `k`. -/
  pad (k : Kind) : Station C (Pad k)
  /-- The type of outputs for each kind of declaration. -/
  Out : Kind → Type
  /-- The map sending an argument and padding of kind `k` to the residual output. -/
  residual (k : Kind) : Arg k → Pad k → Out k

attribute [instance] Env.field Env.num

namespace Env
variable (E : Env)

/-- The finite places of the field `E.K`. -/
abbrev Place := FinPlace E.K
/-- An optional finite place. -/
abbrev Mode := Option E.Place
/-- The ports of the environment at a mode. -/
abbrev port (v : E.Mode) := DeskTheory.ports E.S v

/-- The setup of the environment's kit. -/
abbrev P := E.kit.setup
/-- The flow of the environment's kit. -/
abbrev flow := E.kit.flow

instance (k : E.Kind) : Nonempty (E.Pad k) := (E.pad k).nonempty
instance (k : E.Kind) : Finite (E.Pad k) := (E.pad k).finite

/-- Palette of ordinary desks. -/
structure Color where
  /-- The natural number `n`, so that the reel's second index type is `Fin (n + 1)`. -/
  n : ℕ
  /-- The natural number `h`, so that the reel's first index type is `Fin (h + 1)`. -/
  h : ℕ
  /-- The ready reel of sizes `h + 1` and `n + 1` defining this palette of desks. -/
  reel : Reel E.C (Fin (h + 1)) (Fin (n + 1))
  ready : reel.Ready

variable {E}

/-- The symbol type `Fin (c.n + 1)` of a colour. -/
abbrev Color.Sym (c : E.Color) := Fin (c.n + 1)

/-- The station of a colour. -/
def Color.st (c : E.Color) : Station E.C c.Sym := c.ready.box

variable (E)

/-- Non-declaration input spots. -/
@[ext]
structure Root where
  /-- The color of the ordinary desk to which this input spot belongs. -/
  color : E.Color
  /-- The natural number index distinguishing spots of the same color. -/
  index : ℕ

variable {E}

/-- The symbol type of a root's colour. -/
abbrev Root.Sym (r : E.Root) := r.color.Sym

/-- The station of a root's colour. -/
abbrev Root.st (r : E.Root) : Station E.C r.Sym := r.color.st

/-! ## Universal product

Level-recursive key syntax for splits by extensional argument equality.
A split uses the first level that works.
Include all possible keys, not restricting here to finite dependence
or legal applicability.
-/

/-- Key names at level n, by their function arguments. -/
def Name (E : Env) (n : ℕ) (k : E.Kind) : Type :=
  ((∀ r : E.Root, r.Sym) × (∀ (i : Fin n) (j : E.Kind), E.Name i j → E.Pad j)) → E.Arg k
termination_by n
decreasing_by exact Fin.isLt i

/-- Lower level data. -/
abbrev Levels (E : Env) (n : ℕ) :=
  (∀ r : E.Root, r.Sym) × (∀ (i : Fin n) (j : E.Kind), E.Name i j → E.Pad j)

/-- The equivalence between names and functions from level data to arguments. -/
def Name.equiv (n : ℕ) (k : E.Kind) : E.Name n k ≃ (E.Levels n → E.Arg k) :=
  Equiv.cast (by rw [Env.Name])

/-- A potential splitting declaration. -/
structure Key (E : Env) where
  /-- The natural number level of the splitting declaration. -/
  n : ℕ
  /-- The kind of the splitting declaration. -/
  kind : E.Kind
  /-- The name of the declaration, at level `n` and of the given kind. -/
  name : E.Name n kind

/-- All spots: roots and keys. -/
inductive Spot (E : Env)
  | root (r : E.Root)
  | key (a : E.Key)

namespace Spot

/-- The level of a spot: `0` for a root and one above its level for a key. -/
def level : E.Spot → ℕ
  | root _ => 0
  | key a => a.n + 1

/-- The symbol type of a spot. -/
@[reducible] def Sym : E.Spot → Type
  | root r => r.Sym
  | key a => E.Pad a.kind

/-- The station of a spot. -/
def st : (p : E.Spot) → Station E.C p.Sym
  | root r => r.st
  | key a => E.pad a.kind

/-- The desk of a spot. -/
abbrev bundle (p : E.Spot) : E.flow.Desk := ⟨p.Sym, E.kit.box p.st⟩

instance (p : E.Spot) : Nonempty p.Sym := p.st.nonempty
instance (p : E.Spot) : Finite p.Sym := p.st.finite

end Spot

/-- Universal signal domain. -/
def Ω (E : Env) := ∀ p : E.Spot, p.Sym

instance : Nonempty E.Ω := inferInstanceAs (Nonempty (∀ p : E.Spot, p.Sym))

/-- The value of the sample `ω` at the spot `p`. -/
def Spot.sym (p : E.Spot) (ω : E.Ω) : p.Sym := ω p

/-- The signal reading a root. -/
def Root.sym (r : E.Root) : E.Ω → r.Sym := (Spot.root r).sym

/-- The signal reading the pad of a key. -/
def Key.pad (a : E.Key) : E.Ω → E.Pad a.kind := (Spot.key a).sym

/-- The data of a sample visible below level `n`: root symbols and lower-level key values. -/
def levels (n : ℕ) (ω : E.Ω) : E.Levels n :=
  ⟨fun r => r.sym ω, fun i k name => ω (.key ⟨i,k,name⟩)⟩

/-- The argument of a key, evaluated on the level data of a sample. -/
def Key.arg (a : E.Key) : E.Ω → E.Arg a.kind :=
  Name.equiv _ _ a.name ∘ levels _

/-- The residual of the key's argument and pad. -/
def Key.res (a : E.Key) (ω : E.Ω) : E.Out a.kind :=
  E.residual _ (a.arg ω) (a.pad ω)

/-- Eligible to furnish a split signal at argument f (argument nonconstant,
minimal possible level). Not requiring legality yet. -/
def First {k : E.Kind} (f : E.Ω → E.Arg k) (n : ℕ) (name : E.Name n k) : Prop :=
  (∃ x y, f x ≠ f y) ∧
  (Key.mk n k name).arg = f ∧
  ∀ m (b : E.Name m k), (Key.mk m k b).arg = f → n ≤ m

open Classical in
/-- The canonical split pad. Returns a constant in the absence of a `First` name.
In particular returns a constant for constant f. -/
def split (E : Env) (k : E.Kind) (f : E.Ω → E.Arg k) : E.Ω → E.Pad k :=
  if h : ∃ n, ∃ a, First f n a then (Key.mk h.choose k h.choose_spec.choose).pad
  else fun _ ↦ Classical.ofNonempty

end Env
end OAI.NumberTheory.EllipticRank.LEX
