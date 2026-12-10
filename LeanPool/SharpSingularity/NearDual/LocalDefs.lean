/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.NearDual.Defs

/-!
# Local stub configurations (proof of Lemma 3.1, estimate (10))

Fix an embedded vertex set `e : Fin s ↪ Fin M`. The *local datum* of a pairing `σ` of
`Fin M × Fin 3` at `e` records, for each of the `3s` stubs `(j, k)` of the set, the stub it is
paired with: either another stub of the set (`Sum.inl`) or a stub of an exterior vertex
(`Sum.inr`), the exterior vertices being `Ext M e = {v // v ∉ range e}`.

Local data on an abstract exterior type `E` are functions `Fin s × Fin 3 → LocTgt E s`.
Relabelling the exterior by an embedding `ι : E ↪ E'` is `relab ι`. All local tallies and
local kernels are functions of the local datum, invariant under relabelling; this is what
lets the paper compare the `n`-vertex model with the `N`-vertex model.
-/

@[expose] public section


namespace SharpSingularity

open Finset

variable {s : ℕ}

/-- Targets of local stubs: an internal stub, or a stub of an exterior vertex. -/
abbrev LocTgt (E : Type*) (s : ℕ) := (Fin s × Fin 3) ⊕ (E × Fin 3)

/-- The exterior vertices of an embedded vertex set. -/
abbrev Ext (M : ℕ) {s : ℕ} (e : Fin s ↪ Fin M) := {v : Fin M // v ∉ Set.range e}

/-- A local datum is valid: injective, and internally a fixed-point-free involution. -/
def LocValid {E : Type*} (φ : Fin s × Fin 3 → LocTgt E s) : Prop :=
  Function.Injective φ ∧ ∀ x y, φ x = Sum.inl y → φ y = Sum.inl x ∧ y ≠ x

/-- The local datum of a pairing at `e`. -/
noncomputable def locOf {M : ℕ} (e : Fin s ↪ Fin M) (σ : Equiv.Perm (Fin M × Fin 3)) :
    Fin s × Fin 3 → LocTgt (Ext M e) s := fun x =>
  if h : (σ (e x.1, x.2)).1 ∈ Set.range e then
    Sum.inl (e.invOfMemRange ⟨_, h⟩, (σ (e x.1, x.2)).2)
  else Sum.inr (⟨(σ (e x.1, x.2)).1, h⟩, (σ (e x.1, x.2)).2)

/-- Relabelling the exterior along an embedding. -/
def relab {E E' : Type*} (ι : E ↪ E') (φ : Fin s × Fin 3 → LocTgt E s) :
    Fin s × Fin 3 → LocTgt E' s :=
  fun x => Sum.map id (Prod.map ι id) (φ x)

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The number of local stubs paired with exterior stubs. -/
def extCnt (φ : Fin s × Fin 3 → LocTgt E s) : ℕ :=
  (univ.filter fun x => (φ x).isRight).card

/-- The number of local pairs `a = (3s + extCnt)/2` (internal pairs plus exterior pairs). -/
def pairCntL (φ : Fin s × Fin 3 → LocTgt E s) : ℕ := (3 * s + extCnt φ) / 2

/-- The tag of a vertex (internal or exterior) and one of its stubs. -/
def tagT (t : Fin s ⊕ E) (k : Fin 3) : LocTgt E s :=
  match t with
  | Sum.inl i => Sum.inl (i, k)
  | Sum.inr v => Sum.inr (v, k)

/-- `c(t, j)`: the number of stubs of the set vertex `j` paired with stubs of `t`
(the entry `A_{t j}` of the adjacency). -/
def cT (φ : Fin s × Fin 3 → LocTgt E s) (t : Fin s ⊕ E) (j : Fin s) : ℕ :=
  (univ.filter fun kk : Fin 3 × Fin 3 => φ (j, kk.1) = tagT t kk.2).card

/-- The number of exterior vertices visited. -/
def extV (φ : Fin s × Fin 3 → LocTgt E s) : ℕ :=
  (univ.filter fun v : E => ∃ j, cT φ (Sum.inr v) j ≠ 0).card

/-- The number of stubs of `t` landing in the set (`rowCnt`). -/
def rowL (φ : Fin s × Fin 3 → LocTgt E s) (t : Fin s ⊕ E) : ℕ := ∑ j, cT φ t j

/-- `h_j`: rows with a single stub into the set, attached at `j`. -/
def hL (φ : Fin s × Fin 3 → LocTgt E s) (j : Fin s) : ℕ :=
  (univ.filter fun t => rowL φ t = 1 ∧ cT φ t j = 1).card

/-- Set vertices with no singleton rows attached. -/
def zL (φ : Fin s × Fin 3 → LocTgt E s) : Finset (Fin s) := univ.filter fun j => hL φ j = 0

/-- Set vertices with exactly one singleton row attached. -/
def jL (φ : Fin s × Fin 3 → LocTgt E s) : Finset (Fin s) := univ.filter fun j => hL φ j = 1

/-- Set vertices with at least two singleton rows attached. -/
def hSetL (φ : Fin s × Fin 3 → LocTgt E s) : Finset (Fin s) := univ.filter fun j => 2 ≤ hL φ j

/-- `m`: the number of singleton rows. -/
def mL (φ : Fin s × Fin 3 → LocTgt E s) : ℕ := (univ.filter fun t => rowL φ t = 1).card

/-- `m_H`. -/
def mHL (φ : Fin s × Fin 3 → LocTgt E s) : ℕ := ∑ j ∈ hSetL φ, hL φ j

/-- The local kernel `|ker_ℓ B_Z|`, in local coordinates. -/
noncomputable def kerL (φ : Fin s × Fin 3 → LocTgt E s) (Z : Finset (Fin s)) (ℓ : ℕ)
    [NeZero ℓ] : ℕ :=
  (univ.filter fun y : Fin s → ZMod ℓ =>
    (∀ j, j ∉ Z → y j = 0) ∧ ∀ t, ∑ j, (cT φ t j : ZMod ℓ) * y j = 0).card

end SharpSingularity
