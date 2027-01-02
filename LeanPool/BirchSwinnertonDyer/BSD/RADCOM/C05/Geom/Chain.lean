/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.ShaFiniteness.Flags.Interval
public import LeanPool.BirchSwinnertonDyer.ShaFiniteness.Flags.Product
public import LeanPool.BirchSwinnertonDyer.ShaFiniteness.Flags.Maps
public import LeanPool.BirchSwinnertonDyer.ShaFiniteness.Flags.Canonical

/-! # Finite chains, their layers and masses -/

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD.RADCOM

/-- Chain of cuts, viewed as an ordered list of consecutive intervals in the lattice,
from ⊥ to ⊤. Uses a small index type; steps of length zero allowed. -/
structure FChain (L : Type*) [PartialOrder L] [BoundedOrder L] where
  /-- The finite linearly ordered type indexing the steps of the chain. -/
  ι : Type
  [finite : Fintype ι]
  [order : LinearOrder ι]
  /-- The lower cut of each step. -/
  lo : ι → L
  /-- The upper cut of each step. -/
  hi : ι → L
  le (i) : lo i ≤ hi i
  disjoint {i j} : i < j → hi i ≤ lo j
  telesc (f : L → ℝ) : ∑ i, (f (hi i) - f (lo i)) = f ⊤ - f ⊥

attribute [instance] FChain.finite FChain.order

/-- Unweighted product of rank lattices with d₁ metric. -/
abbrev RProd {ι : Type*} (L : ι → Type*) := WProd L (fun _ => ⟨1, zero_lt_one⟩)

namespace FChain

section

variable {L : Type*} [PartialOrder L] [BoundedOrder L] (c d : FChain L)

instance fact (i : c.ι) : Fact (c.lo i ≤ c.hi i) := ⟨c.le i⟩

/-- The interval of the lattice from `c.lo i` to `c.hi i`. -/
abbrev Layer (i : c.ι) : Type _ := Set.Icc (c.lo i) (c.hi i)

/-- All steps have positive mass. -/
def Strict : Prop := ∀ i, c.lo i < c.hi i

/-- `d` refines `c`, with prescribed map on layers (unique for strict chains). -/
structure Refine where
  /-- The map sending each layer of `d` to its parent layer of `c`. -/
  parent : d.ι → c.ι
  mono : Monotone parent
  lo_le (i) : c.lo (parent i) ≤ d.lo i
  le_hi (i) : d.hi i ≤ c.hi (parent i)
  telesc (j : c.ι) (f : L → ℝ) :
    ∑ i with parent i = j, (f (d.hi i) - f (d.lo i)) = f (c.hi j) - f (c.lo j)

end

variable {L : Type*} [RankLat L] (c : FChain L)

/-- The length of the upper end of layer `i` minus that of its lower end. -/
def mass (i : c.ι) := len (c.hi i) - len (c.lo i)

/-- Graded rank lattice. -/
abbrev Gr := RProd c.Layer

/-- Grade of a cut. -/
def grade (U : L) : c.Gr := WProd.mk fun i =>
  ⟨c.lo i ⊔ c.hi i ⊓ U, le_sup_left, sup_le (c.le i) inf_le_left⟩

/-- Grade of a flag. -/
def gradeF : F L → F c.Gr := pushF c.grade

/-- Graded cut can be concatenated if using any later entry entails filling all earlier. -/
def CanCat (U : c.Gr) : Prop :=
  ∀ i j, i < j → U i = ⊤ ∨ U j = ⊥

/-- Graded flag can be concatenated if scores already in order by layers. -/
def CanCatF (x : F c.Gr) : Prop := ∀ t, c.CanCat (cut x t)

/-- Concatenate graded cut. Use only when `CanCat`. -/
def cat (U : c.Gr) : L := ⨆ i, ⨆ (_ : U i ≠ ⊥), (U i : L)

/-- Concatenate graded flag. Use only when `CanCatF`. -/
def catF : F c.Gr → F L := pushF c.cat

/-- Flag from scores per layer (use for antitone scores). -/
def flag (s : c.ι → ℝ) : F L :=
  assemble (F L) fun t => ⨆ i, ⨆ (_ : t ≤ s i), c.hi i

variable {c d : FChain L}

/-- Transport from one grading to a refinement. -/
def Refine.tr (r : Refine c d) (U : c.Gr) : d.Gr :=
  WProd.mk fun i => d.grade (U (r.parent i) : L) i

/-- Transport flags from one grading to a refinement. -/
def Refine.trF (r : Refine c d) : F c.Gr → F d.Gr := pushF r.tr

end FChain
end OAI.NumberTheory.BSD.RADCOM
