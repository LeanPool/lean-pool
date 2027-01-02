/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C09.Volume.Edges
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C08.Diagonal.NetDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Tensor.Ten

/-! # Cloths: coloured tape families with widths -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09
open Sheet

open scoped Classical in
/-- Tape data at every width. -/
structure Weaver (W : Coh) (G : QGroup) where
  /-- The object of the tape at each width. -/
  spool : ℝ → W.C.Ob
  /-- The kernel cut for a width and a profile. -/
  ker : ℝ → Profile G → W.G.Cut
  /-- The second cut for a width and a profile. -/
  second : ℝ → Profile G → W.G.Cut
  /-- The base mask cut, depending on three real parameters. -/
  maskBase : ℝ → ℝ → ℝ → W.G.Cut

namespace Weaver
variable {W : Coh} {G : QGroup} (L : Weaver W G)

open scoped Classical in
/-- Product description: name each factor with a distinct color and
give it a width (before clipping). -/
@[ext] structure Cloth (_L : Weaver W G) (ι : Type) where
  /-- The distinct real color naming each factor. -/
  color : ι ↪ ℝ
  /-- The width of each factor, before clipping. -/
  width : ι → ℝ

open scoped Classical in
/-- The kernel with object `L.spool w`, map `L.ker w`, width `max w 0` and last parameter `1`. -/
def base (w : ℝ) : Kernel W G :=
  ⟨L.spool w, L.ker w, max w 0, 1⟩

open scoped Classical in
/-- The kernel like `base w` but using the second-generation map `L.second w`. -/
def shadeBase (w : ℝ) : Kernel W G :=
  ⟨L.spool w, L.second w, max w 0, 1⟩

section Slot
variable [W.Strict]

open scoped Classical in
/-- Tape, tagged with color `c`. -/
def tape (c w : ℝ) : Kernel W G := (L.base w).tag c

open scoped Classical in
/-- Second generation tape, differing only on kernel assignments. -/
def shade (c w : ℝ) : Kernel W G := (L.shadeBase w).tag c

open scoped Classical in
/-- Mask at a half-open portion. -/
def mask (c w l r : ℝ) : W.G.Cut :=
  ((W.η.ob (L.spool w)).enter c).map (L.maskBase w l r)

end Slot

variable {L}

open scoped Classical in
/-- Two sublists form a partition. -/
structure Divides {ι J K : Type} (f : J ↪ ι) (g : K ↪ ι) : Prop where
  disj : ∀ j k, f j ≠ g k
  cover : ∀ i, i ∈ Set.range f ∨ i ∈ Set.range g

open scoped Classical in
/-- Remaining vertices at a star center. -/
structure Removes {ι J : Type} (i : ι) (f : J ↪ ι) : Prop where
  ne : ∀ j, f j ≠ i
  cover : ∀ k, k ≠ i → k ∈ Set.range f

open scoped Classical in
/-- All indices, as a finite set. -/
def indices (ι : Type) [Finite ι] : Finset ι := Set.toFinite Set.univ |>.toFinset

open scoped Classical in
/-- Product over all indices. -/
def batch {ι : Type} [Finite ι] {M : Type*} [Monoid M] (X : ι → M) : M :=
  (indices ι).ten X

namespace Cloth
variable {ι J : Type} (c : L.Cloth ι)

open scoped Classical in
/-- The cloth pulled back along the embedding `f` of index types. -/
def pull (f : J ↪ ι) : L.Cloth J :=
  ⟨f.trans c.color, c.width ∘ f⟩

open scoped Classical in
/-- The cloth with the index `i` removed. -/
def erase (i : ι) : L.Cloth {j // j ≠ i} :=
  c.pull (.subtype _)

open scoped Classical in
/-- The cloth with the two indices `i` and `j` removed. -/
def erase₂ (i j : ι) : L.Cloth {k // k ≠ i ∧ k ≠ j} :=
  c.pull (.subtype _)

open scoped Classical in
/-- The cloth with colours replaced by `d` and the same widths. -/
def recolor (d : ι ↪ ℝ) : L.Cloth ι :=
  ⟨d, c.width⟩

variable [W.Strict]

open scoped Classical in
/-- The tape kernel at the colour and width of index `i`. -/
def slot (i : ι) : Kernel W G :=
  L.tape (c.color i) (c.width i)

open scoped Classical in
/-- The shade kernel at the colour and width of index `i`. -/
def shade (i : ι) : Kernel W G :=
  L.shade (c.color i) (c.width i)

open scoped Classical in
/-- The mask cut over the interval parameters `l`, `r` for the colour and width of index `i`. -/
def mask (i : ι) (l r : ℝ) : W.G.Cut :=
  L.mask (c.color i) (c.width i) l r

variable [Finite ι]

open scoped Classical in
/-- Product of tapes. -/
def obj : W.C.Ob := batch fun i => (c.slot i).obj

open scoped Classical in
/-- Its full cut. -/
def full : W.G.Cut := (W.η.ob c.obj).full

open scoped Classical in
/-- A diagonal constraint as a cylinder on the product. For distinct indices only. -/
def edge (i j : ι) (P : Profile G) : W.G.Cut :=
  (c.slot i).diag (c.slot j) P * (c.erase₂ i j).full

open scoped Classical in
/-- Section. -/
def sec (E : Edges ι (Profile G)) : W.G.Cut :=
  meets c.full fun ij : {ij : ι × ι // ij.1 ≠ ij.2} =>
    c.edge ij.val.1 ij.val.2 (E ij.val.1 ij.val.2)

open scoped Classical in
/-- Product of slot kernels. -/
def kernels (F : ι → Profile G) : W.G.Cut :=
  batch fun i => (c.slot i).ker (F i)

open scoped Classical in
/-- Product of second generation kernels. -/
def shades (F : ι → Profile G) : W.G.Cut :=
  batch fun i => (c.shade i).ker (F i)

open scoped Classical in
/-- Net on the product of tapes with given cut imposed. -/
def net (M : W.G.Cut) : KNet W G ι where
  obj := c.obj
  mask := M
  tape := c.slot
  side i := (c.erase i).obj
  arrow _ := (W.η.ob c.obj).id

end Cloth
end Weaver
end OAI.NumberTheory.BSD.RADCOM.C09
