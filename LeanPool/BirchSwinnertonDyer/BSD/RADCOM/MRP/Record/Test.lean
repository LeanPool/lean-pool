/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Weave.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.MRP.Pack
import Mathlib.Order.Extension.Linear

/-! # Record tests on weaves -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR

namespace Sheet.Weave
variable {C : Sheet} {J : Type} (V : C.Weave (J × Bool))

open scoped Classical in
/-- The pack of single-site objects of a two-sided weave. -/
def pack : MRP.Pack C J :=
  ⟨fun i => V.obj {(i, false)}, fun j => V.obj {(j, true)}⟩

open scoped Classical in
/-- The two sites consisting of left `i` and right `j`. -/
def pairSites (i j : J) : Finset (J × Bool) := {(i, false), (j, true)}

open scoped Classical in
/-- The multiplication arrow joining the left site `i` and the right site `j`. -/
def pairMul (i j : J) : C.Arr :=
  V.mul {(i, false)} {(j, true)}

open scoped Classical in
/-- Regroup by matched pairs. -/
def paired (π : Equiv.Perm J) : C.Weave J :=
  V.group fun i => pairSites i (π i)

variable [C.Tensor] [C.Rectangle] [Fintype J]

open scoped Classical in
/-- Tensor product of cuts on matched pair objects. -/
def pairRect (π : Equiv.Perm J) (U : J → C.Cut) : C.Cut :=
  (V.paired π).rect (fun i => (V.pairMul i (π i)).map (U i)) Finset.univ

open scoped Classical in
/-- Cylinder from one pair. -/
def pairCyl (i j : J) (U : C.Cut) : C.Cut :=
  let s := pairSites i j
  (V.mul s sᶜ).map ((V.pairMul i j).map U * (V.obj sᶜ).full)

end Sheet.Weave

namespace MRP

open scoped Classical in
/-- The left and right layer choices. -/
@[ext] structure Record (J : Type) where
  /-- The left layer choice for each element of `J`. -/
  l : J → Fin 3
  /-- The right layer choice for each element of `J`. -/
  r : J → Fin 3

namespace Record
variable {J : Type}

open scoped Classical in
/-- The equivalence between records and pairs of functions `J → Fin 3`. -/
def equiv : Record J ≃ ((J → Fin 3) × (J → Fin 3)) :=
  ⟨fun r => (r.l, r.r), fun x => ⟨x.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩

open scoped Classical in
instance [Fintype J] : Fintype (Record J) :=
  Fintype.ofEquiv _ equiv.symm

open scoped Classical in
instance : Inhabited (Record J) := ⟨⟨0, 0⟩⟩

open scoped Classical in
/-- Consistency with the matching π. -/
def Fits (r : Record J) (π : Equiv.Perm J) : Prop :=
  ∀ i, r.l i = r.r (π i)

open scoped Classical in
/-- The record with left entries `l` whose right entries are matched along `π`. -/
def fit (π : Equiv.Perm J) (l : J → Fin 3) : Record J :=
  ⟨l, fun j => l (π.symm j)⟩

/-- A linear order on records refining the componentwise order. -/
@[no_expose] noncomputable def orderChoice : { o : LinearOrder (Record J) //
    ∀ {r s : Record J}, r.l ≤ s.l → r.r ≤ s.r → o.le r s } :=
  Classical.choice ⟨⟨LinearOrder.lift' (fun r => toLinearExtension (equiv r)) equiv.injective,
    fun {r s} hl hr => toLinearExtension.monotone (a := equiv r) (b := equiv s) ⟨hl, hr⟩⟩⟩
open scoped Classical in
/-- Use a fixed linear extension of the coordinatewise partial order. -/
instance : LinearOrder (Record J) := orderChoice.val

open scoped Classical in
theorem le_of_le {r s : Record J} (hl : r.l ≤ s.l) (hr : r.r ≤ s.r) : r ≤ s :=
  orderChoice.prop hl hr

end Record

open scoped Classical in
/-- Record test data. `K i j`, `T i j` are cuts on the pair object
`V.pack.obj i j`, when valid. -/
@[ext] structure Test (C : Sheet) (J : Type) where
  /-- The weave underlying the test. -/
  V : C.Weave (J × Bool)
  /-- The `K` cut on the pair object for each pair of sites. -/
  K : J → J → C.Cut
  /-- The `T` cut on the pair object for each pair of sites. -/
  T : J → J → C.Cut

namespace Test

variable {C : Sheet} {J : Type} (t : Test C J)

open scoped Classical in
/-- The pack of the test's weave. -/
abbrev pack : Pack C J := t.V.pack

open scoped Classical in
/-- The object of the test's weave on all sites. -/
def Z [Fintype J] : C.Ob := t.V.obj Finset.univ

open scoped Classical in
/-- All site objects of the test have positive rank. -/
abbrev Live [C.Length] : Prop := t.pack.Live

open scoped Classical in
/-- The low cut for value `b`: zero, `K` or `T`. -/
def lo (i j : J) (b : Fin 3) : C.Cut :=
  if b = 0 then ⊥ else if b = 1 then t.K i j else t.T i j

variable [C.Tensor]

open scoped Classical in
/-- A test is valid when its weave is good and `K ≤ T ≤ full`. -/
structure Valid : Prop where
  good : t.V.Good
  K_le : t.K ≤ t.T
  T_le : t.T ≤ t.pack.full

open scoped Classical in
/-- The high cut for value `b`: `K`, `T` or the full cut. -/
def hi (i j : J) (b : Fin 3) : C.Cut :=
  if b = 0 then t.K i j else if b = 1 then t.T i j else t.pack.full i j

open scoped Classical in
/-- The length gap between the high and low cuts for value `b`. -/
def weight [C.Length] (i j : J) (b : Fin 3) : ℝ :=
  len (t.hi i j b) - len (t.lo i j b)

variable [Fintype J]

open scoped Classical in
/-- Mass of site grade for this record and matching. -/
def mass [C.Length] (π : Equiv.Perm J) (r : Record J) : ℝ :=
  if r.Fits π then ∏ i, t.weight i (π i) (r.l i)
  else 0

variable [C.Rectangle]

open scoped Classical in
/-- Approximation from above by intersections of crosses,
with the local factors depending only on that site. -/
structure Approx [C.Length] (m : ℕ) (δ : ℝ) : Prop where
  K : t.pack.Approx m δ t.K
  T : t.pack.Approx m δ t.T

variable (π : Equiv.Perm J)

open scoped Classical in
/-- The pair rectangle of the high cuts given by `l` under the matching `π`. -/
def wingHi (l : J → Fin 3) : C.Cut :=
  t.V.pairRect π fun i => t.hi i (π i) (l i)

open scoped Classical in
/-- The join over `j` of the pair rectangles with the `j`-th side lowered to the low cut. -/
def wingLo (l : J → Fin 3) : C.Cut :=
  Finset.univ.sup fun j =>
    t.V.pairRect π fun i =>
      if i = j then t.lo i (π i) (l i) else t.hi i (π i) (l i)

open scoped Classical in
/-- The high wing of a record if it fits `π`, and zero otherwise. -/
def siteHi (r : Record J) : C.Cut :=
  if r.Fits π then t.wingHi π r.l else ⊥

open scoped Classical in
/-- The low wing of a record if it fits `π`, and zero otherwise. -/
def siteLo (r : Record J) : C.Cut :=
  if r.Fits π then t.wingLo π r.l else ⊥

end Test

end MRP
end OAI.NumberTheory.BSD.RADCOM
