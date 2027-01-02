/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.MRP.Record.Ride
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.ProjectorDefs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Geom.TransportFlag
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Projector

/-!
# Displacement toll and cheap dividers

The toll is unnormalized (to be divided by score scale and square root
of rank). It prices each action by displacement of the extended flag.

A divider splits the test layers by two compatible projector families
on the pairs. It is cheap if the four kinds of sign masks have small toll.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet OAI.NumberTheory.HeckeWeil.AR Finset
variable {C : Sheet} {J : Type}

variable [C.Tensor]

namespace Sheet.Weave
variable [C.Rectangle] [C.Length] [C.Complete] [Fintype J] {Λ : Type} [Finite Λ]

open scoped Classical in
/-- The displacement of the extended flag under the action of the pair arrows. -/
def toll (V : C.Weave (J × Bool)) (X : C.Stack Λ) (π : Λ → Equiv.Perm J)
    (F : X.total.Flag) (x : J → J → C.Arr) : ℝ :=
  dist ((V.obj univ).rFlag X.total F)
    ((V.action V X π x).pushFlag (V.obj univ * X.total) ((V.obj univ).rFlag X.total F))

end Sheet.Weave

namespace MRP

open scoped Classical in
/-- Projector families `p`, `q` onto the `K` and `T` cuts of a test, with `p ⊚ q = p`. -/
structure Divider (t : Test C J) where
  /-- The projector onto the `K` cut for each pair of sites. -/
  p : J → J → C.Arr
  /-- The projector onto the `T` cut for each pair of sites. -/
  q : J → J → C.Arr
  proj_p (i j) : (p i j).ProjOn (t.pack.obj i j) (t.K i j)
  proj_q (i j) : (q i j).ProjOn (t.pack.obj i j) (t.T i j)
  chain (i j) : p i j ⊚ q i j = p i j

namespace Divider
variable {t : Test C J} (a : Divider t)

open scoped Classical in
/-- false = first projector. -/
def pr (k : Bool) := if k then a.q else a.p

open scoped Classical in
theorem pr_proj (k i j) : (a.pr k i j).Proj (t.pack.obj i j) := by
  cases k
  · exact (a.proj_p i j).toProj
  · exact (a.proj_q i j).toProj

open scoped Classical in
/-- The index `j` when `s` is true, and `i` otherwise. -/
def side (s : Bool) (i j : J) := if s then j else i

open scoped Classical in
/-- false = left site mask. -/
def mask (k s : Bool) (u : J → ZMod 2) (i j : J) : C.Arr :=
  if u (side s i j) ≠ 0 then (a.pr k i j).sign
  else (t.pack.obj i j).id

open scoped Classical in
theorem mask_on (k s u) : t.V.PairOn t.V (a.mask k s u) := by
  intro i j
  unfold mask
  split
  · exact (a.pr_proj ..).toOn.sign
  · exact ⟨rfl,rfl⟩

open scoped Classical in
theorem mask_iso (k s u i j) : (a.mask k s u i j).Iso := by
  unfold mask
  split
  · exact (a.pr_proj ..).iso_sign
  · exact Ob.iso_id _

variable [C.Rectangle] [C.Length] [C.Complete] [Fintype J] {Λ : Type} [Finite Λ]

open scoped Classical in
/-- All sign masks of the divider have toll at most `δ / 8 * √(rank of Z * total rank)`. -/
def Cheap (X : C.Stack Λ) (π : Λ → Equiv.Perm J) (F : X.total.Flag) (δ : ℝ) : Prop :=
  ∀ k s u, t.V.toll X π F (a.mask k s u) ≤ δ / 8 * Real.sqrt (t.Z.rk * X.total.rk)

end Divider
end MRP
end OAI.NumberTheory.BSD.RADCOM
