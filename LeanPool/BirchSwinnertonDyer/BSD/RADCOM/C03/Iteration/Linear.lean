/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Iteration.Basic
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.LinearDefs
import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C03.Limit.Linear
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.UP.Existence

/-!
## Linearity across flattening
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Limit.Flatten
open Sheet Filter Topology
universe u v w

variable {ι : Type u} {κ : ι → Type v} {Ω : Type w}
  [Small.{1} ι] [∀ i, Small.{1} (κ i)] [Small.{1} Ω]
  {U : Ultrafilter ι} {V : ∀ i, Ultrafilter (κ i)}
  (z : ∀ i, κ i → Ω)
  (W : Ω → Coh) {X : ι → Coh} {Y : Coh}
  (K : ∀ i, Limit (V i) (fun j => W (z i j)) (X i))
  (L : Limit U X Y) (M : Limit (fubiniOn U V z) W Y)

variable {z W K L M} {ν : Flatten z W K L M}
variable (ν) (k : Type*) [Field k]
  [∀ ω, (W ω).G.Linear k] [∀ ω, (W ω).G.Compatible k]
  [∀ i, (X i).G.Linear k] [∀ i, (X i).G.Compatible k]
  [Y.G.Linear k] [Y.G.Compatible k]
include ν

theorem linear_iff_ae (h : ∀ᶠ i in U, (K i).Linear k) :
    M.Linear k ↔ L.Linear k := by
  rw [M.linear_iff_link_unit,L.linear_iff_link_unit]
  refine forall_congr' fun a => ν.glue_one.arr_iff ν.glue_one ?_
  exact h.mono fun i hi => (K i).linear_iff_link_unit.mp hi a

theorem linear_iff [∀ i, (K i).Linear k] : M.Linear k ↔ L.Linear k :=
  ν.linear_iff_ae k (.of_forall fun _ => by infer_instance)

end OAI.NumberTheory.BSD.RADCOM.Coh.Limit.Flatten
