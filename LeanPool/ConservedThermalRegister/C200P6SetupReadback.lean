/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200P6MergedNativeModel
public import LeanPool.ConservedThermalRegister.C200MeteredProtectedWiredJoin
public import LeanPool.ConservedThermalRegister.C200P6CompactGeneratedPostReadback
public import LeanPool.ConservedThermalRegister.C200P6CompactGaussianRowReadback
public import LeanPool.ConservedThermalRegister.C200P6CompactDPRun
public import LeanPool.ConservedThermalRegister.C200P6NameGuardReadback

/-! # storage and readout Setup Readback -/

@[expose] public section

namespace C200.P6.Public.Setup
open C200.Coding C200.Coding.InnerBits C200.Coding.Resource C200.Protected.Tape
open C200.Entropy.Pulse
open C200.Physical.Patch.Array C200.Protected.ArrayCore C200.Protected.Gates

theorem carryWeight_exact (L j : ℕ) : carryWeight L j = weightAt L j := by
  cases j with
  | zero => simp [carryWeight]
  | succ j => exact Denotation.dpWeight_native L j

theorem wordLabels_exact (w : ℕ) : Routing.wordLabels w = Maps.wordLabels w := by
  induction w with
  | zero => rfl
  | succ w ih => simp only [Routing.wordLabels, Maps.wordLabels, ih]

private theorem row_of_names (U : Name u) (Temp : Name T) (p H : ℕ) :
    Gaussian.row (endpoint U p false) (endpoint U p true) (endpoint Temp p false)
        (endpoint Temp p true) p H =
      let B := Parameter.Dyadic.box (nativeName U).fn (nativeName Temp).fn p
      let row := rowCircuit (Parameter.boxCells B p H)
      (row.rows.get, row.pay) :=
  by
  have h :=
    GaussianReadback.row_exact (Parameter.Dyadic.box (nativeName U).fn (nativeName Temp).fn p)
      p H
  simpa only [Parameter.Dyadic.box, native_endpoints] using h

/-- The complete setup agrees with the same local lets of the native
    metered stream at E=1. The output retains the full row, table, flags,
    and original label words along with every paid setup summand. -/
theorem setupPipeline_exact (U0 : Name u) (Temp0 : Name T) (k : ℕ) (ri : ℚ)
    (M prec num den A D : ℕ) :
    setupPipeline U0 Temp0 k ri M prec num den A D =
      let U := nativeName U0
      let Temp := nativeName Temp0
      let name := Parameter.Dyadic.box U.fn Temp.fn
      let L := geom M D
      let n := D / L
      let b := D % L
      let d := n * L + b
      let w := scheduleFloor ri L
      let p := 2 * (prec * L)
      let names := fun _ : Fin (k + 2) => name
      let dp := paidSource L p (A * (p + 1) ^ 1) (fun j => names j p) 0 Fin.succ
      let post :=
        postWire w (jointWidth p L (k + 2)) num den d dp.1 (weightAt L L) (weightAt L (L - 1))
      let row := rowCircuit (Parameter.boxCells (name p) p (A * (p + 1) ^ 1))
      let labels := Maps.wordLabels w
      ⟨row.rows.get,
        ⟨⟨post.table.carry, post.table.fibers, post.table.centers⟩, post.flags, post.cost⟩,
        labels.1,
        (k + 2) * row.pay + post.cost + dp.2 + labels.2 + (Parameter.Dyadic.frame U p).fee +
          (Parameter.Dyadic.frame Temp p).fee⟩ :=
  by
  simp only [setupPipeline, carryWeight_exact, wordLabels_exact,
    NameGuardReadback.frameFee_exact, row_of_names, Denotation.sourceDP_exact, pow_one]
  let L := blockLength M D
  let w := schedule ri L
  let p := precision prec L
  let B := Parameter.Dyadic.box (nativeName U0).fn (nativeName Temp0).fn p
  let row := rowCircuit (Parameter.boxCells B p (A * (p + 1)))
  let dp := paidSource (k := k) L p (A * (p + 1)) (fun _ : Fin (k + 2) => B) 0 Fin.succ
  let d := (D / L) * L + D % L
  let H := jointWidth p L (k + 2)
  let obs (post : Post.Generated L k w) : Prepared L k w p :=
    ⟨row.rows.get, post, (Maps.wordLabels w).1,
      (k + 2) * row.pay + post.fee + dp.2 + (Maps.wordLabels w).2 +
          (Parameter.Dyadic.frame (nativeName U0) p).fee +
        (Parameter.Dyadic.frame (nativeName Temp0) p).fee⟩
  have post :=
    Post.generate_exact (L := L) (k := k) w H num den d dp.1 (weightAt L L)
      (weightAt L (L - 1))
  exact congrArg obs post

end C200.P6.Public.Setup
