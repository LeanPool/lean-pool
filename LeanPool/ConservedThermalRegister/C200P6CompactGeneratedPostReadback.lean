/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200P6MergedNativeModel
public import LeanPool.ConservedThermalRegister.C200P6CompactPostRetained
public import LeanPool.ConservedThermalRegister.C200P6CompactPostRivals
public import LeanPool.ConservedThermalRegister.C200P6CompactPostCarry
public import LeanPool.ConservedThermalRegister.C200P6CompactPostThreshold

/-! # storage and readout Compact Generated Post Readback -/

@[expose] public section

namespace C200.P6.Public.Post
open Finset U3 C200.Coding
open C200.Coding.InnerBits hiding value
open C200.P6.Denotation

private theorem vector_get_eq {n : ℕ} (xs : Vector A n) : xs.get = fun i : Fin n => xs[i] :=
  rfl

theorem rivals_width {L k H : ℕ} (t : Fin (reportCount L k) → List Bool)
    (b : Vector Bool (reportCount L k)) (hs : List (Reports L k)) (i : Fin (2 ^ L)) :
    ((rivals H t b hs).1[i]).length = H := by simp [rivals, gatedSum_width]

/-- The public constructor has exactly the table, flags, and setup bill of the
literal native circuit. No width assumption on the supplied raw words. -/
theorem generate_exact {L k : ℕ} (w H num den d : ℕ)
    (raw : Vector (List Bool) (reportCount L k)) (g h : Cyclic L) :
    generate w H num den d raw g h =
      let o := postWire w H num den d raw g h
      ⟨⟨o.table.carry, o.table.fibers, o.table.centers⟩, o.flags, o.cost⟩ :=
  by
  let mass := raw.map (pad H)
  let cap := thresholdW num den L
  let bm := rankBitmap H (C200.Coding.InnerBits.value cap.1) (fun i => mass[i])
  let hs := wireCarries k (d ^ 2) g h
  let rs := rivalBitmap H (fun i => mass[i]) bm.1 hs.1
  have padWord (x : List Bool) : bits H (value x) = pad H x := by rw [pad_eq_bits, value_eq]
  have padded : raw.map (fun x => bits H (value x)) = mass := by simp only [padWord, mass]
  have rowWidth (i : Fin (reportCount L k)) : (mass[i]).length = H := by
    simp [mass, (pad_spec ..).1]
  have riskWidth (i : Fin (2 ^ L)) : (rs.1[i]).length = H := by
    simp [rs, rivalBitmap, rivalColumn, sumIfW, (pad_spec ..).1]
  simp only [generate, postWire, greedyWidth, vector_get_eq]
  rw [padded, threshold_exact]
  simp only [fibers_exact _ rowWidth, carryTable_exact, rivals_exact]
  let W := H + L + w + 5
  let cb := book H W (fun i => rs.1[i]) (2 * 2 ^ w)
  let fixed := kept H W (fun i => rs.1[i]) cb.1
  change
    (Generated.mk ⟨hs.1, bm.1, cb.1⟩ fixed.1
        (2 * H * reportCount L k + cap.2 + bm.2 + hs.2 + rs.2 + cb.2 + fixed.2)) =
      _
  have exactBook : cb = bookGate H W (fun i => rs.1[i]) (2 * 2 ^ w) :=
    book_exact _ riskWidth _
  have exactKeep : fixed = retainedWire H W (fun i => rs.1[i]) (fun i => cb.1[i]) := by
    simpa only [vector_get_eq] using kept_exact _ riskWidth cb.1
  rw [exactKeep, exactBook]
  rfl

theorem generate_flag {L k : ℕ} (w H num den d : ℕ)
    (raw : Vector (List Bool) (reportCount L k)) (g h : Cyclic L) (i : Fin (2 * 2 ^ w)) :
    (generate w H num den d raw g h).flags[i] =
      decide (i ∈ (postWire w H num den d raw g h).table.kept) :=
  by
  rw [generate_exact]
  simp [postWire]

end C200.P6.Public.Post
