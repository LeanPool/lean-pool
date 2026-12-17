/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ParameterRow
public import LeanPool.ConservedThermalRegister.C200WirePhysicalRate

/-! # Original-depth physical experiment with bounded raw Gaussian parameter work -/

@[expose] public section

namespace C200.Physical.Patch.Array
open C200.Coding C200.Coding.Resource C200.Coding.Resource.Binary C200.Coding.InnerBits
open C200.Coding.InnerScan C200.Entropy.Pulse Filter Finset
/-- Synthesis of the native wire-level thermal digits at the original code's precision. -/
def ParameterReady (name : ℕ → Box) (k M prec A E D : ℕ) : Prop :=
  let p := 2 * (prec * geom M D);
  let H := A * (p + 1) ^ E;
  let Q := (2 * (D + 1)) ^ ((2 * prec) * M)
  let row := rowCircuit (Parameter.boxCells (name p) p H)
  (∀ i, value (row.rows.get i) = coldTicks (fun _ : Fin (k + 2) => name) p 0 i) ∧
    2 ^ p ≤ Q ∧ (k + 2) * row.pay ≤ (k + 2) * Parameter.boxFee (A * (Q + 1) ^ E) Q
/--
Same rate, geometries, physical code, encoder and receiver on the same original experiment,
now with all Gaussian digits supplied by the metered native box circuit.
The external fixed-parameter name is the one in the frozen theorem; its word emission is
charged separately.
-/
theorem wired_with_native_parameter (name : ℕ → Box) (u : ℝ) {T : ℝ} (tp : 0 < T)
    (valid : ∀ p, (name p).Valid u T ((1 / 2 : ℚ) ^ p)) (A E : ℕ)
    (names : ∀ p, (name p).Fits (A * (p + 1) ^ E)) {r : ℝ} (pos : 0 < r)
    (below : r < integerCapacity (thermalSite u T)) :
    ∃ k : ℕ,
      ∃ ri ro : ℚ,
        0 < ri ∧
          0 < ro ∧
            ri < 1 ∧
              ro < 1 ∧
                ∃ M prec num den : ℕ,
                  0 < M ∧
                    0 < prec ∧
                      0 < den ∧
                        ∃ c : ℝ,
                          0 < c ∧
                            ∀ᶠ D : ℕ in atTop,
                              WiredAt name u tp k r c ri ro M prec num den D ∧
                                ParameterReady name k M prec A E D :=
  by
  obtain ⟨k, ri, ro, ri0, ro0, ri1, ro1, M, prec, num, den, mp, pp, dp, c, cp, works⟩ :=
    wired_physical_all_rates name u tp valid pos below
  refine ⟨k, ri, ro, ri0, ro0, ri1, ro1, M, prec, num, den, mp, pp, dp, c, cp, ?_⟩
  have temps :=
    memo_eventual (fun _ : Fin 1 => name) (fun _ => u) (fun _ => T) (fun _ => tp)
      (fun _ => valid) mp pp
  filter_upwards [works, temps] with D phys hot
  let p := 2 * (prec * geom M D)
  have precis : p ≤ (2 * prec) * (((D + 1).log2 + 1) * M) := by
    dsimp [p, geom, bitWindow]
    rw [Nat.mul_assoc]
  have ⟨v, addr, cost⟩ :=
    Parameter.original_parameter_row (d := D) (A := A) (E := E) (names p) (hot 0).1 (hot 0).2
      precis le_rfl
  exact ⟨phys, v, addr, Nat.mul_le_mul_left (k + 2) cost⟩
end C200.Physical.Patch.Array
