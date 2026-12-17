/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200P6FrozenJoin
public import LeanPool.ConservedThermalRegister.C200DPProtectedInput
public import LeanPool.ConservedThermalRegister.C200TapeTransport
public import LeanPool.ConservedThermalRegister.C200ProtectedReader

/-! # Exact integrated compact primitive transport on the same physical writer and reader -/

@[expose] public section

noncomputable section
namespace C200.Physical.Patch.Array
open U3 C200.Coding C200.Coding.InnerScan C200.Coding.InnerBits C200.Coding.Resource
open C200.Coding.Resource.Binary C200.Entropy.Pulse Jump Filter Finset Polynomial
open scoped NNReal ENNReal Topology
open C200.Protected.Gates C200.Protected.Tape
/-- Bounds for the finite numerical constructor and the very same code decoded
from K signed accumulated currents, not knowledge of the start or endpoint state.
The code sees only the actual cyclic exports, each exactly D physical register bits. -/
def ProtectedStreamAt {u T : ℝ} (U0 : C200.Protected.Tape.Name u)
    (Temp0 : C200.Protected.Tape.Name T) (tp : 0 < T) (k : ℕ) (target c : ℝ) (ri ro : ℚ)
    (M prec num den A E D : ℕ) : Prop :=
  let U := nativeName U0;
  let Temp := nativeName Temp0
  let name := Parameter.Dyadic.box U.fn Temp.fn
  let L := geom M D;
  let n := D / L;
  let b := D % L;
  let d := n * L + b;
  let w := scheduleFloor ri L
  let q := scheduleFloor ro n;
  let z := (n - q) / 2;
  let p := 2 * (prec * L)
  let names := fun _ : Fin (k + 2) => name
  let dp := paidSource L p (A * (p + 1) ^ E) (fun j => names j p) 0 Fin.succ
  let post :=
    postWire w (jointWidth p L (k + 2)) num den d dp.1 (weightAt L L) (weightAt L (L - 1))
  let row := rowCircuit (Parameter.boxCells (name p) p (A * (p + 1) ^ E))
  d = D ∧
    Nat.card (Fin q → Word w) = 2 ^ (w * q) ∧
      target * D ≤ (w : ℝ) * q ∧
        (∀ i, value (row.rows.get i) = coldTicks names p 0 i) ∧
          (∀ (z : ℤ) (h : ℕ) (hot : Bool) (j : PKey),
              Parameter.Dyadic.pinWord (Parameter.Dyadic.frame U p)
                  (Parameter.Dyadic.frame Temp p) hot z h j =
                word h
                  (Parameter.inputs (name p) z
                    (Parameter.Dyadic.pick hot (name p).cold (name p).hot) j)) ∧
            ∃ hw : 0 < w,
              (∀ msg : Fin q → Word w,
                  ∀ y : Fin (k + 1) → List Bool,
                    (k + 2) * row.pay + post.cost + dp.2 + (Maps.wordLabels w).2 +
                              (paidMappedWriter (n := n) (b := b) hw post.table post.flags
                                  msg).2 +
                            (paidMappedReader (n := n) (m := q) (b := b) hw post.table
                                post.flags z y).2 +
                          (Parameter.Dyadic.frame U p).fee +
                        (Parameter.Dyadic.frame Temp p).fee ≤
                      (totalWirePolynomial k M prec A E num den +
                              routedNativePolynomial M prec k (k + 2) +
                            fixedNamePoly U Temp M prec).eval
                        D) ∧
                let enc := fun msg : Fin q → Word w =>
                  (paidMappedWriter (n := n) (b := b) hw post.table post.flags msg).1
                let dec := fun (y : Fin (k + 1) → G d) (j : Fin q) =>
                  (paidMappedReader (n := n) (m := q) (b := b) hw post.table post.flags z
                        (readBits y)).1[j]
                ∀ (msg : Fin q → Word w) (m : ℕ) (hm : 0 < m) (hm' : m ≤ d) (η : ℝ)
                  (hp : 0 < η) (h₁ : η ≤ 1),
                  let P := fun x y => paperRead hm hm' u tp hp h₁ x y
                  ∀ t : ℝ≥0,
                    streamExperiment u T t P (k + 1) (enc msg)
                        (fun os => if dec os ≠ msg then 1 else 0) ≤
                      (ee (-(D : ℝ)) + ee (-c * D)) +
                        2 * ((k : ℝ≥0∞) + 1) * ee (-1 * (d + 2 : ℕ))

/-- The paid compact DP and native wiring replace exactly the old
    implementation-valued pairs. Budgets, codewords, decisions and actual
    finite-time observed probabilities are unchanged. -/
theorem protected_at_equiv {u T : ℝ} (U : C200.Protected.Tape.Name u)
    (Temp : C200.Protected.Tape.Name T) (tp : 0 < T) (k : ℕ) (r c : ℝ) (ri ro : ℚ)
    (M prec num den A E D : ℕ) :
    ProtectedStreamAt U Temp tp k r c ri ro M prec num den A E D ↔
      StreamPhysicalAt (nativeName U) (nativeName Temp) tp k r c ri ro M prec num den A E D :=
  by
  simp only [ProtectedStreamAt, StreamPhysicalAt, paidSource_exact, paidMappedWriter_exact,
    paidMappedReader_exact]

/-- The complete original statistical and physical comparison with the
    compact finite name premise and paid DP/IO substitutions. The remaining
    native (not yet compactly transported) RS implementation stays explicit. -/
theorem protected_three_tasks {u T : ℝ} (U : C200.Protected.Tape.Name u)
    (Temp : C200.Protected.Tape.Name T) (tp : 0 < T) {r : ℝ} (rp : 0 < r)
    (rc : r < integerCapacity (thermalSite u T)) :
    let k := logExtra (integerCapacity (thermalSite u T)) r
    ∃ A : ℕ,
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
                              ProtectedStreamAt U Temp tp k r c ri ro M prec num den A 1 D ∧
                                OperatingAt (k + 1) D u T ∧
                                  PrintedOriginBounds D u T ∧ PrintedCommandBounds D u T :=
  by
  simpa only [protected_at_equiv] using
    frozen_three_tasks (nativeName U) (nativeName Temp) tp rp rc

end C200.Physical.Patch.Array
