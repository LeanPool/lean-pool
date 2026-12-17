/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200StreamObserver
public import LeanPool.ConservedThermalRegister.C200LogReportCode

/-! # Physical sparse code on the *observed* signed counter and true closed-hold clock -/

@[expose] public section

noncomputable section
namespace C200.Physical.Patch.Array
open U3 C200.Coding C200.Coding.InnerScan C200.Coding.InnerBits C200.Coding.Resource
open C200.Coding.Resource.Binary C200.Entropy.Pulse Jump Filter Finset Polynomial
open scoped NNReal ENNReal Topology
/-- Bounds for the finite numerical constructor and the very same code decoded
from K signed accumulated currents, not knowledge of the start or endpoint state.
The code sees only the actual cyclic exports, each exactly D physical register bits. -/
def StreamPhysicalAt {u T : ℝ} (U : Parameter.Dyadic.PolyName u)
    (Temp : Parameter.Dyadic.PolyName T) (tp : 0 < T) (k : ℕ) (target c : ℝ) (ri ro : ℚ)
    (M prec num den A E D : ℕ) : Prop :=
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
  let dp := sourceRouted L p (A * (p + 1) ^ E) (fun j => names j p) 0 Fin.succ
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
                              (Maps.mappedWrite (n := n) (b := b) hw post.table post.flags
                                  msg).2 +
                            (Maps.mappedRead (n := n) (m := q) (b := b) hw post.table
                                post.flags z y).2 +
                          (Parameter.Dyadic.frame U p).fee +
                        (Parameter.Dyadic.frame Temp p).fee ≤
                      (totalWirePolynomial k M prec A E num den +
                              routedNativePolynomial M prec k (k + 2) +
                            fixedNamePoly U Temp M prec).eval
                        D) ∧
                let enc := fun msg : Fin q → Word w =>
                  (Maps.mappedWrite (n := n) (b := b) hw post.table post.flags msg).1
                let dec := fun (y : Fin (k + 1) → G d) (j : Fin q) =>
                  (Maps.mappedRead (n := n) (m := q) (b := b) hw post.table post.flags z
                        (readBits y)).1[j]
                ∀ (msg : Fin q → Word w) (m : ℕ) (hm : 0 < m) (hm' : m ≤ d) (η : ℝ)
                  (hp : 0 < η) (h₁ : η ≤ 1),
                  let P := fun x y => paperRead hm hm' u tp hp h₁ x y
                  ∀ t : ℝ≥0,
                    streamExperiment u T t P (k + 1) (enc msg)
                        (fun os => if dec os ≠ msg then 1 else 0) ≤
                      (ee (-(D : ℝ)) + ee (-c * D)) +
                        2 * ((k : ℝ≥0∞) + 1) * ee (-1 * (d + 2 : ℕ))

/-- Exchange endpoint bookkeeping for the original monitored-counter test *without*
a statistical degradation and for each particular implemented message. -/
theorem stream_of_funded {u T : ℝ} (U : Parameter.Dyadic.PolyName u)
    (Temp : Parameter.Dyadic.PolyName T) (tp : 0 < T) {k M prec num den A E D : ℕ} {r c : ℝ}
    {ri ro : ℚ} (old : FundedPhysicalAt U Temp tp k r c ri ro M prec num den A E D) :
    StreamPhysicalAt U Temp tp k r c ri ro M prec num den A E D :=
  by
  obtain ⟨idD, card, rate, digits, pins, hw, budget, risk⟩ := old
  refine ⟨idD, card, rate, digits, pins, hw, budget, ?_⟩
  intro enc dec msg m hm hd η hp h₁ P t
  rw [streamExperiment_eq]
  obtain ⟨hn, sta⟩ := oldHold_stationary (d := D / geom M D * geom M D + D % geom M D) u tp t
  exact risk msg m hm hd η hp h₁ (fun x y => oldHold u T t x y) hn sta

/-- For each subcapacity rate, the exhibited logarithmic-in-inverse-gap report
count codes actual hidden-hold current streams. The same count is used in the
physical time, attempted contact count, output bits and message risk; exact fair
origin has its separate ideal task and logarithmic-in-depth necessary count. -/
theorem observed_log_operational {u T : ℝ} (U : Parameter.Dyadic.PolyName u)
    (Temp : Parameter.Dyadic.PolyName T) (tp : 0 < T) {r : ℝ} (rp : 0 < r)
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
                              StreamPhysicalAt U Temp tp k r c ri ro M prec num den A 1 D ∧
                                OperatingAt (k + 1) D u T :=
  by
  intro k
  obtain ⟨A, ri, ro, ip, op, iu, ou, M, prec, num, den, mp, pp, db, c, cp, ok⟩ :=
    funded_log_reports U Temp tp rp rc
  refine ⟨A, ri, ro, ip, op, iu, ou, M, prec, num, den, mp, pp, db, c, cp, ?_⟩
  filter_upwards [ok, eventually_gt_atTop 0] with D code hd
  exact ⟨stream_of_funded U Temp tp code, operatingAt_of_positive _ _ hd u tp (rp.trans rc)⟩
end C200.Physical.Patch.Array
