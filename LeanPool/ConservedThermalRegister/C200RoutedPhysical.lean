/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200DPRoutedNative
public import LeanPool.ConservedThermalRegister.C200SourcePhysical

/-! # Original CTMC on the same explicitly routed, data- and address-metered binary codec -/

@[expose] public section

namespace C200.Physical.Patch.Array
open Jump U3 C200.Coding C200.Coding.InnerScan C200.Coding.InnerBits C200.Coding.Resource
open C200.Coding.Resource.Binary C200.Entropy.Pulse Filter Finset Polynomial
open scoped NNReal ENNReal Topology
/-- The single fixed-rate physical transmitter/receiver and all its metered parts, with the
DP using original offset bits, address decoding and charged ROM, connected by wires to the
Gaussian integer rows emitted from the physical names.
-/
def RoutedPhysicalAt (fu fT : ℕ → ℤ) (u : ℝ) {T : ℝ} (tp : 0 < T) (k : ℕ) (target c : ℝ)
    (ri ro : ℚ) (M prec num den A E D : ℕ) : Prop :=
  let name := Parameter.Dyadic.box fu fT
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
          ∃ hw : 0 < w,
            (∀ msg : Fin q → Word w,
                ∀ y : Fin (k + 1) → List Bool,
                  (k + 2) * row.pay + post.cost + dp.2 + (Maps.wordLabels w).2 +
                        (Maps.mappedWrite (n := n) (b := b) hw post.table post.flags msg).2 +
                      (Maps.mappedRead (n := n) (m := q) (b := b) hw post.table post.flags z
                          y).2 ≤
                    (totalWirePolynomial k M prec A E num den +
                          routedNativePolynomial M prec k (k + 2)).eval
                      D) ∧
              let enc := fun msg : Fin q → Word w =>
                (Maps.mappedWrite (n := n) (b := b) hw post.table post.flags msg).1
              let dec := fun (y : Fin (k + 1) → G d) (j : Fin q) =>
                (Maps.mappedRead (n := n) (m := q) (b := b) hw post.table post.flags z
                      (readBits y)).1[j]
              ∀ (msg : Fin q → Word w) (m : ℕ) (hm : 0 < m) (hm' : m ≤ d) (η : ℝ) (hp : 0 < η)
                (h₁ : η ≤ 1),
                let P := fun x y => paperRead hm hm' u tp hp h₁ x y
                ∀ H : (Fin (d + 2) → ℤ) → (Fin (d + 2) → ℤ) → ℝ≥0∞,
                  (∀ x, ∑' a, H x a = 1) →
                    (∀ a, (∑' x, gibbsProduct u T x * H x a) = gibbsProduct u T a) →
                      holdReadTest (gibbsProduct u T) (firstRead H P (U3.addr (enc msg))) P k
                          (reject enc dec msg) ≤
                        (ee (-(D : ℝ)) + ee (-c * D)) +
                          2 * ((k : ℝ≥0∞) + 1) * ee (-1 * (d + 2 : ℕ))

private theorem meter_swap {a b x y e f g P Q : ℕ} (base : a + b + x + e + f + g ≤ P)
    (charge : y ≤ Q) : a + b + y + e + f + g ≤ P + Q := by omega

/-- Replace the arithmetic-only DP by actual dynamically addressed reads,
without changing any word, retained center, decoder, message, bound or clock. -/
theorem routedAt_of_source {fu fT : ℕ → ℤ} {u T : ℝ} {tp : 0 < T} {k M prec num den A E D : ℕ}
    {r c : ℝ} {ri ro : ℚ}
    (old : SourcePhysicalAt fu fT u tp k r c ri ro M prec num den A E D) :
    RoutedPhysicalAt fu fT u tp k r c ri ro M prec num den A E D :=
  by
  let name := Parameter.Dyadic.box fu fT
  let L := geom M D; let p := 2 * (prec * L)
  let boxes := fun _ : Fin (k + 2) => name p
  have routed := routedNative_poly M prec D (A * (p + 1) ^ E) boxes 0 Fin.succ
  dsimp only [RoutedPhysicalAt]
  rw [show (sourceRouted L p (A * (p + 1) ^ E) boxes 0 Fin.succ).1 = _ from routed.1]
  obtain ⟨idD, card, rate, digits, hw, budget, risk⟩ := old
  refine ⟨idD, card, rate, digits, hw, ?_, risk⟩
  intro msg y
  have b := budget msg y
  have c' :
    (sourceRouted L p (A * (p + 1) ^ E) boxes 0 Fin.succ).2 ≤
      (routedNativePolynomial M prec k (k + 2)).eval D :=
    routed.2
  rw [Polynomial.eval_add]
  exact meter_swap b c'

/-- The full word-for-word original code with its predecessor everywhere
implemented by Boolean address generation and data/presence ROM. Physical
error is maximal over messages, every stationary hold and the original real
signed clocks. Fixed numerical names are read at the stated precision;
their source-generation fee is separate. -/
theorem routed_physical_all_rates {fu fT : ℕ → ℤ} {u T : ℝ} (hu : Parameter.Dyadic.Names fu u)
    (ht : Parameter.Dyadic.Names fT T) (tp : 0 < T) {r : ℝ} (rp : 0 < r)
    (low : r < integerCapacity (thermalSite u T)) :
    ∃ A k : ℕ,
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
                              RoutedPhysicalAt fu fT u tp k r c ri ro M prec num den A 1 D :=
  by
  obtain ⟨A, k, ri, ro, ip, op, iu, ou, M, prec, num, den, mp, pp, dp, c, cp, ok⟩ :=
    source_physical_all_rates hu ht tp rp low
  exact
    ⟨A, k, ri, ro, ip, op, iu, ou, M, prec, num, den, mp, pp, dp, c, cp,
      ok.mono (fun _ a => routedAt_of_source a)⟩
end C200.Physical.Patch.Array
