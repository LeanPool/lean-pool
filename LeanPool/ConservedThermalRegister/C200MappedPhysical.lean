/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ColdFeePolynomial
public import LeanPool.ConservedThermalRegister.C200PhysicalPost

/-! # One physical native register code with original-depth synthesis and message arithmetic
The Gaussian box, genuine postprocessor flags, measured writer and receiver are composed on
the same chosen geometry and same packet law. -/

@[expose] public section

namespace C200.Physical.Patch.Array
open Jump U3 C200.Coding C200.Coding.InnerScan C200.Coding.InnerBits C200.Coding.Resource
open C200.Coding.Resource.Binary C200.Entropy.Pulse Filter Finset Polynomial
open scoped NNReal ENNReal Topology
/-- Original-depth polynomial for cold cell construction, convolution, greedy/expurgation,
finite symbol/center lookups, underlying field solve and both original physical register endpoints.
-/
noncomputable def totalWirePolynomial (k M prec A E num den : ℕ) : Polynomial ℕ :=
  Parameter.coldPolynomial k M prec A E + postPolynomial M prec k (k + 2) num den +
      (dpPolynomial M prec k (k + 2) + codecPolynomial M k) +
    Maps.mapPolynomial M
/--
Evaluated at a specimen size, all branches here use the actual measured native postprocessor
and its retained bits instead of any separately supplied codebook, field symbol map or guesses.
-/
def MappedPhysicalAt (name : ℕ → Box) (u : ℝ) {T : ℝ} (tp : 0 < T) (k : ℕ) (target c : ℝ)
    (ri ro : ℚ) (M prec num den A E D : ℕ) : Prop :=
  let L := geom M D;
  let n := D / L;
  let b := D % L;
  let d := n * L + b;
  let w := scheduleFloor ri L
  let q := scheduleFloor ro n;
  let z := (n - q) / 2;
  let p := 2 * (prec * L)
  let names := fun _ : Fin (k + 2) => name
  let dp := nativeBitDP L p names 0 Fin.succ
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
                    (totalWirePolynomial k M prec A E num den).eval D) ∧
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
/--
Join only equal code witnesses; in particular the cost is worst case in message and readout,
and the physical law is the frozen countably-infinite signed register with stationary holds.
-/
theorem mappedAt_of_same {name : ℕ → Box} {u T : ℝ} {tp : 0 < T} {k M prec num den A E D : ℕ}
    {r c : ℝ} {ri ro : ℚ} (ri₀ : 0 < ri) (ri₁ : ri < 1)
    (base : WiredAt name u tp k r c ri ro M prec num den D)
    (postok : WiredPostAt name k ri M prec num den D)
    (cold : ParameterReady name k M prec A E D) :
    MappedPhysicalAt name u tp k r c ri ro M prec num den A E D :=
  by
  let L := geom M D; let n := D / L; let b := D % L; let d := n * L + b;
  let w := scheduleFloor ri L
  let q := scheduleFloor ro n; let z := (n - q) / 2; let p := 2 * (prec * L)
  let names := fun _ : Fin (k + 2) => name
  let dp := nativeBitDP L p names 0 Fin.succ
  let core :=
    bitInner L p (2 ^ w) names 0 Fin.succ num den d (weightAt L L) (weightAt L (L - 1))
  let tab := core.1
  let post := nativePost L p w names 0 Fin.succ num den d (weightAt L L) (weightAt L (L - 1))
  let row := rowCircuit (Parameter.boxCells (name p) p (A * (p + 1) ^ E))
  obtain ⟨idD, card, rate, hw, space, room, budget, err⟩ := base
  obtain ⟨eq, flags, cost⟩ := postok
  change post.table = tab at eq
  change ∀ i : Fin (2 * 2 ^ w), post.flags[i] = decide (i ∈ tab.kept) at flags
  change post.cost ≤ (postPolynomial M prec k (k + 2) num den).eval D at cost
  obtain ⟨digits, _, fee⟩ := cold
  have fc : (k + 2) * row.pay ≤ (Parameter.coldPolynomial k M prec A E).eval D := by
    rw [Parameter.coldPolynomial_eval]; exact fee
  have width : w ≤ L := by
    change scheduleFloor ri L ≤ L; rw [scheduleFloor_eq ri₀.le]
    exact
      (Nat.floor_mono
            (show (ri : ℝ) * L ≤ L from
              (mul_le_mul_of_nonneg_right (by exact_mod_cast ri₁.le : (ri : ℝ) ≤ 1)
                    (Nat.cast_nonneg L)).trans_eq
                (one_mul _))).trans_eq
        (Nat.floor_natCast _)
  refine ⟨idD, card, rate, digits, hw, ?_, ?_⟩
  · intro msg y
    have old := budget msg y
    change
      dp.2 + (wireWrite (b := b) hw space tab room msg).2 +
          (wireReadMsg (m := q) (b := b) hw space tab z y).2 ≤
        _ at old
    have maps :=
      Maps.codec_maps_polynomial (b := b) M rfl width (Nat.div_le_self ..) hw space tab room
        post.flags flags msg z y
    change
      (k + 2) * row.pay + post.cost + dp.2 + (Maps.wordLabels w).2 +
            (Maps.mappedWrite (n := n) (b := b) hw post.table post.flags msg).2 +
          (Maps.mappedRead (n := n) (m := q) (b := b) hw post.table post.flags z y).2 ≤
        _
    rw [eq]; simp only [totalWirePolynomial, Polynomial.eval_add];
    simp only [Polynomial.eval_add] at old; omega
  · have en :
      (fun msg : Fin q → Word w =>
          (Maps.mappedWrite (n := n) (b := b) hw post.table post.flags msg).1) =
        (fun msg => (wireWrite (b := b) hw space tab room msg).1) :=
      by
      rw [eq]; funext msg
      exact (Maps.mappedWrite_ok hw space tab room post.flags flags msg).1
    have de :
      (fun (y : Fin (k + 1) → G d) (j : Fin q) =>
          (Maps.mappedRead (n := n) (m := q) (b := b) hw post.table post.flags z
                (readBits y)).1[j]) =
        wireEstimator (b := b) (m := q) hw space tab z :=
      by
      rw [eq]; funext y j
      exact
        congrArg (fun v : Vector (Word w) q => v[j])
          (Maps.mappedRead_ok hw space tab post.flags flags z _).1
    intro enc dec msg m hm hm' η hp h₁ P0 H st hs
    let W := fun msg : Fin q → Word w => (wireWrite (b := b) hw space tab room msg).1
    let Y := wireEstimator (b := b) (m := q) hw space tab z
    let W' := fun msg : Fin q → Word w =>
      (Maps.mappedWrite (n := n) (b := b) hw post.table post.flags msg).1
    let Y' := fun (y : Fin (k + 1) → G d) (j : Fin q) =>
      (Maps.mappedRead (n := n) (m := q) (b := b) hw post.table post.flags z
            (readBits y)).1[j]
    let P := fun x y => paperRead hm hm' u tp hp h₁ x y
    change
      holdReadTest (gibbsProduct u T) (firstRead H P (U3.addr (W' msg))) P k
          (reject W' Y' msg) ≤
        _
    rw [show W' = W from en, show Y' = Y from de]
    exact err msg m hm hm' η hp h₁ H st hs
/-- Every fixed positive rate below storage capacity has one and the same fully specified
physical code with polynomial metered synthesis/read/write and exponential maximal error.
Fixed-parameter name emission is the only external numerical name here. -/
theorem mapped_physical_all_rates (name : ℕ → Box) (u : ℝ) {T : ℝ} (tp : 0 < T)
    (valid : ∀ p, (name p).Valid u T ((1 / 2 : ℚ) ^ p)) (A E : ℕ)
    (names : ∀ p, (name p).Fits (A * (p + 1) ^ E)) {r : ℝ} (rp : 0 < r)
    (low : r < integerCapacity (thermalSite u T)) :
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
                              MappedPhysicalAt name u tp k r c ri ro M prec num den A E D :=
  by
  obtain ⟨k, ri, ro, hip, hop, hi', ho', M, prec, num, den, mp, pp, dp, c, cp, works⟩ :=
    wired_with_native_parameter name u tp valid A E names rp low
  refine ⟨k, ri, ro, hip, hop, hi', ho', M, prec, num, den, mp, pp, dp, c, cp, ?_⟩
  filter_upwards [works, wiredPost_ready name u tp valid k hip hi' mp pp num den] with D a b
  exact mappedAt_of_same hip hi' a.1 b a.2
end C200.Physical.Patch.Array
