/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200WireCost

/-! # One native physical code has small true error and a polynomial execution meter -/

@[expose] public section

namespace C200.Physical.Patch.Array
open Jump U3 C200.Coding C200.Coding.Resource C200.Coding.Resource.Binary
  C200.Coding.InnerBits
open C200.Coding.InnerScan C200.Entropy.Pulse Filter Finset
open scoped NNReal ENNReal Topology

/-- Domain conversion for a raw physical read. Each transmitted charge coordinate
is encoded in exactly D bits; this is not a cut on the underlying rotor state. -/
def readBits {k d : ℕ} (y : Fin (k + 1) → G d) : Fin (k + 1) → List Bool := fun i =>
  word d (y i).val

/-- Observable restored coefficient vector from the actual wire-level decoder. -/
def wireEstimator {k L w n b m : ℕ} (hw : 0 < w) (space : n ≤ 2 ^ w)
    (tab : Tables L k (2 ^ w)) (z : ℕ) (y : Fin (k + 1) → G (n * L + b)) : Fin m → Word w :=
  let out := (wireReadMsg (b := b) (m := m) hw space tab z (readBits y)).1
  fun i => out[i]

/-- Exact observer equality even outside the decoding ball, on the same
single noisy physical experiment as the original reliability theorem. -/
theorem estimator_same {k L w n b m : ℕ} (hw : 0 < w) (space : n ≤ 2 ^ w)
    (tab : Tables L k (2 ^ w)) (z : ℕ) :
    wireEstimator (b := b) (m := m) hw space tab z = decodeMsg hw space tab z :=
  by
  funext y i
  have e : (fun j => residue (n * L + b) (readBits y j)) = y := by
    funext j
    simp [readBits, residue, (word_spec (n * L + b) (y j).val (y j).val_lt).1]
  simpa only [wireEstimator, e] using
    (wireReadMsg_spec (b := b) (m := m) hw space tab z (readBits y)).1 i

/-- The gate-metered DP, encoder and receiver at the original full physical
experiment, for a positive rate below capacity. Independent inputs to the
run-cost test include arbitrary message and observed registers (no mean cost).
Thermal cell synthesis and the other preprocessing stages have separate meters. -/
def WiredAt (name : ℕ → Box) (u : ℝ) {T : ℝ} (tp : 0 < T) (k : ℕ) (target c : ℝ) (ri ro : ℚ)
    (M prec num den D : ℕ) : Prop :=
  let L := geom M D
  let n := D / L
  let b := D % L
  let d := n * L + b
  let w := scheduleFloor ri L
  let q := scheduleFloor ro n
  let z := (n - q) / 2
  let p := 2 * (prec * L)
  let names := fun _ : Fin (k + 2) => name
  let run :=
    bitInner L p (2 ^ w) names 0 Fin.succ num den d (weightAt L L) (weightAt L (L - 1))
  let tab := run.1
  d = D ∧
    Nat.card (Fin q → Word w) = 2 ^ (w * q) ∧
      target * D ≤ (w : ℝ) * q ∧
        ∃ hw : 0 < w,
          ∃ space : n ≤ 2 ^ w,
            ∃ room : 2 ^ w ≤ tab.kept.card,
              (∀ msg : Fin q → Word w,
                  ∀ y : Fin (k + 1) → List Bool,
                    run.2 + (wireWrite (b := b) hw space tab room msg).2 +
                        (wireReadMsg (m := q) (b := b) hw space tab z y).2 ≤
                      (dpPolynomial M prec k (k + 2) + codecPolynomial M k).eval D) ∧
                let enc := fun msg : Fin q → Word w =>
                  (wireWrite (b := b) hw space tab room msg).1
                let dec := wireEstimator (b := b) (m := q) hw space tab z
                ∀ (msg : Fin q → Word w) (m : ℕ) (hm : 0 < m) (hm' : m ≤ d) (η : ℝ)
                  (hp : 0 < η) (h₁ : η ≤ 1),
                  let P := fun x y => paperRead hm hm' u tp hp h₁ x y
                  ∀ H : (Fin (d + 2) → ℤ) → (Fin (d + 2) → ℤ) → ℝ≥0∞,
                    (∀ x, ∑' z, H x z = 1) →
                      (∀ z, (∑' x, gibbsProduct u T x * H x z) = gibbsProduct u T z) →
                        holdReadTest (gibbsProduct u T) (firstRead H P (U3.addr (enc msg))) P
                            k (reject enc dec msg) ≤
                          (ee (-(D : ℝ)) + ee (-c * D)) +
                            2 * ((k : ℝ≥0∞) + 1) * ee (-1 * (d + 2 : ℕ))

/-- Upgrade the already chosen original code without changing its report count, geometry,
rate, numerical constants, or physical law. Independent of the method used to select K. -/
theorem wired_at_same_count (name : ℕ → Box) (u : ℝ) {T : ℝ} (tp : 0 < T)
    (valid : ∀ p, (name p).Valid u T ((1 / 2 : ℚ) ^ p)) {target c : ℝ} {k M prec num den : ℕ}
    {ri ro : ℚ} (hip : 0 < ri) (hop : 0 < ro) (hi' : ri < 1) (ho' : ro < 1) (mp : 0 < M)
    (pp : 0 < prec)
    (works :
      ∀ᶠ D : ℕ in atTop, CachedPhysicalAt name u tp k target c ri ro M prec num den D) :
    ∀ᶠ D : ℕ in atTop, WiredAt name u tp k target c ri ro M prec num den D :=
  by
  let names := fun _ : Fin (k + 2) => name
  filter_upwards [works,
    memo_eventual names (fun _ => u) (fun _ => T) (fun _ => tp) (fun _ => valid) mp pp] with D
    ok ready
  let L := geom M D
  let n := D / L
  let b := D % L
  let d := n * L + b
  let w := scheduleFloor ri L
  let q := scheduleFloor ro n
  let z := (n - q) / 2
  let p := 2 * (prec * L)
  let wires :=
    bitInner L p (2 ^ w) names 0 Fin.succ num den d (weightAt L L) (weightAt L (L - 1))
  let tab := wires.1
  let frozen :=
    (memoMachine L k (2 ^ w) names p 0 Fin.succ num den d (weightAt L L)
        (weightAt L (L - 1))).1
  have eq : tab = frozen :=
    bitInner_same p (2 ^ w) names (fun _ => u) (fun _ => T) (fun _ => valid p)
      (fun j => (ready j).1) (fun j => (ready j).2) 0 Fin.succ num den d _ _
  obtain ⟨eqD, card, rate, _, hw, space, room, original⟩ := ok
  change d = D at eqD
  change 2 ^ w ≤ frozen.kept.card at room
  have rr : 2 ^ w ≤ tab.kept.card := eq ▸ room
  have span {r : ℚ} (pos : 0 < r) (small : r < 1) (t : ℕ) : scheduleFloor r t ≤ t :=
    by
    rw [scheduleFloor_eq pos.le]
    calc
      _ ≤ ⌊(1 : ℝ) * t⌋₊ :=
        Nat.floor_mono
          (mul_le_mul_of_nonneg_right (by exact_mod_cast small.le) (Nat.cast_nonneg t))
      _ = t := by simp
  have nD : n ≤ D := Nat.div_le_self ..
  have qD : q ≤ D := (span hop ho' n).trans nD
  have zD : z ≤ D := (Nat.div_le_self ..).trans ((Nat.sub_le ..).trans nD)
  have len : tab.carry.length ≤ (nativeAlphabet L k).size :=
    eq ▸ memo_carries names _ Fin.succ num den d (weightAt L L) (weightAt L (L - 1))
  have dp : wires.2 ≤ (dpPolynomial M prec k (k + 2)).eval D := by
    dsimp only [wires]
    rw [eqD];
    apply
      bitInner_poly D M prec (2 ^ w) names (fun _ => u) (fun _ => T) (fun _ => valid p)
        (fun j => (ready j).1) (fun j => (ready j).2)
  refine ⟨eqD, card, rate, hw, space, rr, ?_, ?_⟩
  · intro msg y
    have co := codec_poly hw (span hip hi' L) eqD nD qD z zD space tab rr len msg y
    rw [Polynomial.eval_add, Nat.add_assoc]; exact Nat.add_le_add dp co
  · have en :
      (fun msg : Fin q → Word w => (wireWrite (b := b) hw space tab rr msg).1) =
        encodeMsg hw space tab rr :=
      funext fun msg => (wireWrite_spec hw space tab rr msg).1
    rw [en, estimator_same]
    have e1 : encodeMsg (b := b) (m := q) hw space tab rr = encodeMsg hw space frozen room :=
      by congr 1
    have e2 : decodeMsg (b := b) (m := q) hw space tab z = decodeMsg hw space frozen z := by
      rw [eq]
    rw [e1, e2]; exact original

/-- At every positive R<C, the *same* explicit original-register writer
and receiver attain exponentially small maximal message error and polynomial
counted cost for joint DP and both message IO operations. No per-depth choice
of a code, decoding ball, truncation, Gaussian source, or channel is assumed. -/
theorem wired_physical_all_rates (name : ℕ → Box) (u : ℝ) {T : ℝ} (tp : 0 < T)
    (valid : ∀ p, (name p).Valid u T ((1 / 2 : ℚ) ^ p)) {target : ℝ} (rp : 0 < target)
    (low : target < integerCapacity (thermalSite u T)) :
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
                              WiredAt name u tp k target c ri ro M prec num den D :=
  by
  obtain ⟨k, ri, ro, hip, hop, hi', ho', M, prec, num, den, mp, pp, db, c, cp, works⟩ :=
    cached_physical_all_rates name u tp valid rp low
  refine ⟨k, ri, ro, hip, hop, hi', ho', M, prec, num, den, mp, pp, db, c, cp, ?_⟩
  exact wired_at_same_count name u tp valid hip hop hi' ho' mp pp works

end C200.Physical.Patch.Array
