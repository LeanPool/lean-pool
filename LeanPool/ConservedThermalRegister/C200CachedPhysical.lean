/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ColdConcrete

/-! # Cached original experiment, payload cardinality and actual native table budget -/

@[expose] public section

namespace C200.Physical.Patch.Array
open Jump U3 C200.Coding C200.Coding.Resource C200.Coding.Resource.Binary
  C200.Coding.InnerScan
open C200.Entropy.Pulse Filter Finset
open scoped NNReal ENNReal Topology
noncomputable section

/-- Original P6 coded experiment, now using only integer division for its
geometry and reusing each cold row once. Its inner-table count and bit-exact
payload cardinality refer to precisely the code tested below. -/
def CachedPhysicalWith (name : ℕ → Box) (u : ℝ) {T : ℝ} (tp : 0 < T) (k : ℕ) (target c : ℝ)
    (M prec num den D w q : ℕ) : Prop :=
  let L := geom M D
  let n := D / L
  let b := D % L
  let d := n * L + b
  let z := (n - q) / 2
  let p := 2 * (prec * L)
  let run :=
    memoMachine L k (2 ^ w) (fun _ : Fin (k + 2) => name) p 0 Fin.succ num den d
      (weightAt L L) (weightAt L (L - 1))
  let tab := run.1
  d = D ∧
    Nat.card (Fin q → Word w) = 2 ^ (w * q) ∧
      target * D ≤ (w : ℝ) * q ∧
        run.2.total ≤ nativeBudget M D k (k + 2) num (2 * p + 1) ∧
          ∃ hw : 0 < w,
            ∃ space : n ≤ 2 ^ w,
              ∃ room : 2 ^ w ≤ tab.kept.card,
                let enc := encodeMsg (b := b) (m := q) hw space tab room
                let dec := decodeMsg (b := b) (m := q) hw space tab z
                ∀ (msg : Fin q → Word w) (m : ℕ) (hm : 0 < m) (hm' : m ≤ d) (η : ℝ)
                  (hp : 0 < η) (h₁ : η ≤ 1),
                  let P := fun x y => paperRead hm hm' u tp hp h₁ x y
                  ∀ H : (Fin (d + 2) → ℤ) → (Fin (d + 2) → ℤ) → ℝ≥0∞,
                    (∀ x, ∑' z, H x z = 1) →
                      (∀ z, (∑' x, gibbsProduct u T x * H x z) = gibbsProduct u T z) →
                        holdReadTest (gibbsProduct u T) (firstRead H P (addr (enc msg))) P k
                            (reject enc dec msg) ≤
                          (ee (-(D : ℝ)) + ee (-c * D)) +
                            2 * ((k : ℝ≥0∞) + 1) * ee (-1 * (d + 2 : ℕ))

/-- Choose concrete field and message lengths using only binary integer operations. -/
def CachedPhysicalAt (name : ℕ → Box) (u : ℝ) {T : ℝ} (tp : 0 < T) (k : ℕ) (target c : ℝ)
    (ri ro : ℚ) (M prec num den D : ℕ) : Prop :=
  CachedPhysicalWith name u tp k target c M prec num den D (scheduleFloor ri (geom M D))
    (scheduleFloor ro (D / geom M D))

/-- Upgrade the already chosen original code without changing its report count, geometry,
rate, numerical constants, or physical law. Independent of the method used to select K. -/
theorem cached_at_same_count (name : ℕ → Box) (u : ℝ) {T : ℝ} (tp : 0 < T)
    (valid : ∀ p, (name p).Valid u T ((1 / 2 : ℚ) ^ p)) {target c : ℝ} {k M prec num den : ℕ}
    {ri ro : ℚ} (hi : 0 < ri) (ho : 0 < ro) (hi' : ri < 1) (mp : 0 < M) (pp : 0 < prec)
    (works : ∀ᶠ D : ℕ in atTop, ColdPhysicalAt name u tp k target ri ro c M prec num den D) :
    ∀ᶠ D : ℕ in atTop, CachedPhysicalAt name u tp k target c ri ro M prec num den D :=
  by
  let names := fun _ : Fin (k + 2) => name
  filter_upwards [works,
    memo_eventual names (fun _ => u) (fun _ => T) (fun _ => tp) (fun _ => valid) mp pp] with D
    ok ready
  let L := geom M D
  let n := D / L
  let b := D % L
  let d := n * L + b
  let w := ⌊(ri : ℝ) * L⌋₊
  let p := 2 * (prec * L)
  have hw : w ≤ L := by
    calc
      _ ≤ ⌊(1 : ℝ) * L⌋₊ :=
        Nat.floor_mono
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hi'.le) (Nat.cast_nonneg L))
      _ = L := by simp
  have eqD : d = D := by dsimp [d, n, b]; rw [Nat.mul_comm]; exact Nat.div_add_mod ..
  have eq :=
    memo_same names (fun j => (ready j).1) (fun j => (ready j).2) 0 Fin.succ num den d
      (weightAt L L) (weightAt L (L - 1)) (m := 2 ^ w)
  have cost :=
    native_counts_depth M D num den (2 * p + 1) w hw
      (by simp [Sites, Nat.mul_comm] : Fintype.card (Sites p) ≤ 2 * p + 1) (memoTicks names p)
      C200.Coding.Resource.site (0 : Fin (k + 2)) Fin.succ (weightAt L L) (weightAt L (L - 1))
  have cost' :
    (memoMachine L k (2 ^ w) names p 0 Fin.succ num den d (weightAt L L)
            (weightAt L (L - 1))).2.total ≤
      nativeBudget M D k (k + 2) num (2 * p + 1) :=
    by unfold memoMachine; rw [eqD]; exact cost
  rw [eq] at cost'
  unfold CachedPhysicalAt
  rw [scheduleFloor_eq hi.le, scheduleFloor_eq ho.le]
  unfold CachedPhysicalWith
  change
    d = D ∧
      _ ∧
        target * D ≤ (w : ℝ) * _ ∧
          (memoMachine L k (2 ^ w) names p 0 Fin.succ num den d (weightAt L L)
                    (weightAt L (L - 1))).2.total ≤
              _ ∧
            _
  rw [eq]
  obtain ⟨_, rate, rest⟩ := ok
  exact ⟨eqD, payload_card .., rate, cost', rest⟩

/-- At every sufficiently large original depth the executable cold preprocessing
loops make the actual code with the original hold/read error guarantee. No bit
oracle for reading the fractional part of an arbitrary real rate is needed. -/
theorem cached_physical_all_rates (name : ℕ → Box) (u : ℝ) {T : ℝ} (tp : 0 < T)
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
                              CachedPhysicalAt name u tp k target c ri ro M prec num den D :=
  by
  obtain ⟨k, ri, ro, hi, ho, hi', ho', M, prec, num, den, mp, pp, db, c, cp, works⟩ :=
    cold_physical_all_rates name u tp valid rp low
  refine ⟨k, ri, ro, hi, ho, hi', ho', M, prec, num, den, mp, pp, db, c, cp, ?_⟩
  exact cached_at_same_count name u tp valid hi ho hi' mp pp works

end
end C200.Physical.Patch.Array
