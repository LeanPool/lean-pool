/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import Mathlib.Data.Nat.Bitwise
public import LeanPool.Collatz.CoeffStop
public import LeanPool.Collatz.PackedOrbit

/-!
# Soundness of packed Collatz trajectories
-/

public section

namespace Collatz.Packed

/-- Encode the first `count` values in adjacent 64-bit fields, least index first. -/
def pack : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | count + 1, values => values 0 + laneBase * pack count (fun i => values (i + 1))

private theorem pack_congr {count : ℕ} {f g : ℕ → ℕ} (h : ∀ i < count, f i = g i) :
    pack count f = pack count g := by
  induction count generalizing f g with
  | zero => rfl
  | succ count ih =>
    simp only [pack]
    rw [h 0 (by omega), ih (fun i hi => h (i + 1) (by omega))]

private theorem pack_add (count : ℕ) (f g : ℕ → ℕ) :
    pack count (fun i => f i + g i) = pack count f + pack count g := by
  induction count generalizing f g with
  | zero => simp [pack]
  | succ count ih =>
    simp only [pack, ih]
    ring

private theorem pack_mul (count scale : ℕ) (f : ℕ → ℕ) :
    pack count (fun i => scale * f i) = scale * pack count f := by
  induction count generalizing f with
  | zero => simp [pack]
  | succ count ih =>
    simp only [pack, ih]
    ring

private theorem pack_eq_zero {count : ℕ} {f : ℕ → ℕ} (h : pack count f = 0) :
    ∀ i < count, f i = 0 := by
  induction count generalizing f with
  | zero => omega
  | succ count ih =>
    have hsum : f 0 + laneBase * pack count (fun i => f (i + 1)) = 0 := h
    have hzero : f 0 = 0 := by omega
    have hmul : laneBase * pack count (fun i => f (i + 1)) = 0 := by omega
    have htail : pack count (fun i => f (i + 1)) = 0 :=
      (mul_eq_zero.mp hmul).resolve_left (by norm_num [laneBase])
    intro i hi
    cases i with
    | zero => exact hzero
    | succ i => exact ih htail i (by omega)

private theorem join_and {width a b highA highB : ℕ} (ha : a < 2 ^ width) (hb : b < 2 ^ width) :
    (a + 2 ^ width * highA) &&& (b + 2 ^ width * highB) =
      (a &&& b) + 2 ^ width * (highA &&& highB) := by
  have hpos : 0 < 2 ^ width := by positivity
  have mod_lane (x y : ℕ) (hx : x < 2 ^ width) : (x + 2 ^ width * y) % 2 ^ width = x := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  have shift_lane (x y : ℕ) (hx : x < 2 ^ width) : (x + 2 ^ width * y) >>> width = y := by
    rw [Nat.shiftRight_eq_div_pow, Nat.add_comm, Nat.mul_add_div hpos,
      Nat.div_eq_of_lt hx, add_zero]
  let joined := (a + 2 ^ width * highA) &&& (b + 2 ^ width * highB)
  have hlow : joined % 2 ^ width = a &&& b := by
    change ((a + 2 ^ width * highA) &&& (b + 2 ^ width * highB)) % 2 ^ width = a &&& b
    rw [Nat.and_mod_two_pow, mod_lane a _ ha, mod_lane b _ hb]
  have hhigh : joined / 2 ^ width = highA &&& highB := by
    change ((a + 2 ^ width * highA) &&& (b + 2 ^ width * highB)) / 2 ^ width = highA &&& highB
    rw [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib,
      shift_lane a _ ha, shift_lane b _ hb]
  change joined = (a &&& b) + 2 ^ width * (highA &&& highB)
  rw [← hlow, ← hhigh, Nat.add_comm]
  exact (Nat.div_add_mod _ _).symm

private theorem pack_and {count : ℕ} {f g : ℕ → ℕ} (hf : ∀ i < count, f i < laneBase)
    (hg : ∀ i < count, g i < laneBase) :
    pack count f &&& pack count g = pack count (fun i => f i &&& g i) := by
  induction count generalizing f g with
  | zero => simp [pack]
  | succ count ih =>
    simp only [pack, laneBase]
    rw [join_and (width := 64) (hf 0 (by omega)) (hg 0 (by omega))]
    rw [ih (fun i hi => hf (i+1) (by omega)) (fun i hi => hg (i+1) (by omega))]

private theorem bits_lt_of_mask_zero {width keep value : ℕ} (hw : keep ≤ width)
    (hv : value < 2 ^ width) (h : value &&& (2 ^ width - 2 ^ keep) = 0) :
    value < 2 ^ keep := by
  have mask : 2 ^ width - 2 ^ keep = (2 ^ keep) * (2 ^ (width - keep) - 1) := by
    rw [Nat.mul_sub, Nat.mul_one, ← pow_add, Nat.add_sub_of_le hw]
  have shiftPow : (2 ^ keep * (2 ^ (width - keep) - 1)) >>> keep =
      2 ^ (width - keep) - 1 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (by positivity)]
  have hfloor : value / 2 ^ keep < 2 ^ (width - keep) := by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).2
    rwa [← pow_add, Nat.sub_add_cancel hw]
  have hshift := congrArg (fun v : ℕ => v >>> keep) h
  simp only [Nat.shiftRight_and_distrib, Nat.zero_shiftRight, mask, shiftPow] at hshift
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt hfloor] at hshift
  exact (Nat.div_eq_zero_iff.1 hshift).resolve_left (by positivity)

private theorem repunit_eq : laneRepunit = pack 434 (fun _ => 1) := by decide +kernel

private theorem indices_eq : laneIndices = pack 434 id := by decide +kernel

private theorem scaledRepunit (amount : Nat) :
    laneRepunit * amount = pack 434 (fun _ => amount) := by
  rw [repunit_eq, Nat.mul_comm, ← pack_mul]
  simp only [Nat.mul_one]

/-- The packed values of an affine function on the quotient range. -/
theorem packedLinear (a b : Nat) :
    a * laneIndices + b * laneRepunit = pack 434 (fun i => a * i + b) := by
  rw [indices_eq, repunit_eq, ← pack_mul, ← pack_mul, ← pack_add]
  simp only [id_eq, Nat.mul_one]

private theorem safe_spec {f : Nat → Nat} (hbound : ∀ i < 434, f i < laneBase)
    (h : safe (pack 434 f) = true) :
    ∀ i < 434, f i < 2 ^ 62 := by
  rw [safe, beq_iff_eq, scaledRepunit,
    pack_and hbound (by intro; norm_num [laneBase])] at h
  intro i hi
  exact bits_lt_of_mask_zero (by decide) (hbound i hi) (pack_eq_zero h i hi)

private theorem vectorStep_spec {f : ℕ → ℕ} (hbound : ∀ i < 434, f i < laneBase) :
    vectorStep (pack 434 f) = pack 434 (fun i => kstepT (f i)) := by
  let parity : ℕ → ℕ := fun i => f i % 2
  have hparity : (pack 434 f &&& laneRepunit) = pack 434 parity := by
    rw [repunit_eq, pack_and hbound (by intro; norm_num [laneBase])]
    apply pack_congr
    intro i _
    exact Nat.and_two_pow_sub_one_eq_mod (f i) 1
  have hmask : pack 434 parity * (laneBase - 1) =
      pack 434 (fun i => (laneBase - 1) * parity i) := by
    rw [Nat.mul_comm, pack_mul]
  have hmod : ∀ i < 434, (laneBase - 1) * parity i < laneBase := by
    intro i _
    rcases Nat.mod_two_eq_zero_or_one (f i) with h | h <;>
      simp [parity, h] <;> norm_num [laneBase]
  rw [vectorStep, hparity]
  dsimp only
  rw [hmask, pack_and hbound hmod, ← pack_mul, ← pack_add, ← pack_add]
  have hsum : pack 434 (fun i => f i +
      2 * (f i &&& (laneBase - 1) * parity i) + parity i) =
      pack 434 (fun i => 2 * kstepT (f i)) := by
    apply pack_congr
    intro i hi
    rcases Nat.mod_two_eq_zero_or_one (f i) with h | h
    · simp only [parity, h, mul_zero, Nat.and_zero, add_zero, kstepT_of_even h]
      omega
    · simp only [parity, h, mul_one, kstepT_of_odd h]
      rw [show laneBase - 1 = 2 ^ 64 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt (show f i < 2 ^ 64 from hbound i hi)]
      omega
  rw [hsum, pack_mul, Nat.shiftRight_eq_div_pow, pow_one,
    Nat.mul_div_cancel_left _ (by decide)]

private theorem allDescend_spec {f g : ℕ → ℕ}
    (hf : ∀ i < 434, f i < 2 ^ 62) (hg : ∀ i < 434, g i < 2 ^ 62)
    (h : allDescend (pack 434 g) (pack 434 f) = true) :
    ∀ i < 434, f i < g i := by
  let diff : ℕ → ℕ := fun i => f i + 2 ^ 63 - g i
  have heq : pack 434 diff + pack 434 g = pack 434 (fun i => f i + 2 ^ 63) := by
    rw [← pack_add]
    apply pack_congr
    intro i hi
    have bound := hg i hi
    dsimp only [diff]
    omega
  have hn : pack 434 f + laneRepunit * 2 ^ 63 - pack 434 g = pack 434 diff := by
    rw [scaledRepunit, ← pack_add, ← heq, Nat.add_sub_cancel]
  have hdiff : ∀ i < 434, diff i < laneBase := by
    intro i hi
    have bound := hf i hi
    dsimp only [diff, laneBase]
    omega
  rw [allDescend, beq_iff_eq, hn, scaledRepunit,
    pack_and hdiff (by intro; norm_num [laneBase])] at h
  intro i hi
  have hmasked : diff i < 2 ^ 63 := by
    have hv := pack_eq_zero h i hi
    exact bits_lt_of_mask_zero (width := 64) (keep := 63)
      (by decide) (hdiff _ hi) hv
  dsimp only [diff] at hmasked
  omega

/-- An accelerated step increases its input by a factor of at most two. -/
theorem step_le (n : ℕ) : kstepT n ≤ 2 * n := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [kstepT_of_even h]; omega
  · rw [kstepT_of_odd h]; omega

/-- A successful replay supplies a common descent time for every packed trajectory. -/
theorem vectorCheck_sound {g : ℕ → ℕ} (hg : ∀ i < 434, g i < 2 ^ 62) :
    ∀ fuel (f : ℕ → ℕ), (∀ i < 434, f i < laneBase) →
      vectorCheck (pack 434 g) fuel (pack 434 f) = true →
      ∃ time ≤ fuel, ∀ i < 434, kstepT^[time] (f i) < g i := by
  intro fuel
  induction fuel with
  | zero =>
    intro f hb h
    change (safe (pack 434 f) && allDescend (pack 434 g) (pack 434 f)) = true at h
    rw [Bool.and_eq_true] at h
    exact ⟨0, le_rfl, allDescend_spec (safe_spec hb h.1) hg h.2⟩
  | succ fuel ih =>
    intro f hb h
    change (safe (pack 434 f) && (allDescend (pack 434 g) (pack 434 f) ||
      vectorCheck (pack 434 g) fuel (vectorStep (pack 434 f)))) = true at h
    rw [Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨safeHere, hdone | hrest⟩ := h
    · exact ⟨0, Nat.zero_le _, allDescend_spec (safe_spec hb safeHere) hg hdone⟩
    · have hsmall := safe_spec hb safeHere
      rw [vectorStep_spec hb] at hrest
      have hnext : ∀ i < 434, kstepT (f i) < laneBase := by
        intro i hi
        have hle := step_le (f i)
        have h := hsmall i hi
        dsimp [laneBase]
        omega
      obtain ⟨time, htime, hdesc⟩ := ih _ hnext hrest
      exact ⟨time + 1, by omega, fun i hi => by
        rw [Function.iterate_succ_apply]
        exact hdesc i hi⟩

end Collatz.Packed
