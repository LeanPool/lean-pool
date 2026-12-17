/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ColdPhysical
public import LeanPool.ConservedThermalRegister.C200ColdNativeWork

/-! # Finite raw message size, integer schedules, and cached cold-row constructor -/

@[expose] public section

namespace C200.Coding
open Resource Resource.Binary InnerScan Filter Finset U3
open scoped Topology

/-- All w-bit binary words, independently of which irreducible modulus is selected. -/
def bitWordEquiv (w : ℕ) : Word w ≃ (Fin w → Bit)
    where
  toFun v := fun j => v[j]
  invFun := Vector.ofFn
  left_inv v := by ext j hj; simp
  right_inv f := by funext i; simp

/-- The actual message interface has 2^(w*m) possible coefficient vectors,
including every raw bit string, rather than only an entropy upper bound. -/
theorem payload_card (m w : ℕ) : Nat.card (Fin m → Word w) = 2 ^ (w * m) :=
  by
  rw [Nat.card_congr (Equiv.piCongrRight fun _ : Fin m => bitWordEquiv w)]
  simp [Nat.card_eq_fintype_card, Bit, ZMod.card, pow_mul]

/-- Integer-only implementation of the two fixed rational geometry multipliers. -/
def scheduleFloor (r : ℚ) (n : ℕ) : ℕ :=
  r.num.natAbs * n / r.den

/-- Integer Euclidean rounding agrees with the geometric schedule in the theorem. -/
theorem scheduleFloor_eq {r : ℚ} (hr : 0 ≤ r) (n : ℕ) : scheduleFloor r n = ⌊(r : ℝ) * n⌋₊ :=
  by
  have hn : 0 ≤ r.num := Rat.num_nonneg.mpr hr
  have ha : (r.num.natAbs : ℝ) = (r.num : ℝ) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg hn]
  rw [Rat.cast_def, div_mul_eq_mul_div, ← ha, ← Nat.cast_mul]
  rw [Nat.floor_div_natCast, Nat.floor_natCast]; rfl

/-- Cache the entire array at every native command/report site before the joint
DP. Repeated accesses do not rerun the Taylor or normalization loops. -/
def memoTicks {R : ℕ} (name : Fin R → ℕ → Box) (p : ℕ) : Fin R → Sites p → ℕ :=
  let rows := Vector.ofFn fun j : Fin R => buildColdRow (name j p) p
  fun j i => rows[j].get i

/-- Cached integer tables used to generate the inner codebook. -/
def memoMachine {R : ℕ} (L k m : ℕ) (name : Fin R → ℕ → Box) (p : ℕ) (blank : Fin R)
    (read : Fin (k + 1) → Fin R) (num den d : ℕ) (g₁ g₂ : G L) : Tables L k m × Counts :=
  measuredBuild L k m (memoTicks name p) site blank read num den (d ^ 2) g₁ g₂

/-- No change to any tie or risk score when swapping in the literal cached
integer implementation; it computes exactly the old integer numerator at each site. -/
theorem memo_same {R L k m p : ℕ} (name : Fin R → ℕ → Box) (lo : ∀ j, 0 < (name j p).cold)
    (hi : ∀ j, 0 < (name j p).hot) (blank : Fin R) (read : Fin (k + 1) → Fin R)
    (num den d : ℕ) (g₁ g₂ : G L) :
    memoMachine L k m name p blank read num den d g₁ g₂ =
      coldMachine L k m name p blank read num den d g₁ g₂ :=
  by
  have eq : memoTicks name p = coldTicks name p :=
    by
    funext j i
    simp [memoTicks, coldTicks, buildColdRow_eq (lo j) (hi j)]
  rw [memoMachine, coldMachine, eq]

/-- Memoization is valid at the very constants selected by the rate proof:
the lower temperature enclosure is eventually positive and all rows agree. -/
theorem memo_eventual {R : ℕ} (name : Fin R → ℕ → Box) (u T : Fin R → ℝ) (tp : ∀ j, 0 < T j)
    (valid : ∀ j p, (name j p).Valid (u j) (T j) ((1 / 2 : ℚ) ^ p)) {M prec : ℕ} (hm : 0 < M)
    (hp : 0 < prec) :
    ∀ᶠ D : ℕ in atTop,
      ∀ j,
        (0 < (name j (2 * (prec * geom M D))).cold) ∧
          0 < (name j (2 * (prec * geom M D))).hot :=
  by
  have g : Tendsto (fun d : ℕ => geom M d) atTop atTop :=
    by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [(window_limits hm).1.eventually_ge_atTop (b : ℝ)] with d hd
    exact_mod_cast hd
  have gp : Tendsto (fun d : ℕ => prec * geom M d) atTop atTop :=
    tendsto_atTop_mono (fun d => Nat.le_mul_of_pos_left (geom M d) hp) g
  refine eventually_all.mpr (fun j => ?_)
  filter_upwards [gp.eventually (two_precision_schedule (tp j) (name j) (valid j))] with d hd
  exact ⟨hd.1, by exact_mod_cast (tp j).trans_le (valid j _).upper⟩

end C200.Coding
