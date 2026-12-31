/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.ApproachesFaceInterval
import LeanPool.LPPCommonDirection.Martin2004.Analysis.RationalPassageNormalization
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith

/-!
# Comparison rays at matching horizons

We sample a rounded interior ray at the total lengths of a given endpoint sequence. Rays on
either side eventually bracket that sequence on each antidiagonal, as needed for Theorem 3.4 of
arXiv:1510.00860v2.
-/

@[expose] public section

open Filter LPPDifferentiability
open scoped NNReal Topology

namespace LPP.Busemann

/-- Flooring a fixed interior direction at each sampled total horizon retains
that exact horizon and approaches the fixed direction. The sample horizons need
only tend to infinity; they need not increase. -/
theorem sampled_floor_ray_same_horizon_and_approaches
    (v : ℕ → ℕ × ℕ) (q : InteriorDirection)
    (hsize : Tendsto (fun n => (v n).1 + (v n).2) atTop atTop) :
    let m : ℕ → ℕ := fun n => (v n).1 + (v n).2
    let w : ℕ → ℕ × ℕ := fun n =>
      (⌊((m n : ℕ) : ℝ) * (q.val.1 : ℝ)⌋₊,
        m n - ⌊((m n : ℕ) : ℝ) * (q.val.1 : ℝ)⌋₊)
    (∀ n, (w n).1 + (w n).2 = m n) ∧ approachesFaceInterval w q q := by
  dsimp only
  let m : ℕ → ℕ := fun n => (v n).1 + (v n).2
  let k : ℕ → ℕ := fun n => ⌊((m n : ℕ) : ℝ) * (q.val.1 : ℝ)⌋₊
  let w : ℕ → ℕ × ℕ := fun n => (k n, m n - k n)
  have hq0 : 0 ≤ (q.val.1 : ℝ) := NNReal.coe_nonneg q.val.1
  have hqle : (q.val.1 : ℝ) ≤ 1 := by
    have hsum := q.property.2.2
    have hsecond : 0 ≤ (q.val.2 : ℝ) := NNReal.coe_nonneg q.val.2
    linarith only [hsum, hsecond]
  have hkle (n : ℕ) : k n ≤ m n := by
    dsimp only [k]
    apply Nat.floor_le_of_le
    exact mul_le_of_le_one_right (Nat.cast_nonneg (m n)) hqle
  have hsum (n : ℕ) : (w n).1 + (w n).2 = m n := by
    change k n + (m n - k n) = m n
    exact Nat.add_sub_of_le (hkle n)
  have hm : Tendsto m atTop atTop := hsize
  have hfloor : Tendsto (fun n => (k n : ℝ) / (m n : ℝ)) atTop
      (𝓝 (q.val.1 : ℝ)) := by
    simpa only [k, m, Function.comp_def] using
      (LPPDifferentiability.tendsto_nat_floor_mul_div_nat
        (q.val.1 : ℝ) hq0).comp hm
  have hratio : Tendsto (fun n => ((w n).1 : ℝ) /
      (((w n).1 + (w n).2 : ℕ) : ℝ)) atTop (𝓝 (q.val.1 : ℝ)) := by
    simpa only [hsum] using hfloor
  refine ⟨hsum, ?_⟩
  change Tendsto (fun n => (w n).1 + (w n).2) atTop atTop ∧
    (q.val.1 : ℝ) ≤ liminf (fun n => ((w n).1 : ℝ) /
      (((w n).1 + (w n).2 : ℕ) : ℝ)) atTop ∧
    limsup (fun n => ((w n).1 : ℝ) /
      (((w n).1 + (w n).2 : ℕ) : ℝ)) atTop ≤ (q.val.1 : ℝ)
  refine ⟨by simpa only [hsum] using hm, ?_, ?_⟩
  · rw [hratio.liminf_eq]
  · rw [hratio.limsup_eq]

private theorem sampled_floor_ray_ratio_bounds (v : ℕ → ℕ × ℕ) :
    let m : ℕ → ℕ := fun n => (v n).1 + (v n).2
    let ρ : ℕ → ℝ := fun n => ((v n).1 : ℝ) / (m n : ℝ)
    (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) ρ ∧
      (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) ρ := by
  dsimp only
  let m : ℕ → ℕ := fun n => (v n).1 + (v n).2
  let ρ : ℕ → ℝ := fun n => ((v n).1 : ℝ) / (m n : ℝ)
  have hlo (n : ℕ) : 0 ≤ ρ n :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hhi (n : ℕ) : ρ n ≤ 1 := by
    by_cases hz : m n = 0
    · have hfirst : (v n).1 = 0 := Nat.eq_zero_of_add_eq_zero_right hz
      simp [ρ, hfirst]
    · have hmpos : (0 : ℝ) < (m n : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hz
      apply (div_le_iff₀ hmpos).2
      simpa only [one_mul] using
        (show ((v n).1 : ℝ) ≤ (m n : ℝ) by
          exact_mod_cast Nat.le_add_right (v n).1 (v n).2)
  exact ⟨isBoundedUnder_of_eventually_ge (Eventually.of_forall hlo),
    isBoundedUnder_of_eventually_le (Eventually.of_forall hhi)⟩

/-- A rounded fixed ray strictly to the right of an interval-directed
sequence has its first terminal coordinate to the right eventually, while
retaining the original total horizon. -/
theorem eventually_first_le_sampled_right_ray
    (v : ℕ → ℕ × ℕ) (left right q : InteriorDirection)
    (hv : approachesFaceInterval v left right)
    (hside : (right.val.1 : ℝ) < (q.val.1 : ℝ)) :
    ∀ᶠ n in atTop, (v n).1 ≤
      ⌊((((v n).1 + (v n).2 : ℕ) : ℝ) * (q.val.1 : ℝ))⌋₊ := by
  let m : ℕ → ℕ := fun n => (v n).1 + (v n).2
  let ρ : ℕ → ℝ := fun n => ((v n).1 : ℝ) / (m n : ℝ)
  let k : ℕ → ℕ := fun n => ⌊(m n : ℝ) * (q.val.1 : ℝ)⌋₊
  let τ : ℝ := ((right.val.1 : ℝ) + (q.val.1 : ℝ)) / 2
  have hrightτ : (right.val.1 : ℝ) < τ := by dsimp [τ]; linarith only [hside]
  have hτq : τ < (q.val.1 : ℝ) := by dsimp [τ]; linarith only [hside]
  have hbounded := (sampled_floor_ray_ratio_bounds v).2
  have hρ : ∀ᶠ n in atTop, ρ n < τ :=
    eventually_lt_of_limsup_lt (lt_of_le_of_lt hv.2.2 hrightτ) hbounded
  have hk : Tendsto (fun n => (k n : ℝ) / (m n : ℝ)) atTop
      (𝓝 (q.val.1 : ℝ)) := by
    simpa only [k, m, Function.comp_def] using
      (LPPDifferentiability.tendsto_nat_floor_mul_div_nat
        (q.val.1 : ℝ) (NNReal.coe_nonneg q.val.1)).comp hv.1
  have hτk : ∀ᶠ n in atTop, τ < (k n : ℝ) / (m n : ℝ) :=
    hk.eventually (Ioi_mem_nhds hτq)
  have hmpos : ∀ᶠ n in atTop, 1 ≤ m n := hv.1.eventually (eventually_ge_atTop 1)
  filter_upwards [hρ, hτk, hmpos] with n hρn hkn hmn
  have hmReal : (0 : ℝ) < (m n : ℝ) := by exact_mod_cast hmn
  have hleft : ((v n).1 : ℝ) < τ * (m n : ℝ) :=
    (div_lt_iff₀ hmReal).mp hρn
  have hright : τ * (m n : ℝ) < (k n : ℝ) :=
    (lt_div_iff₀ hmReal).mp hkn
  change (v n).1 ≤ k n
  exact_mod_cast (le_of_lt (hleft.trans hright))

/-- A rounded fixed ray strictly to the left of an interval-directed
sequence has its first terminal coordinate to the left eventually. -/
theorem eventually_sampled_left_ray_first_le
    (v : ℕ → ℕ × ℕ) (left right q : InteriorDirection)
    (hv : approachesFaceInterval v left right)
    (hside : (q.val.1 : ℝ) < (left.val.1 : ℝ)) :
    ∀ᶠ n in atTop,
      ⌊((((v n).1 + (v n).2 : ℕ) : ℝ) * (q.val.1 : ℝ))⌋₊ ≤ (v n).1 := by
  let m : ℕ → ℕ := fun n => (v n).1 + (v n).2
  let ρ : ℕ → ℝ := fun n => ((v n).1 : ℝ) / (m n : ℝ)
  let k : ℕ → ℕ := fun n => ⌊(m n : ℝ) * (q.val.1 : ℝ)⌋₊
  let τ : ℝ := ((q.val.1 : ℝ) + (left.val.1 : ℝ)) / 2
  have hqτ : (q.val.1 : ℝ) < τ := by dsimp [τ]; linarith only [hside]
  have hτleft : τ < (left.val.1 : ℝ) := by dsimp [τ]; linarith only [hside]
  have hbounded := (sampled_floor_ray_ratio_bounds v).1
  have hρ : ∀ᶠ n in atTop, τ < ρ n :=
    eventually_lt_of_lt_liminf (lt_of_lt_of_le hτleft hv.2.1) hbounded
  have hk : Tendsto (fun n => (k n : ℝ) / (m n : ℝ)) atTop
      (𝓝 (q.val.1 : ℝ)) := by
    simpa only [k, m, Function.comp_def] using
      (LPPDifferentiability.tendsto_nat_floor_mul_div_nat
        (q.val.1 : ℝ) (NNReal.coe_nonneg q.val.1)).comp hv.1
  have hkτ : ∀ᶠ n in atTop, (k n : ℝ) / (m n : ℝ) < τ :=
    hk.eventually (Iio_mem_nhds hqτ)
  have hmpos : ∀ᶠ n in atTop, 1 ≤ m n := hv.1.eventually (eventually_ge_atTop 1)
  filter_upwards [hρ, hkτ, hmpos] with n hρn hkn hmn
  have hmReal : (0 : ℝ) < (m n : ℝ) := by exact_mod_cast hmn
  have hleft : (k n : ℝ) < τ * (m n : ℝ) :=
    (div_lt_iff₀ hmReal).mp hkn
  have hright : τ * (m n : ℝ) < ((v n).1 : ℝ) :=
    (lt_div_iff₀ hmReal).mp hρn
  change k n ≤ (v n).1
  exact_mod_cast (le_of_lt (hleft.trans hright))

end LPP.Busemann
