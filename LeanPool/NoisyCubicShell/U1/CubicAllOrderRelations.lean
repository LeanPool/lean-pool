/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicTicketSeating
public import LeanPool.NoisyCubicShell.U1.OrderedSubsetCount
public import LeanPool.NoisyCubicShell.U1.ShellPhysicalConverse
public import Mathlib.Analysis.Complex.Exponential

/-! # Cubic All Order Relations -/

@[expose] public section

namespace U1.Chi
open Finset Filter
open scoped Topology
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The k-th term of exp(k) gives the required k! estimate, with no asymptotics. -/
theorem ticket_factorial_exp_bound (k : ℕ) (C L : ℝ) (hC : 0 ≤ C) (hL : 0 ≤ L) :
    (C*(k:ℝ)*L)^k/(k.factorial:ℝ) ≤ (C*Real.exp 1*L)^k := by
  have h := Real.pow_div_factorial_le_exp (k:ℝ) (show 0≤(k:ℝ) by positivity) k
  have he : Real.exp (k:ℝ) = Real.exp 1 ^ k := by
    simpa only [mul_one] using Real.exp_natCast_mul k 1
  rw [he] at h
  calc
    _ = (C*L)^k * ((k:ℝ)^k/(k.factorial:ℝ)) := by
      rw [show C*(k:ℝ)*L=(C*L)*(k:ℝ) by ring,mul_pow,mul_div_assoc]
    _ ≤ (C*L)^k * Real.exp 1 ^ k := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [←mul_pow]; congr 1; ring

/-- All orders of distinct subsets of the original physical shell; no assumption on
the heat law and no artificial repeated boundary sites. The marked and unmarked
statements use precisely the manuscript's constants. -/
theorem cubic_relationCount_all_order (R k : ℕ) (h : RF) (hk : 0 < k) :
    let L : ℝ := ((2 * R + 1 : ℕ) : ℝ)
    (relationCount (fun p : ↥(sites R) => siteM p.val) h k : ℝ) ≤
      (192 * Real.exp 1 * L) ^ k * if h = 0 then 1 else (16 * (k : ℝ) / L) := by
  classical
  let L := 2*R+1
  let B : ℝ := if h=0 then 1 else 16*(k:ℝ)/(L:ℝ)
  let q := relationCount (fun p : ↥(sites R) => siteM p.val) h k
  have hL : 0 < (L:ℝ) := by dsimp [L]; positivity
  have hK : 0 < (k:ℝ) := by exact_mod_cast hk
  have hB : 0≤B := by dsimp [B]; split <;> positivity
  have hF : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hm : (k.factorial:ℝ)*(q:ℝ) ≤ ((cubicOrderedSolutions R L k h).card:ℝ) := by
    exact_mod_cast factorial_relationCount_le_ordered
      (fun p : ↥(sites R) => siteM p.val) (fun t => siteM (cubicTicketSite R L t))
       h k (seatCubicSite R) (fun i => congrArg siteM (seatCubicSite_exact R i))
  change (q:ℝ) ≤ (192*Real.exp 1*(L:ℝ))^k * B
  have hSmall : (q:ℝ) ≤ ((cubicOrderedSolutions R L k h).card:ℝ)/(k.factorial:ℝ) := by
    apply (le_div_iff₀ hF).2
    simpa [mul_comm] using hm
  by_cases hkl : k≤L
  · have ht := cubicOrdered_two_scale R L k h hk hkl
    refine hSmall.trans ((div_le_div_of_nonneg_right ht hF.le).trans ?_)
    change (192*(k:ℝ)*(L:ℝ))^k * B / (k.factorial:ℝ) ≤ _
    rw [mul_comm _ B,mul_div_assoc,mul_comm B]
    exact mul_le_mul_of_nonneg_right (ticket_factorial_exp_bound k 192 (L:ℝ) (by norm_num) hL.le) hB
  · have hLk : (L:ℝ) ≤ (k:ℝ) := by exact_mod_cast Nat.le_of_lt (Nat.lt_of_not_ge hkl)
    have hBig : ((cubicOrderedSolutions R L k h).card:ℝ) ≤ (6*(L:ℝ)^2)^k := by
      have hd := card_le_univ (cubicOrderedSolutions R L k h)
      have hr : ((cubicOrderedSolutions R L k h).card : ℝ) ≤
          (Fintype.card (Fin k → CubicTicket L) : ℝ) := by exact_mod_cast hd
      simpa only [Fintype.card_fun, cubicTicket_card, Fintype.card_fin, Nat.cast_pow,
        Nat.cast_mul, Nat.cast_ofNat] using hr
    have h16 : 1 ≤ B := by
      dsimp [B]
      split
      · rfl
      · apply (le_div_iff₀ hL).2
        nlinarith
    have hbase : 6*(L:ℝ)^2 ≤ 192*(k:ℝ)*(L:ℝ) := by
      have := mul_le_mul_of_nonneg_right hLk hL.le
      nlinarith
    calc
      _ ≤ ((cubicOrderedSolutions R L k h).card:ℝ)/(k.factorial:ℝ) := hSmall
      _ ≤ (6*(L:ℝ)^2)^k/(k.factorial:ℝ) := div_le_div_of_nonneg_right hBig hF.le
      _ ≤ (192*(k:ℝ)*(L:ℝ))^k/(k.factorial:ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase _) hF.le
      _ ≤ (192*Real.exp 1*(L:ℝ))^k :=
        ticket_factorial_exp_bound _ _ _ (by norm_num) hL.le
      _ ≤ _ := le_mul_of_one_le_right (by positivity) h16

/-- Unmarked all-order bound in the exact convention consumed by the weak-channel
joint convergence theorem; fixed-order decay is an independent input. -/
theorem cube_relationCount_zero (r k : ℕ) (hk : 0 < k) :
    (relationCount (cubeLabel r) 0 k : ℝ) ≤ (192 * Real.exp 1 * sideLength r) ^ k :=
  by
  change (relationCount (fun p : ↥(sites (r + 1)) => siteM p.val) 0 k : ℝ) ≤ _
  simpa [sideLength, Nat.cast_succ, Nat.cast_add, Nat.cast_mul] using
    cubic_relationCount_all_order (r + 1) k 0 hk

/-- Marked all-order bound for the center label of the exact cubic shell. -/
theorem cube_relationCount_one (r k : ℕ) (hk : 0 < k) :
    (relationCount (cubeLabel r) 1 k : ℝ) ≤
      (16 * k / sideLength r) * (192 * Real.exp 1 * sideLength r) ^ k :=
  by
  change (relationCount (fun p : ↥(sites (r + 1)) => siteM p.val) 1 k : ℝ) ≤ _
  simpa [sideLength, Nat.cast_succ, Nat.cast_add, Nat.cast_mul, mul_comm] using
    cubic_relationCount_all_order (r + 1) k 1 hk

/-- Physical finite-heat MAP advantage O(1/sqrt(L)) on the weak side, now with its
all-order count proved on the original distinct shell and no counting assumptions. -/
theorem cubeRisk_inverse_side_native (r : ℕ) {H : Type*} [Fintype H] (μ : H → ℝ)
    (hm : Valid μ) (d : ℝ) (h : H → CubeSites r → Bool) (z : H → Bool) {a₀ : ℝ}
    (ha : biasScale r (d ^ 2) ≤ a₀) (ha₁ : a₀ < 1) :
    0 ≤ 1 / 2 - cubeRisk r μ d h z ∧
      1 / 2 - cubeRisk r μ d h z ≤ Real.sqrt (16 / sideLength r * (a₀ / (1 - a₀) ^ 2)) / 2 :=
  cubeRisk_inverse_side r μ hm d h z ha ha₁ (cube_relationCount_one r)

/-- The weak-channel joint limit now takes only fixed-order zero-label decay as an
analytic input. Both all-order bounds are native theorems of the exact shell. -/
theorem cubeJoint_weak_bias_tendsto_native {H : ℕ → Type*} [∀ r, Fintype (H r)]
    (μ : ∀ r, H r → ℝ) (hm : ∀ r, Valid (μ r)) (d : ℕ → ℝ) (hd : ∀ᶠ r in atTop, |d r| ≤ 1)
    (h : ∀ r, H r → CubeSites r → Bool) (z : ∀ r, H r → Bool) {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (ha₁ : a₀ < 1) (ha : ∀ᶠ r in atTop, biasScale r (d r ^ 2) ≤ a₀)
    (hfixed : ∀ j, Tendsto (fun r => weightedCount (cubeLabel r) 0 (d r ^ 2) j) atTop (𝓝 0)) :
    Tendsto
      (fun r => pearson (cubeJoint r (μ r) (d r) (h r) (z r)) (cubeJointReference r (μ r)))
      atTop (𝓝 0) :=
  cubeJoint_weak_bias_tendsto μ hm d hd h z ha₀ ha₁ ha
    (Eventually.of_forall cube_relationCount_zero)
    (Eventually.of_forall cube_relationCount_one) hfixed

end
end U1.Chi
