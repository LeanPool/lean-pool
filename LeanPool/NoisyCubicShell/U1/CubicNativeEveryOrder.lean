/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicNativeFixedCount
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Cubic Native Every Order -/

@[expose] public section
namespace U1.Chi.Descent
open Finset Filter
open scoped Topology
noncomputable section

/-- A fixed power of the dyadic depth is negligible compared to the original
shell side length. This limit is for each fixed order and uses no uniformity in k. -/
theorem depth_pow_over_side (e : ℕ) :
    Tendsto (fun r : ℕ => (((Nat.log 2 (r + 1) : ℝ) + 3) ^ e) / sideLength r) atTop (𝓝 0) :=
  by
  let R := fun r : ℕ => ((r + 1 : ℕ) : ℝ)
  have hR : Tendsto R atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_atTop.mpr (fun b : ℕ => ⟨b, fun a h => by omega⟩))
  have hlog : Tendsto (fun r : ℕ => (Real.logb 2 (R r)) ^ e / sideLength r) atTop (𝓝 0) := by
    simpa [Function.comp_def, R, sideLength] using
      (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 2 1 e (by norm_num)).comp hR
  have H := hlog.const_mul (4 ^ e : ℝ)
  rw [mul_zero] at H
  apply squeeze_zero' _ _ H
  · exact Eventually.of_forall (fun r => by dsimp [sideLength]; positivity)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with r hr
  have hd : 0 < sideLength r := by dsimp [sideLength]; positivity
  have hpow : (1 : ℝ) ≤ Real.logb 2 (R r) :=
    by
    apply (Real.le_logb_iff_rpow_le (by norm_num) (by dsimp [R]; positivity)).mpr
    simp only [Real.rpow_one]
    dsimp only [R]
    exact_mod_cast (show 2 ≤ r + 1 by omega)
  have L := Real.natLog_le_logb (r + 1) 2
  change (Nat.log 2 (r + 1) : ℝ) ≤ Real.logb 2 (R r) at L
  rw [← mul_div_assoc, ← mul_pow]
  gcongr
  linarith

/-- All fixed-order unmarked coefficients vanish on the actual shell under the
native weak-bias assumption. The constant and polylog exponent can depend on k. -/
theorem cubic_every_fixed_order (d : ℕ → ℝ) {a₀ : ℝ} (ha₁ : a₀ < 1)
    (ha : ∀ᶠ r in atTop, biasScale r (d r ^ 2) ≤ a₀) (j : ℕ) :
    Tendsto (fun r => weightedCount (cubeLabel r) 0 (d r ^ 2) j) atTop (𝓝 0) := by
  let k := j+1
  let m := k/3
  obtain ⟨C,b,card⟩ := shell_fixed_count k (by dsimp [k]; omega)
  let K : ℝ := 6^m*((m:ℝ)*C)^k
  have H := (depth_pow_over_side (b*k)).const_mul K
  rw [mul_zero] at H
  apply squeeze_zero' _ _ H
  · exact Eventually.of_forall (fun r => by unfold weightedCount; positivity)
  filter_upwards [ha] with r hr
  let L := sideLength r
  let A : ℝ := (Nat.log 2 (r+1):ℝ)+3
  have hL : 0<L := by dsimp [L,sideLength]; positivity
  have hL1 : 1≤L := by dsimp [L,sideLength]; linarith [Nat.cast_nonneg (α := ℝ) r]
  have c : 1≤192*Real.exp 1 := by have := Real.add_one_le_exp (1:ℝ); linarith
  have hu : d r ^ 2 ≤ 1/L := by
    apply (le_div_iff₀ hL).mpr
    have hh := le_mul_of_one_le_left (show 0≤L*(d r)^2 by positivity) c
    change 192*Real.exp 1*L*d r^2 ≤ a₀ at hr
    nlinarith [mul_assoc (192*Real.exp 1) L (d r^2)]
  have cntN := (card (r+1)).trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (shell_anchor_area (r+1)) m))
  have cnt : (relationCount (cubeLabel r) 0 k:ℝ) ≤ (6*L^2)^m*((m:ℝ)*((C:ℝ)*A^b))^k := by
    change (relationCount (fun i : ↥(sites (r+1)) => siteM i.val) 0 k : ℝ) ≤ _
    simpa [L, sideLength, A, m] using
      (show (relationCount (fun i : ↥(sites (r + 1)) => siteM i.val) 0 k : ℝ) ≤
      (((6*(2*(r+1)+1)^2)^m*((m)*(C*(Nat.log 2 (r+1)+3)^b))^k:ℕ):ℝ) by exact_mod_cast cntN)
  have expLe : 2*m+1 ≤ k := by dsimp [m,k]; omega
  have cancel : L^(2*m)*(1/L)^k ≤ 1/L := by
    rw [div_pow,one_pow,mul_one_div,div_le_div_iff₀ (pow_pos hL _) hL,one_mul,← pow_succ]
    exact pow_le_pow_right₀ hL1 expLe
  change (relationCount (cubeLabel r) 0 k:ℝ)*(d r^2)^k ≤ K*(A^(b*k)/L)
  calc
    _ ≤ ((6*L^2)^m*((m:ℝ)*((C:ℝ)*A^b))^k)*(1/L)^k :=
      mul_le_mul cnt (pow_le_pow_left₀ (by positivity) hu _) (by positivity)
        (by dsimp [A]; positivity)
    _ = K*A^(b*k)*(L^(2*m)*(1/L)^k) := by simp only [K,mul_pow,pow_mul]; ring
    _ ≤ K*A^(b*k)*(1/L) := mul_le_mul_of_nonneg_left cancel (by dsimp [K,A]; positivity)
    _ = _ := by ring

end
end U1.Chi.Descent
