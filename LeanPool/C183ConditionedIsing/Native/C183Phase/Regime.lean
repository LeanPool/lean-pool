/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Phase.Stable

/-! Join the true CP32 wrong-empty tails and CP44 screened physical long
mass to literal fair Gibbs phase occupancy and stable bounded-window log odds. -/

@[expose] public section

namespace C183Phase
noncomputable section

open Classical Finset Filter Topology C183X C183Dipole C183Cold C183Walls C183Skeleton in
open C183Color C183Compat C183Mixed C183Screened C183Gradient in
/-- The cubic-exponential bound for the fraction of an empty sector with the wrong magnetization
sign. -/
def phaseWrongError (β J t : ℝ) : ℝ :=
  2*Real.exp (-((J-t)/4)*β^3)

open Classical Finset Filter Topology C183X C183Dipole C183Cold C183Walls C183Skeleton in
open C183Color C183Compat C183Mixed C183Screened C183Gradient in
/-- The cold bound for the long-sector mass relative to the two empty sectors. -/
def phaseLongError (β : ℝ) : ℝ :=
  2*(Real.exp (4*Real.exp (-β))-1)

open Classical Finset Filter Topology C183X C183Dipole C183Cold C183Walls C183Skeleton in
open C183Color C183Compat C183Mixed C183Screened C183Gradient in
/-- The sum of the wrong-empty-sector and long-sector error bounds. -/
def phaseTotalError (β J t : ℝ) : ℝ :=
  phaseWrongError β J t+phaseLongError β

variable {L : ℕ} [NeZero L]

open Classical Finset Filter Topology C183X C183Dipole C183Cold C183Walls C183Skeleton in
open C183Color C183Compat C183Mixed C183Screened C183Gradient in
theorem true_wrong_empty_mass_cubic_bound {β J t : ℝ} (b : 1 ≤ β) (t0 : 0 ≤ t)
    (gap : t < J) (large : 32 / (J - t) ^ 3 ≤ β) (a : Mark L) (r : ⌈β ^ 2⌉₊ ≤ L) (s : Bool) :
    wrongEmptyMass β J t a r s≤phaseWrongError β J t*emptyMass β J t a r s := by
  have h := native_wrong_empty_square_cutoff b t0 gap large a r s
  have e0 := positive_actual_empties t0 (β:=β) (J:=J) a r s
  apply (div_le_iff₀ e0).mp
  apply h.trans
  let R := (⌈β^2⌉₊:ℝ)
  have q0 := Nat.ceil_pos.mpr (sq_pos_of_pos (by linarith : (0:ℝ)<β))
  have R0 : 0<R := by dsimp [R]; exact_mod_cast q0
  have Rb : R≤(L:ℝ) := by dsimp [R]; exact_mod_cast r
  have cl : β^2≤R := Nat.le_ceil _
  have v : β^2/4≤(L:ℝ)^2/(4*R) := by
    have RR := mul_le_mul_of_nonneg_right cl R0.le
    have sq := pow_le_pow_left₀ R0.le Rb 2
    apply (le_div_iff₀ (show 0<4*R by positivity)).mpr
    nlinarith only [RR,sq]
  unfold phaseWrongError
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
  change -(β*(J-t))*(L:ℝ)^2/(4*R)≤-((J-t)/4)*β^3
  calc
    _=-(β*(J-t))*((L:ℝ)^2/(4*R)) := by ring
    _≤-(β*(J-t))*(β^2/4) :=
      mul_le_mul_of_nonpos_left v
        (neg_nonpos.mpr (mul_nonneg (by linarith) (sub_pos.mpr gap).le))
    _=_ := by ring

open Classical Finset Filter Topology C183X C183Dipole C183Cold C183Walls C183Skeleton in
open C183Color C183Compat C183Mixed C183Screened C183Gradient in
theorem native_phase_errors_nonnegative (β J t : ℝ) :
    0≤phaseWrongError β J t ∧ 0≤phaseLongError β ∧ 0≤phaseTotalError β J t := by
  have w : 0≤phaseWrongError β J t := by unfold phaseWrongError; positivity
  have n : 0≤phaseLongError β := by
    unfold phaseLongError
    have nn : (0:ℝ)≤4*Real.exp (-β) := by positivity
    have ee : (1:ℝ)≤Real.exp (4*Real.exp (-β)) := by
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr nn
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr ee)
  exact ⟨w,n,add_nonneg w n⟩

end
end C183Phase
