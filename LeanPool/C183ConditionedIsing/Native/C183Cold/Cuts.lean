/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Dipole.Gibbs
public import LeanPool.C183ConditionedIsing.Native.C183Dipole.Domino
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact periodic jump-bond identity in the strict Gibbs model of CP29.
The dipole field pays only for a horizontal spin jump, not for the volume. -/

@[expose] public section

namespace C183Cold
open Finset C183X C183Dipole
noncomputable section
variable {L : ℕ} [NeZero L]

/-- The real-valued indicator that two spin signs differ. -/
def jump (a b : Bool) : ℝ := if a=b then 0 else 1
/-- Number of disagreeing nearest-neighbor bonds in the first coordinate direction. -/
def cutX (s : Mark L) : ℝ := ∑ x,∑ y,jump (s x y) (s (x+1) y)
/-- Number of disagreeing nearest-neighbor bonds in the second coordinate direction. -/
def cutY (s : Mark L) : ℝ := ∑ x,∑ y,jump (s x y) (s x (y+1))
/-- The sum of the two directional counts of disagreeing bonds. -/
def totalCut (s : Mark L) : ℝ := cutX s+cutY s
/-- The exchange Gibbs exponent of a uniform configuration. -/
def groundExponent (β J : ℝ) (L : ℕ) : ℝ := β*J*(2*(L:ℝ)^2)

theorem jump_nonneg (a b : Bool) : 0≤jump a b := by unfold jump; split <;> positivity
theorem jump_le_one (a b : Bool) : jump a b≤1 := by unfold jump; split <;> norm_num
theorem jump_bond (a b : Bool) : spin a*spin b=1-2*jump a b := by
  cases a <;> cases b <;> norm_num [spin,jump]
theorem jump_difference (a b : Bool) : |spin a-spin b|=2*jump a b := by
  cases a <;> cases b <;> norm_num [spin,jump]

theorem cutX_nonneg (s : Mark L) : 0≤cutX s :=
  sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>jump_nonneg _ _))
theorem cutY_nonneg (s : Mark L) : 0≤cutY s :=
  sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>jump_nonneg _ _))
theorem totalCut_nonneg (s : Mark L) : 0≤totalCut s :=
  add_nonneg (cutX_nonneg s) (cutY_nonneg s)

theorem exchange_periodic_cuts (s : Mark L) :
    exchange s=2*(L:ℝ)^2-2*totalCut s := by
  unfold exchange totalCut cutX cutY
  simp_rw [jump_bond]
  simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_univ,
    nsmul_eq_mul,ZMod.card,mul_one]
  ring

theorem field_periodic_summation (t : ℝ) (a s : Mark L) :
    interaction t a s=t*∑ x,∑ y,spin (a x y)*(spin (s x y)-spin (s (x+1) y)) := by
  have sh := torus_shift_sum (fun x=>∑ y,spin (a (x-1) y)*spin (s x y)) 1
  simp only [add_sub_cancel_right] at sh
  unfold interaction physicalField
  simp only [sub_mul,mul_sub,mul_assoc,←mul_sum,sum_sub_distrib]
  rw [←sh]

theorem anisotropic_field_bound {t : ℝ} (t0 : 0 ≤ t) (a s : Mark L) :
    |interaction t a s|≤2*t*cutX s := by
  rw [field_periodic_summation,abs_mul,abs_of_nonneg t0]
  have q : |(∑ x,∑ y,spin (a x y)*(spin (s x y)-spin (s (x+1) y)))|≤2*cutX s := by
    calc
      _ ≤ ∑ x,|(∑ y,spin (a x y)*(spin (s x y)-spin (s (x+1) y)))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x,∑ y,|spin (a x y)*(spin (s x y)-spin (s (x+1) y))| :=
        sum_le_sum (fun _ _=>Finset.abs_sum_le_sum_abs _ _)
      _ = _ := by simp only [abs_mul,spin_mag,one_mul,jump_difference,←mul_sum,cutX]
  have e := mul_le_mul_of_nonneg_left q t0
  linarith

/-- The anisotropic cut cost with horizontal coefficient `2 * (J - t)`. -/
def cutEnergy (J t : ℝ) (s : Mark L) : ℝ := 2*((J-t)*cutX s+J*cutY s)

theorem native_exponent_cut_upper {β J t : ℝ} (β0 : 0 ≤ β) (t0 : 0 ≤ t) (a s : Mark L) :
    nativeExponent β J t a s-groundExponent β J L ≤ -β*cutEnergy J t s := by
  have f := mul_le_mul_of_nonneg_left (le_abs_self (interaction t a s) |>.trans
    (anisotropic_field_bound t0 a s)) β0
  unfold nativeExponent groundExponent
  rw [exchange_periodic_cuts]
  calc
    _ ≤ β*J*(2*(L:ℝ)^2-2*totalCut s)+β*(2*t*cutX s)-β*J*(2*(L:ℝ)^2) := by linarith only [f]
    _ = _ := by unfold cutEnergy totalCut; ring

theorem cut_energy_below_by_total {J t : ℝ} (t0 : 0 ≤ t) (s : Mark L) :
    2*(J-t)*totalCut s≤cutEnergy J t s := by
  have h := mul_nonneg t0 (cutY_nonneg s)
  unfold cutEnergy totalCut
  nlinarith only [h]

/-- The thermal word with the same spin sign at every site. -/
def constantThermal (L : ℕ) (sign : Bool) : Mark L := fun _ _=>sign

theorem constant_cuts (sign : Bool) : cutX (constantThermal L sign)=
    0 ∧ cutY (constantThermal L sign)=0 := by
  simp [cutX,cutY,jump,constantThermal]

theorem constant_exponent {β J t : ℝ} (t0 : 0 ≤ t) (a : Mark L) (sign : Bool) :
    nativeExponent β J t a (constantThermal L sign)=groundExponent β J L := by
  have C := constant_cuts (L:=L) sign
  have flux := anisotropic_field_bound t0 a (constantThermal L sign)
  rw [C.1,mul_zero] at flux
  have f : interaction t a (constantThermal L sign)=
    0 := abs_eq_zero.mp (le_antisymm flux (abs_nonneg _))
  simp [nativeExponent,groundExponent,exchange_periodic_cuts,totalCut,C.1,C.2,f]

theorem constant_strict (sign : Bool) : 0<spin sign*magnet (constantThermal L sign) := by
  have h : (0:ℝ)<(L:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have q : spin sign*magnet (constantThermal L sign)=(L:ℝ)^2 := by
    simp only [magnet,constantThermal,sum_const,nsmul_eq_mul,card_univ,ZMod.card]
    calc
      _ = (L:ℝ)^2*(spin sign)^2 := by ring
      _ = _ := by rw [spin_square,mul_one]
  rw [q]
  positivity

end
end C183Cold
