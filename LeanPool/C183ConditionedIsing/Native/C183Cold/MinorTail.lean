/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Cold.Support
public import LeanPool.C183ConditionedIsing.Native.C183Cold.StrictTail
public import LeanPool.C183ConditionedIsing.Native.C183Dipole.LowEnergy

/-! A real finite strict-sector remainder, omitting configurations with
at least three thermal minority sites. The activation-scale comparison does
not assert a thermodynamic or polymer expansion. -/

@[expose] public section

namespace C183Cold
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset C183X C183Dipole in
/-- Strict-majority cold mass from words with at most two minority sites. -/
def twoMinorMass (β J t : ℝ) (a : Mark L) (side : Bool) :=
  ∑ s : Mark L, if 0<spin side*magnet s ∧ (colorSites s (!side)).card≤2 then
    coldWeight β J t a s else 0
open Classical Finset C183X C183Dipole in
/-- Strict-majority cold mass from words with at least three minority sites. -/
def largerMinorMass (β J t : ℝ) (a : Mark L) (side : Bool) :=
  ∑ s : Mark L, if 0<spin side*magnet s ∧ 3≤(colorSites s (!side)).card then
    coldWeight β J t a s else 0
open Classical Finset C183X C183Dipole in
/-- True-minus-false log mass from strict majorities with at most two minority sites. -/
def twoMinorOdds (β J t : ℝ) (a : Mark L) :=
  Real.log (twoMinorMass β J t a true)-Real.log (twoMinorMass β J t a false)

open Classical Finset C183X C183Dipole in
theorem constant_minor_empty (side : Bool) :
    colorSites (constantThermal L side) (!side)=∅ := by
  ext z
  rw [color_site_iff]
  cases side <;> simp [constantThermal]

open Classical Finset C183X C183Dipole in
theorem two_minor_keeps_ground {β J t : ℝ} (t0 : 0 ≤ t) (a : Mark L) (side : Bool) :
    1≤twoMinorMass β J t a side := by
  let s := constantThermal L side
  have rwgt : coldWeight β J t a s=1 := by
    unfold coldWeight s
    rw [constant_exponent t0,sub_self,Real.exp_zero]
  have sm : (colorSites s (!side)).card≤2 := by
    unfold s
    rw [constant_minor_empty,card_empty]
    decide
  have h := single_le_sum (f:=fun z : Mark L=>
    if 0<spin side*magnet z ∧ (colorSites z (!side)).card≤2 then coldWeight β J t a z else 0)
    (fun z _=>by split <;> first | exact (weight_positive β J t a z).le | exact le_rfl) (mem_univ s)
  rw [ite_eq_left ⟨constant_strict side,sm⟩,rwgt] at h
  exact h

open Classical Finset C183X C183Dipole in
theorem minor_partition_split (β J t : ℝ) (a : Mark L) (side : Bool) :
    strictMass β J t a side=twoMinorMass β J t a side+largerMinorMass β J t a side := by
  unfold strictMass twoMinorMass largerMinorMass
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro s _
  by_cases hs : 0<spin side*magnet s
  · by_cases q : (colorSites s (!side)).card≤2
    · have nq : ¬3≤(colorSites s (!side)).card := by omega
      simp [hs,q,nq]
    · have g : 3≤(colorSites s (!side)).card := by omega
      simp [hs,q,g]
  · simp [hs]

open Classical Finset C183X C183Dipole in
theorem larger_minor_nonnegative (β J t : ℝ) (a : Mark L) (side : Bool) :
    0≤largerMinorMass β J t a side := by
  apply sum_nonneg
  intro z _
  split <;> first | exact (weight_positive β J t a z).le | exact le_rfl

open Classical Finset C183X C183Dipole in
theorem larger_minor_bounded {β J t : ℝ} (β0 : 0 ≤ β) (t0 : 0 ≤ t) (td : t ≤ J)
    (L8 : 8 ≤ L) (a : Mark L) (side : Bool) :
    largerMinorMass β J t a side ≤ (2:ℝ)^(L*L)*Real.exp (-β*thirdEnergyGap J t L) := by
  calc
    _ ≤ ∑ _ : Mark L,Real.exp (-β*thirdEnergyGap J t L) := by
      apply sum_le_sum
      intro z _
      split
      · rename_i h
        have g := strict_large_support_energy t0 td L8 h.1 h.2
        exact (native_weight_bound β0 t0 a z).trans
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left g (neg_nonpos.mpr β0)))
      · exact (Real.exp_pos _).le
    _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul,mark_count,Nat.cast_pow,Nat.cast_ofNat]

open Classical Finset C183X C183Dipole in
theorem native_two_minor_error {β J t : ℝ} (β0 : 0 ≤ β) (t0 : 0 ≤ t) (td : t ≤ J)
    (L8 : 8 ≤ L) (a : Mark L) :
    |actualOdds β J t a-twoMinorOdds β J t a| ≤
      (2:ℝ)^(L*L)*Real.exp (-β*thirdEnergyGap J t L) := by
  rw [actual_odds_normalized,twoMinorOdds,abs_le]
  have h (side : Bool) : 0≤Real.log (strictMass β J t a side)-Real.log (twoMinorMass β J t a side) ∧
      Real.log (strictMass β J t a side)-Real.log (twoMinorMass β J t a side)≤
        (2:ℝ)^(L*L)*Real.exp (-β*thirdEnergyGap J t L) := by
    rw [minor_partition_split β J t a side]
    have r := log_positive_add_bound (two_minor_keeps_ground (β:=β) (J:=J) t0 a side)
      (larger_minor_nonnegative β J t a side)
    exact ⟨r.1,r.2.trans (larger_minor_bounded β0 t0 td L8 a side)⟩
  have p := h true
  have m := h false
  exact ⟨by linarith [p.1,m.2],by linarith [p.2,m.1]⟩

open Classical Finset C183X C183Dipole in
/-- The energy scale used to normalize the two-minority approximation error. -/
def activationEnergy (J t : ℝ) := 12*J-8*t

open Classical Finset C183X C183Dipole in
omit [NeZero L] in
theorem activation_gap_positive {J t : ℝ} (td : t < J)
    (Lbound : activationEnergy J t < 4 * (L : ℝ) * (J - t)) :
    0<thirdEnergyGap J t L-activationEnergy J t := by
  apply sub_pos.mpr
  apply lt_min
  · unfold activationEnergy
    linarith
  · exact Lbound

open Classical Finset C183X C183Dipole in
theorem normalized_minor_remainder {β J t : ℝ} (β0 : 0 ≤ β) (t0 : 0 ≤ t) (td : t ≤ J)
    (L8 : 8 ≤ L) (a : Mark L) :
    |actualOdds β J t a-twoMinorOdds β J t a| * Real.exp (β*activationEnergy J t) ≤
      (2:ℝ)^(L*L)*Real.exp (-β*(thirdEnergyGap J t L-activationEnergy J t)) := by
  apply (mul_le_mul_of_nonneg_right (native_two_minor_error β0 t0 td L8 a)
    (Real.exp_pos _).le).trans_eq
  rw [mul_assoc,←Real.exp_add]
  congr 2
  ring

open Classical Finset C183X C183Dipole in
theorem scaled_minor_error_vanishes {J t : ℝ} (ht : 0 ≤ t) (htj : t < J) (L8 : 8 ≤ L)
    (Lbound : activationEnergy J t < 4 * (L : ℝ) * (J - t)) (a : Mark L) :
    Filter.Tendsto (fun β : ℝ=>|actualOdds β J t a-twoMinorOdds β J t a| *
      Real.exp (β*activationEnergy J t)) Filter.atTop (nhds 0) := by
  have G := activation_gap_positive htj Lbound
  have b : Filter.Tendsto (fun β : ℝ=>β*(thirdEnergyGap J t L-activationEnergy J t))
      Filter.atTop Filter.atTop := Filter.Tendsto.atTop_mul_const G Filter.tendsto_id
  have h := Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp b)
  have D : Filter.Tendsto (fun β : ℝ=>(2:ℝ)^(L*L)*
      Real.exp (-β*(thirdEnergyGap J t L-activationEnergy J t))) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def,neg_mul,mul_zero] using h.const_mul ((2:ℝ)^(L*L))
  refine squeeze_zero'
    (Filter.Eventually.of_forall fun β=>mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) ?_ D
  filter_upwards [Filter.eventually_ge_atTop (0:ℝ)] with β β0
  exact normalized_minor_remainder β0 ht htj.le L8 a

end
end C183Cold
