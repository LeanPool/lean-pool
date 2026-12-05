/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Cold.Cuts

/-! The deterministic tail is a genuine sum over the original strict Gibbs
sectors. Both uniform states are retained; no gas or phase estimate is assumed. -/

@[expose] public section

namespace C183Cold
noncomputable section
variable {L : ℕ} [NeZero L]

open Classical Finset C183X C183Dipole in
/-- The native Gibbs weight divided by the exponential of the ground exponent. -/
def coldWeight (β J t : ℝ) (a s : Mark L) :=
  Real.exp (nativeExponent β J t a s-groundExponent β J L)

open Classical Finset C183X C183Dipole in
/-- Total cold weight of configurations with a strict majority of the given sign. -/
def strictMass (β J t : ℝ) (a : Mark L) (sign : Bool) :=
  ∑ s : Mark L,if 0<spin sign*magnet s then coldWeight β J t a s else 0

open Classical Finset C183X C183Dipole in
/-- Strict-majority cold mass restricted to cut energy at most `E`. -/
def lowMass (β J t E : ℝ) (a : Mark L) (sign : Bool) :=
  ∑ s : Mark L,if 0<spin sign*magnet s ∧ cutEnergy J t s≤E then coldWeight β J t a s else 0

open Classical Finset C183X C183Dipole in
/-- Strict-majority cold mass restricted to cut energy greater than `E`. -/
def highMass (β J t E : ℝ) (a : Mark L) (sign : Bool) :=
  ∑ s : Mark L,if 0<spin sign*magnet s ∧ E<cutEnergy J t s then coldWeight β J t a s else 0

open Classical Finset C183X C183Dipole in
/-- True-minus-false log mass for strict majorities with cut energy at most `E`. -/
def cutOdds (β J t E : ℝ) (a : Mark L) :=
  Real.log (lowMass β J t E a true)-Real.log (lowMass β J t E a false)

open Classical Finset C183X C183Dipole in
theorem weight_positive (β J t : ℝ) (a s : Mark L) : 0<coldWeight β J t a s :=
  Real.exp_pos _

open Classical Finset C183X C183Dipole in
theorem native_weight_bound {β J t : ℝ} (β0 : 0 ≤ β) (t0 : 0 ≤ t) (a s : Mark L) :
    coldWeight β J t a s≤Real.exp (-β*cutEnergy J t s) :=
  Real.exp_le_exp.mpr (native_exponent_cut_upper β0 t0 a s)

open Classical Finset C183X C183Dipole in
theorem low_has_ground {β J t E : ℝ} (t0 : 0 ≤ t) (E0 : 0 ≤ E) (a : Mark L) (sign : Bool) :
    1≤lowMass β J t E a sign := by
  let s := constantThermal L sign
  have C := constant_cuts (L:=L) sign
  have Ec : cutEnergy J t s≤E := by
    unfold s cutEnergy
    rw [C.1,C.2,mul_zero,mul_zero,add_zero,mul_zero]
    exact E0
  have x := single_le_sum (f:=fun z : Mark L=>
    if 0<spin sign*magnet z ∧ cutEnergy J t z≤E then coldWeight β J t a z else 0)
    (fun z _=>by split <;> first | exact (weight_positive β J t a z).le | exact le_rfl) (mem_univ s)
  have w : coldWeight β J t a s=1 := by
    unfold coldWeight s
    rw [constant_exponent t0,sub_self,Real.exp_zero]
  rw [ite_eq_left ⟨constant_strict sign,Ec⟩,w] at x
  exact x

open Classical Finset C183X C183Dipole in
theorem strict_normalization (β J t : ℝ) (a : Mark L) (sign : Bool) :
    strictMass β J t a sign = strictPartition β J t a sign / Real.exp (groundExponent β J L) := by
  unfold strictMass strictPartition
  rw [div_eq_mul_inv,Finset.sum_mul]
  apply sum_congr rfl
  intro z _
  split <;> simp [coldWeight,Real.exp_sub,div_eq_mul_inv]

open Classical Finset C183X C183Dipole in
theorem actual_odds_normalized (β J t : ℝ) (a : Mark L) :
    actualOdds β J t a =
      Real.log (strictMass β J t a true)-Real.log (strictMass β J t a false) := by
  have p := strict_positive β J t a true
  have m := strict_positive β J t a false
  have z := Real.exp_pos (groundExponent β J L)
  unfold actualOdds
  rw [strict_normalization,strict_normalization,Real.log_div p.ne' m.ne',
    Real.log_div p.ne' z.ne',Real.log_div m.ne' z.ne']
  ring

open Classical Finset C183X C183Dipole in
theorem strict_split (β J t E : ℝ) (a : Mark L) (sign : Bool) :
    strictMass β J t a sign=lowMass β J t E a sign+highMass β J t E a sign := by
  unfold strictMass lowMass highMass
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro z _
  by_cases h : 0<spin sign*magnet z
  · by_cases e : cutEnergy J t z≤E
    · simp [h,e,not_lt_of_ge e]
    · simp [h,e,lt_of_not_ge e]
  · simp [h]

open Classical Finset C183X C183Dipole in
theorem high_nonnegative (β J t E : ℝ) (a : Mark L) (sign : Bool) :
    0≤highMass β J t E a sign := by
  apply sum_nonneg
  intro z _
  split <;> first | exact (weight_positive β J t a z).le | exact le_rfl

open Classical Finset C183X C183Dipole in
theorem high_weight_bound {β J t E : ℝ} (β0 : 0 ≤ β) (t0 : 0 ≤ t) (a : Mark L) (sign : Bool) :
    highMass β J t E a sign ≤ (2:ℝ)^(L*L)*Real.exp (-β*E) := by
  calc
    _ ≤ ∑ _ : Mark L,Real.exp (-β*E) := by
      apply sum_le_sum
      intro z _
      split
      · rename_i h
        exact (native_weight_bound β0 t0 a z).trans
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h.2.le (neg_nonpos.mpr β0)))
      · exact (Real.exp_pos _).le
    _ = _ := by simp only [sum_const,card_univ,nsmul_eq_mul,mark_count,Nat.cast_pow,Nat.cast_ofNat]

open Classical Finset C183X C183Dipole in
theorem log_positive_add_bound {A B : ℝ} (A1 : 1 ≤ A) (B0 : 0 ≤ B) :
    0≤Real.log (A+B)-Real.log A ∧ Real.log (A+B)-Real.log A≤B := by
  have p : 0<A := zero_lt_one.trans_le A1
  have q : 0<A+B := p.trans_le (le_add_of_nonneg_right B0)
  constructor
  · exact sub_nonneg.mpr (Real.log_le_log p (le_add_of_nonneg_right B0))
  · rw [←Real.log_div q.ne' p.ne']
    have r := Real.log_le_sub_one_of_pos (div_pos q p)
    apply r.trans
    have u : (A+B)/A-1=B/A := by field_simp; ring
    rw [u]
    exact (div_le_iff₀ p).mpr (by nlinarith [mul_nonneg B0 (sub_nonneg.mpr A1)])

open Classical Finset C183X C183Dipole in
theorem strict_log_tail {β J t E : ℝ} (β0 : 0 ≤ β) (t0 : 0 ≤ t) (E0 : 0 ≤ E)
    (a : Mark L) (sign : Bool) :
    0≤Real.log (strictMass β J t a sign)-Real.log (lowMass β J t E a sign) ∧
      Real.log (strictMass β J t a sign)-Real.log (lowMass β J t E a sign)≤
        (2:ℝ)^(L*L)*Real.exp (-β*E) := by
  rw [strict_split β J t E a sign]
  have r := log_positive_add_bound (low_has_ground (β:=β) (J:=J) t0 E0 a sign)
    (high_nonnegative β J t E a sign)
  exact ⟨r.1,r.2.trans (high_weight_bound β0 t0 a sign)⟩

open Classical Finset C183X C183Dipole in
/-- The actual strict log odds are uniformly approximated over ALL mark words
by the genuine energy-cutoff sector sums. The bound is not volume-uniform. -/
theorem strict_odds_energy_cutoff_bound {β J t E : ℝ} (β0 : 0 ≤ β) (t0 : 0 ≤ t) (E0 : 0 ≤ E)
    (a : Mark L) :
    |actualOdds β J t a-cutOdds β J t E a|≤(2:ℝ)^(L*L)*Real.exp (-β*E) := by
  have p := strict_log_tail (J:=J) β0 t0 E0 a true
  have m := strict_log_tail (J:=J) β0 t0 E0 a false
  rw [actual_odds_normalized,cutOdds,abs_le]
  exact ⟨by linarith [p.1,m.2],by linarith [p.2,m.1]⟩

open Classical Finset C183X C183Dipole in
theorem fixed_energy_cutoff_tends {J t E : ℝ} (t0 : 0 ≤ t) (E0 : 0 < E) (a : Mark L) :
    Filter.Tendsto (fun β : ℝ=>|actualOdds β J t a-cutOdds β J t E a|)
      Filter.atTop (nhds 0) := by
  have b : Filter.Tendsto (fun β : ℝ=>β*E) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_mul_const E0 Filter.tendsto_id
  have h := Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp b)
  have D : Filter.Tendsto (fun β : ℝ=>(2:ℝ)^(L*L)*Real.exp (-β*E)) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def,neg_mul,mul_zero] using h.const_mul ((2:ℝ)^(L*L))
  refine squeeze_zero' (Filter.Eventually.of_forall fun β=>abs_nonneg _) ?_ D
  filter_upwards [Filter.eventually_ge_atTop (0:ℝ)] with β β0
  exact strict_odds_energy_cutoff_bound β0 t0 E0.le a

end
end C183Cold
