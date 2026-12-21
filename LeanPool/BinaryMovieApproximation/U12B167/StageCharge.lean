/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B167.CountedBlock

/-! Every signed term is computed from a directed count on the native
sequential stopped kernels: repeated interior jumps versus the one
color-changing jump. This still does not identify a separate global
Campbell/Palm block sampling or its RN measure under reversal. -/

@[expose] public section
namespace U12B167
open A62U12.Ideal A62U12.Flow U12B164 U12B161 MeasureTheory Set
open A62U12.Path hiding flux
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X) (d : X → Bool)

theorem exit_edge_integrable (x a : Inside d) (e : X) :
    IntegrableOn (fun t=>liveK C d t x a*crossRate C d a e) (Ioi 0) := by
  let accept (i : Inside d) (j : X) : ℝ := if i=a ∧ j=e then 1 else 0
  have pos (i j) : accept i j∈Icc 0 1 := by unfold accept;split <;> norm_num
  have eq (t : ℝ) : successDensity (pointPass C d
    x) accept t=liveK C d t x a*crossRate C d a e := by
    simp only [successDensity,point_age,accept,mul_ite,mul_one,mul_zero]
    have h (i : Inside d) :
        (∑ j,if i=a ∧ j=e then liveK C d t x i*(pointPass C d x).out i j else 0)=
        if i=a then liveK C d t x i*(pointPass C d x).out i e else 0 := by
      by_cases z : i=a <;> simp [z]
    simp only [h,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rfl
  simp_rw [←eq]
  exact gate_integrable _ _ pos

/-- Integrated exit reward for leaving the color region on the specified directed edge. -/
def crossReward (a e : X) (d : X → Bool) (x : X) : ℝ :=
  if ha : d a=true then if hx : d x=true then
    ∫ t in Ioi (0:ℝ),liveK C d t ⟨x,hx⟩ ⟨a,ha⟩*crossRate C d ⟨a,ha⟩ e
  else 0 else 0

theorem true_cross_reward (a : Inside d) (e : X) :
    (∑ x,entry C d x*crossReward C a e d x)=if d e then 0 else flux C a e := by
  have no : (∑ x,if d x then 0 else entry C d x*crossReward C a e d x)=0 := by
    apply Finset.sum_eq_zero
    intro x _
    cases h : d x <;> simp [entry,h]
  rw [←palette_sum d (fun x=>entry C d x*crossReward C a e d x),no,add_zero]
  have z (x : Inside d) : entry C d x*crossReward C a e d x=
      ∫ t in Ioi (0:ℝ),entering C d x*(liveK C d t x a*crossRate C d a e) := by
    simp [entry,crossReward,x.property,a.property,integral_const_mul]
  simp_rw [z]
  rw [←integral_finsetSum (f:=fun (x :
    Inside d) t=>entering C d x*(liveK C d t x a*crossRate C d a e))
    _ (fun x _=>(exit_edge_integrable C d x a e).const_mul _)]
  rw [←complete_cross_edge C d a e]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  simp [palm_row,Finset.sum_mul,mul_assoc]

/-- The one actual color-crossing edge at any subsequent stage has
its full stationary directed flux as expected intensity. -/
theorem exact_stage_cross (n : ℕ) (a : Inside (phase d n)) (e : X) :
    (∑ x,entry C d x*successive C (crossReward C a e) d n x)=
      if (phase d n) e then 0 else flux C a e := by
  rw [each_visit_intensity]
  exact true_cross_reward C (phase d n) a e

theorem internal_signed_expectation (n : ℕ) :
    (∑ a : Inside (phase d n),∑ b : Inside (phase d n),
      (∑ x,entry C d x*successive C (countReward C a b) d n x)*affinityQ C a b)=
      internalHazardCharge C (phase d n) := by
  simp only [exact_stage_count,internalHazardCharge]

theorem cross_signed_expectation (n : ℕ) :
    (∑ a : Inside (phase d n),∑ e : Inside (opp (phase d n)),
      (∑ x,entry C d x*successive C (crossReward C a e) d n x)*affinityQ C a e)=
      ∑ a : Inside (phase d n),∑ e : Inside (opp (phase d n)),term C a e := by
  have h (e : Inside (opp (phase d n))) : phase d n e=false := by
    have eb := e.property
    simpa [opp] using eb
  simp [exact_stage_cross,h,term]

/-- Expected affinity charge of internal jumps at a specified stage of successive color visits. -/
def stageInner (n : ℕ) : ℝ :=
  ∑ a : Inside (phase d n),∑ b : Inside (phase d n),
    (∑ x,entry C d x*successive C (countReward C a b) d n x)*affinityQ C a b

/-- Expected affinity charge of crossing jumps at a specified stage of successive color visits. -/
def stageCross (n : ℕ) : ℝ :=
  ∑ a : Inside (phase d n),∑ e : Inside (opp (phase d n)),
    (∑ x,entry C d x*successive C (crossReward C a e) d n x)*affinityQ C a e

omit [Fintype X] [DecidableEq X] in
theorem double_opp (d : X → Bool) : opp (opp d)=d := by
  funext x
  cases v : d x <;> simp [opp,v]

omit [Fintype X] in
omit [DecidableEq X] in
theorem phase_even [Finite X] (m : ℕ) : phase d (2*m)=d := by
  let : Fintype X := Fintype.ofFinite X
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ]
    change phase (opp (opp d)) (2*m)=d
    rw [double_opp,ih]

omit [DecidableEq X] in
omit [Fintype X] in
theorem phase_odd [Finite X] (m : ℕ) : phase d (2*m+1)=opp d := by
  classical
  let := Fintype.ofFinite X
  exact
    phase_even (opp d) m

theorem counted_inner_pair (m : ℕ) :
    stageInner C d (2 * m) + stageInner C d (2 * m + 1) =
      internalHazardCharge C d + internalHazardCharge C (opp d) := by
  rw [stageInner, stageInner, internal_signed_expectation, internal_signed_expectation,
    phase_even, phase_odd]

theorem counted_cross_pair (m : ℕ) :
    stageCross C d (2*m)+stageCross C d (2*m+1)=crossingEntropy C d := by
  rw [stageCross,stageCross,cross_signed_expectation,cross_signed_expectation,
    phase_even,phase_odd,double_opp,cross_entropy_paired]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun (a : Inside (opp d)) (e : Inside d)=>term C a e)]
  abel

/-- Exact original coefficient on the expected directed jump counts at
all 4k−1 visits and all 4k−2 intervening crossings, plus the original
endpoint correction. This counts genuine microscopic jumps of the
conditional stopped-kernel chain; it is not a claim about the RN
derivative of the full stationary Campbell block. -/
theorem counted_reflected_budget (r0 : 0 < ∑ i : Inside d, entering C d i) (k : ℕ)
    (hk : 1 ≤ k) :
    let j := 2 * k - 1
    (∑ m ∈ Finset.range j,
            (stageInner C d (2 * m) + stageInner C d (2 * m + 1) +
              (stageCross C d (2 * m) + stageCross C d (2 * m + 1)))) +
          stageInner C d (2 * j) +
        endpointCharge C d ≤
      (2 * (k : ℝ)) * dissipation C := by
  intro j
  have jreal : (j : ℝ) = 2 * (k : ℝ) - 1 := by
    dsimp only [j]
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  simp_rw [counted_inner_pair, counted_cross_pair]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, stageInner,
    internal_signed_expectation, phase_even, jreal]
  convert reflected_charge_budget C d r0 k hk using 1
  ring

end
end U12B167
