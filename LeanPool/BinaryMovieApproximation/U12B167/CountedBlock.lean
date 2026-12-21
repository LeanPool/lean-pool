/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B167.VisitChain

/-! Applying the true counted-jump identity at an arbitrary visit in
a finite chronological stopped-kernel block. Neither prefix nor
suffix is discarded by a renewal or independence assumption. -/

@[expose] public section
namespace U12B167
open A62U12.Ideal A62U12.Flow U12B164 U12B161 MeasureTheory Set
open A62U12.Path hiding flux
open scoped Topology
noncomputable section




variable {X : Type*} [Fintype X] [DecidableEq X] (C : Rival X)

omit [DecidableEq X] in
theorem successor_active (d : X → Bool) (j : Inside d) (e : X)
    (h : 0 < crossRate C d j e) : isActive C (opp d) e := by
  have eh : d e=false := by
    cases hv : d e <;> simp_all [crossRate]
  have er : opp d e=true := by simp [opp,eh]
  have hq : 0<C.rate j e := by simpa [eh,crossRate] using h
  have le : C.rate e j≤totalExit C (opp d) ⟨e,er⟩ := by
    have hv := Finset.single_le_sum (s:=Finset.univ)
      (f:=fun x=>if opp d x then 0 else C.rate e x)
      (fun x _=>by split <;> first | exact le_rfl | exact C.nonneg _ _) (Finset.mem_univ (j:X))
    simpa [totalExit,opp,j.property] using hv
  exact ⟨er,.boundary _ ((C.reciprocal _ _ hq).trans_le le)⟩

theorem suffix_exit_weight (d : X → Bool) (j : Inside d) (n : ℕ) :
    outPay C d (successive C (fun _ _=>1) (opp d) n) j=outPay C d (fun _=>1) j := by
  unfold outPay
  apply Finset.sum_congr rfl
  intro e _
  change crossRate C d j e*successive C (fun _ _=>1) (opp d) n e=crossRate C d j e*1
  by_cases h : 0<crossRate C d j e
  · rw [complete_suffix C (opp d) e (successor_active C d j e h) n]
  · rw [(le_of_not_gt h).antisymm (crossRate_nonneg C d j e),zero_mul,zero_mul]

/-- Integrating out all later complete visits leaves the density of each
actual microscopic stopped record unchanged. The final successor's
state is passed to the continuation before that continuation is integrated. -/
theorem suffix_route_mass (d : X → Bool) (x : Inside d) (n : ℕ) (r : ℝ)
    (ls : List (ℝ × Inside d)) :
    silentRoute C d (successive C (fun _ _=>1) (opp d) n) r x ls=
      silentRoute C d (fun _=>1) r x ls := by
  induction ls generalizing x with
  | nil => simp only [silentRoute,suffix_exit_weight C d _ n]
  | cons a ls ih =>
    rcases a with ⟨s,w⟩
    simp only [silentRoute,ih]

theorem count_density_cont (d : X → Bool) (a b x : Inside d) :
    Continuous (countDensity C d a b x) :=
  (scan d x (outPay C d (fun _=>1))).continuous.comp (continuous_prop _)

theorem weighted_count_integrable (d : X → Bool) (a b x : Inside d) :
    IntegrableOn (fun t=>entering C d x*countDensity C d a b x t) (Ioi 0) := by
  apply (palm_count_integrable C d a b).mono'
    ((continuous_const.mul (count_density_cont C d a b x)).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
  change ‖entering C d x*countDensity C d a b x t‖≤palmCount C d a b t
  rw [Real.norm_of_nonneg (mul_nonneg (entering_nonneg C d x) (count_density_nn C d a b x ht.le))]
  exact Finset.single_le_sum (f:=fun y=>entering C d y*countDensity C d a b y t)
    (fun y _=>mul_nonneg (entering_nonneg C d y)
      (count_density_nn C d a b y ht.le)) (Finset.mem_univ x)

/-- Integrated edge-count reward from a starting state, zero unless both endpoints and start are
inside. -/
def countReward (a b : X) (d : X → Bool) (i : X) : ℝ :=
  if ha : d a=true then if hb : d b=true then if hi : d i=true then
    ∫ t in Ioi (0:ℝ), countDensity C d ⟨a,ha⟩ ⟨b,hb⟩ ⟨i,hi⟩ t
  else 0 else 0 else 0

theorem actual_count_reward (d : X → Bool) (a b : Inside d) :
    (∑ i,entry C d i*countReward C a b d i)=occ C d a*C.rate a b := by
  have no : (∑ i,if d i then 0 else entry C d i*countReward C a b d i)=0 := by
    apply Finset.sum_eq_zero
    intro i _
    cases h : d i <;> simp [h,entry]
  rw [←palette_sum d (fun i=>entry C d i*countReward C a b d i),no,add_zero]
  have p (x : Inside d) : entry C d x*countReward C a b d x=
      ∫ t in Ioi (0:ℝ),entering C d x*countDensity C d a b x t := by
    simp [entry,countReward,a.property,b.property,x.property,integral_const_mul]
  simp_rw [p]
  rw [←integral_finsetSum _ (fun x _=>weighted_count_integrable C d a b x)]
  exact palm_count_integral C d a b

/-- Count at a specified visit after any finite prefix. Its real
expectation under the exact sequential stopped kernels equals the
stationary crossing-active directed flux, in unnormalized intensity
units. The remainder after that visit has unit conditional mass by
`suffix_route_mass`, not by an independence assumption. -/
theorem exact_stage_count (d : X → Bool) (n : ℕ)
    (a b : Inside (phase d n)) :
    (∑ i,entry C d i*successive C (countReward C a b) d n i)=
      occ C (phase d n) a*C.rate a b := by
  rw [each_visit_intensity]
  exact actual_count_reward C (phase d n) a b

end
end U12B167
