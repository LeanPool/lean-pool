/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZXCounterEnvelope

/-! The result is for the usual stationary *flow* relative entropy, even on
a reducible stationary model. Zero stationary masses cause no logarithm
assumptions: stationarity itself propagates positivity along occupied edges. -/

@[expose] public section
noncomputable section
namespace A62U12.Physical
open A62U12.Palm A62U12.Stopped
variable {W M L : Type*} [Fintype W] [Fintype M] [DecidableEq M] [Fintype L]
  {X : M → L → Type*} [∀ m l, Fintype (X m l)] [∀ m l, DecidableEq (X m l)]
  (A : Machine W M L X)
/-- Stationary probability flux along one oriented physical edge. -/
def flow (x y : Site A) := rho A x * physical A x y
/-- Entropy production expressed as the sum of flux times its forward/reverse log ratio. -/
def entropy := ∑ x, ∑ y, flow A x y * affinity (flow A) x y
theorem phys_nonneg (x y : Site A) : 0 ≤ physical A x y := by
  rw [physical_conjugate];
  exact div_nonneg (mul_nonneg (raw_nonneg _ _ _) (pot_pos _ _).le) (pot_pos _ _).le
theorem node_balance (y : Site A) :
    (∑ x, flow A x y) = rho A y * ∑ z, physical A y z := by
  classical
  let v (x : Site A) : ℝ := if x=y then 1 else 0
  have row (x : Site A) : (∑ z, physical A x z*(v z-v x)) =
      physical A x y - (if x=y then ∑ z, physical A x z else 0) := by
    by_cases h : x=y <;> simp [v,h,mul_sub,Finset.sum_sub_distrib,mul_ite]
  have s := stationary_gradient A v
  simp_rw [row] at s
  simp only [mul_sub,Finset.sum_sub_distrib,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,↓reduceIte] at s
  exact sub_eq_zero.mp s

theorem occupied_destination {x y : Site A} (h : 0 < flow A x y) : 0 < rho A y := by
  have p : 0 < rho A y * ∑ z, physical A y z :=
    h.trans_le ((Finset.single_le_sum (s:=Finset.univ) (fun z _ =>
      mul_nonneg (A.pi_nonneg z.1.1 z.1.2 z.2) (phys_nonneg A z y)) (Finset.mem_univ
        x)).trans_eq (node_balance A y))
  exact pos_of_mul_pos_left p (Finset.sum_nonneg fun z _ => phys_nonneg A _ z)

theorem stationary_flow_identity (rev : ∀ x y, 0 < raw A x y → 0 < raw A y x) :
    entropy A = sigma A := by
  let v (x : Site A) := -Real.log (rho A x)
  calc
    _ = flux A (fun x y => affinity (physical A) x y+(v y-v x)) := by
      unfold entropy flux
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _
      rw [←mul_assoc]; change flow A x y * _ = flow A x y * _
      by_cases f : 0 < flow A x y
      · have px : 0 < rho A x := pos_of_mul_pos_left f (phys_nonneg _ _ _)
        have qxy : 0 < physical A x y := pos_of_mul_pos_right f px.le
        have py := occupied_destination A f
        have rawp : 0 < raw A x y := by
          by_contra! nh
          have hz := nh.antisymm (raw_nonneg _ _ _)
          simp [physical_conjugate,hz] at qxy
        have qyx : 0 < physical A y x := by
          rw [physical_conjugate];
          exact div_pos (mul_pos (rev x y rawp) (pot_pos A _)) (pot_pos A _)
        congr 1
        simp only [affinity,flow,v,Real.log_div (mul_pos px qxy).ne' (mul_pos py qyx).ne',
          Real.log_mul px.ne' qxy.ne',Real.log_mul py.ne' qyx.ne',
              Real.log_div qxy.ne' qyx.ne']; ring
      · have zero : flow A x y = 0 := (le_of_not_gt f).antisymm
          (mul_nonneg (A.pi_nonneg _ _ _) (phys_nonneg _ _ _))
        simp only [zero,zero_mul]
    _ = _ := gauge A _ v

theorem probability_cost_certificate {J k C : ℕ} (S : CounterInputs A J k C)
    {Z : Type*} [Fintype Z] (F : Clock Z) (pr : (m : M) → (l : L) → Z → X m l)
    (ha : ∀ m l (v : X m l → ℝ), (∑ z, F.a z * v (pr m l z)) = ∑ i, (A.D m l).a i * v i)
    (hg : ∀ m l (v : X m l → ℝ) z, F.res (v ∘ pr m l) z = (A.D m l).toClock.res v (pr m l z))
    (part : ∀ z, ∑ m, ∑ l, (A.D m l).b (pr m l z) = 1) :
    (∑ x, rho A x) = 1 ∧ (∀ y, ∑ x, flow A x y = rho A y * ∑ z, physical A y z) ∧
    entropy A ≤ Real.log 2 * traffic A + ((25+3*(k:ℝ))*Real.log 2)*((J:ℝ)+1)^2 := by
  have norm := (stationary_palm_certificate A F pr ha hg part).1.1
  refine ⟨?_,node_balance A,?_⟩
  · rw [sum_site]; exact norm
  · rw [stationary_flow_identity A (fun x y => (edge_budget (counter_bounds S) x y).1)]
    exact finite_scale_entropy S
end A62U12.Physical
