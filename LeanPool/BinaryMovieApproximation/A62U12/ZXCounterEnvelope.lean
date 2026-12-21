/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZVRestartBudget
public import LeanPool.BinaryMovieApproximation.A62U12.ZWDyadicInputs

/-! Instantiation interface using primitive S6 probabilities, not estimates on
h, conditioned transition rates or entropy. No reached-work estimate or
physical-window approximation is implicit in the finite-scale theorem. -/

@[expose] public section
noncomputable section
namespace A62U12.Physical
open A62U12.Palm A62U12.Stopped
variable {W M L : Type*} [Fintype W] [Fintype M] [DecidableEq M] [Fintype L]
  {X : M → L → Type*} [∀ m l, Fintype (X m l)] [∀ m l, DecidableEq (X m l)]
  (A : Machine W M L X)

/-- Clock-size, orientation and rate hypotheses used to bound the physical counter. -/
structure CounterInputs (J k C : ℕ) : Prop where
  sizeSlack : 2*(1+C)+1 ≤ 2^k
  oriented : ∃ w : Site A → Site A → ℝ, (∀ x y, 0 ≤ w x y) ∧
    ∀ x y, baseInner A x y = 2*w x y + w y x
  startProduct : ∀ x, ∃ n ≤ J+1, ∃ (N : Fin n → ℕ) (z : Fin n → ℝ),
    (∀ i, 0 < N i) ∧ (∀ i, N i ≤ 2*(2^(4*J)+C)*2^(2*J)+1) ∧
    (∀ i, 0 ≤ z i) ∧ initial A x = ∏ i, ((1-d (4*J))*z i+d (4*J)/(N i:ℝ))
  markMin : ∀ m, d k ≤ A.p m
  scoreProb : ∀ x, score A x ≤ 1
  decisionProduct : ∀ x, ∃ n ≤ J+1, ∃ (z : Fin n → ℝ) (g : M → ℝ) (R : M → M → ℝ),
    (∀ i, 0 ≤ z i) ∧ (∀ m, 0 ≤ g m) ∧ (∀ s t, 0 ≤ R s t) ∧
    1/2 ≤ R (A.mark x.1.1) (A.mark x.1.1) ∧
    score A x = (∏ i, ((1-d (4*J))*z i+d (4*J)/2)) *
      ∑ t, ((1-d (4*J))*g t+d (4*J)*A.p t)*R t (A.mark x.1.1)
  noLoop : ∀ u, A.reg u u=0
  reciprocal : ∀ u v, 0 < A.reg u v → 0 < A.reg v u
  refresh : ∀ u v, 0 < A.reg u v → ∃ old restart : ℝ, 0 ≤ old ∧ d k ≤ restart ∧
    A.reg u v = (1-d J)*old+d J*restart

variable {A} {J k C : ℕ}
theorem primitive_floors (S : CounterInputs A J k C) :
    (∀ x, d ((10*J+k)*(J+1)) ≤ initial A x) ∧
    (∀ x, d ((4*J+1)*(J+2)+k) ≤ score A x) ∧
    (∀ u v, 0 < A.reg u v → d (J+k) ≤ A.reg u v) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨n,hn,N,z,hN,hsize,hz,e⟩ := S.startProduct x
    rw [e]
    apply product_floor hn
    intro i
    exact start_factor_floor J k _ (hN i) ((hsize i).trans
      (width_control J C k S.sizeSlack)) _ (hz i)
  · intro x
    obtain ⟨n,hn,z,g,R,hz,hg,hr,diag,e⟩ := S.decisionProduct x
    rw [e,show (4*J+1)*(J+2)+k = (4*J+1)*(J+1)+(4*J+1+k) by ring,d_add]
    have h := product_floor hn _ (fun i => decision_floor J _ (hz i))
    exact mul_le_mul h (corrected_mark_floor J k _ _ _ _ S.markMin hg hr diag)
      (d_pos _).le ((d_pos _).le.trans h)
  · intro u v h
    obtain ⟨old,s,ho,hs,e⟩ := S.refresh u v h
    rw [e]; exact refreshed_floor _ _ _ _ ho hs

theorem counter_bounds (S : CounterInputs A J k C) :
    Bounds A (Real.log 2) ((((10*J+k)*(J+1) : ℕ):ℝ)*Real.log 2)
      (((((4*J+1)*(J+2)+k) : ℕ):ℝ)*Real.log 2) (((J+k:ℕ):ℝ)*Real.log 2) := by
  obtain ⟨al,bl,rl⟩ := primitive_floors S
  obtain ⟨w,w0,hw⟩ := S.oriented
  have rev (x y : Site A) (h : 0 < baseInner A x y) : 0 < baseInner A y x := by
    rw [hw] at h ⊢; linarith only [h,w0 x y,w0 y x]
  have lg (n : ℕ) (t : ℝ) (h : d n ≤ t) : -((n:ℝ)*Real.log 2) ≤ Real.log t := by
    have := Real.log_le_log (d_pos _) h; rw [d_log,neg_mul] at this; exact this
  refine ⟨S.noLoop,rev,?_,fun x => (d_pos _).trans_le (al x),
    fun x => (d_pos _).trans_le (bl x),S.scoreProb,
    fun x => lg _ _ (al x),fun x => lg _ _ (bl x),S.reciprocal,
    fun u v h => lg _ _ (rl u v h)⟩
  intro x y h
  apply Real.log_le_log (div_pos h (rev x y h))
  apply (div_le_iff₀ (rev x y h)).mpr
  rw [hw,hw]; linarith only [w0 y x]

theorem finite_scale_entropy (S : CounterInputs A J k C) :
    sigma A ≤ Real.log 2 * traffic A + ((25+3*(k:ℝ))*Real.log 2)*((J:ℝ)+1)^2 := by
  have h := stationary_entropy_budget (counter_bounds S)
  have t := mul_le_mul_of_nonneg_right (loss_exponents J k)
    (Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num))
  push_cast at h t
  linarith only [h,t]

theorem dyadic_entropy_from_traffic (S : CounterInputs A J k C) (B : ℝ)
    (work : traffic A ≤ B * (2 : ℝ) ^ J) :
    sigma A ≤ (Real.log 2*B + 3*((25+3*(k:ℝ))*Real.log 2))*(2:ℝ)^J := by
  have h : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  exact dyadic_joint_upper J h (mul_nonneg (by positivity) h) work (finite_scale_entropy S)
end A62U12.Physical
