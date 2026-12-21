/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZIMixedWork
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZKStopFloors

/-! No phase-level entropy or slack hypotheses. The only microscopic inputs
remaining are the explicit register's reciprocal support and refresh floor. -/

@[expose] public section
noncomputable section


namespace A62U12.Family
open A62U12.Palm A62U12.Flow A62U12.Mark A62U12.Work A62U12.Physical A62U12.Stopped
variable {C W : Type*} [Fintype C] [DecidableEq C] [Fintype W]
    {M : C → Type*} [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
variable (B J : ℕ) {a : ℝ} (D : C → Finset ℝ) (g : (i : C) → ℝ → M i → ℝ) (ha : 0 < a)
  (G : ∀ i, Guarantees B J (D i) (g i) a) (low : ∀ i m, a ≤ target (g i) m) (w : C → ℝ)
  (hw : ∀ i, 0 < w i) (R : Register W (Sigma M) (joint w g)) (hB : 0 < B)
  (hg : ∀ i t, Prob (g i t)) (mg : ∀ i m, Measurable (fun t => g i t m))
local notation "A" => combine B J D g ha G low w hw R
theorem base_reciprocal (x y : Physical.Site A) : baseInner A x y≤2*baseInner A y x := by
  rcases x with ⟨s,x⟩;rcases y with ⟨t,y⟩
  by_cases h : s=t
  · subst t;simp only [baseInner,↓reduceDIte]
    exact genuine_reverse_ratio _ _ _ x y
  · simp [baseInner,h,Ne.symm h]
/-- Loop-free register transitions with reversible support and a common floor on positive
probabilities. -/
structure RegFloor {W : Type*} (K : W → W → ℝ) (J k : ℕ) : Prop where
  noLoop : ∀ u, K u u = 0
  rev : ∀ u v, 0 < K u v → 0 < K v u
  floor : ∀ u v, 0 < K u v → d (J + k) ≤ K u v
include hg mg
theorem mixedBounds (sumw : ∑ i, w i = 1) {k S : ℕ} (hsize : B ≤ 2 ^ (4 * J) + S)
    (hs : 2 * (1 + S) + 1 ≤ 2 ^ k) (hmin : ∀ i, d k ≤ w i * a) (reg : RegFloor R.R J k) :
    Bounds A (Real.log 2) ((((10 * J + k) * (J + 1) : ℕ) : ℝ) * Real.log 2)
      (((((4 * J + 1) * (J + 2) + k) : ℕ) : ℝ) * Real.log 2)
      (((J + k : ℕ) : ℝ) * Real.log 2) := by
  have sr (x : Physical.Site A) :=
    scaled_score_bounds B J k (D (R.m x.1.1).1) (g (R.m x.1.1).1) (G _) (hg _) (mg _) (hw _)
      ((Finset.single_le_sum (s := Finset.univ) (fun i _ => (hw i).le)
            (Finset.mem_univ (R.m x.1.1).1)).trans_eq
        sumw)
      (hmin _) (R.m x.1.1).2 x.1.2 x.2
  have al (x : Physical.Site A) := start_lower B J k S hsize hs x.1.2 x.2
  have rev (x y : Physical.Site A) (h : 0 < baseInner A x y) : 0 < baseInner A y x := by
    linarith only [base_reciprocal B J D g ha G low w hw R x y, h]
  have lg (n : ℕ) (t : ℝ) (h : d n ≤ t) : -((n : ℝ) * Real.log 2) ≤ Real.log t := by
    have l := Real.log_le_log (d_pos n) h; rw [d_log, neg_mul] at l; exact l
  refine
    ⟨reg.noLoop, rev, ?_, fun x => (d_pos _).trans_le (al x), fun x =>
      (d_pos _).trans_le (sr x).1, fun x => (sr x).2, fun x => lg _ _ (al x), fun x =>
      lg _ _ (sr x).1, reg.rev, fun u v h => lg _ _ (reg.floor u v h)⟩
  intro x y h; apply Real.log_le_log (div_pos h (rev _ _ h))
  exact (div_le_iff₀ (rev _ _ h)).mpr (base_reciprocal B J D g ha G low w hw R x y)
include hB
theorem mixed_entropy_bound (sumw : ∑ i, w i = 1) {k S : ℕ} (hsize : B ≤ 2 ^ (4 * J) + S)
    (hs : 2 * (1 + S) + 1 ≤ 2 ^ k) (hmin : ∀ i, d k ≤ w i * a) (reg : RegFloor R.R J k) :
    entropy A ≤
      (Real.log 2 * (∑ i, w i * (3 + 36 * (6 * ((D i).card : ℝ) + 1))) +
          3 * ((25 + 3 * (k : ℝ)) * Real.log 2)) *
        (2 : ℝ) ^ J := by
  let U := mixedBounds B J D g ha G low w hw R hg mg sumw hsize hs hmin reg
  have H := stationary_entropy_budget U
  have T :=
    mul_le_mul_of_nonneg_right (loss_exponents J k)
      (Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num))
  have hp : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [stationary_flow_identity A (fun x y => (edge_budget U x y).1)]
  apply
    dyadic_joint_upper J hp (mul_nonneg (by positivity) hp)
      (mixed_traffic_bound B J D g ha G low w hw R hB hg mg sumw)
  push_cast at H T; linarith only [H, T]
end A62U12.Family
