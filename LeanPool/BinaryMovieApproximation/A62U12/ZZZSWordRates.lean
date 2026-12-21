/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZRCompensatedParity

/-! Every opposite-color pair of microstates communicates by a positive
direct rate. Row escape is exactly 4^(ell+1), not the cost of the full
virtual counter. This also identifies genuine mean traffic, with no loops. -/

@[expose] public section
noncomputable section


namespace A62U12.Family
open A62U12.Flow A62U12.Bridge A62U12.Work A62U12.Palm A62U12.Physical A62U12.Stopped A62U12.Mark
variable (k : ℕ) {a : ℝ} (u : (b : Bool) → Design (alphabet k b) a)
    (J B : ℕ) (ha : 0 < a) (G : ∀ i, Guarantees B J (u i).D (u i).g a)
    (cal : ∀ c j, target (u c).g j = unif (alphabet k c))
local notation "A" => wordMachine k u J B ha G cal
theorem positive_phase_start (B J l : ℕ) (z : states B l) : 0<alpha B l J z := by
  apply Finset.prod_pos;intro i _
  change 0<(1-d (4*J))*(if z i=center B i then 1 else 0)+d (4*J)*(1/(widthN B i+1:ℕ))
  apply add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr (d_one _)) (by split <;> norm_num))
  exact mul_pos (d_pos _) (by positivity)
theorem opposite_micro (x y : Physical.Site A) (h : x.1.1.1 ≠ y.1.1.1) : 0 < physical A x y := by
  let T := appendPerm (2 * k + 1) (Word k)
  have r : 0 < (A).reg x.1.1 y.1.1 := (opposite_support T J x.1.1 y.1.1).mpr (Ne.symm h)
  have st : 0 < Physical.initial A y := positive_phase_start B J y.1.2 y.2
  have sc : 0 < Physical.score A x :=
    mul_pos (by norm_num : 0 < (1 / 2 : ℝ))
      (score_positive B J _ _ ha (G x.1.1.1) _ x.1.2 x.2)
  have c := rawCross_pos A sc st r
  have rawp : 0 < Physical.raw A x y := add_pos_of_nonneg_of_pos (inner_nonneg A x y) c
  rw [physical_conjugate]; exact div_pos (mul_pos rawp (pot_pos A y)) (pot_pos A x)
theorem path_at_most_two (x y : Physical.Site A) :
    0<physical A x y ∨ ∃ z,0<physical A x z ∧ 0<physical A z y := by
  by_cases e : x.1.1.1=y.1.1.1
  · let z : Physical.Site A := ⟨((!x.1.1.1,x.1.1.2),x.1.2),x.2⟩
    have n : x.1.1.1≠(!x.1.1.1) := by cases x.1.1.1 <;> decide
    exact Or.inr ⟨z,opposite_micro k u J B ha G cal x z n,opposite_micro k u J B ha G cal z y
      (e ▸ Ne.symm n)⟩
  · exact Or.inl (opposite_micro k u J B ha G cal x y e)
theorem no_micro_loop (x : Physical.Site A) : physical A x x=0 := by
  have rg : (A).reg x.1.1 x.1.1=0 := by change move _ _ _ _=0;simp [move,cutRow,old]
  simp [physical,Physical.inner,baseInner,q,cross,rg]
theorem mean_genuine : (∑ x, ∑ y, flow A x y) = traffic A + 1 := by
  simp only [flow, physical, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, traffic,
    unit_boundary_traffic]
theorem geometric_escape (n : ℕ) : 1+workPrefix pay n=(4:ℝ)^(n+1) := by
  induction n with
  | zero => norm_num [workPrefix,pay,scale]
  | succ n ih =>
    unfold workPrefix at ih ⊢;
    rw [Finset.sum_range_succ,←add_assoc,ih,pow_succ 4 (n+1),pay,scale];
    ring
theorem exact_escape (hB : 0 < B) (x : Physical.Site A) :
    (∑ y,physical A x y)=(4:ℝ)^(x.1.2.val+1) := by
  rw [←geometric_escape];
  simp only [physical,Finset.sum_add_distrib,total_cross_row,physical_hazard,hazard]
  congr 1;apply concrete_escape;intro i;dsimp [widthN];positivity
end A62U12.Family
