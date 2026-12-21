/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B105.GridProxy

/-! The actual sampled/Poissonized proxy belongs to the repository's native
rival class: occupancy, stationary balance, reciprocal support and strictly
positive exits are all proved, not assumed as modeling conveniences. -/

@[expose] public section
namespace U12B105
open A62U12 A62U12.Flow A62U12.Path A62U12.Ideal Matrix NormedSpace
open scoped Matrix.Norms.Operator ENNReal
noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem ppow_nonneg (P : Mat X) (h : ∀ i j, 0 ≤ P i j) (n : ℕ) (i j : X) :
    0≤(P^n) i j := by
  induction n generalizing i j with
  | zero => by_cases d : i=j <;> simp [d]
  | succ n ih =>
    rw [pow_succ,Matrix.mul_apply]
    exact Finset.sum_nonneg (fun z _=>mul_nonneg (ih _ _) (h _ _))

theorem ppow_reciprocal (P : Mat X) (h : ∀ i j, 0 ≤ P i j)
    (rev : ∀ i j, 0 < P i j → 0 < P j i) (n : ℕ) (i j : X) :
    0 < (P ^ n) i j → 0 < (P ^ n) j i := by
  induction n generalizing i j with
  | zero => by_cases d : i = j <;> simp [d, Ne.symm]
  | succ n ih =>
    intro s
    rw [pow_succ, Matrix.mul_apply] at s
    obtain ⟨z, _, hz⟩ :=
      (Finset.sum_pos_iff_of_nonneg
            (fun z _ => mul_nonneg (ppow_nonneg P h n i z) (h z j))).mp
        s
    have posL : 0 < (P ^ n) i z := by
      by_contra! not
      rw [le_antisymm not (ppow_nonneg P h n i z), zero_mul] at hz
      exact (lt_irrefl _ hz)
    have posR : 0 < P z j := by
      by_contra! not
      rw [le_antisymm not (h z j), mul_zero] at hz
      exact (lt_irrefl _ hz)
    rw [pow_succ', Matrix.mul_apply]
    exact
      (mul_pos (rev z j posR) (ih i z posL)).trans_le
        (Finset.single_le_sum (fun y _ => mul_nonneg (h j y) (ppow_nonneg P h n y i))
          (Finset.mem_univ z))

theorem poisson_positive {u : ℝ} (u0 : 0 < u) (n : ℕ) : 0<poissonW u n := by
  unfold poissonW
  positivity

variable (C : Rival X)

/-- Uniformization rate chosen strictly above the sum of all exit rates. -/
def uniformRate : ℝ := 1+∑ i,exits C i

omit [DecidableEq X] in
theorem uniformRate_dominates (i : X) : exits C i<uniformRate C := by
  have h : exits C i≤∑ j,exits C j :=
    Finset.single_le_sum (fun j _=>(C.live j).le) (Finset.mem_univ i)
  unfold uniformRate
  linarith

omit [DecidableEq X] in
theorem uniformRate_pos : 0<uniformRate C := by
  unfold uniformRate
  have h : 0 ≤ ∑ i, exits C i := Finset.sum_nonneg (fun i _ => (C.live i).le)
  linarith only [h]

/-- Stochastic step matrix formed by rescaling the continuous-time generator. -/
def uniformStep : Mat X := 1+(uniformRate C)⁻¹ • generatorQ C

theorem uniformStep_off {i j : X} (e : i ≠ j) :
    uniformStep C i j=(uniformRate C)⁻¹*C.rate i j := by
  simp [uniformStep,e,generator_entry]

theorem uniformStep_diag (i : X) :
    uniformStep C i i=1-(exits C i)/(uniformRate C) := by
  simp [uniformStep,generator_entry,C.loop,div_eq_mul_inv,mul_comm,sub_eq_add_neg]

theorem uniformStep_nonneg (i j : X) : 0≤uniformStep C i j := by
  by_cases d : i=j
  · subst j
    rw [uniformStep_diag]
    exact sub_nonneg.mpr ((div_le_one (uniformRate_pos C)).mpr (uniformRate_dominates C i).le)
  · rw [uniformStep_off C d]
    exact mul_nonneg (inv_nonneg.mpr (uniformRate_pos C).le) (C.nonneg i j)

theorem uniformStep_reciprocal (i j : X) :
    0<uniformStep C i j→0<uniformStep C j i := by
  by_cases d : i=j
  · subst j; exact id
  · intro h
    rw [uniformStep_off C d] at h
    rw [uniformStep_off C (Ne.symm d)]
    have H : 0<(uniformRate C)⁻¹ := inv_pos.mpr (uniformRate_pos C)
    exact mul_pos H (C.reciprocal i j ((mul_pos_iff_of_pos_left H).mp h))

theorem sampled_uniform_hasSum (h : ℝ) (i j : X) :
    HasSum (fun n=>poissonW (h*uniformRate C) n * (uniformStep C^n) i j)
      (sampledKernel C h i j) := by
  have γ : uniformRate C≠0 := (uniformRate_pos C).ne'
  have d : (h*uniformRate C) • (uniformStep C-1)=h • generatorQ C := by
    rw [uniformStep,add_sub_cancel_left,smul_smul,mul_assoc,mul_inv_cancel₀ γ,mul_one]
  rw [sampledKernel,propM,←d]
  exact shifted_matrix_poisson (uniformStep C) (h*uniformRate C) i j

theorem sampled_positive_iff {h : ℝ} (h0 : 0 < h) (i j : X) :
    0<sampledKernel C h i j ↔ ∃ n,0<(uniformStep C^n) i j := by
  have A := sampled_uniform_hasSum C h i j
  have u := mul_pos h0 (uniformRate_pos C)
  constructor
  · intro z
    by_contra! no
    have all : (fun n=>poissonW (h*uniformRate C) n*(uniformStep C^n) i j)=0 := by
      funext n
      rw [le_antisymm (no n) (ppow_nonneg _ (uniformStep_nonneg C) n i j),mul_zero]
      rfl
    have E := A.tsum_eq
    rw [all] at E
    change (∑' _ : ℕ, (0:ℝ))=_ at E
    rw [tsum_zero] at E
    exact (ne_of_gt z) E.symm
  · rintro ⟨n,z⟩
    rw [←A.tsum_eq]
    exact A.summable.tsum_pos
      (fun m=>mul_nonneg (poisson_positive u m).le (ppow_nonneg _ (uniformStep_nonneg C) m i j))
      n (mul_pos (poisson_positive u n) z)

theorem sampled_support_reciprocal {h : ℝ} (hh : 0 < h) (i j : X)
    (x : 0 < sampledKernel C h i j) : 0<sampledKernel C h j i := by
  obtain ⟨n,p⟩ := (sampled_positive_iff C hh i j).mp x
  exact (sampled_positive_iff C hh j i).mpr ⟨n,ppow_reciprocal _
    (uniformStep_nonneg C) (uniformStep_reciprocal C) n i j p⟩

theorem sampled_preserves_real_edge {h : ℝ} (hh : 0 < h) {i j : X}
    (p : 0 < C.rate i j) : 0<sampledKernel C h i j := by
  have ne : i≠j := fun e=>by subst j; rw [C.loop] at p; exact lt_irrefl _ p
  apply (sampled_positive_iff C hh i j).mpr
  refine ⟨1,?_⟩
  rw [pow_one,uniformStep_off C ne]
  exact mul_pos (inv_pos.mpr (uniformRate_pos C)) p

/-- Rival with the original stationary weights and the Poisson-retimed sampled rates. -/
def retimedRival (h : ℝ) (hh : 0 < h) : Rival X where
  π := C.π
  rate := retimedRate C h
  positive := C.positive
  norm := C.norm
  nonneg := retimed_rate_nonneg C hh
  loop i := by simp [retimedRate]
  live i := by
    obtain ⟨j,_,p⟩ := (Finset.sum_pos_iff_of_nonneg (fun j _=>C.nonneg i j)).mp (C.live i)
    have ne : i≠j := fun he=>by subst j; rw [C.loop] at p; exact lt_irrefl _ p
    have rate : 0<retimedRate C h i j := by
      simp only [retimedRate,ne,ite_false]
      exact div_pos (sampled_preserves_real_edge C hh p) hh
    exact rate.trans_le (Finset.single_le_sum (fun j _=>retimed_rate_nonneg C hh i j)
      (Finset.mem_univ j))
  reciprocal i j p := by
    by_cases d : i=j
    · subst j; exact p
    · simp only [retimedRate,d,Ne.symm d,ite_false] at p ⊢
      exact div_pos (sampled_support_reciprocal C hh i j ((div_pos_iff_of_pos_right hh).mp p)) hh
  stationary i := by
    have b := (retimed_generator_sums C hh i).2
    simp_rw [retimed_generator_entry C hh,mul_sub,mul_ite,mul_zero] at b
    simp only [Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at b
    rw [←Finset.mul_sum]
    exact (sub_eq_zero.mp b).symm

theorem retimed_rival_generator {h : ℝ} (hh : 0 < h) :
    generatorQ (retimedRival C h hh)=retimedGenerator C h := by
  ext i j
  rw [generator_entry,retimed_generator_entry C hh]
  rfl

theorem retimed_rival_transition {h : ℝ} (hh : 0 < h) (t : ℝ) (i j : X) :
    propM (generatorQ (retimedRival C h hh)) t i j =
      ∑' n : ℕ,poissonW (t/h) n*(sampledKernel C h^n) i j := by
  rw [retimed_rival_generator C hh,retimed_transition]
  simp_rw [sampled_kernel_power C h]

end
end U12B105
