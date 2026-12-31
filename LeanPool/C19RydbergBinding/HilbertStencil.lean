/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19RydbergBinding.PathEnergy
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # C19 differences on square-summable fields -/

@[expose] public section

namespace Rydberg.Quiet

open Stage1Native Stage1Native.SharedAction Filter
open scoped BigOperators ComplexConjugate ENNReal Topology
noncomputable section

/-- Square-summable complex fields on the infinite cubic lattice. -/
abbrev L2 := lp (fun _ : CubicSite => ℂ) 2

/-- Real part of the complex Hilbert pairing on lattice fields. -/
def work (u v : L2) : ℝ := (inner ℂ u v).re

theorem work_sum (u v : L2) :
    work u v = ∑' i, (conj (u i) * v i).re := by
  have hs := lp.summable_inner (𝕜 := ℂ) u v
  calc
    work u v = Complex.reCLM (∑' i, inner ℂ (u i) (v i)) := rfl
    _ = ∑' i, Complex.reCLM (inner ℂ (u i) (v i)) := Complex.reCLM.map_tsum hs
    _ = _ := by
      congr with i
      change (v i * conj (u i)).re = _
      rw [mul_comm]

theorem work_add_left (u v t : L2) : work (u + v) t = work u t + work v t := by
  simp [work, inner_add_left]

theorem work_add_right (u v t : L2) : work u (v + t) = work u v + work u t := by
  simp [work, inner_add_right]

theorem work_sub_left (u v t : L2) : work (u - v) t = work u t - work v t := by
  simp [work, inner_sub_left]

theorem work_sub_right (u v t : L2) : work u (v - t) = work u v - work u t := by
  simp [work, inner_sub_right]

theorem work_smul_left (c : ℝ) (u v : L2) : work (c • u) v = c * work u v := by
  let := InnerProductSpace.rclikeToReal ℂ L2
  exact real_inner_smul_left u v c

theorem work_smul_right (c : ℝ) (u v : L2) : work u (c • v) = c * work u v := by
  let := InnerProductSpace.rclikeToReal ℂ L2
  exact real_inner_smul_right u v c

theorem work_comm (u v : L2) : work u v = work v u := by
  exact inner_re_symm (𝕜 := ℂ) u v

theorem work_self (u : L2) : work u u = ‖u‖ ^ 2 := by
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) u).symm

theorem mass_summable (u : L2) : Summable (fun i => Complex.normSq (u i)) := by
  have h := (memℓp_gen_iff (p := 2) (by norm_num)).mp (lp.memℓp u)
  simpa only [Complex.normSq_eq_norm_sq, ENNReal.toReal_ofNat, Real.rpow_two] using h

theorem mass_eq (u : L2) : (∑' i, Complex.normSq (u i)) = ‖u‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) u
  simpa only [Complex.normSq_eq_norm_sq, ENNReal.toReal_ofNat, Real.rpow_two] using h.symm

theorem mass_at_site (u : L2) (i : CubicSite) : Complex.normSq (u i) ≤ ‖u‖ ^ 2 :=
  ((mass_summable u).le_tsum i (fun j _ => Complex.normSq_nonneg (u j))).trans_eq (mass_eq u)

/-- A pointwise uniform bound on a multiplier's squared magnitude. -/
def BoundedField (f : Native.Profile) : Prop := ∃ b ≥ 0, ∀ i, Complex.normSq (f i) ≤ b

/-- Bounded pointwise multiplication on square-summable lattice fields. -/
def multiply (f : Native.Profile) (bounded : BoundedField f) : L2 →ₗ[ℝ] L2 where
  toFun u := ⟨fun i => f i * u i, by
    obtain ⟨b, hb, h⟩ := bounded
    apply (memℓp_gen_iff (p := 2) (by norm_num)).2
    have power := ((mass_summable u).mul_left b).of_nonneg_of_le
      (fun i => Complex.normSq_nonneg (f i * u i)) (fun i => by
        rw [Complex.normSq_mul]
        exact mul_le_mul_of_nonneg_right (h i) (Complex.normSq_nonneg _))
    simpa only [Complex.normSq_eq_norm_sq, ENNReal.toReal_ofNat, Real.rpow_two] using power⟩
  map_add' u v := by apply lp.ext; funext i; exact mul_add (f i) (u i) (v i)
  map_smul' a u := by
    apply lp.ext
    funext i
    change f i * ((a : ℂ) * u i) = (a : ℂ) * (f i * u i)
    ring

@[simp] theorem multiply_apply (f : Native.Profile) (hf : BoundedField f) (u : L2) (i : CubicSite) :
    multiply f hf u i = f i * u i := rfl

theorem multiply_mass_bound (f : Native.Profile) (hf : BoundedField f) (u : L2) (b : ℝ)
    (bound : ∀ i, Complex.normSq (f i) ≤ b) : ‖multiply f hf u‖ ^ 2 ≤ b * ‖u‖ ^ 2 := by
  rw [← mass_eq, ← mass_eq u, ← (mass_summable u).tsum_mul_left]
  apply (mass_summable _).tsum_le_tsum _ ((mass_summable u).mul_left b)
  intro i
  rw [multiply_apply, Complex.normSq_mul]
  exact mul_le_mul_of_nonneg_right (bound i) (Complex.normSq_nonneg _)

theorem multiply_work (f : Native.Profile) (hf : BoundedField f)
    (hg : BoundedField (fun i => conj (f i))) (u v : L2) :
    work (multiply f hf u) v = work u (multiply (fun i => conj (f i)) hg v) := by
  rw [work_sum, work_sum]
  congr with i
  simp only [multiply_apply, map_mul]
  congr 1
  ring

private theorem reverse_twice (d : C19Neighbor) : c19Reverse (c19Reverse d) = d := by
  fin_cases d <;> rfl

private theorem reverse_weight (d : C19Neighbor) : c19Weight (c19Reverse d) = c19Weight d := by
  fin_cases d <;> rfl

/-- Translation of a cubic site by an integer offset. -/
def translateSite (d : C19Neighbor) : CubicSite ≃ CubicSite where
  toFun i := infiniteGeometry.neighbor i d
  invFun i := infiniteGeometry.neighbor i (c19Reverse d)
  left_inv i := infiniteGeometry.neighbor_reverse i d
  right_inv i := by
    simpa only [reverse_twice] using infiniteGeometry.neighbor_reverse i (c19Reverse d)

@[simp] theorem translate_site_apply (d : C19Neighbor) (i : CubicSite) :
    translateSite d i = infiniteGeometry.neighbor i d := rfl

@[simp] theorem translate_site_symm_apply (d : C19Neighbor) (i : CubicSite) :
    (translateSite d).symm i = infiniteGeometry.neighbor i (c19Reverse d) := rfl

/-- Translation of a square-summable field by one lattice offset. -/
def shift (d : C19Neighbor) : L2 →ₗ[ℝ] L2 where
  toFun u := ⟨fun i => u (translateSite d i), by
    apply (memℓp_gen_iff (p := 2) (by norm_num)).2
    simpa only [Complex.normSq_eq_norm_sq, ENNReal.toReal_ofNat, Real.rpow_two, Function.comp_def]
      using (translateSite d).summable_iff.mpr (mass_summable u)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem shift_apply (u : L2) (d : C19Neighbor) (i : CubicSite) :
    shift d u i = u (infiniteGeometry.neighbor i d) := rfl

theorem shift_work (d : C19Neighbor) (u v : L2) :
    work (shift d u) v = work u (shift (c19Reverse d) v) := by
  rw [work_sum, work_sum]
  let f : CubicSite → ℝ := fun i => (conj (u i) * v ((translateSite d).symm i)).re
  have hs := (translateSite d).tsum_eq f
  simpa only [Function.comp_def, f, Equiv.symm_apply_apply, shift_apply,
    translate_site_apply, translate_site_symm_apply, infiniteGeometry.neighbor_reverse] using hs

theorem shift_normSq (d : C19Neighbor) (u : L2) : ‖shift d u‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [← mass_eq, ← mass_eq u]
  exact (translateSite d).tsum_eq (fun i => Complex.normSq (u i))

/-- Forward lattice difference in a chosen offset. -/
def delta (d : C19Neighbor) : L2 →ₗ[ℝ] L2 := shift d - LinearMap.id

/-- The full weighted face-and-edge C19 difference operator on square-summable fields. -/
def stencilOp : L2 →ₗ[ℝ] L2 :=
  ∑ d : C19Neighbor, c19Weight d • (LinearMap.id - shift d)

theorem stencil_op_native (u : L2) (i : CubicSite) : stencilOp u i = Native.stencil u i := by
  unfold stencilOp Native.stencil scalarC19Laplacian
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
    FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sub,
    Pi.sub_apply, shift_apply, Complex.real_smul]

/-- Quadratic bond energy of the unperturbed regulator spring. -/
def springWork (u v : L2) := ∑ d : C19Neighbor, c19Weight d * work (delta d u) (delta d v)

private theorem shift_pair_sum (u v : L2) :
    (∑ d : C19Neighbor, c19Weight d * work (shift d u) v) =
      ∑ d : C19Neighbor, c19Weight d * work u (shift d v) := by
  let e : C19Neighbor ≃ C19Neighbor :=
    ⟨c19Reverse, c19Reverse, reverse_twice, reverse_twice⟩
  calc
    _ = ∑ d : C19Neighbor, c19Weight (e d) * work (shift (e d) u) v :=
      (e.sum_comp (fun d => c19Weight d * work (shift d u) v)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d _
      change c19Weight (c19Reverse d) * work (shift (c19Reverse d) u) v = _
      rw [reverse_weight, shift_work, reverse_twice]

/-- The directed area and spring factors of two are preserved in
the exact whole-lattice pairing. -/
theorem spring_work_eq_stencil (u v : L2) : springWork u v = 2 * work (stencilOp u) v := by
  have fixed (d : C19Neighbor) :
      work (shift d u) (shift d v) = work u v := by
    rw [shift_work]
    congr 1
    apply lp.ext
    funext i
    simp only [shift_apply]
    exact congrArg (fun j => v j) (by
      simpa only [reverse_twice] using infiniteGeometry.neighbor_reverse i (c19Reverse d))
  have commutes : work (stencilOp u) v =
      ∑ d : C19Neighbor, c19Weight d * (work u v - work (shift d u) v) := by
    unfold stencilOp
    rw [LinearMap.sum_apply]
    have sumWork (s : Finset C19Neighbor) :
        work (∑ d ∈ s, (c19Weight d • ((LinearMap.id - shift d) : L2 →ₗ[ℝ] L2)) u) v =
          ∑ d ∈ s, c19Weight d * (work u v - work (shift d u) v) := by
      classical
      induction s using Finset.induction_on with
      | empty => simp [work]
      | insert d s hd ih =>
        rw [Finset.sum_insert hd, Finset.sum_insert hd, work_add_left, ih]
        simp only [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
          work_smul_left, work_sub_left]
    exact sumWork Finset.univ
  rw [commutes]
  unfold springWork delta
  simp only [LinearMap.sub_apply, LinearMap.id_apply, work_sub_left, work_sub_right, fixed]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [shift_pair_sum u v]
  ring

theorem spring_diagonal (u : L2) :
    springWork u u = ∑ d : C19Neighbor, c19Weight d * ‖delta d u‖ ^ 2 := by
  simp only [springWork, work_self]

theorem spring_nonnegative (u : L2) : 0 ≤ springWork u u := by
  rw [spring_diagonal]
  exact Finset.sum_nonneg fun d _ =>
    mul_nonneg (LeanDirac.c19_weight_positive d).le (sq_nonneg _)

private theorem directed_form_eq (u : L2) (sites : Finset CubicSite) :
    directedBondForm u sites =
      ∑ d : C19Neighbor, c19Weight d * (∑ i ∈ sites, Complex.normSq (delta d u i)) := by
  unfold directedBondForm
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, Complex.normSq_eq_norm_sq, delta, LinearMap.sub_apply,
    LinearMap.id_apply, FunLike.coe_sub, Pi.sub_apply, shift_apply]

theorem directed_form_le_spring (u : L2) (sites : Finset CubicSite) :
    directedBondForm u sites ≤ springWork u u := by
  rw [directed_form_eq, spring_diagonal]
  exact Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left
    (((mass_summable (delta d u)).sum_le_tsum sites (fun i _ => Complex.normSq_nonneg _)).trans_eq
      (mass_eq (delta d u))) (by exact (LeanDirac.c19_weight_positive _).le)

theorem directed_form_limit (u : L2) :
    Tendsto (directedBondForm u) atTop (𝓝 (springWork u u)) := by
  change Tendsto (fun sites => directedBondForm u sites) atTop _
  simp_rw [directed_form_eq, spring_diagonal]
  apply tendsto_finsetSum Finset.univ
  intro d _
  rw [← mass_eq]
  exact ((mass_summable (delta d u)).hasSum).const_mul _

theorem spring_upper (u : L2) : springWork u u ≤ 96 * ‖u‖ ^ 2 := by
  rw [← mass_eq]
  exact le_of_tendsto (directed_form_limit u)
    (Eventually.of_forall fun sites => directed_bond_form_upper_bound u sites (mass_summable u))

end
end Rydberg.Quiet
