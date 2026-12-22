/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Interval.Neumann

/-! # Neumann eigenfunctions on the unit interval -/

@[expose] public section

open MeasureTheory Set Real
open scoped ContDiff

namespace LiYau.Interval

noncomputable section

/-- The angular frequency of the n-th Neumann cosine mode. -/
def freq (n : ℕ) : ℝ := n * π
/-- The Laplacian eigenvalue governing heat decay of a Neumann mode. -/
def rate (n : ℕ) : ℝ := freq n ^ 2
/-- Evaluate the n-th Neumann cosine mode on the unit interval. -/
def cosine (n : ℕ) (x : ℝ) : ℝ := cos (freq n * x)
/-- The classical spatial derivative of the n-th Neumann cosine mode. -/
def flux (n : ℕ) (x : ℝ) : ℝ := -freq n * sin (freq n * x)

lemma cosine_deriv (n : ℕ) (x : ℝ) : HasDerivAt (cosine n) (flux n x) x := by
  unfold cosine flux
  convert ((hasDerivAt_id' x).const_mul (freq n)).cos using 1
  ring

lemma flux_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (flux n) (-rate n * cosine n x) x := by
  unfold flux rate cosine
  convert (((hasDerivAt_id' x).const_mul (freq n)).sin.const_mul (-freq n)) using 1
  ring

lemma flux_cont (n : ℕ) : Continuous (flux n) :=
  continuous_iff_continuousAt.mpr fun x => (flux_deriv n x).continuousAt

/-- The form-domain lift of a Neumann cosine mode. -/
def mode (n : ℕ) : F := classical _ _ (cosine_deriv n) (flux_cont n)

lemma mode_value (n : ℕ) : ∀ᵐ (x : X) ∂volume, form.j (mode n) x = cosine n x :=
  classical_value _ _ (cosine_deriv n) (flux_cont n)

lemma mode_grad (n : ℕ) : ∀ᵐ (x : X) ∂volume, grad (mode n) x = flux n x :=
  classical_grad _ _ (cosine_deriv n) (flux_cont n)

theorem mode_poisson (n : ℕ) : Poisson (mode n) ((-rate n) • form.j (mode n)) := by
  have hc : ContDiff ℝ 1 (flux n) := by unfold flux; fun_prop
  refine (poisson_iff _ _).mpr ⟨flux n,hc.contDiffOn.absolutelyContinuousOnInterval,
    by simp [flux],by simp [flux,freq,Real.sin_nat_mul_pi],mode_grad n,?_⟩
  filter_upwards [mode_value n,Lp.coeFn_smul (-rate n) (form.j (mode n))] with x hx he
  rw [(flux_deriv n x).deriv,he,Pi.smul_apply,smul_eq_mul,hx]

theorem mode_eigen (n : ℕ) (v : F) :
    form.energy (mode n) v = rate n * form.mass v (mode n) := by
  have h := (form_poisson_iff (mode n) ((-rate n) • mode n)).mpr
    (by rw [map_smul]; exact mode_poisson n) v ⟨univ,isCompact_univ,Subset.rfl,by simp⟩
  rw [map_smul,smul_eq_mul] at h
  linarith

lemma rate_strict : StrictMono rate := by
  intro i j hij
  have h : (i:ℝ) * π < (j:ℝ) * π :=
    mul_lt_mul_of_pos_right (by exact_mod_cast hij) Real.pi_pos
  unfold rate freq
  exact pow_lt_pow_left₀ h (by positivity) (by decide)

theorem mode_orthogonal {m n : ℕ} (hne : m ≠ n) :
    form.mass (mode n) (mode m) = 0 := by
  have h := dirichlet.symm (mode m) (mode n)
  have he : form.mass (mode m) (mode n) = form.mass (mode n) (mode m) :=
    real_inner_comm (form.j (mode n)) (form.j (mode m))
  rw [mode_eigen,mode_eigen,he] at h
  exact (mul_eq_zero.mp (show (rate m - rate n) * form.mass (mode n) (mode m) = 0 by
    rw [sub_mul,h,sub_self])).resolve_left (sub_ne_zero.mpr (rate_strict.injective.ne hne))

lemma mode_mass (m n : ℕ) : form.mass (mode n) (mode m) =
    ∫ x : X, cosine m x * cosine n x := by
  rw [form.mass_eq]
  apply integral_congr_ae
  filter_upwards [mode_value m,mode_value n] with x hx hy
  rw [hx,hy]

theorem mode_norm (n : ℕ) : form.mass (mode n) (mode n) = if n = 0 then 1 else 1/2 := by
  by_cases hn : n = 0
  · subst n
    rw [mode_mass]
    simp [cosine,freq]
  rw [ite_eq_right hn]
  have h := mode_orthogonal (m := 2*n) (n := 0) (by omega)
  rw [mode_mass] at h
  simp only [show cosine 0 = fun _ => 1 by ext; simp [cosine,freq],mul_one] at h
  have hc : Continuous (fun x : X => cosine (2*n) x) := by unfold cosine; fun_prop
  have hi := hc.integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.of_compactSpace _)
  rw [mode_mass]
  calc
    _ = ∫ x : X, (cosine (2*n) x + 1) / 2 := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun x => ?_
      unfold cosine freq
      push_cast
      rw [show 2 * (n:ℝ) * π * x = 2 * (n * π * x) by ring,Real.cos_two_mul]
      ring
    _ = _ := by rw [integral_div,integral_add hi (integrable_const _),h]; simp

theorem mode_ne_zero (n : ℕ) : mode n ≠ 0 := by
  intro h
  have he := mode_norm n
  rw [h,map_zero] at he
  split at he <;> norm_num at he

end
end LiYau.Interval
