/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22V.LaguerreMatrixElements

/-! Entire extension of precisely the accepted generating-function Laguerre modes.
An explicit derivative recursion in the generating coordinate proves entireness
in the independent physical coordinate; a uniform, variable-radius Cauchy
estimate retains the small factor r/(1-r) in the growth exponent. -/

@[expose] public section
noncomputable section
namespace U22P
open Complex U22V.Laguerre Filter Metric Set
open scoped Topology

/-- Generalized Laguerre generating kernel in `w` with parameter `m`. -/
def laguerreGenerator (m : ℕ) (u w : ℂ) :=
  (1-w)⁻¹^(m+1) * Complex.exp (-u * (w/(1-w)))

/-- The `n`-th derivative of the generating kernel in `w`, evaluated at zero. -/
def laguerreJetAtZero (n m : ℕ) (u :
    ℂ) := iteratedDeriv n (laguerreGenerator m u) 0

private theorem ker_deriv (m : ℕ) (u w : ℂ) (hw : 1 - w ≠ 0) :
    deriv (laguerreGenerator m
        u) w = ((m+1:ℕ):ℂ)*laguerreGenerator (m+1) u w -
        u*laguerreGenerator (m+2) u w := by
  have hi := hasDerivAt_id w
  have hd : HasDerivAt (fun z : ℂ => 1 - z) (-1) w := by
    simpa using (hasDerivAt_const w (1 : ℂ)).fun_sub (hasDerivAt_id' w)
  have hA := (hd.inv hw).pow (m+1)
  have hB := ((hi.div hd hw).const_mul (-u)).cexp
  have h := (hA.mul hB).deriv
  change deriv (fun z : ℂ => (1-z)⁻¹^(m+1) * cexp (-u*(z/(1-z)))) w = _ at h
  rw [show deriv (laguerreGenerator m u) w = _ from h]
  unfold laguerreGenerator
  simp only [Pi.pow_apply, Pi.inv_apply,Pi.div_apply,id_eq,Nat.add_sub_cancel, Nat.cast_add,
      Nat.cast_one,pow_succ]
  field_simp [hw]
  ring

private theorem jet_succ (n m : ℕ) (u : ℂ) :
    laguerreJetAtZero (n+1) m u = ((m+1:ℕ):ℂ) *
        laguerreJetAtZero n (m+1) u - u *
        laguerreJetAtZero n (m+2) u := by
  have hev : deriv (laguerreGenerator m u) =ᶠ[𝓝
      0] fun w => ((m+1:ℕ):ℂ) * laguerreGenerator (m+1) u w - u *
      laguerreGenerator (m+2) u w := by
    filter_upwards [eventually_ne_nhds (show (0:ℂ) ≠ 1 by norm_num)] with w hw
    exact ker_deriv m u w (sub_ne_zero.mpr hw.symm)
  have hc (v : ℂ) (l : ℕ) : ContDiffAt ℂ n (fun w => v * laguerreGenerator
      l u w) 0 := by
    unfold laguerreGenerator
    fun_prop (disch := norm_num)
  unfold laguerreJetAtZero
  rw [iteratedDeriv_succ', hev.iteratedDeriv_eq n, iteratedDeriv_fun_sub (hc _ _) (hc _ _),
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]

private theorem jet_entire (n m : ℕ) : Differentiable ℂ (laguerreJetAtZero
    n m) := by
  induction n generalizing m with
  | zero =>
    have h : laguerreJetAtZero 0 m = fun _ : ℂ => 1 := by
      ext
      simp [laguerreJetAtZero, laguerreGenerator]
    rw [h]
    exact differentiable_const _
  | succ n ih =>
    simp_rw [show laguerreJetAtZero (n+1) m = _ from funext (jet_succ n m)]
    exact ((ih (m+1)).const_mul _).sub (differentiable_id.mul (ih (m+2)))

/-- Entire extension of the ordinary Laguerre polynomial of degree `j`. -/
def entireLag (j : ℕ) (u : ℂ) := laguerreJetAtZero j 0 u / (j.factorial : ℂ)

theorem entireLag_real (j : ℕ) (u : ℝ) : entireLag j u = ordinary j u := by
  have he : laguerreGenerator 0 (u:ℂ) = gen u := by
    funext w; simp [laguerreGenerator,gen]
  simp only [entireLag,laguerreJetAtZero,ordinary,he]

theorem entireLag_differentiable (j : ℕ) : Differentiable ℂ (entireLag j) :=
  (jet_entire j 0).div_const _

theorem entireLag_bound (j : ℕ) (u : ℂ) {r : ℝ} (hr : 0 < r) (h1 : r < 1) :
    ‖entireLag j u‖ ≤ ((1-r)⁻¹ * Real.exp (‖u‖*(r/(1-r)))) / r^j := by
  have hs {w : ℂ} (hw : ‖w‖ ≤ r) : 1-r ≤ ‖(1:ℂ)-w‖ := by
    have h := norm_sub_norm_le (1:ℂ) w
    simp only [norm_one] at h
    linarith
  have hh : DifferentiableOn ℂ (laguerreGenerator 0 u) (closedBall 0 r) := by
    intro w hw
    have hl := hs (w:=w) (by simpa [mem_closedBall] using hw)
    have hn : 1-w ≠ 0 := fun e => by rw [e,norm_zero] at hl; linarith
    unfold laguerreGenerator
    fun_prop
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr
    ((hh.mono closure_ball_subset_closedBall).diffContOnCl) (C:=(1-r)⁻¹*Real.exp
        (‖u‖*(r/(1-r)))) (by
      intro w hw
      have he : ‖w‖ = r := by simpa [mem_sphere] using hw
      have hl := hs he.le
      have hp : 0 < ‖(1:ℂ)-w‖ := lt_of_lt_of_le (sub_pos.mpr h1) hl
      have hf : ‖w/(1-w)‖ ≤ r/(1-r) := by
        rw [norm_div,he]
        exact div_le_div_of_nonneg_left hr.le (sub_pos.mpr h1) hl
      simp only [laguerreGenerator,Nat.zero_add,pow_one,norm_mul,norm_inv,
          Complex.norm_exp]
      apply mul_le_mul (inv_anti₀ (sub_pos.mpr h1) hl) _ (Real.exp_pos _).le
        (inv_nonneg.mpr (sub_nonneg.mpr h1.le))
      apply Real.exp_le_exp.mpr
      apply (Complex.re_le_norm _).trans
      rw [norm_mul,norm_neg]
      exact mul_le_mul_of_nonneg_left hf (norm_nonneg _))
  have hj : 0 < (j.factorial:ℝ) := by exact_mod_cast j.factorial_pos
  rw [entireLag,laguerreJetAtZero,norm_div,
      show ‖(j.factorial:ℂ)‖=(j.factorial:ℝ) by simp,div_le_iff₀ hj]
  convert h using 1
  ring

end U22P
