/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.Toolkit.Hypercube.MajorityIsStablest.KernelBounds
public import LeanPool.SumOfSquares.Toolkit.Hypercube.MajorityIsStablest.Means
public import Mathlib.Algebra.Group.ForwardDiff

/-!
# Borell's function on a grid

The values `c k l = J_t(xₖ, xₗ)` of Borell's function at the grid points `xₖ = a + k h`,
`h = L/N`, `L = 1 - 2a`, of the box `[a, 1 - a]` (`SoS.MIS.kernelGrid`), and their finite
differences. With `D = 1/(a (1 - t))`:

* second differences in one index are at least `h² (-J_xx) exp(-2hD)` at each of the three
  points they use (`SoS.MIS.neg_fdx_two_kernelGrid_ge`, `SoS.MIS.neg_fdy_two_kernelGrid_ge`),
  since `-J_xx` changes by at most the factor `exp(D |Δx|)`;
* mixed differences lie in `[0, h² J_xy exp(2hD)]` at each corner of their cell
  (`SoS.MIS.fdx_fdy_kernelGrid_mem`);
* fourth differences `Δ_x^j Δ_y^{4-j} c` are at most `h⁴` times the bounds on the fourth
  derivatives (`SoS.MIS.abs_fdx_fdy_kernelGrid_le`), by the mean value theorem in each variable.

Together with the Hessian identity `J_xx(x, y) J_xx(y, x) = t² J_xy(x, y)²`, the coefficients
of the Hessian of the tensor Bernstein polynomial satisfy `q² B_tilde² ≤ Ã C_tilde` once
`q exp(2hD) ≤ (1 - 1/N) exp(-2hD) t` (`SoS.MIS.hess_kernelGrid`): the polynomial is concave
along the correlation-`q` Hessian although `J_t` has correlation `t > q`.
-/

@[expose] public section

namespace SoS

namespace MIS

open Set SoS.Gaussian.Borell

/-- The values `J_t(xₖ, xₗ)` of Borell's function on the grid of `[a, 1 - a]` with `N` steps. -/
noncomputable def kernelGrid (t a : ℝ) (N : ℕ) : ℕ → ℕ → ℝ :=
  fun k l ↦ kernel t (grid a (1 - 2 * a) N k) (grid a (1 - 2 * a) N l)

/-- The bounds on the fourth derivatives `∂_x^j ∂_y^{4-j} J_t`, `j = 0, …, 4`. -/
noncomputable def bound4 (t a : ℝ) (j : ℕ) : ℝ :=
  if j = 2 then bound22 t a else if j = 1 ∨ j = 3 then bound31 t a else bound40 t a

variable {t a : ℝ} {N : ℕ}

/-! ### Forward differences and the mean value theorem -/

/-- The mean value theorem for a forward difference: `Δ_h f(x) = h f'(ξ)` for some
`ξ ∈ [x, x + h]`. -/
private theorem exists_fwdDiff_eq {f f' : ℝ → ℝ} {h x : ℝ} (hh : 0 < h)
    (hf : ∀ y ∈ Icc x (x + h), HasDerivAt f (f' y) y) :
    ∃ ξ ∈ Icc x (x + h), fwdDiff h f x = h * f' ξ := by
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope f f' (by linarith : x < x + h)
    (fun y hy ↦ (hf y hy).continuousAt.continuousWithinAt)
    (fun y hy ↦ hf y (Ioo_subset_Icc_self hy))
  refine ⟨ξ, Ioo_subset_Icc_self hξ, ?_⟩
  change f (x + h) - f x = _
  rw [hξe, add_sub_cancel_left]
  field_simp

/-- The iterated mean value theorem: if `gᵢ₊₁` is the derivative of `gᵢ` on `[x, x + m h]` for
`i < m`, then `Δ_h^m g₀(x) = h^m g_m(ξ)` for some `ξ ∈ [x, x + m h]`. -/
private theorem exists_fwdDiff_iter_eq {g : ℕ → ℝ → ℝ} {h x : ℝ} (hh : 0 < h) (m : ℕ)
    (hg : ∀ i < m, ∀ y ∈ Icc x (x + m * h), HasDerivAt (g i) (g (i + 1) y) y) :
    ∃ ξ ∈ Icc x (x + m * h), (fwdDiff h)^[m] (g 0) x = h ^ m * g m ξ := by
  induction m generalizing g with
  | zero => exact ⟨x, by simp, by simp⟩
  | succ m ih =>
    have hmem : ∀ y ∈ Icc x (x + m * h),
        y ∈ Icc x (x + (m + 1 : ℕ) * h) ∧ y + h ∈ Icc x (x + (m + 1 : ℕ) * h) := by
      intro y hy
      push_cast
      exact ⟨⟨hy.1, by linarith [hy.2]⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
    obtain ⟨ξ, hξ, hξe⟩ := ih (g := fun i y ↦ g i (y + h) - g i y) fun i hi y hy ↦
      ((hg i (by omega) _ (hmem y hy).2).comp_add_const y h).sub
        (hg i (by omega) y (hmem y hy).1)
    have hsub : Icc ξ (ξ + h) ⊆ Icc x (x + (m + 1 : ℕ) * h) := fun y hy ↦
      ⟨(hmem ξ hξ).1.1.trans hy.1, hy.2.trans (hmem ξ hξ).2.2⟩
    obtain ⟨η, hη, hηe⟩ := exists_fwdDiff_eq hh fun y hy ↦ hg m (by omega) y (hsub hy)
    refine ⟨η, hsub hη, ?_⟩
    rw [Function.iterate_succ_apply]
    refine hξe.trans ?_
    change h ^ m * fwdDiff h (g m) ξ = _
    rw [hηe, pow_succ, mul_assoc]

/-- `x ↦ Δ_h^m F(x, ·)(y)` has the derivative `Δ_h^m F'(x, ·)(y)` when `F'(x, y')` is the
derivative of `F(·, y')` at `x` for `y' ∈ [y, y + m h]`. -/
private theorem hasDerivAt_fwdDiff_iter {F F' : ℝ → ℝ → ℝ} {h x y : ℝ} (hh : 0 ≤ h) (m : ℕ)
    (hF : ∀ y' ∈ Icc y (y + m * h), HasDerivAt (fun x' ↦ F x' y') (F' x y') x) :
    HasDerivAt (fun x' ↦ (fwdDiff h)^[m] (F x') y) ((fwdDiff h)^[m] (F' x) y) x := by
  induction m generalizing F F' with
  | zero => exact hF y (by simp)
  | succ m ih =>
    have hmem : ∀ y' ∈ Icc y (y + m * h),
        y' ∈ Icc y (y + (m + 1 : ℕ) * h) ∧ y' + h ∈ Icc y (y + (m + 1 : ℕ) * h) := by
      intro y' hy'
      push_cast
      exact ⟨⟨hy'.1, by linarith [hy'.2]⟩, ⟨by linarith [hy'.1], by linarith [hy'.2]⟩⟩
    simp only [Function.iterate_succ_apply]
    exact ih (F := fun x' y' ↦ F x' (y' + h) - F x' y')
      (F' := fun x' y' ↦ F' x' (y' + h) - F' x' y')
      fun y' hy' ↦ (hF _ (hmem y' hy').2).sub (hF y' (hmem y' hy').1)

/-! ### Finite differences of sampled functions -/

private theorem fdy_iter_eq (F : ℝ → ℝ → ℝ) (a h : ℝ) (m : ℕ) :
    fdy^[m] (fun k l : ℕ ↦ F (a + k * h) (a + l * h)) =
      fun k l : ℕ ↦ (fwdDiff h)^[m] (F (a + k * h)) (a + l * h) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    funext k l
    rw [Function.iterate_succ_apply']
    simp only [fdy, fwdDiff, Nat.cast_succ, add_mul, one_mul, add_assoc]

private theorem fdx_iter_eq (G : ℝ → ℝ → ℝ) (a h : ℝ) (j : ℕ) :
    fdx^[j] (fun k l : ℕ ↦ G (a + k * h) (a + l * h)) =
      fun k l : ℕ ↦ (fwdDiff h)^[j] (fun x ↦ G x (a + l * h)) (a + k * h) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    funext k l
    rw [Function.iterate_succ_apply']
    simp only [fdx, fwdDiff, Nat.cast_succ, add_mul, one_mul, add_assoc]

/-- The finite differences of grid values `c k l = F(a + k h, a + l h)` are the finite
differences of `F` with step `h`. -/
private theorem fdx_iter_fdy_iter_eq (F : ℝ → ℝ → ℝ) (a h : ℝ) (j m k l : ℕ) :
    (fdx^[j] (fdy^[m] fun k l : ℕ ↦ F (a + k * h) (a + l * h))) k l =
      (fwdDiff h)^[j] (fun x ↦ (fwdDiff h)^[m] (F x) (a + l * h)) (a + k * h) := by
  rw [fdy_iter_eq]
  exact congrFun (congrFun (fdx_iter_eq (fun x y ↦ (fwdDiff h)^[m] (F x) y) a h j) k) l

/-- For symmetric grid values, `Δ_x^j Δ_y^m c (k, l) = Δ_x^m Δ_y^j c (l, k)`. -/
private theorem fdx_iter_fdy_iter_swap {c : ℕ → ℕ → ℝ} (hc : ∀ k l, c k l = c l k) (j m k l : ℕ) :
    (fdx^[j] (fdy^[m] c)) k l = (fdx^[m] (fdy^[j] c)) l k := by
  let T : (ℕ → ℕ → ℝ) → ℕ → ℕ → ℝ := fun c k l ↦ c l k
  have hx : Function.Semiconj T fdy fdx := fun _ ↦ rfl
  have hy : Function.Semiconj T fdx fdy := fun _ ↦ rfl
  have hcomm : Function.Commute fdx fdy := fun c ↦ by
    funext k l
    simp only [fdx, fdy]
    ring
  have hTc : T c = c := by
    funext k l
    exact hc l k
  have h1 : fdy^[m] c = T (fdx^[m] c) := by
    have := (hy.iterate_right m) c
    rw [hTc] at this
    exact this.symm
  have h2 : fdx^[j] (T (fdx^[m] c)) = T (fdy^[j] (fdx^[m] c)) := ((hx.iterate_right j) _).symm
  rw [h1, h2, ← (hcomm.iterate_iterate m j) c]

/-! ### The grid -/

private theorem step_pos (ha : a ∈ Ioo (0 : ℝ) (1 / 2)) (hN : 1 ≤ N) : 0 < (1 - 2 * a) /
    (N : ℝ) := by
  have : (1 : ℝ) ≤ N := by exact_mod_cast hN
  apply div_pos <;> linarith [ha.2]

private theorem grid_eq (a : ℝ) (N k : ℕ) : grid a (1 - 2 * a) N k = a + k * ((1 - 2 * a) / N) := by
  rw [grid, mul_div_assoc]

private theorem Icc_subset_box (ha : a ∈ Ioo (0 : ℝ) (1 / 2)) (hN : 1 ≤ N) {k j : ℕ}
    (hkj : k + j ≤ N) :
    Icc (a + k * ((1 - 2 * a) / N)) (a + k * ((1 - 2 * a) / N) + j * ((1 - 2 * a) / N)) ⊆
      Icc a (1 - a) := by
  have hh := step_pos ha hN
  have hN' : (N : ℝ) * ((1 - 2 * a) / N) = 1 - 2 * a := by
    have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have hkj' : (k : ℝ) + j ≤ N := by exact_mod_cast hkj
  have h1 : ((k : ℝ) + j) * ((1 - 2 * a) / N) ≤ N * ((1 - 2 * a) / N) :=
    mul_le_mul_of_nonneg_right hkj' hh.le
  have h2 : 0 ≤ (k : ℝ) * ((1 - 2 * a) / N) := mul_nonneg (Nat.cast_nonneg k) hh.le
  intro x hx
  constructor <;> nlinarith [hx.1, hx.2]

private theorem grid_mem (ha : a ∈ Ioo (0 : ℝ) (1 / 2)) (hN : 1 ≤ N) {k : ℕ} (hk : k ≤ N) :
    a + k * ((1 - 2 * a) / N) ∈ Icc a (1 - a) :=
  Icc_subset_box (j := 0) ha hN (by omega) (left_mem_Icc.mpr (by simp))

private theorem mem_Icc_grid {h : ℝ} (hh : 0 < h) {k' k j : ℕ} (h₁ : k' ≤ k) (h₂ : k ≤ k' + j) :
    a + k * h ∈ Icc (a + k' * h) (a + k' * h + j * h) := by
  have h₁' : (k' : ℝ) * h ≤ k * h := mul_le_mul_of_nonneg_right (by exact_mod_cast h₁) hh.le
  have h₂' : (k : ℝ) * h ≤ (k' + j) * h :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h₂) hh.le
  constructor <;> linarith

private theorem box_subset (ha : a ∈ Ioo (0 : ℝ) (1 / 2)) : Icc a (1 - a) ⊆ Ioo (0 : ℝ) 1 :=
  fun _ hx ↦ ⟨by linarith [ha.1, hx.1], by linarith [ha.1, hx.2]⟩

private theorem kernelGrid_eq (t a : ℝ) (N : ℕ) :
    kernelGrid t a N = fun k l : ℕ ↦
      kernel t (a + k * ((1 - 2 * a) / N)) (a + l * ((1 - 2 * a) / N)) := by
  funext k l
  simp only [kernelGrid, grid_eq]

private theorem fdx_iter_fdy_iter_kernelGrid (t a : ℝ) (N j m k l : ℕ) :
    (fdx^[j] (fdy^[m] (kernelGrid t a N))) k l =
      (fwdDiff ((1 - 2 * a) / N))^[j]
        (fun x ↦ (fwdDiff ((1 - 2 * a) / N))^[m] (kernel t x) (a + l * ((1 - 2 * a) / N)))
        (a + k * ((1 - 2 * a) / N)) := by
  rw [kernelGrid_eq]
  exact fdx_iter_fdy_iter_eq (kernel t) a _ j m k l

private theorem kernelGrid_symm (k l : ℕ) :
    kernelGrid t a N k l = kernelGrid t a N l k :=
  kernel_symm t _ _

/-! ### Derivatives of `J_t` -/

/-- The `x`-derivatives `J, J_x, J_xx, J_xxx, J_xxxx` of Borell's function. -/
private noncomputable def kx (t : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => kernel t
  | 1 => kernelX t
  | 2 => kernelXX t
  | 3 => kernelXXX t
  | _ => kernelXXXX t

private theorem hasDerivAt_kx (ht : t ∈ Ioo (0 : ℝ) 1) {i : ℕ} (hi : i < 4) {x y : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x' ↦ kx t i x' y) (kx t (i + 1) x y) x := by
  interval_cases i
  · exact kernel_deriv_x (Ioo_subset_Ioo_left (by norm_num) ht) hx hy
  · exact kernelX_deriv_x hx
  · exact hasDerivAt_kernelXX_x ht hx y
  · exact hasDerivAt_kernelXXX_x ht hx y

/-- `Δ_x^j Δ_y^m J_t(x, y) = h^j Δ_y^m (∂_x^j J_t)(ξ, y)` for some `ξ ∈ [x, x + j h]`. -/
private theorem exists_fwdDiff_kernel (ht : t ∈ Ioo (0 : ℝ) 1) {h x y : ℝ} (hh : 0 < h) {j m : ℕ}
    (hj : j ≤ 4) (hx : Icc x (x + j * h) ⊆ Ioo (0 : ℝ) 1)
    (hy : Icc y (y + m * h) ⊆ Ioo (0 : ℝ) 1) :
    ∃ ξ ∈ Icc x (x + j * h), (fwdDiff h)^[j] (fun x' ↦ (fwdDiff h)^[m] (kernel t x') y) x =
      h ^ j * (fwdDiff h)^[m] (kx t j ξ) y :=
  exists_fwdDiff_iter_eq (g := fun i x' ↦ (fwdDiff h)^[m] (kx t i x') y) hh j
    fun i hi x' hx' ↦ hasDerivAt_fwdDiff_iter (F := kx t i) (F' := kx t (i + 1)) hh.le m
      fun _ hy' ↦ hasDerivAt_kx ht (by omega) (hx hx') (hy hy')

/-! ### Finite differences of `J_t` -/

private theorem neg_fwdDiff_two_kernel_ge (ht : t ∈ Ioo (0 : ℝ) 1) (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    {h x y x₁ : ℝ} (hh : 0 < h) (hx : Icc x (x + 2 * h) ⊆ Icc a (1 - a))
    (hy : y ∈ Icc a (1 - a)) (hx₁ : x₁ ∈ Icc x (x + 2 * h)) :
    h ^ 2 * (-kernelXX t x₁ y * Real.exp (-(2 * h / (a * (1 - t))))) ≤
      -(fwdDiff h)^[2] (fun x' ↦ (fwdDiff h)^[0] (kernel t x') y) x := by
  have hbox := box_subset ha
  obtain ⟨ξ, hξ, hξe⟩ := exists_fwdDiff_kernel ht hh (j := 2) (m := 0) (by norm_num)
    (by rw [Nat.cast_ofNat]; exact hx.trans hbox)
    (by rw [Nat.cast_zero, zero_mul, add_zero, Icc_self, singleton_subset_iff]; exact hbox hy)
  rw [Nat.cast_ofNat] at hξ
  rw [hξe]
  change _ ≤ -(h ^ 2 * kernelXX t ξ y)
  have hD : 0 < a * (1 - t) := mul_pos ha.1 (by linarith [ht.2])
  have hd : |ξ - x₁| ≤ 2 * h :=
    abs_sub_le_iff.mpr ⟨by linarith [hξ.2, hx₁.1], by linarith [hξ.1, hx₁.2]⟩
  have he : Real.exp (-(2 * h / (a * (1 - t)))) ≤ Real.exp (-(|ξ - x₁| / (a * (1 - t)))) :=
    Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hd hD.le))
  have hb := (kernelXX_le_mul_exp ht ha (hx hx₁) (hx hξ) hy).trans
    (mul_le_mul_of_nonpos_left he (kernelXX_neg ht x₁ y).le)
  nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg h)]

private theorem fwdDiff_fwdDiff_kernel_mem (ht : t ∈ Ioo (0 : ℝ) 1) (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    {h x y x₁ y₁ : ℝ} (hh : 0 < h) (hx : Icc x (x + h) ⊆ Icc a (1 - a))
    (hy : Icc y (y + h) ⊆ Icc a (1 - a)) (hx₁ : x₁ ∈ Icc x (x + h)) (hy₁ : y₁ ∈ Icc y (y + h)) :
    0 ≤ (fwdDiff h)^[1] (fun x' ↦ (fwdDiff h)^[1] (kernel t x') y) x ∧
      (fwdDiff h)^[1] (fun x' ↦ (fwdDiff h)^[1] (kernel t x') y) x ≤
        h ^ 2 * (kernelXY t x₁ y₁ * Real.exp (2 * h / (a * (1 - t)))) := by
  have hbox := box_subset ha
  obtain ⟨ξ, hξ, hξe⟩ := exists_fwdDiff_kernel ht hh (j := 1) (m := 1) (by norm_num)
    (by rw [Nat.cast_one, one_mul]; exact hx.trans hbox)
    (by rw [Nat.cast_one, one_mul]; exact hy.trans hbox)
  rw [Nat.cast_one, one_mul] at hξ
  obtain ⟨η, hη, hηe⟩ := exists_fwdDiff_eq (f := kernelX t ξ) (f' := kernelXY t ξ) hh
    fun y' hy' ↦ kernelX_deriv_y (hbox (hy hy'))
  have hval : (fwdDiff h)^[1] (fun x' ↦ (fwdDiff h)^[1] (kernel t x') y) x =
      h ^ 2 * kernelXY t ξ η := by
    rw [hξe]
    change h ^ 1 * fwdDiff h (kernelX t ξ) y = _
    rw [hηe]
    ring
  rw [hval]
  have ht' : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  refine ⟨mul_nonneg (sq_nonneg h) (kernelXY_pos ht' ξ η).le, ?_⟩
  have hD : 0 < a * (1 - t) := mul_pos ha.1 (by linarith [ht.2])
  have hB := kernelXY_pos ht' x₁ y₁
  have he₁ : Real.exp (|η - y₁| / (a * (1 - t))) ≤ Real.exp (h / (a * (1 - t))) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (abs_sub_le_iff.mpr ⟨by linarith [hη.2, hy₁.1], by linarith [hη.1, hy₁.2]⟩) hD.le)
  have he₂ : Real.exp (|ξ - x₁| / (a * (1 - t))) ≤ Real.exp (h / (a * (1 - t))) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (abs_sub_le_iff.mpr ⟨by linarith [hξ.2, hx₁.1], by linarith [hξ.1, hx₁.2]⟩) hD.le)
  have hexp : Real.exp (2 * h / (a * (1 - t))) =
      Real.exp (h / (a * (1 - t))) * Real.exp (h / (a * (1 - t))) := by
    rw [← Real.exp_add]
    ring_nf
  have hb : kernelXY t ξ η ≤ kernelXY t x₁ y₁ * Real.exp (2 * h / (a * (1 - t))) :=
    calc kernelXY t ξ η ≤ kernelXY t ξ y₁ * Real.exp (|η - y₁| / (a * (1 - t))) :=
          kernelXY_le_mul_exp_y ht ha (hx hξ) (hy hy₁) (hy hη)
      _ ≤ kernelXY t x₁ y₁ * Real.exp (|ξ - x₁| / (a * (1 - t))) *
            Real.exp (h / (a * (1 - t))) :=
          mul_le_mul (kernelXY_le_mul_exp_x ht ha (hx hx₁) (hx hξ) (hy hy₁)) he₁
            (Real.exp_pos _).le (mul_nonneg hB.le (Real.exp_pos _).le)
      _ ≤ kernelXY t x₁ y₁ * Real.exp (h / (a * (1 - t))) * Real.exp (h / (a * (1 - t))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he₂ hB.le) (Real.exp_pos _).le
      _ = _ := by rw [hexp, mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (sq_nonneg h)

/-- The bound `|Δ_x^j Δ_y^m J_t| ≤ h⁴ bound4` for `j + m = 4`, `j ≥ 2`. -/
private theorem abs_fwdDiff_kernel_le (ht : t ∈ Ioo (0 : ℝ) 1) (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    {h x y : ℝ} (hh : 0 < h) {j m : ℕ} (hj : 2 ≤ j) (hjm : j + m = 4)
    (hx : Icc x (x + j * h) ⊆ Icc a (1 - a)) (hy : Icc y (y + m * h) ⊆ Icc a (1 - a)) :
    |(fwdDiff h)^[j] (fun x' ↦ (fwdDiff h)^[m] (kernel t x') y) x| ≤ h ^ 4 * bound4 t a j := by
  have hbox := box_subset ha
  obtain ⟨ξ, hξ, hξe⟩ := exists_fwdDiff_kernel ht hh (by omega) (hx.trans hbox) (hy.trans hbox)
  have hξ' := hx hξ
  obtain ⟨w, hw, hwB⟩ : ∃ w, (fwdDiff h)^[m] (kx t j ξ) y = h ^ m * w ∧ |w| ≤ bound4 t a j := by
    rcases (by omega : j = 2 ∧ m = 2 ∨ j = 3 ∧ m = 1 ∨ j = 4 ∧ m = 0) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨η, hη, hηe⟩ : ∃ η ∈ Icc y (y + (2 : ℕ) * h),
          (fwdDiff h)^[2] (kernelXX t ξ) y = h ^ 2 * kernelXXYY t ξ η :=
        exists_fwdDiff_iter_eq (g := fun i ↦ match i with
          | 0 => kernelXX t ξ
          | 1 => kernelXXY t ξ
          | _ => kernelXXYY t ξ) hh 2 fun i hi y' hy' ↦ by
            interval_cases i
            · exact hasDerivAt_kernelXX_y ht ξ (hbox (hy hy'))
            · exact hasDerivAt_kernelXXY_y ht ξ (hbox (hy hy'))
      exact ⟨_, hηe, by simpa [bound4] using abs_kernelXXYY_le ht ha hξ' (hy hη)⟩
    · obtain ⟨η, hη, hηe⟩ : ∃ η ∈ Icc y (y + (1 : ℕ) * h),
          (fwdDiff h)^[1] (kernelXXX t ξ) y = h ^ 1 * kernelXXXY t ξ η :=
        exists_fwdDiff_iter_eq (g := fun i ↦ match i with
          | 0 => kernelXXX t ξ
          | _ => kernelXXXY t ξ) hh 1 fun i hi y' hy' ↦ by
            interval_cases i
            exact hasDerivAt_kernelXXX_y ht ξ (hbox (hy hy'))
      exact ⟨_, hηe, by simpa [bound4] using abs_kernelXXXY_le ht ha hξ' (hy hη)⟩
    · refine ⟨kernelXXXX t ξ y, by rw [pow_zero, one_mul]; rfl, ?_⟩
      simpa [bound4] using abs_kernelXXXX_le ht ha hξ' y
  rw [hξe, hw, ← mul_assoc, ← pow_add, hjm, abs_mul, abs_of_pos (pow_pos hh 4)]
  exact mul_le_mul_of_nonneg_left hwB (pow_pos hh 4).le

theorem kernelGrid_mem (ht : t ∈ Ioo (0 : ℝ) 1) (ha : a ∈ Ioo (0 : ℝ) (1 / 2)) (hN : 1 ≤ N)
    {k l : ℕ} (hk : k ≤ N) (hl : l ≤ N) : 0 ≤ kernelGrid t a N k l ∧ kernelGrid t a N k l ≤ 2 := by
  have hx := grid_mem ha hN hk
  have hy := grid_mem ha hN hl
  rw [← grid_eq] at hx hy
  have ht' : t ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self ht
  have h₁ := kernel_ge_product ht'.1 (grid a (1 - 2 * a) N k) (grid a (1 - 2 * a) N l)
  have h₂ := kernel_le_mul_add ht' (grid a (1 - 2 * a) N k) (grid a (1 - 2 * a) N l)
  have hxy : grid a (1 - 2 * a) N k * grid a (1 - 2 * a) N l ≤ 1 :=
    (mul_le_mul (by linarith [ha.1, hx.2]) (by linarith [ha.1, hy.2]) (by linarith [ha.1, hy.1])
      zero_le_one).trans_eq (mul_one 1)
  exact ⟨(mul_nonneg (by linarith [ha.1, hx.1]) (by linarith [ha.1, hy.1])).trans h₁,
    by unfold kernelGrid; linarith⟩

theorem neg_fdx_two_kernelGrid_ge (ht : t ∈ Ioo (0 : ℝ) 1) (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    (hN : 1 ≤ N) {k' k l : ℕ} (hk' : k' + 2 ≤ N) (hl : l ≤ N) (hk₁ : k' ≤ k) (hk₂ : k ≤ k' + 2) :
    ((1 - 2 * a) / N) ^ 2 * (-kernelXX t (grid a (1 - 2 * a) N k) (grid a (1 - 2 * a) N l) *
        Real.exp (-(2 * ((1 - 2 * a) / N) / (a * (1 - t))))) ≤
      -(fdx^[2] (kernelGrid t a N)) k' l := by
  have hh := step_pos ha hN
  have hx := Icc_subset_box ha hN hk'
  have hx₁ := mem_Icc_grid (a := a) hh hk₁ hk₂
  rw [Nat.cast_ofNat] at hx hx₁
  rw [show fdx^[2] (kernelGrid t a N) = fdx^[2] (fdy^[0] (kernelGrid t a N)) from rfl,
    fdx_iter_fdy_iter_kernelGrid, grid_eq, grid_eq]
  exact neg_fwdDiff_two_kernel_ge ht ha hh hx (grid_mem ha hN hl) hx₁

theorem neg_fdy_two_kernelGrid_ge (ht : t ∈ Ioo (0 : ℝ) 1) (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    (hN : 1 ≤ N) {k l' l : ℕ} (hk : k ≤ N) (hl' : l' + 2 ≤ N) (hl₁ : l' ≤ l) (hl₂ : l ≤ l' + 2) :
    ((1 - 2 * a) / N) ^ 2 * (-kernelXX t (grid a (1 - 2 * a) N l) (grid a (1 - 2 * a) N k) *
        Real.exp (-(2 * ((1 - 2 * a) / N) / (a * (1 - t))))) ≤
      -(fdy^[2] (kernelGrid t a N)) k l' := by
  rw [show fdy^[2] (kernelGrid t a N) = fdx^[0] (fdy^[2] (kernelGrid t a N)) from rfl,
    fdx_iter_fdy_iter_swap (kernelGrid_symm (t := t))]
  exact neg_fdx_two_kernelGrid_ge ht ha hN hl' hk hl₁ hl₂

theorem fdx_fdy_kernelGrid_mem (ht : t ∈ Ioo (0 : ℝ) 1) (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    (hN : 1 ≤ N) {k' l' k l : ℕ} (hk' : k' + 1 ≤ N) (hl' : l' + 1 ≤ N) (hk₁ : k' ≤ k)
    (hk₂ : k ≤ k' + 1) (hl₁ : l' ≤ l) (hl₂ : l ≤ l' + 1) :
    0 ≤ fdx (fdy (kernelGrid t a N)) k' l' ∧
      fdx (fdy (kernelGrid t a N)) k' l' ≤ ((1 - 2 * a) / N) ^ 2 *
        (kernelXY t (grid a (1 - 2 * a) N k) (grid a (1 - 2 * a) N l) *
          Real.exp (2 * ((1 - 2 * a) / N) / (a * (1 - t)))) := by
  have hh := step_pos ha hN
  have hx := Icc_subset_box ha hN hk'
  have hy := Icc_subset_box ha hN hl'
  have hx₁ := mem_Icc_grid (a := a) hh hk₁ hk₂
  have hy₁ := mem_Icc_grid (a := a) hh hl₁ hl₂
  simp only [Nat.cast_one, one_mul] at hx hy hx₁ hy₁
  rw [show fdx (fdy (kernelGrid t a N)) = fdx^[1] (fdy^[1] (kernelGrid t a N)) from rfl,
    fdx_iter_fdy_iter_kernelGrid, grid_eq, grid_eq]
  exact fwdDiff_fwdDiff_kernel_mem ht ha hh hx hy hx₁ hy₁

theorem abs_fdx_fdy_kernelGrid_le (ht : t ∈ Ioo (0 : ℝ) 1) (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    (hN : 1 ≤ N) {j : ℕ} (hj : j ≤ 4) {k l : ℕ} (hk : k + j ≤ N) (hl : l + (4 - j) ≤ N) :
    |(fdx^[j] (fdy^[4 - j] (kernelGrid t a N))) k l| ≤ ((1 - 2 * a) / N) ^ 4 * bound4 t a j := by
  have key : ∀ {j k l : ℕ}, 2 ≤ j → j ≤ 4 → k + j ≤ N → l + (4 - j) ≤ N →
      |(fdx^[j] (fdy^[4 - j] (kernelGrid t a N))) k l| ≤
        ((1 - 2 * a) / N) ^ 4 * bound4 t a j := by
    intro j k l hj₂ hj hk hl
    rw [fdx_iter_fdy_iter_kernelGrid]
    exact abs_fwdDiff_kernel_le ht ha (step_pos ha hN) hj₂ (by omega)
      (Icc_subset_box ha hN hk) (Icc_subset_box ha hN hl)
  rcases (by omega : j = 0 ∨ j = 1 ∨ 2 ≤ j) with rfl | rfl | hj₂
  · rw [fdx_iter_fdy_iter_swap (kernelGrid_symm (t := t))]
    simpa [bound4] using key (j := 4) (k := l) (l := k) (by norm_num) le_rfl (by omega) (by omega)
  · rw [fdx_iter_fdy_iter_swap (kernelGrid_symm (t := t))]
    simpa [bound4] using
      key (j := 3) (k := l) (l := k) (by norm_num) (by norm_num) (by omega) (by omega)
  · exact key hj₂ hj hk hl

/-- The coefficients of the Hessian of the tensor Bernstein polynomial of `J_t`, at
correlation `q`. -/
theorem hess_kernelGrid (ht : t ∈ Ioo (0 : ℝ) 1) (ha : a ∈ Ioo (0 : ℝ) (1 / 2)) (hN : 2 ≤ N)
    {q : ℝ} (hq : 0 ≤ q)
    (hqt : q * Real.exp (2 * ((1 - 2 * a) / N) / (a * (1 - t))) ≤
      (1 - 1 / (N : ℝ)) * Real.exp (-(2 * ((1 - 2 * a) / N) / (a * (1 - t)))) * t)
    {k l : ℕ} (hk : k ≤ N) (hl : l ≤ N) :
    0 < hessXX N (kernelGrid t a N) (1 - 2 * a) k l ∧
      0 < hessYY N (kernelGrid t a N) (1 - 2 * a) k l ∧
      q ^ 2 * hessXY N (kernelGrid t a N) (1 - 2 * a) k l ^ 2 ≤
        hessXX N (kernelGrid t a N) (1 - 2 * a) k l * hessYY N (kernelGrid t a N) (1 - 2 * a) k l
  := by
  have hN₁ : 1 ≤ N := by omega
  have hL : (1 - 2 * a) ≠ 0 := by linarith [ha.2]
  have hXX := le_hessXX hN hL hk fun e he _ hkN ↦
    neg_fdx_two_kernelGrid_ge ht ha hN₁ hkN hl (Nat.sub_le k e) (by omega)
  have hYY := le_hessYY hN hL hl fun e he _ hlN ↦
    neg_fdy_two_kernelGrid_ge ht ha hN₁ hk hlN (Nat.sub_le l e) (by omega)
  have hXY := hessXY_mem hN₁ hL hk hl fun e he d hd _ _ hkN hlN ↦
    fdx_fdy_kernelGrid_mem ht ha hN₁ hkN hlN (Nat.sub_le k e) (by omega) (Nat.sub_le l d)
      (by omega)
  set x := grid a (1 - 2 * a) N k
  set y := grid a (1 - 2 * a) N l
  set E := Real.exp (2 * ((1 - 2 * a) / N) / (a * (1 - t)))
  set E' := Real.exp (-(2 * ((1 - 2 * a) / N) / (a * (1 - t))))
  set r := 1 - 1 / (N : ℝ) with hr
  have hr₀ : 0 < r := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    rw [hr, sub_pos, div_lt_one (by linarith)]
    linarith
  have hE' : 0 < E' := Real.exp_pos _
  have ht' : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  have hB := kernelXY_pos ht' x y
  have hA : 0 < r * (-kernelXX t x y * E') :=
    mul_pos hr₀ (mul_pos (neg_pos.mpr (kernelXX_neg ht x y)) hE')
  have hC : 0 < r * (-kernelXX t y x * E') :=
    mul_pos hr₀ (mul_pos (neg_pos.mpr (kernelXX_neg ht y x)) hE')
  refine ⟨hA.trans_le hXX, hC.trans_le hYY, ?_⟩
  have h₁ : q * hessXY N (kernelGrid t a N) (1 - 2 * a) k l ≤ r * E' * t * kernelXY t x y :=
    calc q * hessXY N (kernelGrid t a N) (1 - 2 * a) k l ≤ q * (kernelXY t x y * E) :=
          mul_le_mul_of_nonneg_left hXY.2 hq
      _ = q * E * kernelXY t x y := by ring
      _ ≤ r * E' * t * kernelXY t x y := mul_le_mul_of_nonneg_right hqt hB.le
  calc q ^ 2 * hessXY N (kernelGrid t a N) (1 - 2 * a) k l ^ 2 =
        (q * hessXY N (kernelGrid t a N) (1 - 2 * a) k l) ^ 2 := by ring
    _ ≤ (r * E' * t * kernelXY t x y) ^ 2 := pow_le_pow_left₀ (mul_nonneg hq hXY.1) h₁ 2
    _ = r * (-kernelXX t x y * E') * (r * (-kernelXX t y x * E')) := by
        linear_combination (-(r ^ 2 * E' ^ 2)) * kernelXX_mul_kernelXX_swap t x y
    _ ≤ _ := mul_le_mul hXX hYY hC.le (hA.le.trans hXX)

end MIS

end SoS
