/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Geometry.ChartPullback.Defs
public import LeanPool.SolaUnique.Library.Sobolev.ACL.Defs
public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry

/-!
# Finite boundary charts of a bounded Lipschitz domain

`exists_boundary_charts`: a bounded open `Ω ⊆ ℝ^(k+1)` with Lipschitz boundary (the frozen
`IsLipschitzDomain`) has finitely many charts from the cube `(-1, 1)^(k+1)`, bi-Lipschitz for the
Euclidean length with one common constant, whose targets cover `frontier Ω`, and which map the
upper half-cube, the face `{t = 0}` and the lower half-cube onto the parts of the target in `Ω`,
on `frontier Ω` and outside `closure Ω`.

At a frontier point `x` with unit normal `e`, cylinder `(a, b)` and graph `γ` (constant `L`), let
`T` be the Euclidean reflection exchanging `e_last` and `e` (`X5_T`), `P` the projection killing
the last coordinate (`X5_P`) and `g v = γ (T (P v))` (`X5_g`). The chart is
`y ↦ x + T (c P y + (g (c y) + d y_last) e_last)` on the cube, with `c, d > 0` small (`X5_S`), and
its inverse `w ↦ c⁻¹ P z + d⁻¹ (z_last - g z) e_last` for `z = T⁻¹ (w - x)` (`X5_Sinv`); both are
global continuous maps inverse to each other, restricted to the cube (`X5_chart`). Inside the
cylinder the chart point is `x + z + t e` with `z ⊥ e`, `γ z = g (c y)` and
`t = g (c y) + d y_last`, so it lies in `Ω` exactly when `y_last > 0` (`X5_fwd_mem_iff`); the
closure and frontier follow from the homeomorphism (`X5_mem_closure_iff`). A finite subcover of
the compact frontier gives the
family, with the largest constant.
-/

public section

open MeasureTheory Filter Topology
open scoped NNReal ContDiff

namespace PLaplace

section X5Helpers

/-! ### Euclidean length through `EuclideanSpace` -/

theorem X5_dot_eq_inner {n : ℕ} (z w : Fin n → ℝ) :
    dot z w = inner ℝ (WithLp.toLp 2 z : EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 w) := by
  rw [EuclideanSpace.inner_toLp_toLp]
  simp only [dot, dotProduct, star_trivial]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem X5_len_smul {n : ℕ} (r : ℝ) (v : Fin n → ℝ) : len (r • v) = |r| * len v := by
  simp only [PLaplace.len_eq_euclideanNorm, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

theorem X5_len_single {n : ℕ} (i : Fin n) : len (Pi.single i (1 : ℝ)) = 1 := by
  simp [len, dot, Pi.single_apply]

theorem X5_abs_apply_le_len {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : |v i| ≤ len v := by
  refine Real.abs_le_sqrt ?_
  rw [sq]
  exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg (v j))
    (Finset.mem_univ i)

theorem X5_len_le_of_abs_le_one {n : ℕ} (v : Fin n → ℝ) (h : ∀ i, |v i| ≤ 1) :
    len v ≤ n := by
  have hsum : dot v v ≤ (n : ℝ) ^ 2 := by
    calc dot v v = ∑ i, v i * v i := rfl
      _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          have := abs_le.mp (h i)
          nlinarith
      _ = n := by simp
      _ ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
  calc len v = Real.sqrt (dot v v) := rfl
    _ ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = n := Real.sqrt_sq (Nat.cast_nonneg n)

/-! ### Projection killing the last coordinate -/

/-- `v ↦ v - v_last e_last`. -/
@[expose] noncomputable def X5_P (k : ℕ) : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ) where
  toFun v := v - v (Fin.last k) • Pi.single (Fin.last k) 1
  map_add' u v := by
    simp only [Pi.add_apply, add_smul]
    abel
  map_smul' r v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_sub, mul_smul]

theorem X5_P_apply (k : ℕ) (v : Fin (k + 1) → ℝ) :
    X5_P k v = v - v (Fin.last k) • Pi.single (Fin.last k) 1 := rfl

theorem X5_P_apply_coord (k : ℕ) (v : Fin (k + 1) → ℝ) (i : Fin (k + 1)) :
    X5_P k v i = if i = Fin.last k then 0 else v i := by
  rw [X5_P_apply]
  by_cases h : i = Fin.last k
  · subst h; simp
  · simp [h]

theorem X5_P_last (k : ℕ) (v : Fin (k + 1) → ℝ) : X5_P k v (Fin.last k) = 0 := by
  simp [X5_P_apply_coord]

theorem X5_P_single (k : ℕ) : X5_P k (Pi.single (Fin.last k) 1) = 0 := by
  simp [X5_P_apply]

theorem X5_P_P (k : ℕ) (v : Fin (k + 1) → ℝ) : X5_P k (X5_P k v) = X5_P k v := by
  conv_lhs => rw [X5_P_apply (v := X5_P k v), X5_P_last]
  simp

theorem X5_P_add_last (k : ℕ) (v : Fin (k + 1) → ℝ) :
    X5_P k v + v (Fin.last k) • Pi.single (Fin.last k) 1 = v := by
  rw [X5_P_apply, sub_add_cancel]

theorem X5_len_P_le (k : ℕ) (v : Fin (k + 1) → ℝ) : len (X5_P k v) ≤ len v := by
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  rw [X5_P_apply_coord]
  split_ifs
  · simpa using mul_self_nonneg (v i)
  · exact le_rfl

theorem X5_dot_single_last (k : ℕ) (v : Fin (k + 1) → ℝ) :
    dot v (Pi.single (Fin.last k) 1) = v (Fin.last k) := by
  simp [dot, Pi.single_apply]

/-! ### The reflection taking `e_last` to `e` -/

/-- The Euclidean reflection exchanging `e_last` and `e` (the identity when they are equal). -/
@[expose] noncomputable def X5_R (k : ℕ) (e : Fin (k + 1) → ℝ) :
    EuclideanSpace ℝ (Fin (k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
  Submodule.reflection (ℝ ∙ (WithLp.toLp 2 (Pi.single (Fin.last k) (1 : ℝ)) - WithLp.toLp 2 e))ᗮ

/-- `X5_R` on coordinate vectors. -/
@[expose] noncomputable def X5_T (k : ℕ) (e v : Fin (k + 1) → ℝ) : Fin (k + 1) → ℝ :=
  WithLp.ofLp (X5_R k e (WithLp.toLp 2 v))

/-- The inverse of `X5_T`. -/
@[expose] noncomputable def X5_Tinv (k : ℕ) (e v : Fin (k + 1) → ℝ) : Fin (k + 1) → ℝ :=
  WithLp.ofLp ((X5_R k e).symm (WithLp.toLp 2 v))

theorem X5_T_add (k : ℕ) (e u v : Fin (k + 1) → ℝ) :
    X5_T k e (u + v) = X5_T k e u + X5_T k e v := by
  simp [X5_T]

theorem X5_T_sub (k : ℕ) (e u v : Fin (k + 1) → ℝ) :
    X5_T k e (u - v) = X5_T k e u - X5_T k e v := by
  simp [X5_T]

theorem X5_T_smul (k : ℕ) (e : Fin (k + 1) → ℝ) (r : ℝ) (v : Fin (k + 1) → ℝ) :
    X5_T k e (r • v) = r • X5_T k e v := by
  simp [X5_T]

theorem X5_T_zero (k : ℕ) (e : Fin (k + 1) → ℝ) : X5_T k e 0 = 0 := by
  simp [X5_T]

theorem X5_Tinv_sub (k : ℕ) (e u v : Fin (k + 1) → ℝ) :
    X5_Tinv k e (u - v) = X5_Tinv k e u - X5_Tinv k e v := by
  simp [X5_Tinv]

theorem X5_Tinv_T (k : ℕ) (e v : Fin (k + 1) → ℝ) : X5_Tinv k e (X5_T k e v) = v := by
  simp [X5_T, X5_Tinv]

theorem X5_T_Tinv (k : ℕ) (e v : Fin (k + 1) → ℝ) : X5_T k e (X5_Tinv k e v) = v := by
  simp [X5_T, X5_Tinv]

theorem X5_dot_T (k : ℕ) (e u v : Fin (k + 1) → ℝ) :
    dot (X5_T k e u) (X5_T k e v) = dot u v := by
  rw [X5_dot_eq_inner, X5_dot_eq_inner]
  simp only [X5_T, WithLp.toLp_ofLp]
  exact LinearIsometryEquiv.inner_map_map _ _ _

theorem X5_len_T (k : ℕ) (e v : Fin (k + 1) → ℝ) : len (X5_T k e v) = len v := by
  simp [PLaplace.len_eq_euclideanNorm, X5_T]

theorem X5_len_Tinv (k : ℕ) (e v : Fin (k + 1) → ℝ) : len (X5_Tinv k e v) = len v := by
  simp [PLaplace.len_eq_euclideanNorm, X5_Tinv]

theorem X5_T_single {k : ℕ} {e : Fin (k + 1) → ℝ} (he : len e = 1) :
    X5_T k e (Pi.single (Fin.last k) 1) = e := by
  have h : ‖(WithLp.toLp 2 (Pi.single (Fin.last k) (1 : ℝ)) : EuclideanSpace ℝ (Fin (k + 1)))‖ =
      ‖(WithLp.toLp 2 e : EuclideanSpace ℝ (Fin (k + 1)))‖ := by
    rw [← PLaplace.len_eq_euclideanNorm, ← PLaplace.len_eq_euclideanNorm, he, X5_len_single]
  simp only [X5_T, X5_R]
  rw [Submodule.reflection_sub h]

theorem X5_T_continuous (k : ℕ) (e : Fin (k + 1) → ℝ) : Continuous (X5_T k e) :=
  (PiLp.continuous_ofLp 2 _).comp ((X5_R k e).continuous.comp (PiLp.continuous_toLp 2 _))

theorem X5_Tinv_continuous (k : ℕ) (e : Fin (k + 1) → ℝ) : Continuous (X5_Tinv k e) :=
  (PiLp.continuous_ofLp 2 _).comp ((X5_R k e).symm.continuous.comp (PiLp.continuous_toLp 2 _))

theorem X5_dot_TP {k : ℕ} {e : Fin (k + 1) → ℝ} (he : len e = 1) (v : Fin (k + 1) → ℝ) :
    dot (X5_T k e (X5_P k v)) e = 0 := by
  have h := X5_dot_T k e (X5_P k v) (Pi.single (Fin.last k) 1)
  rw [X5_T_single he] at h
  rw [h, X5_dot_single_last, X5_P_last]

/-! ### The graph shear and its inverse -/

/-- The graph function read through the chart: `v ↦ γ (T (P v))`. -/
@[expose] noncomputable def X5_g (k : ℕ) (e : Fin (k + 1) → ℝ) (γ : (Fin (k + 1) → ℝ) → ℝ)
    (v : Fin (k + 1) → ℝ) : ℝ :=
  γ (X5_T k e (X5_P k v))

/-- The shear `y ↦ c P y + (g (c y) + d y_last) e_last`. -/
@[expose] noncomputable def X5_S (k : ℕ) (e : Fin (k + 1) → ℝ) (γ : (Fin (k + 1) → ℝ) → ℝ)
    (c d : ℝ) (y : Fin (k + 1) → ℝ) : Fin (k + 1) → ℝ :=
  c • X5_P k y + (X5_g k e γ (c • y) + d * y (Fin.last k)) • Pi.single (Fin.last k) 1

/-- The inverse shear `z ↦ c⁻¹ P z + d⁻¹ (z_last - g z) e_last`. -/
@[expose] noncomputable def X5_Sinv (k : ℕ) (e : Fin (k + 1) → ℝ) (γ : (Fin (k + 1) → ℝ) → ℝ)
    (c d : ℝ) (z : Fin (k + 1) → ℝ) : Fin (k + 1) → ℝ :=
  c⁻¹ • X5_P k z + (d⁻¹ * (z (Fin.last k) - X5_g k e γ z)) • Pi.single (Fin.last k) 1

theorem X5_g_zero {k : ℕ} {e : Fin (k + 1) → ℝ} {γ : (Fin (k + 1) → ℝ) → ℝ} (hγ0 : γ 0 = 0) :
    X5_g k e γ 0 = 0 := by
  simp [X5_g, X5_T_zero, hγ0]

theorem X5_P_S (k : ℕ) (e : Fin (k + 1) → ℝ) (γ : (Fin (k + 1) → ℝ) → ℝ) (c d : ℝ)
    (y : Fin (k + 1) → ℝ) : X5_P k (X5_S k e γ c d y) = c • X5_P k y := by
  simp [X5_S, X5_P_P, X5_P_single]

theorem X5_S_last (k : ℕ) (e : Fin (k + 1) → ℝ) (γ : (Fin (k + 1) → ℝ) → ℝ) (c d : ℝ)
    (y : Fin (k + 1) → ℝ) :
    X5_S k e γ c d y (Fin.last k) = X5_g k e γ (c • y) + d * y (Fin.last k) := by
  simp [X5_S, X5_P_last]

theorem X5_g_S (k : ℕ) (e : Fin (k + 1) → ℝ) (γ : (Fin (k + 1) → ℝ) → ℝ) (c d : ℝ)
    (y : Fin (k + 1) → ℝ) : X5_g k e γ (X5_S k e γ c d y) = X5_g k e γ (c • y) := by
  rw [X5_g, X5_g, X5_P_S, map_smul]

theorem X5_P_Sinv (k : ℕ) (e : Fin (k + 1) → ℝ) (γ : (Fin (k + 1) → ℝ) → ℝ) (c d : ℝ)
    (z : Fin (k + 1) → ℝ) : X5_P k (X5_Sinv k e γ c d z) = c⁻¹ • X5_P k z := by
  simp [X5_Sinv, X5_P_P, X5_P_single]

theorem X5_Sinv_last (k : ℕ) (e : Fin (k + 1) → ℝ) (γ : (Fin (k + 1) → ℝ) → ℝ) (c d : ℝ)
    (z : Fin (k + 1) → ℝ) :
    X5_Sinv k e γ c d z (Fin.last k) = d⁻¹ * (z (Fin.last k) - X5_g k e γ z) := by
  simp [X5_Sinv, X5_P_last]

theorem X5_Sinv_S (k : ℕ) (e : Fin (k + 1) → ℝ) (γ : (Fin (k + 1) → ℝ) → ℝ) {c d : ℝ}
    (hc : c ≠ 0) (hd : d ≠ 0) (y : Fin (k + 1) → ℝ) :
    X5_Sinv k e γ c d (X5_S k e γ c d y) = y := by
  rw [X5_Sinv, X5_P_S, X5_S_last, X5_g_S, smul_smul, inv_mul_cancel₀ hc, one_smul,
    add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
  exact X5_P_add_last k y

theorem X5_S_Sinv (k : ℕ) (e : Fin (k + 1) → ℝ) (γ : (Fin (k + 1) → ℝ) → ℝ) {c d : ℝ}
    (hc : c ≠ 0) (hd : d ≠ 0) (z : Fin (k + 1) → ℝ) :
    X5_S k e γ c d (X5_Sinv k e γ c d z) = z := by
  have hg : X5_g k e γ (c • X5_Sinv k e γ c d z) = X5_g k e γ z := by
    rw [X5_g, X5_g, map_smul, X5_P_Sinv, smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hs : X5_g k e γ z + d * (d⁻¹ * (z (Fin.last k) - X5_g k e γ z)) = z (Fin.last k) := by
    field_simp
    ring
  rw [X5_S, X5_P_Sinv, hg, X5_Sinv_last, smul_smul, mul_inv_cancel₀ hc, one_smul, hs]
  exact X5_P_add_last k z

/-! ### Lipschitz bounds -/

theorem X5_g_lip {k : ℕ} {e : Fin (k + 1) → ℝ} {γ : (Fin (k + 1) → ℝ) → ℝ} {L : ℝ}
    (he : len e = 1) (hL : 0 ≤ L)
    (hγ : ∀ y y' : Fin (k + 1) → ℝ, dot y e = 0 → dot y' e = 0 → |γ y - γ y'| ≤ L * len (y - y'))
    (u v : Fin (k + 1) → ℝ) : |X5_g k e γ u - X5_g k e γ v| ≤ L * len (u - v) := by
  refine (hγ _ _ (X5_dot_TP he u) (X5_dot_TP he v)).trans ?_
  rw [← X5_T_sub, X5_len_T, ← map_sub]
  exact mul_le_mul_of_nonneg_left (X5_len_P_le k _) hL

theorem X5_g_continuous {k : ℕ} {e : Fin (k + 1) → ℝ} {γ : (Fin (k + 1) → ℝ) → ℝ} {L : ℝ}
    (he : len e = 1) (hL : 0 ≤ L)
    (hγ : ∀ y y' : Fin (k + 1) → ℝ, dot y e = 0 → dot y' e = 0 → |γ y - γ y'| ≤ L * len (y - y')) :
    Continuous (X5_g k e γ) := by
  have hlip : LipschitzWith (Real.toNNReal L)
      (fun w : EuclideanSpace ℝ (Fin (k + 1)) => X5_g k e γ (WithLp.ofLp w)) := by
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    have h := X5_g_lip he hL hγ (WithLp.ofLp u) (WithLp.ofLp v)
    have h2 : len (WithLp.ofLp u - WithLp.ofLp v) = ‖u - v‖ := PLaplace.len_eq_euclideanNorm _
    rw [h2] at h
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal L hL]
    exact h
  exact hlip.continuous.comp (PiLp.continuous_toLp 2 _)

theorem X5_S_continuous {k : ℕ} {e : Fin (k + 1) → ℝ} {γ : (Fin (k + 1) → ℝ) → ℝ}
    (hg : Continuous (X5_g k e γ)) (c d : ℝ) : Continuous (X5_S k e γ c d) := by
  have hP : Continuous (X5_P k) := LinearMap.continuous_of_finiteDimensional _
  exact (hP.const_smul c).add (((hg.comp (continuous_id.const_smul c)).add
    (continuous_const.mul (continuous_apply _))).smul continuous_const)

theorem X5_Sinv_continuous {k : ℕ} {e : Fin (k + 1) → ℝ} {γ : (Fin (k + 1) → ℝ) → ℝ}
    (hg : Continuous (X5_g k e γ)) (c d : ℝ) : Continuous (X5_Sinv k e γ c d) := by
  have hP : Continuous (X5_P k) := LinearMap.continuous_of_finiteDimensional _
  exact (hP.const_smul c⁻¹).add ((continuous_const.mul ((continuous_apply _).sub hg)).smul
    continuous_const)

theorem X5_S_lip {k : ℕ} {e : Fin (k + 1) → ℝ} {γ : (Fin (k + 1) → ℝ) → ℝ} {L c d : ℝ}
    (he : len e = 1) (hL : 0 ≤ L)
    (hγ : ∀ y y' : Fin (k + 1) → ℝ, dot y e = 0 → dot y' e = 0 → |γ y - γ y'| ≤ L * len (y - y'))
    (hc : 0 ≤ c) (hd : 0 ≤ d) (y₁ y₂ : Fin (k + 1) → ℝ) :
    len (X5_S k e γ c d y₁ - X5_S k e γ c d y₂) ≤ (c + L * c + d) * len (y₁ - y₂) := by
  have hdiff : X5_S k e γ c d y₁ - X5_S k e γ c d y₂ = c • X5_P k (y₁ - y₂) +
      ((X5_g k e γ (c • y₁) - X5_g k e γ (c • y₂)) + d * (y₁ - y₂) (Fin.last k)) •
        Pi.single (Fin.last k) 1 := by
    simp only [X5_S, map_sub, Pi.sub_apply]
    module
  have hg := X5_g_lip he hL hγ (c • y₁) (c • y₂)
  rw [← smul_sub, X5_len_smul, abs_of_nonneg hc] at hg
  have hl := X5_abs_apply_le_len (y₁ - y₂) (Fin.last k)
  have hP := mul_le_mul_of_nonneg_left (X5_len_P_le k (y₁ - y₂)) hc
  have hn := len_nonneg (y₁ - y₂)
  have hs : |X5_g k e γ (c • y₁) - X5_g k e γ (c • y₂) + d * (y₁ - y₂) (Fin.last k)| ≤
      L * (c * len (y₁ - y₂)) + d * len (y₁ - y₂) := by
    refine (abs_add_le _ _).trans (add_le_add hg ?_)
    rw [abs_mul, abs_of_nonneg hd]
    exact mul_le_mul_of_nonneg_left hl hd
  rw [hdiff]
  refine (len_add_le _ _).trans ?_
  rw [X5_len_smul, X5_len_smul, X5_len_single, abs_of_nonneg hc, mul_one]
  nlinarith

theorem X5_Sinv_lip {k : ℕ} {e : Fin (k + 1) → ℝ} {γ : (Fin (k + 1) → ℝ) → ℝ} {L c d : ℝ}
    (he : len e = 1) (hL : 0 ≤ L)
    (hγ : ∀ y y' : Fin (k + 1) → ℝ, dot y e = 0 → dot y' e = 0 → |γ y - γ y'| ≤ L * len (y - y'))
    (hc : 0 ≤ c) (hd : 0 ≤ d) (z₁ z₂ : Fin (k + 1) → ℝ) :
    len (X5_Sinv k e γ c d z₁ - X5_Sinv k e γ c d z₂) ≤
      (c⁻¹ + d⁻¹ * (1 + L)) * len (z₁ - z₂) := by
  have hdiff : X5_Sinv k e γ c d z₁ - X5_Sinv k e γ c d z₂ = c⁻¹ • X5_P k (z₁ - z₂) +
      (d⁻¹ * ((z₁ - z₂) (Fin.last k) - (X5_g k e γ z₁ - X5_g k e γ z₂))) •
        Pi.single (Fin.last k) 1 := by
    simp only [X5_Sinv, map_sub, Pi.sub_apply]
    module
  have hg := X5_g_lip he hL hγ z₁ z₂
  have hl := X5_abs_apply_le_len (z₁ - z₂) (Fin.last k)
  have hc' : 0 ≤ c⁻¹ := inv_nonneg.mpr hc
  have hd' : 0 ≤ d⁻¹ := inv_nonneg.mpr hd
  have hP := mul_le_mul_of_nonneg_left (X5_len_P_le k (z₁ - z₂)) hc'
  have hn := len_nonneg (z₁ - z₂)
  have hs : |(z₁ - z₂) (Fin.last k) - (X5_g k e γ z₁ - X5_g k e γ z₂)| ≤
      len (z₁ - z₂) + L * len (z₁ - z₂) :=
    (abs_sub _ _).trans (add_le_add hl hg)
  rw [hdiff]
  refine (len_add_le _ _).trans ?_
  rw [X5_len_smul, X5_len_smul, X5_len_single, abs_of_nonneg hc', mul_one, abs_mul,
    abs_of_nonneg hd']
  have := mul_le_mul_of_nonneg_left hs hd'
  nlinarith

/-! ### Charts from global inverse pairs -/

/-- The restriction to an open set `U` of a pair of continuous maps inverse to each other. -/
@[expose] def X5_chart {E : Type*} [TopologicalSpace E] (f g : E → E)
    (hf : Continuous f) (hg : Continuous g) (hgf : ∀ y, g (f y) = y) (hfg : ∀ w, f (g w) = w)
    (U : Set E) (hU : IsOpen U) : OpenPartialHomeomorph E E where
  toFun := f
  invFun := g
  source := U
  target := g ⁻¹' U
  map_source' y hy := by
    change g (f y) ∈ U
    rw [hgf]
    exact hy
  map_target' _ hw := hw
  left_inv' y _ := hgf y
  right_inv' w _ := hfg w
  open_source := hU
  open_target := hU.preimage hg
  continuousOn_toFun := hf.continuousOn
  continuousOn_invFun := hg.continuousOn

theorem X5_LipPair_mono {n : ℕ} {Ψ : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ)}
    {A B A' B' : ℝ≥0} (h : LipPair Ψ A B) (hA : A ≤ A') (hB : B ≤ B') : LipPair Ψ A' B' :=
  ⟨fun x hx y hy => (h.1 x hx y hy).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hA) (len_nonneg _)),
    fun x hx y hy => (h.2 x hx y hy).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hB) (len_nonneg _))⟩

theorem X5_image_inter {α β : Type*} {f : α → β} {U : Set α} {p : α → Prop} {Q : Set β}
    (h : ∀ y ∈ U, (f y ∈ Q ↔ p y)) : f '' (U ∩ {y | p y}) = f '' U ∩ Q := by
  ext w
  constructor
  · rintro ⟨y, ⟨hyU, hy⟩, rfl⟩
    exact ⟨⟨y, hyU, rfl⟩, (h y hyU).2 hy⟩
  · rintro ⟨⟨y, hyU, rfl⟩, hw⟩
    exact ⟨y, ⟨hyU, (h y hyU).1 hw⟩, rfl⟩

theorem X5_mem_box {k : ℕ} (y : Fin (k + 1) → ℝ) :
    y ∈ (openBox (n := k + 1) (fun _ => -1) (fun _ => 1) : Set (Fin (k + 1) → ℝ)) ↔
      ∀ i, |y i| < 1 := by
  simp [openBox, Set.mem_pi, abs_lt]

/-! ### The three regions of one chart -/

theorem X5_fwd_mem_iff {k : ℕ} {Ω : Set (Fin (k + 1) → ℝ)} {x e : Fin (k + 1) → ℝ}
    {a b L c d : ℝ} {γ : (Fin (k + 1) → ℝ) → ℝ} (he : len e = 1) (hL : 0 ≤ L) (hγ0 : γ 0 = 0)
    (hγ : ∀ y y' : Fin (k + 1) → ℝ, dot y e = 0 → dot y' e = 0 → |γ y - γ y'| ≤ L * len (y - y'))
    (hdom : ∀ (y : Fin (k + 1) → ℝ) (t : ℝ), dot y e = 0 → len y < a → |t| < b →
      (x + y + t • e ∈ Ω ↔ γ y < t))
    (hc : 0 < c) (hd : 0 < d) (hca : c * (k + 1) < a) (hcb : L * c * (k + 1) + d ≤ b)
    {y : Fin (k + 1) → ℝ} (hy : ∀ i, |y i| < 1) :
    x + X5_T k e (X5_S k e γ c d y) ∈ Ω ↔ 0 < y (Fin.last k) := by
  have hlen : len y ≤ (k + 1 : ℝ) := by
    have := X5_len_le_of_abs_le_one y fun i => (hy i).le
    push_cast at this
    exact this
  have hsm : c • X5_P k y = X5_P k (c • y) := (map_smul _ _ _).symm
  have hfwd : x + X5_T k e (X5_S k e γ c d y) = x + X5_T k e (c • X5_P k y) +
      (X5_g k e γ (c • y) + d * y (Fin.last k)) • e := by
    rw [X5_S, X5_T_add, X5_T_smul k e (X5_g k e γ (c • y) + d * y (Fin.last k)),
      X5_T_single he, add_assoc]
  have hzdot : dot (X5_T k e (c • X5_P k y)) e = 0 := by
    rw [hsm]
    exact X5_dot_TP he _
  have hzlen : len (X5_T k e (c • X5_P k y)) < a := by
    rw [X5_len_T, X5_len_smul, abs_of_pos hc]
    calc c * len (X5_P k y) ≤ c * (k + 1) :=
          mul_le_mul_of_nonneg_left ((X5_len_P_le k y).trans hlen) hc.le
      _ < a := hca
  have hg0 : |X5_g k e γ (c • y)| ≤ L * c * (k + 1) := by
    have h := X5_g_lip he hL hγ (c • y) 0
    rw [X5_g_zero hγ0, sub_zero, sub_zero, X5_len_smul, abs_of_pos hc] at h
    calc _ ≤ L * (c * len y) := h
      _ ≤ L * (c * (k + 1)) := by gcongr
      _ = L * c * (k + 1) := by ring
  have htb : |X5_g k e γ (c • y) + d * y (Fin.last k)| < b := by
    have hyl : d * |y (Fin.last k)| < d := mul_lt_of_lt_one_right hd (hy _)
    calc |X5_g k e γ (c • y) + d * y (Fin.last k)|
          ≤ |X5_g k e γ (c • y)| + |d * y (Fin.last k)| := abs_add_le _ _
      _ = |X5_g k e γ (c • y)| + d * |y (Fin.last k)| := by rw [abs_mul, abs_of_pos hd]
      _ < L * c * (k + 1) + d := by linarith
      _ ≤ b := hcb
  have hγz : γ (X5_T k e (c • X5_P k y)) = X5_g k e γ (c • y) := by
    rw [X5_g, hsm]
  rw [hfwd, hdom _ _ hzdot hzlen htb, hγz, lt_add_iff_pos_right]
  constructor
  · intro h
    nlinarith
  · intro h
    positivity

theorem X5_mem_closure_iff {k : ℕ} {Ω : Set (Fin (k + 1) → ℝ)}
    {f g : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ)}
    (hf : Continuous f) (hg : Continuous g) (hgf : ∀ y, g (f y) = y) (hfg : ∀ w, f (g w) = w)
    (hmem : ∀ y : Fin (k + 1) → ℝ, (∀ i, |y i| < 1) → (f y ∈ Ω ↔ 0 < y (Fin.last k)))
    {y : Fin (k + 1) → ℝ} (hy : ∀ i, |y i| < 1) :
    f y ∈ closure Ω ↔ 0 ≤ y (Fin.last k) := by
  constructor
  · intro h
    by_contra hneg'
    have hneg := not_le.1 hneg'
    have hVo : IsOpen ({z : Fin (k + 1) → ℝ | ∀ i, |z i| < 1} ∩ {z | z (Fin.last k) < 0}) := by
      refine IsOpen.inter ?_ (isOpen_lt (continuous_apply _) continuous_const)
      have : {z : Fin (k + 1) → ℝ | ∀ i, |z i| < 1} = ⋂ i, {z | |z i| < 1} := by
        ext z
        simp
      rw [this]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_lt (continuous_abs.comp (continuous_apply i)) continuous_const
    obtain ⟨w, hwO, hwΩ⟩ := mem_closure_iff.1 h _ (hVo.preimage hg) (by
      change g (f y) ∈ {z : Fin (k + 1) → ℝ | ∀ i, |z i| < 1} ∩ {z | z (Fin.last k) < 0}
      rw [hgf]
      exact ⟨hy, hneg⟩)
    have hw' := (hmem (g w) hwO.1).1 (by rw [hfg]; exact hwΩ)
    exact absurd hw' (not_lt.2 hwO.2.le)
  · intro h0
    have hlast : y (Fin.last k) < 1 := (abs_lt.1 (hy _)).2
    have hcont : Continuous fun ε : ℝ => f (y + ε • Pi.single (Fin.last k) (1 : ℝ)) :=
      hf.comp (continuous_const.add (continuous_id.smul continuous_const))
    have ht : Tendsto (fun ε : ℝ => f (y + ε • Pi.single (Fin.last k) (1 : ℝ))) (𝓝[>] 0)
        (𝓝 (f y)) := by
      have := hcont.tendsto 0
      simp only [zero_smul, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 - y (Fin.last k) by linarith)] with ε hε
    have hcoord : ∀ i, (y + ε • (Pi.single (Fin.last k) 1 : Fin (k + 1) → ℝ)) i =
        if i = Fin.last k then y i + ε else y i := by
      intro i
      by_cases hi : i = Fin.last k
      · subst hi
        simp
      · simp [hi]
    refine (hmem _ fun i => ?_).2 ?_
    · rw [hcoord]
      split_ifs with hi
      · subst hi
        rw [abs_lt]
        constructor <;> linarith [hε.1, hε.2]
      · exact hy i
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      linarith [hε.1]

/-- One chart at a frontier point, from the frozen Lipschitz-boundary data there. -/
theorem X5_local_chart {k : ℕ} (Ω : Set (Fin (k + 1) → ℝ)) (hΩo : IsOpen Ω)
    (hΩ : IsLipschitzDomain Ω) (x : Fin (k + 1) → ℝ) (hx : x ∈ frontier Ω) :
    ∃ (Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)) (A B : ℝ≥0),
      x ∈ Ψ.target ∧
      Ψ.source = (openBox (n := k + 1) (fun _ => -1) (fun _ => 1) : Set (Fin (k + 1) → ℝ)) ∧
      LipPair Ψ A B ∧
      ⇑Ψ '' ((openBox (n := k + 1) (fun _ => -1) (fun _ => 1) : Set (Fin (k + 1) → ℝ)) ∩
          {y | 0 < y (Fin.last k)}) = Ψ.target ∩ Ω ∧
      ⇑Ψ '' ((openBox (n := k + 1) (fun _ => -1) (fun _ => 1) : Set (Fin (k + 1) → ℝ)) ∩
          {y | y (Fin.last k) = 0}) = Ψ.target ∩ frontier Ω ∧
      ⇑Ψ '' ((openBox (n := k + 1) (fun _ => -1) (fun _ => 1) : Set (Fin (k + 1) → ℝ)) ∩
          {y | y (Fin.last k) < 0}) = Ψ.target \ closure Ω := by
  obtain ⟨e, he, a, b, L, ha, hb, hL, γ, hγ0, hγ, hdom⟩ := hΩ x hx
  obtain ⟨c, d, hc, hd, hca, hcb⟩ : ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ c * (k + 1) < a ∧
      L * c * (k + 1) + d ≤ b := by
    have hk : (0 : ℝ) < k + 1 := by positivity
    have hL1 : (0 : ℝ) < L + 1 := by linarith
    have hm : 0 < min a b := lt_min ha hb
    have hden : (0 : ℝ) < 2 * (k + 1) * (L + 1) := by positivity
    have hc : 0 < min a b / (2 * (k + 1) * (L + 1)) := div_pos hm hden
    have hcm : min a b / (2 * (k + 1) * (L + 1)) * (2 * (k + 1) * (L + 1)) = min a b :=
      div_mul_cancel₀ _ hden.ne'
    have h1 : 0 ≤ min a b / (2 * (k + 1) * (L + 1)) * (k + 1) * L :=
      mul_nonneg (mul_nonneg hc.le hk.le) hL
    have h2 : 0 ≤ min a b / (2 * (k + 1) * (L + 1)) * (k + 1) := mul_nonneg hc.le hk.le
    refine ⟨min a b / (2 * (k + 1) * (L + 1)), b / 2, hc, by positivity, ?_, ?_⟩
    · nlinarith [min_le_left a b]
    · nlinarith [min_le_right a b]
  have hc0 : c ≠ 0 := hc.ne'
  have hd0 : d ≠ 0 := hd.ne'
  have hgc := X5_g_continuous he hL hγ
  let f : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) := fun y => x + X5_T k e (X5_S k e γ c d y)
  let g : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) := fun w =>
    X5_Sinv k e γ c d (X5_Tinv k e (w - x))
  have hgf : ∀ y, g (f y) = y := fun y => by
    simp only [f, g, add_sub_cancel_left, X5_Tinv_T, X5_Sinv_S k e γ hc0 hd0]
  have hfg : ∀ w, f (g w) = w := fun w => by
    simp only [f, g, X5_S_Sinv k e γ hc0 hd0, X5_T_Tinv, add_sub_cancel]
  have hf : Continuous f :=
    continuous_const.add ((X5_T_continuous k e).comp (X5_S_continuous hgc c d))
  have hg : Continuous g :=
    (X5_Sinv_continuous hgc c d).comp
      ((X5_Tinv_continuous k e).comp (continuous_id.sub continuous_const))
  have hmem : ∀ y : Fin (k + 1) → ℝ, (∀ i, |y i| < 1) → (f y ∈ Ω ↔ 0 < y (Fin.last k)) :=
    fun y hy => X5_fwd_mem_iff he hL hγ0 hγ hdom hc hd hca hcb hy
  have hcl : ∀ y : Fin (k + 1) → ℝ, (∀ i, |y i| < 1) →
      (f y ∈ closure Ω ↔ 0 ≤ y (Fin.last k)) :=
    fun y hy => X5_mem_closure_iff hf hg hgf hfg hmem hy
  have hK1 : 0 ≤ c + L * c + d := add_nonneg (add_nonneg hc.le (mul_nonneg hL hc.le)) hd.le
  have hK2 : 0 ≤ c⁻¹ + d⁻¹ * (1 + L) :=
    add_nonneg (inv_nonneg.2 hc.le) (mul_nonneg (inv_nonneg.2 hd.le) (by linarith))
  have hT0 : X5_Tinv k e 0 = 0 := by simp [X5_Tinv]
  refine ⟨X5_chart f g hf hg hgf hfg _ (openBox (n := k + 1) (fun _ => -1) (fun _ => 1)).isOpen,
    Real.toNNReal (c + L * c + d), Real.toNNReal (c⁻¹ + d⁻¹ * (1 + L)), ?_, rfl, ⟨?_, ?_⟩,
    ?_, ?_, ?_⟩
  · change g x ∈ (openBox (n := k + 1) (fun _ => -1) (fun _ => 1) : Set (Fin (k + 1) → ℝ))
    have hgx : g x = 0 := by simp [g, hT0, X5_Sinv, X5_g_zero hγ0]
    rw [hgx, X5_mem_box]
    intro i
    simp
  · intro y₁ _ y₂ _
    change len (f y₁ - f y₂) ≤ _
    rw [Real.coe_toNNReal _ hK1]
    simp only [f, add_sub_add_left_eq_sub, ← X5_T_sub, X5_len_T]
    exact X5_S_lip he hL hγ hc.le hd.le y₁ y₂
  · intro w₁ _ w₂ _
    change len (g w₁ - g w₂) ≤ _
    rw [Real.coe_toNNReal _ hK2]
    have h := X5_Sinv_lip (c := c) (d := d) he hL hγ hc.le hd.le (X5_Tinv k e (w₁ - x))
      (X5_Tinv k e (w₂ - x))
    rwa [← X5_Tinv_sub, sub_sub_sub_cancel_right, X5_len_Tinv] at h
  · rw [← OpenPartialHomeomorph.image_source_eq_target]
    exact X5_image_inter fun y hy => hmem y ((X5_mem_box y).1 hy)
  · rw [← OpenPartialHomeomorph.image_source_eq_target]
    refine X5_image_inter fun y hy => ?_
    have hy' := (X5_mem_box y).1 hy
    change f y ∈ frontier Ω ↔ y (Fin.last k) = 0
    rw [hΩo.frontier_eq, Set.mem_sdiff, hcl y hy', hmem y hy']
    constructor
    · rintro ⟨h1, h2⟩
      exact le_antisymm (not_lt.1 h2) h1
    · intro h
      rw [h]
      exact ⟨le_rfl, lt_irrefl 0⟩
  · rw [← OpenPartialHomeomorph.image_source_eq_target, Set.sdiff_eq]
    refine X5_image_inter fun y hy => ?_
    have hy' := (X5_mem_box y).1 hy
    change f y ∈ (closure Ω)ᶜ ↔ y (Fin.last k) < 0
    rw [Set.mem_compl_iff, hcl y hy', not_le]

end X5Helpers

/-- A bounded Lipschitz open set in `ℝ^(k+1)` has finitely many bi-Lipschitz charts from the
cube `(-1, 1)^(k+1)`, with one common constant, whose targets cover the frontier and which map the
upper half-cube onto the part of the target in `Ω`, the face onto the part on the frontier and the
lower half-cube onto the part outside `closure Ω`. -/
theorem exists_boundary_charts {k : ℕ} (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin (k + 1) → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin (k + 1) → ℝ))) :
    ∃ (m : ℕ) (Ψ : Fin m → OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ))
      (A : ℝ≥0),
      frontier (Ω : Set (Fin (k + 1) → ℝ)) ⊆ ⋃ j, (Ψ j).target ∧
      ∀ j, (Ψ j).source = (openBox (n := k + 1) (fun _ => -1) (fun _ => 1) : Set (Fin (k + 1) →
          ℝ)) ∧
        LipPair (Ψ j) A A ∧
        ⇑(Ψ j) '' ((openBox (n := k + 1) (fun _ => -1) (fun _ => 1) : Set (Fin (k + 1) → ℝ)) ∩
            {y | 0 < y (Fin.last k)}) = (Ψ j).target ∩ Ω ∧
        ⇑(Ψ j) '' ((openBox (n := k + 1) (fun _ => -1) (fun _ => 1) : Set (Fin (k + 1) → ℝ)) ∩
            {y | y (Fin.last k) = 0}) = (Ψ j).target ∩ frontier (Ω : Set (Fin (k + 1) → ℝ)) ∧
        ⇑(Ψ j) '' ((openBox (n := k + 1) (fun _ => -1) (fun _ => 1) : Set (Fin (k + 1) → ℝ)) ∩
            {y | y (Fin.last k) < 0}) = (Ψ j).target \ closure (Ω : Set (Fin (k + 1) → ℝ)) := by
  classical
  have hcpt : IsCompact (frontier (Ω : Set (Fin (k + 1) → ℝ))) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hb.closure.subset frontier_subset_closure)
  choose Ψ A B hΨ using fun p : frontier (Ω : Set (Fin (k + 1) → ℝ)) =>
    X5_local_chart (Ω : Set (Fin (k + 1) → ℝ)) Ω.isOpen hΩ p.1 p.2
  obtain ⟨t, ht⟩ := hcpt.elim_finite_subcover (fun p => (Ψ p).target)
    (fun p => (Ψ p).open_target) (fun w hw => Set.mem_iUnion.2 ⟨⟨w, hw⟩, (hΨ ⟨w, hw⟩).1⟩)
  refine ⟨t.card, fun j => Ψ (t.equivFin.symm j).1, t.sup fun p => A p ⊔ B p, ?_, fun j => ?_⟩
  · intro w hw
    obtain ⟨p, hp, hwp⟩ := Set.mem_iUnion₂.1 (ht hw)
    refine Set.mem_iUnion.2 ⟨t.equivFin ⟨p, hp⟩, ?_⟩
    simpa using hwp
  · obtain ⟨-, hsrc, hlip, h1, h2, h3⟩ := hΨ (t.equivFin.symm j).1
    refine ⟨hsrc, ?_, h1, h2, h3⟩
    have hle : A (t.equivFin.symm j).1 ⊔ B (t.equivFin.symm j).1 ≤ t.sup fun p => A p ⊔ B p :=
      Finset.le_sup (f := fun p => A p ⊔ B p) (t.equivFin.symm j).2
    exact X5_LipPair_mono hlip (le_sup_left.trans hle) (le_sup_right.trans hle)

end PLaplace

end
