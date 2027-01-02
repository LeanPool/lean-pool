/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module
public import LeanPool.Gichev.Gichev.Linear

/-!
# Factoring a pair of forms at a tangent direction
-/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev
open MvPolynomial Finset Module Filter Topology Division

variable {f g : Form} {n : ℕ} {p : Point}

theorem pair_zero (f g : Form) (p : Point) :
    pairAt f g p = 0 ↔ onChart f p = 0 ∧ onChart g p = 0 := Complex.ext_iff

theorem pair_cont (f g : Form) : Continuous (pairAt f g) := by
  refine ((Complex.continuous_ofReal.comp (onChart_continuous f)).add
    ((Complex.continuous_ofReal.comp (onChart_continuous g)).mul
      (continuous_const (y := Complex.I)))).congr ?_
  exact fun p => Complex.re_add_im (pairAt f g p)

variable (A : Rows n f g p)

/-- The linear approximation to the pair at its common zero, evaluated on `q - p`. -/
def tangentMap (q : Point) := lin (pairAt A.a A.c p) (pairAt A.b A.d p) (q - p)
theorem tangentMap_cont : Continuous (tangentMap A) := by unfold tangentMap lin; fun_prop

theorem cross_jac :
    cross (pairAt A.a A.c p) (pairAt A.b A.d p) = jacobian f g p := by
  rw [← A.at_root]
  simp [cross, pairAt, Rows.det, onChart, mul_comm]

theorem tangentMap_ne (h : jacobian f g p ≠ 0) {q : Point} (hq : q ≠ p) : tangentMap A q ≠ 0 :=
  lin_ne_zero (by rwa [cross_jac]) (sub_ne_zero.mpr hq)

theorem at_tangentMap : tangentMap A p = 0 := by simp [tangentMap, lin]

theorem expand_pair (q : Point) :
    pairAt f g q = lin (pairAt A.a A.c q) (pairAt A.b A.d q) (q - p) := by
  have h₁ := congrArg (eval (affine q)) A.first
  have h₂ := congrArg (eval (affine q)) A.second
  apply Complex.ext <;> simp [lin, pairAt, onChart]
  · simpa [affine] using h₁
  · simpa [affine] using h₂

theorem lin_smul (a b : ℂ) (v : Point) (t : ℝ) :
    lin a b (t • v) = (t : ℂ) * lin a b v := by simp [lin]; ring

/-- At a simple real zero, division by the tangentMap extends continuously with value 1. -/
theorem divide_tangentMap (h : jacobian f g p ≠ 0) :
    ContinuousAt (fun q => if q = p then (1 : ℂ) else pairAt f g q / tangentMap A q) p := by
  classical
  let L (q v : Point) := lin (pairAt A.a A.c q) (pairAt A.b A.d q) v
  have hn {v : Point} (hv : v ≠ 0) : L p v ≠ 0 :=
    lin_ne_zero (by rwa [cross_jac]) hv
  have ca := pair_cont A.a A.c
  have cb := pair_cont A.b A.d
  have hc : Continuous (fun w : Point × Point => L w.1 w.2) := by
    unfold L lin; fun_prop
  have hc' : Continuous (fun w : Point × Point => L p w.2) := by
    unfold L lin; fun_prop
  simp only [ContinuousAt, ite_true]
  apply tendsto_def.mpr
  intro V hV
  have he : ∀ᶠ q in 𝓝 p, ∀ v ∈ Metric.sphere (0 : Point) 1, L q v / L p v ∈ V := by
    apply uniform_compact (isCompact_sphere _ _)
    intro v hv
    have hv' : v ≠ 0 := by intro hh; simp [hh] at hv
    have ht : Tendsto (fun w : Point × Point => L w.1 w.2 / L p w.2)
        (𝓝 (p, v)) (𝓝 (L p v / L p v)) :=
      (hc.continuousAt.div hc'.continuousAt (hn hv')).tendsto
    rw [div_self (hn hv')] at ht
    exact ht.eventually hV
  filter_upwards [he] with q hq
  simp only [Set.mem_preimage]
  split
  · exact mem_of_mem_nhds hV
  next hqp =>
    have hv := sub_ne_zero.mpr hqp
    have hm : ‖q - p‖⁻¹ • (q - p) ∈ Metric.sphere (0 : Point) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg
        (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    have hh := hq _ hm
    simp only [L, lin_smul, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr
      (inv_ne_zero (norm_ne_zero_iff.mpr hv)))] at hh
    rw [expand_pair A]
    exact hh

end ForgetDB.Harmonics.Signed.Gichev
