/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Analytic.NativeFin13PhysicalBasisPeriod
import LeanPool.C179Clock.C179Analytic.ComplexLogAnalyticCore
import Mathlib.Tactic.Ring

/-! # Native Fin13 Local Holomorphic Basis

Support for the physical clock synchronization theorem. -/

open Complex Filter Matrix Set
open scoped MatrixGroups Topology UpperHalfPlane unitInterval

namespace C179Analytic

/-- A primitive exact local description of a continuous square-root and
logarithmic lift, using only the named continuous data and the nonzero
analytic branches at the chosen base point. -/
private theorem analytic_description_of_lifts {X : Type*} [TopologicalSpace X]
    (P W L : X → ℂ) (t : X) (H : ℂ → ℂ) (hH : AnalyticAt ℂ H (P t))
    (hP : ContinuousAt P t) (hW : ContinuousAt W t) (hL : ContinuousAt L t)
    (hWne : W t ≠ 0) (hSq : ∀ a, W a ^ 2 = H (P a) ^ 2 - 1)
    (hExp : ∀ a, exp (L a) = H (P a) + W a) :
    ∃ U V : ℂ → ℂ, AnalyticAt ℂ U (P t) ∧ AnalyticAt ℂ V (P t) ∧
      U (P t) = W t ∧ V (P t) = L t ∧
      (∀ᶠ z in 𝓝 (P t), U z ^ 2 = H z ^ 2 - 1 ∧ exp (V z) = H z + U z) ∧
      ∀ᶠ a in 𝓝 t, W a = U (P a) ∧ L a = V (P a) := by
  let R (z : ℂ) := H z ^ 2 - 1
  have hR : AnalyticAt ℂ R (P t) := (hH.pow 2).sub analyticAt_const
  have hRne : R (P t) ≠ 0 := by
    change H (P t) ^ 2 - 1 ≠ 0
    rw [← hSq t]
    exact pow_ne_zero 2 hWne
  let A (z : ℂ) := R z / R (P t)
  have hA : AnalyticAt ℂ A (P t) := hR.div analyticAt_const hRne
  have hA1 : A (P t) = 1 := div_self hRne
  have hAslit : A (P t) ∈ slitPlane := by simp [hA1]
  let U (z : ℂ) := W t * A z ^ (1/2 : ℂ)
  have hU : AnalyticAt ℂ U (P t) := analyticAt_const.mul (hA.cpow analyticAt_const hAslit)
  have hUAt : U (P t) = W t := by simp [U, hA1]
  have hUSq (z : ℂ) : U z ^ 2 = R z := by
    unfold U
    rw [mul_pow, show (A z ^ (1/2 : ℂ)) ^ (2 : ℕ) = A z by
      simpa only [one_div] using Complex.cpow_ofNat_inv_pow (A z) 2, hSq t]
    change R (P t) * (R z / R (P t)) = R z
    field_simp [hRne]
  have hSameW : ∀ᶠ a in 𝓝 t, W a = U (P a) := by
    have hn : W t + U (P t) ≠ 0 := by
      rw [hUAt, ← two_mul]
      exact mul_ne_zero (by norm_num) hWne
    have hsum : ContinuousAt (fun a => W a + U (P a)) t := hW.add (hU.continuousAt.comp hP)
    filter_upwards [hsum.eventually_ne hn] with a ha
    have hq : W a ^ 2 = U (P a) ^ 2 := (hSq a).trans (hUSq (P a)).symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hq with he | he
    · exact he
    · exact (ha (by rw [he, neg_add_cancel])).elim
  let E (z : ℂ) := H z + U z
  have hE : AnalyticAt ℂ E (P t) := hH.add hU
  have hEAt : E (P t) = exp (L t) := by unfold E; rw [hUAt, hExp]
  have hEne : E (P t) ≠ 0 := hEAt ▸ exp_ne_zero (L t)
  let B (z : ℂ) := E z / E (P t)
  have hB : AnalyticAt ℂ B (P t) := hE.div analyticAt_const hEne
  have hB1 : B (P t) = 1 := div_self hEne
  have hBslit : B (P t) ∈ slitPlane := by simp [hB1]
  let V (z : ℂ) := L t + log (B z)
  have hV : AnalyticAt ℂ V (P t) := analyticAt_const.add (hB.clog hBslit)
  have hVAt : V (P t) = L t := by simp [V, hB1]
  have hVExp : ∀ᶠ z in 𝓝 (P t), exp (V z) = H z + U z := by
    filter_upwards [hB.continuousAt.eventually_ne (slitPlane_ne_zero hBslit)] with z hz
    unfold V
    rw [exp_add, exp_log hz, ← hEAt]
    change E (P t) * (E z / E (P t)) = E z
    field_simp [hEne]
  have hLnear : ∀ᶠ a in 𝓝 t, (L a - V (P a)).im ∈ Ioo (-Real.pi) Real.pi := by
    have hd : ContinuousAt (fun a => L a - V (P a)) t := hL.sub (hV.continuousAt.comp hP)
    apply (continuous_im.continuousAt.comp hd).eventually_mem
    apply isOpen_Ioo.mem_nhds
    change (L t - V (P t)).im ∈ Ioo (-Real.pi) Real.pi
    rw [hVAt, sub_self, zero_im]
    exact ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩
  refine ⟨U, V, hU, hV, hUAt, hVAt, hVExp.mono (fun z hz => ⟨hUSq z, hz⟩), ?_⟩
  filter_upwards [hSameW, hP.eventually hVExp, hLnear] with a hwa hva hclose
  refine ⟨hwa, ?_⟩
  have he : exp (L a - V (P a)) = 1 := by
    rw [exp_sub, hExp, hwa, ← hva, div_self (exp_ne_zero _)]
  have hEq := log_exp hclose.1 hclose.2.le
  rw [he, log_one] at hEq
  exact sub_eq_zero.mp hEq.symm

private theorem native_height_analytic_at_nonzero (x : ℝ) (p : ℍ) (z : ℂ) (hz : z ≠ 0) :
    AnalyticAt ℂ (b1NativeHeightCosh x p) z := by
  have hid : AnalyticAt ℂ (fun w : ℂ => w) z := analyticAt_id
  have hn : (2 : ℂ) * z * (p.im : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hz) (ofReal_ne_zero.mpr p.im_ne_zero)
  unfold b1NativeHeightCosh
  exact ((analyticAt_const.add (hid.pow 2)).add analyticAt_const).div
    ((analyticAt_const.mul hid).mul analyticAt_const) hn

/-- Each point along the checked native physical loop admits analytic
base-variable root and log representatives which match the actual lifted
path nearby, including the center. Not a polynomial-relation theorem. -/
public theorem native_B1_fin13_physical_basis_period_local_holomorphic
    (Γ : Subgroup PGL(2, ℝ)) (u v : ℍ) (k : Fin 13 → Γ) (i : Fin 13)
    (ha : ∀ j, v.re ≠ ((k j)⁻¹ • u).re)
    (hm : ∀ j l, v.re ≠ (((k j)⁻¹ • u).re + ((k l)⁻¹ • u).re) / 2)
    (hp : Function.Injective (fun j => (k j)⁻¹ • u)) :
    let p : Fin 13 → ℍ := fun j => (k j)⁻¹ • u
    let site : Fin 13 ⊕ Fin 13 → ℍ := Sum.elim p p
    let center : Fin 13 ⊕ Fin 13 → ℝ := Sum.elim (fun j => -(p j).im) (fun j => (p j).im)
    let hi : Fin 13 ⊕ Fin 13 → ℂ := fun j => ⟨center j, |v.re - (site j).re|⟩
    let lo : Fin 13 ⊕ Fin 13 → ℂ := fun j => ⟨center j, -|v.re - (site j).re|⟩
    let F : Set ℂ := insert 0 (range hi ∪ range lo)
    let H (j : Fin 13) (z : ℂ) := b1NativeHeightCosh v.re (p j) z
    let R (j : Fin 13) (z : ℂ) := H j z ^ 2 - 1
    let t₀ : ℂ := (v.im : ℂ)
    let s (j : Fin 13) := (H j t₀ ^ 2 - 1) ^ (1/2 : ℂ)
    let ℓ (j : Fin 13) := b1NativeHeightLog v.re (p j) t₀
    ∃ P : Path t₀ t₀, (∀ t : I, P t ∉ F) ∧ ∃ W L : Fin 13 → C(I, ℂ),
      (∀ j, W j 0 = s j ∧ W j 0 = exp (ℓ j) - H j t₀ ∧ W j 1 = s j ∧ L j 0 = ℓ j ∧
        L j 1 - L j 0 = if j = i then 4 * (Real.pi : ℂ) * Complex.I else 0) ∧
      (∀ j (t : I), W j t ≠ 0 ∧ W j t ^ 2 = R j (P t) ∧ exp (L j t) = H j (P t) + W j t) ∧
      ∀ j (t : I), ∃ U V : ℂ → ℂ, AnalyticAt ℂ U (P t) ∧ AnalyticAt ℂ V (P t) ∧
        U (P t) = W j t ∧ V (P t) = L j t ∧
        (∀ᶠ z in 𝓝 (P t), U z ^ 2 = R j z ∧ exp (V z) = H j z + U z) ∧
        ∀ᶠ τ in 𝓝 t, W j τ = U (P τ) ∧ L j τ = V (P τ) := by
  intro p site center hi lo F H R t₀ s ℓ
  obtain ⟨P, hP, W, L, hEnds, hVals⟩ :=
    native_B1_fin13_physical_basis_period Γ u v k i ha hm hp
  refine ⟨P, hP, W, L, hEnds, hVals, ?_⟩
  intro j t
  have hn : P t ≠ 0 := fun he => hP t (mem_insert_iff.mpr (Or.inl he))
  exact analytic_description_of_lifts P (W j) (L j) t (H j)
    (native_height_analytic_at_nonzero v.re (p j) (P t) hn)
    P.continuous.continuousAt (W j).continuous.continuousAt (L j).continuous.continuousAt
    (hVals j t).1 (fun a => (hVals j a).2.1) (fun a => (hVals j a).2.2)

end C179Analytic
