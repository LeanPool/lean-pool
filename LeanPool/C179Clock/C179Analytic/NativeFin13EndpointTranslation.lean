/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Analytic.NativeFin13PropagatesPolynomial
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Ring

/-! # Native Fin13 Endpoint Translation

Support for the physical clock synchronization theorem. -/

open Complex Filter Matrix Set
open scoped MatrixGroups Topology UpperHalfPlane unitInterval

namespace C179Analytic

-- Byte-identical reuse of the private equality lemma in
-- NativeFin13UniqueHolomorphicGerms. The parent's private lemma is not exported.
/-- The physical basis loop returns the initial root germs and translates
exactly one initial logarithm germ by 4πi. The same polynomial relation
is preserved under that translation. No principal initial germ is assumed. -/
public theorem native_B1_fin13_endpoint_translation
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
    let delta (j : Fin 13) : ℂ := if j = i then 4 * (Real.pi : ℂ) * Complex.I else 0
    ∃ (P : Path t₀ t₀) (W L : Fin 13 → C(I, ℂ)) (U V : I → Fin 13 → ℂ → ℂ),
      (∀ t : I, P t ∉ F) ∧
      (∀ j, W j 0 = s j ∧ W j 0 = exp (ℓ j) - H j t₀ ∧ W j 1 = s j ∧ L j 0 = ℓ j ∧
        L j 1 - L j 0 = if j = i then 4 * (Real.pi : ℂ) * Complex.I else 0) ∧
      (∀ j (t : I), W j t ≠ 0 ∧ W j t ^ 2 = R j (P t) ∧ exp (L j t) = H j (P t) + W j t) ∧
      (∀ (t : I) (j : Fin 13), AnalyticAt ℂ (U t j) (P t) ∧ AnalyticAt ℂ (V t j) (P t) ∧
        U t j (P t) = W j t ∧ V t j (P t) = L j t ∧
        (∀ᶠ z in 𝓝 (P t), U t j z ^ 2 = R j z ∧ exp (V t j z) = H j z + U t j z) ∧
        ∀ᶠ τ in 𝓝 t, W j τ = U t j (P τ) ∧ L j τ = V t j (P τ)) ∧
      (∀ j, (U 1 j =ᶠ[𝓝 t₀] U 0 j) ∧ (V 1 j =ᶠ[𝓝 t₀] (fun z => V 0 j z + delta j))) ∧
      ∀ f : MvPolynomial (Option (Fin 13)) ℂ,
        ((fun z => MvPolynomial.eval (fun a => a.elim z (fun j => V 0 j z)) f) =ᶠ[𝓝 t₀] 0) →
        ((fun z => MvPolynomial.eval (fun a => a.elim z (fun j => V 0 j z + delta j)) f) =ᶠ[𝓝 t₀]
          0) := by
  intro p site center hi lo F H R t₀ s ℓ delta
  obtain ⟨P, W, L, U, V, hP, hEnds, hVals, hCharts, hPropagation⟩ :=
    native_B1_fin13_propagate_polynomial_germ Γ u v k i ha hm hp
  have hDeltaExp (j : Fin 13) : exp (delta j) = 1 := by
    by_cases hj : j = i
    · simp only [delta, ite_eq_left hj]
      have hFour : (4 : ℂ) * (Real.pi : ℂ) * Complex.I =
          2 * (Real.pi : ℂ) * Complex.I + 2 * (Real.pi : ℂ) * Complex.I := by ring
      rw [hFour, exp_add, exp_two_pi_mul_I, mul_one]
    · simp [delta, hj]
  have hShift (j : Fin 13) :
      (U 1 j =ᶠ[𝓝 t₀] U 0 j) ∧ (V 1 j =ᶠ[𝓝 t₀] (fun z => V 0 j z + delta j)) := by
    have h0 := hCharts 0 j
    have h1 := hCharts 1 j
    rw [P.source] at h0
    rw [P.target] at h1
    have hUV : U 1 j t₀ = U 0 j t₀ := by
      rw [h1.2.2.1, h0.2.2.1, (hEnds j).2.2.1, (hEnds j).1]
    have hVV : V 1 j t₀ = V 0 j t₀ + delta j := by
      rw [h1.2.2.2.1, h0.2.2.2.1]
      have he : L j 1 - L j 0 = delta j := (hEnds j).2.2.2.2
      exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)
    have hne : U 1 j t₀ ≠ 0 := by
      rw [h1.2.2.1]
      exact (hVals j 1).1
    have hShiftV : AnalyticAt ℂ (fun z => V 0 j z + delta j) t₀ :=
      h0.2.1.add analyticAt_const
    have hShiftEq : ∀ᶠ z in 𝓝 t₀, U 0 j z ^ 2 = R j z ∧
        exp (V 0 j z + delta j) = H j z + U 0 j z := by
      filter_upwards [h0.2.2.2.2.1] with z hz
      refine ⟨hz.1, ?_⟩
      rw [exp_add, hDeltaExp, mul_one]
      exact hz.2
    exact equal_lift_germs (H j) (U 1 j) (V 1 j) (U 0 j) (fun z => V 0 j z + delta j)
      h1.1.continuousAt h0.1.continuousAt h1.2.1.continuousAt hShiftV.continuousAt
      hne hUV hVV h1.2.2.2.2.1 hShiftEq
  refine ⟨P, W, L, U, V, hP, hEnds, hVals, hCharts, hShift, ?_⟩
  intro f hf
  have hEnd := (hPropagation f hf).2
  have he : (fun z => MvPolynomial.eval (fun a => a.elim z (fun j => V 1 j z)) f) =ᶠ[𝓝 t₀]
      (fun z => MvPolynomial.eval (fun a => a.elim z (fun j => V 0 j z + delta j)) f) := by
    have hall : ∀ᶠ z in 𝓝 t₀, ∀ j, V 1 j z = V 0 j z + delta j :=
      Filter.eventually_all.mpr (fun j => (hShift j).2)
    filter_upwards [hall] with z hz
    apply congrArg (fun values : Option (Fin 13) → ℂ => MvPolynomial.eval values f)
    funext a
    cases a with
    | none => rfl
    | some j => exact hz j
  exact he.symm.trans hEnd

end C179Analytic
