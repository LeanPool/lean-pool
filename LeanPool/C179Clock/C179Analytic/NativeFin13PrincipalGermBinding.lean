/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Analytic.NativeFin13EndpointTranslation
import LeanPool.C179Clock.C179Analytic.ComplexLogAnalyticCore
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Native Fin13 Principal Germ Binding

Support for the physical clock synchronization theorem. -/

open Complex Filter Matrix Set
open scoped MatrixGroups Topology UpperHalfPlane unitInterval

namespace C179Analytic

/-- Thin coordinate computation only; no physical-distance or RatFunc
evaluator bundle is needed to check analyticity at the positive height. -/
private theorem principal_height_germs
    (x t : ℝ) (p : ℍ) (ht : 0 < t) (hx : x ≠ p.re) :
    let c : ℝ := 1 + ((x - p.re)^2 + (t-p.im)^2)/(2*t*p.im)
    let H := b1NativeHeightCosh x p
    let S (z : ℂ) := (H z ^ 2 - 1) ^ (1/2 : ℂ)
    let A := b1NativeHeightLog x p
    H (t : ℂ) = (c : ℂ) ∧ 1 < c ∧
      AnalyticAt ℂ S (t : ℂ) ∧ AnalyticAt ℂ A (t : ℂ) ∧
      ∀ᶠ z in 𝓝 (t : ℂ), S z ^ 2 = H z ^ 2 - 1 ∧ exp (A z) = H z + S z := by
  intro c H S A
  have him : 0 < p.im := p.im_pos
  have hd : 0 < 2 * t * p.im := by positivity
  have hnum : 0 < (x - p.re)^2 + (t-p.im)^2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hx)) (sq_nonneg _)
  have hc : 1 < c := lt_add_of_pos_right 1 (div_pos hnum hd)
  have hH : H (t : ℂ) = (c : ℂ) := by
    dsimp [H, c, b1NativeHeightCosh]
    push_cast
    have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    have hp' : (p.im : ℂ) ≠ 0 := ofReal_ne_zero.mpr him.ne'
    field_simp [ht', hp']
    ring
  have haH : AnalyticAt ℂ H (t : ℂ) := by
    have hid : AnalyticAt ℂ (fun w : ℂ => w) (t : ℂ) := analyticAt_id
    have hden : 2 * (t : ℂ) * (p.im : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr ht.ne'))
        (ofReal_ne_zero.mpr him.ne')
    unfold H b1NativeHeightCosh
    exact ((analyticAt_const.add (hid.pow 2)).add analyticAt_const).div
      ((analyticAt_const.mul hid).mul analyticAt_const) hden
  let R (z : ℂ) := H z^2-1
  have hR : AnalyticAt ℂ R (t : ℂ) := (haH.pow 2).sub analyticAt_const
  have hRpos : 0 < c^2 - 1 := by nlinarith [sq_nonneg (c - 1)]
  have hRval : R (t : ℂ) = ((c^2 - 1 : ℝ) : ℂ) := by
    unfold R
    rw [hH]
    push_cast
    rfl
  have hRslit : R (t : ℂ) ∈ slitPlane := hRval.symm ▸ ofReal_mem_slitPlane.mpr hRpos
  have haS : AnalyticAt ℂ S (t : ℂ) := hR.cpow analyticAt_const hRslit
  have hSval : S (t : ℂ) = ((((c ^ 2 - 1) ^ (1 / 2 : ℝ)) : ℝ) : ℂ) := by
    change R (t : ℂ) ^ (1/2 : ℂ) = _
    rw [hRval]
    simpa only [ofReal_div, ofReal_one, ofReal_ofNat] using
      (ofReal_cpow hRpos.le (1/2 : ℝ)).symm
  let E (z : ℂ) := H z + S z
  have haE : AnalyticAt ℂ E (t : ℂ) := haH.add haS
  have hEpos : 0 < (E (t : ℂ)).re := by
    unfold E
    rw [add_re, hH, hSval, ofReal_re, ofReal_re]
    exact add_pos (zero_lt_one.trans hc) (Real.rpow_pos_of_pos hRpos _)
  have hEslit : E (t : ℂ) ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hEpos)
  have haA : AnalyticAt ℂ A (t : ℂ) := haE.clog hEslit
  refine ⟨hH, hc, haS, haA, ?_⟩
  filter_upwards [haE.continuousAt.eventually_ne (slitPlane_ne_zero hEslit)] with z hz
  refine ⟨?_, ?_⟩
  · simpa only [S, one_div] using Complex.cpow_ofNat_inv_pow (H z ^ 2 - 1) 2
  · exact exp_log hz

-- Exact same private base uniqueness proof as in the endpoint translation parent.
/-- Bind the physical loop's initial analytic representatives to the named
principal root and native principal log. The exact basis translation therefore
preserves any same polynomial relation of the named logarithms as germs. -/
public theorem native_B1_fin13_named_principal_germ_binding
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
    let Sr (j : Fin 13) (z : ℂ) := (H j z ^ 2 - 1) ^ (1/2 : ℂ)
    let Lr (j : Fin 13) (z : ℂ) := b1NativeHeightLog v.re (p j) z
    let s (j : Fin 13) := Sr j t₀
    let ℓ (j : Fin 13) := Lr j t₀
    let delta (j : Fin 13) : ℂ := if j = i then 4 * (Real.pi : ℂ) * Complex.I else 0
    (∀ j : Fin 13,
      let c : ℝ := 1 + ((v.re - (p j).re)^2 + (v.im - (p j).im)^2)/(2*v.im*(p j).im)
      H j t₀ = (c : ℂ) ∧ 1 < c ∧ AnalyticAt ℂ (Sr j) t₀ ∧ AnalyticAt ℂ (Lr j) t₀ ∧
      ∀ᶠ z in 𝓝 t₀, Sr j z ^ 2 = R j z ∧ exp (Lr j z) = H j z + Sr j z) ∧
    ∃ (P : Path t₀ t₀) (W L : Fin 13 → C(I, ℂ)) (U V : I → Fin 13 → ℂ → ℂ),
      (∀ t : I, P t ∉ F) ∧
      (∀ j, W j 0 = s j ∧ W j 0 = exp (ℓ j) - H j t₀ ∧ W j 1 = s j ∧ L j 0 = ℓ j ∧
        L j 1 - L j 0 = if j = i then 4 * (Real.pi : ℂ) * Complex.I else 0) ∧
      (∀ j (t : I), W j t ≠ 0 ∧ W j t ^ 2 = R j (P t) ∧ exp (L j t) = H j (P t) + W j t) ∧
      (∀ (t : I) (j : Fin 13), AnalyticAt ℂ (U t j) (P t) ∧ AnalyticAt ℂ (V t j) (P t) ∧
        U t j (P t) = W j t ∧ V t j (P t) = L j t ∧
        (∀ᶠ z in 𝓝 (P t), U t j z ^ 2 = R j z ∧ exp (V t j z) = H j z + U t j z) ∧
        ∀ᶠ τ in 𝓝 t, W j τ = U t j (P τ) ∧ L j τ = V t j (P τ)) ∧
      (∀ j, (U 0 j =ᶠ[𝓝 t₀] Sr j) ∧ (V 0 j =ᶠ[𝓝 t₀] Lr j) ∧
        (U 1 j =ᶠ[𝓝 t₀] Sr j) ∧ (V 1 j =ᶠ[𝓝 t₀] (fun z => Lr j z + delta j))) ∧
      ∀ f : MvPolynomial (Option (Fin 13)) ℂ,
        ((fun z => MvPolynomial.eval (fun a => a.elim z (fun j => Lr j z)) f) =ᶠ[𝓝 t₀] 0) →
        ((fun z => MvPolynomial.eval (fun a => a.elim z (fun j => Lr j z + delta j)) f) =ᶠ[𝓝 t₀] 0)
          := by
  intro p site center hi lo F H R t₀ Sr Lr s ℓ delta
  have hPrincipal (j : Fin 13) :
      let c : ℝ := 1 + ((v.re - (p j).re)^2 + (v.im - (p j).im)^2)/(2*v.im*(p j).im)
      H j t₀ = (c : ℂ) ∧ 1 < c ∧ AnalyticAt ℂ (Sr j) t₀ ∧ AnalyticAt ℂ (Lr j) t₀ ∧
      ∀ᶠ z in 𝓝 t₀, Sr j z ^ 2 = R j z ∧ exp (Lr j z) = H j z + Sr j z :=
    principal_height_germs v.re v.im (p j) v.im_pos (ha j)
  refine ⟨hPrincipal, ?_⟩
  obtain ⟨P, W, L, U, V, hP, hEnds, hVals, hCharts, hEndpoint, hTransfer⟩ :=
    native_B1_fin13_endpoint_translation Γ u v k i ha hm hp
  have hStartMatch (j : Fin 13) : (U 0 j =ᶠ[𝓝 t₀] Sr j) ∧ (V 0 j =ᶠ[𝓝 t₀] Lr j) := by
    have h0 := hCharts 0 j
    rw [P.source] at h0
    have hU0 : U 0 j t₀ = Sr j t₀ := h0.2.2.1.trans (hEnds j).1
    have hV0 : V 0 j t₀ = Lr j t₀ := h0.2.2.2.1.trans (hEnds j).2.2.2.1
    have hne : U 0 j t₀ ≠ 0 := by rw [h0.2.2.1]; exact (hVals j 0).1
    have hm := hPrincipal j
    exact equal_lift_germs (H j) (U 0 j) (V 0 j) (Sr j) (Lr j)
      h0.1.continuousAt hm.2.2.1.continuousAt h0.2.1.continuousAt hm.2.2.2.1.continuousAt
      hne hU0 hV0 h0.2.2.2.2.1 hm.2.2.2.2
  have hFinal (j : Fin 13) :
      (U 0 j =ᶠ[𝓝 t₀] Sr j) ∧ (V 0 j =ᶠ[𝓝 t₀] Lr j) ∧
        (U 1 j =ᶠ[𝓝 t₀] Sr j) ∧ (V 1 j =ᶠ[𝓝 t₀] (fun z => Lr j z + delta j)) := by
    refine ⟨(hStartMatch j).1, (hStartMatch j).2, (hEndpoint j).1.trans (hStartMatch j).1, ?_⟩
    exact (hEndpoint j).2.trans ((hStartMatch j).2.mono (fun z hz => congrArg (fun q => q + delta
      j) hz))
  refine ⟨P, W, L, U, V, hP, hEnds, hVals, hCharts, hFinal, ?_⟩
  intro f hf
  have hReplace (offset : Fin 13 → ℂ) :
      (fun z => MvPolynomial.eval (fun a => a.elim z (fun j => V 0 j z + offset j)) f) =ᶠ[𝓝 t₀]
        (fun z => MvPolynomial.eval (fun a => a.elim z (fun j => Lr j z + offset j)) f) := by
    have hall : ∀ᶠ z in 𝓝 t₀, ∀ j, V 0 j z = Lr j z :=
      Filter.eventually_all.mpr (fun j => (hStartMatch j).2)
    filter_upwards [hall] with z hz
    apply congrArg (fun values : Option (Fin 13) → ℂ => MvPolynomial.eval values f)
    funext a
    cases a with
    | none => rfl
    | some j => exact congrArg (fun q => q + offset j) (hz j)
  have hZero := hReplace (fun _ => 0)
  have hfOrig : (fun z => MvPolynomial.eval (fun a => a.elim z (fun j => V 0 j z)) f) =ᶠ[𝓝 t₀] 0 :=
    by
    simpa only [add_zero] using hZero.trans (by simpa only [add_zero] using hf)
  exact (hReplace delta).symm.trans (hTransfer f hfOrig)

end C179Analytic
