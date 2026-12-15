/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Analytic.NativeFin13LocalHolomorphicBasis
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Ring

/-! # Native Fin13 Unique Holomorphic Germs

Support for the physical clock synchronization theorem. -/

open Complex Filter Matrix Set
open scoped MatrixGroups Topology UpperHalfPlane unitInterval

namespace C179Analytic

/-- Uniqueness at a fixed nonzero root/log state needs only continuity
of the representatives and their local analytic equations. -/
public theorem equal_lift_germs {q : ℂ} (H U₁ V₁ U₂ V₂ : ℂ → ℂ)
    (hU₁ : ContinuousAt U₁ q) (hU₂ : ContinuousAt U₂ q)
    (hV₁ : ContinuousAt V₁ q) (hV₂ : ContinuousAt V₂ q)
    (hn : U₁ q ≠ 0) (hu : U₁ q = U₂ q) (hv : V₁ q = V₂ q)
    (h₁ : ∀ᶠ z in 𝓝 q, U₁ z ^ 2 = H z ^ 2 - 1 ∧ exp (V₁ z) = H z + U₁ z)
    (h₂ : ∀ᶠ z in 𝓝 q, U₂ z ^ 2 = H z ^ 2 - 1 ∧ exp (V₂ z) = H z + U₂ z) :
    (U₁ =ᶠ[𝓝 q] U₂) ∧ (V₁ =ᶠ[𝓝 q] V₂) := by
  have hUn : U₁ q + U₂ q ≠ 0 := by
    rw [← hu, ← two_mul]
    exact mul_ne_zero (by norm_num) hn
  have hRoot : U₁ =ᶠ[𝓝 q] U₂ := by
    filter_upwards [(hU₁.add hU₂).eventually_ne hUn, h₁, h₂] with z hnz h1 h2
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h1.1.trans h2.1.symm) with he | he
    · exact he
    · exact (hnz (by change U₁ z + U₂ z = 0; rw [he, neg_add_cancel])).elim
  have hStrip : ∀ᶠ z in 𝓝 q, (V₁ z - V₂ z).im ∈ Ioo (-Real.pi) Real.pi := by
    have hd : ContinuousAt (fun z => V₁ z - V₂ z) q := hV₁.sub hV₂
    apply (continuous_im.continuousAt.comp hd).eventually_mem
    apply isOpen_Ioo.mem_nhds
    change (V₁ q - V₂ q).im ∈ Ioo (-Real.pi) Real.pi
    rw [hv, sub_self, zero_im]
    exact ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩
  refine ⟨hRoot, ?_⟩
  filter_upwards [hRoot, h₁, h₂, hStrip] with z hr h1 h2 hIm
  have he : exp (V₁ z - V₂ z) = 1 := by
    rw [exp_sub, h1.2, hr, ← h2.2, div_self (exp_ne_zero _)]
  have hl := log_exp hIm.1 hIm.2.le
  rw [he, log_one] at hl
  exact sub_eq_zero.mp hl.symm

/-- The local holomorphic representatives of the actual native physical basis
loop are unique as germs, among branches with the same central lifted states. -/
public theorem native_B1_fin13_physical_basis_unique_holomorphic_germs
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
        (∀ᶠ τ in 𝓝 t, W j τ = U (P τ) ∧ L j τ = V (P τ)) ∧
        ∀ U' V' : ℂ → ℂ, AnalyticAt ℂ U' (P t) → AnalyticAt ℂ V' (P t) →
          U' (P t) = W j t → V' (P t) = L j t →
          (∀ᶠ z in 𝓝 (P t), U' z ^ 2 = R j z ∧ exp (V' z) = H j z + U' z) →
          (U =ᶠ[𝓝 (P t)] U') ∧ (V =ᶠ[𝓝 (P t)] V') := by
  intro p site center hi lo F H R t₀ s ℓ
  obtain ⟨P, hP, W, L, hEnds, hVals, hGerms⟩ :=
    native_B1_fin13_physical_basis_period_local_holomorphic Γ u v k i ha hm hp
  refine ⟨P, hP, W, L, hEnds, hVals, ?_⟩
  intro j t
  obtain ⟨U, V, haU, haV, hU, hV, hEq, hPaths⟩ := hGerms j t
  refine ⟨U, V, haU, haV, hU, hV, hEq, hPaths, ?_⟩
  intro U' V' haU' haV' hU' hV' hEq'
  exact equal_lift_germs (H j) U V U' V' haU.continuousAt haU'.continuousAt
    haV.continuousAt haV'.continuousAt (hU.symm ▸ (hVals j t).1)
    (hU.trans hU'.symm) (hV.trans hV'.symm) hEq hEq'

end C179Analytic
