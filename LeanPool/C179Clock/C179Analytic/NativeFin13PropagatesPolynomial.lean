/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Analytic.NativeFin13UniqueHolomorphicGerms
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.Clopen

/-! # Native Fin13 Propagates Polynomial

Support for the physical clock synchronization theorem. -/

open Complex Filter Matrix Metric Set
open scoped MatrixGroups Topology UpperHalfPlane unitInterval

namespace C179Analytic

/-- A multivariate polynomial of functions analytic at a point is analytic there. -/
public theorem analytic_polynomial_eval {A : Type*} (q : MvPolynomial A ℂ)
    (f : A → ℂ → ℂ) (w : ℂ) (hf : ∀ a, AnalyticAt ℂ (f a) w) :
    AnalyticAt ℂ (fun z => MvPolynomial.eval (fun a => f a z) q) w := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using
      (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => a) w)
  | add a b ha hb =>
      have he : (fun z => MvPolynomial.eval (fun j => f j z) (a + b)) =
          (fun z => MvPolynomial.eval (fun j => f j z) a + MvPolynomial.eval (fun j => f j z) b) :=
            by
        funext z
        exact MvPolynomial.eval_add ..
      rw [he]
      exact ha.add hb
  | mul_X a b ha =>
      have he : (fun z => MvPolynomial.eval (fun j => f j z) (a * MvPolynomial.X b)) =
          (fun z => MvPolynomial.eval (fun j => f j z) a * f b z) := by
        funext z
        rw [MvPolynomial.eval_mul, MvPolynomial.eval_X]
      rw [he]
      exact ha.mul (hf b)

/-- A fixed polynomial in the complex height and the thirteen logarithms
propagates as an identity of germs along the actual native basis loop.
The polynomial itself and every coefficient are unchanged. -/
public theorem native_B1_fin13_propagate_polynomial_germ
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
    ∃ (P : Path t₀ t₀) (W L : Fin 13 → C(I, ℂ)) (U V : I → Fin 13 → ℂ → ℂ),
      (∀ t : I, P t ∉ F) ∧
      (∀ j, W j 0 = s j ∧ W j 0 = exp (ℓ j) - H j t₀ ∧ W j 1 = s j ∧ L j 0 = ℓ j ∧
        L j 1 - L j 0 = if j = i then 4 * (Real.pi : ℂ) * Complex.I else 0) ∧
      (∀ j (t : I), W j t ≠ 0 ∧ W j t ^ 2 = R j (P t) ∧ exp (L j t) = H j (P t) + W j t) ∧
      (∀ (t : I) (j : Fin 13), AnalyticAt ℂ (U t j) (P t) ∧ AnalyticAt ℂ (V t j) (P t) ∧
        U t j (P t) = W j t ∧ V t j (P t) = L j t ∧
        (∀ᶠ z in 𝓝 (P t), U t j z ^ 2 = R j z ∧ exp (V t j z) = H j z + U t j z) ∧
        ∀ᶠ τ in 𝓝 t, W j τ = U t j (P τ) ∧ L j τ = V t j (P τ)) ∧
      ∀ f : MvPolynomial (Option (Fin 13)) ℂ,
        ((fun z => MvPolynomial.eval (fun a => a.elim z (fun j => V 0 j z)) f) =ᶠ[𝓝 t₀] 0) →
        (∀ t : I, (fun z => MvPolynomial.eval (fun a => a.elim z (fun j => V t j z)) f) =ᶠ[𝓝 (P t)]
          0) ∧
        ((fun z => MvPolynomial.eval (fun a => a.elim z (fun j => V 1 j z)) f) =ᶠ[𝓝 t₀] 0) := by
  intro p site center hi lo F H R t₀ s ℓ
  obtain ⟨P, hP, W, L, hEnds, hVals, hGerms⟩ :=
    native_B1_fin13_physical_basis_unique_holomorphic_germs Γ u v k i ha hm hp
  choose U V hU hV hu hv hEq hPath hUnique using fun (t : I) (j : Fin 13) => hGerms j t
  refine ⟨P, W, L, U, V, hP, hEnds, hVals,
    fun t j => ⟨hU t j, hV t j, hu t j, hv t j, hEq t j, hPath t j⟩, ?_⟩
  intro f hf
  let A (t : I) (z : ℂ) := MvPolynomial.eval (fun o => o.elim z (fun j => V t j z)) f
  let Z : Set I := {t | A t =ᶠ[𝓝 (P t)] 0}
  -- A relatively local equivalence of zero germs, not just path samples.
  have hLoc (t : I) : ∀ᶠ y in 𝓝 t, (y ∈ Z ↔ t ∈ Z) := by
    have hCharts (j : Fin 13) : ∀ᶠ z in 𝓝 (P t),
        AnalyticAt ℂ (U t j) z ∧ AnalyticAt ℂ (V t j) z ∧
          U t j z ^ 2 = R j z ∧ exp (V t j z) = H j z + U t j z := by
      filter_upwards [(hU t j).eventually_analyticAt, (hV t j).eventually_analyticAt, hEq t j]
        with z hz₁ hz₂ hze
      exact ⟨hz₁, hz₂, hze⟩
    have hAll : {z | ∀ j, AnalyticAt ℂ (U t j) z ∧ AnalyticAt ℂ (V t j) z ∧
        U t j z ^ 2 = R j z ∧ exp (V t j z) = H j z + U t j z} ∈ 𝓝 (P t) :=
      Filter.eventually_all.mpr hCharts
    obtain ⟨r, hr, hDisk⟩ := Metric.mem_nhds_iff.mp hAll
    have hPoly : AnalyticOnNhd ℂ (A t) (ball (P t) r) := by
      intro z hz
      have hCoords : ∀ o : Option (Fin 13),
          AnalyticAt ℂ (fun a => o.elim a (fun j => V t j a)) z := by
        intro o
        cases o with
        | none => exact analyticAt_id
        | some j => exact (hDisk hz j).2.1
      exact analytic_polynomial_eval f _ z hCoords
    have hPt : P t ∈ ball (P t) r := mem_ball_self hr
    have hCand : ∀ᶠ y in 𝓝 t, P y ∈ ball (P t) r :=
      P.continuous.continuousAt.eventually_mem (isOpen_ball.mem_nhds hPt)
    filter_upwards [hCand, Filter.eventually_all.mpr (hPath t)] with y hy hpy
    have hBaseN : ball (P t) r ∈ 𝓝 (P y) := isOpen_ball.mem_nhds hy
    have hVmatch (j : Fin 13) : V t j =ᶠ[𝓝 (P y)] V y j := by
      have hq : ∀ᶠ z in 𝓝 (P y), U t j z ^ 2 = R j z ∧ exp (V t j z) = H j z + U t j z := by
        filter_upwards [hBaseN] with z hz
        exact (hDisk hz j).2.2
      exact (hUnique y j (U t j) (V t j) (hDisk hy j).1 (hDisk hy j).2.1
        (hpy j).1.symm (hpy j).2.symm hq).2.symm
    have hEvalMatch : A t =ᶠ[𝓝 (P y)] A y := by
      filter_upwards [Filter.eventually_all.mpr hVmatch] with z hz
      change MvPolynomial.eval (fun o => o.elim z (fun j => V t j z)) f =
        MvPolynomial.eval (fun o => o.elim z (fun j => V y j z)) f
      apply congrArg (fun values : Option (Fin 13) → ℂ => MvPolynomial.eval values f)
      funext o
      cases o with
      | none => rfl
      | some j => exact hz j
    change (A y =ᶠ[𝓝 (P y)] 0) ↔ (A t =ᶠ[𝓝 (P t)] 0)
    have hConnected : IsPreconnected (ball (P t) r) := isPreconnected_ball
    constructor
    · intro hy0
      have h0 := hPoly.eqOn_zero_of_preconnected_of_eventuallyEq_zero hConnected hy
        (hEvalMatch.trans hy0)
      filter_upwards [ball_mem_nhds (P t) hr] with z hz
      exact h0 hz
    · intro ht0
      have h0 := hPoly.eqOn_zero_of_preconnected_of_eventuallyEq_zero hConnected hPt ht0
      exact hEvalMatch.symm.trans (by filter_upwards [hBaseN] with z hz; exact h0 hz)
  have hClopen : IsClopen Z := by
    constructor
    · apply isOpen_compl_iff.mp
      apply isOpen_iff_eventually.mpr
      intro t ht
      filter_upwards [hLoc t] with y hy
      exact fun hzy => ht (hy.mp hzy)
    · apply isOpen_iff_eventually.mpr
      intro t ht
      filter_upwards [hLoc t] with y hy
      exact hy.mpr ht
  have hStart : (0 : I) ∈ Z := by
    change A 0 =ᶠ[𝓝 (P 0)] 0
    rw [P.source]
    exact hf
  have hProd : ∀ t : I, A t =ᶠ[𝓝 (P t)] 0 := by
    intro t
    have ht : t ∈ Z := (hClopen.eq_univ ⟨0, hStart⟩).symm ▸ mem_univ t
    exact ht
  refine ⟨hProd, ?_⟩
  have hEnd := hProd 1
  rwa [P.target] at hEnd

end C179Analytic
