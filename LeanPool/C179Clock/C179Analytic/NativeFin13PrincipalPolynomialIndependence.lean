/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Analytic.NativeFin13PrincipalGermBinding
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Tactic.Ring

/-! # Native Fin13 Principal Polynomial Independence

Support for the physical clock synchronization theorem. -/

open Complex Filter Matrix Metric Set
open scoped BigOperators MatrixGroups Topology UpperHalfPlane

namespace C179Analytic

-- Private theorem body reused verbatim from the checked propagation leaf.
/-- Denominator-cleared polynomial independence of height and the thirteen
named native principal log germs. The distinguished none variable is height. -/
public theorem native_B1_fin13_named_logs_no_polynomial_relation
    (Γ : Subgroup PGL(2, ℝ)) (u v : ℍ) (k : Fin 13 → Γ)
    (ha : ∀ j, v.re ≠ ((k j)⁻¹ • u).re)
    (hm : ∀ j l, v.re ≠ (((k j)⁻¹ • u).re + ((k l)⁻¹ • u).re) / 2)
    (hp : Function.Injective (fun j => (k j)⁻¹ • u)) :
    let p : Fin 13 → ℍ := fun j => (k j)⁻¹ • u
    let Lr (j : Fin 13) (z : ℂ) := b1NativeHeightLog v.re (p j) z
    let t₀ : ℂ := (v.im : ℂ)
    ∀ f : MvPolynomial (Option (Fin 13)) ℂ,
      ((fun z => MvPolynomial.eval (fun a => a.elim z (fun j => Lr j z)) f) =ᶠ[𝓝 t₀] 0) →
      f = 0 := by
  intro p Lr t₀ f hf
  classical
  let D : ℂ := 4 * (Real.pi : ℂ) * Complex.I
  have hD : D ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  let step (i : Fin 13) (d : ℂ) (j : Fin 13) := if j = i then d else 0
  let W := MvPolynomial (Option (Fin 13)) ℂ
  let vals (s : Fin 13 → ℂ) (z : ℂ) (a : Option (Fin 13)) :=
    a.elim z (fun j => Lr j z + s j)
  let rel (s : Fin 13 → ℂ) (q : W) : Prop :=
    (fun z => MvPolynomial.eval (vals s z) q) =ᶠ[𝓝 t₀] 0
  let closed (s : Fin 13 → ℂ) : Prop :=
    ∀ q, rel 0 q → rel s q
  let shift (s : Fin 13 → ℂ) (q : W) : W :=
    MvPolynomial.aeval (fun a : Option (Fin 13) => MvPolynomial.X a +
      MvPolynomial.C (a.elim 0 s)) q
  have eval_shift (a b : Fin 13 → ℂ) (q : W) (z : ℂ) :
      MvPolynomial.eval (vals b z) (shift a q) = MvPolynomial.eval (vals (a+b) z) q := by
    unfold shift
    rw [← MvPolynomial.aeval_eq_eval, MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval]
    apply congrArg (fun x : Option (Fin 13) → ℂ => MvPolynomial.eval x q)
    funext c
    rw [MvPolynomial.aeval_eq_eval, MvPolynomial.eval_add, MvPolynomial.eval_X, MvPolynomial.eval_C]
    cases c with
    | none => exact add_zero _
    | some j =>
      change Lr j z + b j + a j = Lr j z + (a j + b j)
      ring
  have rel_shift (a b : Fin 13 → ℂ) (q : W) :
      rel b (shift a q) ↔ rel (a+b) q := by
    unfold rel
    have e : (fun z => MvPolynomial.eval (vals b z) (shift a q)) =
        fun z => MvPolynomial.eval (vals (a+b) z) q := funext (eval_shift a b q)
    rw [e]
  have closed_zero : closed 0 := fun _ h => h
  have closed_add {a b : Fin 13 → ℂ} (ha' : closed a) (hb' : closed b) :
      closed (a+b) := by
    intro q hq
    have h0 : rel 0 (shift a q) := (rel_shift a 0 q).mpr (by rw [add_zero]; exact ha' q hq)
    exact (rel_shift a b q).mp (hb' _ h0)
  have at_zero (q : W) :
      rel 0 q ↔ ((fun z => MvPolynomial.eval (fun a => a.elim z (fun j => Lr j z)) q) =ᶠ[𝓝 t₀] 0)
        := by
    unfold rel
    have e : (fun z => MvPolynomial.eval (vals 0 z) q) =
        fun z => MvPolynomial.eval (fun a => a.elim z (fun j => Lr j z)) q := by
      funext z
      apply congrArg (fun g : Option (Fin 13) → ℂ => MvPolynomial.eval g q)
      funext a
      cases a <;> simp [vals]
    rw [e]
  have closed_step (i : Fin 13) : closed (step i D) := by
    have hParent := native_B1_fin13_named_principal_germ_binding Γ u v k i ha hm hp
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hTransfer⟩ := hParent
    intro q hq
    exact hTransfer.2 q ((at_zero q).mp hq)
  have closed_many (i : Fin 13) (n : ℕ) : closed (step i ((n : ℂ) * D)) := by
    induction n with
    | zero =>
      have he : step i ((0 : ℂ) * D) = 0 := by funext j; simp [step]
      rw [Nat.cast_zero, he]
      exact closed_zero
    | succ n ih =>
      have he : step i ((n : ℂ) * D) + step i D = step i ((n.succ : ℂ) * D) := by
        funext j
        by_cases hj : j = i
        · simp only [Pi.add_apply, step, ite_eq_left hj, Nat.cast_succ]
          ring
        · simp [step, hj]
      exact he ▸ closed_add ih (closed_step i)
  have closed_sum (m : Fin 13 → ℕ) (S : Finset (Fin 13)) :
      closed (∑ i ∈ S, step i ((m i : ℂ) * D)) := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using closed_zero
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi]
      exact closed_add (closed_many i (m i)) ih
  have closed_grid (m : Fin 13 → ℕ) : closed (fun i => (m i : ℂ) * D) := by
    have h := closed_sum m Finset.univ
    have he : (∑ i, step i ((m i : ℂ) * D)) = (fun i => (m i : ℂ) * D) := by
      funext j
      rw [Finset.sum_apply]
      simp [step]
    exact he ▸ h
  have hLog (j : Fin 13) : AnalyticAt ℂ (Lr j) t₀ :=
    ((native_B1_fin13_named_principal_germ_binding Γ u v k 0 ha hm hp).1 j).2.2.2.1
  have hNear : {z | ∀ j, AnalyticAt ℂ (Lr j) z} ∈ 𝓝 t₀ :=
    Filter.eventually_all.mpr (fun j => (hLog j).eventually_analyticAt)
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp hNear
  have hPointwise (m : Fin 13 → ℕ) (z : ℂ) (hz : z ∈ ball t₀ r) :
      MvPolynomial.eval (vals (fun j => (m j : ℂ) * D) z) f = 0 := by
    let a (j : Fin 13) := (m j : ℂ) * D
    have hzGerm : rel a f := closed_grid m f ((at_zero f).mpr hf)
    have ha' : AnalyticOnNhd ℂ (fun z => MvPolynomial.eval (vals a z) f) (ball t₀ r) := by
      intro z hz'
      apply analytic_polynomial_eval
      intro j
      cases j with
      | none => exact analyticAt_id
      | some j => exact (hBall hz' j).add analyticAt_const
    exact ha'.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_ball (mem_ball_self hr) hzGerm hz
  have hSlice (z : ℂ) (hz : z ∈ ball t₀ r) (x : Fin 13 → ℂ) :
      MvPolynomial.eval (fun a : Option (Fin 13) => a.elim z x) f = 0 := by
    let Q : MvPolynomial (Fin 13) ℂ :=
      MvPolynomial.aeval (fun a : Option (Fin 13) => a.elim (MvPolynomial.C z) MvPolynomial.X) f
    have eval_Slice (y : Fin 13 → ℂ) :
        MvPolynomial.eval y Q = MvPolynomial.eval (fun a : Option (Fin 13) => a.elim z y) f := by
      unfold Q
      rw [← MvPolynomial.aeval_eq_eval, MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval]
      apply congrArg (fun g : Option (Fin 13) → ℂ => MvPolynomial.eval g f)
      funext a
      rw [MvPolynomial.aeval_eq_eval]
      cases a with
      | none => exact MvPolynomial.eval_C _
      | some j => exact MvPolynomial.eval_X _
    let sides (j : Fin 13) : Set ℂ := range (fun n : ℕ => Lr j z + (n : ℂ) * D)
    have hInf (j : Fin 13) : (sides j).Infinite := by
      apply infinite_range_of_injective
      intro m n h
      exact Nat.cast_injective (mul_right_cancel₀ hD (add_left_cancel h))
    have hQ : Q = 0 := by
      apply MvPolynomial.funext_set sides hInf
      intro y hy
      have hEach (j : Fin 13) := hy j (mem_univ j)
      choose m hm' using hEach
      have he : y = fun j => Lr j z + (m j : ℂ) * D := funext (fun j => (hm' j).symm)
      rw [he, eval_Slice, map_zero]
      exact hPointwise m z hz
    calc
      _ = MvPolynomial.eval x Q := (eval_Slice x).symm
      _ = 0 := by rw [hQ, map_zero]
  apply MvPolynomial.funext
  intro g
  let x (j : Fin 13) := g (some j)
  let P (z : ℂ) := MvPolynomial.eval (fun a : Option (Fin 13) => a.elim z x) f
  have hP : AnalyticOnNhd ℂ P univ := by
    intro z _
    apply analytic_polynomial_eval
    intro j
    cases j with
    | none => exact analyticAt_id
    | some j => exact analyticAt_const
  have hP0 : P =ᶠ[𝓝 t₀] 0 := by
    filter_upwards [ball_mem_nhds t₀ hr] with z hz
    exact hSlice z hz x
  have hZero := hP.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ t₀) hP0 (mem_univ (g none))
  have hg : (fun a : Option (Fin 13) => a.elim (g none) x) = g := by
    funext a; cases a <;> rfl
  change MvPolynomial.eval (fun a : Option (Fin 13) => a.elim (g none) x) f = 0 at hZero
  rw [hg] at hZero
  simpa only [map_zero] using hZero

end C179Analytic
