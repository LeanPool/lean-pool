/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.CxIndependent
public import LeanPool.Gichev.Extension.FiniteBranches

/-!
# Stability of real roots under perturbations of complexified systems
-/

@[expose] public section

noncomputable section
namespace Extremal.Cx
open MvPolynomial Finset Filter Topology
open ForgetDB.Harmonics.Signed.Gichev.Higher
open SplitRoots.Joint (Count dx one_branch finite_branches inv_of_ker)

variable {ι J : Type} [Fintype ι] {e : Option J ≃ ι} {p : ℝ → J → Poly ι}

/-- A real perturbation parameter paired with a real coordinate vector. -/
abbrev Param (ι : Type) := ℝ × (ι → ℝ)

/-- The sphere equation and the perturbed polynomial equations as a single system. -/
def eqns (e : Option J ≃ ι) (p : ℝ → J → Poly ι) (w : Param ι) (i : ι) :=
  (e.symm i).elim ((∑ k, (w.2 k) ^ 2) - 1) (fun j => val (p w.1 j) w.2)

lemma root_eq (e : Option J ≃ ι) (p : ℝ → J → Poly ι) (w : Param ι) :
    eqns e p w = 0 ↔ Roots (p w.1) w.2 := by
  constructor
  · intro h
    exact ⟨by simpa [eqns, sub_eq_zero] using congrFun h (e none),
      fun j => by simpa [eqns] using congrFun h (e (some j))⟩
  rintro ⟨h0, h⟩
  funext i
  obtain ⟨j, rfl⟩ := e.surjective i
  cases j <;> simp [eqns, h0, h]

lemma val_smooth (p : Poly ι) : ContDiff ℝ 1 (val p) := by
  have H : ContDiff ℝ 1 (fun x : ι → ℝ => eval (fun i => (x i : ℂ)) p) := by
    induction p using MvPolynomial.induction_on with
    | C c => simp only [eval_C];fun_prop
    | add a b ha hb => simp only [map_add]; exact ha.add hb
    | mul_X a i ha =>
      simp only [map_mul, eval_X]
      exact ha.mul (Complex.ofRealCLM.contDiff.comp
        (show ContDiff ℝ 1 (fun x : ι → ℝ => x i) by fun_prop))
  exact Complex.reCLM.contDiff.comp H

lemma eqns_smooth (e : Option J ≃ ι) (p : J → Poly ι) (d : J → ℕ) :
    ContDiff ℝ 1 (eqns e (vary p e d)) := by
  apply contDiff_pi.mpr
  intro i
  obtain ⟨j, rfl⟩ := e.surjective i
  cases j with
  | none =>
    simp only [eqns, Equiv.symm_apply_apply, Option.elim_none]
    apply ContDiff.sub _ contDiff_const
    apply ContDiff.sum
    intro i _
    fun_prop
  | some j =>
    simp only [eqns, Equiv.symm_apply_apply, Option.elim_some, vary_val]
    exact ((val_smooth _).comp contDiff_snd).add
      (contDiff_fst.mul ((val_smooth _).comp contDiff_snd))

lemma eqns_deriv (hf : ContDiff ℝ 1 (eqns e p)) (w : Param ι) (v : ι → ℝ) :
    dx (eqns e p) w v (e none) = 2 * ∑ i, w.2 i * v i ∧
    ∀ j, HasDerivAt (fun t => val (p w.1 j) (along w.2 v t))
      (dx (eqns e p) w v (e (some j))) 0 := by
  have h : HasDerivAt (fun t : ℝ => (w.1, along w.2 v t)) (0, v) 0 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_pi.mpr (fun i => diff w.2 v i))
  have D : HasFDerivAt (eqns e p) (fderiv ℝ (eqns e p) w)
      ((fun t : ℝ => (w.1, along w.2 v t)) 0) := by
    simpa using ((hf.differentiable one_ne_zero) w).hasFDerivAt
  have H (i : ι) : HasDerivAt (fun t => eqns e p (w.1, along w.2 v t) i)
      (dx (eqns e p) w v i) 0 := hasDerivAt_pi.mp (D.comp_hasDerivAt 0 h) i
  constructor
  · have H0 := H (e none)
    simp only [eqns, Equiv.symm_apply_apply, Option.elim_none] at H0
    apply H0.unique
    apply HasDerivAt.sub_const
    rw [Finset.mul_sum]
    apply HasDerivAt.fun_sum
    intro i _
    simpa [mul_assoc] using! (diff w.2 v i).pow 2
  intro j
  simpa only [eqns, Equiv.symm_apply_apply, Option.elim_some] using H (e (some j))

lemma invertible_iff (hf : ContDiff ℝ 1 (eqns e p)) (w : Param ι) :
    (dx (eqns e p) w).IsInvertible ↔ Simple (p w.1) w.2 := by
  constructor
  · intro hinv v ht hv
    have hz : dx (eqns e p) w v = 0 := by
      funext i
      obtain ⟨j, rfl⟩ := e.surjective i
      cases j with
      | none => rw [(eqns_deriv hf w v).1, ht, mul_zero];rfl
      | some j => exact ((eqns_deriv hf w v).2 j).unique (hv j)
    exact hinv.injective (hz.trans (map_zero _).symm)
  intro h
  apply inv_of_ker
  intro v hv
  obtain ⟨h0, H⟩ := eqns_deriv hf w v
  rw [hv] at h0 H
  exact h v ((mul_eq_zero.mp h0.symm).resolve_left two_ne_zero) H

lemma on_box {x : ι → ℝ} (h : ∑ i, (x i) ^ 2 = 1) :
    x ∈ Set.Icc (-1 : ι → ℝ) 1 := by
  have bound (i : ι) : (x i) ^ 2 ≤ 1 :=
    (Finset.single_le_sum (f:=fun i => (x i) ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)).trans h.le
  exact ⟨fun i => show -1 ≤ x i by nlinarith [bound i],
    fun i => show x i ≤ 1 by nlinarith [bound i]⟩

/-- The system has exactly `n` real roots, all simple. -/
def Exact (n : ℕ) (p : J → Poly ι) := Count n (Roots p) (Simple p)

/-- Stability on a real sphere of arbitrary finite dimension. -/
theorem stability {n : ℕ} (e : Option J ≃ ι) (hf : ContDiff ℝ 1 (eqns e p))
    (h : Exact n (p 0)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), Exact n (p t) := by
  obtain ⟨S, hc, hmem, hr⟩ := h
  subst n
  refine finite_branches (P:=fun w => Roots (p w.1) w.2)
    (R:=fun w => Simple (p w.1) w.2) (S:=S) isCompact_Icc
    (fun _ hw => on_box hw.1) ?_ ?_
  · intro x _ hx
    have hz : eqns e p (0, x) ≠ 0 := fun h => hx ((hmem x).mpr ((root_eq ..).mp h))
    exact (hf.continuous.continuousAt.eventually_ne hz).mono fun _ he _ h => he ((root_eq ..).mpr h)
  intro x hx
  obtain ⟨φ, ht, hφ⟩ := one_branch hf ((root_eq e p (0, x)).mpr ((hmem x).mp hx))
    ((invertible_iff hf _).mpr (hr x hx))
  exact ⟨φ, ht, hφ.mono fun w h _ => ⟨(root_eq e p w).symm.trans h.1, fun _ =>
    (invertible_iff hf w).mp h.2⟩⟩

end Extremal.Cx
end
