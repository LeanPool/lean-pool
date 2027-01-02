/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.UnitSystem

/-!
# Stability of finite regular intersections
-/

@[expose] public section

noncomputable section
namespace SplitRoots.Joint
open Filter Topology Finset

/-- The two functions have exactly `n` spherical intersections and all are regular. -/
def Exact (n : ℕ) (f g : V) := Count n (PairSet f g) (regAt f g)
/-- Joint continuous differentiability in the parameter and the three coordinates. -/
def Smooth (f : ℝ → V) := ContDiff ℝ 1 (fun w : Param => read (f w.1) w.2)
variable {f g : ℝ → V} {n : ℕ}

lemma smooth_system (hf : Smooth f) (hg : Smooth g) : ContDiff ℝ 1 (system f g) := by
  apply ContDiff.prodMk _ (ContDiff.prodMk hf hg)
  unfold sq
  fun_prop

theorem stability (hf : Smooth f) (hg : Smooth g) (h : Exact n (f 0) (g 0)) :
    ∀ᶠ e in 𝓝[≠] (0 : ℝ), Exact n (f e) (g e) := by
  obtain ⟨S, hc, hmem, hr⟩ := h
  subst n
  have H := smooth_system hf hg
  refine finite_branches (P:=fun w => PairSet (f w.1) (g w.1) w.2)
    (R:=fun w => regAt (f w.1) (g w.1) w.2) (S:=S) ball_compact
    (fun _ hw => in_ball hw.1) ?_ ?_
  · intro p _ hp
    have hz : system f g (0, p) ≠ 0 := fun h => hp ((hmem p).mpr ((root_eq ..).mp h))
    exact (H.continuous.continuousAt.eventually_ne hz).mono fun _ he _ h => he ((root_eq ..).mpr h)
  intro p hp
  obtain ⟨φ, ht, hφ⟩ := one_branch H ((root_eq f g (0, p)).mpr ((hmem p).mp hp))
    ((invertible_iff H _).mpr (hr p hp))
  exact ⟨φ, ht, hφ.mono fun w h _ => ⟨(root_eq f g w).symm.trans h.1, fun _ =>
    (invertible_iff H w).mp h.2⟩⟩

@[fun_prop] lemma polynomial_smooth {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : Polynomial ℝ) {a : X → ℝ} (h : ContDiff ℝ 1 a) :
    ContDiff ℝ 1 (fun x => p.eval (a x)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp_rw [Polynomial.eval_add];exact hp.add hq
  | monomial n c => simp_rw [Polynomial.eval_monomial];fun_prop

lemma smooth_deform (n : ℕ) (c : ℝ) : Smooth (fun e => F n e c) := by
  unfold Smooth read F deform twist quad; fun_prop

lemma smooth_xz (n : ℕ) : Smooth (fun _ => XZ n) := by
  unfold Smooth read XZ; fun_prop

end SplitRoots.Joint
end
