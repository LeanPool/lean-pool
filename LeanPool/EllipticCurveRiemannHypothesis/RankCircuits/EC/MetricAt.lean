/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.EC.Disk
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.EC.Quadratic
public import LeanPool.EllipticCurveModularity.RankCircuits.EC.Addition

/-!
# Local fields of the metric
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

lemma World.v_eps (w : World) {l} (hl : pr l = 0) : w.v (eps l) = 1 :=
  w.v_of_pow (by decide) (eps_sq hl)

namespace Model

variable (E : Model) (w : World)

lemma v_sigma_congr {z z'} (h : pr z = pr z') : w.v (E.T.sigma z) = w.v (E.T.sigma z') := by
  have h' : pr (z-z') = 0 := by rw [map_sub,h,sub_self]
  nth_rw 1 [←sub_add_cancel z z']
  rw [E.T.sigma_period h',map_mul,mult,map_mul,w.v_eps h',w.v_phase,one_mul,one_mul]

/-- The condition that a point is exact at a world: false at infinite worlds, and at finite worlds
`E.Good p` or `E.rho < 1`. -/
def ExactAt : World → Pt → Prop
  | .inf _, _ => False
  | @World.fin p e, P => E.Good p ∨ E.rho (.fin e) P < 1

/-- The condition that `d` and `q` form a metric with constant `C`: `q` quadratic, `v (sigma z) = d
* exp q`, `d` comparable to `E.rho` up to `C`, and exact at exact points. -/
structure MetricAt (C : ℝ) (q d : Pt → ℝ) : Prop where
  scale : 1 ≤ C
  quadratic : Quadratic q
  metric : ∀ z, w.v (E.T.sigma z) = d (pr z) * Real.exp (q (pr z))
  lower : ∀ P, E.rho w P ≤ C * d P
  upper : ∀ P, d P ≤ C * E.rho w P
  x : ∀ P, P ≠ 0 → d P ^ 2 * max 1 (w.v (E.T.x P)) ∈ Set.Icc (1/C) C
  exact : ∀ P, E.ExactAt w P → d P = E.rho w P

lemma MetricAt.mono {E : Model} {w} {C C'} {q d}
    (m : E.MetricAt w C q d) (h : C ≤ C') :
    E.MetricAt w C' q d :=
  {m with
    scale := m.scale.trans h
    lower := fun P ↦ by mist only [m.scale,h,m.lower P]
    upper := fun P ↦ by mist only [h,m.upper P]
    x := fun P n ↦ by
      obtain ⟨l,u⟩ := m.x P n
      exact ⟨by mist only [l,m.scale,h], u.trans h⟩}

end Model
end OAI.NumberTheory.RankCircuits.EC
