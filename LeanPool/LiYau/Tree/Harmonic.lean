/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Tree.Log
public import LeanPool.LiYau.Form.ChengYau

/-! # A global nonnegative representative on a smaller harmonicity patch -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
namespace LiYau
noncomputable section
namespace Tree
variable {X : Type*} [MetricSpace X] {x y z u v : X} {r s : ℝ}
open FormData.IsDirichlet
variable {F : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
  [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)


open Band
variable {f χ : X → ℝ} {a b : F} {U : Set X} {ε δ : ℝ}
variable [μ.IsOpenPosMeasure] [ProperSpace X] {h d} (P : Radial h d)
open Real
variable {v : X → ℝ}


include P in
omit [μ.IsOpenPosMeasure] in
theorem Radial.harmonic (hv : D.WeakPoisson U v (fun _ => 0))
    (p : ∀ᵐ y ∂μ, y ∈ U → 0 < v y) (i : closure (ball z s) ⊆ U) (l : 0 < s) :
    ∃ (f : X → ℝ) (a : F), Continuous f ∧ (∀ x, 0 ≤ f x) ∧ ⇑(D.j a) =ᵐ[μ] f ∧
      (∀ w, D.Test (ball z s) w → D.energy a w = 0) ∧ f =ᵐ[μ.restrict (ball z s)] v := by
  have compactClosure :=
    (isCompact_closedBall z s).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  obtain ⟨a,b,e,g,t⟩ := hv _ isOpen_ball ⟨z,mem_ball_self l⟩ compactClosure i
  obtain ⟨w,j,_⟩ := h.normal_contraction (fun r => max r 0) (by simp)
    (LipschitzWith.id.max_const _) a
  let f := fun y => max (P.resistance.rep a y) 0
  have r : ⇑(D.j w) =ᵐ[μ] f := j.trans ((P.resistance.ae a).mono fun _ he => by
    simp only [Function.comp_apply,f,he])
  have u : f =ᵐ[μ.restrict (ball z s)] v := by
    filter_upwards [e,ae_restrict_of_ae p,ae_restrict_of_ae (P.resistance.ae a),
      ae_restrict_mem measurableSet_ball] with y he hp h₁ m
    unfold f
    rw [← h₁,he,max_eq_left (hp (i (subset_closure m))).le]
  refine ⟨f,w,(P.resistance.cont _).max continuous_const,fun _ => le_max_right _ _,r,?_,u⟩
  intro φ k
  have a₁ : inner ℝ (D.j φ) b = 0 := by
    rw [L2.inner_def]
    obtain ⟨K,_,s₁,h₁⟩ := k
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h₁,(ae_restrict_iff' measurableSet_ball).mp g] with y hy h₂
    by_cases m : y ∈ K
    · simp [h₂ (s₁ m)]
    simp [hy m]
  have a₂ := t φ k
  rw [a₁,zero_add] at a₂
  have a₃ : D.energy (w-a) φ = 0 := by
    apply h.locality _ isOpen_ball _ k
    filter_upwards [r,(ae_restrict_iff' measurableSet_ball).mp u,
      (ae_restrict_iff' measurableSet_ball).mp e,Lp.coeFn_sub (D.j w) (D.j a)] with y h₁ h₂ h₃ h₄ m
    rw [map_sub,h₄,Pi.sub_apply,h₁,h₂ m,h₃ m,sub_self]
  rw [map_sub] at a₃
  change D.energy w φ - D.energy a φ = 0 at a₃
  rwa [a₂,sub_zero] at a₃

end Tree
end
end LiYau
