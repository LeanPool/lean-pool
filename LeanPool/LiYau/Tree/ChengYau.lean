/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Tree.LogLip

/-! # Cheng–Yau from radial resistance and a linear volume upper bound -/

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
variable (m : h.Intrinsic d) {R K : ℝ} (L : LinearGrowth μ R K) (hK : 0 ≤ K)


include P L m hK

theorem Radial.cheng_yau : h.HasCY d R (4 * logCost K) := by
  intro o r hr j u g n
  -- Extend from the positivity set of the continuous version. On the whole
  -- patch this extension agrees almost everywhere with the requested logarithm.
  have patch (z : X) (s : ℝ) (p : 0 < s) (l : 3*s ≤ 2*R)
      (b : closure (ball z (3*s)) ⊆ ball o (2*r)) :
      D.LocalDomain (ball z (s/4)) (log ∘ u) ∧
      ∀ᵐ x ∂μ.restrict (ball z (s/4)), √(h.localGamma d (log ∘ u) x) ≤ logCost K / s := by
    obtain ⟨f,a,c,v,e,t,k⟩ := P.harmonic g n b (by positivity)
    obtain ⟨w,lip,eq⟩ := (P.log_lip m L hK c v e t p l).extend_real
    have i : ball z (s/4) ⊆ ball z (3*s) := ball_subset_ball (by linarith)
    have E : w =ᵐ[μ.restrict (ball z (s/4))] (log ∘ u) := by
      filter_upwards [ae_restrict_mem measurableSet_ball,
        ae_restrict_of_ae_restrict_of_subset i k,ae_restrict_of_ae n] with x hx he hn
      have pos := (hn (b (subset_closure (i hx)))).trans_eq he.symm
      exact (eq ⟨hx,pos⟩).symm.trans (congrArg log he)
    obtain ⟨dom,q⟩ := h.intrinsic_rademacher d m (isOpen_ball (x:=z) (ε:=s/4)) lip.lipschitzOnWith
    have H := h.localGamma_local d (f:=w) (g:=log ∘ u) (c:=0)
      (isOpen_ball (x:=z) (ε:=s/4)) (by
        simpa only [add_zero] using (ae_restrict_iff' measurableSet_ball).mp E)
    refine ⟨dom.congr_open isOpen_ball E, ?_⟩
    filter_upwards [q,H] with x hx he
    rw [← he]
    refine (sqrt_le_sqrt hx).trans_eq ?_
    have h₀ : 0 ≤ logCost K / s := by unfold logCost; positivity
    rw [Real.coe_toNNReal _ h₀,sqrt_sq h₀]
  constructor
  · intro z hz
    let s := (2*r - dist z o)/4
    have p : 0 < s := by unfold s; linarith [mem_ball.mp hz]
    have l : 3*s ≤ 2*R := by unfold s; linarith [dist_nonneg (x:=z) (y:=o)]
    have b : closure (ball z (3*s)) ⊆ ball o (2*r) := by
      intro x hx
      have a := mem_closedBall.mp (closure_ball_subset_closedBall hx)
      apply mem_ball.mpr
      unfold s at *
      linarith [dist_triangle x z o]
    exact (patch z s p l b).1 z (mem_ball_self (by positivity))
  apply patch_ae
  intro z hz
  let s := r/4
  have p : 0 < s := by unfold s; positivity
  have l : 3*s ≤ 2*R := by unfold s; linarith
  have b : closure (ball z (3*s)) ⊆ ball o (2*r) := by
    intro x hx
    have a := mem_closedBall.mp (closure_ball_subset_closedBall hx)
    apply mem_ball.mpr
    unfold s at *
    linarith [mem_ball.mp hz,dist_triangle x z o]
  refine ⟨ball z (s/4),isOpen_ball,mem_ball_self (by positivity),?_⟩
  filter_upwards [(patch z s p l b).2] with x hx
  exact hx.trans_eq (by unfold s; ring)

end Tree
end
end LiYau
