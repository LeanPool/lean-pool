/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.ResistanceKernel
public import LeanPool.LiYau.Form.BilinearProduct
public import LeanPool.LiYau.Form.IntrinsicAP

/-! # Local resistance bounds on balls and global point evaluation -/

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

variable [μ.IsOpenPosMeasure]


/-- Radial form of the arclength estimate. Only elements of the global domain
are tested. The energy on the ball suffices to control paths from its center. -/
def Radial : Prop := ∀ a : F, ∃ f : X → ℝ, Continuous f ∧ ⇑(D.j a) =ᵐ[μ] f ∧
  ∀ (x y : X) (r : ℝ), dist x y < r →
    (f x - f y)^2 ≤ dist x y * ∫ z in ball x r, h.localGamma d f z ∂μ

variable {h d} (P : Radial h d)
include P

omit [μ.IsOpenPosMeasure] in
theorem Radial.resistance : D.Resistance := by
  intro a
  obtain ⟨f,c,e,b⟩ := P a
  refine ⟨f,c,e,fun x y => ?_⟩
  obtain ⟨i,l⟩ := h.localGamma_energy d e
  exact (b x y _ (lt_add_one (dist x y))).trans (mul_le_mul_of_nonneg_left
    ((setIntegral_le_integral i (ae_of_all _ (h.localGamma_nonneg d f))).trans_eq l.symm)
    dist_nonneg)

theorem Radial.on_ball {a : F} {f : X → ℝ} (c : Continuous f)
    (e : ⇑(D.j a) =ᵐ[μ] f) (j : dist x y < r) :
    (f x - f y)^2 ≤ dist x y * ∫ z in ball x r, h.localGamma d f z ∂μ := by
  obtain ⟨g,b,l,k⟩ := P a
  rw [Measure.eq_of_ae_eq (e.symm.trans l) c b]
  exact k x y r j

theorem Radial.local_bound [ProperSpace X] {f : X → ℝ}
    (c : Continuous f) (l : D.LocalDomain univ f) (b : ∃ M, ∀ z, |f z| ≤ M)
    (j : dist x y < r) :
    (f x - f y)^2 ≤ dist x y * ∫ z in ball x r, h.localGamma d f z ∂μ := by
  obtain ⟨M,k⟩ := b
  obtain ⟨a,e⟩ := h.lift_compact l k (isCompact_closedBall x r) (subset_univ _)
  let g := P.resistance.rep a
  have t : g =ᵐ[μ.restrict (ball x r)] f := by
    filter_upwards [ae_restrict_of_ae (P.resistance.ae a),ae_restrict_of_ae e,
      ae_restrict_mem measurableSet_ball] with z he hz m
    exact he.symm.trans (hz (ball_subset_closedBall m))
  have u := Measure.eqOn_of_ae_eq t (P.resistance.cont _).continuousOn c.continuousOn
    (by rw [isOpen_ball.interior_eq]; exact subset_closure)
  have w : h.localGamma d g =ᵐ[μ.restrict (ball x r)] h.localGamma d f := by
    apply h.localGamma_local d isOpen_ball (c := 0)
    simpa only [add_zero] using (ae_restrict_iff' measurableSet_ball).mp t
  rw [← u (mem_ball_self (dist_nonneg.trans_lt j)),
    ← u (show y ∈ ball x r by rw [mem_ball,dist_comm]; exact j),← integral_congr_ae w]
  exact P.on_ball (P.resistance.cont _) (P.resistance.ae a) j

end Tree
end
end LiYau
