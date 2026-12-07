/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Fold.Model
public import LeanPool.C179Clock.C179Fold.GuestDirection
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Exact two-diameter displaced element and one-sided acquisition seed.
All diameter statements use the descended intrinsic orbit distance, not a
Dirichlet-generator assumption or an assumed short translation. -/

@[expose] public section

namespace A62U5.Deck
open A62U5.Verify Matrix UpperHalfPlane Set Metric
open scoped MatrixGroups UpperHalfPlane
noncomputable section
attribute [local instance] surfaceCont

theorem orbit_net (Γ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Γ ℍ]
    {D : ℝ} (hD : DiamLe Γ D) (u v : ℍ) : ∃ g : Γ, dist u (g • v) ≤ D := by
  obtain ⟨g,H⟩ := nearest_orbit Γ u v
  exact ⟨g,H ▸ hD (Quotient.mk _ u) (Quotient.mk _ v)⟩

theorem radial_point (u : ℍ) (r : ℝ) (hr : 0 ≤ r) : ∃ z : ℍ, dist u z=r := by
  let z : ℍ := ⟨⟨u.re,Real.exp (Real.log u.im+r)⟩,Real.exp_pos _⟩
  refine ⟨z,?_⟩; rw [dist_of_re_eq (show u.re=z.re from rfl)]
  change dist _ (Real.log (Real.exp _))=_
  rw [Real.log_exp,Real.dist_eq]
  simp [abs_of_nonneg hr]

/-- A nonidentity guest deck element displacing u at most 2D.
The exact constant (no +epsilon) follows from a finite minimum. -/
theorem short_element (Γ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Γ ℍ]
    {D : ℝ} (hD : DiamLe Γ D) (h0 : 0 ≤ D) (u : ℍ) :
    ∃ g : Γ, g≠1 ∧ dist u (g • u) ≤ 2*D := by
  have near (r : ℝ) (hr : D<r) : ∃ g : Γ, g≠1 ∧ dist u (g • u) ≤ r+D := by
    obtain ⟨x,hx⟩ := radial_point u r (h0.trans hr.le)
    obtain ⟨g,hg⟩ := orbit_net Γ hD x u
    refine ⟨g,?_,?_⟩
    · rintro rfl; rw [one_smul,dist_comm,hx] at hg; linarith
    · exact (dist_triangle u x _).trans (by linarith)
  let s := {g : Γ | g≠1 ∧ dist u (g • u) ≤ 2*D+1}
  have fin : s.Finite := by
    apply (finite_disjoint_inter_image (Γ := Γ) (isCompact_singleton (x := u))
      (isCompact_closedBall u (2*D+1))).subset
    intro g hg; exact ⟨g • u,⟨u,by simp,rfl⟩,by simpa [dist_comm] using hg.2⟩
  obtain ⟨g,hg,H⟩ := near (D+1) (by linarith)
  obtain ⟨k,hk,Hk⟩ := Set.exists_min_image s (fun i : Γ => dist u (i • u)) fin ⟨g,hg,by linarith⟩
  refine ⟨k,hk.1,?_⟩
  by_contra! bad
  let l := dist u (k • u)
  obtain ⟨a,ha,Ha⟩ := near (l/2) (by dsimp [l]; linarith)
  have less : dist u (a • u)<l := by dsimp [l] at *; linarith
  exact less.not_ge (Hk a ⟨ha,less.le.trans hk.2⟩)

/-- One seed mark in every forward interval [t,t+2D]. -/
theorem gate_seed (Γ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Γ ℍ]
    {D t : ℝ} (hD : DiamLe Γ D) (h0 : 0 ≤ D) (ht : 0 ≤ t) (u v : ℍ) :
    ∃ g : Γ, dist u (g • v) ∈ Icc t (t+2*D) := by
  obtain ⟨x,hx⟩ := radial_point u (t+D) (add_nonneg ht h0)
  obtain ⟨g,H⟩ := orbit_net Γ hD x v
  refine ⟨g,?_,?_⟩
  · have h := dist_triangle u (g • v) x; rw [dist_comm (g • v) x] at h; linarith
  · linarith [dist_triangle u x (g • v)]

end
end A62U5.Deck
