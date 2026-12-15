/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.Slicing

/-! Uniform width and diameter estimates for plane sections meeting an inner ball. -/

@[expose] public section

namespace OpaqueSets

open Set
open scoped InnerProductSpace

/-- Transferring a smaller inscribed ball to the Euclidean chart of the section. -/
theorem innerSection_contains_disk {d : ℕ} {K : Set (Space d)}
    (e : Space 2 →ᵃⁱ[ℝ] Space d) {c : Space d} {r : ℝ}
    (hinner : Metric.closedBall c r ⊆ K) (hnear : dist (e 0) c ≤ r / 2) :
    Metric.closedBall (0 : Space 2) (r / 2) ⊆ e ⁻¹' K := by
  intro x hx
  apply hinner
  apply Metric.mem_closedBall.mpr
  have hdist := Metric.mem_closedBall.mp hx
  calc
    dist (e x) c ≤ dist (e x) (e 0) + dist (e 0) c := dist_triangle _ _ _
    _ ≤ r := by rw [e.isometry.dist_eq]; linarith

/-- Any section at distance at most `r/2` from the inner-ball center has
uniform positive width and uniformly bounded diameter. The outer ball can
have a different center. No regularity or convexity assumption is needed. -/
theorem innerSection_width_diam {d : ℕ} {K : Set (Space d)}
    (e : Space 2 →ᵃⁱ[ℝ] Space d) {c o : Space d} {r R : ℝ} (hr : 0 < r)
    (hinner : Metric.closedBall c r ⊆ K) (houter : K ⊆ Metric.closedBall o R)
    (hnear : dist (e 0) c ≤ r / 2) :
    r ≤ planeWidth (e ⁻¹' K) ∧ Metric.diam (e ⁻¹' K) ≤ 2 * R := by
  have hin := innerSection_contains_disk e hinner hnear
  have ho (x : Space 2) (hx : x ∈ e ⁻¹' K) : dist (e x) o ≤ R :=
    Metric.mem_closedBall.mp (houter hx)
  have hxnorm (x : Space 2) (hx : x ∈ e ⁻¹' K) : ‖x‖ ≤ R + dist o (e 0) := by
    calc
      ‖x‖ = dist (e x) (e 0) := by rw [e.isometry.dist_eq, dist_zero_right]
      _ ≤ dist (e x) o + dist o (e 0) := dist_triangle _ _ _
      _ ≤ _ := add_le_add (ho x hx) le_rfl
  constructor
  · unfold planeWidth
    apply le_csInf
    · obtain ⟨u, hu⟩ := exists_norm_eq (Space 2) (zero_le_one' ℝ)
      exact ⟨_, u, hu, rfl⟩
    rintro _ ⟨u, hu, rfl⟩
    let A := (fun x : Space 2 => ⟪u, x⟫_ℝ) '' (e ⁻¹' K)
    have hbounded (b : ℝ) (hb : b ∈ A) : |b| ≤ R + dist o (e 0) := by
      obtain ⟨x, hx, rfl⟩ := hb
      calc
        |⟪u, x⟫_ℝ| ≤ ‖u‖ * ‖x‖ := abs_real_inner_le_norm _ _
        _ = ‖x‖ := by rw [hu, one_mul]
        _ ≤ _ := hxnorm x hx
    have htop : BddAbove A := ⟨_, fun b hb => (abs_le.mp (hbounded b hb)).2⟩
    have hbot : BddBelow A := ⟨_, fun b hb => (abs_le.mp (hbounded b hb)).1⟩
    have hsegment (t : ℝ) (ht : |t| ≤ r / 2) : t ∈ A := by
      refine ⟨t • u, hin ?_, ?_⟩
      · apply Metric.mem_closedBall.mpr
        simpa [dist_zero_right, norm_smul, Real.norm_eq_abs, hu] using ht
      · simp [real_inner_smul_right, hu]
    have hhalf : 0 ≤ r / 2 := by positivity
    have hL := csInf_le hbot (hsegment (-(r / 2)) (by simp [abs_of_nonneg hhalf]))
    have hU := le_csSup htop (hsegment (r / 2) (by simp [abs_of_nonneg hhalf]))
    change r ≤ sSup A - sInf A
    linarith
  · have hzero : (0 : Space 2) ∈ e ⁻¹' K := hin (Metric.mem_closedBall_self (by positivity))
    have hRnonneg : 0 ≤ 2 * R := by linarith [dist_nonneg (x := e 0) (y := o), ho 0 hzero]
    apply Metric.diam_le_of_forall_dist_le hRnonneg
    intro x hx y hy
    calc
      dist x y = dist (e x) (e y) := (e.isometry.dist_eq _ _).symm
      _ ≤ dist (e x) o + dist o (e y) := dist_triangle _ _ _
      _ ≤ 2 * R := by rw [dist_comm o (e y)]; linarith [ho x hx, ho y hy]

end OpaqueSets
