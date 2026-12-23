/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Positive.UpperTruncation.Caps.GradientConvergence
public import LeanPool.SolaUnique.Library.Common.Potential.CapApproximation

/-!
# Reduction to regular obstacle solutions

Continuous obstacle solutions supply the increasing approximants to
a real cap. The reduction turns regularity of the obstacle solutions
into the weak supersolution property of the cap.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.Positive

/-! ### Reduction to obstacle approximation -/

/-- **The approximation property.** Around every point of `Q`
there are an open `D ⊆ Q` and weak supersolutions `h_j` in `D` lying below `v` on `D`, with values
in a fixed interval `[m, M]` on `D`, converging pointwise on `D` to `v`. For a cap
`v = min(u, k)` of a superharmonic `u`, the proof constructs `h_j` as obstacle solutions on a ball
with the Lipschitz obstacles of `PLaplace.exists_lipschitz_approx_cap`
`UT2_hasApproxFromBelow_of_obstacle`. -/
@[expose] def UT2_HasApproxFromBelow {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (v : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ x ∈ (Q : Set (Fin n → ℝ)), ∃ D : TopologicalSpace.Opens (Fin n → ℝ),
    x ∈ D ∧ (D : Set (Fin n → ℝ)) ⊆ Q ∧
    ∃ (h : ℕ → (Fin n → ℝ) → ℝ) (H : ℕ → (Fin n → ℝ) → (Fin n → ℝ)) (m M : ℝ),
      (∀ j, IsSupersolution D p b (h j) (H j)) ∧
      (∀ j, ∀ y ∈ (D : Set (Fin n → ℝ)), h j y ≤ v y) ∧
      (∀ j, ∀ y ∈ (D : Set (Fin n → ℝ)), m ≤ h j y ∧ h j y ≤ M) ∧
      ∀ y ∈ (D : Set (Fin n → ℝ)), Tendsto (fun j => h j y) atTop (𝓝 (v y))

/-- **Reduction to approximation from below.** Under these hypotheses, a function with the
approximation property is a weak supersolution in `Q` (`UT2_isSupersolution_of_approx` on each
`D`, glued by `UT2_isSupersolution_of_local`). -/
theorem UT2_isSupersolution_of_hasApproxFromBelow {n : ℕ}
    {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {p ν Λ : ℝ} {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hp : 2 < p ∧ p < (n : ℝ)) (hνΛ : 0 < ν ∧ ν ≤ Λ) (hb : StructureOn Q p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    {v : (Fin n → ℝ) → ℝ} (happrox : UT2_HasApproxFromBelow Q p b v) :
    ∃ G : (Fin n → ℝ) → (Fin n → ℝ), IsSupersolution Q p b v G := by
  refine UT2_isSupersolution_of_local (by linarith [hp.1]) fun x hx => ?_
  obtain ⟨D, hxD, hDQ, h, H, m, M, hsup, hle, hbd, hlim⟩ := happrox x hx
  have hκ : 1 ≤ Λ / ν := (one_le_div hνΛ.1).2 hνΛ.2
  have hSD : StructureOn D p ν (Λ / ν * ν) b := by
    rw [div_mul_cancel₀ _ hνΛ.1.ne']
    exact PLaplace.structureOn_mono hb hDQ
  obtain ⟨G, hG⟩ := UT2_isSupersolution_of_approx n p (Λ / ν) hp hκ D b ν hνΛ.1 hSD
    (ae_restrict_of_ae_restrict_of_subset hDQ hm) h H hsup m M hbd v hlim hle
  exact ⟨D, hxD, hDQ, G, hG⟩

/-- **Solvability of the obstacle problem on small balls.** Around
every point of `Q` there is a closed ball in `Q` on which, for every Lipschitz obstacle `ψ`, the
obstacle problem with boundary values `ψ` has a solution `h`: a weak supersolution in the open
ball, continuous on the closed ball, above `ψ` there, equal to `ψ` (at most `ψ`) on the sphere,
and a weak solution on every open subset of the ball where `h > ψ`. -/
@[expose] def UT2_ObstacleSolvable {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∀ x ∈ (Q : Set (Fin n → ℝ)), ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ (Q : Set (Fin n → ℝ)) ∧
    ∀ ψ : (Fin n → ℝ) → ℝ, (∃ K : NNReal, LipschitzWith K ψ) →
      ∃ (h : (Fin n → ℝ) → ℝ) (H : (Fin n → ℝ) → (Fin n → ℝ)),
        IsSupersolution ⟨Metric.ball x r, Metric.isOpen_ball⟩ p b h H ∧
        ContinuousOn h (Metric.closedBall x r) ∧
        (∀ y ∈ Metric.closedBall x r, ψ y ≤ h y) ∧
        (∀ y ∈ Metric.sphere x r, h y ≤ ψ y) ∧
        ∀ U : TopologicalSpace.Opens (Fin n → ℝ), (U : Set (Fin n → ℝ)) ⊆ Metric.ball x r →
          (∀ y ∈ (U : Set (Fin n → ℝ)), ψ y < h y) →
          ∃ H' : (Fin n → ℝ) → (Fin n → ℝ), IsSubsolution U p b h H' ∧ IsSupersolution U p b h H'

/-- **The obstacle problem in variational form.**
Around every point of `Q` there is a closed ball in `Q` on which, for every Lipschitz obstacle
`ψ`, there is `h ∈ W^{1,p}_loc` of the open ball, continuous on the closed ball, above `ψ` there,
at most `ψ` on the sphere, satisfying the variational inequality `∫ b(x, Dh) · Dφ ≥ 0` for every
smooth `φ` with compact support in the open ball such that `h + φ ≥ ψ`. -/
@[expose] def UT2_ObstacleSolvableVI {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∃ hp : 1 ≤ p, ∀ x ∈ (Q : Set (Fin n → ℝ)), ∃ r : ℝ, 0 < r ∧
    Metric.closedBall x r ⊆ (Q : Set (Fin n → ℝ)) ∧
    ∀ ψ : (Fin n → ℝ) → ℝ, (∃ K : NNReal, LipschitzWith K ψ) →
      ∃ (h : (Fin n → ℝ) → ℝ) (H : (Fin n → ℝ) → (Fin n → ℝ)),
        MemSobolevLoc ⟨Metric.ball x r, Metric.isOpen_ball⟩ p hp h H ∧
        ContinuousOn h (Metric.closedBall x r) ∧
        (∀ y ∈ Metric.closedBall x r, ψ y ≤ h y) ∧
        (∀ y ∈ Metric.sphere x r, h y ≤ ψ y) ∧
        ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ Metric.ball x r → (∀ y ∈ Metric.ball x r, ψ y ≤ h y + φ y) →
          Integrable (fun y => dot (b y (H y)) (fun i => fderiv ℝ φ y (Pi.single i 1)))
              (volume.restrict (Metric.ball x r)) ∧
            0 ≤ ∫ y in Metric.ball x r, dot (b y (H y)) (fun i => fderiv ℝ φ y (Pi.single i 1))

/-- **From the variational inequality to `UT2_ObstacleSolvable`.** Each continuous solution of the
variational inequality is a supersolution and a solution where it lies strictly above the
obstacle (`PLaplace.obstacleSolvable_of_VI_sol`). -/
theorem UT2_obstacleSolvable_of_VI {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hVI : UT2_ObstacleSolvableVI Q p b) :
    UT2_ObstacleSolvable Q p b := by
  obtain ⟨hp, hVI⟩ := hVI
  intro x hx
  obtain ⟨r, hr, hrQ, hsolve⟩ := hVI x hx
  refine ⟨r, hr, hrQ, fun ψ hψ => ?_⟩
  obtain ⟨h, H, hjet, hcont, hge, hbdry, hvi⟩ := hsolve ψ hψ
  obtain ⟨K, hK⟩ := hψ
  obtain ⟨hsupB, hsol⟩ := PLaplace.obstacleSolvable_of_VI_sol hp hK hjet hcont hge hvi
  exact ⟨h, H, hsupB, hcont, hge, hbdry, hsol⟩

/-- **Steps 3–4 from the solvability of the obstacle problem.** If the obstacle problem is
solvable on small balls (`UT2_ObstacleSolvable`), every real cap of a superharmonic `u` has the
approximation property: the obstacle solutions `h_j` for the Lipschitz obstacles `ψ_j ↑ min(u, k)`
of `PLaplace.exists_lipschitz_approx_cap` lie between `ψ_j` and the cap (`PLaplace.le_of_contact`,
with the
cap superharmonic by `PLaplace.isSuperharmonic_min`), so they converge to the cap. -/
theorem UT2_hasApproxFromBelow_of_obstacle {n : ℕ} (hn : 0 < n)
    {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {u : (Fin n → ℝ) → EReal}
    (hu : IsSuperharmonic Q p b u) (k : ℝ) (hobs : UT2_ObstacleSolvable Q p b) :
    UT2_HasApproxFromBelow Q p b (fun x => (min (u x) (k : EReal)).toReal) := by
  have hv := PLaplace.isSuperharmonic_min hn hu k
  have hbot : ∀ x ∈ (Q : Set (Fin n → ℝ)), u x ≠ ⊥ := hu.2.2.1
  have hne : ∀ x ∈ (Q : Set (Fin n → ℝ)), min (u x) (k : EReal) ≠ ⊥ := fun x hx =>
    (lt_min (bot_lt_iff_ne_bot.2 (hbot x hx)) (EReal.bot_lt_coe k)).ne'
  have hnt : ∀ x, min (u x) (k : EReal) ≠ ⊤ := fun x =>
    ((min_le_right _ _).trans_lt (EReal.coe_lt_top k)).ne
  intro x hx
  obtain ⟨r, hr, hrQ, hsolve⟩ := hobs x hx
  obtain ⟨m, ψ, hψL, -, hψm, hψle, hψlim⟩ :=
    PLaplace.exists_lipschitz_approx_cap hu k (isCompact_closedBall x r) hrQ
  choose h H hsup hcont hge hbdry hsol using fun j : ℕ => hsolve (ψ j) ⟨(j : NNReal), hψL j⟩
  set B : TopologicalSpace.Opens (Fin n → ℝ) := ⟨Metric.ball x r, Metric.isOpen_ball⟩ with hB
  have hBs : (B : Set (Fin n → ℝ)) = Metric.ball x r := rfl
  have hBcl : closure (B : Set (Fin n → ℝ)) ⊆ Metric.closedBall x r :=
    Metric.closure_ball_subset_closedBall
  have hBc : IsCompact (closure (B : Set (Fin n → ℝ))) :=
    (isCompact_closedBall x r).of_isClosed_subset isClosed_closure hBcl
  have hfr : frontier (B : Set (Fin n → ℝ)) ⊆ Metric.sphere x r := by
    rw [hBs, frontier_ball x hr.ne']
  have hle : ∀ j, ∀ y ∈ (B : Set (Fin n → ℝ)), h j y ≤ (min (u y) (k : EReal)).toReal := by
    intro j y hy
    have h1 := PLaplace.le_of_contact hv (B := B) hBc (hBcl.trans hrQ) ((hcont j).mono hBcl)
      ((hψL j).continuous.continuousOn)
      (fun z hz => (PLaplace.coe_le_iff (hnt z) (hne z (hrQ (hBcl hz)))).2 (hψle j z (hBcl hz)))
      (fun z hz => hbdry j z (hfr hz)) (fun U hU hpos => hsol j U hU hpos) y hy
    exact (PLaplace.coe_le_iff (hnt y) (hne y (hrQ (Metric.ball_subset_closedBall hy)))).1 h1
  have hcapk : ∀ y ∈ (Q : Set (Fin n → ℝ)), (min (u y) (k : EReal)).toReal ≤ k := fun y hy => by
    have h1 : (((min (u y) (k : EReal)).toReal : ℝ) : EReal) ≤ (k : EReal) := by
      rw [EReal.coe_toReal (hnt y) (hne y hy)]
      exact min_le_right _ _
    exact EReal.coe_le_coe_iff.1 h1
  refine ⟨B, Metric.mem_ball_self hr, Metric.ball_subset_closedBall.trans hrQ, h, H, m, k, hsup,
    hle, fun j y hy => ⟨(hψm j y).trans (hge j y (Metric.ball_subset_closedBall hy)),
      (hle j y hy).trans (hcapk y (hrQ (Metric.ball_subset_closedBall hy)))⟩, fun y hy => ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (hψlim y (Metric.ball_subset_closedBall hy))
    tendsto_const_nhds (fun j => hge j y (Metric.ball_subset_closedBall hy)) (fun j => hle j y hy)

/-- **The target from the solvability of the obstacle problem.** Under the hypotheses of
`super_upperCap_of_bSuper` and `UT2_ObstacleSolvable Q p b`, every real cap of a superharmonic
`u` is a weak supersolution in `Q`. -/
theorem UT2_super_upperCap_of_obstacle {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {p ν Λ : ℝ} {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hp : 2 < p ∧ p < (n : ℝ)) (hνΛ : 0 < ν ∧ ν ≤ Λ) (hb : StructureOn Q p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    {u : (Fin n → ℝ) → EReal} (hu : IsSuperharmonic Q p b u) (k : ℝ)
    (hobs : UT2_ObstacleSolvable Q p b) :
    ∃ G : (Fin n → ℝ) → (Fin n → ℝ),
      IsSupersolution Q p b (fun x => (min (u x) (k : EReal)).toReal) G := by
  have hn : 0 < n := by
    have : (0 : ℝ) < n := by linarith [hp.1, hp.2]
    exact_mod_cast this
  exact UT2_isSupersolution_of_hasApproxFromBelow hp hνΛ hb hm
    (UT2_hasApproxFromBelow_of_obstacle hn hu k hobs)

/-- **The target from the variational obstacle problem.** Under the hypotheses of
`super_upperCap_of_bSuper` and `UT2_ObstacleSolvableVI Q p b` (continuous solutions of the
obstacle variational inequality on small balls), every real cap of a superharmonic `u` is a weak
supersolution in `Q`. -/
theorem UT2_super_upperCap_of_obstacleVI {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {p ν Λ : ℝ} {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hp : 2 < p ∧ p < (n : ℝ)) (hνΛ : 0 < ν ∧ ν ≤ Λ) (hb : StructureOn Q p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    {u : (Fin n → ℝ) → EReal} (hu : IsSuperharmonic Q p b u) (k : ℝ)
    (hobs : UT2_ObstacleSolvableVI Q p b) :
    ∃ G : (Fin n → ℝ) → (Fin n → ℝ),
      IsSupersolution Q p b (fun x => (min (u x) (k : EReal)).toReal) G :=
  UT2_super_upperCap_of_obstacle hp hνΛ hb hm hu k (UT2_obstacleSolvable_of_VI hobs)

/-! ### Reduction to the regularity of obstacle solutions -/

/-- **Regularity of obstacle solutions.**
Around every point of `Q` there is a closed ball in `Q` such that, for every Lipschitz obstacle
`ψ`, every solution `ψ + w` of the obstacle variational inequality (`w ∈ W^{1,p}_0` of the open
ball, `w ≥ 0` a.e., `∫ b(x, Dψ + Dw) · (Dz - Dw) ≥ 0` for all `z ∈ W^{1,p}_0` with `z ≥ 0` a.e.)
has a representative continuous on the closed ball, above `ψ` there and at most `ψ` on the
sphere. Solutions exist (`PLaplace.exists_obstacle_VI`); this asks for their interior and boundary
continuity. -/
@[expose] def UT2_ObstacleRegular {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    [Fact (1 ≤ p)] (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  PLaplace.ObstacleRegular Q p b

/-- **From regularity to the variational obstacle problem.** With `UT2_ObstacleRegular`, the
solution `ψ + w` of `PLaplace.exists_obstacle_VI` (with `F0 = Dψ` on the ball) has a continuous
representative `h`, which solves the variational inequality against smooth admissible tests
`PLaplace.obstacleVI_of_sol`. -/
theorem UT2_obstacleSolvableVI_of_regular {n : ℕ} (hn : 1 ≤ n)
    {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p ν Λ : ℝ} [Fact (1 ≤ p)] (hp2 : 2 ≤ p)
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} (hν : 0 < ν) (hΛ : 0 ≤ Λ)
    (hb : StructureOn Q p ν Λ b)
    (hmono : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ,
      0 ≤ dot (b x ξ - b x η) (ξ - η))
    (hreg : UT2_ObstacleRegular Q p b) : UT2_ObstacleSolvableVI Q p b := by
  have hp1 : 1 < p := by linarith
  refine ⟨Fact.out, fun x hx => ?_⟩
  obtain ⟨r, hr, hrQ, hsolve⟩ := hreg x hx
  refine ⟨r, hr, hrQ, fun ψ hψ => ?_⟩
  obtain ⟨K, hK⟩ := hψ
  set B : TopologicalSpace.Opens (Fin n → ℝ) := ⟨Metric.ball x r, Metric.isOpen_ball⟩ with hBdef
  have hBQ : (B : Set (Fin n → ℝ)) ⊆ Q := Metric.ball_subset_closedBall.trans hrQ
  have hBb : Bornology.IsBounded (B : Set (Fin n → ℝ)) := Metric.isBounded_ball
  have : IsFiniteMeasure (volume.restrict (B : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hBb.measure_lt_top.ne
  obtain ⟨w, hw0, hvi⟩ := PLaplace.exists_obstacle_VI hn hp2 hBb hν hΛ
      (PLaplace.structureOn_mono hb hBQ)
    (ae_restrict_of_ae_restrict_of_subset hBQ hmono) (PLaplace.memLp_lipschitzGrad hK _)
  obtain ⟨h, hh, hcont, hge, hbdry⟩ := hsolve ψ ⟨K, hK⟩ w hw0 hvi
  obtain ⟨H, hjet, hvi'⟩ := PLaplace.obstacleVI_of_sol hp1 hΛ hb hBQ hBb hK w hvi hh
  exact ⟨h, H, hjet, hcont, hge, hbdry, hvi'⟩

/-- **The target from the regularity of obstacle solutions.** Under the hypotheses of
`super_upperCap_of_bSuper` and `UT2_ObstacleRegular Q p b` (continuity, up to the sphere, of the
obstacle solutions that `PLaplace.exists_obstacle_VI` provides), every real cap of a superharmonic
`u`
is a weak supersolution in `Q`. -/
theorem UT2_super_upperCap_of_regular {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {p ν Λ : ℝ} [Fact (1 ≤ p)] {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hp : 2 < p ∧ p < (n : ℝ)) (hνΛ : 0 < ν ∧ ν ≤ Λ) (hb : StructureOn Q p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    {u : (Fin n → ℝ) → EReal} (hu : IsSuperharmonic Q p b u) (k : ℝ)
    (hreg : UT2_ObstacleRegular Q p b) :
    ∃ G : (Fin n → ℝ) → (Fin n → ℝ),
      IsSupersolution Q p b (fun x => (min (u x) (k : EReal)).toReal) G := by
  have hn : 1 ≤ n := by
    have : (1 : ℝ) ≤ n := by linarith [hp.1, hp.2]
    exact_mod_cast this
  have hmono : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ,
      0 ≤ dot (b x ξ - b x η) (ξ - η) := by
    filter_upwards [hm] with x hx ξ η
    by_cases h : ξ = η
    · subst h
      simp [dot]
    · exact (hx ξ η h).le
  exact UT2_super_upperCap_of_obstacleVI hp hνΛ hb hm hu k
    (UT2_obstacleSolvableVI_of_regular hn (by linarith [hp.1]) hνΛ.1
      (by linarith [hνΛ.1, hνΛ.2]) hb hmono hreg)

end PLaplace.Positive

end
