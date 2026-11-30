/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostSectionGaps
public import LeanPool.Hilbert16.Proof.Geometry.SourceSectionCrossingSigns
public import LeanPool.Hilbert16.Proof.Geometry.SourceSectionNormalProgress
public import LeanPool.Hilbert16.Proof.Analysis.LastEntryProgress

/-!
# Isolation of the original source section from the source boundary

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §§2.1–2.3,
lines 166–250, and the regular transition discussion at lines 269–274;
`coord/PROOF_ROUTE.md`, Section 2, items 1–4.
DAG node: `G08_SourceSectionBoundaryIsolation`.

The full original section meets the source boundary only at its origin. After removing
any small central coordinate interval, the closure of the remaining section image avoids
every regular source edge. The closure is taken in the existing target plane; the section
need not extend to the endpoints of its open coordinate interval.

This is a stage 2 statement. Its three proof dependencies,
`G08_SourceSectionCrossingSigns`, `G08_SourceSectionNormalProgress` and
`G08_LastEntryProgress`, remain separate obligations. The proof below is their complete
natural-language reduction, not a claim that those obligations have been proved.
-/

@[expose] public section

noncomputable section

namespace Hilbert16.HostSectionGaps

open Set HostSourceFamily
open Hilbert16Target (Plane)

/-- The original section crosses the source boundary once, and its far coordinates cannot
accumulate on a regular source edge.

Source: §§2.1–2.3, lines 166–250, and lines 269–274 of the source TeX;
DAG `G08_SourceSectionBoundaryIsolation`. The first conclusion concerns the whole source
boundary. The second excludes accumulation only at regular boundary points, allowing the
possibility that the open section approaches a saddle vertex. Both section orientations
and `T = 0` are included.

Proof relative to the named DAG dependencies:
1. Write sigma = S.parametrization, I = (-S.radius,S.radius), p0 = sigma(0), and
   C = ContinuousLinearEquiv.finTwoArrow. Let Omega be the preimage of the actual
   source domain under C, and put
   b(z) = infDist(z,closure Omega) - infDist(z,complement Omega).
   Apply `G08_SourceSectionCrossingSigns`. It gives one epsilon with absolute value
   one, positive signed transversality determinant everywhere on I, and
   sigma(r) in Gamma exactly when r = 0. It also gives epsilon*b(sigma(r)) strictly
   negative for r < 0 and strictly positive for r > 0. This proves the first
   conclusion and fixes the orientation used in every remaining step.
2. Fix p in Gamma_reg distinct from p0. Write p = edgePoint d j t0 with 0 < t0 < 1.
   Apply `G08_SourceSectionNormalProgress` with the same epsilon. Its actual active
   source factor F, transported by C, satisfies F(p) = 0. There are k > 0 and R0 > 0
   such that F and b have the same negative, zero and positive signs on the closed
   ball at p of radius R0, and k*norm(sigma'(r)) is at most
   epsilon*(F composed with sigma)'(r) whenever sigma(r) lies in that closed ball.
   Choose 0 < R <= R0 with R < dist(p0,p). The conclusions persist on this smaller
   closed ball, and sigma(0) lies outside it.
3. For 0 < r in I with sigma(r) in the open ball of radius R, apply
   `G08_LastEntryProgress` on [0,r] with gamma(t) = sigma(t),
   f(t) = epsilon*F(sigma(t)), and c = k. The interval lies in I, so section and
   polynomial smoothness supply ordinary derivatives even at its endpoints. Any
   point of this interval whose image is in the closed ball has t > 0; step 1
   and the matching signs from step 2 give f(t) > 0. The derivative bound is
   precisely step 2. The initial point is outside the ball and the terminal point
   is inside. Hence k*(R-dist(sigma(r),p)) <= epsilon*F(sigma(r)) = abs(F(sigma(r))).
4. For r < 0 use [0,-r], gamma(t) = sigma(-t) and
   f(t) = -epsilon*F(sigma(-t)). The initial point is still outside. At points in
   the closed ball t > 0, so the negative-coordinate sign from step 1 gives
   f(t) > 0. The two scalar minus signs cancel upon differentiation, giving
   f'(t) = epsilon*(F composed with sigma)'(-t). Also gamma'(t) = -sigma'(-t)
   has the same norm as sigma'(-t). Thus the same last-entry result applies and
   gives k*(R-dist(sigma(r),p)) <= abs(F(sigma(r))). The coordinate r = 0 cannot
   have its image in the ball.
5. Every section point in the ball of radius R/2 therefore satisfies
   k*R/2 <= abs(F(sigma(r))). Since F is continuous and F(p) = 0, the intersection
   of that ball with {z | abs(F(z)) < k*R/2} is an open neighborhood of p disjoint
   from the entire S.image. Hence p is outside closure(S.image), and thus outside
   the closure of the far-coordinate subimage for every eta in the conclusion.
   This excludes arbitrary accumulation without any limit of the full section tail.
6. For p = p0 and 0 < eta < S.radius, use the original inverse coordinate instead.
   The supplied image_in_domain and left_inverse give p0 in coordinateDomain and
   coordinate(p0) = 0. Smoothness on this open domain gives an open neighborhood
   N0 of p0, contained in coordinateDomain, where abs(coordinate(z)) < eta.
   If r belongs to I outside (-eta,eta), then abs(r) >= eta, while
   coordinate(sigma(r)) = r. Thus N0 is disjoint from the far-coordinate image,
   so p0 is outside its closure as well.
7. For each p in Gamma_reg, apply step 6 if p = p0 and step 5 otherwise. This is
   exactly the asserted disjointness. The original section, its interval and the
   source boundary remain unchanged throughout; no compactness or endpoint
   extension of the section is assumed.
-/
theorem source_section_boundary_isolation {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (hT : 0 ≤ T) (H : Data d T) (e : Edge s) :
    let S := (H.localData e).crossSection
    let Γ : Set Plane :=
      (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) ⁻¹' ChebyshevData.boundary s
    let Γreg : Set Plane := ⋃ j : Edge s, edgePoint d j '' Ioo (0 : ℝ) 1
    (∀ r ∈ Ioo (-S.radius) S.radius, S.parametrization r ∈ Γ ↔ r = 0) ∧
      ∀ η : ℝ, 0 < η → η < S.radius →
        Disjoint
          (closure (S.parametrization '' (Ioo (-S.radius) S.radius \ Ioo (-η) η)))
          Γreg := by
  classical
  let S := (H.localData e).crossSection
  let σ := S.parametrization
  let I := Ioo (-S.radius) S.radius
  let C : Plane ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let Ω : Set Plane := C ⁻¹' ChebyshevData.domain s
  let b : Plane → ℝ := fun z ↦ Metric.infDist z (closure Ω) - Metric.infDist z Ωᶜ
  obtain ⟨ε, hε, hcross⟩ := source_section_crossing_signs d T hT H e
  change |ε| = 1 at hε
  change ∀ r ∈ I, _ ∧ (σ r ∈ _ ↔ r = 0) ∧
    (r < 0 → ε * b (σ r) < 0) ∧ (0 < r → 0 < ε * b (σ r)) at hcross
  have hzero : (0 : ℝ) ∈ I := ⟨neg_neg_of_pos S.radius_pos, S.radius_pos⟩
  have hσ (r : ℝ) (hr : r ∈ I) : HasDerivAt σ (deriv σ r) r :=
    ((S.parametrization_smooth.contDiffAt (isOpen_Ioo.mem_nhds hr)).differentiableAt
      (by simp)).hasDerivAt
  refine ⟨fun r hr ↦ (hcross r hr).2.1, ?_⟩
  intro η hη hηS
  apply Set.disjoint_left.mpr
  intro p hp hpreg
  by_cases hpzero : p = σ 0
  · subst p
    have hcoord : ContinuousAt S.coordinate (σ 0) :=
      S.coordinate_smooth.continuousOn.continuousAt
        (S.coordinateDomain_open.mem_nhds (S.image_in_domain 0 hzero))
    have hn : S.coordinate ⁻¹' Ioo (-η) η ∈ nhds (σ 0) :=
      hcoord.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by
        rw [S.left_inverse 0 hzero]
        exact ⟨neg_neg_of_pos hη, hη⟩))
    obtain ⟨z, hz, r, hr, he⟩ := mem_closure_iff_nhds.mp hp _ hn
    rw [← he] at hz
    change S.coordinate (σ r) ∈ Ioo (-η) η at hz
    rw [S.left_inverse r hr.1] at hz
    exact hr.2 hz
  · obtain ⟨j, t0, ht0, rfl⟩ := Set.mem_iUnion.mp hpreg
    let p := edgePoint d j t0
    let F : Plane → ℝ := fun z ↦
      ChebyshevGeometry.factor s (d.labeling.geometry.active j) (C z)
    obtain ⟨k, hk, R0, hR0, hFp, hsign, hbound⟩ :=
      source_section_normal_progress d T hT H e ε hε (fun r hr ↦ (hcross r hr).1)
        j t0 ht0
    change F p = 0 at hFp
    change ∀ z ∈ Metric.closedBall p R0,
      (F z < 0 ↔ b z < 0) ∧ (F z = 0 ↔ b z = 0) ∧ (0 < F z ↔ 0 < b z) at hsign
    change ∀ r ∈ I, σ r ∈ Metric.closedBall p R0 →
      k * ‖deriv σ r‖ ≤ ε * deriv (F ∘ σ) r at hbound
    have hF : ContDiff ℝ 1 F := by
      have hsmooth : ContDiff ℝ 1
          (ChebyshevGeometry.factor s (d.labeling.geometry.active j)) := by
        generalize d.labeling.geometry.active j = i
        fin_cases i
        · exact (ChebyshevData.factor_derivatives s).1.of_le (by simp)
        · exact (ChebyshevData.factor_derivatives s).2.1.of_le (by simp)
        · exact (ChebyshevData.factor_derivatives s).2.2.1.of_le (by simp)
      exact hsmooth.comp C.contDiff
    have hFσ (r : ℝ) (hr : r ∈ I) :
        HasDerivAt (F ∘ σ) (deriv (F ∘ σ) r) r :=
      ((hF.differentiable (by simp)).differentiableAt.comp r
        (hσ r hr).differentiableAt).hasDerivAt
    have hdist : 0 < dist (σ 0) p := dist_pos.mpr (Ne.symm hpzero)
    let R := min R0 (dist (σ 0) p / 2)
    have hR : 0 < R := lt_min hR0 (half_pos hdist)
    have hRR0 : R ≤ R0 := min_le_left _ _
    have hstart : R < dist (σ 0) p :=
      (min_le_right _ _).trans_lt (half_lt_self hdist)
    have hεcases : ε = 1 ∨ ε = -1 := abs_eq_abs.mp (by simpa using hε)
    have hsame (z : Plane) (hz : dist z p ≤ R) :
        (0 < ε * F z ↔ 0 < ε * b z) ∧ (ε * F z < 0 ↔ ε * b z < 0) := by
      have hs := hsign z (hz.trans hRR0)
      rcases hεcases with he | he <;> rw [he]
      · simpa using ⟨hs.2.2, hs.1⟩
      · simpa using ⟨hs.1, hs.2.2⟩
    have hineq (r : ℝ) (hr : r ∈ I) : k * (R - dist (σ r) p) ≤ |F (σ r)| := by
      by_cases hin : dist (σ r) p < R
      · have hrne : r ≠ 0 := by
          intro he
          subst r
          exact (not_lt_of_ge hstart.le) hin
        rcases lt_or_gt_of_ne hrne with hrneg | hrpos
        · have hsub (t : ℝ) (ht : t ∈ Icc 0 (-r)) : -t ∈ I := by
            have hlo : r ≤ -t := by simpa only [neg_neg] using neg_le_neg ht.2
            exact ⟨lt_of_lt_of_le hr.1 hlo,
              lt_of_le_of_lt (neg_nonpos.mpr ht.1) S.radius_pos⟩
          have hσneg (t : ℝ) (ht : t ∈ Icc 0 (-r)) :
              HasDerivAt (fun u ↦ σ (-u)) (-deriv σ (-t)) t := by
            simpa only [Function.comp_def, Pi.neg_apply, id_eq, neg_smul, one_smul] using
              (hσ (-t) (hsub t ht)).scomp t (hasDerivAt_id t).neg
          have hfneg (t : ℝ) (ht : t ∈ Icc 0 (-r)) :
              HasDerivAt (fun u ↦ -ε * F (σ (-u))) (ε * deriv (F ∘ σ) (-t)) t := by
            simpa [Function.comp_def] using
              ((hFσ (-t) (hsub t ht)).comp t (hasDerivAt_id t).neg).const_mul (-ε)
          have hprog := last_entry_progress (neg_nonneg.mpr hrneg.le) hk.le
            (fun t ht ↦ (hσneg t ht).continuousAt.continuousWithinAt)
            (fun t ht ↦ (hfneg t ht).continuousAt.continuousWithinAt)
            hσneg hfneg
            (fun t ht hz ↦ by
              have htpos : 0 < t := by
                apply lt_of_le_of_ne ht.1
                intro he
                subst t
                exact (not_le_of_gt hstart) (by simpa only [neg_zero] using hz)
              have hneg := (hsame (σ (-t)) hz).2.mpr
                ((hcross (-t) (hsub t ht)).2.2.1 (neg_neg_of_pos htpos))
              simpa only [neg_mul] using neg_nonneg.mpr hneg.le)
            (by simpa only [neg_zero] using hstart.le)
            (by simpa only [neg_neg] using hin)
            (fun t ht hz ↦ by
              simpa only [norm_neg] using hbound (-t) (hsub t ht) (hz.trans hRR0))
          have hp' : k * (R - dist (σ r) p) ≤ -ε * F (σ r) := by
            simpa only [neg_neg] using hprog
          exact hp'.trans (by
            simpa [abs_mul, hε] using le_abs_self (-ε * F (σ r)))
        · have hsub : Icc 0 r ⊆ I := by
            intro t ht
            exact ⟨lt_of_lt_of_le hzero.1 ht.1, lt_of_le_of_lt ht.2 hr.2⟩
          have hprog := last_entry_progress hrpos.le hk.le
            (S.parametrization_smooth.continuousOn.mono hsub)
            (((hF.continuous.comp_continuousOn S.parametrization_smooth.continuousOn).const_mul
              ε).mono hsub)
            (fun t ht ↦ hσ t (hsub ht))
            (fun t ht ↦ (hFσ t (hsub ht)).const_mul ε)
            (fun t ht hz ↦ by
              have htpos : 0 < t := by
                apply lt_of_le_of_ne ht.1
                intro he
                subst t
                exact (not_le_of_gt hstart) hz
              exact ((hsame (σ t) hz).1.mpr ((hcross t (hsub ht)).2.2.2 htpos)).le)
            hstart.le hin
            (fun t ht hz ↦ hbound t (hsub ht) (hz.trans hRR0))
          exact hprog.trans (by simpa [abs_mul, hε] using le_abs_self (ε * F (σ r)))
      · exact (mul_nonpos_of_nonneg_of_nonpos hk.le (sub_nonpos.mpr (le_of_not_gt hin))).trans
          (abs_nonneg _)
    have hclosed : IsClosed {z : Plane | k * (R - dist z p) ≤ |F z|} :=
      isClosed_le (continuous_const.mul (continuous_const.sub
        (continuous_id.dist continuous_const))) hF.continuous.abs
    have hpineq : k * (R - dist p p) ≤ |F p| :=
      closure_minimal (by
        rintro z ⟨r, hr, rfl⟩
        exact hineq r hr.1) hclosed hp
    have : k * R ≤ 0 := by simpa [hFp] using hpineq
    exact (not_le_of_gt (mul_pos hk hR)) this

end Hilbert16.HostSectionGaps
