/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostSectionGaps
public import LeanPool.Hilbert16.Proof.Geometry.HostSourceSmoothness
public import LeanPool.Hilbert16.Proof.Geometry.HostSourceAlgebra
public import LeanPool.Hilbert16.Proof.Geometry.SourceSectionNormalProgress
public import LeanPool.Hilbert16.Proof.Geometry.SignedDistanceSides
public import LeanPool.Hilbert16.Proof.Analysis.StrictUpcrossingUnique

/-!
# Crossing signs on the original source section

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §§2.1–2.3,
lines 166–250, and the regular transition discussion at lines 269–274;
`coord/PROOF_ROUTE.md`, Section 2, items 1–4.
DAG node: `G08_SourceSectionCrossingSigns`.

One orientation sign works on the entire original open section: its transverse
determinant is positive with this sign, it meets the actual source boundary only
at coordinate zero, and the signed distance changes from negative to positive.
The plane, source domain, source field and supplied section are unchanged.

This is a stage 2 declaration. The generic signed-distance and strict-upcrossing
lemmas and the source normal-progress lemma remain separate proof obligations.
No differentiability of signed distance or extension to the section endpoints
is included among the hypotheses.
-/

@[expose] public section

noncomputable section

namespace Hilbert16.HostSectionGaps

open Set HostSourceFamily
open Hilbert16Target (Plane)

/-- The full source section crosses the actual source boundary once with consistent signs.

Source: §§2.1–2.3, lines 166–250, and lines 269–274 of the source TeX;
DAG `G08_SourceSectionCrossingSigns`. Both section orientations and `T = 0` are allowed.
The signed-distance function is used only continuously. In particular, this statement
does not assume regularity of the supplied stable or unstable hit selectors.

Proof relative to the named DAG dependencies:
1. Let G = d.labeling.geometry. The coordinate equivalence C is a homeomorphism,
   so Omega is open and nonempty and Gamma is its frontier. The point with pair
   coordinates (0,bottomLevel-1) is outside Omega, since its source C factor is 1.
   Apply `G08_SignedDistanceSides`: b is continuous, is negative exactly in Omega,
   is zero exactly on Gamma, and is positive exactly outside closure Omega.
2. Put D(r) = det(sigma'(r),X(sigma(r))). The section is smooth on its open
   interval. Apply `M_C07_ContDiffOnDerivContinuous` to each scalar coordinate
   of sigma; the coordinate-projection chain rule identifies its derivative
   with the corresponding coordinate of sigma'. Thus sigma' is continuous.
   `G05_HostSourceSmoothness` gives continuity of X, hence of D. The fields
   LocalData.zero_mem and LocalData.transverse at parameter zero give D(r) != 0
   everywhere on the interval.
3. The positive radius puts zero in the interval. Set epsilon = 1 if D(0) > 0,
   and epsilon = -1 otherwise. Its absolute value is one and epsilon*D(0) > 0.
   If epsilon*D were negative elsewhere, the ascending or descending IVT
   (`M_C07_IntermediateValueAscending`, `M_G10_IntermediateValueDescending`)
   on the segment joining that point to zero would contradict D != 0.
   Equality to zero is already excluded, so epsilon*D is positive everywhere.
4. Fix r0 with b(sigma(r0)) = 0, and put p = sigma(r0). Step 1 puts p in Gamma.
   It cannot be a transported vertex: vertex_jet in `G05_HostSourceAlgebra`
   makes X vanish there, contradicting transversality. The coordinate maps
   InvariantSaddles.coordinates and C.symm agree componentwise. The geometry's
   edge_partition therefore gives j and t0 in (0,1) with p = edgePoint d j t0.
5. Apply `G08_SourceSectionNormalProgress` using this j,t0 and the same epsilon
   from step 3. Its exact active factor F satisfies F(p) = 0. It supplies
   k > 0 and R > 0, agreement of the three signs of F and b on closedBall(p,R),
   and k*norm(sigma'(r)) <= epsilon*(F composed with sigma)'(r) whenever the
   section point is in that ball. At r0, regularity of the section makes the
   left side strictly positive, so the signed scalar derivative is positive.
   NormalProgress takes the determinant sign as input and does not use this
   theorem or boundary isolation.
6. Set f(r) = epsilon*F(sigma(r)). `G01E_ChebyshevFactorDerivatives` supplies
   smoothness of each possible active factor. Thus f has derivative d0 > 0
   at r0 and f(r0) = 0. By `M_G04Q_DerivativeSlope`, its quotient
   f(r)/(r-r0) is greater than d0/2 near r0, excluding r0 itself. Choose a
   positive radius also lying inside the section interval and, by continuity
   of sigma, mapping into ball(p,R). Then f is strictly negative to the left
   and positive to the right. The matching factor/distance signs and the two
   cases epsilon = 1 or -1 transfer this to g(r) = epsilon*b(sigma(r)).
   No derivative of b or g is taken.
7. The function g is continuous. Its zeros are precisely the zeros considered
   in step 4, since epsilon is nonzero. Steps 4–6 give strict upward crossing
   at every zero. H.section_origin, H.sectionPosition_mem and edge_on_boundary
   put sigma(0) on Gamma, hence g(0) = 0. Apply `G08_StrictUpcrossingUnique`
   on (-S.radius,S.radius) with anchor zero: g vanishes exactly at zero and
   has the asserted strict signs on the whole negative and positive halves.
8. By step 1 and epsilon != 0, sigma(r) belongs to Gamma exactly when g(r) = 0.
   Combine step 7 with the determinant sign from step 3. Every compact segment
   used above lies strictly inside the original interval, so no endpoint limit
   or shortening of the section has been used.
-/
theorem source_section_crossing_signs {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (hT : 0 ≤ T) (H : Data d T) (e : Edge s) :
    let S := (H.localData e).crossSection
    let σ := S.parametrization
    let I := Ioo (-S.radius) S.radius
    let C : Plane ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
    let Ω : Set Plane := C ⁻¹' ChebyshevData.domain s
    let Γ : Set Plane := C ⁻¹' ChebyshevData.boundary s
    let X : Plane → Plane := parameterField d T (0, 0)
    let b : Plane → ℝ := fun z ↦ Metric.infDist z (closure Ω) - Metric.infDist z Ωᶜ
    let det : Plane → Plane → ℝ := fun v w ↦ v 0 * w 1 - v 1 * w 0
    ∃ ε : ℝ, |ε| = 1 ∧ ∀ r ∈ I,
      0 < ε * det (deriv σ r) (X (σ r)) ∧
      (σ r ∈ Γ ↔ r = 0) ∧
      (r < 0 → ε * b (σ r) < 0) ∧
      (0 < r → 0 < ε * b (σ r)) := by
  classical
  let S := (H.localData e).crossSection
  let σ := S.parametrization
  let I := Ioo (-S.radius) S.radius
  let C : Plane ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let Ω : Set Plane := C ⁻¹' ChebyshevData.domain s
  let Γ : Set Plane := C ⁻¹' ChebyshevData.boundary s
  let X : Plane → Plane := parameterField d T (0, 0)
  let b : Plane → ℝ := fun z ↦ Metric.infDist z (closure Ω) - Metric.infDist z Ωᶜ
  let det : Plane → Plane → ℝ := fun v w ↦ v 0 * w 1 - v 1 * w 0
  let D : ℝ → ℝ := fun r ↦ det (deriv σ r) (X (σ r))
  let G := d.labeling.geometry
  change ∃ ε : ℝ, |ε| = 1 ∧ ∀ r ∈ I,
    0 < ε * D r ∧ (σ r ∈ Γ ↔ r = 0) ∧
      (r < 0 → ε * b (σ r) < 0) ∧ (0 < r → 0 < ε * b (σ r))
  have h0 : (0 : ℝ) ∈ I := ⟨neg_neg_of_pos S.radius_pos, S.radius_pos⟩
  have hσc : ContinuousOn σ I := S.parametrization_smooth.continuousOn
  have hσ (r : ℝ) (hr : r ∈ I) : HasDerivAt σ (deriv σ r) r :=
    ((S.parametrization_smooth.contDiffAt (isOpen_Ioo.mem_nhds hr)).differentiableAt
      (by simp)).hasDerivAt
  have hσd : ContinuousOn (deriv σ) I :=
    S.parametrization_smooth.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)
  have hX : Continuous X := by
    have hc : Continuous (fun z : Plane ↦ ((0 : Parameters s), z)) :=
      continuous_const.prodMk continuous_id
    have hh := (parameterField_contDiff d T).continuous.comp hc
    exact hh
  have hXσ := hX.comp_continuousOn hσc
  have hDc : ContinuousOn D I :=
    ((continuousOn_pi.mp hσd 0).mul (continuousOn_pi.mp hXσ 1)).sub
      ((continuousOn_pi.mp hσd 1).mul (continuousOn_pi.mp hXσ 0))
  have hDn (r : ℝ) (hr : r ∈ I) : D r ≠ 0 :=
    (H.localData e).transverse 0 (H.localData e).zero_mem r hr
  obtain ⟨ε, hε, hε0⟩ : ∃ ε : ℝ, |ε| = 1 ∧ 0 < ε * D 0 := by
    rcases lt_or_gt_of_ne (hDn 0 h0) with hn | hp
    · exact ⟨-1, by norm_num, by simpa using hn⟩
    · exact ⟨1, by norm_num, by simpa using hp⟩
  have hεne : ε ≠ 0 := abs_pos.mp (by rw [hε]; norm_num)
  have horient (r : ℝ) (hr : r ∈ I) : 0 < ε * D r := by
    by_contra hn
    have hn' : ε * D r ≤ 0 := le_of_not_gt hn
    have hc : ContinuousOn (fun t ↦ ε * D t) I := continuousOn_const.mul hDc
    have hz : ∃ z ∈ I, ε * D z = 0 := by
      rcases le_total 0 r with hle | hle
      · have hsub : Icc 0 r ⊆ I := fun z hz ↦
          ⟨lt_of_lt_of_le h0.1 hz.1, lt_of_le_of_lt hz.2 hr.2⟩
        obtain ⟨z, hz, heq⟩ := intermediate_value_Icc' hle (hc.mono hsub)
          (show (0 : ℝ) ∈ Icc (ε * D r) (ε * D 0) from ⟨hn', hε0.le⟩)
        exact ⟨z, hsub hz, heq⟩
      · have hsub : Icc r 0 ⊆ I := fun z hz ↦
          ⟨lt_of_lt_of_le hr.1 hz.1, lt_of_le_of_lt hz.2 h0.2⟩
        obtain ⟨z, hz, heq⟩ := intermediate_value_Icc hle (hc.mono hsub)
          (show (0 : ℝ) ∈ Icc (ε * D r) (ε * D 0) from ⟨hn', hε0.le⟩)
        exact ⟨z, hsub hz, heq⟩
    obtain ⟨z, hz, heq⟩ := hz
    exact (mul_ne_zero hεne (hDn z hz)) heq
  have hΩopen : IsOpen Ω := G.domain_open.preimage C.continuous
  have hΩne : Ω.Nonempty := by
    obtain ⟨z, hz⟩ := G.domain_nonempty
    exact ⟨C.symm z, by simpa [Ω] using hz⟩
  have hΩcomp : Ωᶜ.Nonempty := by
    refine ⟨C.symm (0, ChebyshevData.bottomLevel - 1), ?_⟩
    simp [Ω, ChebyshevData.domain, ChebyshevData.C]
  have hΓ : Γ = frontier Ω := C.toHomeomorph.preimage_frontier _
  obtain ⟨hbc, hbs⟩ := signedDistanceSides Ω hΩopen hΩne hΩcomp
  have hbzero (z : Plane) : b z = 0 ↔ z ∈ Γ := by
    rw [hΓ]
    exact (hbs z).2.1
  have hCE (j : Edge s) (t : ℝ) : C (edgePoint d j t) = G.edge j t := rfl
  have hb0 : b (σ 0) = 0 := by
    apply (hbzero _).mpr
    change C ((H.localData e).crossSection.parametrization 0) ∈ ChebyshevData.boundary s
    rw [H.section_origin, hCE]
    exact G.edge_on_boundary e (Ioo_subset_Icc_self (H.sectionPosition_mem e))
  let g : ℝ → ℝ := fun r ↦ ε * b (σ r)
  have hgc : ContinuousOn g I := continuousOn_const.mul (hbc.comp_continuousOn hσc)
  have hg0 : g 0 = 0 := by simp [g, hb0]
  have hcross : ∀ t ∈ I, g t = 0 → ∃ δ : ℝ, 0 < δ ∧
      (∀ r ∈ I, t - δ < r → r < t → g r < 0) ∧
      (∀ r ∈ I, t < r → r < t + δ → 0 < g r) := by
    intro t ht hgt
    have hbt : b (σ t) = 0 := (mul_eq_zero.mp hgt).resolve_left hεne
    have hboundary : C (σ t) ∈ ChebyshevData.boundary s := (hbzero _).mp hbt
    have hnvertex : C (σ t) ∉ range G.vertex := by
      rintro ⟨j, hj⟩
      have hcoord : InvariantSaddles.coordinates (G.vertex j) = σ t := by
        rw [hj]
        ext i
        fin_cases i <;> rfl
      have hz := (vertex_jet d T 0 0 j).1
      change X (InvariantSaddles.coordinates (G.vertex j)) = 0 at hz
      rw [hcoord] at hz
      apply hDn t ht
      simp [D, det, hz]
    have hedge : C (σ t) ∈ ⋃ j, G.edge j '' Ioo 0 1 :=
      G.edge_partition ▸ ⟨hboundary, hnvertex⟩
    obtain ⟨j, t0, ht0, heq⟩ := Set.mem_iUnion.mp hedge
    have hp : edgePoint d j t0 = σ t := C.injective ((hCE j t0).trans heq)
    let F : Plane → ℝ := fun z ↦ ChebyshevGeometry.factor s (G.active j) (C z)
    obtain ⟨k, hk, R, hR, hFp, hsign, hbound⟩ :=
      source_section_normal_progress d T hT H e ε hε horient j t0 ht0
    change F (edgePoint d j t0) = 0 at hFp
    change ∀ z ∈ Metric.closedBall (edgePoint d j t0) R,
      (F z < 0 ↔ b z < 0) ∧ (F z = 0 ↔ b z = 0) ∧ (0 < F z ↔ 0 < b z) at hsign
    change ∀ r ∈ I, σ r ∈ Metric.closedBall (edgePoint d j t0) R →
      k * ‖deriv σ r‖ ≤ ε * deriv (F ∘ σ) r at hbound
    rw [hp] at hFp hsign hbound
    have hF : ContDiff ℝ 1 F := by
      have hsmooth : ContDiff ℝ 1 (ChebyshevGeometry.factor s (G.active j)) := by
        generalize G.active j = i
        fin_cases i
        · exact (ChebyshevData.factor_derivatives s).1.of_le (by simp)
        · exact (ChebyshevData.factor_derivatives s).2.1.of_le (by simp)
        · exact (ChebyshevData.factor_derivatives s).2.2.1.of_le (by simp)
      exact hsmooth.comp C.contDiff
    have hFσ : HasDerivAt (F ∘ σ) (deriv (F ∘ σ) t) t :=
      ((hF.differentiable (by simp)).differentiableAt.comp t
        (hσ t ht).differentiableAt).hasDerivAt
    have hpos : 0 < ε * deriv (F ∘ σ) t :=
      (mul_pos hk (norm_pos_iff.mpr (S.regular t ht))).trans_le
        (hbound t ht (Metric.mem_closedBall_self hR.le))
    have hf := hFσ.const_mul ε
    have hsl := hf.tendsto_slope.eventually (Ioi_mem_nhds hpos)
    rw [eventually_nhdsWithin_iff] at hsl
    have hball := (hσ t ht).continuousAt.eventually (Metric.ball_mem_nhds (σ t) hR)
    obtain ⟨δ, hδ, hnear⟩ := Metric.eventually_nhds_iff.mp (hsl.and hball)
    have hεcases : ε = 1 ∨ ε = -1 := abs_eq_abs.mp (by simpa using hε)
    have hsame (r : ℝ) (hr : dist r t < δ) :
        (ε * F (σ r) < 0 ↔ g r < 0) ∧ (0 < ε * F (σ r) ↔ 0 < g r) := by
      have hs := hsign (σ r) (Metric.ball_subset_closedBall (hnear hr).2)
      rcases hεcases with he | he <;> simp only [he, g, one_mul, neg_one_mul]
      · exact ⟨hs.1, hs.2.2⟩
      · simpa only [neg_lt_zero, neg_pos] using ⟨hs.2.2, hs.1⟩
    refine ⟨δ, hδ, ?_, ?_⟩
    · intro r hr hlo hlt
      have hdist : dist r t < δ := by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt)]; linarith
      have hs := (hnear hdist).1 (show r ∈ ({t} : Set ℝ)ᶜ from hlt.ne)
      have hquot : 0 < (ε * F (σ r)) / (r - t) := by
        simpa [slope_def_field, Function.comp_def, hFp] using hs
      apply (hsame r hdist).1.mp
      exact (div_pos_iff.mp hquot).resolve_left (by intro h; linarith [h.2]) |>.1
    · intro r hr hlt hhi
      have hdist : dist r t < δ := by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hlt)]; linarith
      have hs := (hnear hdist).1 (show r ∈ ({t} : Set ℝ)ᶜ from hlt.ne')
      have hquot : 0 < (ε * F (σ r)) / (r - t) := by
        simpa [slope_def_field, Function.comp_def, hFp] using hs
      apply (hsame r hdist).2.mp
      exact (div_pos_iff.mp hquot).resolve_right (by intro h; linarith [h.2]) |>.1
  have huniq := strictUpcrossingUnique h0 hgc hg0 hcross
  refine ⟨ε, hε, fun r hr ↦ ⟨horient r hr, ?_, (huniq r hr).2⟩⟩
  exact ((hbzero (σ r)).symm.trans (by simp only [g, mul_eq_zero, hεne, false_or])).trans
    (huniq r hr).1

end Hilbert16.HostSectionGaps
