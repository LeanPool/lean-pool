/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Potential.ObstacleApproximation.WeakContinuity.LocalGradientBounds
public import LeanPool.SolaUnique.Library.Potential.ObstacleApproximation.WeakContinuity.Monotonicity
public import LeanPool.SolaUnique.Library.Potential.ObstacleApproximation.WeakContinuity.GradientAndFluxConvergence
public import LeanPool.SolaUnique.Library.Potential.ObstacleApproximation.WeakContinuity.SmoothTestConvergence
public import LeanPool.SolaUnique.Library.Positive.UpperTruncation.Defs
public import LeanPool.SolaUnique.Library.Positive.RieszMeasure.Defs
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import LeanPool.SolaUnique.Library.Positive.RieszMeasure.Measure
public import LeanPool.SolaUnique.Library.Measure.SignedRadon.Vague
public import LeanPool.SolaUnique.Library.Measure.VagueCompactness.Subsequence

/-!
# Weak continuity of Riesz measures

Smooth test convergence extends to continuous compactly supported tests,
giving vague convergence of the Riesz measures along increasing sequences.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff CompactlySupported

namespace PLaplace

section ContinuousTests

open Metric _root_.PLaplace.Positive
open scoped Convolution ENNReal NNReal Manifold

/-! ### From smooth tests to `C_c(Q, ℝ)` -/

/-- A function on `ℝⁿ` continuous with compact support inside the open `Q`, restricted to `Q`,
is integrable for every locally finite measure on `Q`. -/
theorem OA3_integrable_restrict {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)}
    {ν : Measure Q} [IsLocallyFiniteMeasure ν] {g : (Fin n → ℝ) → ℝ} (hg : Continuous g)
    {L : Set (Fin n → ℝ)} (hL : IsCompact L) (hLQ : L ⊆ (Q : Set (Fin n → ℝ)))
    (hgL : ∀ x, x ∉ L → g x = 0) : Integrable (fun y : Q => g y) ν := by
  have hS : IsCompact (Subtype.val ⁻¹' L : Set Q) := by
    rw [Subtype.isCompact_iff, Set.image_preimage_eq_inter_range, Subtype.range_coe,
      Set.inter_eq_left.2 hLQ]
    exact hL
  refine (hg.comp continuous_subtypeVal).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hS fun y hy => hgL _ hy)

/-- Convergence against smooth tests with compact support in `Q` gives convergence against
`C_c(Q, ℝ)`, for locally finite measures on `Q`. -/
theorem OA3_cc {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {m : ℕ → Measure Q}
    {μ : Measure Q} (hmf : ∀ j, IsLocallyFiniteMeasure (m j)) (hμf : IsLocallyFiniteMeasure μ)
    (hsmooth : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (Q : Set (Fin n → ℝ)) →
      Tendsto (fun j => ∫ y, φ y ∂(m j)) atTop (𝓝 (∫ y, φ y ∂μ))) :
    ∀ f : C_c(Q, ℝ), Tendsto (fun j => ∫ y, f y ∂(m j)) atTop (𝓝 (∫ y, f y ∂μ)) := by
  intro f
  -- the support of `f` in `ℝⁿ` and the zero extension
  set K : Set (Fin n → ℝ) := Subtype.val '' tsupport f with hK_def
  have hKc : IsCompact K := f.hasCompactSupport.isCompact.image continuous_subtypeVal
  have hKQ : K ⊆ (Q : Set (Fin n → ℝ)) := by
    rintro _ ⟨y, -, rfl⟩
    exact y.property
  obtain ⟨δ', hδ', hδ'Q⟩ := hKc.exists_thickening_subset_open Q.isOpen hKQ
  set δ0 := δ' / 3 with hδ0
  have hδ0pos : 0 < δ0 := by positivity
  have h2Q : cthickening (2 * δ0) K ⊆ (Q : Set (Fin n → ℝ)) :=
    (cthickening_subset_thickening' hδ' (by rw [hδ0]; linarith) K).trans hδ'Q
  have hfK : ∀ y : Q, (y : Fin n → ℝ) ∉ K → f y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h => hy ⟨y, h, rfl⟩
  classical
  set F : (Fin n → ℝ) → ℝ := fun x => if h : x ∈ (Q : Set (Fin n → ℝ)) then f ⟨x, h⟩ else 0
    with hF_def
  have hFQ : ∀ y : Q, F y = f y := fun y => by simp [hF_def, y.property]
  have hFK : ∀ x, x ∉ K → F x = 0 := by
    intro x hx
    by_cases h : x ∈ (Q : Set (Fin n → ℝ))
    · rw [hF_def]
      exact (dite_eq_left_of_eq_true (eq_true h)).trans (hfK ⟨x, h⟩ hx)
    · have h' : x ∉ Q := h
      simp [hF_def, h']
  have hFc : Continuous F := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ (Q : Set (Fin n → ℝ))
    · have hon : ContinuousOn F (Q : Set (Fin n → ℝ)) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have e : (Q : Set (Fin n → ℝ)).domRestrict F = fun y : Q => f y :=
          funext fun y => hFQ y
        rw [e]
        exact f.continuous
      exact hon.continuousAt (Q.isOpen.mem_nhds hx)
    · have hxK : x ∉ K := fun h => hx (hKQ h)
      have hev : F =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds hxK] with y hy using hFK y hy
      exact (continuousAt_const).congr hev.symm
  have hFcs : HasCompactSupport F := HasCompactSupport.intro hKc hFK
  -- the cutoff `ζ = 1` near `K`
  obtain ⟨ζ, hζ, hζc, hζs, hζ0, hζ1, hζK⟩ := OA3_cutoff hKc hδ0pos.le
    (show δ0 < 2 * δ0 by linarith)
  have hζQ : tsupport ζ ⊆ (Q : Set (Fin n → ℝ)) := hζs.trans h2Q
  have hζL : ∀ x, x ∉ cthickening (2 * δ0) K → ζ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hζs h)
  have := hμf
  have hζμ : Integrable (fun y : Q => ζ y) μ :=
    OA3_integrable_restrict hζ.continuous hKc.cthickening h2Q hζL
  have hζm : ∀ j, Integrable (fun y : Q => ζ y) (m j) := fun j => by
    have := hmf j
    exact OA3_integrable_restrict hζ.continuous hKc.cthickening h2Q hζL
  have hfμ : Integrable (fun y : Q => f y) μ :=
    f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hfm : ∀ j, Integrable (fun y : Q => f y) (m j) := fun j => by
    have := hmf j
    exact f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  set A := ∫ y, ζ y ∂μ with hA
  have hA0 : 0 ≤ A := integral_nonneg fun y => hζ0 _
  have hζlim := hsmooth ζ hζ hζc hζQ
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- the smooth approximation `φ` of `F` within `η`
  set η := ε / (4 * (A + 2)) with hη
  have hηpos : 0 < η := by positivity
  obtain ⟨r, hr, hrF⟩ :=
    Metric.uniformContinuous_iff.1 (hFcs.uniformContinuous_of_continuous hFc) η hηpos
  set ρ0 := min r δ0 / 2 with hρ0
  have hρ0pos : 0 < ρ0 := by positivity
  let ρ : ContDiffBump (0 : Fin n → ℝ) := ⟨ρ0 / 2, ρ0, half_pos hρ0pos, half_lt_self hρ0pos⟩
  have hρr : ρ.rOut = ρ0 := rfl
  set φ := ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F with hφ_def
  have hφs : ContDiff ℝ ∞ φ :=
    ρ.hasCompactSupport_normed.contDiff_convolution_left
      (L := ContinuousLinearMap.lsmul ℝ ℝ) (ρ.contDiff_normed (n := ⊤)) hFc.locallyIntegrable
  have hφL : ∀ x, x ∉ cthickening δ0 K → φ x = 0 := by
    intro x hx
    refine mollify_eq_zero ρ K F hFK fun h => hx ?_
    refine thickening_subset_cthickening _ _ (thickening_mono ?_ K h)
    rw [hρr, hρ0]
    linarith [min_le_right r δ0]
  have hφsupp : tsupport φ ⊆ cthickening δ0 K :=
    closure_minimal (fun x hx => by_contra fun h => hx (hφL x h)) isClosed_cthickening
  have hφc : HasCompactSupport φ :=
    hKc.cthickening.of_isClosed_subset (isClosed_tsupport _) hφsupp
  have hφQ : tsupport φ ⊆ (Q : Set (Fin n → ℝ)) :=
    hφsupp.trans ((cthickening_mono (by linarith) K).trans h2Q)
  have hrle : ρ.rOut ≤ r := by
    rw [hρr, hρ0]
    linarith [min_le_left r δ0, half_le_self (le_min hr.le hδ0pos.le)]
  have hφF : ∀ x, dist (φ x) (F x) ≤ η := fun x =>
    ρ.dist_normed_convolution_le hFc.aestronglyMeasurable fun y hy =>
      (hrF ((mem_ball.1 hy).trans_le hrle)).le
  have hφL' : ∀ x, x ∉ cthickening (2 * δ0) K → φ x = 0 := fun x hx =>
    hφL x fun h => hx (cthickening_mono (by linarith) K h)
  have hφμ : Integrable (fun y : Q => φ y) μ :=
    OA3_integrable_restrict hφs.continuous hKc.cthickening h2Q hφL'
  have hφm : ∀ j, Integrable (fun y : Q => φ y) (m j) := fun j => by
    have := hmf j
    exact OA3_integrable_restrict hφs.continuous hKc.cthickening h2Q hφL'
  -- the pointwise comparison `|f - φ| ≤ η ζ`
  have hpt : ∀ y : Q, ‖f y - φ y‖ ≤ η * ζ y := by
    intro y
    by_cases hy : (y : Fin n → ℝ) ∈ cthickening δ0 K
    · rw [hζK _ hy, mul_one, ← hFQ y, ← dist_eq_norm, dist_comm]
      exact hφF y
    · have hfy : f y = 0 := hfK y fun h => hy (self_subset_cthickening K h)
      rw [hfy, hφL _ hy, sub_zero, norm_zero]
      exact mul_nonneg hηpos.le (hζ0 _)
  have hdiff : ∀ (ν : Measure Q), Integrable (fun y : Q => ζ y) ν →
      Integrable (fun y : Q => f y) ν → Integrable (fun y : Q => φ y) ν →
      ‖∫ y, f y ∂ν - ∫ y, φ y ∂ν‖ ≤ η * ∫ y, ζ y ∂ν := by
    intro ν h1 h2 h3
    rw [← integral_sub h2 h3, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (h1.const_mul η) (ae_of_all _ hpt)
  have hφlim := hsmooth φ hφs hφc hφQ
  rw [Metric.tendsto_atTop] at hφlim
  obtain ⟨N1, hN1⟩ := hφlim (ε / 2) (half_pos hε)
  obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.1 hζlim) 1 one_pos
  refine ⟨max N1 N2, fun j hj => ?_⟩
  have h1 := hN1 j ((le_max_left _ _).trans hj)
  have h2 := hN2 j ((le_max_right _ _).trans hj)
  rw [Real.dist_eq] at h1 h2
  have hmj := hdiff (m j) (hζm j) (hfm j) (hφm j)
  have hμj := hdiff μ hζμ hfμ hφμ
  rw [Real.norm_eq_abs] at hmj hμj
  have hζj : ∫ y, ζ y ∂(m j) ≤ A + 1 := by linarith [le_abs_self (∫ y, ζ y ∂(m j) - A)]
  have hb1 : η * ∫ y, ζ y ∂(m j) ≤ η * (A + 1) := mul_le_mul_of_nonneg_left hζj hηpos.le
  have hb2 : η * (A + 1) + η * A < ε / 2 := by
    have hA2 : 0 < A + 2 := by linarith
    have e : η * (A + 1) + η * A = ε * (2 * A + 1) / (4 * (A + 2)) := by
      rw [hη]
      field_simp
      ring
    rw [e, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  rw [Real.dist_eq]
  calc |∫ y, f y ∂(m j) - ∫ y, f y ∂μ|
      = |(∫ y, f y ∂(m j) - ∫ y, φ y ∂(m j)) + (∫ y, φ y ∂(m j) - ∫ y, φ y ∂μ) -
          (∫ y, f y ∂μ - ∫ y, φ y ∂μ)| := by ring_nf
    _ ≤ |∫ y, f y ∂(m j) - ∫ y, φ y ∂(m j)| + |∫ y, φ y ∂(m j) - ∫ y, φ y ∂μ| +
          |∫ y, f y ∂μ - ∫ y, φ y ∂μ| := by
        refine (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ < ε := by linarith

end ContinuousTests

/-- Weak continuity for increasing sequences (Trudinger–Wang, Theorem 3.1): for `2 < p < n` and a
structural strictly monotone field on the open `Q`,
if superharmonic `h j` with Riesz measures `m j` increase at every point of `Q` to a superharmonic
`u` with Riesz measure `μ`, then `m j → μ` vaguely on `Q`. -/
theorem tendsto_rieszMeasure_of_monotone {n : ℕ} (p : ℝ) (hp : 2 < p) (hpn : p < (n : ℝ))
    (ν Λ : ℝ) (hν : 0 < ν) (hΛ : 0 < Λ)
    (Q : TopologicalSpace.Opens (Fin n → ℝ)) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hb : Positive.StructureOn Q p ν Λ b)
    (hm : ∀ᵐ x ∂(volume.restrict (Q : Set (Fin n → ℝ))), ∀ ξ η : Fin n → ℝ, ξ ≠ η →
      0 < dot (b x ξ - b x η) (ξ - η))
    (h : ℕ → (Fin n → ℝ) → EReal) (m : ℕ → Measure Q) (u : (Fin n → ℝ) → EReal)
    (μ : Measure Q) (hh : ∀ j, Positive.IsSuperharmonic Q p b (h j))
    (hhm : ∀ j, Positive.IsRieszMeasure Q b (h j) (m j))
    (hu : Positive.IsSuperharmonic Q p b u) (hμ : Positive.IsRieszMeasure Q b u μ)
    (hmono : ∀ y ∈ (Q : Set (Fin n → ℝ)), Monotone (fun j => h j y))
    (hlim : ∀ y ∈ (Q : Set (Fin n → ℝ)), Tendsto (fun j => h j y) atTop (𝓝 (u y))) :
    ∀ f : C_c(Q, ℝ), Tendsto (fun j => ∫ y, f y ∂(m j)) atTop (𝓝 (∫ y, f y ∂μ)) := by
  -- `0 < Λ` is not needed: the structure constant is replaced by `max ν Λ`
  have _ := hΛ
  have hp' : 2 < p ∧ p < (n : ℝ) := ⟨hp, hpn⟩
  have hνΛ : 0 < ν ∧ ν ≤ max ν Λ := ⟨hν, le_max_left _ _⟩
  have hb' : Positive.StructureOn Q p ν (max ν Λ) b :=
    ⟨hb.1, hb.2.1, hb.2.2.mono fun x hx ξ => ⟨(hx ξ).1, (hx ξ).2.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (PLaplace.len_nonneg _) _))⟩⟩
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  have hs1 : (1 : ℝ) < (n : ℝ) * (p - 1) / ((n : ℝ) - 1) := by
    rw [lt_div_iff₀ hn1]
    nlinarith
  choose G hGs hGcap using fun j => OA3_capData hp' hνΛ hb' hm (hh j)
  obtain ⟨Gu, hGus, hGucap⟩ := OA3_capData hp' hνΛ hb' hm hu
  have hlow : ∀ j, ∀ x ∈ (Q : Set (Fin n → ℝ)), h 0 x ≤ h j x := fun j x hx =>
    hmono x hx (Nat.zero_le j)
  have hup : ∀ j, ∀ x ∈ (Q : Set (Fin n → ℝ)), h j x ≤ u x := fun j x hx =>
    (hmono x hx).ge_of_tendsto (hlim x hx) j
  refine OA3_cc (fun j => (hhm j).2.2.1) hμ.2.2.1 fun φ hφ hφc hφQ => ?_
  have hconv := OA3_smoothConv hp' hνΛ hb' hm (hh 0) hu hlow hup hlim
    (fun j => hGs j 1 le_rfl hs1) (hGus 1 le_rfl hs1) (fun j k => hGcap j k) hGucap hφ hφc hφQ
  have hR : ∀ j, ∫ y, φ y ∂(m j) = ∫ x in (Q : Set (Fin n → ℝ)),
      dot (b x (G j x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) := by
    intro j
    obtain ⟨-, -, -, GR, hGR1, -, hGRid⟩ := hhm j
    rw [← hGRid φ hφ hφc hφQ]
    refine integral_congr_ae ?_
    filter_upwards [PLaplace.weakGradient_ae_eq_of_memLpLoc hGR1 (hGs j 1 le_rfl hs1)] with x hx
    rw [hx]
  have hRu : ∫ y, φ y ∂μ = ∫ x in (Q : Set (Fin n → ℝ)),
      dot (b x (Gu x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) := by
    obtain ⟨-, -, -, GR, hGR1, -, hGRid⟩ := hμ
    rw [← hGRid φ hφ hφc hφQ]
    refine integral_congr_ae ?_
    filter_upwards [PLaplace.weakGradient_ae_eq_of_memLpLoc hGR1 (hGus 1 le_rfl hs1)] with x hx
    rw [hx]
  rw [funext hR, hRu]
  exact hconv

end PLaplace

end
