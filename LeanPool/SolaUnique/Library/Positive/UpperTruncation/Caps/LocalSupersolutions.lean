/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Positive.Weak.Defs
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import LeanPool.SolaUnique.Library.Common.Potential.LevelEnergy
public import LeanPool.SolaUnique.Library.Common.Potential.Supersolution

/-!
# Local estimates and gluing for supersolutions

Reflection gives an energy bound for supersolutions bounded above.
Monotonicity, uniform integrability, and a local gluing lemma are used
to pass to increasing limits.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.Positive

/-! ### Supersolutions through the reflection `b̃(x, ξ) = -b(x, -ξ)` -/

/-- **Caccioppoli for supersolutions bounded above.** If `h ≤ M` on `Q`, then
`∫_Q η^p |Dh|^p ≤ A ∫_Q (M + 1 - h)^p |Dη|^p` (the subsolution bound for the reflection
`-h` at the level `-(M + 1)`). -/
theorem UT2_energy_le_of_isSupersolution (n : ℕ) (p κ : ℝ) (hp : 2 < p ∧ p < (n : ℝ))
    (hκ : 1 ≤ κ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (Q : TopologicalSpace.Opens (Fin n → ℝ))
      (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν : ℝ), 0 < ν →
      StructureOn Q p ν (κ * ν) b →
      ∀ (h : (Fin n → ℝ) → ℝ) (H : (Fin n → ℝ) → (Fin n → ℝ)), IsSupersolution Q p b h H →
      ∀ M : ℝ, (∀ x ∈ (Q : Set (Fin n → ℝ)), h x ≤ M) →
      ∀ η : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ (Q : Set (Fin n → ℝ)) → (∀ x, 0 ≤ η x) →
        (∫ x in (Q : Set (Fin n → ℝ)), η x ^ p * len (H x) ^ p) ≤
          A * ∫ x in (Q : Set (Fin n → ℝ)),
            (M + 1 - h x) ^ p * len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p := by
  obtain ⟨A, hA, hE⟩ := PLaplace.upperLevel_energy_le n p κ hp hκ
  refine ⟨A, hA, fun Q b ν hν hS h H hsup M hM η hη hηc hηQ hη0 => ?_⟩
  have h1 := hE Q (fun x ξ => -b x (-ξ)) ν hν (PLaplace.structureOn_reflect hS) (fun x => -h x)
    (fun x => -H x) (PLaplace.isSubsolution_reflect hsup) (-(M + 1)) η hη hηc hηQ hη0
  calc (∫ x in (Q : Set (Fin n → ℝ)), η x ^ p * len (H x) ^ p)
      = ∫ x in (Q : Set (Fin n → ℝ)),
          η x ^ p * len (if -(M + 1) < -h x then -H x else 0) ^ p := by
        refine setIntegral_congr_fun Q.isOpen.measurableSet fun x hx => ?_
        have hlt : -(M + 1) < -h x := by linarith [hM x hx]
        simp only [ite_eq_left hlt, PLaplace.len_neg]
    _ ≤ A * ∫ x in (Q : Set (Fin n → ℝ)),
          max (-h x - -(M + 1)) 0 ^ p * len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p := h1
    _ = A * ∫ x in (Q : Set (Fin n → ℝ)),
          (M + 1 - h x) ^ p * len (fun i => fderiv ℝ η x (Pi.single i 1)) ^ p := by
        congr 1
        refine setIntegral_congr_fun Q.isOpen.measurableSet fun x hx => ?_
        have hmax : max (-h x - -(M + 1)) 0 = M + 1 - h x := by
          rw [max_eq_left (by linarith [hM x hx])]
          ring
        simp only [hmax]

/-! ### Pointwise convergence of gradients and uniform integrability -/

/-- **Pointwise convergence from the monotone defect.** If `B` is continuous and strictly
monotone and `(B ξ_j - B ζ) · (ξ_j - ζ) → 0`, then `ξ_j → ζ`: the defect along the segment
from `ζ` to `ξ_j` is nondecreasing, and on the sphere of radius `ε / 2` about `ζ` it has a
positive minimum. -/
theorem UT2_tendsto_of_monotone {n : ℕ} {B : (Fin n → ℝ) → (Fin n → ℝ)} (hBc : Continuous B)
    (hBm : ∀ ξ η : Fin n → ℝ, ξ ≠ η → 0 < dot (B ξ - B η) (ξ - η)) {ξ : ℕ → Fin n → ℝ}
    {ζ : Fin n → ℝ} (h : Tendsto (fun j => dot (B (ξ j) - B ζ) (ξ j - ζ)) atTop (𝓝 0)) :
    Tendsto ξ atTop (𝓝 ζ) := by
  have hBm' : ∀ ξ η : Fin n → ℝ, 0 ≤ dot (B ξ - B η) (ξ - η) := fun ξ η => by
    by_cases h : ξ = η
    · subst h
      simp [PLaplace.dot_zero]
    · exact (hBm ξ η h).le
  rw [Metric.tendsto_atTop]
  intro ε hε
  set F : (Fin n → ℝ) → ℝ := fun w => dot (B (ζ + w) - B ζ) w with hF
  have hFc : Continuous F := PLaplace.continuous_dot.comp
    (((hBc.comp (continuous_const.add continuous_id)).sub continuous_const).prodMk continuous_id)
  obtain ⟨c, hc, hcF⟩ : ∃ c > 0, ∀ w : Fin n → ℝ, ‖w‖ = ε / 2 → c ≤ F w := by
    rcases (Metric.sphere (0 : Fin n → ℝ) (ε / 2)).eq_empty_or_nonempty with hS | hS
    · refine ⟨1, one_pos, fun w hw => ?_⟩
      have hmem : w ∈ Metric.sphere (0 : Fin n → ℝ) (ε / 2) := mem_sphere_zero_iff_norm.2 hw
      rw [hS] at hmem
      exact hmem.elim
    · obtain ⟨w0, hw0, hmin⟩ := (isCompact_sphere (0 : Fin n → ℝ) (ε / 2)).exists_isMinOn hS
        hFc.continuousOn
      have hw0n : ‖w0‖ = ε / 2 := mem_sphere_zero_iff_norm.1 hw0
      have hw0ne : w0 ≠ 0 := fun h0 => by
        rw [h0, norm_zero] at hw0n
        linarith
      refine ⟨F w0, ?_, fun w hw => isMinOn_iff.1 hmin w (mem_sphere_zero_iff_norm.2 hw)⟩
      have h1 := hBm (ζ + w0) ζ (fun h' => hw0ne (by simpa using h'))
      simpa [hF] using h1
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds hc))
  refine ⟨N, fun j hj => ?_⟩
  by_contra hfar
  push Not at hfar
  have h3 := hN j hj
  set w := ξ j - ζ with hw
  have hd : dist (ξ j) ζ = ‖w‖ := dist_eq_norm _ _
  have hwpos : 0 < ‖w‖ := by linarith [hd ▸ hfar]
  set s := ε / 2 / ‖w‖ with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := by
    rw [hs, div_le_one hwpos]
    linarith [hd ▸ hfar]
  have hsw : ‖s • w‖ = ε / 2 := by
    rw [norm_smul, Real.norm_of_nonneg hs0.le, hs, div_mul_cancel₀ _ hwpos.ne']
  have h1 := hcF (s • w) hsw
  simp only [hF, PLaplace.dot_smul, PLaplace.dot_sub_left] at h1
  have h2 := hBm' (ξ j) (ζ + s • w)
  have e1 : ξ j - (ζ + s • w) = (1 - s) • w := by
    rw [hw, sub_smul, one_smul]
    abel
  rw [e1, PLaplace.dot_smul, PLaplace.dot_sub_left] at h2
  rw [PLaplace.dot_sub_left] at h3
  have hX : 0 ≤ dot (B (ξ j)) w - dot (B (ζ + s • w)) w := by
    rcases eq_or_lt_of_le hs1 with hs1' | hs1'
    · have : ζ + s • w = ξ j := by
        rw [hs1', one_smul, hw]
        abel
      rw [this, sub_self]
    · by_contra hneg
      push Not at hneg
      have : (1 - s) * (dot (B (ξ j)) w - dot (B (ζ + s • w)) w) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) hneg
      linarith
  have hY : dot (B (ζ + s • w)) w - dot (B ζ) w ≤ dot (B (ξ j)) w - dot (B ζ) w := by linarith
  have h4 : c ≤ s * (dot (B (ξ j)) w - dot (B ζ) w) := by
    have h5 := mul_le_mul_of_nonneg_left hY hs0.le
    rw [mul_sub, mul_sub] at h5
    rw [mul_sub]
    linarith
  have hg : 0 < dot (B (ξ j)) w - dot (B ζ) w := by
    by_contra hg
    push Not at hg
    nlinarith
  have h5 : s * (dot (B (ξ j)) w - dot (B ζ) w) ≤ dot (B (ξ j)) w - dot (B ζ) w := by nlinarith
  linarith

/-- A sequence bounded in `L^q`, `1 < q < ∞`, is uniformly integrable in `L¹` (Hölder on small
sets). -/
theorem UT2_unifIntegrable_of_eLpNorm_le {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {q : ENNReal} (hq1 : 1 < q) (hqt : q ≠ ⊤) {f : ℕ → α → E}
    (hf : ∀ j, AEStronglyMeasurable (f j) μ) {C : ENNReal} (hC : C ≠ ⊤)
    (hbd : ∀ j, eLpNorm (f j) q μ ≤ C) : UnifIntegrable f 1 μ := by
  have hq1' : 1 < q.toReal := by
    have := ENNReal.toReal_strict_mono hqt hq1
    simpa using this
  have ha : 0 < 1 - 1 / q.toReal := by
    have : 1 / q.toReal < 1 := by
      rw [div_lt_one (by linarith)]
      exact hq1'
    linarith
  rw [unifIntegrable_iff]
  intro ε hε
  have hF : Tendsto (fun δ : ENNReal => C * δ ^ (1 - 1 / q.toReal)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun δ : ENNReal => δ ^ (1 - 1 / q.toReal)) (𝓝 0) (𝓝 0) := by
      have := (ENNReal.continuous_rpow_const (y := 1 - 1 / q.toReal)).tendsto 0
      rwa [ENNReal.zero_rpow_of_pos ha] at this
    have h2 := ENNReal.Tendsto.const_mul h1 (Or.inr hC)
    rw [mul_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  obtain ⟨δ, hδε, hδ⟩ := ((hF.eventually (gt_mem_nhds hε)).and self_mem_nhdsWithin).exists
  refine ⟨δ, hδ, fun i s hs => ?_⟩
  calc eLpNorm (f i) 1 (μ.restrict s)
      ≤ eLpNorm (f i) q (μ.restrict s) *
          (μ.restrict s) Set.univ ^ (1 / (1 : ENNReal).toReal - 1 / q.toReal) :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq1.le (hf i).restrict
    _ ≤ C * δ ^ (1 - 1 / q.toReal) := by
        rw [Measure.restrict_apply_univ, ENNReal.toReal_one, div_one]
        exact mul_le_mul' ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hbd i))
          (ENNReal.rpow_le_rpow hs ha.le)
    _ ≤ ε := hδε.le

/-! ### Gluing local supersolutions -/

/-- `L^q` membership on a set covered by finitely many measurable pieces on each of which the
function is in `L^q`. -/
theorem UT2_memLp_of_finite_cover {n : ℕ} {F : Type*} [NormedAddCommGroup F] {q : ENNReal}
    {κ : Type*} (t : Finset κ) (B : κ → Set (Fin n → ℝ)) (hBm : ∀ k ∈ t, MeasurableSet (B k))
    {f : (Fin n → ℝ) → F} (hf : ∀ k ∈ t, MemLp f q (volume.restrict (B k)))
    {V : Set (Fin n → ℝ)} (hV : V ⊆ ⋃ k ∈ t, B k) (hVm : MeasurableSet V) :
    MemLp f q (volume.restrict V) := by
  have hsum : MemLp (fun x => ∑ k ∈ t, ‖(B k).indicator f x‖) q volume :=
    memLp_finsetSum t fun k hk =>
      ((memLp_indicator_iff_restrict (hBm k hk).nullMeasurableSet).2 (hf k hk)).norm
  have hU : V ⊆ ⋃ k : t, B k := fun x hx => by
    obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.1 (hV hx)
    exact Set.mem_iUnion.2 ⟨⟨k, hk⟩, hxk⟩
  have hm : AEStronglyMeasurable f (volume.restrict (⋃ k : t, B k)) :=
    aestronglyMeasurable_iUnion_iff.2 fun k => (hf k k.property).aestronglyMeasurable
  refine (hsum.restrict V).mono' (hm.mono_measure (Measure.restrict_mono hU le_rfl)) ?_
  refine ae_restrict_of_forall_mem hVm fun x hx => ?_
  obtain ⟨k, hk, hxk⟩ := Set.mem_iUnion₂.1 (hV hx)
  calc ‖f x‖ = ‖(B k).indicator f x‖ := by rw [Set.indicator_of_mem hxk]
    _ ≤ ∑ k ∈ t, ‖(B k).indicator f x‖ :=
        Finset.single_le_sum (f := fun k => ‖(B k).indicator f x‖) (fun k _ => norm_nonneg _) hk

/-- `Lʳ_loc` membership is local: membership in `Lʳ_loc(U i)` for an open cover of `Q` gives
membership in `Lʳ_loc(Q)` (cover the compact closure by finitely many small balls). -/
theorem UT2_memLpLoc_of_cover {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    {Q : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} (hr : 1 ≤ r) {ι : Type*}
    (U : ι → TopologicalSpace.Opens (Fin n → ℝ))
    (hcov : (Q : Set (Fin n → ℝ)) ⊆ ⋃ i, (U i : Set (Fin n → ℝ))) {f : (Fin n → ℝ) → F}
    (hf : ∀ i, MemLpLoc (U i) r hr f) : MemLpLoc Q r hr f := by
  intro V hVc hVQ
  have hloc : ∀ x : closure (V : Set (Fin n → ℝ)), ∃ i, ∃ ε > 0,
      Metric.ball (x : Fin n → ℝ) ε ⊆ (U i : Set (Fin n → ℝ)) := by
    intro x
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov (hVQ x.property))
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (U i).isOpen x hi
    exact ⟨i, ε, hε, hball⟩
  choose j ε hε hball using hloc
  obtain ⟨t, ht⟩ := hVc.elim_finite_subcover
    (fun x : closure (V : Set (Fin n → ℝ)) => Metric.ball (x : Fin n → ℝ) (ε x / 2))
    (fun _ => Metric.isOpen_ball)
    (fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hε ⟨x, hx⟩))⟩)
  refine UT2_memLp_of_finite_cover t
    (fun x : closure (V : Set (Fin n → ℝ)) => Metric.ball (x : Fin n → ℝ) (ε x / 2))
    (fun _ _ => Metric.isOpen_ball.measurableSet) (fun x _ => ?_) (subset_closure.trans ht)
    V.isOpen.measurableSet
  have hcl : closure (Metric.ball (x : Fin n → ℝ) (ε x / 2)) ⊆ (U (j x) : Set (Fin n → ℝ)) :=
    Metric.closure_ball_subset_closedBall.trans
      ((Metric.closedBall_subset_ball (half_lt_self (hε x))).trans (hball x))
  have hcc : IsCompact (closure (Metric.ball (x : Fin n → ℝ) (ε x / 2))) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  exact hf (j x) ⟨Metric.ball (x : Fin n → ℝ) (ε x / 2), Metric.isOpen_ball⟩ hcc hcl

/-- The dot product is additive in its second argument over finite sums. -/
theorem UT2_dot_finset_sum {n : ℕ} {κ : Type*} (S : Finset κ) (a : Fin n → ℝ)
    (d : κ → Fin n → ℝ) : dot a (fun k => ∑ i ∈ S, d i k) = ∑ i ∈ S, dot a (d i) := by
  unfold dot
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- A smooth test with compact support in `⋃ U i` is a finite sum of the smooth tests
`χ i * φ`, with `0 ≤ χ i` smooth and `tsupport (χ i) ⊆ U i` (a smooth partition of unity on
`tsupport φ`). -/
theorem UT2_exists_split {n : ℕ} {ι : Type*} (U : ι → TopologicalSpace.Opens (Fin n → ℝ))
    {φ : (Fin n → ℝ) → ℝ} (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ ⋃ i, (U i : Set (Fin n → ℝ))) :
    ∃ (S : Finset ι) (χ : ι → (Fin n → ℝ) → ℝ), (∀ i, ContDiff ℝ ∞ (χ i)) ∧
      (∀ i x, 0 ≤ χ i x) ∧ (∀ i, tsupport (χ i) ⊆ (U i : Set (Fin n → ℝ))) ∧
      ∀ x, φ x = ∑ i ∈ S, χ i x * φ x := by
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (I := modelWithCornersSelf ℝ (Fin n → ℝ))
    (isClosed_tsupport φ) (fun i => (U i : Set (Fin n → ℝ))) (fun i => (U i).isOpen) hφU
  have hfin := f.locallyFinite.finite_nonempty_inter_compact hφc.isCompact
  refine ⟨hfin.toFinset, fun i => f i, fun i => (f i).contMDiff.contDiff,
    fun i x => f.nonneg i x, hf, fun x => ?_⟩
  by_cases hx : x ∈ tsupport φ
  · rw [← Finset.sum_mul]
    have h1 := f.sum_eq_one hx
    rw [finsum_eq_sum_of_support_subset (fun i => f i x) (s := hfin.toFinset) ?_] at h1
    · rw [h1, one_mul]
    · intro i hi
      rw [Set.Finite.coe_toFinset]
      exact ⟨x, hi, hx⟩
  · rw [image_eq_zero_of_notMem_tsupport hx]
    simp

/-- **Gluing supersolutions on a cover.** If `v` is a weak supersolution in each set of
a countable open cover of `Q` by subsets of `Q` (each with its own gradient), then `v` is a
weak supersolution in `Q`: the local gradients agree a.e. on overlaps (the closed Sobolev graph
theorem), so they glue to one
gradient, and a smooth partition of unity splits every test. -/
theorem UT2_isSupersolution_of_cover {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    (hp : 1 ≤ p) {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {v : (Fin n → ℝ) → ℝ}
    {ι : Type*} [Countable ι] (U : ι → TopologicalSpace.Opens (Fin n → ℝ))
    (G : ι → (Fin n → ℝ) → (Fin n → ℝ)) (hUQ : ∀ i, (U i : Set (Fin n → ℝ)) ⊆ Q)
    (hcov : (Q : Set (Fin n → ℝ)) ⊆ ⋃ i, (U i : Set (Fin n → ℝ)))
    (hsup : ∀ i, IsSupersolution (U i) p b v (G i)) :
    ∃ G' : (Fin n → ℝ) → (Fin n → ℝ), IsSupersolution Q p b v G' := by
  classical
  have hjet : ∀ i, MemSobolevLoc (U i) p hp v (G i) := fun i => by
    obtain ⟨_, h, _⟩ := hsup i
    exact h
  have htest : ∀ i, ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (U i : Set (Fin n → ℝ)) → (∀ x, 0 ≤ φ x) →
      Integrable (fun x => dot (b x (G i x)) (fun k => fderiv ℝ φ x (Pi.single k 1)))
          (volume.restrict (U i : Set (Fin n → ℝ))) ∧
        0 ≤ ∫ x in (U i : Set (Fin n → ℝ)),
          dot (b x (G i x)) (fun k => fderiv ℝ φ x (Pi.single k 1)) := fun i => by
    obtain ⟨_, _, h⟩ := hsup i
    exact h
  have hW : ∀ i, HasWeakGradient (U i) v (G i) := fun i => (hjet i).2.2
  have hGl : ∀ i, LocallyIntegrableOn (G i) (U i : Set (Fin n → ℝ)) volume := fun i =>
    PLaplace.locallyIntegrableOn_of_memLpLoc (hjet i).2.1
  -- the glued gradient
  let G' : (Fin n → ℝ) → (Fin n → ℝ) := fun x =>
    if h : ∃ i, x ∈ (U i : Set (Fin n → ℝ)) then G (Classical.choose h) x else 0
  have hG'U : ∀ i, G' =ᵐ[volume.restrict (U i : Set (Fin n → ℝ))] G i := by
    intro i
    have hall : ∀ᵐ x ∂(volume.restrict (U i : Set (Fin n → ℝ))),
        ∀ j, x ∈ (U j : Set (Fin n → ℝ)) → G j x = G i x := by
      rw [ae_all_iff]
      intro j
      have h : ∀ᵐ x ∂(volume.restrict
          ((U i ⊓ U j : TopologicalSpace.Opens (Fin n → ℝ)) : Set (Fin n → ℝ))),
          G i x = G j x := PLaplace.ae_eq_of_hasWeakGradient (hW i) (hW j) (hGl i) (hGl j)
      rw [ae_restrict_iff' (U i ⊓ U j).isOpen.measurableSet] at h
      rw [ae_restrict_iff' (U i).isOpen.measurableSet]
      filter_upwards [h] with x hx hxi hxj
      exact (hx ⟨hxi, hxj⟩).symm
    filter_upwards [hall, ae_restrict_mem (U i).isOpen.measurableSet] with x hx hxi
    have hex : ∃ j, x ∈ (U j : Set (Fin n → ℝ)) := ⟨i, hxi⟩
    change (if h : ∃ j, x ∈ (U j : Set (Fin n → ℝ)) then G (Classical.choose h) x else 0) = G i x
    rw [dite_eq_left hex]
    exact hx _ (Classical.choose_spec hex)
  have hG'loc : ∀ i, MemLpLoc (U i) p hp G' := fun i V hVc hVU => by
    have h : G' =ᵐ[volume.restrict (V : Set (Fin n → ℝ))] G i :=
      ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hVU) (hG'U i)
    exact ((hjet i).2.1 V hVc hVU).ae_eq h.symm
  have hvQ : MemLpLoc Q p hp v := UT2_memLpLoc_of_cover hp U hcov fun i => (hjet i).1
  have hGQ : MemLpLoc Q p hp G' := UT2_memLpLoc_of_cover hp U hcov hG'loc
  -- the derivative of a split test
  have hsplitD : ∀ (S : Finset ι) (χ : ι → (Fin n → ℝ) → ℝ) (φ : (Fin n → ℝ) → ℝ),
      (∀ i, ContDiff ℝ ∞ (χ i)) → ContDiff ℝ ∞ φ → (∀ x, φ x = ∑ i ∈ S, χ i x * φ x) →
      ∀ x k, fderiv ℝ φ x (Pi.single k 1) =
        ∑ i ∈ S, fderiv ℝ (fun y => χ i y * φ y) x (Pi.single k 1) := by
    intro S χ φ hχ hφ hsplit x k
    have hsum : φ = fun y => ∑ i ∈ S, χ i y * φ y := funext hsplit
    conv_lhs => rw [hsum]
    rw [fderiv_fun_sum fun i _ => ((hχ i).mul hφ).differentiable (by simp) x, sum_apply]
  refine ⟨G', hp, ⟨hvQ, hGQ, ?_⟩, ?_⟩
  · -- the weak gradient
    intro k φ hφ hφc hφQ
    obtain ⟨S, χ, hχ, -, hχU, hsplit⟩ := UT2_exists_split U hφc (hφQ.trans hcov)
    have hpiece : ∀ i,
        Integrable (fun x => v x * fderiv ℝ (fun y => χ i y * φ y) x (Pi.single k 1))
          (volume.restrict (Q : Set (Fin n → ℝ))) ∧
        Integrable (fun x => G' x k * (χ i x * φ x)) (volume.restrict (Q : Set (Fin n → ℝ))) ∧
        ∫ x in (Q : Set (Fin n → ℝ)), v x * fderiv ℝ (fun y => χ i y * φ y) x (Pi.single k 1) =
          -∫ x in (Q : Set (Fin n → ℝ)), G' x k * (χ i x * φ x) := by
      intro i
      have hsU : tsupport (fun y => χ i y * φ y) ⊆ (U i : Set (Fin n → ℝ)) :=
        tsupport_mul_subset_left.trans (hχU i)
      obtain ⟨h1, h2, h3⟩ := hW i k _ ((hχ i).mul hφ) hφc.mul_left hsU
      have e2 : (fun x => G i x k * (χ i x * φ x)) =ᵐ[volume.restrict (U i : Set (Fin n → ℝ))]
          fun x => G' x k * (χ i x * φ x) := (hG'U i).mono fun x hx => by simp only [hx]
      have z1 : ∀ x ∈ (Q : Set (Fin n → ℝ)) \ (U i : Set (Fin n → ℝ)),
          v x * fderiv ℝ (fun y => χ i y * φ y) x (Pi.single k 1) = 0 := fun x hx => by
        rw [PLaplace.fderiv_eq_zero_of_notMem hsU hx.2]
        simp
      have z2 : ∀ x ∈ (Q : Set (Fin n → ℝ)) \ (U i : Set (Fin n → ℝ)),
          G' x k * (χ i x * φ x) = 0 := fun x hx => by
        have : χ i x * φ x = 0 := image_eq_zero_of_notMem_tsupport
          (f := fun y => χ i y * φ y) fun h => hx.2 (hsU h)
        rw [this, mul_zero]
      refine ⟨IntegrableOn.of_forall_sdiff_eq_zero h1 Q.isOpen.measurableSet z1,
        IntegrableOn.of_forall_sdiff_eq_zero (h2.congr e2) Q.isOpen.measurableSet z2, ?_⟩
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Q.isOpen.measurableSet (hUQ i) z1,
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Q.isOpen.measurableSet (hUQ i) z2, h3,
        integral_congr_ae e2]
    have e1 : (fun x => v x * fderiv ℝ φ x (Pi.single k 1)) =
        fun x => ∑ i ∈ S, v x * fderiv ℝ (fun y => χ i y * φ y) x (Pi.single k 1) := by
      funext x
      rw [hsplitD S χ φ hχ hφ hsplit x k, Finset.mul_sum]
    have e2 : (fun x => G' x k * φ x) = fun x => ∑ i ∈ S, G' x k * (χ i x * φ x) := by
      funext x
      conv_lhs => rw [hsplit x]
      rw [Finset.mul_sum]
    rw [e1, e2]
    refine ⟨integrable_finsetSum S fun i _ => (hpiece i).1,
      integrable_finsetSum S fun i _ => (hpiece i).2.1, ?_⟩
    rw [integral_finsetSum S fun i _ => (hpiece i).1,
      integral_finsetSum S fun i _ => (hpiece i).2.1, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => (hpiece i).2.2
  · -- the weak sign
    intro φ hφ hφc hφQ hφ0
    obtain ⟨S, χ, hχ, hχ0, hχU, hsplit⟩ := UT2_exists_split U hφc (hφQ.trans hcov)
    have hpiece : ∀ i,
        Integrable (fun x => dot (b x (G' x))
          (fun k => fderiv ℝ (fun y => χ i y * φ y) x (Pi.single k 1)))
          (volume.restrict (Q : Set (Fin n → ℝ))) ∧
        0 ≤ ∫ x in (Q : Set (Fin n → ℝ)), dot (b x (G' x))
          (fun k => fderiv ℝ (fun y => χ i y * φ y) x (Pi.single k 1)) := by
      intro i
      have hsU : tsupport (fun y => χ i y * φ y) ⊆ (U i : Set (Fin n → ℝ)) :=
        tsupport_mul_subset_left.trans (hχU i)
      obtain ⟨h1, h2⟩ := htest i _ ((hχ i).mul hφ) hφc.mul_left hsU
        (fun x => mul_nonneg (hχ0 i x) (hφ0 x))
      have e : (fun x => dot (b x (G i x))
          (fun k => fderiv ℝ (fun y => χ i y * φ y) x (Pi.single k 1)))
          =ᵐ[volume.restrict (U i : Set (Fin n → ℝ))] fun x => dot (b x (G' x))
          (fun k => fderiv ℝ (fun y => χ i y * φ y) x (Pi.single k 1)) :=
        (hG'U i).mono fun x hx => by simp only [hx]
      have z : ∀ x ∈ (Q : Set (Fin n → ℝ)) \ (U i : Set (Fin n → ℝ)), dot (b x (G' x))
          (fun k => fderiv ℝ (fun y => χ i y * φ y) x (Pi.single k 1)) = 0 := fun x hx => by
        have h0 : (fun k => fderiv ℝ (fun y => χ i y * φ y) x (Pi.single k 1)) = 0 := by
          funext k
          rw [PLaplace.fderiv_eq_zero_of_notMem hsU hx.2]
          simp
        rw [h0, PLaplace.dot_zero]
      refine ⟨IntegrableOn.of_forall_sdiff_eq_zero (h1.congr e) Q.isOpen.measurableSet z, ?_⟩
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Q.isOpen.measurableSet (hUQ i) z,
        ← integral_congr_ae e]
      exact h2
    have e1 : (fun x => dot (b x (G' x)) (fun k => fderiv ℝ φ x (Pi.single k 1))) =
        fun x => ∑ i ∈ S, dot (b x (G' x))
          (fun k => fderiv ℝ (fun y => χ i y * φ y) x (Pi.single k 1)) := by
      funext x
      have h : (fun k => fderiv ℝ φ x (Pi.single k 1)) =
          fun k => ∑ i ∈ S, fderiv ℝ (fun y => χ i y * φ y) x (Pi.single k 1) :=
        funext fun k => hsplitD S χ φ hχ hφ hsplit x k
      rw [h, UT2_dot_finset_sum]
    rw [e1]
    refine ⟨integrable_finsetSum S fun i _ => (hpiece i).1, ?_⟩
    rw [integral_finsetSum S fun i _ => (hpiece i).1]
    exact Finset.sum_nonneg fun i _ => (hpiece i).2

/-- **The local supersolution criterion.** If every point of `Q` has an open neighbourhood in `Q`
on which `v`
is a weak supersolution (with some gradient), then `v` is a weak supersolution in `Q`
(Lindelöf: a countable subfamily covers `Q`; then `UT2_isSupersolution_of_cover`). -/
theorem UT2_isSupersolution_of_local {n : ℕ} {Q : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    (hp : 1 ≤ p) {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)} {v : (Fin n → ℝ) → ℝ}
    (hloc : ∀ x ∈ (Q : Set (Fin n → ℝ)), ∃ U : TopologicalSpace.Opens (Fin n → ℝ),
      x ∈ U ∧ (U : Set (Fin n → ℝ)) ⊆ Q ∧
        ∃ G : (Fin n → ℝ) → (Fin n → ℝ), IsSupersolution U p b v G) :
    ∃ G : (Fin n → ℝ) → (Fin n → ℝ), IsSupersolution Q p b v G := by
  have hloc' : ∀ x : (Q : Set (Fin n → ℝ)), ∃ U : TopologicalSpace.Opens (Fin n → ℝ),
      (x : Fin n → ℝ) ∈ U ∧ (U : Set (Fin n → ℝ)) ⊆ Q ∧
        ∃ G : (Fin n → ℝ) → (Fin n → ℝ), IsSupersolution U p b v G := fun x => hloc x x.property
  choose U hxU hUQ G hG using hloc'
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : (Q : Set (Fin n → ℝ)) => (U x : Set (Fin n → ℝ))) fun x => (U x).isOpen
  have : Countable T := hTc.to_subtype
  refine UT2_isSupersolution_of_cover hp (fun t : T => U t) (fun t : T => G t)
    (fun t => hUQ t) (fun x hx => ?_) fun t => hG t
  have h1 : x ∈ ⋃ y : (Q : Set (Fin n → ℝ)), (U y : Set (Fin n → ℝ)) :=
    Set.mem_iUnion.2 ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  rw [← hTU] at h1
  obtain ⟨y, hyT, hxy⟩ := Set.mem_iUnion₂.1 h1
  exact Set.mem_iUnion.2 ⟨⟨y, hyT⟩, hxy⟩

end PLaplace.Positive

end
