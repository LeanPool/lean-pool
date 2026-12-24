/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Prelim.EnergylemMeasure.LocalGluing

import LeanPool.SolaUnique.Paper.Prelim.EnergylemMeasure.Step1
import LeanPool.SolaUnique.Paper.Prelim.EnergylemMeasure.Step2
import LeanPool.SolaUnique.Paper.Intro.Ssol.ExtendPairing
import LeanPool.SolaUnique.Paper.Pure.Cover.SmoothPartition
import LeanPool.SolaUnique.Library.Capacity.Representative.Unique
import LeanPool.SolaUnique.Library.Common.EuclideanBalls
import LeanPool.SolaUnique.Library.Common.Sobolev.Convergence
import LeanPool.SolaUnique.Library.Common.Sobolev.DomainRestriction
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph
import LeanPool.SolaUnique.Library.Sobolev.Product.CompactSupport
import LeanPool.SolaUnique.Library.Sobolev.Product.Multiplier
import Mathlib.Topology.Compactness.Lindelof

/-! # Energylem Measure: Step3 -/

public section

open MeasureTheory Filter Set TopologicalSpace Topology
open scoped ContDiff ENNReal

namespace PLaplace.Paper.energylem_measure

private theorem euclidBall_lipschitz {n : ℕ} (z : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    IsLipschitzDomain (euclidBall z r : Set (Fin n → ℝ)) := by
  intro x hx
  have hc : closure (euclidBall z r : Set (Fin n → ℝ)) ⊆ {y | len (y - z) ≤ r} :=
    closure_minimal (fun _ hy => (show len (_ - z) < r from hy).le)
      (isClosed_le (continuous_len.comp (continuous_id.sub continuous_const)) continuous_const)
  have hxr : len (x - z) = r := by
    refine le_antisymm (hc (frontier_subset_closure hx)) (le_of_not_gt fun h => ?_)
    have hi : x ∈ interior (euclidBall z r : Set (Fin n → ℝ)) := by
      rw [(euclidBall z r).isOpen.interior_eq]
      exact h
    exact hx.2 hi
  let e := r⁻¹ • (z - x)
  have he : len e = 1 := by
    rw [show e = r⁻¹ • (z - x) from rfl, len_smul_of_nonneg (inv_nonneg.mpr hr.le),
      len_sub_comm z x, hxr, inv_mul_cancel₀ hr.ne']
  let a (y : Fin n → ℝ) := min (len y) (r / 2)
  let s (y : Fin n → ℝ) := Real.sqrt (r ^ 2 - a y ^ 2)
  have ha (y : Fin n → ℝ) : 0 ≤ a y ∧ a y ≤ r / 2 :=
    ⟨le_min (len_nonneg _) (by positivity), min_le_right _ _⟩
  have hsSq (y : Fin n → ℝ) : s y ^ 2 = r ^ 2 - a y ^ 2 :=
    Real.sq_sqrt (by nlinarith [ha y, mul_nonneg (ha y).1 (sub_nonneg.mpr (ha y).2)])
  have hs (y : Fin n → ℝ) : r / 2 ≤ s y := by
    have := Real.sqrt_nonneg (r ^ 2 - a y ^ 2)
    nlinarith [hsSq y, ha y, mul_nonneg (ha y).1 (sub_nonneg.mpr (ha y).2)]
  refine ⟨e, he, r / 2, r / 2, 1, by positivity, by positivity, zero_le_one,
    fun y => r - s y, ?_, ?_, ?_⟩
  · simp [s, a, len_zero, min_eq_left (show 0 ≤ r / 2 by positivity), Real.sqrt_sq hr.le]
  · intro y y' _ _
    have hlen : |len y - len y'| ≤ len (y - y') := by
      rw [abs_le]
      constructor
      · have ht := len_sub_le y' y 0
        rw [sub_zero, sub_zero, len_sub_comm y' y] at ht
        linarith
      · have ht := len_sub_le y y' 0
        rw [sub_zero, sub_zero] at ht
        linarith
    have haDiff : |a y - a y'| ≤ len (y - y') := by
      apply (abs_min_sub_min_le_max _ _ _ _).trans
      rw [sub_self, abs_zero, max_eq_left (abs_nonneg (len y - len y'))]
      exact hlen
    have hprod : |s y - s y'| * (s y + s y') = |a y - a y'| * (a y + a y') := by
      rw [← abs_of_nonneg (show 0 ≤ s y + s y' by linarith [hs y, hs y']),
        ← abs_of_nonneg (add_nonneg (ha y).1 (ha y').1), ← abs_mul, ← abs_mul]
      rw [show (s y - s y') * (s y + s y') = -((a y - a y') * (a y + a y')) by
        nlinarith only [hsSq y, hsSq y'], abs_neg]
    have hbound : |s y - s y'| * r ≤ len (y - y') * r :=
      calc
        _ ≤ |s y - s y'| * (s y + s y') :=
          mul_le_mul_of_nonneg_left (by linarith [hs y, hs y']) (abs_nonneg _)
        _ = _ := hprod
        _ ≤ _ := mul_le_mul haDiff (by linarith [(ha y).2, (ha y').2])
          (add_nonneg (ha y).1 (ha y').1) (len_nonneg _)
    rw [show r - s y - (r - s y') = -(s y - s y') by ring, abs_neg, one_mul]
    exact le_of_mul_le_mul_right hbound hr
  · intro y t hy hya ht
    have hxz : r • e = z - x := by simp [e, smul_smul, hr.ne']
    have hv : x + y + t • e - z = y + (t - r) • e := by
      rw [sub_smul, hxz]
      abel
    have hsq (v : Fin n → ℝ) : len v ^ 2 = dot v v :=
      Real.sq_sqrt (dot_self_nonneg v)
    have hsym (u v : Fin n → ℝ) : dot u v = dot v u := by simp only [dot, mul_comm]
    have hpyth : len (y + (t - r) • e) ^ 2 = len y ^ 2 + (t - r) ^ 2 := by
      generalize heq : e = v at hy he ⊢
      have hvv : dot v v = 1 := by rw [← hsq, he, one_pow]
      have hvy : dot v y = 0 := (hsym _ _).trans hy
      rw [hsq, dot_add_right, dot_smul, hsym (y + _) y, hsym (y + _) v]
      simp only [dot_add_right, dot_smul, hy, hvy, hvv, ← hsq]
      ring
    have hsY : s y ^ 2 = r ^ 2 - len y ^ 2 := by
      simpa [a, min_eq_left hya.le] using hsSq y
    have htR : 0 < r - t := by linarith [(abs_lt.mp ht).2]
    change len (x + y + t • e - z) < r ↔ r - s y < t
    rw [hv]
    constructor
    · intro h
      have h₁ : len (y + (t - r) • e) ^ 2 < r ^ 2 := by
        nlinarith [len_nonneg (y + (t - r) • e)]
      have h₂ : (r - t) ^ 2 < s y ^ 2 := by nlinarith only [h₁, hpyth, hsY]
      nlinarith [hs y]
    · intro h
      have h₁ : (r - t) ^ 2 < s y ^ 2 := by nlinarith [hs y]
      have h₂ : len (y + (t - r) • e) ^ 2 < r ^ 2 := by
        nlinarith only [h₁, hpyth, hsY]
      nlinarith [len_nonneg (y + (t - r) • e)]

private def openInclusion {n : ℕ} {B Q : Opens (Fin n → ℝ)}
    (hB : (B : Set (Fin n → ℝ)) ⊆ Q) (x : B) : Q := ⟨x.val, hB x.property⟩

private theorem range_openInclusion {n : ℕ} {B Q : Opens (Fin n → ℝ)}
    (hB : (B : Set (Fin n → ℝ)) ⊆ Q) :
    range (openInclusion hB) = Subtype.val ⁻¹' (B : Set (Fin n → ℝ)) := by
  ext x
  exact ⟨fun ⟨y, hy⟩ => hy ▸ y.property, fun hx => ⟨⟨x.val, hx⟩, Subtype.ext rfl⟩⟩

private theorem measurableEmbedding_openInclusion {n : ℕ} {B Q : Opens (Fin n → ℝ)}
    (hB : (B : Set (Fin n → ℝ)) ⊆ Q) : MeasurableEmbedding (openInclusion hB) := by
  refine ⟨fun x y h => Subtype.ext (congrArg (fun q : Q => q.val) h), ?_, fun E hE => ?_⟩
  · exact (measurable_subtype_coe : Measurable (fun x : B => x.val)).subtype_mk
  · have heq : openInclusion hB '' E = Subtype.val ⁻¹' (Subtype.val '' E : Set (Fin n → ℝ)) := by
      ext x
      exact ⟨fun ⟨y, hy, hx⟩ => ⟨y, hy, congrArg (fun q : Q => q.val) hx⟩,
        fun ⟨y, hy, hx⟩ => ⟨y, hy, Subtype.ext hx⟩⟩
    rw [heq]
    exact measurable_subtype_coe
      ((MeasurableEmbedding.subtype_coe B.isOpen.measurableSet).measurableSet_image' hE)

private theorem ball_comap_integrableOn {n : ℕ} {B Q : Opens (Fin n → ℝ)}
    (hB : (B : Set (Fin n → ℝ)) ⊆ Q) (ν : Measure Q) (g : (Fin n → ℝ) → ℝ) :
    IntegrableOn (fun x : Q => g x.val) (Subtype.val ⁻¹' (B : Set (Fin n → ℝ))) ν ↔
      Integrable (fun x : B => g x.val) (ν.comap (openInclusion hB)) := by
  rw [← range_openInclusion hB]
  exact (measurableEmbedding_openInclusion hB).integrableOn_range_iff_comap

private theorem ball_comap_integral {n : ℕ} {B Q : Opens (Fin n → ℝ)}
    (hB : (B : Set (Fin n → ℝ)) ⊆ Q) (ν : Measure Q) (g : (Fin n → ℝ) → ℝ) :
    (∫ x : B, g x.val ∂ν.comap (openInclusion hB)) =
      ∫ x : Q in (Subtype.val ⁻¹' (B : Set (Fin n → ℝ))), g x.val ∂ν := by
  have he := measurableEmbedding_openInclusion hB
  rw [← range_openInclusion hB, ← he.map_comap, he.integral_map]
  rfl

private theorem integrable_jordan_iff {X : Type*} [MeasurableSpace X] (μ : SignedMeasure X)
    (g : X → ℝ) : μ.Integrable g ↔
      Integrable g μ.toJordanDecomposition.posPart ∧ Integrable g
          μ.toJordanDecomposition.negPart := by
  rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation,
    SignedMeasure.totalVariation, integrable_add_measure]

private theorem integral_jordan {X : Type*} [MeasurableSpace X] (μ : SignedMeasure X)
    (g : X → ℝ) (hg : μ.Integrable g) :
    (∫ᵛ x, g x ∂<•μ) = (∫ x, g x ∂μ.toJordanDecomposition.posPart) -
      ∫ x, g x ∂μ.toJordanDecomposition.negPart := by
  obtain ⟨hp, hn⟩ := (integrable_jordan_iff μ g).1 hg
  conv_lhs => rw [← μ.toSignedMeasure_toJordanDecomposition, JordanDecomposition.toSignedMeasure]
  rw [VectorMeasure.integral_sub_vectorMeasure, VectorMeasure.integral_toSignedMeasure,
    VectorMeasure.integral_toSignedMeasure]
  · simpa only [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using hp
  · simpa only [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using hn

private theorem exists_ball_inside {n : ℕ} (Q : Opens (Fin n → ℝ)) (x : Q) :
    ∃ r > 0, {y | len (y - x.val) ≤ r} ⊆ (Q : Set (Fin n → ℝ)) := by
  obtain ⟨t, ht, htQ⟩ := exists_euclidBall_sub Q.isOpen x.property
  exact ⟨t / 2, by positivity, fun y hy => htQ (lt_of_le_of_lt (show len (y - x.val) ≤ t / 2
    from hy) (half_lt_self ht))⟩

private theorem ball_restriction {n : ℕ} (Q : Opens (Fin n → ℝ)) (m : Radon.LocalSigned Q)
    (z : Fin n → ℝ) (r : ℝ) {p : ℝ} [Fact (1 ≤ p)]
    (hcl : {y | len (y - z) ≤ r} ⊆ (Q : Set (Fin n → ℝ)))
    (bound : ∃ c : ℝ, ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (euclidBall z r : Set (Fin n → ℝ)) →
      ∃ w : SobolevSpace (euclidBall z r) p,
        w.value =ᵐ[volume.restrict (euclidBall z r : Set (Fin n → ℝ))] φ ∧
        Integrable (fun y : Q => φ y.val) m.pos ∧ Integrable (fun y : Q => φ y.val) m.neg ∧
        |(∫ y : Q, φ y.val ∂m.pos) - ∫ y : Q, φ y.val ∂m.neg| ≤ c * ‖w‖) :
    let B := euclidBall z r
    let hBQ : (B : Set (Fin n → ℝ)) ⊆ Q := fun y hx => hcl (show len (y - z) < r from hx).le
    ∃ μ : SignedMeasure ↥(B : Set (Fin n → ℝ)),
      IsEnergyMeasure Problem.dirichlet B (Metric.isBounded_ball.subset (euclidBall_subset_ball
          z r)) p μ ∧
      μ.toJordanDecomposition.posPart = m.pos.comap (openInclusion hBQ) ∧
      μ.toJordanDecomposition.negPart = m.neg.comap (openInclusion hBQ) := by
  dsimp only
  let B := euclidBall z r
  let hBQ : (B : Set (Fin n → ℝ)) ⊆ Q := fun y hx => hcl (show len (y - z) < r from hx).le
  let e := openInclusion hBQ
  have he := measurableEmbedding_openInclusion hBQ
  have hBound (ν : Measure Q) [IsLocallyFiniteMeasure ν] :
      IsFiniteMeasure (ν.comap e) := by
    refine ⟨?_⟩
    rw [he.comap_apply, image_univ, range_openInclusion hBQ]
    exact (measure_mono (preimage_mono (fun y hx => (show len (y - z) < r from hx).le))).trans_lt
      (isCompact_preimage Q z r hcl).measure_lt_top
  let : IsLocallyFiniteMeasure m.pos := m.pos_lf
  let : IsLocallyFiniteMeasure m.neg := m.neg_lf
  let : IsFiniteMeasure (m.pos.comap e) := hBound m.pos
  let : IsFiniteMeasure (m.neg.comap e) := hBound m.neg
  have hsing : m.pos.comap e ⟂ₘ m.neg.comap e := by
    obtain ⟨H, hH, hpH, hnH⟩ := m.singular
    refine ⟨e ⁻¹' H, he.measurable hH, ?_, ?_⟩
    · rw [he.comap_apply]
      exact measure_mono_null (image_preimage_subset _ _) hpH
    · rw [← preimage_compl, he.comap_apply]
      exact measure_mono_null (image_preimage_subset _ _) hnH
  let J : JordanDecomposition B := ⟨m.pos.comap e, m.neg.comap e, hsing⟩
  refine ⟨J.toSignedMeasure, ?_, by rw [JordanDecomposition.toJordanDecomposition_toSignedMeasure],
    by rw [JordanDecomposition.toJordanDecomposition_toSignedMeasure]⟩
  obtain ⟨c, hc⟩ := bound
  refine ⟨c, fun φ hφ => ?_⟩
  obtain ⟨w, hw, hIp, hIn, hnorm⟩ := hc φ hφ.1 hφ.2.1 hφ.2.2
  have hInt : J.toSignedMeasure.Integrable (fun x : B => φ x.val) := by
    rw [integrable_jordan_iff, JordanDecomposition.toJordanDecomposition_toSignedMeasure]
    exact ⟨(ball_comap_integrableOn hBQ _ _).1 hIp.integrableOn,
      (ball_comap_integrableOn hBQ _ _).1 hIn.integrableOn⟩
  refine ⟨w, hw, hInt, ?_⟩
  have hoff (x : Q) (hx : x ∉ (Subtype.val ⁻¹' (B : Set (Fin n → ℝ)) : Set Q)) :
      φ x.val = 0 := image_eq_zero_of_notMem_tsupport (fun hs => hx (hφ.2.2 hs))
  change |(∫ᵛ x : B, φ x.val ∂<•J.toSignedMeasure)| ≤ c * ‖w‖
  rw [integral_jordan _ _ hInt, JordanDecomposition.toJordanDecomposition_toSignedMeasure]
  change |(∫ x : B, φ x.val ∂m.pos.comap e) - ∫ x : B, φ x.val ∂m.neg.comap e| ≤ _
  rw [ball_comap_integral hBQ, ball_comap_integral hBQ,
    setIntegral_eq_integral_of_forall_compl_eq_zero hoff,
    setIntegral_eq_integral_of_forall_compl_eq_zero hoff]
  exact hnorm

private theorem diffuse_on_open {n : ℕ} (Q : Opens (Fin n → ℝ)) {p : ℝ} [Fact (1 ≤ p)]
    (ν : Measure Q)
    (hball : ∀ (z : Fin n → ℝ) (r : ℝ), 0 < r →
      {y | len (y - z) ≤ r} ⊆ (Q : Set (Fin n → ℝ)) →
      ∀ E : Set Q, MeasurableSet E → IsPolar p (Subtype.val '' E) →
        ν (E ∩ Subtype.val ⁻¹' (euclidBall z r : Set (Fin n → ℝ))) = 0) :
    ∀ E : Set Q, MeasurableSet E → IsPolar p (Subtype.val '' E) → ν E = 0 := by
  classical
  choose r hr hcl using exists_ball_inside Q
  let U (x : Q) : Set Q := Subtype.val ⁻¹' (euclidBall x.val (r x) : Set (Fin n → ℝ))
  have hU (x : Q) : IsOpen (U x) := (euclidBall x.val (r x)).isOpen.preimage continuous_subtype_val
  have hcover : (univ : Set Q) ⊆ ⋃ x, U x := fun x _ =>
    mem_iUnion.2 ⟨x, mem_euclidBall_self x.val (hr x)⟩
  obtain ⟨J, hJ, hcov⟩ := isLindelof_univ.elim_countable_subcover U hU hcover
  have := hJ.to_subtype
  intro E hE hEp
  refine measure_mono_null (t := ⋃ j : J, E ∩ U j.val) ?_ (measure_iUnion_null fun j =>
    hball j.val.val (r j.val) (hr j.val) (hcl j.val) E hE hEp)
  intro x hx
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov (mem_univ x))
  obtain ⟨hjJ, hxj⟩ := mem_iUnion.1 hj
  exact mem_iUnion.2 ⟨⟨j, hjJ⟩, hx, hxj⟩

private theorem smooth_memLp_top {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {ν : Measure (Fin n → ℝ)} {g : (Fin n → ℝ) → E}
    (hc : HasCompactSupport g) (hg : Continuous g) : MemLp g ⊤ ν := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hg
  exact memLp_top_of_bound hg.aestronglyMeasurable C (Eventually.of_forall hC)

private theorem smooth_gradient {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    Continuous (fun x => (fun j => fderiv ℝ g x (Pi.single j 1)) : (Fin n → ℝ) → (Fin n → ℝ)) ∧
      HasCompactSupport (fun x => (fun j => fderiv ℝ g x (Pi.single j 1)) : (Fin n → ℝ) → (Fin n
          → ℝ)) := by
  refine ⟨continuous_pi fun j => (hg.continuous_fderiv (by simp)).clm_apply continuous_const, ?_⟩
  let eval (D : (Fin n → ℝ) →L[ℝ] ℝ) (j : Fin n) := D (Pi.single j 1)
  exact (hc.fderiv (𝕜 := ℝ)).comp_left (g := eval) (by ext j; simp [eval])

private theorem cutoff_map {n : ℕ} {Q B : Opens (Fin n → ℝ)}
    (hBQ : (B : Set (Fin n → ℝ)) ⊆ Q) {p : ℝ} [Fact (1 ≤ p)]
    {η : (Fin n → ℝ) → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ (B : Set (Fin n → ℝ))) :
    ∃ M : SobolevSpace Q p →L[ℝ] zeroTraceSubspace B p,
      ∀ u, (M u : SobolevSpace B p).value =ᵐ[volume.restrict (B : Set (Fin n → ℝ))]
        fun x => η x * u.value x := by
  obtain ⟨R, hR⟩ := exists_sobolev_restrict hBQ p
  obtain ⟨hDc, hDs⟩ := smooth_gradient hη hηc
  obtain ⟨T, hT, _⟩ := exists_mul_w1infty (r := p) (smooth_memLp_top hηc hη.continuous)
    (smooth_memLp_top hDs hDc) (hasWeakGradient_of_contDiff (Ω := B) hη)
  have hVal (u : SobolevSpace Q p) : (T (R u)).value =ᵐ[volume.restrict (B : Set (Fin n → ℝ))]
      fun x => η x * u.value x := by
    filter_upwards [(hT (R u)).1, hR u] with x h₁ h₂
    rw [h₁, h₂]
  have hTrace (u : SobolevSpace Q p) : T (R u) ∈ zeroTraceSubspace B p := by
    apply mem_zeroTraceSubspace_of_isCompact (T (R u)) hηc hηs
    filter_upwards [hVal u] with x hx hxη
    rw [hx, image_eq_zero_of_notMem_tsupport hxη, zero_mul]
  exact ⟨(T.comp R).codRestrict _ hTrace, hVal⟩

private theorem finite_ball_cover {n : ℕ} (Q : Opens (Fin n → ℝ)) {K : Set (Fin n → ℝ)}
    (hK : IsCompact K) (hKQ : K ⊆ (Q : Set (Fin n → ℝ))) :
    ∃ (N : ℕ) (z : Fin N → (Fin n → ℝ)) (r : Fin N → ℝ),
      (∀ i, 0 < r i ∧ {y | len (y - z i) ≤ r i} ⊆ (Q : Set (Fin n → ℝ))) ∧
      K ⊆ ⋃ i, (euclidBall (z i) (r i) : Set (Fin n → ℝ)) := by
  classical
  choose r hr hcl using exists_ball_inside Q
  let U (x : Q) : Set (Fin n → ℝ) := euclidBall x.val (r x)
  have hU (x : Q) : IsOpen (U x) := (euclidBall x.val (r x)).isOpen
  have hcover : K ⊆ ⋃ x, U x := fun x hx =>
    mem_iUnion.2 ⟨⟨x, hKQ hx⟩, mem_euclidBall_self x (hr ⟨x, hKQ hx⟩)⟩
  obtain ⟨J, hJ⟩ := hK.elim_finite_subcover U hU hcover
  refine ⟨J.card, fun i => (J.equivFin.symm i).val.val,
    fun i => r (J.equivFin.symm i).val, fun i => ⟨hr _, hcl _⟩, ?_⟩
  intro x hx
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hJ hx)
  obtain ⟨hjJ, hxj⟩ := mem_iUnion.1 hj
  exact mem_iUnion.2 ⟨J.equivFin ⟨j, hjJ⟩, by simpa only [Equiv.symm_apply_apply] using hxj⟩

private theorem dirichlet_ball_action {n : ℕ} (Q : Opens (Fin n → ℝ)) (m : Radon.LocalSigned Q)
    (z : Fin n → ℝ) {r : ℝ} (hr : 0 < r) {p : ℝ} (hp : 2 < p) (hpn : p < n) :
    letI : Fact (1 ≤ p) := ⟨le_of_lt (one_lt_two.trans hp)⟩
    let B := euclidBall z r
    ∀ (hBQ : (B : Set (Fin n → ℝ)) ⊆ Q) (μ : SignedMeasure ↥(B : Set (Fin n → ℝ))),
      IsEnergyMeasure Problem.dirichlet B (Metric.isBounded_ball.subset (euclidBall_subset_ball
          z r)) p μ →
      μ.toJordanDecomposition.posPart = m.pos.comap (openInclusion hBQ) →
      μ.toJordanDecomposition.negPart = m.neg.comap (openInclusion hBQ) →
    ∃ L : zeroTraceSubspace B p →L[ℝ] ℝ,
      ∀ (v : zeroTraceSubspace B p) (g : (Fin n → ℝ) → ℝ),
        MemLp (v : SobolevSpace B p).value ⊤ (volume.restrict (B : Set (Fin n → ℝ))) →
        IsQuasiContinuousOn p (B : Set (Fin n → ℝ)) g →
        g =ᵐ[volume.restrict (B : Set (Fin n → ℝ))] (v : SobolevSpace B p).value →
        let D : Set Q := Subtype.val ⁻¹' (B : Set (Fin n → ℝ))
        IntegrableOn (fun x : Q => g x.val) D m.pos ∧ IntegrableOn (fun x : Q => g x.val) D m.neg ∧
        L v = (∫ x in D, g (x : Q).val ∂m.pos) - ∫ x in D, g (x : Q).val ∂m.neg := by
  let : Fact (1 ≤ p) := ⟨le_of_lt (one_lt_two.trans hp)⟩
  dsimp only
  intro hBQ μ hμ hpμ hnμ
  let B := euclidBall z r
  have hBb := Metric.isBounded_ball.subset (euclidBall_subset_ball z r)
  have hBc : IsConnected (B : Set (Fin n → ℝ)) :=
    ⟨⟨z, mem_euclidBall_self z hr⟩, isPreconnected_ball z hr⟩
  have hBL := euclidBall_lipschitz z hr
  obtain ⟨L, hL, _⟩ := ssol.extend_pairing Problem.dirichlet B hBb hBc hBL p hp hpn μ hμ
  refine ⟨L, fun v g hv hg hgv => ?_⟩
  have hrep : IsQuasiRepOn p Problem.dirichlet B hBb hBL (v : SobolevSpace B p) g := by
    refine ⟨hg, hgv, fun W F hW hF => ?_⟩
    have hFB : IsQuasiContinuousOn p (B : Set (Fin n → ℝ)) F := by
      intro ε hε
      obtain ⟨O, hO, hOc, hcont⟩ := hF.1 ε hε
      exact ⟨O, hO, hOc, hcont.mono (sdiff_subset_sdiff_left (subset_univ _))⟩
    exact Capacity.qe_eq_of_ae_eq (one_lt_two.trans hp) B hg hFB
      (hgv.trans (hW.symm.trans (ae_restrict_of_ae hF.2.symm)))
  obtain ⟨hi, hI⟩ := step2 Problem.dirichlet B hBb hBc hBL p hp hpn μ hμ L hL v hv g hrep
  change μ.Integrable (fun x : B => g x.val) at hi
  change L v = ∫ᵛ (x : B), g x.val ∂<•μ at hI
  obtain ⟨hiP, hiN⟩ := (integrable_jordan_iff _ _).1 hi
  rw [hpμ] at hiP
  rw [hnμ] at hiN
  refine ⟨(ball_comap_integrableOn hBQ _ _).2 hiP, (ball_comap_integrableOn hBQ _ _).2 hiN, ?_⟩
  refine hI.trans ((integral_jordan μ (fun x => g x.val) hi).trans ?_)
  rw [hpμ, hnμ]
  exact congrArg₂ (· - ·) (ball_comap_integral hBQ m.pos g) (ball_comap_integral hBQ m.neg g)

private theorem compact_action {n : ℕ} (Q : Opens (Fin n → ℝ)) (m : Radon.LocalSigned Q)
    (p : ℝ) (hp : 2 < p) (hpn : p < n) :
    letI : Fact (1 ≤ p) := ⟨le_of_lt (one_lt_two.trans hp)⟩
    (∀ E : Set Q, MeasurableSet E → IsPolar p (Subtype.val '' E) → m.pos E = 0 ∧ m.neg E = 0) →
    (∀ (z : Fin n → ℝ) (r : ℝ), 0 < r → {y | len (y - z) ≤ r} ⊆ (Q : Set (Fin n → ℝ)) →
      let B := euclidBall z r
      ∃ L : zeroTraceSubspace B p →L[ℝ] ℝ,
        ∀ (v : zeroTraceSubspace B p) (g : (Fin n → ℝ) → ℝ),
          MemLp (v : SobolevSpace B p).value ⊤ (volume.restrict (B : Set (Fin n → ℝ))) →
          IsQuasiContinuousOn p (B : Set (Fin n → ℝ)) g →
          g =ᵐ[volume.restrict (B : Set (Fin n → ℝ))] (v : SobolevSpace B p).value →
          let D : Set Q := Subtype.val ⁻¹' (B : Set (Fin n → ℝ))
          IntegrableOn (fun x : Q => g x.val) D m.pos ∧ IntegrableOn (fun x : Q => g x.val) D
              m.neg ∧
          L v = (∫ x in D, g (x : Q).val ∂m.pos) - ∫ x in D, g (x : Q).val ∂m.neg) →
    ∀ K : Set (Fin n → ℝ), IsCompact K → K ⊆ (Q : Set (Fin n → ℝ)) →
      ∃ A : SobolevSpace Q p →L[ℝ] ℝ,
        ∀ (u : SobolevSpace Q p),
          MemLp u.value ⊤ (volume.restrict (Q : Set (Fin n → ℝ))) →
          (∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), x ∉ K → u.value x = 0) →
        ∀ f : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) f →
          f =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] u.value →
          Integrable (fun x : Q => f x.val) m.pos ∧ Integrable (fun x : Q => f x.val) m.neg ∧
          A u = (∫ x : Q, f x.val ∂m.pos) - ∫ x : Q, f x.val ∂m.neg := by
  let : Fact (1 ≤ p) := ⟨le_of_lt (one_lt_two.trans hp)⟩
  intro hdiff hBall K hK hKQ
  obtain ⟨N, z, r, hB, hcover⟩ := finite_ball_cover Q hK hKQ
  let B (i : Fin N) := euclidBall (z i) (r i)
  have hBQ (i : Fin N) : (B i : Set (Fin n → ℝ)) ⊆ Q := fun x hx =>
    (hB i).2 (show len (x - z i) < r i from hx).le
  obtain ⟨η, hη, hηle, hηsum⟩ := lem_cover.smooth_partition K hK
    (fun i => (B i : Set (Fin n → ℝ))) (fun i => (B i).isOpen) hcover
  choose L hL using fun i => hBall (z i) (r i) (hB i).1 (hB i).2
  choose M hM using fun i => cutoff_map (p := p) (hBQ i) (hη i).1 (hη i).2.1 (hη i).2.2.1
  refine ⟨∑ i, (L i).comp (M i), fun u hu hSupp f hf hfu => ?_⟩
  have hloc := fun i => hL i (M i u) (fun x => η i x * f x)
  have hbound (i : Fin N) : MemLp (M i u : SobolevSpace (B i) p).value ⊤
      (volume.restrict (B i : Set (Fin n → ℝ))) := by
    have hηb := smooth_memLp_top (ν := volume.restrict (B i : Set (Fin n → ℝ)))
      (hη i).2.1 (hη i).1.continuous
    exact (hηb.mul (hu.mono_measure (Measure.restrict_mono (hBQ i) le_rfl))).ae_eq (hM i u).symm
  have hqc (i : Fin N) : IsQuasiContinuousOn p (B i : Set (Fin n → ℝ)) (fun x => η i x * f x) := by
    intro ε hε
    obtain ⟨O, hO, hOc, hcont⟩ := hf ε hε
    exact ⟨O, hO, hOc, (hη i).1.continuous.continuousOn.mul
      (hcont.mono (sdiff_subset_sdiff_left (hBQ i)))⟩
  have hrep (i : Fin N) : (fun x => η i x * f x) =ᵐ[volume.restrict (B i : Set (Fin n → ℝ))]
      (M i u : SobolevSpace (B i) p).value := by
    filter_upwards [hM i u, ae_mono (Measure.restrict_mono (hBQ i) le_rfl) hfu]
      with x h₁ h₂
    rw [h₁, h₂]
  obtain ⟨hiP, hiN, hI⟩ := local_gluing Q m p hp hpn hdiff u.value
    (fun x => WithLp.ofLp (u.grad x)) (memSobolev_of_sobolevSpace u) hu K hK hKQ hSupp f
    hf hfu z r hB hcover η hη hηle hηsum (fun i => L i (M i u))
    (fun i => hloc i (hbound i) (hqc i) (hrep i))
  refine ⟨hiP, hiN, ?_⟩
  simpa only [sum_apply, ContinuousLinearMap.comp_apply] using hI

private theorem smooth_sobolev_jet {n : ℕ} (Q : Opens (Fin n → ℝ)) {p : ℝ} (hp : 1 ≤ p)
    {g : (Fin n → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    MemSobolev Q p hp g (fun x j => fderiv ℝ g x (Pi.single j 1)) := by
  obtain ⟨Cg, hCg⟩ := hc.exists_bound_of_continuous hg.continuous
  obtain ⟨hDc, hDs⟩ := smooth_gradient hg hc
  obtain ⟨CD, hCD⟩ := hDs.exists_bound_of_continuous hDc
  exact ⟨hc.memLp_of_bound hg.continuous.aestronglyMeasurable Cg (Eventually.of_forall hCg),
    hDs.memLp_of_bound hDc.aestronglyMeasurable CD (Eventually.of_forall hCD),
    hasWeakGradient_of_contDiff hg⟩

private theorem sobolev_tendsto_of_jet_tendsto {n : ℕ} {Q : Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] {u : SobolevSpace Q p} {v : ℕ → SobolevSpace Q p}
    {w : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    {a : ℕ → (Fin n → ℝ) → ℝ} {F : ℕ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hw : u.value =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] w)
    (hG : (fun x => WithLp.ofLp (u.grad x)) =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] G)
    (ha : ∀ i, (v i).value =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] a i)
    (hF : ∀ i, (fun x => WithLp.ofLp ((v i).grad x)) =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] F i)
    (hlim : Tendsto (fun i => eLpNorm (fun x => a i x - w x) (ENNReal.ofReal p)
      (volume.restrict (Q : Set (Fin n → ℝ)))) atTop (𝓝 0))
    (hlimG : Tendsto (fun i => eLpNorm (fun x => F i x - G x) (ENNReal.ofReal p)
      (volume.restrict (Q : Set (Fin n → ℝ)))) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 u) := by
  apply tendsto_of_sobolev_components
  · rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine hlim.congr fun i => eLpNorm_congr_ae ?_
    filter_upwards [ha i, hw] with x h₁ h₂
    simp only [Pi.sub_apply, h₁, h₂]
  · rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    let T := (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap
    have hu : Tendsto (fun i => ENNReal.ofReal ‖T‖ * eLpNorm (fun x => F i x - G x)
        (ENNReal.ofReal p) (volume.restrict (Q : Set (Fin n → ℝ)))) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hlimG
        (Or.inr (ENNReal.ofReal_ne_top : ENNReal.ofReal ‖T‖ ≠ ⊤))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => zero_le)
      (fun i => eLpNorm_le_mul_eLpNorm_of_ae_le_mul
        ((Lp.aestronglyMeasurable (v i).grad).sub (Lp.aestronglyMeasurable u.grad)) ?_ _)
    filter_upwards [hF i, hG] with x h₁ h₂
    have he : (v i).grad x - u.grad x = T (F i x - G x) := by
      rw [← h₁, ← h₂, map_sub]
      rfl
    rw [Pi.sub_apply, he]
    exact T.le_opNorm _

/-- `energylem-measure#step3`. A locally finite signed Radon measure
with ballwise Dirichlet energy bounds vanishes on polar Borel sets. On bounded compactly
supported Sobolev tests its local pairing is the integral of each quasi continuous
representative, as witnessed by every smooth Sobolev approximation with a common compact support. -/
theorem step3 {n : ℕ} (p : ℝ) (hp : 2 < p) (hpn : p < n)
    (Q : Opens (Fin n → ℝ)) (m : Radon.LocalSigned Q) :
    letI : Fact (1 ≤ p) := ⟨le_of_lt (one_lt_two.trans hp)⟩
    (∀ (x : Fin n → ℝ) (r : ℝ), 0 < r → {y | len (y - x) ≤ r} ⊆ (Q : Set (Fin n → ℝ)) →
      ∃ c : ℝ, ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ (euclidBall x r : Set (Fin n → ℝ)) →
        ∃ w : SobolevSpace (euclidBall x r) p,
          w.value =ᵐ[volume.restrict (euclidBall x r : Set (Fin n → ℝ))] φ ∧
          Integrable (fun y : Q => φ y.val) m.pos ∧ Integrable (fun y : Q => φ y.val) m.neg ∧
          |(∫ y : Q, φ y.val ∂m.pos) - ∫ y : Q, φ y.val ∂m.neg| ≤ c * ‖w‖) →
    (∀ E : Set Q, MeasurableSet E → IsPolar p (Subtype.val '' E) → m.pos E = 0 ∧ m.neg E = 0) ∧
    ∀ (w : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ)),
      MemSobolev Q p (le_of_lt (one_lt_two.trans hp)) w G →
      MemLp w ⊤ (volume.restrict (Q : Set (Fin n → ℝ))) →
      (∃ K : Set (Fin n → ℝ), IsCompact K ∧ K ⊆ (Q : Set (Fin n → ℝ)) ∧
        ∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), x ∉ K → w x = 0) →
    ∀ f : (Fin n → ℝ) → ℝ, IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) f →
      f =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))] w →
      Integrable (fun y : Q => f y.val) m.pos ∧ Integrable (fun y : Q => f y.val) m.neg ∧
      ∀ φs : ℕ → (Fin n → ℝ) → ℝ,
        (∀ i, ContDiff ℝ ∞ (φs i) ∧ HasCompactSupport (φs i)) →
        (∃ K : Set (Fin n → ℝ), IsCompact K ∧ K ⊆ (Q : Set (Fin n → ℝ)) ∧
          ∀ i, tsupport (φs i) ⊆ K) →
        Tendsto (fun i => eLpNorm (fun x => φs i x - w x) (ENNReal.ofReal p)
          (volume.restrict (Q : Set (Fin n → ℝ)))) atTop (𝓝 0) →
        Tendsto (fun i => eLpNorm
          (fun x => (fun j => fderiv ℝ (φs i) x (Pi.single j 1)) - G x) (ENNReal.ofReal p)
          (volume.restrict (Q : Set (Fin n → ℝ)))) atTop (𝓝 0) →
        Tendsto (fun i => (∫ y : Q, φs i y.val ∂m.pos) - ∫ y : Q, φs i y.val ∂m.neg)
          atTop (𝓝 ((∫ y : Q, f y.val ∂m.pos) - ∫ y : Q, f y.val ∂m.neg)) := by
  let : Fact (1 ≤ p) := ⟨le_of_lt (one_lt_two.trans hp)⟩
  intro hEnergy
  choose μ hμ hPos hNeg using fun z r hr hcl =>
    ball_restriction Q m z r hcl (hEnergy z r hr hcl)
  have hNullBall (z : Fin n → ℝ) (r : ℝ) (hr : 0 < r)
      (hcl : {y | len (y - z) ≤ r} ⊆ (Q : Set (Fin n → ℝ)))
      (E : Set Q) (hE : MeasurableSet E) (hEp : IsPolar p (Subtype.val '' E)) :
      m.pos (E ∩ Subtype.val ⁻¹' (euclidBall z r : Set (Fin n → ℝ))) = 0 ∧
        m.neg (E ∩ Subtype.val ⁻¹' (euclidBall z r : Set (Fin n → ℝ))) = 0 := by
    let B := euclidBall z r
    have hBQ : (B : Set (Fin n → ℝ)) ⊆ Q := fun y hy => hcl (show len (y - z) < r from hy).le
    let e := openInclusion hBQ
    have he := measurableEmbedding_openInclusion hBQ
    have heE : IsPolar p (Subtype.val '' (e ⁻¹' E : Set B)) := by
      refine isPolar_mono ?_ hEp
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨e y, hy, rfl⟩
    have hBb := Metric.isBounded_ball.subset (euclidBall_subset_ball z r)
    have hBc : IsConnected (B : Set (Fin n → ℝ)) :=
      ⟨⟨z, mem_euclidBall_self z hr⟩, isPreconnected_ball z hr⟩
    obtain ⟨hp0, hn0, _⟩ := step1 Problem.dirichlet B hBb hBc (euclidBall_lipschitz z hr)
      p hp hpn (μ z r hr hcl) (hμ z r hr hcl) (e ⁻¹' E) (he.measurable hE) heE
    change (μ z r hr hcl).toJordanDecomposition.posPart (e ⁻¹' E) = 0 at hp0
    change (μ z r hr hcl).toJordanDecomposition.negPart (e ⁻¹' E) = 0 at hn0
    rw [hPos z r hr hcl, he.comap_preimage, range_openInclusion hBQ] at hp0
    rw [hNeg z r hr hcl, he.comap_preimage, range_openInclusion hBQ] at hn0
    exact ⟨hp0, hn0⟩
  have hdiff (E : Set Q) (hE : MeasurableSet E) (hEp : IsPolar p (Subtype.val '' E)) :
      m.pos E = 0 ∧ m.neg E = 0 :=
    ⟨diffuse_on_open Q m.pos (fun z r hr hcl E hE hp => (hNullBall z r hr hcl E hE hp).1) E hE hEp,
      diffuse_on_open Q m.neg (fun z r hr hcl E hE hp => (hNullBall z r hr hcl E hE hp).2) E hE hEp⟩
  have hAction := compact_action Q m p hp hpn hdiff (fun z r hr hcl =>
    dirichlet_ball_action Q m z hr hp hpn _ (μ z r hr hcl) (hμ z r hr hcl)
      (hPos z r hr hcl) (hNeg z r hr hcl))
  refine ⟨hdiff, fun w G hw hb ⟨K, hK, hKQ, hSupp⟩ f hf hfw => ?_⟩
  obtain ⟨u, hu, huG⟩ := exists_sobolev_of_memSobolev_fact hw
  have huB : MemLp u.value ⊤ (volume.restrict (Q : Set (Fin n → ℝ))) := hb.ae_eq hu.symm
  have hfu := hfw.trans hu.symm
  have huSupp : ∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), x ∉ K → u.value x = 0 := by
    filter_upwards [hu, hSupp] with x h₁ h₂ hx
    exact h₁.trans (h₂ hx)
  obtain ⟨_, hA⟩ := hAction K hK hKQ
  obtain ⟨hiP, hiN, _⟩ := hA u huB huSupp f hf hfu
  refine ⟨hiP, hiN, fun φs hφ ⟨K', hK', hK'Q, hφs⟩ hlim hlimG => ?_⟩
  obtain ⟨A, hA⟩ := hAction (K ∪ K') (hK.union hK') (union_subset hKQ hK'Q)
  obtain ⟨_, _, hAu⟩ := hA u huB (huSupp.mono fun _ hx h => hx (fun hxK => h (Or.inl hxK))) f hf hfu
  choose v hv hvG using fun i =>
    exists_sobolev_of_memSobolev_fact
      (smooth_sobolev_jet Q (le_of_lt (one_lt_two.trans hp)) (hφ i).1 (hφ i).2)
  have hAv (i : ℕ) : A (v i) = (∫ y : Q, φs i y.val ∂m.pos) - ∫ y : Q, φs i y.val ∂m.neg := by
    have hb' := (smooth_memLp_top (hφ i).2 (hφ i).1.continuous).ae_eq (hv i).symm
    have hs : ∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), x ∉ K ∪ K' → (v i).value x = 0 := by
      filter_upwards [hv i] with x hx hKx
      exact hx.trans (image_eq_zero_of_notMem_tsupport (fun h => hKx (Or.inr (hφs i h))))
    exact (hA (v i) hb' hs (φs i) (isQuasiContinuousOn_of_continuous (one_lt_two.trans hp)
      _ (hφ i).1.continuous) (hv i).symm).2.2
  have hV := sobolev_tendsto_of_jet_tendsto hu huG hv hvG hlim hlimG
  rw [← hAu]
  exact ((A.continuous.tendsto u).comp hV).congr hAv

end PLaplace.Paper.energylem_measure

end
