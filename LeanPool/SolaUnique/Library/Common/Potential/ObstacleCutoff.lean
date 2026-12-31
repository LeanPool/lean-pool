/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Classical.Vitali.Strong
public import LeanPool.SolaUnique.Library.Common.Potential.ObstacleComparison

/-!
# Testing obstacle solutions with truncations and cutoff perturbations
-/

public section

open MeasureTheory Filter Topology Metric PLaplace.Positive
open scoped ContDiff ENNReal NNReal

namespace PLaplace

/-- The line derivative of the obstacle cutoff agrees with the indicated derivative on the local
region. -/
theorem lineDeriv_cut {n : ℕ} {ψ : (Fin n → ℝ) → ℝ} {D : Set (Fin n → ℝ)} (hD : IsOpen D)
    {k : ℝ} (hψk : ∀ x ∈ D, ψ x < k) {x : Fin n → ℝ} (hx : x ∈ D) (v : Fin n → ℝ) :
    lineDeriv ℝ (fun y => max (k - ψ y) 0) x v = -lineDeriv ℝ ψ x v := by
  have heq : (fun y => max (k - ψ y) 0) =ᶠ[𝓝 x] fun y => k - ψ y := by
    filter_upwards [hD.mem_nhds hx] with y hy
    exact max_eq_left (by linarith [hψk y hy])
  rw [heq.lineDeriv_eq]
  unfold lineDeriv
  exact deriv_const_sub (f := fun t : ℝ => ψ (x + t • v)) k

/-- The flux of the cutoff product controls the term with derivative on the test function alone. -/
theorem cut_pointwise {n : ℕ} {a Dw F0 Dg Dθ Dφ DP : Fin n → ℝ} {φx θx u δ : ℝ}
    (hδ : 0 < δ) (hφ0 : 0 ≤ φx) (hP : DP = φx • Dθ + θx • Dφ)
    (hθ : Dθ = (if 0 < u then Dw - Dg else 0) - (if δ < u then Dw - Dg else 0))
    (hcut : φx ≠ 0 → Dg = -F0) (hcoer : 0 ≤ dot a (F0 + Dw)) :
    0 ≤ dot a DP - dot a (θx • Dφ) := by
  rw [hP, PLaplace.dot_add_smul, PLaplace.dot_smul]
  have e : φx * dot a Dθ + θx * dot a Dφ - θx * dot a Dφ = φx * dot a Dθ := by ring
  rw [e]
  by_cases hφx : φx = 0
  · rw [hφx, zero_mul]
  have hG : Dw - Dg = F0 + Dw := by
    rw [hcut hφx]
    abel
  rw [hθ, hG]
  split_ifs with h1 h2 h2
  · rw [sub_self, PLaplace.dot_zero, mul_zero]
  · rw [sub_zero]
    exact mul_nonneg hφ0 hcoer
  · linarith
  · rw [sub_zero, PLaplace.dot_zero, mul_zero]

/-- An almost-everywhere bound by a nonpositive-integral flux gives a nonpositive integral for the
smaller flux. -/
theorem cut_core {n : ℕ} {μ : Measure (Fin n → ℝ)} {bH DP A : (Fin n → ℝ) → (Fin n → ℝ)}
    (hT : ∫ x, dot (bH x) (DP x) ∂μ ≤ 0) (iT : Integrable (fun x => dot (bH x) (DP x)) μ)
    (i2 : Integrable (fun x => dot (bH x) (A x)) μ)
    (hpos : ∀ᵐ x ∂μ, 0 ≤ dot (bH x) (DP x) - dot (bH x) (A x)) :
    ∫ x, dot (bH x) (A x) ∂μ ≤ 0 := by
  have h := integral_nonneg_of_ae (μ := μ) hpos
  rw [integral_sub iT i2] at h
  linarith

/-- The variation used to test a truncated obstacle solution has zero trace and is admissible. -/
theorem obstacle_cut_setup {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (hp1 : 1 < p) [IsFiniteMeasure (volume.restrict (B : Set (Fin n → ℝ)))]
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {ψ : (Fin n → ℝ) → ℝ} {K : NNReal} (hψ : LipschitzWith K ψ) {k : ℝ}
    {w : zeroTraceSubspace B p}
    (hw0 : 0 ≤ᵐ[volume.restrict (B : Set (Fin n → ℝ))] ⇑(w : SobolevSpace B p).value)
    (hvi : ∀ z : zeroTraceSubspace B p,
      0 ≤ᵐ[volume.restrict (B : Set (Fin n → ℝ))] ⇑(z : SobolevSpace B p).value →
      0 ≤ ∫ x in (B : Set (Fin n → ℝ)), dot (b x ((fun i => lineDeriv ℝ ψ x (Pi.single i 1)) +
          (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
        ((EuclideanSpace.equiv (Fin n) ℝ) ((z : SobolevSpace B p).grad x) -
          (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ P : zeroTraceSubspace B p,
      ⇑(θ : SobolevSpace B p).value =ᵐ[volume.restrict (B : Set (Fin n → ℝ))]
        (fun x => max ((w : SobolevSpace B p).value x - max (k - ψ x) 0 - 0) 0 -
          max ((w : SobolevSpace B p).value x - max (k - ψ x) 0 - δ) 0) ∧
      (fun x => (EuclideanSpace.equiv (Fin n) ℝ) ((θ : SobolevSpace B p).grad x))
        =ᵐ[volume.restrict (B : Set (Fin n → ℝ))]
        (fun x => (if 0 < (w : SobolevSpace B p).value x - max (k - ψ x) 0 then
            (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x) -
              (fun i => lineDeriv ℝ (fun y => max (k - ψ y) 0) x (Pi.single i 1)) else 0) -
          (if δ < (w : SobolevSpace B p).value x - max (k - ψ x) 0 then
            (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x) -
              (fun i => lineDeriv ℝ (fun y => max (k - ψ y) 0) x (Pi.single i 1)) else 0)) ∧
      (fun x => (EuclideanSpace.equiv (Fin n) ℝ) ((P : SobolevSpace B p).grad x))
        =ᵐ[volume.restrict (B : Set (Fin n → ℝ))]
        (fun x => φ x • (EuclideanSpace.equiv (Fin n) ℝ) ((θ : SobolevSpace B p).grad x) +
          (θ : SobolevSpace B p).value x • fun i => fderiv ℝ φ x (Pi.single i 1)) ∧
      ∫ x in (B : Set (Fin n → ℝ)), dot (b x ((fun i => lineDeriv ℝ ψ x (Pi.single i 1)) +
          (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
        ((EuclideanSpace.equiv (Fin n) ℝ) ((P : SobolevSpace B p).grad x)) ≤ 0 := by
  have hgL : LipschitzWith K (fun x => max (k - ψ x) 0) := LipschitzWith.of_dist_le_mul
    fun a c => by
      rw [Real.dist_eq]
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      rw [show k - ψ a - (k - ψ c) = ψ c - ψ a by ring, ← Real.dist_eq, dist_comm]
      exact hψ.dist_le_mul a c
  have hg0 : ∀ x, 0 ≤ max (k - ψ x) 0 := fun x => le_max_right _ _
  obtain ⟨θ, hθv, hθg⟩ := PLaplace.exists_cut_zeroTrace hp1 hgL hg0 w hδ
  obtain ⟨P, hPv, hPg⟩ := PLaplace.exists_mul_zeroTrace hφ hφc θ
  obtain ⟨Cφ, hCφ⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  have hCφ0 : 0 ≤ Cφ := (norm_nonneg _).trans (hCφ 0)
  set t : ℝ := 1 / (Cφ + 1) with htdef
  have ht0 : 0 < t := by positivity
  have htφ : ∀ x, t * φ x ≤ 1 := fun x => by
    have h1 : φ x ≤ Cφ := (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ hCφ x)
    rw [htdef, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    linarith
  have hPw : ∀ᵐ x ∂(volume.restrict (B : Set (Fin n → ℝ))),
      t * (P : SobolevSpace B p).value x ≤ (w : SobolevSpace B p).value x := by
    filter_upwards [hPv, hθv, hw0] with x h2 h3 h4
    simp only [Pi.zero_apply] at h4
    rw [h2, h3]
    set a := (w : SobolevSpace B p).value x - max (k - ψ x) 0 with ha
    have hm : max (a - δ) 0 ≤ max (a - 0) 0 := max_le_max (by linarith) le_rfl
    have hm2 : max (a - 0) 0 ≤ (w : SobolevSpace B p).value x :=
      max_le (by linarith [hg0 x]) h4
    have hm3 := le_max_right (a - δ) 0
    have h5 := mul_le_mul_of_nonneg_right (htφ x) (sub_nonneg.2 hm)
    have e : t * (φ x * (max (a - 0) 0 - max (a - δ) 0)) =
        t * φ x * (max (a - 0) 0 - max (a - δ) 0) := by ring
    rw [e]
    linarith
  exact ⟨θ, P, hθv, hθg, hPg, PLaplace.obstacle_test_le hvi ht0 hPw⟩

/-- The zero-extended truncation realizes the stated local Sobolev jet. -/
theorem cut_jet {n : ℕ} {B D : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (hp1 : 1 < p) [IsFiniteMeasure (volume.restrict (B : Set (Fin n → ℝ)))]
    {ψ : (Fin n → ℝ) → ℝ} {K : NNReal} (hψ : LipschitzWith K ψ)
    (w : zeroTraceSubspace B p) {k : ℝ} (hψk : ∀ x ∈ (D : Set (Fin n → ℝ)), ψ x < k) :
    MemSobolevLoc D p Fact.out
      ((B : Set (Fin n → ℝ)).indicator
        fun x => max ((w : SobolevSpace B p).value x - max (k - ψ x) 0) 0)
      ((B : Set (Fin n → ℝ)).indicator fun x =>
        if 0 < (w : SobolevSpace B p).value x - max (k - ψ x) 0 then
          (fun i => lineDeriv ℝ ψ x (Pi.single i 1)) +
            (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x) else 0) := by
  have hBm : MeasurableSet (B : Set (Fin n → ℝ)) := B.isOpen.measurableSet
  have hDm : MeasurableSet (D : Set (Fin n → ℝ)) := D.isOpen.measurableSet
  have hgL : LipschitzWith K (fun x => max (k - ψ x) 0) := LipschitzWith.of_dist_le_mul
    fun a c => by
      rw [Real.dist_eq]
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      rw [show k - ψ a - (k - ψ c) = ψ c - ψ a by ring, ← Real.dist_eq, dist_comm]
      exact hψ.dist_le_mul a c
  obtain ⟨z1, hzv, hzg⟩ := PLaplace.exists_posPart_grad hp1 hgL (fun x => le_max_right _ _) w
  obtain ⟨Z, hZ⟩ := exists_zeroExtension B p
  obtain ⟨hZv, hZg⟩ := hZ z1
  set v : (Fin n → ℝ) → ℝ := (B : Set (Fin n → ℝ)).indicator
    fun x => max ((w : SobolevSpace B p).value x - max (k - ψ x) 0) 0 with hvdef
  set V : (Fin n → ℝ) → (Fin n → ℝ) := (B : Set (Fin n → ℝ)).indicator fun x =>
    if 0 < (w : SobolevSpace B p).value x - max (k - ψ x) 0 then
      (fun i => lineDeriv ℝ ψ x (Pi.single i 1)) +
        (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x) else 0 with hVdef
  have hv_ae : ⇑(Z z1).value =ᵐ[volume] v := by
    filter_upwards [hZv, (ae_restrict_iff' hBm).1 hzv] with x h1 h2
    rw [h1, hvdef]
    by_cases hx : x ∈ (B : Set (Fin n → ℝ))
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, h2 hx, sub_zero]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
  have hV_ae : ∀ᵐ x ∂(volume.restrict (D : Set (Fin n → ℝ))), ∀ i,
      (Z z1).grad x i = V x i := by
    filter_upwards [ae_restrict_of_ae hZg, ae_restrict_of_ae ((ae_restrict_iff' hBm).1 hzg),
      ae_restrict_mem hDm] with x h1 h2 hxD i
    rw [h1, hVdef]
    by_cases hx : x ∈ (B : Set (Fin n → ℝ))
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      have h3 := congrFun (h2 hx) i
      refine h3.trans ?_
      have hDg : (fun i => lineDeriv ℝ (fun y => max (k - ψ y) 0) x (Pi.single i 1)) =
          -fun i => lineDeriv ℝ ψ x (Pi.single i 1) := by
        funext j
        rw [Pi.neg_apply]
        exact lineDeriv_cut D.isOpen hψk hxD _
      rw [hDg]
      split_ifs
      · simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply]
        ring
      · rfl
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
      rfl
  have hμ : volume.restrict (((⊤ : TopologicalSpace.Opens (Fin n → ℝ))) : Set (Fin n → ℝ)) =
      volume := by
    rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
  have hZvL : MemLp v (ENNReal.ofReal p) volume :=
    ((Lp.memLp (Z z1).value).mono_measure hμ.symm.le).ae_eq hv_ae
  have hZgL : MemLp (fun x => (EuclideanSpace.equiv (Fin n) ℝ) ((Z z1).grad x)) (ENNReal.ofReal p)
      volume := (PLaplace.memLp_gradField (Z z1)).mono_measure hμ.symm.le
  have hVL : MemLp V (ENNReal.ofReal p) (volume.restrict (D : Set (Fin n → ℝ))) := by
    refine (hZgL.restrict _).ae_eq ?_
    filter_upwards [hV_ae] with x hx
    funext i
    exact hx i
  have hwg : HasWeakGradient D v V := by
    have h0 : HasWeakGradient ⊤ (⇑(Z z1).value) (fun x i => (Z z1).grad x i) := (Z z1).property
    have h1 := PLaplace.hasWeakGradient_mono h0 (U := D) (fun x _ => by simp)
    exact PLaplace.hasWeakGradient_congr_ae_coord h1 (ae_restrict_of_ae hv_ae) hV_ae
  exact ⟨fun V' _ _ => hZvL.restrict _, fun V' _ hV'D => hVL.mono_measure
    (Measure.restrict_mono (subset_closure.trans hV'D) le_rfl), hwg⟩

/-- The obstacle inequality yields the flux estimate for the truncated variation. -/
theorem obstacle_cut_ineq {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (hp2 : 2 ≤ p) [IsFiniteMeasure (volume.restrict (B : Set (Fin n → ℝ)))]
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 ≤ Λ) {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb : StructureOn B p ν Λ b) {ψ : (Fin n → ℝ) → ℝ} {K : NNReal} (hψ : LipschitzWith K ψ)
    {w θ P : zeroTraceSubspace B p}
    {D : Set (Fin n → ℝ)} (hD : IsOpen D) {k : ℝ} (hψk : ∀ x ∈ D, ψ x < k)
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφD : tsupport φ ⊆ D) (hφ0 : ∀ x, 0 ≤ φ x) {δ : ℝ} (hδ : 0 < δ)
    (hθg : (fun x => (EuclideanSpace.equiv (Fin n) ℝ) ((θ : SobolevSpace B p).grad x))
        =ᵐ[volume.restrict (B : Set (Fin n → ℝ))]
        (fun x => (if 0 < (w : SobolevSpace B p).value x - max (k - ψ x) 0 then
            (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x) -
              (fun i => lineDeriv ℝ (fun y => max (k - ψ y) 0) x (Pi.single i 1)) else 0) -
          (if δ < (w : SobolevSpace B p).value x - max (k - ψ x) 0 then
            (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x) -
              (fun i => lineDeriv ℝ (fun y => max (k - ψ y) 0) x (Pi.single i 1)) else 0)))
    (hPg : (fun x => (EuclideanSpace.equiv (Fin n) ℝ) ((P : SobolevSpace B p).grad x))
        =ᵐ[volume.restrict (B : Set (Fin n → ℝ))]
        (fun x => φ x • (EuclideanSpace.equiv (Fin n) ℝ) ((θ : SobolevSpace B p).grad x) +
          (θ : SobolevSpace B p).value x • fun i => fderiv ℝ φ x (Pi.single i 1)))
    (hT : ∫ x in (B : Set (Fin n → ℝ)), dot (b x ((fun i => lineDeriv ℝ ψ x (Pi.single i 1)) +
        (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
      ((EuclideanSpace.equiv (Fin n) ℝ) ((P : SobolevSpace B p).grad x)) ≤ 0) :
    ∫ x in (B : Set (Fin n → ℝ)),
      dot (b x ((fun i => lineDeriv ℝ ψ x (Pi.single i 1)) +
        (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
      ((θ : SobolevSpace B p).value x • fun i => fderiv ℝ φ x (Pi.single i 1)) ≤ 0 := by
  have hp1 : 1 < p := by linarith
  have : ENNReal.HolderTriple (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) 1 :=
    (Real.HolderConjugate.conjExponent hp1).symm.ennrealOfReal
  have hbHm := PLaplace.memLp_shiftFlux hp1 hΛ hb (PLaplace.memLp_lipschitzGrad hψ _)
    (w : SobolevSpace B p)
  have hDφc : Continuous fun x (i : Fin n) => fderiv ℝ φ x (Pi.single i 1) :=
    continuous_pi fun i => (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDφs : HasCompactSupport fun x (i : Fin n) => fderiv ℝ φ x (Pi.single i 1) := by
    refine HasCompactSupport.intro hφc fun x hx => ?_
    funext i
    rw [PLaplace.fderiv_eq_zero_of_notMem subset_rfl hx]
    simp
  obtain ⟨CD, hCD⟩ := hDφc.bounded_above_of_compact_support hDφs
  have hA2 : MemLp (fun x => (θ : SobolevSpace B p).value x •
      fun i => fderiv ℝ φ x (Pi.single i 1)) (ENNReal.ofReal p)
      (volume.restrict (B : Set (Fin n → ℝ))) :=
    ((Lp.memLp (θ : SobolevSpace B p).value).norm.const_mul CD).mono'
      ((Lp.aestronglyMeasurable (θ : SobolevSpace B p).value).smul hDφc.aestronglyMeasurable)
      (ae_of_all _ fun x => by
        rw [norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hCD x) (norm_nonneg _))
  refine cut_core hT (PLaplace.integrable_dot hbHm (PLaplace.memLp_gradField _))
    (PLaplace.integrable_dot hbHm hA2) ?_
  obtain ⟨-, -, hbs⟩ := id hb
  filter_upwards [hPg, hθg, hbs] with x hP hθx hx
  refine cut_pointwise (F0 := fun i => lineDeriv ℝ ψ x (Pi.single i 1)) hδ (hφ0 x) hP hθx
    (fun hφx => ?_) ((mul_nonneg hν.le (Real.rpow_nonneg (PLaplace.len_nonneg _) _)).trans (hx _).1)
  funext i
  rw [Pi.neg_apply]
  exact lineDeriv_cut hD hψk (hφD (subset_tsupport _ hφx)) _

/-- The localized truncation of an obstacle solution satisfies the extended weak testing inequality.
-/
theorem obstacle_cut {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (hp2 : 2 ≤ p) [IsFiniteMeasure (volume.restrict (B : Set (Fin n → ℝ)))]
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 ≤ Λ) {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb : StructureOn B p ν Λ b) {ψ : (Fin n → ℝ) → ℝ} {K : NNReal} (hψ : LipschitzWith K ψ)
    {w : zeroTraceSubspace B p}
    (hw0 : 0 ≤ᵐ[volume.restrict (B : Set (Fin n → ℝ))] ⇑(w : SobolevSpace B p).value)
    (hvi : ∀ z : zeroTraceSubspace B p,
      0 ≤ᵐ[volume.restrict (B : Set (Fin n → ℝ))] ⇑(z : SobolevSpace B p).value →
      0 ≤ ∫ x in (B : Set (Fin n → ℝ)), dot (b x ((fun i => lineDeriv ℝ ψ x (Pi.single i 1)) +
          (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
        ((EuclideanSpace.equiv (Fin n) ℝ) ((z : SobolevSpace B p).grad x) -
          (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
    {D : Set (Fin n → ℝ)} (hD : IsOpen D) {k : ℝ} (hψk : ∀ x ∈ D, ψ x < k)
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφD : tsupport φ ⊆ D) (hφ0 : ∀ x, 0 ≤ φ x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ : zeroTraceSubspace B p,
      ⇑(θ : SobolevSpace B p).value =ᵐ[volume.restrict (B : Set (Fin n → ℝ))]
        (fun x => max ((w : SobolevSpace B p).value x - max (k - ψ x) 0 - 0) 0 -
          max ((w : SobolevSpace B p).value x - max (k - ψ x) 0 - δ) 0) ∧
      ∫ x in (B : Set (Fin n → ℝ)),
        dot (b x ((fun i => lineDeriv ℝ ψ x (Pi.single i 1)) +
          (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
        ((θ : SobolevSpace B p).value x • fun i => fderiv ℝ φ x (Pi.single i 1)) ≤ 0 := by
  obtain ⟨θ, P, hθv, hθg, hPg, hT⟩ :=
    obstacle_cut_setup (by linarith) hψ hw0 hvi hφ hφc hδ (k := k)
  exact ⟨θ, hθv, obstacle_cut_ineq hp2 hν hΛ hb hψ hD hψk hφ hφc hφD hφ0 hδ hθg hPg hT⟩

/-- On a region where the obstacle lies below the truncation level, the truncated solution has the
subsolution sign. -/
theorem obstacle_sub_ineq {n : ℕ} {B : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (hp2 : 2 ≤ p) [IsFiniteMeasure (volume.restrict (B : Set (Fin n → ℝ)))]
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 ≤ Λ) {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb : StructureOn B p ν Λ b) {ψ : (Fin n → ℝ) → ℝ} {K : NNReal} (hψ : LipschitzWith K ψ)
    {w : zeroTraceSubspace B p}
    (hw0 : 0 ≤ᵐ[volume.restrict (B : Set (Fin n → ℝ))] ⇑(w : SobolevSpace B p).value)
    (hvi : ∀ z : zeroTraceSubspace B p,
      0 ≤ᵐ[volume.restrict (B : Set (Fin n → ℝ))] ⇑(z : SobolevSpace B p).value →
      0 ≤ ∫ x in (B : Set (Fin n → ℝ)), dot (b x ((fun i => lineDeriv ℝ ψ x (Pi.single i 1)) +
          (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
        ((EuclideanSpace.equiv (Fin n) ℝ) ((z : SobolevSpace B p).grad x) -
          (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
    {D : Set (Fin n → ℝ)} (hD : IsOpen D) {k : ℝ} (hψk : ∀ x ∈ D, ψ x < k)
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφD : tsupport φ ⊆ D) (hφ0 : ∀ x, 0 ≤ φ x) :
    ∫ x in (B : Set (Fin n → ℝ)),
      (if 0 < (w : SobolevSpace B p).value x - max (k - ψ x) 0 then (1 : ℝ) else 0) *
        dot (b x ((fun i => lineDeriv ℝ ψ x (Pi.single i 1)) +
          (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
        (fun i => fderiv ℝ φ x (Pi.single i 1)) ≤ 0 := by
  have hp1 : 1 < p := by linarith
  have : ENNReal.HolderTriple (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) 1 :=
    (Real.HolderConjugate.conjExponent hp1).symm.ennrealOfReal
  set dd : (Fin n → ℝ) → ℝ := fun x => dot (b x ((fun i => lineDeriv ℝ ψ x (Pi.single i 1)) +
    (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
    (fun i => fderiv ℝ φ x (Pi.single i 1)) with hdd
  set u : (Fin n → ℝ) → ℝ := fun x => (w : SobolevSpace B p).value x - max (k - ψ x) 0 with hu
  have hDφc : Continuous fun x (i : Fin n) => fderiv ℝ φ x (Pi.single i 1) :=
    continuous_pi fun i => (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDφs : HasCompactSupport fun x (i : Fin n) => fderiv ℝ φ x (Pi.single i 1) := by
    refine HasCompactSupport.intro hφc fun x hx => ?_
    funext i
    rw [PLaplace.fderiv_eq_zero_of_notMem subset_rfl hx]
    simp
  have hddi : Integrable dd (volume.restrict (B : Set (Fin n → ℝ))) :=
    PLaplace.integrable_dot (PLaplace.memLp_shiftFlux hp1 hΛ hb (PLaplace.memLp_lipschitzGrad hψ _)
      (w : SobolevSpace B p)) (hDφc.memLp_of_hasCompactSupport (p := ENNReal.ofReal p) hDφs)
  have hum : AEStronglyMeasurable u (volume.restrict (B : Set (Fin n → ℝ))) :=
    (Lp.aestronglyMeasurable _).sub
      ((continuous_const.sub hψ.continuous).max continuous_const).aestronglyMeasurable
  set δs : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1) with hδs
  have hδpos : ∀ m, 0 < δs m := fun m => by positivity
  set f : ℕ → (Fin n → ℝ) → ℝ := fun m x =>
    ((max (u x - 0) 0 - max (u x - δs m) 0) / δs m) * dd x with hf
  have hfle : ∀ m, ∫ x in (B : Set (Fin n → ℝ)), f m x ≤ 0 := by
    intro m
    obtain ⟨θ, hθv, hθi⟩ := obstacle_cut hp2 hν hΛ hb hψ hw0 hvi hD hψk hφ hφc hφD hφ0
      (hδpos m)
    have e : ∫ x in (B : Set (Fin n → ℝ)), f m x = (δs m)⁻¹ * ∫ x in (B : Set (Fin n → ℝ)),
        dot (b x ((fun i => lineDeriv ℝ ψ x (Pi.single i 1)) +
          (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
        ((θ : SobolevSpace B p).value x • fun i => fderiv ℝ φ x (Pi.single i 1)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hθv] with x hx
      rw [hf, PLaplace.dot_smul, hx, hdd, hu]
      simp only
      ring
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (hδpos m).le) hθi
  have hlim : Tendsto (fun m => ∫ x in (B : Set (Fin n → ℝ)), f m x) atTop
      (𝓝 (∫ x in (B : Set (Fin n → ℝ)), (if 0 < u x then (1 : ℝ) else 0) * dd x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖dd x‖) (fun m => ?_)
      hddi.norm (fun m => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · have hm1 : ∀ c : ℝ, AEStronglyMeasurable (fun x => max (u x - c) 0)
          (volume.restrict (B : Set (Fin n → ℝ))) := fun c =>
        (hum.sub aestronglyMeasurable_const).sup aestronglyMeasurable_const
      exact ((continuous_id.div_const (δs m)).comp_aestronglyMeasurable
        ((hm1 0).sub (hm1 (δs m)))).mul hddi.aestronglyMeasurable
    · rw [hf]
      simp only
      rw [norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      have h1 : 0 ≤ max (u x - 0) 0 - max (u x - δs m) 0 :=
        sub_nonneg.2 (max_le_max (by linarith [hδpos m]) le_rfl)
      have h2 : max (u x - 0) 0 - max (u x - δs m) 0 ≤ δs m := by
        rcases le_total (u x) 0 with h | h
        · rw [max_eq_right (by linarith), max_eq_right (by linarith [hδpos m])]
          linarith [hδpos m]
        · rw [max_eq_left (by linarith)]
          have := le_max_left (u x - δs m) 0
          linarith
      rw [Real.norm_of_nonneg (div_nonneg h1 (hδpos m).le), div_le_one (hδpos m)]
      exact h2
    · rw [hf]
      simp only
      by_cases hux : 0 < u x
      · rw [ite_eq_left hux, one_mul]
        have hev : ∀ᶠ m in atTop, δs m < u x := by
          have ht : Tendsto δs atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
          exact ht.eventually (gt_mem_nhds hux)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with m hm
        rw [max_eq_left (by linarith), max_eq_left (by linarith),
          show u x - 0 - (u x - δs m) = δs m by ring, div_self (hδpos m).ne', one_mul]
      · rw [ite_eq_right hux, zero_mul]
        push Not at hux
        refine tendsto_const_nhds.congr' (Eventually.of_forall fun m => ?_)
        have h1 : max (u x - 0) 0 = 0 := max_eq_right (by linarith)
        have h2 : max (u x - δs m) 0 = 0 := max_eq_right (by linarith [hδpos m])
        change (0 : ℝ) = (max (u x - 0) 0 - max (u x - δs m) 0) / δs m * dd x
        rw [h1, h2]
        ring
  exact le_of_tendsto' hlim hfle

/-- The zero-extended truncation satisfies the subsolution inequality on the testing region. -/
theorem cut_test {n : ℕ} {Q B D : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (hp2 : 2 ≤ p) [IsFiniteMeasure (volume.restrict (B : Set (Fin n → ℝ)))]
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 ≤ Λ) {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb : StructureOn Q p ν Λ b) (hBQ : (B : Set (Fin n → ℝ)) ⊆ Q)
    (hDQ : (D : Set (Fin n → ℝ)) ⊆ Q)
    {ψ : (Fin n → ℝ) → ℝ} {K : NNReal} (hψ : LipschitzWith K ψ)
    {w : zeroTraceSubspace B p}
    (hw0 : 0 ≤ᵐ[volume.restrict (B : Set (Fin n → ℝ))] ⇑(w : SobolevSpace B p).value)
    (hvi : ∀ z : zeroTraceSubspace B p,
      0 ≤ᵐ[volume.restrict (B : Set (Fin n → ℝ))] ⇑(z : SobolevSpace B p).value →
      0 ≤ ∫ x in (B : Set (Fin n → ℝ)), dot (b x ((fun i => lineDeriv ℝ ψ x (Pi.single i 1)) +
          (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
        ((EuclideanSpace.equiv (Fin n) ℝ) ((z : SobolevSpace B p).grad x) -
          (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
    {k : ℝ} (hψk : ∀ x ∈ (D : Set (Fin n → ℝ)), ψ x < k)
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ (D : Set (Fin n → ℝ))) (hφ0 : ∀ x, 0 ≤ φ x) :
    Integrable (fun x => dot (b x ((B : Set (Fin n → ℝ)).indicator (fun x =>
        if 0 < (w : SobolevSpace B p).value x - max (k - ψ x) 0 then
          (fun i => lineDeriv ℝ ψ x (Pi.single i 1)) +
            (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x) else 0) x))
        (fun i => fderiv ℝ φ x (Pi.single i 1)))
      (volume.restrict (D : Set (Fin n → ℝ))) ∧
    ∫ x in (D : Set (Fin n → ℝ)), dot (b x ((B : Set (Fin n → ℝ)).indicator (fun x =>
        if 0 < (w : SobolevSpace B p).value x - max (k - ψ x) 0 then
          (fun i => lineDeriv ℝ ψ x (Pi.single i 1)) +
            (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x) else 0) x))
        (fun i => fderiv ℝ φ x (Pi.single i 1)) ≤ 0 := by
  have hp1 : 1 < p := by linarith
  have : ENNReal.HolderTriple (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) 1 :=
    (Real.HolderConjugate.conjExponent hp1).symm.ennrealOfReal
  have hBm : MeasurableSet (B : Set (Fin n → ℝ)) := B.isOpen.measurableSet
  have hbB : StructureOn B p ν Λ b := PLaplace.structureOn_mono hb hBQ
  set V : (Fin n → ℝ) → (Fin n → ℝ) := (B : Set (Fin n → ℝ)).indicator fun x =>
    if 0 < (w : SobolevSpace B p).value x - max (k - ψ x) 0 then
      (fun i => lineDeriv ℝ ψ x (Pi.single i 1)) +
        (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x) else 0 with hVdef
  have hsub := obstacle_sub_ineq hp2 hν hΛ hbB hψ hw0 hvi D.isOpen hψk hφ hφc hφs hφ0
  set I : (Fin n → ℝ) → ℝ := fun x =>
    (if 0 < (w : SobolevSpace B p).value x - max (k - ψ x) 0 then (1 : ℝ) else 0) *
      dot (b x ((fun i => lineDeriv ℝ ψ x (Pi.single i 1)) +
        (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
      (fun i => fderiv ℝ φ x (Pi.single i 1)) with hIdef
  have hDφc : Continuous fun x (i : Fin n) => fderiv ℝ φ x (Pi.single i 1) :=
    continuous_pi fun i => (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDφs : HasCompactSupport fun x (i : Fin n) => fderiv ℝ φ x (Pi.single i 1) := by
    refine HasCompactSupport.intro hφc fun x hx => ?_
    funext i
    rw [PLaplace.fderiv_eq_zero_of_notMem subset_rfl hx]
    simp
  have hddi := PLaplace.integrable_dot (PLaplace.memLp_shiftFlux hp1 hΛ hbB
      (PLaplace.memLp_lipschitzGrad hψ _)
    (w : SobolevSpace B p)) (hDφc.memLp_of_hasCompactSupport (p := ENNReal.ofReal p) hDφs)
  have hum : AEMeasurable (fun x => (w : SobolevSpace B p).value x - max (k - ψ x) 0)
      (volume.restrict (B : Set (Fin n → ℝ))) :=
    ((Lp.aestronglyMeasurable _).sub
      ((continuous_const.sub hψ.continuous).max continuous_const).aestronglyMeasurable).aemeasurable
  have hIi : Integrable I (volume.restrict (B : Set (Fin n → ℝ))) := by
    refine hddi.mono ?_ (ae_of_all _ fun x => ?_)
    · have hχ : AEStronglyMeasurable (fun x => if 0 < (w : SobolevSpace B p).value x -
          max (k - ψ x) 0 then (1 : ℝ) else 0) (volume.restrict (B : Set (Fin n → ℝ))) := by
        have h1 := ((measurable_const (a := (1 : ℝ))).indicator
          (measurableSet_Ioi (a := (0 : ℝ)))).comp_aemeasurable hum
        refine h1.aestronglyMeasurable.congr (ae_of_all _ fun x => ?_)
        simp only [Function.comp_apply, Set.indicator_apply, Set.mem_Ioi]
      exact hχ.mul hddi.aestronglyMeasurable
    · rw [hIdef]
      simp only
      rw [norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      split_ifs <;> simp
  have hG : (fun x => dot (b x (V x)) (fun i => fderiv ℝ φ x (Pi.single i 1))) =ᵐ[
      volume.restrict (D : Set (Fin n → ℝ))] (B : Set (Fin n → ℝ)).indicator I := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hDQ (PLaplace.flux_at_zero hb)] with x hb0
    rw [hVdef]
    by_cases hx : x ∈ (B : Set (Fin n → ℝ))
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, hIdef]
      simp only
      split_ifs
      · rw [one_mul]
      · rw [zero_mul, hb0, dot]
        simp
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, hb0, dot]
      simp
  have hIind : Integrable ((B : Set (Fin n → ℝ)).indicator I) volume :=
    (integrable_indicator_iff hBm).2 hIi
  refine ⟨(hIind.restrict).congr hG.symm, ?_⟩
  rw [integral_congr_ae hG, setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_),
    integral_indicator hBm]
  · exact hsub
  · by_cases hxB : x ∈ (B : Set (Fin n → ℝ))
    · rw [Set.indicator_of_mem hxB, hIdef]
      simp only
      have h0 : (fun i => fderiv ℝ φ x (Pi.single i 1)) = 0 := by
        funext i
        rw [PLaplace.fderiv_eq_zero_of_notMem hφs hx]
        simp
      rw [h0, PLaplace.dot_zero, mul_zero]
    · rw [Set.indicator_of_notMem hxB]

/-- A zero-extended upper truncation is a weak subsolution where the obstacle is below the level. -/
theorem isSubsolution_cut {n : ℕ} {Q B D : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (hp2 : 2 ≤ p) [IsFiniteMeasure (volume.restrict (B : Set (Fin n → ℝ)))]
    {ν Λ : ℝ} (hν : 0 < ν) (hΛ : 0 ≤ Λ) {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb : StructureOn Q p ν Λ b) (hBQ : (B : Set (Fin n → ℝ)) ⊆ Q)
    (hDQ : (D : Set (Fin n → ℝ)) ⊆ Q)
    {ψ : (Fin n → ℝ) → ℝ} {K : NNReal} (hψ : LipschitzWith K ψ)
    {w : zeroTraceSubspace B p}
    (hw0 : 0 ≤ᵐ[volume.restrict (B : Set (Fin n → ℝ))] ⇑(w : SobolevSpace B p).value)
    (hvi : ∀ z : zeroTraceSubspace B p,
      0 ≤ᵐ[volume.restrict (B : Set (Fin n → ℝ))] ⇑(z : SobolevSpace B p).value →
      0 ≤ ∫ x in (B : Set (Fin n → ℝ)), dot (b x ((fun i => lineDeriv ℝ ψ x (Pi.single i 1)) +
          (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
        ((EuclideanSpace.equiv (Fin n) ℝ) ((z : SobolevSpace B p).grad x) -
          (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x)))
    {k : ℝ} (hψk : ∀ x ∈ (D : Set (Fin n → ℝ)), ψ x < k) :
    IsSubsolution D p b
      ((B : Set (Fin n → ℝ)).indicator
        fun x => max ((w : SobolevSpace B p).value x - max (k - ψ x) 0) 0)
      ((B : Set (Fin n → ℝ)).indicator fun x =>
        if 0 < (w : SobolevSpace B p).value x - max (k - ψ x) 0 then
          (fun i => lineDeriv ℝ ψ x (Pi.single i 1)) +
            (EuclideanSpace.equiv (Fin n) ℝ) ((w : SobolevSpace B p).grad x) else 0) :=
  ⟨Fact.out, cut_jet (by linarith) hψ w hψk, fun _ hφ hφc hφs hφ0 =>
    cut_test hp2 hν hΛ hb hBQ hDQ hψ hw0 hvi hψk hφ hφc hφs hφ0⟩

end PLaplace
