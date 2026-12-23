/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import LeanPool.SolaUnique.Library.Sobolev.Weak.MeyersSerrin
public import LeanPool.SolaUnique.Frozen.Basic.Len
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import LeanPool.SolaUnique.Library.Common.EuclideanBalls
public import LeanPool.SolaUnique.Library.Common.CoordinateGeometry
public import LeanPool.SolaUnique.Library.Common.WeakGradient

/-!
# Poincaré inequality with the mean on round balls

For `n ≥ 1` and `1 ≤ s < ∞`, `poincare_ball_mean` gives, with `C(n, s) = 2 n 2ⁿ`,
`‖w - avg_B w‖_{Lˢ(B)} ≤ C R ‖grad w‖_{Lˢ(B)}` for every round ball `B = euclidBall x₀ R`,
`R > 0`, and every `w ∈ W^{1,s}(B)`.

The proof works directly on `B(x₀, R)` (no translation or dilation is needed):

* `E3_segment`, `E3_pointwise`: for `f` smooth on `B` and `x, y ∈ B`,
  `|f x - f y| ≤ ∫₀¹ |Df(y + t (x - y)) (x - y)| dt` (fundamental theorem of calculus on the
  segment, which stays in the convex ball), `|x - y|_∞ < 2R`, then Jensen in `t`;
* `E3_lintegral_affine`, `E3_double_le`, `E3_triple_le`: the substitution `x ↦ y + t (x - y)`
  (for `t ≥ 1/2`) or `y ↦ y + t (x - y)` (for `t < 1/2`) has Jacobian at least `2⁻ⁿ`, so
  `∫_B ∫_B ∫₀¹ |∇f(y + t (x - y))|ˢ dt dy dx ≤ 2ⁿ |B| ∫_B |∇f|ˢ`;
* `E3_mean_jensen`, `E3_smooth`: Jensen for the mean, `|f x - f_B|ˢ ≤ ⨍_B |f x - f y|ˢ dy`, and
  the inequality for functions smooth on `B` with constant `2 n 2ⁿ R`;
* `E3_grad_ae_eq`: uniqueness of weak gradients, so the gradient of an element whose value is
  smooth on `B` is a.e. its classical gradient (`hasWeakGradient_of_contDiffOn` and Mathlib's
  `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`);
* `E3_mean_stable`: the left side moves by at most twice the `Lˢ` distance (Hölder for the
  mean), so the inequality passes to norm limits, and Meyers–Serrin (`exists_smoothOn_approx`)
  concludes.
-/

public section

open MeasureTheory

namespace PLaplace

section E3Helpers

open Set Filter Topology
open scoped ENNReal ContDiff

variable {n : ℕ}

/-! ### The classical gradient is the weak gradient -/

/-- The classical gradient of `f` at `x`, as a Euclidean vector. -/
@[expose] noncomputable def E3_grad (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : EuclideanSpace ℝ
    (Fin n) :=
  WithLp.toLp 2 (fun i => fderiv ℝ f x (Pi.single i 1))

theorem E3_grad_apply (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    E3_grad f x i = fderiv ℝ f x (Pi.single i 1) := rfl

theorem E3_measurable_grad (f : (Fin n → ℝ) → ℝ) : Measurable (E3_grad f) :=
  (PiLp.continuous_toLp 2 _).measurable.comp
    (measurable_pi_iff.mpr fun i => measurable_fderiv_apply_const ℝ f (Pi.single i 1))

/-- Uniqueness of weak gradients: if `u = f` a.e. on `Ω` with `f` smooth on `Ω`, every locally
integrable weak gradient of `u` on `Ω` is a.e. the classical gradient of `f`. -/
theorem E3_grad_ae_eq {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ω : Set (Fin n → ℝ))) {u : (Fin n → ℝ) → ℝ}
    (hu : u =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] f)
    {G : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)}
    (hG : ∀ i, LocallyIntegrableOn (fun x => G x i) (Ω : Set (Fin n → ℝ)) volume)
    (hw : HasWeakGradient Ω u (fun x i => G x i)) :
    G =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] E3_grad f := by
  have hΩ : IsOpen (Ω : Set (Fin n → ℝ)) := Ω.isOpen
  have hf' := hasWeakGradient_of_contDiffOn hf
  have key : ∀ i, ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), G x i = E3_grad f x i := by
    intro i
    have hcont : ContinuousOn (fun x => fderiv ℝ f x (Pi.single i 1)) Ω :=
      (hf.continuousOn_fderiv_of_isOpen hΩ (by simp)).clm_apply continuousOn_const
    have hD : LocallyIntegrableOn (fun x => G x i - fderiv ℝ f x (Pi.single i 1))
        (Ω : Set (Fin n → ℝ)) volume :=
      (hG i).sub (hcont.locallyIntegrableOn hΩ.measurableSet)
    have h0 := IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hΩ hD ?_
    · rw [ae_restrict_iff' hΩ.measurableSet]
      filter_upwards [h0] with x hx hxΩ
      rw [E3_grad_apply]
      exact sub_eq_zero.mp (hx hxΩ)
    · intro g hg hgc hgs
      obtain ⟨-, h2, h3⟩ := hw i g hg hgc hgs
      obtain ⟨-, h2', h3'⟩ := hf' i g hg hgc hgs
      have e : ∫ x in (Ω : Set (Fin n → ℝ)), u x * fderiv ℝ g x (Pi.single i 1) =
          ∫ x in (Ω : Set (Fin n → ℝ)), f x * fderiv ℝ g x (Pi.single i 1) :=
        integral_congr_ae (hu.mono fun x hx => by simp only [hx])
      have hg0 : ∀ x, x ∉ (Ω : Set (Fin n → ℝ)) →
          g x • (G x i - fderiv ℝ f x (Pi.single i 1)) = 0 := fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hx (hgs h), zero_smul]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hg0]
      have e2 : (fun x => g x • (G x i - fderiv ℝ f x (Pi.single i 1))) =
          fun x => G x i * g x - fderiv ℝ f x (Pi.single i 1) * g x := by
        ext x; rw [smul_eq_mul]; ring
      rw [e2, integral_sub h2 h2']
      linarith
  filter_upwards [ae_all_iff.2 key] with x hx
  ext i
  exact hx i

/-! ### The round ball -/

theorem E3_mem_ball {x₀ y : Fin n → ℝ} {R : ℝ} :
    y ∈ (euclidBall x₀ R : Set (Fin n → ℝ)) ↔ len (y - x₀) < R := Iff.rfl

theorem E3_ball_convex {x₀ x y : Fin n → ℝ} {R : ℝ}
    (hx : x ∈ (euclidBall x₀ R : Set (Fin n → ℝ)))
    (hy : y ∈ (euclidBall x₀ R : Set (Fin n → ℝ))) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    y + t • (x - y) ∈ (euclidBall x₀ R : Set (Fin n → ℝ)) := by
  rw [E3_mem_ball, PLaplace.len_eq_euclideanNorm] at hx hy ⊢
  have e : (WithLp.toLp 2 (y + t • (x - y) - x₀) : EuclideanSpace ℝ (Fin n)) =
      (1 - t) • WithLp.toLp 2 (y - x₀) + t • WithLp.toLp 2 (x - x₀) := by
    rw [← WithLp.toLp_smul, ← WithLp.toLp_smul, ← WithLp.toLp_add]
    congr 1
    module
  rw [e]
  have h1 : (1 - t) * ‖(WithLp.toLp 2 (y - x₀) : EuclideanSpace ℝ (Fin n))‖ ≤
      (1 - t) * max ‖(WithLp.toLp 2 (y - x₀) : EuclideanSpace ℝ (Fin n))‖
        ‖(WithLp.toLp 2 (x - x₀) : EuclideanSpace ℝ (Fin n))‖ :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith [ht.2])
  have h2 : t * ‖(WithLp.toLp 2 (x - x₀) : EuclideanSpace ℝ (Fin n))‖ ≤
      t * max ‖(WithLp.toLp 2 (y - x₀) : EuclideanSpace ℝ (Fin n))‖
        ‖(WithLp.toLp 2 (x - x₀) : EuclideanSpace ℝ (Fin n))‖ :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) ht.1
  have h3 := max_lt hy hx
  calc ‖(1 - t) • (WithLp.toLp 2 (y - x₀) : EuclideanSpace ℝ (Fin n)) +
        t • WithLp.toLp 2 (x - x₀)‖
      ≤ ‖(1 - t) • (WithLp.toLp 2 (y - x₀) : EuclideanSpace ℝ (Fin n))‖ +
        ‖t • (WithLp.toLp 2 (x - x₀) : EuclideanSpace ℝ (Fin n))‖ := norm_add_le _ _
    _ = (1 - t) * ‖(WithLp.toLp 2 (y - x₀) : EuclideanSpace ℝ (Fin n))‖ +
        t * ‖(WithLp.toLp 2 (x - x₀) : EuclideanSpace ℝ (Fin n))‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]),
        Real.norm_of_nonneg ht.1]
    _ < R := by nlinarith

theorem E3_volume_ball_pos (x₀ : Fin n → ℝ) {R : ℝ} (hR : 0 < R) :
    0 < volume (euclidBall x₀ R : Set (Fin n → ℝ)) :=
  (euclidBall x₀ R).isOpen.measure_pos volume
    ⟨x₀, by rw [E3_mem_ball, sub_self, PLaplace.len_zero]; exact hR⟩

theorem E3_ball_diam {x₀ x y : Fin n → ℝ} {R : ℝ}
    (hx : x ∈ (euclidBall x₀ R : Set (Fin n → ℝ)))
    (hy : y ∈ (euclidBall x₀ R : Set (Fin n → ℝ))) (i : Fin n) :
    |(x - y) i| ≤ 2 * R := by
  rw [E3_mem_ball] at hx hy
  have h1 := abs_apply_le_len (x - x₀) i
  have h2 := abs_apply_le_len (y - x₀) i
  simp only [Pi.sub_apply] at h1 h2 ⊢
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-! ### Measure-theoretic tools -/

/-- Jensen's inequality for `t ↦ t ^ s`, `s ≥ 1`, against a probability measure. -/
theorem E3_rpow_lintegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {s : ℝ} (hs : 1 ≤ s) {h : α → ℝ≥0∞} (hh : AEMeasurable h μ) :
    (∫⁻ x, h x ∂μ) ^ s ≤ ∫⁻ x, h x ^ s ∂μ := by
  have hs0 : 0 < s := by linarith
  have h1 := eLpNorm_le_eLpNorm_of_exponent_le (μ := μ) (f := h)
    (ENNReal.one_le_ofReal.mpr hs)
  rw [eLpNorm_one_eq_lintegral_eNorm hh.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hs0) ENNReal.ofReal_ne_top
      hh.aestronglyMeasurable, ENNReal.toReal_ofReal hs0.le] at h1
  simp only [eNorm_eq_self] at h1
  calc (∫⁻ x, h x ∂μ) ^ s ≤ ((∫⁻ x, h x ^ s ∂μ) ^ (1 / s)) ^ s :=
        ENNReal.rpow_le_rpow h1 hs0.le
    _ = ∫⁻ x, h x ^ s ∂μ := by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hs0.ne', ENNReal.rpow_one]

/-- Change of variables under `x ↦ a • x + c`. -/
theorem E3_lintegral_affine {H : (Fin n → ℝ) → ℝ≥0∞} (hH : Measurable H) {a : ℝ} (ha : a ≠ 0)
    (c : Fin n → ℝ) :
    ∫⁻ x, H (a • x + c) = ENNReal.ofReal (|a ^ n|⁻¹) * ∫⁻ x, H x := by
  calc ∫⁻ x, H (a • x + c) = ∫⁻ z, H (z + c) ∂(Measure.map (a • ·) volume) :=
        (lintegral_map (hH.comp (measurable_add_const c)) (measurable_const_smul a)).symm
    _ = ENNReal.ofReal (|a ^ n|⁻¹) * ∫⁻ x, H x := by
        rw [Measure.map_addHaar_smul volume ha, lintegral_smul_measure,
          lintegral_add_right_eq_self, Module.finrank_fin_fun, smul_eq_mul, abs_inv]

theorem E3_lintegral_affine_le {H : (Fin n → ℝ) → ℝ≥0∞} (hH : Measurable H) {a : ℝ}
    (ha : 1 / 2 ≤ a) (c : Fin n → ℝ) :
    ∫⁻ x, H (a • x + c) ≤ 2 ^ n * ∫⁻ x, H x := by
  have ha0 : 0 < a := by linarith
  rw [E3_lintegral_affine hH ha0.ne' c]
  have h2 : ENNReal.ofReal a⁻¹ ≤ 2 := by
    rw [← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal (by rw [inv_le_comm₀ ha0 two_pos]; linarith)
  calc ENNReal.ofReal (|a ^ n|⁻¹) * ∫⁻ x, H x = ENNReal.ofReal a⁻¹ ^ n * ∫⁻ x, H x := by
        rw [abs_of_pos (pow_pos ha0 n), ← inv_pow, ENNReal.ofReal_pow (inv_nonneg.2 ha0.le)]
    _ ≤ 2 ^ n * ∫⁻ x, H x := by gcongr

/-- For fixed `t ∈ [0, 1]`, `∫_S ∫_S H(y + t (x - y)) dy dx ≤ 2ⁿ |S| ∫ H`. -/
theorem E3_double_le {S : Set (Fin n → ℝ)} {H : (Fin n → ℝ) → ℝ≥0∞} (hH : Measurable H)
    (t : ℝ) :
    ∫⁻ x in S, ∫⁻ y in S, H (y + t • (x - y)) ≤ 2 ^ n * volume S * ∫⁻ z, H z := by
  rcases le_or_gt (1 / 2) t with h | h
  · have hm : Measurable (Function.uncurry fun x y : Fin n → ℝ => H (y + t • (x - y))) := by
      apply hH.comp; fun_prop
    rw [lintegral_lintegral_swap hm.aemeasurable]
    calc ∫⁻ y in S, ∫⁻ x in S, H (y + t • (x - y))
        ≤ ∫⁻ y in S, ∫⁻ x, H (t • x + (y - t • y)) := by
          refine lintegral_mono fun y => ?_
          refine (setLIntegral_le_lintegral _ _).trans (le_of_eq (lintegral_congr fun x => ?_))
          congr 1; module
      _ ≤ ∫⁻ y in S, 2 ^ n * ∫⁻ z, H z :=
          lintegral_mono fun y => E3_lintegral_affine_le hH h _
      _ = 2 ^ n * volume S * ∫⁻ z, H z := by rw [setLIntegral_const]; ring
  · calc ∫⁻ x in S, ∫⁻ y in S, H (y + t • (x - y))
        ≤ ∫⁻ x in S, ∫⁻ y, H ((1 - t) • y + t • x) := by
          refine lintegral_mono fun x => ?_
          refine (setLIntegral_le_lintegral _ _).trans (le_of_eq (lintegral_congr fun y => ?_))
          congr 1; module
      _ ≤ ∫⁻ x in S, 2 ^ n * ∫⁻ z, H z :=
          lintegral_mono fun x => E3_lintegral_affine_le hH (by linarith) _
      _ = 2 ^ n * volume S * ∫⁻ z, H z := by rw [setLIntegral_const]; ring

/-- Averaging the segment parameter: `∫_S ∫_S ∫₀¹ H(y + t (x - y)) dt dy dx ≤ 2ⁿ |S| ∫ H`. -/
theorem E3_triple_le {S : Set (Fin n → ℝ)} {H : (Fin n → ℝ) → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ x in S, ∫⁻ y in S, ∫⁻ t in Ioc (0 : ℝ) 1, H (y + t • (x - y)) ≤
      2 ^ n * volume S * ∫⁻ z, H z := by
  have hm1 : ∀ x : Fin n → ℝ,
      Measurable (Function.uncurry fun (y : Fin n → ℝ) (t : ℝ) => H (y + t • (x - y))) := by
    intro x; apply hH.comp; fun_prop
  have hm2 : Measurable fun q : ((Fin n → ℝ) × ℝ) × (Fin n → ℝ) =>
      H (q.2 + q.1.2 • (q.1.1 - q.2)) := by
    apply hH.comp; fun_prop
  calc ∫⁻ x in S, ∫⁻ y in S, ∫⁻ t in Ioc (0 : ℝ) 1, H (y + t • (x - y))
      = ∫⁻ x in S, ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y in S, H (y + t • (x - y)) :=
        lintegral_congr fun x => lintegral_lintegral_swap (hm1 x).aemeasurable
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ x in S, ∫⁻ y in S, H (y + t • (x - y)) :=
        lintegral_lintegral_swap hm2.lintegral_prod_right'.aemeasurable
    _ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, 2 ^ n * volume S * ∫⁻ z, H z :=
        setLIntegral_mono' measurableSet_Ioc fun t _ => E3_double_le hH t
    _ = 2 ^ n * volume S * ∫⁻ z, H z := by
        rw [setLIntegral_const, Real.volume_Ioc]; simp

/-! ### The segment estimate -/

theorem E3_fderiv_apply_le (f : (Fin n → ℝ) → ℝ) (p : Fin n → ℝ) {v : Fin n → ℝ} {d : ℝ}
    (hv : ∀ i, |v i| ≤ d) :
    ‖fderiv ℝ f p v‖ ≤ n * d * ‖E3_grad f p‖ := by
  have hexp : fderiv ℝ f p v = ∑ i, v i * fderiv ℝ f p (Pi.single i 1) := by
    conv_lhs => rw [show v = ∑ i, v i • Pi.single i (1 : ℝ) by ext j; simp [Pi.single_apply]]
    simp [map_sum, map_smul]
  rw [hexp]
  calc ‖∑ i, v i * fderiv ℝ f p (Pi.single i 1)‖
      ≤ ∑ i, ‖v i * fderiv ℝ f p (Pi.single i 1)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, d * ‖E3_grad f p‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, Real.norm_eq_abs]
        have h1 : ‖fderiv ℝ f p (Pi.single i 1)‖ ≤ ‖E3_grad f p‖ :=
          PiLp.norm_apply_le (E3_grad f p) i
        exact mul_le_mul (hv i) h1 (norm_nonneg _) ((abs_nonneg _).trans (hv i))
    _ = n * d * ‖E3_grad f p‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- The fundamental theorem of calculus along a segment inside the ball. -/
theorem E3_segment {x₀ : Fin n → ℝ} {R : ℝ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiffOn ℝ ∞ f (euclidBall x₀ R : Set (Fin n → ℝ))) {x y : Fin n → ℝ}
    (hx : x ∈ (euclidBall x₀ R : Set (Fin n → ℝ)))
    (hy : y ∈ (euclidBall x₀ R : Set (Fin n → ℝ))) :
    ‖f x - f y‖ₑ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (y + t • (x - y)) (x - y)‖ₑ := by
  have hBo : IsOpen (euclidBall x₀ R : Set (Fin n → ℝ)) := (euclidBall x₀ R).isOpen
  have hseg : ∀ t ∈ uIcc (0 : ℝ) 1, y + t • (x - y) ∈ (euclidBall x₀ R : Set (Fin n → ℝ)) :=
    fun t ht => E3_ball_convex hx hy (by rwa [uIcc_of_le zero_le_one] at ht)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => f (y + t • (x - y)))
      (fderiv ℝ f (y + t • (x - y)) (x - y)) t := by
    intro t ht
    have hfd : DifferentiableAt ℝ f (y + t • (x - y)) :=
      (hf.differentiableOn (by simp) _ (hseg t ht)).differentiableAt
        (hBo.mem_nhds (hseg t ht))
    have hl : HasDerivAt (fun t : ℝ => y + t • (x - y)) (x - y) t := by
      simpa using ((hasDerivAt_id t).smul_const (x - y)).const_add y
    exact hfd.hasFDerivAt.comp_hasDerivAt t hl
  have hcont : ContinuousOn (fun t : ℝ => fderiv ℝ f (y + t • (x - y)) (x - y)) (uIcc 0 1) :=
    ((hf.continuousOn_fderiv_of_isOpen hBo (by simp)).comp
      (by fun_prop : Continuous fun t : ℝ => y + t • (x - y)).continuousOn hseg).clm_apply
      continuousOn_const
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  simp only [one_smul, zero_smul, add_zero, add_sub_cancel] at hint
  rw [← hint, intervalIntegral.integral_of_le zero_le_one]
  exact eNorm_integral_le_lintegral_eNorm _

/-- The pointwise segment estimate with Jensen in the segment parameter. -/
theorem E3_pointwise {s : ℝ} (hs : 1 ≤ s) {x₀ : Fin n → ℝ} {R : ℝ} (hR : 0 < R)
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f (euclidBall x₀ R : Set (Fin n → ℝ)))
    {x y : Fin n → ℝ} (hx : x ∈ (euclidBall x₀ R : Set (Fin n → ℝ)))
    (hy : y ∈ (euclidBall x₀ R : Set (Fin n → ℝ))) :
    ‖f x - f y‖ₑ ^ s ≤ ENNReal.ofReal (2 * R * n) ^ s *
      ∫⁻ t in Ioc (0 : ℝ) 1, (euclidBall x₀ R : Set (Fin n → ℝ)).indicator
        (fun z => ‖E3_grad f z‖ₑ ^ s) (y + t • (x - y)) := by
  have hs0 : 0 < s := by linarith
  have: IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  have hpt : ∀ t ∈ Ioc (0 : ℝ) 1, ‖fderiv ℝ f (y + t • (x - y)) (x - y)‖ₑ ≤
      ENNReal.ofReal (2 * R * n) * ‖E3_grad f (y + t • (x - y))‖ₑ := by
    intro t _
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ‖fderiv ℝ f (y + t • (x - y)) (x - y)‖
        ≤ n * (2 * R) * ‖E3_grad f (y + t • (x - y))‖ :=
          E3_fderiv_apply_le f _ (E3_ball_diam hx hy)
      _ = 2 * R * n * ‖E3_grad f (y + t • (x - y))‖ := by ring
  have hmeas : AEMeasurable (fun t : ℝ => ENNReal.ofReal (2 * R * n) *
      ‖E3_grad f (y + t • (x - y))‖ₑ) (volume.restrict (Ioc (0 : ℝ) 1)) := by
    refine (Measurable.const_mul ?_ _).aemeasurable
    exact ((E3_measurable_grad f).comp (by fun_prop)).eNorm
  calc ‖f x - f y‖ₑ ^ s
      ≤ (∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (2 * R * n) *
          ‖E3_grad f (y + t • (x - y))‖ₑ) ^ s :=
        ENNReal.rpow_le_rpow ((E3_segment hf hx hy).trans
          (setLIntegral_mono' measurableSet_Ioc hpt)) hs0.le
    _ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, (ENNReal.ofReal (2 * R * n) *
          ‖E3_grad f (y + t • (x - y))‖ₑ) ^ s :=
        E3_rpow_lintegral_le hs hmeas
    _ = ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (2 * R * n) ^ s *
          (euclidBall x₀ R : Set (Fin n → ℝ)).indicator
            (fun z => ‖E3_grad f z‖ₑ ^ s) (y + t • (x - y)) := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le,
          indicator_of_mem (E3_ball_convex hx hy (Ioc_subset_Icc_self ht))]
    _ = _ := lintegral_const_mul' _ _
        (ENNReal.rpow_ne_top_of_nonneg hs0.le ENNReal.ofReal_ne_top)

/-! ### The mean -/

/-- Jensen for the mean: `|f(x) - f_S|ˢ ≤ ⨍_S |f(x) - f(y)|ˢ dy`. -/
theorem E3_mean_jensen {s : ℝ} (hs : 1 ≤ s) {S : Set (Fin n → ℝ)} (hS0 : volume S ≠ 0)
    (hS : volume S ≠ ⊤) {f : (Fin n → ℝ) → ℝ} (hfi : IntegrableOn f S) (x : Fin n → ℝ) :
    ‖f x - (volume.real S)⁻¹ * ∫ y in S, f y‖ₑ ^ s ≤
      (volume S)⁻¹ * ∫⁻ y in S, ‖f x - f y‖ₑ ^ s := by
  set P : Measure (Fin n → ℝ) := (volume S)⁻¹ • volume.restrict S with hP
  have: IsProbabilityMeasure P := ⟨by
    rw [hP, smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel hS0 hS]⟩
  have hfP : Integrable f P := hfi.smul_measure (ENNReal.inv_ne_top.2 hS0)
  have e : f x - (volume.real S)⁻¹ * ∫ y in S, f y = ∫ y, (f x - f y) ∂P := by
    rw [integral_sub (integrable_const _) hfP, integral_const, probReal_univ, one_smul, hP,
      integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, measureReal_def]
  rw [e]
  calc ‖∫ y, (f x - f y) ∂P‖ₑ ^ s ≤ (∫⁻ y, ‖f x - f y‖ₑ ∂P) ^ s :=
        ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm _) (by linarith)
    _ ≤ ∫⁻ y, ‖f x - f y‖ₑ ^ s ∂P :=
        E3_rpow_lintegral_le hs (hfP.aemeasurable.const_sub (f x)).eNorm
    _ = (volume S)⁻¹ * ∫⁻ y in S, ‖f x - f y‖ₑ ^ s := by
        rw [hP, lintegral_smul_measure, smul_eq_mul]

/-- The constant function with value the mean is controlled by the function. -/
theorem E3_mean_eLpNorm_le {s : ℝ} (hs : 1 ≤ s) {S : Set (Fin n → ℝ)} (hS0 : volume S ≠ 0)
    (hS : volume S ≠ ⊤) {h : (Fin n → ℝ) → ℝ}
    (hh : AEStronglyMeasurable h (volume.restrict S)) :
    eLpNorm (fun _ : Fin n → ℝ => (volume.real S)⁻¹ * ∫ y in S, h y) (ENNReal.ofReal s)
        (volume.restrict S) ≤
      eLpNorm h (ENNReal.ofReal s) (volume.restrict S) := by
  have hs0 : 0 < s := by linarith
  have hp0 : ENNReal.ofReal s ≠ 0 := by simpa using hs0
  rw [eLpNorm_const _ hp0 (by simpa [Measure.restrict_eq_zero] using hS0),
    Measure.restrict_apply_univ, ENNReal.toReal_ofReal hs0.le]
  have h1 : eLpNorm h 1 (volume.restrict S) ≤
      eLpNorm h (ENNReal.ofReal s) (volume.restrict S) * volume S ^ (1 - 1 / s) := by
    have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.one_le_ofReal.2 hs) hh
    rwa [Measure.restrict_apply_univ, ENNReal.toReal_one, ENNReal.toReal_ofReal hs0.le,
      one_div_one] at this
  have h2 : ‖(volume.real S)⁻¹ * ∫ y in S, h y‖ₑ ≤
      (volume S)⁻¹ * eLpNorm h 1 (volume.restrict S) := by
    rw [eNorm_mul, eLpNorm_one_eq_lintegral_eNorm hh]
    gcongr
    · rw [measureReal_def, ← ENNReal.toReal_inv, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hS0)]
    · exact eNorm_integral_le_lintegral_eNorm _
  calc ‖(volume.real S)⁻¹ * ∫ y in S, h y‖ₑ * volume S ^ (1 / s)
      ≤ (volume S)⁻¹ * (eLpNorm h (ENNReal.ofReal s) (volume.restrict S) *
          volume S ^ (1 - 1 / s)) * volume S ^ (1 / s) := by
        gcongr
        exact h2.trans (by gcongr)
    _ = ((volume S)⁻¹ * (volume S ^ (1 - 1 / s) * volume S ^ (1 / s))) *
          eLpNorm h (ENNReal.ofReal s) (volume.restrict S) := by ring
    _ = eLpNorm h (ENNReal.ofReal s) (volume.restrict S) := by
        rw [← ENNReal.rpow_add _ _ hS0 hS, sub_add_cancel, ENNReal.rpow_one,
          ENNReal.inv_mul_cancel hS0 hS, one_mul]

/-- Stability of the mean-oscillation norm: it moves by at most twice the `Lˢ` distance. -/
theorem E3_mean_stable {s : ℝ} (hs : 1 ≤ s) {S : Set (Fin n → ℝ)} (hS0 : volume S ≠ 0)
    (hS : volume S ≠ ⊤) {u v : (Fin n → ℝ) → ℝ}
    (hu : MemLp u (ENNReal.ofReal s) (volume.restrict S))
    (hv : MemLp v (ENNReal.ofReal s) (volume.restrict S)) :
    eLpNorm (fun x => u x - (volume.real S)⁻¹ * ∫ y in S, u y) (ENNReal.ofReal s)
        (volume.restrict S) ≤
      eLpNorm (fun x => v x - (volume.real S)⁻¹ * ∫ y in S, v y) (ENNReal.ofReal s)
          (volume.restrict S) +
        2 * eLpNorm (u - v) (ENNReal.ofReal s) (volume.restrict S) := by
  have: IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hS
  have hp1 : 1 ≤ ENNReal.ofReal s := ENNReal.one_le_ofReal.2 hs
  have hui : Integrable u (volume.restrict S) := hu.integrable hp1
  have hvi : Integrable v (volume.restrict S) := hv.integrable hp1
  have e : (fun x => u x - (volume.real S)⁻¹ * ∫ y in S, u y) =
      (fun x => v x - (volume.real S)⁻¹ * ∫ y in S, v y) +
        ((u - v) - fun _ => (volume.real S)⁻¹ * ∫ y in S, (u - v) y) := by
    ext x
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [integral_sub hui hvi]
    ring
  rw [e]
  refine (eLpNorm_add_le hp1).trans ?_
  gcongr
  refine (eLpNorm_sub_le hp1).trans ?_
  rw [two_mul]
  gcongr
  exact E3_mean_eLpNorm_le hs hS0 hS (hu.aestronglyMeasurable.sub hv.aestronglyMeasurable)

/-! ### Smooth functions -/

/-- The mean Poincaré inequality for functions smooth on the ball. -/
theorem E3_smooth {s : ℝ} (hs : 1 ≤ s) {x₀ : Fin n → ℝ} {R : ℝ} (hR : 0 < R)
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f (euclidBall x₀ R : Set (Fin n → ℝ)))
    (hfi : IntegrableOn f (euclidBall x₀ R : Set (Fin n → ℝ))) :
    eLpNorm (fun x => f x - (volume.real (euclidBall x₀ R : Set (Fin n → ℝ)))⁻¹ *
        ∫ y in (euclidBall x₀ R : Set (Fin n → ℝ)), f y) (ENNReal.ofReal s)
        (volume.restrict (euclidBall x₀ R : Set (Fin n → ℝ))) ≤
      ENNReal.ofReal (2 * n * 2 ^ n * R) * eLpNorm (E3_grad f) (ENNReal.ofReal s)
        (volume.restrict (euclidBall x₀ R : Set (Fin n → ℝ))) := by
  set B : Set (Fin n → ℝ) := (euclidBall x₀ R : Set (Fin n → ℝ)) with hB
  have hs0 : 0 < s := by linarith
  have hBm : MeasurableSet B := (euclidBall x₀ R).isOpen.measurableSet
  have hB0 : volume B ≠ 0 := (E3_volume_ball_pos x₀ hR).ne'
  have hBt : volume B ≠ ⊤ := (volume_euclidBall_lt_top x₀ hR).ne
  set c := (volume.real B)⁻¹ * ∫ y in B, f y with hc
  set H : (Fin n → ℝ) → ℝ≥0∞ := B.indicator (fun z => ‖E3_grad f z‖ₑ ^ s) with hH
  have hHm : Measurable H := ((E3_measurable_grad f).eNorm.pow_const s).indicator hBm
  have hK : ENNReal.ofReal (2 * R * n) ^ s ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hs0.le ENNReal.ofReal_ne_top
  have hdouble : ∫⁻ x in B, ∫⁻ y in B, ‖f x - f y‖ₑ ^ s ≤
      ENNReal.ofReal (2 * R * n) ^ s * (2 ^ n * volume B * ∫⁻ z, H z) := by
    calc ∫⁻ x in B, ∫⁻ y in B, ‖f x - f y‖ₑ ^ s
        ≤ ∫⁻ x in B, ∫⁻ y in B, ENNReal.ofReal (2 * R * n) ^ s *
            ∫⁻ t in Ioc (0 : ℝ) 1, H (y + t • (x - y)) :=
          setLIntegral_mono' hBm fun x hx => setLIntegral_mono' hBm fun y hy =>
            E3_pointwise hs hR hf hx hy
      _ = ENNReal.ofReal (2 * R * n) ^ s *
            ∫⁻ x in B, ∫⁻ y in B, ∫⁻ t in Ioc (0 : ℝ) 1, H (y + t • (x - y)) := by
          rw [← lintegral_const_mul' _ _ hK]
          exact lintegral_congr fun x => lintegral_const_mul' _ _ hK
      _ ≤ ENNReal.ofReal (2 * R * n) ^ s * (2 ^ n * volume B * ∫⁻ z, H z) := by
          gcongr
          exact E3_triple_le hHm
  have hmean : ∫⁻ x in B, ‖f x - c‖ₑ ^ s ≤
      ENNReal.ofReal (2 * R * n) ^ s * 2 ^ n * ∫⁻ z, H z := by
    calc ∫⁻ x in B, ‖f x - c‖ₑ ^ s
        ≤ ∫⁻ x in B, (volume B)⁻¹ * ∫⁻ y in B, ‖f x - f y‖ₑ ^ s :=
          lintegral_mono fun x => E3_mean_jensen hs hB0 hBt hfi x
      _ = (volume B)⁻¹ * ∫⁻ x in B, ∫⁻ y in B, ‖f x - f y‖ₑ ^ s :=
          lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hB0)
      _ ≤ (volume B)⁻¹ * (ENNReal.ofReal (2 * R * n) ^ s * (2 ^ n * volume B * ∫⁻ z, H z)) := by
          gcongr
      _ = ((volume B)⁻¹ * volume B) * (ENNReal.ofReal (2 * R * n) ^ s * 2 ^ n * ∫⁻ z, H z) := by
          ring
      _ = ENNReal.ofReal (2 * R * n) ^ s * 2 ^ n * ∫⁻ z, H z := by
          rw [ENNReal.inv_mul_cancel hB0 hBt, one_mul]
  have hHint : ∫⁻ z, H z = ∫⁻ z in B, ‖E3_grad f z‖ₑ ^ s := lintegral_indicator hBm _
  have hfm : AEStronglyMeasurable (fun x => f x - c) (volume.restrict B) :=
    hfi.aestronglyMeasurable.sub aestronglyMeasurable_const
  have hgm : AEStronglyMeasurable (E3_grad f) (volume.restrict B) :=
    (E3_measurable_grad f).aestronglyMeasurable
  have hp0 : ENNReal.ofReal s ≠ 0 := by simpa using hs0
  have hs1 : 0 ≤ 1 / s := one_div_nonneg.2 hs0.le
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hfm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hgm,
    ENNReal.toReal_ofReal hs0.le, ← hHint]
  calc (∫⁻ x in B, ‖f x - c‖ₑ ^ s) ^ (1 / s)
      ≤ (ENNReal.ofReal (2 * R * n) ^ s * 2 ^ n * ∫⁻ z, H z) ^ (1 / s) :=
        ENNReal.rpow_le_rpow hmean hs1
    _ = ENNReal.ofReal (2 * R * n) * ((2 : ℝ≥0∞) ^ n) ^ (1 / s) * (∫⁻ z, H z) ^ (1 / s) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hs1, ENNReal.mul_rpow_of_nonneg _ _ hs1,
          ← ENNReal.rpow_mul, mul_one_div_cancel hs0.ne', ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal (2 * R * n) * 2 ^ n * (∫⁻ z, H z) ^ (1 / s) := by
        gcongr
        calc ((2 : ℝ≥0∞) ^ n) ^ (1 / s) ≤ ((2 : ℝ≥0∞) ^ n) ^ (1 : ℝ) :=
              ENNReal.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two)
                (by rw [div_le_one hs0]; exact hs)
          _ = 2 ^ n := ENNReal.rpow_one _
    _ = ENNReal.ofReal (2 * n * 2 ^ n * R) * (∫⁻ z, H z) ^ (1 / s) := by
        congr 1
        rw [show (2 : ℝ) * n * 2 ^ n * R = (2 * R * n) * 2 ^ n by ring,
          ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 * R * n by positivity),
          ENNReal.ofReal_pow (by norm_num),
          ENNReal.ofReal_ofNat]

end E3Helpers

/-- Poincaré inequality with the mean on a round ball `B(x₀, R)`, `R > 0`, in positive dimension:
`‖w - avg_B w‖_{Lˢ(B)} ≤ C(n, s) R ‖grad w‖_{Lˢ(B)}` for `1 ≤ s < ∞`. -/
theorem poincare_ball_mean {n : ℕ} (hn : 1 ≤ n) (s : ℝ) [Fact (1 ≤ s)] :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : Fin n → ℝ) (R : ℝ), 0 < R →
      ∀ w : SobolevSpace (euclidBall x₀ R) s,
        eLpNorm (fun x => w.value x -
            (volume.real (euclidBall x₀ R : Set (Fin n → ℝ)))⁻¹ *
              ∫ y in (euclidBall x₀ R : Set (Fin n → ℝ)), w.value y)
            (ENNReal.ofReal s) (volume.restrict (euclidBall x₀ R : Set (Fin n → ℝ))) ≤
          ENNReal.ofReal (C * R) * eLpNorm (⇑w.grad) (ENNReal.ofReal s)
            (volume.restrict (euclidBall x₀ R : Set (Fin n → ℝ))) := by
  have hs : 1 ≤ s := Fact.out
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨2 * n * 2 ^ n, mul_pos (mul_pos two_pos hn0) (pow_pos two_pos n),
    fun x₀ R hR w => ?_⟩
  have hB0 : volume (euclidBall x₀ R : Set (Fin n → ℝ)) ≠ 0 := (E3_volume_ball_pos x₀ hR).ne'
  have hBt : volume (euclidBall x₀ R : Set (Fin n → ℝ)) ≠ ⊤ :=
    (volume_euclidBall_lt_top x₀ hR).ne
  have: IsFiniteMeasure (volume.restrict (euclidBall x₀ R : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hBt
  have hp1 : 1 ≤ ENNReal.ofReal s := ENNReal.one_le_ofReal.2 hs
  obtain ⟨wj, fj, hfj, hT⟩ := exists_smoothOn_approx (euclidBall x₀ R) s w
  -- the inequality for each smooth approximant
  have hj : ∀ j, eLpNorm (fun x => (wj j).value x -
        (volume.real (euclidBall x₀ R : Set (Fin n → ℝ)))⁻¹ *
          ∫ y in (euclidBall x₀ R : Set (Fin n → ℝ)), (wj j).value y)
        (ENNReal.ofReal s) (volume.restrict (euclidBall x₀ R : Set (Fin n → ℝ))) ≤
      ENNReal.ofReal (2 * n * 2 ^ n * R) * eLpNorm (⇑(wj j).grad) (ENNReal.ofReal s)
        (volume.restrict (euclidBall x₀ R : Set (Fin n → ℝ))) := by
    intro j
    obtain ⟨hC, hv⟩ := hfj j
    have hfi : IntegrableOn (fj j) (euclidBall x₀ R : Set (Fin n → ℝ)) :=
      ((Lp.memLp (wj j).value).integrable hp1).congr hv
    have hg : ⇑(wj j).grad =ᵐ[volume.restrict (euclidBall x₀ R : Set (Fin n → ℝ))]
        E3_grad (fj j) := by
      refine E3_grad_ae_eq hC hv (fun i => ?_) (wj j).2
      exact IntegrableOn.locallyIntegrableOn (((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp'
        (Lp.memLp (wj j).grad)).integrable hp1)
    have e1 : (fun x => (wj j).value x -
          (volume.real (euclidBall x₀ R : Set (Fin n → ℝ)))⁻¹ *
            ∫ y in (euclidBall x₀ R : Set (Fin n → ℝ)), (wj j).value y)
        =ᵐ[volume.restrict (euclidBall x₀ R : Set (Fin n → ℝ))]
        fun x => fj j x - (volume.real (euclidBall x₀ R : Set (Fin n → ℝ)))⁻¹ *
          ∫ y in (euclidBall x₀ R : Set (Fin n → ℝ)), fj j y := by
      rw [integral_congr_ae hv]
      filter_upwards [hv] with x hx
      rw [hx]
    rw [eLpNorm_congr_ae e1, eLpNorm_congr_ae hg]
    exact E3_smooth hs hR hC hfi
  -- passage to the limit
  have hval : Filter.Tendsto (fun j => (wj j).value) Filter.atTop (nhds w.value) :=
    ((continuous_fst.comp ((WithLp.prod_continuous_ofLp _ _ _).comp
      continuous_subtype_val)).tendsto w).comp hT
  have hgrad : Filter.Tendsto (fun j => (wj j).grad) Filter.atTop (nhds w.grad) :=
    ((continuous_snd.comp ((WithLp.prod_continuous_ofLp _ _ _).comp
      continuous_subtype_val)).tendsto w).comp hT
  rw [tendsto_iff_edist_tendsto_0] at hval hgrad
  have hle : ∀ j, eLpNorm (fun x => w.value x -
        (volume.real (euclidBall x₀ R : Set (Fin n → ℝ)))⁻¹ *
          ∫ y in (euclidBall x₀ R : Set (Fin n → ℝ)), w.value y)
        (ENNReal.ofReal s) (volume.restrict (euclidBall x₀ R : Set (Fin n → ℝ))) ≤
      ENNReal.ofReal (2 * n * 2 ^ n * R) * (eLpNorm (⇑w.grad) (ENNReal.ofReal s)
        (volume.restrict (euclidBall x₀ R : Set (Fin n → ℝ))) + edist (wj j).grad w.grad) +
        2 * edist (wj j).value w.value := by
    intro j
    have h1 := E3_mean_stable hs hB0 hBt (Lp.memLp w.value) (Lp.memLp (wj j).value)
    have h2 : eLpNorm (⇑(wj j).grad) (ENNReal.ofReal s)
          (volume.restrict (euclidBall x₀ R : Set (Fin n → ℝ))) ≤
        eLpNorm (⇑w.grad) (ENNReal.ofReal s)
          (volume.restrict (euclidBall x₀ R : Set (Fin n → ℝ))) +
          edist (wj j).grad w.grad := by
      rw [Lp.edist_def]
      calc eLpNorm (⇑(wj j).grad) (ENNReal.ofReal s)
            (volume.restrict (euclidBall x₀ R : Set (Fin n → ℝ)))
          = eLpNorm (⇑w.grad + (⇑(wj j).grad - ⇑w.grad)) (ENNReal.ofReal s)
            (volume.restrict (euclidBall x₀ R : Set (Fin n → ℝ))) := by
            rw [add_sub_cancel]
        _ ≤ _ := eLpNorm_add_le hp1
    have h3 : eLpNorm (⇑w.value - ⇑(wj j).value) (ENNReal.ofReal s)
        (volume.restrict (euclidBall x₀ R : Set (Fin n → ℝ))) = edist (wj j).value w.value := by
      rw [edist_comm, Lp.edist_def]
    rw [h3] at h1
    refine h1.trans ?_
    gcongr
    exact (hj j).trans (by gcongr)
  have hlim : Filter.Tendsto (fun j => ENNReal.ofReal (2 * n * 2 ^ n * R) *
        (eLpNorm (⇑w.grad) (ENNReal.ofReal s)
          (volume.restrict (euclidBall x₀ R : Set (Fin n → ℝ))) + edist (wj j).grad w.grad) +
        2 * edist (wj j).value w.value) Filter.atTop
      (nhds (ENNReal.ofReal (2 * n * 2 ^ n * R) * (eLpNorm (⇑w.grad) (ENNReal.ofReal s)
          (volume.restrict (euclidBall x₀ R : Set (Fin n → ℝ))) + 0) + 2 * 0)) :=
    (ENNReal.Tendsto.const_mul (tendsto_const_nhds.add hgrad)
      (Or.inr ENNReal.ofReal_ne_top)).add
      (ENNReal.Tendsto.const_mul hval (Or.inr (by simp)))
  rw [add_zero, mul_zero, add_zero] at hlim
  exact ge_of_tendsto' hlim hle

end PLaplace

end
