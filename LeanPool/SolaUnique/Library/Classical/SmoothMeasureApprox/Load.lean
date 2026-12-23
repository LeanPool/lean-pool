/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Classical.SmoothMeasureApprox.Bounded
public import LeanPool.SolaUnique.Library.Classical.SmoothMeasureApprox.Budget
public import LeanPool.SolaUnique.Library.Classical.DualSeparation.Closure
public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
public import LeanPool.SolaUnique.Library.Sobolev.WeakCompactness.Reflexive
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.BoundedPoincare
public import LeanPool.SolaUnique.Frozen.Basic.ProblemCarrier
public import LeanPool.SolaUnique.Frozen.Measure.ProblemIsSmoothTest
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import LeanPool.SolaUnique.Library.Common.Sobolev.DualLoads
public import LeanPool.SolaUnique.Library.Common.Sobolev.MeasureBasics

/-!
# Smooth densities of measure loads

`PLaplace.exists_smooth_density_of_measure_load`: on a bounded open `Ω ⊆ ℝⁿ` with `1 < p`, if a
finite signed measure `μ` on `Ω` and `ℓ ∈ (W^{1,p}_0(Ω))′` agree on the smooth tests, then for
every `ε > 0` one smooth test `f` has `∫_Ω |f| ≤ |μ|(Ω)` and `|∫_Ω f w - ℓ w| ≤ ε ‖Dw‖_{Lᵖ(Ω)}`
for every `w ∈ W^{1,p}_0(Ω)`.

Proof. Write `M = |μ|(Ω)`.

1. If `M = 0`, `ℓ` vanishes on the classes of the smooth tests (`|∫ φ dμ| ≤ ‖φ‖_∞ M`), hence on
   their span and, by continuity, on its closure `W^{1,p}_0(Ω)` (`Y3_eq_zero_of_generators`);
   `f = 0` works.
2. If `M > 0`, the loads `w ↦ ∫_Ω f w` of the smooth tests `f` with `∫_Ω |f| ≤ M` are continuous
   (`exists_dual_of_smooth_load`, by `L¹ ≤ C Lᵖ` on the finite-measure set `Ω`) and form a
   nonempty convex set
   `Y3_loads Ω p M`. By the dual closure criterion (with completeness of the Sobolev graph and
   reflexivity), `ℓ` is in its closure once `ℓ v ≤ M ‖v‖_∞` for every `v` (in `EReal`), the right
   side being the supremum of the loads evaluated at `v`. For `‖v‖_∞ = A < ∞`, bounded smooth
   approximation gives smooth tests
   `φ_k`, `|φ_k| ≤ A`, with classes `w_k → v`, so `ℓ v = lim ∫ φ_k dμ ≤ A M`
   (`Y3_le_of_ae_le`).
3. A load `F` with `‖F - ℓ‖ ≤ ε / K` (`Y3_exists_near`), where `‖w‖ ≤ K ‖Dw‖` with
   `K = 1 + C_{E5}` from the bounded-open Poincaré inequality (`Y3_norm_le_grad`), concludes.
-/

public section

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace PLaplace

section Y3Helpers

/-- A linear combination of Dirichlet smooth tests is a Dirichlet smooth test. -/
theorem Y3_isSmoothTest_lincomb {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {f g : (Fin n → ℝ) → ℝ} (hf : Problem.dirichlet.IsSmoothTest Ω f)
    (hg : Problem.dirichlet.IsSmoothTest Ω g) (a b : ℝ) :
    Problem.dirichlet.IsSmoothTest Ω (fun x => a * f x + b * g x) := by
  obtain ⟨hf1, hf2, hf3⟩ := hf
  obtain ⟨hg1, hg2, hg3⟩ := hg
  have h2f : HasCompactSupport (fun x => a * f x) :=
    HasCompactSupport.mul_left (f := fun _ => a) hf2
  have h2g : HasCompactSupport (fun x => b * g x) :=
    HasCompactSupport.mul_left (f := fun _ => b) hg2
  refine ⟨(contDiff_const.mul hf1).add (contDiff_const.mul hg1), h2f.add h2g, ?_⟩
  refine (tsupport_add (fun x => a * f x) (fun x => b * g x)).trans (Set.union_subset ?_ ?_)
  · exact (tsupport_mul_subset_right (f := fun _ => a)).trans hf3
  · exact (tsupport_mul_subset_right (f := fun _ => b)).trans hg3

/-- A Dirichlet smooth test is integrable on `Ω`. -/
theorem Y3_integrable {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hf : Problem.dirichlet.IsSmoothTest Ω f) :
    Integrable f (volume.restrict (Ω : Set (Fin n → ℝ))) :=
  (hf.1.continuous.integrable_of_hasCompactSupport hf.2.1).restrict

/-- The graph norm of a Sobolev element is at most the sum of its value and gradient norms. -/
theorem Y3_norm_le_add {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (w : SobolevSpace Ω p) : ‖w‖ ≤ ‖w.value‖ + ‖w.grad‖ := by
  set u0 : Lp ℝ (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) := 0
  set G0 : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
    (volume.restrict (Ω : Set (Fin n → ℝ))) := 0
  have h : w.1 = WithLp.toLp (ENNReal.ofReal p) (w.value, G0) +
      WithLp.toLp (ENNReal.ofReal p) (u0, w.grad) := by
    rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add]
    rfl
  calc ‖w‖ = ‖w.1‖ := rfl
    _ ≤ ‖WithLp.toLp (ENNReal.ofReal p) (w.value, G0)‖ +
        ‖WithLp.toLp (ENNReal.ofReal p) (u0, w.grad)‖ := by
      rw [h]
      exact norm_add_le _ _
    _ = ‖w.value‖ + ‖w.grad‖ := by rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd]

/-- The vector-measure integral of a function bounded by `A` against a signed measure `μ` is at
most `A |μ|(X)` in absolute value. -/
theorem Y3_abs_vintegral_le {X : Type*} [MeasurableSpace X] (μ : SignedMeasure X)
    (φ : X → ℝ) (A : ℝ) (hA : ∀ x, |φ x| ≤ A) :
    |∫ᵛ x, φ x ∂<•μ| ≤ A * μ.totalVariation.real Set.univ := by
  have h := VectorMeasure.norm_integral_le_integral_norm (f := φ)
    (B := (ContinuousLinearMap.lsmul ℝ ℝ).flip) (μ := μ)
  rw [← SignedMeasure.totalVariation_eq_variation] at h
  have hB : ‖((ContinuousLinearMap.lsmul ℝ ℝ).flip : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ 1 := by
    rw [ContinuousLinearMap.opNorm_flip]
    exact ContinuousLinearMap.opNorm_lsmul_le
  have hI : ∫ x, ‖φ x‖ ∂μ.totalVariation ≤ A * μ.totalVariation.real Set.univ := by
    calc ∫ x, ‖φ x‖ ∂μ.totalVariation ≤ ∫ _, A ∂μ.totalVariation :=
          integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg _) (integrable_const A)
            (ae_of_all _ fun x => (Real.norm_eq_abs (φ x)).le.trans (hA x))
      _ = A * μ.totalVariation.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
  have hI0 : 0 ≤ ∫ x, ‖φ x‖ ∂μ.totalVariation := integral_nonneg fun x => norm_nonneg _
  rw [← Real.norm_eq_abs]
  calc _ ≤ _ := h
    _ ≤ 1 * ∫ x, ‖φ x‖ ∂μ.totalVariation := mul_le_mul_of_nonneg_right hB hI0
    _ ≤ A * μ.totalVariation.real Set.univ := by
      rw [one_mul]
      exact hI

/-- A continuous functional on `W^{1,p}_0(Ω)` vanishing on the classes of the smooth tests
vanishes. -/
theorem Y3_eq_zero_of_generators {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {p : ℝ}
    [Fact (1 ≤ p)] (ℓ : StrongDual ℝ (zeroTraceSubspace Ω p))
    (h : ∀ w : zeroTraceSubspace Ω p, (∃ φ : (Fin n → ℝ) → ℝ,
      ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) ∧
      (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ ∧
      (fun x => WithLp.ofLp ((w : SobolevSpace Ω p).grad x))
        =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x i => fderiv ℝ φ x (Pi.single i 1)) →
      ℓ w = 0) :
    ℓ = 0 := by
  set S : Set (SobolevSpace Ω p) := {w : SobolevSpace Ω p | ∃ φ : (Fin n → ℝ) → ℝ,
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) ∧
    w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ ∧
    (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x i => fderiv ℝ φ x (Pi.single i 1)} with hS_def
  have hle : ∀ u ∈ Submodule.span ℝ S, u ∈ zeroTraceSubspace Ω p := fun u hu =>
    Submodule.le_topologicalClosure _ hu
  have hspan : ∀ u ∈ Submodule.span ℝ S, ∀ hu : u ∈ zeroTraceSubspace Ω p,
      ℓ ⟨u, hu⟩ = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx => exact fun hx' => h ⟨x, hx'⟩ hx
    | zero => exact fun _ => map_zero ℓ
    | add x y hx hy ihx ihy =>
      intro hxy
      have e : (⟨x + y, hxy⟩ : zeroTraceSubspace Ω p) = ⟨x, hle x hx⟩ + ⟨y, hle y hy⟩ := rfl
      rw [e, map_add, ihx (hle x hx), ihy (hle y hy), add_zero]
    | smul c x hx ihx =>
      intro hcx
      have e : (⟨c • x, hcx⟩ : zeroTraceSubspace Ω p) = c • ⟨x, hle x hx⟩ := rfl
      rw [e, map_smul, ihx (hle x hx), smul_zero]
  ext v
  change ℓ v = 0
  have hv : (v : SobolevSpace Ω p) ∈ closure (Submodule.span ℝ S : Set (SobolevSpace Ω p)) := by
    rw [← Submodule.topologicalClosure_coe]
    exact v.2
  have hmem : v ∈ closure {w : zeroTraceSubspace Ω p | ℓ w = 0} := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨b, hb, hvb⟩ := Metric.mem_closure_iff.1 hv ε hε
    exact ⟨⟨b, hle b hb⟩, hspan b hb _, hvb⟩
  exact (isClosed_eq ℓ.continuous continuous_const).closure_subset hmem

/-- The loads `w ↦ ∫_Ω f w` on `W^{1,p}_0(Ω)` of the Dirichlet smooth tests `f` with
`∫_Ω |f| ≤ M`. -/
def Y3_loads {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ) [Fact (1 ≤ p)]
    (M : ℝ) : Set (StrongDual ℝ (zeroTraceSubspace Ω p)) :=
  {F | ∃ f : (Fin n → ℝ) → ℝ, Problem.dirichlet.IsSmoothTest Ω f ∧
    ∫ x in (Ω : Set (Fin n → ℝ)), |f x| ≤ M ∧
    ∀ w : zeroTraceSubspace Ω p,
      F w = ∫ x in (Ω : Set (Fin n → ℝ)), f x * (w : SobolevSpace Ω p).value x}

/-- For `M ≥ 0` the zero load is a load of mass at most `M`. -/
theorem Y3_loads_nonempty {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (p : ℝ)
    [Fact (1 ≤ p)] {M : ℝ} (hM : 0 ≤ M) : (Y3_loads Ω p M).Nonempty :=
  ⟨0, 0, isSmoothTest_zero Problem.dirichlet Ω, by simpa using hM, fun w => by simp⟩

/-- The loads of mass at most `M` form a convex set. -/
theorem Y3_convex_loads {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    (hΩ : volume (Ω : Set (Fin n → ℝ)) ≠ ⊤) (p : ℝ) [Fact (1 ≤ p)] (M : ℝ) :
    Convex ℝ (Y3_loads Ω p M) := by
  rintro F ⟨f, hf, hfM, hF⟩ G ⟨g, hg, hgM, hG⟩ a b ha hb hab
  refine ⟨fun x => a * f x + b * g x, Y3_isSmoothTest_lincomb hf hg a b, ?_, fun w => ?_⟩
  · have hfi := (Y3_integrable hf).abs.const_mul a
    have hgi := (Y3_integrable hg).abs.const_mul b
    calc ∫ x in (Ω : Set (Fin n → ℝ)), |a * f x + b * g x|
        ≤ ∫ x in (Ω : Set (Fin n → ℝ)), (a * |f x| + b * |g x|) :=
          integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _) (hfi.add hgi)
            (ae_of_all _ fun x => by
              calc |a * f x + b * g x| ≤ |a * f x| + |b * g x| := abs_add_le _ _
                _ = a * |f x| + b * |g x| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
      _ = a * (∫ x in (Ω : Set (Fin n → ℝ)), |f x|) +
            b * ∫ x in (Ω : Set (Fin n → ℝ)), |g x| := by
          rw [integral_add hfi hgi, integral_const_mul, integral_const_mul]
      _ ≤ a * M + b * M :=
          add_le_add (mul_le_mul_of_nonneg_left hfM ha) (mul_le_mul_of_nonneg_left hgM hb)
      _ = M := by rw [← add_mul, hab, one_mul]
  · have hfi := (integrable_smooth_load_mul hΩ hf (w : SobolevSpace Ω p).value).const_mul a
    have hgi := (integrable_smooth_load_mul hΩ hg (w : SobolevSpace Ω p).value).const_mul b
    have e : (a • F + b • G) w = a * F w + b * G w := rfl
    rw [e, hF w, hG w, ← integral_const_mul, ← integral_const_mul, ← integral_add hfi hgi]
    congr 1
    funext x
    ring

/-- If `ℓ` agrees with `μ` on the smooth tests and `|v| ≤ A` almost everywhere, then
`ℓ v ≤ A |μ|(Ω)`. -/
theorem Y3_le_of_ae_le {n : ℕ} [NeZero n]
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ p)] (μ : SignedMeasure (Problem.dirichlet.carrier Ω))
    (ℓ : StrongDual ℝ (zeroTraceSubspace Ω p))
    (hℓ : ∀ (φ : (Fin n → ℝ) → ℝ) (w : zeroTraceSubspace Ω p),
      Problem.dirichlet.IsSmoothTest Ω φ →
      (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ →
      (fun x => WithLp.ofLp ((w : SobolevSpace Ω p).grad x))
        =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x i => fderiv ℝ φ x (Pi.single i 1)) →
      ℓ w = ∫ᵛ x, φ x ∂<•μ)
    (v : zeroTraceSubspace Ω p) (A : NNReal)
    (hA : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
      |(v : SobolevSpace Ω p).value x| ≤ (A : ℝ)) :
    ℓ v ≤ A * μ.totalVariation.real Set.univ := by
  obtain ⟨φ, w, hφw, hwv, hφA⟩ := exists_bounded_smooth_approx Ω hΩb hp v A hA
  have h1 : Tendsto (fun k => ℓ (w k)) atTop (𝓝 (ℓ v)) := (ℓ.continuous.tendsto v).comp hwv
  refine le_of_tendsto' h1 fun k => ?_
  rw [hℓ (φ k) (w k) (hφw k).1 (hφw k).2.1 (hφw k).2.2]
  exact (le_abs_self _).trans (Y3_abs_vintegral_le μ (fun x => φ k x) A fun x => hφA k x)

/-- If `ℓ` agrees with `μ` on the smooth tests and `|μ|(Ω) > 0`, then `ℓ v` is at most the
supremum of the loads of mass at most `|μ|(Ω)` at `v`. -/
theorem Y3_eval_le_iSup {n : ℕ} [NeZero n]
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ p)] (μ : SignedMeasure (Problem.dirichlet.carrier Ω))
    (ℓ : StrongDual ℝ (zeroTraceSubspace Ω p))
    (hℓ : ∀ (φ : (Fin n → ℝ) → ℝ) (w : zeroTraceSubspace Ω p),
      Problem.dirichlet.IsSmoothTest Ω φ →
      (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ →
      (fun x => WithLp.ofLp ((w : SobolevSpace Ω p).grad x))
        =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x i => fderiv ℝ φ x (Pi.single i 1)) →
      ℓ w = ∫ᵛ x, φ x ∂<•μ)
    (hM : 0 < μ.totalVariation.real Set.univ) (v : zeroTraceSubspace Ω p) :
    ((ℓ v : ℝ) : EReal) ≤ ⨆ F : Y3_loads Ω p (μ.totalVariation.real Set.univ),
      ((F : StrongDual ℝ (zeroTraceSubspace Ω p)) v : EReal) := by
  have hΩfin : volume (Ω : Set (Fin n → ℝ)) ≠ ⊤ := hΩb.measure_lt_top.ne
  set M' : NNReal := ⟨μ.totalVariation.real Set.univ, hM.le⟩ with hM'_def
  have hM'pos : 0 < M' := NNReal.coe_pos.1 hM
  set e := essSup (fun x => ENNReal.ofReal |(v : SobolevSpace Ω p).value x|)
    (volume.restrict (Ω : Set (Fin n → ℝ))) with he_def
  have hle : ((ℓ v : ℝ) : EReal) ≤ (((M' : ℝ≥0∞) * e : ℝ≥0∞) : EReal) := by
    by_cases he : e = ⊤
    · have hM'0 : (M' : ℝ≥0∞) ≠ 0 := by exact_mod_cast hM'pos.ne'
      rw [he, ENNReal.mul_top hM'0, EReal.coe_ennreal_top]
      exact le_top
    have hA : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))),
        |(v : SobolevSpace Ω p).value x| ≤ ((e.toNNReal : NNReal) : ℝ) :=
      (ENNReal.ae_le_essSup (fun x => ENNReal.ofReal |(v : SobolevSpace Ω p).value x|)).mono
        fun x hx => (ENNReal.ofReal_le_iff_le_toReal he).1 hx
    have h1 : ℓ v ≤ (M' : ℝ) * e.toReal := by
      rw [mul_comm]
      exact Y3_le_of_ae_le Ω hΩb hp μ ℓ hℓ v e.toNNReal hA
    have hMe : (M' : ℝ≥0∞) * e = ENNReal.ofReal ((M' : ℝ) * e.toReal) := by
      rw [ENNReal.ofReal_mul M'.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_toReal he]
    rw [hMe, EReal.coe_ennreal_ofReal]
    exact EReal.coe_le_coe_iff.2 (h1.trans (le_max_left _ _))
  refine hle.trans ((iSup_smooth_budget_eq Ω hΩb hp v M' hM'pos).symm.le.trans ?_)
  refine iSup_le fun g => ?_
  obtain ⟨F, hF⟩ := exists_dual_of_smooth_load hΩfin p g.2.1
  exact le_iSup_of_le (⟨F, g.1, g.2.1, g.2.2, hF⟩ : Y3_loads Ω p (μ.totalVariation.real Set.univ))
    (le_of_eq (congrArg (fun r : ℝ => (r : EReal)) (hF v).symm))

/-- If `ℓ` agrees with `μ` on the smooth tests and `|μ|(Ω) > 0`, then `ℓ` lies in the norm
closure of the loads of mass at most `|μ|(Ω)`. -/
theorem Y3_mem_closure {n : ℕ} [NeZero n]
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ p)] (μ : SignedMeasure (Problem.dirichlet.carrier Ω))
    (ℓ : StrongDual ℝ (zeroTraceSubspace Ω p))
    (hℓ : ∀ (φ : (Fin n → ℝ) → ℝ) (w : zeroTraceSubspace Ω p),
      Problem.dirichlet.IsSmoothTest Ω φ →
      (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ →
      (fun x => WithLp.ofLp ((w : SobolevSpace Ω p).grad x))
        =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x i => fderiv ℝ φ x (Pi.single i 1)) →
      ℓ w = ∫ᵛ x, φ x ∂<•μ)
    (hM : 0 < μ.totalVariation.real Set.univ) :
    ℓ ∈ closure (Y3_loads Ω p (μ.totalVariation.real Set.univ)) := by
  have hΩfin : volume (Ω : Set (Fin n → ℝ)) ≠ ⊤ := hΩb.measure_lt_top.ne
  -- binding the normed structure of `W^{1,p}_0(Ω)` locally keeps instance search short
  let iN : NormedAddCommGroup (zeroTraceSubspace Ω p) := inferInstance
  let iS : NormedSpace ℝ (zeroTraceSubspace Ω p) := inferInstance
  have hE := reflexive_w1pZero Ω p hp
  exact (mem_dual_closure_iff_eval_le_iSup hE _ (Y3_loads_nonempty Ω p hM.le)
    (Y3_convex_loads hΩfin p _) ℓ).2 (Y3_eval_le_iSup Ω hΩb hp μ ℓ hℓ hM)

/-- A functional in the norm closure of a set `S` of functionals is, for every `δ > 0`, within
`δ ‖w‖` at every `w` of some element of `S`. -/
theorem Y3_exists_near {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (StrongDual ℝ E)} {ℓ : StrongDual ℝ E} (h : ℓ ∈ closure S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F ∈ S, ∀ w : E, |F w - ℓ w| ≤ δ * ‖w‖ := by
  obtain ⟨F, hF, hdist⟩ := (Metric.mem_closure_iff (α := StrongDual ℝ E)).1 h δ hδ
  refine ⟨F, hF, fun w => ?_⟩
  have hFl : ‖F - ℓ‖ ≤ δ := by
    rw [← dist_eq_norm, dist_comm]
    exact hdist.le
  have e : (F - ℓ) w = F w - ℓ w := rfl
  calc |F w - ℓ w| = ‖(F - ℓ) w‖ := by rw [e, Real.norm_eq_abs]
    _ ≤ ‖F - ℓ‖ * ‖w‖ := (F - ℓ).le_opNorm w
    _ ≤ δ * ‖w‖ := mul_le_mul_of_nonneg_right hFl (norm_nonneg _)

/-- On a bounded open set, the graph norm on `W^{1,p}_0(Ω)` is controlled by the gradient norm. -/
theorem Y3_norm_le_grad {n : ℕ} [NeZero n] (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] :
    ∃ K : ℝ, 0 < K ∧ ∀ w : zeroTraceSubspace Ω p,
      ‖w‖ ≤ K * ‖(w : SobolevSpace Ω p).grad‖ := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  obtain ⟨CP, hCP⟩ := norm_le_grad_of_memW10_boundedOpen hn p Ω hΩb
  refine ⟨1 + CP, by positivity, fun w => ?_⟩
  have h2 : ‖(w : SobolevSpace Ω p).value‖ ≤ CP * ‖(w : SobolevSpace Ω p).grad‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    calc _ ≤ ((CP : ℝ≥0∞) * eLpNorm (⇑(w : SobolevSpace Ω p).grad) (ENNReal.ofReal p)
          (volume.restrict (Ω : Set (Fin n → ℝ)))).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top _))
          (hCP w)
      _ = _ := by rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
  calc ‖w‖ = ‖(w : SobolevSpace Ω p)‖ := rfl
    _ ≤ ‖(w : SobolevSpace Ω p).value‖ + ‖(w : SobolevSpace Ω p).grad‖ := Y3_norm_le_add _
    _ ≤ CP * ‖(w : SobolevSpace Ω p).grad‖ + ‖(w : SobolevSpace Ω p).grad‖ := by linarith
    _ = (1 + (CP : ℝ)) * ‖(w : SobolevSpace Ω p).grad‖ := by ring

/-- If `ℓ` agrees with `μ` on the smooth tests and `|μ|(Ω) = 0`, then `ℓ = 0`. -/
theorem Y3_eq_zero_of_totalVariation {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] (μ : SignedMeasure (Problem.dirichlet.carrier Ω))
    (ℓ : StrongDual ℝ (zeroTraceSubspace Ω p))
    (hℓ : ∀ (φ : (Fin n → ℝ) → ℝ) (w : zeroTraceSubspace Ω p),
      Problem.dirichlet.IsSmoothTest Ω φ →
      (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ →
      (fun x => WithLp.ofLp ((w : SobolevSpace Ω p).grad x))
        =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x i => fderiv ℝ φ x (Pi.single i 1)) →
      ℓ w = ∫ᵛ x, φ x ∂<•μ)
    (hM : μ.totalVariation.real Set.univ = 0) : ℓ = 0 := by
  refine Y3_eq_zero_of_generators ℓ fun w ⟨φ, hφ1, hφ2, hφ3, hv, hg⟩ => ?_
  rw [hℓ φ w ⟨hφ1, hφ2, hφ3⟩ hv hg]
  obtain ⟨B, hB⟩ := hφ1.continuous.bounded_above_of_compact_support hφ2
  have h := Y3_abs_vintegral_le μ (fun x => φ x) B fun x => by
    rw [← Real.norm_eq_abs]
    exact hB x
  rw [hM, mul_zero] at h
  exact abs_nonpos_iff.1 h

end Y3Helpers

/-- If a finite signed measure `μ` on `Ω` and `ℓ ∈ (W^{1,p}_0(Ω))′` agree on the smooth tests,
then for every `ε > 0` there is one smooth test `f` with `∫_Ω |f| ≤ |μ|(Ω)` and
`|∫_Ω f w - ℓ w| ≤ ε ‖Dw‖_{Lᵖ(Ω)}` for every `w ∈ W^{1,p}_0(Ω)`. -/
theorem exists_smooth_density_of_measure_load {n : ℕ} [NeZero n]
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ p)] (μ : SignedMeasure (Problem.dirichlet.carrier Ω))
    (ℓ : StrongDual ℝ (zeroTraceSubspace Ω p))
    (hℓ : ∀ (φ : (Fin n → ℝ) → ℝ) (w : zeroTraceSubspace Ω p),
      Problem.dirichlet.IsSmoothTest Ω φ →
      (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ →
      (fun x => WithLp.ofLp ((w : SobolevSpace Ω p).grad x))
        =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x i => fderiv ℝ φ x (Pi.single i 1)) →
      ℓ w = ∫ᵛ x, φ x ∂<•μ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ f : (Fin n → ℝ) → ℝ, Problem.dirichlet.IsSmoothTest Ω f ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), |f x| ≤ μ.totalVariation.real Set.univ ∧
      ∀ w : zeroTraceSubspace Ω p,
        |(∫ x in (Ω : Set (Fin n → ℝ)), f x * (w : SobolevSpace Ω p).value x) - ℓ w| ≤
          ε * ‖(w : SobolevSpace Ω p).grad‖ := by
  obtain ⟨K, hK0, hK⟩ := Y3_norm_le_grad Ω hΩb p
  have hM0 : 0 ≤ μ.totalVariation.real Set.univ := measureReal_nonneg
  rcases hM0.eq_or_lt with hM | hM
  · -- `|μ|(Ω) = 0`: `ℓ = 0`, and `f = 0` works
    have hℓ0 := Y3_eq_zero_of_totalVariation μ ℓ hℓ hM.symm
    refine ⟨0, isSmoothTest_zero Problem.dirichlet Ω, ?_, fun w => ?_⟩
    · simp only [Pi.zero_apply, abs_zero, integral_zero]
      exact hM0
    · have e0 : (0 : StrongDual ℝ (zeroTraceSubspace Ω p)) w = 0 := rfl
      rw [hℓ0, e0]
      simp only [Pi.zero_apply, zero_mul, integral_zero, sub_zero, abs_zero]
      positivity
  · -- a load within `ε / K` of `ℓ` in the dual norm; the normed structure of
    -- `W^{1,p}_0(Ω)` is bound locally to keep instance search short
    let iN : NormedAddCommGroup (zeroTraceSubspace Ω p) := inferInstance
    let iS : NormedSpace ℝ (zeroTraceSubspace Ω p) := inferInstance
    have hδ : 0 < ε / K := div_pos hε hK0
    obtain ⟨F, ⟨f, hf, hfM, hF⟩, hFw⟩ := Y3_exists_near (Y3_mem_closure Ω hΩb hp μ ℓ hℓ hM) hδ
    refine ⟨f, hf, hfM, fun w => ?_⟩
    rw [← hF w]
    calc |F w - ℓ w| ≤ ε / K * ‖w‖ := hFw w
      _ ≤ ε / K * (K * ‖(w : SobolevSpace Ω p).grad‖) :=
          mul_le_mul_of_nonneg_left (hK w) hδ.le
      _ = ε * ‖(w : SobolevSpace Ω p).grad‖ := by
          rw [← mul_assoc, div_mul_cancel₀ _ hK0.ne']

end PLaplace

end
