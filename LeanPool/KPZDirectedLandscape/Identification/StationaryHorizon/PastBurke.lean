/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.StationaryHorizon.DZLaws

/-! # Multiclass Brownian Burke property in Dauvergne–Zhang's convention (node SH5)

DZ's one-row queue (past convention, memo §3): `Q_W(h)(x) = sup_{z ≤ x} [h(z) + W(x) - W(z)]`,
recentered at `0`. It is the reflection of SS23b's departure map (SS23b Lemma 9.4):
`Q_W(h) - Q_W(h)(0) = bar(ρ) (D(ρh, ρW))`; we take this as the definition (`pastQueue`) and prove
the
supremum formula under the decay condition.

**SH5.** If `R` has the law of DZ's tuple (16) with slopes `a` and diffusion coefficient `v`, and
`W` is an independent two-sided Brownian motion with diffusion coefficient `v` and drift `d < a_i`
for all `i`, then `(Q_W(R_i) - Q_W(R_i)(0))_i` has the law of `R` again. This is SS23b Theorem
7.11 (`mcLaw_rowStep`) conjugated by the reflection. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace KPZIdentification.StationaryHorizon

/-- DZ's recentered one-row queue `Q_W(h) - Q_W(h)(0)`, defined through SS23b's departure map. -/
@[expose] noncomputable def pastQueue (W h : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  reflectCenter (queueD (reflectPath h) (reflectPath W))

private theorem fsup_reflect (W h : C(ℝ, ℝ)) (hd : FutureDecay (reflectPath W - reflectPath h))
    (t : ℝ) : fsup (reflectPath W - reflectPath h) t = sSup ((h - W) '' Iic (-t)) := by
  rw [fsup_apply hd]
  congr 1
  ext y
  simp only [mem_image, mem_Ici, mem_Iic, ContinuousMap.sub_apply, reflectPath_apply]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨-s, by linarith, by ring⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨-z, by linarith, by simp only [neg_neg]; ring⟩

/-- The supremum formula: `pastQueue W h x = Q_W(h)(x) - Q_W(h)(0)` with
`Q_W(h)(x) = W x + sup_{z ≤ x} (h - W)(z)`. -/
theorem pastQueue_apply {W h : C(ℝ, ℝ)} (hd : FutureDecay (reflectPath W - reflectPath h))
    (x : ℝ) :
    pastQueue W h x = (W x + sSup ((h - W) '' Iic x)) - (W 0 + sSup ((h - W) '' Iic 0)) := by
  simp only [pastQueue, reflectCenter_apply, queueD_apply, fsup_reflect W h hd, reflectPath_apply,
    neg_neg, neg_zero]
  ring

/-- The law of DZ's tuple with diffusion coefficient `v` and slopes `a`. -/
@[expose] noncomputable def horizonLaw (v : ℝ≥0) {k : ℕ} (a : Fin k → ℝ) :
    Measure (Fin k → C(ℝ, ℝ)) :=
  (Measure.pi fun i => bmLaw v (a i)).map dzHorizon

/-- Marginals of `µ^a`. -/
theorem mcLaw_map_eval {v : ℝ≥0} (hv : 0 < v) {k : ℕ} {a : Fin k → ℝ} (ha : StrictMono a)
    (i : Fin k) : (mcLaw v a).map (fun η => η i) = bmLaw v (a i) := by
  have hφ : StrictMono (fun _ : Fin 1 => i) :=
    fun x y hxy => absurd hxy (by rw [Subsingleton.elim x y]; exact lt_irrefl y)
  have h1 := mcLaw_map_comp hv ha hφ
  have hsel : Measurable (fun (η : Fin k → C(ℝ, ℝ)) (_ : Fin 1) => η i) :=
    measurable_pi_iff.2 fun _ => measurable_pi_apply _
  have hev : Measurable (fun R : Fin 1 → C(ℝ, ℝ) => R 0) := measurable_pi_apply 0
  have hcomp : (fun η : Fin k → C(ℝ, ℝ) => η i) =
      (fun R : Fin 1 → C(ℝ, ℝ) => R 0) ∘ fun (η : Fin k → C(ℝ, ℝ)) (_ : Fin 1) => η i := rfl
  rw [hcomp, ← Measure.map_map hev hsel, h1, mcLaw, Measure.map_map hev (measurable_multiclassMap
    1)]
  have hfun : (fun R : Fin 1 → C(ℝ, ℝ) => R 0) ∘ multiclassMap 1 = fun Z => Z 0 := by
    funext Z
    simp [multiclassMap, iterD_zero, extSeq_of_lt]
  rw [hfun, (measurePreserving_eval (fun j : Fin 1 => bmLaw v ((a ∘ fun _ => i) j)) 0).map_eq]
  rfl

theorem ae_mcLaw_hasSlope {v : ℝ≥0} (hv : 0 < v) {k : ℕ} {a : Fin k → ℝ} (ha : StrictMono a) :
    ∀ᵐ η ∂(mcLaw v a), ∀ i, HasSlope (η i) (a i) := by
  refine ae_all_iff.2 fun i => ?_
  have hqmp : QuasiMeasurePreserving (fun η : Fin k → C(ℝ, ℝ) => η i) (mcLaw v a)
      (bmLaw v (a i)) :=
    ⟨(measurable_pi_apply i).aemeasurable, (mcLaw_map_eval hv ha i).absolutelyContinuous⟩
  exact hqmp.ae (ae_bmLaw_hasSlope hv)

/-- **Node SH5** (multiclass Brownian Burke, DZ convention; SS23b Theorem 7.11 reflected). -/
theorem horizonLaw_pastQueue {v : ℝ≥0} (hv : 0 < v) {k : ℕ} {a : Fin k → ℝ} (ha : StrictMono a)
    {d : ℝ} (hd : ∀ i, d < a i) :
    ((bmLaw v d).prod (horizonLaw v a)).map (fun p i => pastQueue p.1 (p.2 i)) =
      horizonLaw v a := by
  have hF : Measurable (fun (p : C(ℝ, ℝ) × (Fin k → C(ℝ, ℝ))) i => pastQueue p.1 (p.2 i)) := by
    refine measurable_pi_iff.2 fun i => ?_
    have hpair : Measurable (fun p : C(ℝ, ℝ) × (Fin k → C(ℝ, ℝ)) =>
        (reflectPath (p.2 i), reflectPath p.1)) :=
      (measurable_reflectPath.comp ((measurable_pi_apply i).comp measurable_snd)).prodMk
        (measurable_reflectPath.comp measurable_fst)
    exact measurable_reflectCenter.comp (measurable_queueD.comp hpair)
  have hC := measurable_reflectCenter_pi (k := k)
  have hρ : Measurable (Prod.map reflectPath (id : (Fin k → C(ℝ, ℝ)) → _)) :=
    measurable_reflectPath.prodMap measurable_id
  rw [horizonLaw, map_dzHorizon hv ha, ← Measure.map_id (μ := bmLaw v d),
    Measure.map_prod_map _ _ measurable_id hC, Measure.map_map hF (measurable_id.prodMap hC)]
  -- Reflect the driving path and use Theorem 7.11.
  conv_rhs => rw [← mcLaw_rowStep hv ha (a := d) hd, ← map_reflectPath_bmLaw hv d,
    ← Measure.map_id (μ := mcLaw v a), Measure.map_prod_map _ _ measurable_reflectPath
      measurable_id, Measure.map_map (measurable_rowStep k) hρ, Measure.map_map hC
      ((measurable_rowStep k).comp hρ)]
  refine Measure.map_congr ?_
  have h1 : ∀ᵐ p ∂((bmLaw v d).prod (mcLaw v a)), HasSlope (reflectPath p.1) d :=
    Measure.quasiMeasurePreserving_fst.ae
      ((MeasurePreserving.quasiMeasurePreserving ⟨measurable_reflectPath,
        map_reflectPath_bmLaw hv d⟩).ae (ae_bmLaw_hasSlope hv))
  have h2 : ∀ᵐ p ∂((bmLaw v d).prod (mcLaw v a)), ∀ i, HasSlope (p.2 i) (a i) :=
    Measure.quasiMeasurePreserving_snd.ae (ae_mcLaw_hasSlope hv ha)
  filter_upwards [h1, h2] with p hp1 hp2
  funext i
  have hdec : FutureDecay (reflectPath p.1 - p.2 i) := (hp2 i).futureDecay_sub hp1 (hd i)
  have hρρ : reflectPath (reflectCenter (p.2 i)) = p.2 i + ContinuousMap.const ℝ (-(p.2 i 0)) := by
    ext t; simp [reflectPath_apply, reflectCenter_apply]; ring
  simp only [Function.comp_apply, Prod.map, id, pastQueue, rowStep, hρρ]
  rw [queueD_add_const_left _ _ _ hdec]

end KPZIdentification.StationaryHorizon
