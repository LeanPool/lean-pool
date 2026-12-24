/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.StationaryHorizon.DZHorizon
public import LeanPool.KPZDirectedLandscape.Identification.StationaryHorizon.Projection
import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.DriftedLawsAux

/-! # Laws of Dauvergne–Zhang's stationary-horizon tuple (node SH6)

For `B` with law `dzInputLaw a` (independent two-sided Brownian motions, diffusion coefficient
`2`, strictly increasing slopes `a`), DZ's tuple `R = dzHorizon B` of (16) satisfies

* (SH6(a), U6-marg) each `R_i` is a two-sided Brownian motion with diffusion coefficient `2` and
  slope `a_i`;
* (SH6(b), U6-pair) every subtuple `(R_{φ 0}, …, R_{φ (m-1)})`, `φ` strictly increasing, has the
  law of DZ's construction with slopes `a ∘ φ`.

Proof: by `dzHorizon_eq`, `R = bar(ρ) (D⁽ᵏ⁾(ρB))` almost surely, Brownian laws are invariant under
the
reflection `ρ`, so the law of `R` is the image of SS23b's `µ^a` under `bar(ρ)`; then SS23b Lemma
3.6(ii)
(`mcLaw_map_comp`) applies. -/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace KPZIdentification.StationaryHorizon

open KPZDirectedLandscape.Brownian (brownianLaw)

/-- DZ's input law: independent two-sided Brownian motions `B_i` with diffusion coefficient `2`
(DZ's convention, dz 712–714) and slopes `a_i`. -/
@[expose] noncomputable def dzInputLaw {k : ℕ} (a : Fin k → ℝ) : Measure (Fin k → C(ℝ, ℝ)) :=
  Measure.pi fun i => (brownianLaw 2 (a i) : Measure C(ℝ, ℝ))

instance {k : ℕ} (a : Fin k → ℝ) : IsProbabilityMeasure (dzInputLaw a) := by
  unfold dzInputLaw; infer_instance

theorem map_reflectPath_bmLaw {v : ℝ≥0} (hv : 0 < v) (m : ℝ) :
    (bmLaw v m).map reflectPath = bmLaw v m := by
  have h := PathLaws.is_two_sided_brownian_with_drift_rescale_provider (bmLaw v m) id v m
    (isBM_id_bmLaw hv) (-1) (-1) (by norm_num) (by norm_num)
  have hfun : (fun f : C(ℝ, ℝ) => PathLaws.rescaleBrownianPath (-1) (-1) (id f)) = reflectPath := by
    funext f; ext t; simp [PathLaws.rescaleBrownianPath, reflectPath_apply]
  rw [hfun] at h
  norm_num at h
  exact ((isBM_iff_map_eq hv).1 h).2

theorem map_reflectCenter_bmLaw {v : ℝ≥0} (hv : 0 < v) (m : ℝ) :
    (bmLaw v m).map reflectCenter = bmLaw v m := by
  conv_rhs => rw [← map_reflectPath_bmLaw hv m]
  refine Measure.map_congr ?_
  filter_upwards [ae_bmLaw_zero hv] with f hf
  ext t
  simp [reflectCenter_apply, reflectPath_apply, hf]

theorem map_reflect_pi {v : ℝ≥0} (hv : 0 < v) {k : ℕ} (a : Fin k → ℝ) :
    (Measure.pi fun i => bmLaw v (a i)).map (fun B j => reflectPath (B j)) =
      Measure.pi fun i => bmLaw v (a i) := by
  rw [Measure.pi_map_pi (fun _ => measurable_reflectPath.aemeasurable)]
  simp only [map_reflectPath_bmLaw hv]

theorem measurable_reflect_pi {k : ℕ} :
    Measurable (fun (B : Fin k → C(ℝ, ℝ)) j => reflectPath (B j)) :=
  measurable_pi_iff.2 fun j => measurable_reflectPath.comp (measurable_pi_apply j)

theorem measurable_reflectCenter_pi {k : ℕ} :
    Measurable (fun (η : Fin k → C(ℝ, ℝ)) j => reflectCenter (η j)) :=
  measurable_pi_iff.2 fun j => measurable_reflectCenter.comp (measurable_pi_apply j)

/-- Almost surely, DZ's tuple is the recentered reflection of the multiclass queue tuple. -/
theorem ae_dzHorizon_eq {v : ℝ≥0} (hv : 0 < v) {k : ℕ} {a : Fin k → ℝ} (ha : StrictMono a) :
    ∀ᵐ B ∂(Measure.pi fun i => bmLaw v (a i)), dzHorizon B =
      fun i => reflectCenter (multiclassMap k (fun j => reflectPath (B j)) i) := by
  have hmp : MeasurePreserving (fun (B : Fin k → C(ℝ, ℝ)) j => reflectPath (B j))
      (Measure.pi fun i => bmLaw v (a i)) (Measure.pi fun i => bmLaw v (a i)) :=
    ⟨measurable_reflect_pi, map_reflect_pi hv a⟩
  filter_upwards [hmp.quasiMeasurePreserving.ae (ae_pi_hasSlope hv a)] with B hB
  funext i
  exact dzHorizon_eq B a ha hB i

theorem aemeasurable_dzHorizon {v : ℝ≥0} (hv : 0 < v) {k : ℕ} {a : Fin k → ℝ}
    (ha : StrictMono a) :
    AEMeasurable (dzHorizon (k := k)) (Measure.pi fun i => bmLaw v (a i)) :=
  ⟨_, measurable_reflectCenter_pi.comp ((measurable_multiclassMap k).comp measurable_reflect_pi),
    ae_dzHorizon_eq hv ha⟩

/-- The law of DZ's tuple is the image of `µ^a` under the recentered reflection. -/
theorem map_dzHorizon {v : ℝ≥0} (hv : 0 < v) {k : ℕ} {a : Fin k → ℝ} (ha : StrictMono a) :
    (Measure.pi fun i => bmLaw v (a i)).map dzHorizon =
      (mcLaw v a).map (fun η j => reflectCenter (η j)) := by
  rw [Measure.map_congr (ae_dzHorizon_eq hv ha), mcLaw,
    Measure.map_map measurable_reflectCenter_pi (measurable_multiclassMap k),
    ← map_reflect_pi hv a, Measure.map_map
      (measurable_reflectCenter_pi.comp (measurable_multiclassMap k)) measurable_reflect_pi,
    map_reflect_pi hv a]
  rfl

/-- **Node SH6(b)** (U6-pair; SS23b Lemma 3.6(ii) for DZ's tuple): for strictly increasing
slopes `a` and strictly increasing `φ`, the subtuple `(R_{φ j})_j` of DZ's tuple has the law of
DZ's tuple with slopes `a ∘ φ`. -/
theorem dzHorizon_projection {k m : ℕ} (a : Fin k → ℝ) (ha : StrictMono a) (φ : Fin m → Fin k)
    (hφ : StrictMono φ) :
    (dzInputLaw a).map (fun B j => dzHorizon B (φ j)) =
      (dzInputLaw (a ∘ φ)).map dzHorizon := by
  have hv : (0 : ℝ≥0) < 2 := by norm_num
  have hsel : Measurable (fun (R : Fin k → C(ℝ, ℝ)) j => R (φ j)) :=
    measurable_pi_iff.2 fun j => measurable_pi_apply _
  have hcomp : (fun B : Fin k → C(ℝ, ℝ) => fun j => dzHorizon B (φ j)) =
      (fun (R : Fin k → C(ℝ, ℝ)) j => R (φ j)) ∘ dzHorizon := rfl
  change (Measure.pi fun i => bmLaw 2 (a i)).map _ = (Measure.pi fun i => bmLaw 2 ((a ∘ φ) i)).map _
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hsel.aemeasurable
      (aemeasurable_dzHorizon hv ha), map_dzHorizon hv ha, map_dzHorizon hv (ha.comp hφ),
    Measure.map_map hsel measurable_reflectCenter_pi, ← mcLaw_map_comp hv ha hφ,
    Measure.map_map measurable_reflectCenter_pi hsel]
  rfl

private theorem strictMono_fin_one {α : Type*} [Preorder α] (f : Fin 1 → α) : StrictMono f :=
  fun x y hxy => absurd hxy (by rw [Subsingleton.elim x y]; exact lt_irrefl y)

/-- **Node SH6(a)** (U6-marg): for strictly increasing slopes `a`, each coordinate `R_i` of DZ's
tuple is a two-sided Brownian motion with diffusion coefficient `2` and slope `a_i`. -/
theorem dzHorizon_marginal {k : ℕ} (a : Fin k → ℝ) (ha : StrictMono a) (i : Fin k) :
    (dzInputLaw a).map (fun B => dzHorizon B i) = (brownianLaw 2 (a i) : Measure C(ℝ, ℝ)) := by
  have hv : (0 : ℝ≥0) < 2 := by norm_num
  have h1 := dzHorizon_projection a ha (fun _ : Fin 1 => i) (strictMono_fin_one _)
  have hev : Measurable (fun R : Fin 1 → C(ℝ, ℝ) => R 0) := measurable_pi_apply 0
  have hcomp : (fun B : Fin k → C(ℝ, ℝ) => dzHorizon B i) =
      (fun R : Fin 1 → C(ℝ, ℝ) => R 0) ∘ fun B j => dzHorizon B ((fun _ : Fin 1 => i) j) := rfl
  have hsel : Measurable (fun (R : Fin k → C(ℝ, ℝ)) (_ : Fin 1) => R i) :=
    measurable_pi_iff.2 fun _ => measurable_pi_apply _
  have hin : dzInputLaw a = Measure.pi fun i => bmLaw 2 (a i) := rfl
  rw [hin] at h1 ⊢
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable
      (f := fun B j => dzHorizon B ((fun _ : Fin 1 => i) j)) hev.aemeasurable
      (hsel.comp_aemeasurable (aemeasurable_dzHorizon hv ha)), h1]
  change ((Measure.pi fun _ : Fin 1 => bmLaw 2 (a i)).map dzHorizon).map _ = bmLaw 2 (a i)
  rw [map_dzHorizon hv (strictMono_fin_one _), mcLaw,
    Measure.map_map measurable_reflectCenter_pi (measurable_multiclassMap 1),
    Measure.map_map hev (measurable_reflectCenter_pi.comp (measurable_multiclassMap 1))]
  have hfun : ((fun R : Fin 1 → C(ℝ, ℝ) => R 0) ∘ (fun η j => reflectCenter (η j)) ∘
      multiclassMap 1) = reflectCenter ∘ fun Z => Z 0 := by
    funext Z
    simp [multiclassMap, iterD_zero, extSeq_of_lt]
  rw [hfun, ← Measure.map_map measurable_reflectCenter hev,
    (measurePreserving_eval (fun _ : Fin 1 => bmLaw 2 (a i)) 0).map_eq,
    map_reflectCenter_bmLaw hv]

end KPZIdentification.StationaryHorizon
