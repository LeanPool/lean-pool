/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HitLimit.Measures
public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.FreeFactors.RootFactors
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.FreeFactors.CompactContinuum
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.Floor

/-! Tonelli on successful hits and measurability of the tagged factors. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

theorem packedHitTail_lintegral_hitPoint {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    (H : ℝ → Ω → Option (ℝ × ℝ))
    (hH : ∀ {V : Type} [MeasurableSpace V] (G : HitPoint → V), Measurable G →
      ∀ b : V, Measurable (fun p : ℝ × Ω => ((H p.1 p.2).map (fun q => G (p.1, q))).getD b))
    (F : HitPoint → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p, F p ∂hitPointMeasure ν H) =
      ∫⁻ p : ℝ × Ω, ((H p.1 p.2).map (fun q => F (p.1, q))).getD 0 ∂volume.prod ν := by
  let s : Set (ℝ × Ω) := {p | (H p.1 p.2).isSome}
  let f (p : ℝ × Ω) : HitPoint := (p.1, (H p.1 p.2).getD (0, 0))
  have hs : MeasurableSet s := by
    have hg := hH (fun _ => (1 : ℝ)) measurable_const 0 (measurableSet_singleton 1)
    convert hg using 1
    ext p
    cases hp : H p.1 p.2 <;> simp [s, hp]
  have hf : Measurable f := by
    apply measurable_fst.prodMk
    have he : (fun p : ℝ × Ω => (H p.1 p.2).getD (0, 0)) =
        (fun p : ℝ × Ω => ((H p.1 p.2).map (fun q => (p.1, q).2)).getD (0, 0)) := by
      funext p
      cases H p.1 p.2 <;> rfl
    rw [he]
    exact hH Prod.snd measurable_snd (0, 0)
  change (∫⁻ p, F p ∂((volume.prod ν).restrict s).map f) = _
  rw [lintegral_map hF hf, ← lintegral_indicator hs]
  congr 1
  funext p
  cases hp : H p.1 p.2 <;> simp [s, f, hp]

theorem packedHitTail_bound_hitPoint {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    (H : ℝ → Ω → Option (ℝ × ℝ))
    (hH : ∀ {V : Type} [MeasurableSpace V] (G : HitPoint → V), Measurable G →
      ∀ b : V, Measurable (fun p : ℝ × Ω => ((H p.1 p.2).map (fun q => G (p.1, q))).getD b))
    {F : HitPoint → ℝ} (hF : Measurable F)
    {G : ℝ × Ω → ℝ≥0∞} {C : ℝ≥0∞}
    (hG : (∫⁻ p, G p ∂volume.prod ν) ≤ C)
    (hb : ∀ z w q, H z w = some q → ENNReal.ofReal (F (z, q)) ≤ G (z, w)) :
    (∫⁻ p, ENNReal.ofReal (F p) ∂hitPointMeasure ν H) ≤ C := by
  rw [packedHitTail_lintegral_hitPoint ν H hH _ hF.ennreal_ofReal]
  refine (lintegral_mono ?_).trans hG
  intro p
  cases hp : H p.1 p.2 with
  | none => simp [hp]
  | some q => simpa only [hp, Option.map_some, Option.getD_some] using hb p.1 p.2 q hp

theorem packedHitTail_lintegral_mono_support {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω)
    (H : ℝ → Ω → Option (ℝ × ℝ))
    (hH : ∀ {V : Type} [MeasurableSpace V] (G : HitPoint → V), Measurable G →
      ∀ b : V, Measurable (fun p : ℝ × Ω => ((H p.1 p.2).map (fun q => G (p.1, q))).getD b))
    {F G : HitPoint → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G)
    (hb : ∀ z w q, H z w = some q → F (z, q) ≤ G (z, q)) :
    (∫⁻ p, F p ∂hitPointMeasure ν H) ≤ ∫⁻ p, G p ∂hitPointMeasure ν H := by
  rw [packedHitTail_lintegral_hitPoint ν H hH F hF, packedHitTail_lintegral_hitPoint ν H hH G hG]
  apply lintegral_mono
  intro p
  cases hp : H p.1 p.2 with
  | none => simp [hp]
  | some q => simpa only [hp, Option.map_some, Option.getD_some] using hb p.1 p.2 q hp

theorem packedHitTail_integral_of_lintegral {μ : Measure HitPoint} {F : HitPoint → ℝ}
    (hF : Measurable F) (hF0 : ∀ p, 0 ≤ F p) {C : ℝ} (hC : 0 ≤ C)
    (h : (∫⁻ p, ENNReal.ofReal (F p) ∂μ) ≤ ENNReal.ofReal C) :
    Integrable F μ ∧ (∫ p, F p ∂μ) ≤ C := by
  have hn := ae_of_all μ hF0
  have hi := (lintegral_ofReal_ne_top_iff_integrable hF.aestronglyMeasurable hn).mp
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at h
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp h

private theorem packedHitTail_measurable_start {k : ℕ} (h : TASEP.PackedWedge k)
    (ε : TASEP.Positive) : Measurable (packedStart h ε) :=
  measurable_const.sub ((measurable_id.div_const _).floor)

private theorem packedHitTail_measurable_tagged {X : Type*} [MeasurableSpace X] {m : ℕ}
    (f : X → (Fin m × ℝ) → ℝ)
    (hf : ∀ i : Fin m, Measurable (fun p : X × ℝ => f p.1 (i, p.2))) :
    Measurable (fun p : X × (Fin m × ℝ) => f p.1 p.2) := by
  let R (p : X × (Fin m × ℝ)) : Fin m × (X × ℝ) := (p.2.1, p.1, p.2.2)
  have hR : Measurable R :=
    (measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  let G (p : Fin m × (X × ℝ)) := f p.2.1 (p.1, p.2.2)
  have hG : Measurable G := measurable_from_prod_countable_right hf
  exact hG.comp hR

theorem packedHitTail_free_joint {k m : ℕ} (h : TASEP.PackedWedge k)
    (ε r : TASEP.Positive) (ξ b : Fin m → ℝ) :
    Measurable (fun p : ℝ × (Fin m × ℝ) => packedFreeFactor h ε r ξ b p.1 p.2) := by
  refine packedHitTail_measurable_tagged (packedFreeFactor h ε r ξ b) ?_
  intro i
  let n := packedLabel h ε r (ξ i) (b i)
  let F (p : ℤ × ℤ) := if hn : 0 < n then scaledDiscreteAiry false ε r ⟨n, hn⟩ p.1 p.2 else 0
  have hc : Measurable (packedCell h ε (ξ i) (b i)) :=
    measurable_const.sub ((measurable_id.sub_const _).div_const _).floor
  have hf := ((measurable_of_countable F).comp
    (((packedHitTail_measurable_start h ε).comp measurable_fst).prodMk (hc.comp
      measurable_snd))).div
    ((packedConjugatingWeight_measurable ξ).comp ((measurable_const (a := i)).prodMk
      measurable_snd))
  convert hf using 1
  funext p
  dsimp only [packedFreeFactor, F, n, Function.comp_apply, Pi.div_apply]
  split
  · rfl
  · rw [zero_div]

theorem packedHitTail_hit_joint {k m : ℕ} (h : TASEP.PackedWedge k)
    (ε r : TASEP.Positive) (ξ b : Fin m → ℝ) :
    Measurable (fun p : HitPoint × (Fin m × ℝ) => packedHittingFactor h ε r ξ b p.1 p.2) := by
  refine packedHitTail_measurable_tagged (packedHittingFactor h ε r ξ b) ?_
  intro i
  let F (p : ℕ × ℤ × ℤ) := if hp : 0 < packedLabel h ε r (ξ i) (b i) - p.1 then
    scaledDiscreteAiry true ε r ⟨_, hp⟩ (p.2.1 - 2 * (p.1 : ℤ)) p.2.2 else 0
  have hd : Measurable (fun p : HitPoint × ℝ => ⌊p.1.2.1 / ε.val⌋.toNat) :=
    (measurable_of_countable Int.toNat).comp (((measurable_fst.comp measurable_snd).comp
      measurable_fst).div_const _).floor
  have hz : Measurable (fun p : HitPoint × ℝ => packedStart h ε p.1.2.2) :=
    (packedHitTail_measurable_start h ε).comp ((measurable_snd.comp measurable_snd).comp
      measurable_fst)
  have hc : Measurable (packedCell h ε (ξ i) (b i)) :=
    measurable_const.sub ((measurable_id.sub_const _).div_const _).floor
  have he := ((packedConjugatingWeight_measurable ξ).comp
    ((measurable_const (a := i)).prodMk (measurable_snd (α := HitPoint)))).mul
    ((measurable_of_countable F).comp (hd.prodMk (hz.prodMk (hc.comp measurable_snd))))
  convert he using 1
  funext p
  dsimp only [packedHittingFactor, F, Function.comp_apply, Pi.mul_apply]
  split
  · rfl
  · rw [mul_zero]

theorem packedHitTail_continuum_free_joint {k m : ℕ} (h : TASEP.PackedWedge k)
    (r : TASEP.Positive) (ξ : Fin m → ℝ) :
    Measurable (fun p : ℝ × (Fin m × ℝ) => continuumFreeFactor h r ξ p.1 p.2) := by
  refine packedHitTail_measurable_tagged (continuumFreeFactor h r ξ) ?_
  intro i
  unfold continuumFreeFactor
  exact ((packedFactors_airy_continuous r).measurable.comp
    ((measurable_const (a := ξ i + h.time 0)).prodMk (measurable_fst.prodMk measurable_snd))).div
    ((packedConjugatingWeight_measurable ξ).comp ((measurable_const (a := i)).prodMk
      measurable_snd))

theorem packedHitTail_continuum_hit_joint {k m : ℕ} (h : TASEP.PackedWedge k)
    (r : TASEP.Positive) (ξ : Fin m → ℝ) :
    Measurable (fun p : HitPoint × (Fin m × ℝ) => continuumHittingFactor h r ξ p.1 p.2) := by
  refine packedHitTail_measurable_tagged (continuumHittingFactor h r ξ) ?_
  intro i
  have hx : Measurable (fun p : HitPoint × ℝ => -(ξ i + h.time 0) - p.1.2.1) :=
    measurable_const.sub ((measurable_fst.comp measurable_snd).comp measurable_fst)
  have hz : Measurable (fun p : HitPoint × ℝ => p.1.2.2) :=
    (measurable_snd.comp measurable_snd).comp measurable_fst
  have hw : Measurable (fun p : HitPoint × ℝ => packedConjugatingWeight ξ (i, p.2)) :=
    (packedConjugatingWeight_measurable ξ).comp ((measurable_const (a := i)).prodMk measurable_snd)
  have hk : Measurable (fun p : HitPoint × ℝ =>
      airyKernel r (-(ξ i + h.time 0) - p.1.2.1) p.1.2.2 p.2) :=
    (packedFactors_airy_continuous r).measurable.comp (hx.prodMk (hz.prodMk measurable_snd))
  change Measurable (fun p : HitPoint × ℝ => packedConjugatingWeight ξ (i, p.2) *
    airyKernel r (-(ξ i + h.time 0) - p.1.2.1) p.1.2.2 p.2)
  exact hw.mul hk

theorem packedHitTail_factorL2_measurable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Y) [SFinite μ] {f : X → Y → ℝ}
    (hf : Measurable (fun p : X × Y => f p.1 p.2)) :
    Measurable (fun x => factorL2 μ (f x)) :=
  Real.continuous_sqrt.measurable.comp ((hf.pow_const
    2).stronglyMeasurable.integral_prod_right').measurable

end KPZDirectedLandscape.KPZFixedPoint
