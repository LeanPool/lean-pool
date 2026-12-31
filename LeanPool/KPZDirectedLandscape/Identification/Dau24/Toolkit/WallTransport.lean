/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMelonLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.Assumptions.BrownianBridgeLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P10aBridgeDisintegration.ScaledPathLaw
public import Mathlib.Probability.ConditionalProbability
import LeanPool.KPZDirectedLandscape.Identification.Dau24.Toolkit.BridgeShift
import LeanPool.KPZDirectedLandscape.Identification.Dau24.Toolkit.CondLimit
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAvoidingBridgeMonotone
import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.BridgeMeasurability

/-!
# Dau24 toolkit: the package's ordered coupling on a physical interval

The package's `brownian_avoiding_bridge_ordered_coupling` (Corwin–Hammond Lemmas 2.6–2.7) is
stated on the unit interval for `n + 1` variance-one bridges. This file transports its one-line
case to a physical interval `[a, b]` and variance `v > 0`:

`dau24_avoiding_bridge_full_wall_coupling`: for continuous walls `f ≤ g` on `[a, b]` and ordered
endpoints `x ≤ X`, `y ≤ Y` strictly above the walls, the variance-`v` bridge from `x` to `y`
conditioned to stay above `f` on `[a, b]` and the bridge from `X` to `Y` conditioned to stay above
`g` on `[a, b]` have a coupling in which the first path is below the second.

The transport is the affine time change `[0, 1] → [a, b]` and the spatial scaling by `sqrt v`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace KPZIdentification.Dau24.Toolkit

open PathLaws PathLaws.DL PathLaws.BrownianBridgeGibbs

variable {a b : ℝ}

/-- The affine time parametrization `[a, b] → [0, 1]`. -/
private noncomputable def unitParam (hab : a < b) : C(Set.Icc a b, Set.Icc (0 : ℝ) 1) :=
  ⟨fun u => ⟨(u.val - a) / (b - a), div_nonneg (by linarith [u.property.1]) (by linarith),
    (div_le_one (by linarith)).2 (by linarith [u.property.2])⟩, by fun_prop⟩

/-- A unit-interval path read on `[a, b]`. -/
private noncomputable def physOfUnit (hab : a < b) (p : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    C(Set.Icc a b, ℝ) :=
  p.comp (unitParam hab)

private theorem measurable_physOfUnit (hab : a < b) : Measurable (physOfUnit hab) :=
  ContinuousMap.measurable_iff_eval.mpr fun _ => ContinuousMap.measurable_eval _

private theorem physOfUnit_bridgeTimeChange (hab : a < b) (p : C(Set.Icc a b, ℝ)) :
    physOfUnit hab (bridgeTimeChange hab p) = p := by
  ext u
  change p ⟨a + (b - a) * ((u.val - a) / (b - a)), _⟩ = p u
  congr 1
  apply Subtype.ext
  change a + (b - a) * ((u.val - a) / (b - a)) = u.val
  field_simp [(sub_pos.2 hab).ne']
  ring

private theorem unitParam_bridgeUnitTime (hab : a < b) (r : Set.Icc (0 : ℝ) 1) :
    unitParam hab (bridgeUnitTime hab r) = r := by
  apply Subtype.ext
  change (a + (b - a) * r.val - a) / (b - a) = r.val
  field_simp [(sub_pos.2 hab).ne']
  ring

/-- The physical path of a one-line unit configuration, scaled by `c`. -/
private noncomputable def physLine (hab : a < b) (c : ℝ)
    (Z : Fin 1 → C(Set.Icc (0 : ℝ) 1, ℝ)) : C(Set.Icc a b, ℝ) :=
  c • physOfUnit hab (Z 0)

private theorem measurable_physLine (hab : a < b) (c : ℝ) : Measurable (physLine hab c) :=
  (continuous_const_smul c).measurable.comp
    ((measurable_physOfUnit hab).comp (measurable_pi_apply 0))

/-- The one-line unit bridge law, read on `[a, b]` and scaled by `sqrt v`, is the variance-`v`
bridge law. -/
private theorem map_physLine (v : ℝ≥0) (hv : 0 < v) (hab : a < b) (x y : ℝ) :
    (Measure.pi fun _ : Fin 1 => (unitBridgeKernel standardWienerPathLaw
      (⟨b - a, sub_pos.2 hab⟩, (x / Real.sqrt v, y / Real.sqrt v)) : Measure _)).map
        (physLine hab (Real.sqrt v)) =
      (brownianBridgeLaw hab x y (scaledPathLaw v standardWienerPathLaw) :
        Measure C(Set.Icc a b, ℝ)) := by
  have hc : Real.sqrt (v : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hv)).ne'
  set c := Real.sqrt (v : ℝ)
  have hpi := (measurePreserving_funUnique (unitBridgeKernel standardWienerPathLaw
    (⟨b - a, sub_pos.2 hab⟩, (x / c, y / c)) : Measure C(Set.Icc (0 : ℝ) 1, ℝ)) (Fin 1)).map_eq
  have hfac : physLine hab c =
      (fun p => c • physOfUnit hab p) ∘ MeasurableEquiv.funUnique (Fin 1) _ := rfl
  have mP : Measurable (fun p => c • physOfUnit hab p) :=
    (continuous_const_smul c).measurable.comp (measurable_physOfUnit hab)
  rw [hfac, ← Measure.map_map mP (MeasurableEquiv.measurable _)]
  erw [hpi]
  rw [← map_bridgeTimeChange_brownianBridgeLaw standardWienerPathLaw hab (x / c) (y / c),
    Measure.map_map mP (continuous_bridgeTimeChange hab).measurable]
  have hcomp : ((fun p => c • physOfUnit hab p) ∘ bridgeTimeChange hab) = fun p => c • p := by
    funext p
    simp only [Function.comp_apply, physOfUnit_bridgeTimeChange]
  rw [hcomp, dau24_brownianBridgeLaw_scaled_eq_map]
  change ((standardWienerPathLaw : Measure C(ℝ≥0, ℝ)).map
    (brownianBridgePath hab (x / c) (y / c))).map _ = _
  rw [Measure.map_map (continuous_const_smul c).measurable (measurable_brownianBridgePath hab _ _)]
  congr 1
  funext w
  simp only [Function.comp_apply]
  rw [dau24_brownianBridgePath_eq_add_chord hab (x / c),
    dau24_brownianBridgePath_eq_add_chord hab x,
    dau24_brownianBridgePath_zero_smul, smul_add]
  congr 1
  ext u
  simp only [smul_apply, smul_eq_mul, dau24_brownianBridgePath_zero_apply]
  field_simp

private theorem strictMono_fin_one (φ : Fin 1 → ℝ) : StrictMono φ := fun i j h =>
  absurd h (by rw [Subsingleton.elim i j]; exact lt_irrefl j)

/-- The event "strictly above a continuous wall on `[a, b]`" is measurable. -/
theorem dau24_measurableSet_above (w : ℝ → ℝ) (hw : ContinuousOn w (Set.Icc a b)) :
    MeasurableSet {Z : C(Set.Icc a b, ℝ) | ∀ u : Set.Icc a b, w u < Z u} := by
  have hW : Continuous (fun u : Set.Icc a b => w u) := hw.domRestrict
  have heq : {Z : C(Set.Icc a b, ℝ) | ∀ u : Set.Icc a b, w u < Z u} =
      ⋃ n : ℕ, {Z : C(Set.Icc a b, ℝ) | ∀ u : Set.Icc a b, w u + 1 / (n + 1) ≤ Z u} := by
    ext Z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      by_cases hne : Nonempty (Set.Icc a b)
      · obtain ⟨u₀, -, hu₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
          ((Z.continuous.sub hW).continuousOn)
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (h u₀))
        refine ⟨n, fun u => ?_⟩
        have := hu₀ (Set.mem_univ u)
        simp only [Set.mem_ofPred_eq, Pi.sub_apply] at this
        linarith
      · exact ⟨0, fun u => absurd ⟨u⟩ hne⟩
    · rintro ⟨n, hn⟩ u
      have := hn u
      have : (0 : ℝ) < 1 / (n + 1) := by positivity
      linarith
  rw [heq]
  refine MeasurableSet.iUnion fun n => IsClosed.measurableSet ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun u => isClosed_le continuous_const (continuous_eval_const u)

/-- The package's one-line unit event "above the rescaled wall" is the preimage of the physical
event "above the wall on `[a, b]`". -/
private theorem preimage_physLine_above (hab : a < b) {c : ℝ} (hc : 0 < c) (w : ℝ → ℝ)
    (hw : ContinuousOn (fun t => w (a + t) / c) (Set.Icc 0 (b - a))) :
    physLine hab c ⁻¹' {P : C(Set.Icc a b, ℝ) | ∀ u : Set.Icc a b, w u < P u} =
      {Z : Fin 1 → C(Set.Icc (0 : ℝ) 1, ℝ) |
        (∀ i u, bridgeTimeChange (sub_pos.2 hab) (⟨fun t => w (a + t.val) / c, hw.domRestrict⟩ :
          C(Set.Icc (0 : ℝ) (b - a), ℝ)) u < Z i u) ∧ ∀ u, StrictMono (fun i => Z i u)} := by
  ext Z
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  have hval (u : Set.Icc a b) : physLine hab c Z u = c * Z 0 (unitParam hab u) := rfl
  constructor
  · intro h
    refine ⟨fun i r => ?_, fun r => strictMono_fin_one _⟩
    rw [Subsingleton.elim i 0]
    have hu := h (bridgeUnitTime hab r)
    rw [hval, unitParam_bridgeUnitTime] at hu
    change w (a + (0 + ((b - a) - 0) * r.val)) / c < Z 0 r
    have hr : a + (0 + ((b - a) - 0) * r.val) = (bridgeUnitTime hab r).val := by
      change _ = a + (b - a) * r.val
      ring
    rw [div_lt_iff₀ hc, hr, mul_comm]
    exact hu
  · rintro ⟨h, -⟩ u
    have hr := h 0 (unitParam hab u)
    change w (a + (0 + ((b - a) - 0) * ((u.val - a) / (b - a)))) / c < Z 0 (unitParam hab u) at hr
    have hu : a + (0 + ((b - a) - 0) * ((u.val - a) / (b - a))) = u.val := by
      field_simp [(sub_pos.2 hab).ne']
      ring
    rw [hu, div_lt_iff₀ hc, mul_comm] at hr
    rw [hval]
    exact hr

private theorem isClosed_order_pair :
    IsClosed {z : C(Set.Icc a b, ℝ) × C(Set.Icc a b, ℝ) | ∀ u, z.1 u ≤ z.2 u} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun u => isClosed_le (by fun_prop) (by fun_prop)

/-- **Ordered coupling with full walls on `[a, b]`, variance `v`.** One-line physical form of the
package's `brownian_avoiding_bridge_ordered_coupling` (Corwin–Hammond Lemmas 2.6–2.7). -/
theorem dau24_avoiding_bridge_full_wall_coupling (v : ℝ≥0) (hv : 0 < v) (hab : a < b)
    (f g : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (x y X Y : ℝ) (hxX : x ≤ X) (hyY : y ≤ Y)
    (hfx : f a < x) (hfy : f b < y) (hgX : g a < X) (hgY : g b < Y)
    (hfg : ∀ u ∈ Set.Icc a b, f u ≤ g u) :
    ∃ Q : ProbabilityMeasure (C(Set.Icc a b, ℝ) × C(Set.Icc a b, ℝ)),
      (Q.map Prod.fst : Measure _) = cond (brownianBridgeLaw hab x y
        (scaledPathLaw v standardWienerPathLaw) : Measure C(Set.Icc a b, ℝ))
          {Z | ∀ u : Set.Icc a b, f u < Z u} ∧
      (Q.map Prod.snd : Measure _) = cond (brownianBridgeLaw hab X Y
        (scaledPathLaw v standardWienerPathLaw) : Measure C(Set.Icc a b, ℝ))
          {Z | ∀ u : Set.Icc a b, g u < Z u} ∧
      (Q : Measure (C(Set.Icc a b, ℝ) × C(Set.Icc a b, ℝ))) {z | ∀ u, z.1 u ≤ z.2 u} = 1 := by
  set c := Real.sqrt (v : ℝ)
  have hc : 0 < c := Real.sqrt_pos.2 (by exact_mod_cast hv)
  have hT : 0 < b - a := sub_pos.2 hab
  have hmaps : Set.MapsTo (fun t => a + t) (Set.Icc 0 (b - a)) (Set.Icc a b) :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hf₀ : ContinuousOn (fun t => f (a + t) / c) (Set.Icc 0 (b - a)) :=
    (hf.comp (continuousOn_const.add continuousOn_id) hmaps).div_const c
  have hg₀ : ContinuousOn (fun t => g (a + t) / c) (Set.Icc 0 (b - a)) :=
    (hg.comp (continuousOn_const.add continuousOn_id) hmaps).div_const c
  have hdiv {p q : ℝ} (h : p < q) : p / c < q / c := div_lt_div_of_pos_right h hc
  have hdiv' {p q : ℝ} (h : p ≤ q) : p / c ≤ q / c := div_le_div_of_nonneg_right h hc.le
  have hb' : a + (b - a) = b := by ring
  obtain ⟨Q, h1, h2, ho⟩ := brownian_avoiding_bridge_ordered_coupling (b - a) hT 0
    (fun t => f (a + t) / c) (fun t => g (a + t) / c) hf₀ hg₀
    (fun _ => x / c) (fun _ => y / c) (fun _ => X / c) (fun _ => Y / c)
    (strictMono_fin_one _) (strictMono_fin_one _) (strictMono_fin_one _) (strictMono_fin_one _)
    (fun _ => hdiv (by simpa using hfx)) (fun _ => hdiv (by rw [hb']; exact hfy))
    (fun _ => hdiv (by simpa using hgX)) (fun _ => hdiv (by rw [hb']; exact hgY))
    (fun _ => hdiv' hxX) (fun _ => hdiv' hyY) (fun t ht => hdiv' (hfg _ (hmaps ht)))
  set Ψ := physLine hab c
  have mΨ : Measurable Ψ := measurable_physLine hab c
  have mΨΨ : Measurable (Prod.map Ψ Ψ) := mΨ.prodMap mΨ
  refine ⟨Q.map (Prod.map Ψ Ψ), ?_, ?_, ?_⟩
  · rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map measurable_fst mΨΨ, Prod.map_fst',
      ← Measure.map_map mΨ measurable_fst, ← ProbabilityMeasure.toMeasure_map, h1,
      ← map_physLine v hv hab x y, dau24_cond_map _ mΨ (dau24_measurableSet_above f hf),
      preimage_physLine_above hab hc f hf₀]
  · rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map measurable_snd mΨΨ, Prod.map_snd',
      ← Measure.map_map mΨ measurable_snd, ← ProbabilityMeasure.toMeasure_map, h2,
      ← map_physLine v hv hab X Y, dau24_cond_map _ mΨ (dau24_measurableSet_above g hg),
      preimage_physLine_above hab hc g hg₀]
  · rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply mΨΨ isClosed_order_pair.measurableSet]
    apply le_antisymm prob_le_one
    rw [← ho]
    apply measure_mono
    intro z hz u
    exact mul_le_mul_of_nonneg_left (hz 0 _) hc.le

end KPZIdentification.Dau24.Toolkit
