/-
Copyright (c) 2026 AbPh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Data.Fintype.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# C187 Pass B: the free many-body heat estimate

For the generator Δ/2 the labeled scalar coordinates have variance `s`.
A distinct-particle planar difference has variance `2 * s` in each axis.
We integrate the absolute real pair sum and take the supremum over initial
configurations after the time integral.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

namespace C187.PassB

/-- The two-dimensional space of positions and relative displacements. -/
abbrev KatoPlane := ℝ × ℝ
/-- A planar position for each of the finitely many particle labels. -/
abbrev KatoConfiguration (L : ℕ) := Fin L → KatoPlane

/-- All labeled scalar free coordinates at a fixed time, grouped by axis. -/
noncomputable def axisFreeLaw {L : ℕ} (a : Fin L → ℝ) (s : ℝ≥0) :
    Measure (Fin L → ℝ) :=
  Measure.pi fun i => gaussianReal (a i) s

instance {L : ℕ} (a : Fin L → ℝ) (s : ℝ≥0) :
    IsProbabilityMeasure (axisFreeLaw a s) := by
  unfold axisFreeLaw
  infer_instance

/-- The free heat law for labeled configurations, with independent axes. -/
noncomputable def configFreeLaw {L : ℕ} (a : KatoConfiguration L) (s : ℝ≥0) :
    Measure (KatoConfiguration L) :=
  ((axisFreeLaw (fun i => (a i).1) s).prod
    (axisFreeLaw (fun i => (a i).2) s)).map
    (fun q i => (q.1 i, q.2 i))

/-- A planar Gaussian with independent coordinates of equal variance. -/
noncomputable def planeGaussian (a : KatoPlane) (v : ℝ≥0) : Measure KatoPlane :=
  (gaussianReal a.1 v).prod (gaussianReal a.2 v)

private lemma axisFreeLaw_map_difference {L : ℕ} (a : Fin L → ℝ) (s : ℝ≥0)
    {i j : Fin L} (hij : i ≠ j) :
    (axisFreeLaw a s).map (fun x => x i - x j) =
      gaussianReal (a i - a j) (s + s) := by
  have hi : HasLaw (fun x : Fin L → ℝ => x i) (gaussianReal (a i) s) (axisFreeLaw a s) :=
    ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun k => gaussianReal (a k) s) i).map_eq⟩
  have hj : HasLaw (fun x : Fin L → ℝ => x j) (gaussianReal (a j) s) (axisFreeLaw a s) :=
    ⟨(measurable_pi_apply j).aemeasurable,
      (measurePreserving_eval (fun k => gaussianReal (a k) s) j).map_eq⟩
  have hind : (fun x : Fin L → ℝ => x i) ⟂ᵢ[axisFreeLaw a s] (fun x => x j) := by
    exact (iIndepFun_pi (μ := fun k => gaussianReal (a k) s)
      (X := fun _ => id) (fun _ => aemeasurable_id)).indepFun hij
  have hind' : (fun x : Fin L → ℝ => x i) ⟂ᵢ[axisFreeLaw a s] (fun x => -x j) := by
    change ((id : ℝ → ℝ) ∘ (fun x : Fin L → ℝ => x i)) ⟂ᵢ[axisFreeLaw a s]
      ((fun y : ℝ => -y) ∘ fun x : Fin L → ℝ => x j)
    exact hind.comp measurable_id (by fun_prop)
  have hsum := gaussianReal_add_gaussianReal_of_indepFun hind' hi (gaussianReal_neg hj)
  change (axisFreeLaw a s).map (fun x => x i + -x j) =
    gaussianReal (a i + -a j) (s + s) at hsum
  simpa only [sub_eq_add_neg] using hsum

theorem configFreeLaw_map_difference {L : ℕ} (a : KatoConfiguration L) (s : ℝ≥0)
    {i j : Fin L} (hij : i ≠ j) :
    (configFreeLaw a s).map (fun x => x i - x j) =
      planeGaussian (a i - a j) (s + s) := by
  let dx : (Fin L → ℝ) → ℝ := fun x => x i - x j
  have hdx : Measurable dx := (measurable_pi_apply i).sub (measurable_pi_apply j)
  have hdiff : Measurable (fun x : KatoConfiguration L => x i - x j) :=
    (measurable_pi_apply i).sub (measurable_pi_apply j)
  have hcoordinates : Measurable (fun (q : (Fin L → ℝ) × (Fin L → ℝ)) (k : Fin L) =>
      (q.1 k, q.2 k)) :=
    measurable_pi_iff.mpr fun k =>
      ((measurable_pi_apply k).comp measurable_fst).prodMk
        ((measurable_pi_apply k).comp measurable_snd)
  unfold configFreeLaw
  rw [Measure.map_map hdiff hcoordinates]
  change ((axisFreeLaw (fun k => (a k).1) s).prod (axisFreeLaw (fun k => (a k).2) s)).map
    (Prod.map dx dx) = _
  rw [← Measure.map_prod_map _ _ hdx hdx]
  exact congrArg₂ Measure.prod
    (axisFreeLaw_map_difference (fun k => (a k).1) s hij)
    (axisFreeLaw_map_difference (fun k => (a k).2) s hij)

/-- The manuscript's two-dimensional heat kernel for the generator Δ. -/
noncomputable def relativeHeat (s : ℝ) (z : KatoPlane) : ℝ≥0∞ :=
  ENNReal.ofReal ((4 * Real.pi * s)⁻¹ *
    Real.exp (-(z.1 ^ 2 + z.2 ^ 2) / (4 * s)))

theorem planeGaussian_relativeHeat (a : KatoPlane) {s : ℝ} (hs : 0 < s) :
    planeGaussian a (s.toNNReal + s.toNNReal) =
      volume.withDensity (fun z => relativeHeat s (a - z)) := by
  let v := s.toNNReal + s.toNNReal
  have hv : v ≠ 0 := by
    intro he
    have hvr : (v : ℝ) = 0 := by exact_mod_cast he
    change (s.toNNReal : ℝ) + (s.toNNReal : ℝ) = 0 at hvr
    rw [Real.coe_toNNReal _ hs.le] at hvr
    linarith
  rw [show s.toNNReal + s.toNNReal = v from rfl, planeGaussian,
    gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hv,
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _),
    ← Measure.volume_eq_prod]
  apply congrArg (Measure.withDensity (volume : Measure KatoPlane))
  funext z
  have hc : (v : ℝ) = s + s := by simp [v, Real.coe_toNNReal _ hs.le]
  simp only [gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  unfold gaussianPDFReal relativeHeat
  apply congrArg ENNReal.ofReal
  rw [mul_mul_mul_comm, ← Real.exp_add]
  have hfactor : (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
      (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ = (4 * Real.pi * s)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity), hc]
    congr 1
    ring
  rw [hfactor]
  have harg :
      -(z.1 - a.1) ^ 2 / (2 * (v : ℝ)) + -(z.2 - a.2) ^ 2 / (2 * (v : ℝ)) =
        -((a.1 - z.1) ^ 2 + (a.2 - z.2) ^ 2) / (4 * s) := by
    rw [hc, show (z.1 - a.1) ^ 2 = (a.1 - z.1) ^ 2 by ring,
      show (z.2 - a.2) ^ 2 = (a.2 - z.2) ^ 2 by ring,
      show 2 * (s + s) = 4 * s by ring, ← add_div]
    ring
  rw [harg]
  rfl

/-- The positive-measure version of `(G_s * |w|)(a)`. -/
noncomputable def pairHeatAverage (w : KatoPlane → ℝ) (s : ℝ) (a : KatoPlane) : ℝ≥0∞ :=
  ∫⁻ z, relativeHeat s (a - z) * ENNReal.ofReal |w z|

private lemma measurable_relativeHeat : Measurable (Function.uncurry relativeHeat) := by
  unfold Function.uncurry relativeHeat
  fun_prop

theorem measurable_pairHeatAverage {w : KatoPlane → ℝ} (hw : Measurable w)
    (a : KatoPlane) : Measurable (fun s => pairHeatAverage w s a) := by
  let f : ℝ × KatoPlane → ℝ≥0∞ :=
    fun p => relativeHeat p.1 (a - p.2) * ENNReal.ofReal |w p.2|
  have hf : Measurable f := by
    change Measurable (fun p : ℝ × KatoPlane =>
      relativeHeat p.1 (a - p.2) * ENNReal.ofReal |w p.2|)
    exact (measurable_relativeHeat.comp
      (measurable_fst.prodMk (measurable_const.sub measurable_snd))).mul (by fun_prop)
  exact hf.lintegral_prod_right'

theorem configFreeLaw_pairHeatAverage {L : ℕ} {w : KatoPlane → ℝ} (hw : Measurable w)
    (a : KatoConfiguration L) {s : ℝ} (hs : 0 < s) {i j : Fin L} (hij : i ≠ j) :
    (∫⁻ x, ENNReal.ofReal |w (x i - x j)| ∂configFreeLaw a s.toNNReal) =
      pairHeatAverage w s (a i - a j) := by
  have htest : Measurable (fun z => ENNReal.ofReal |w z|) := by fun_prop
  rw [← lintegral_map htest ((measurable_pi_apply i).sub (measurable_pi_apply j)),
    configFreeLaw_map_difference a _ hij, planeGaussian_relativeHeat _ hs]
  exact lintegral_withDensity_eq_lintegral_mul _
    (measurable_relativeHeat.comp
      (measurable_const.prodMk (measurable_const.sub measurable_id))) htest

/-- Each unordered pair is represented once, with its smaller label first. -/
def labeledPairs (L : ℕ) : Finset (Fin L × Fin L) :=
  Finset.univ.filter (fun p => p.1 < p.2)

theorem labeledPairs_card (L : ℕ) : (labeledPairs L).card = L.choose 2 := by
  simpa [labeledPairs] using (Fintype.card_product_filter_lt (α := Fin L))

/-- The total interaction, obtained by summing the potential of each labeled pair displacement. -/
noncomputable def pairPotential {L : ℕ} (w : KatoPlane → ℝ) (x : KatoConfiguration L) : ℝ :=
  ∑ p ∈ labeledPairs L, w (x p.1 - x p.2)

theorem measurable_pairPotential {L : ℕ} {w : KatoPlane → ℝ} (hw : Measurable w) :
    Measurable (pairPotential (L := L) w) := by
  unfold pairPotential
  exact Finset.measurable_sum _ (fun p _ =>
    hw.comp ((measurable_pi_apply p.1).sub (measurable_pi_apply p.2)))

/-- The planar absolute global Kato quantity; the supremum follows the time integral. -/
noncomputable def planarKato (w : KatoPlane → ℝ) (T : ℝ) : ℝ≥0∞ :=
  ⨆ a : KatoPlane, ∫⁻ s in Ioc 0 T, pairHeatAverage w s a

/-- The corresponding absolute quantity for the labeled configuration heat law. -/
noncomputable def configurationKato (L : ℕ) (w : KatoPlane → ℝ) (T : ℝ) : ℝ≥0∞ :=
  ⨆ a : KatoConfiguration L, ∫⁻ s in Ioc 0 T,
    ∫⁻ x, ENNReal.ofReal |pairPotential w x| ∂configFreeLaw a s.toNNReal

theorem configurationKato_le {L : ℕ} {w : KatoPlane → ℝ} (hw : Measurable w) (T : ℝ) :
    configurationKato L w T ≤ (L.choose 2 : ℝ≥0∞) * planarKato w T := by
  classical
  have htest : Measurable (fun z : KatoPlane => ENNReal.ofReal |w z|) := by fun_prop
  unfold configurationKato
  refine iSup_le fun a => ?_
  calc
    _ ≤ ∫⁻ s in Ioc 0 T, ∑ p ∈ labeledPairs L, pairHeatAverage w s (a p.1 - a p.2) := by
      refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
      calc
        _ ≤ ∫⁻ x, ∑ p ∈ labeledPairs L, ENNReal.ofReal |w (x p.1 - x p.2)|
            ∂configFreeLaw a s.toNNReal := by
          refine lintegral_mono fun x => ?_
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)
        _ = ∑ p ∈ labeledPairs L, pairHeatAverage w s (a p.1 - a p.2) := by
          have hmeas (p : Fin L × Fin L) (_hp : p ∈ labeledPairs L) :
              Measurable (fun x : KatoConfiguration L =>
                ENNReal.ofReal |w (x p.1 - x p.2)|) :=
            htest.comp ((measurable_pi_apply p.1).sub (measurable_pi_apply p.2))
          rw [lintegral_finsetSum _ hmeas]
          refine Finset.sum_congr rfl fun p hp => ?_
          exact configFreeLaw_pairHeatAverage hw a hs.1
            (ne_of_lt (Finset.mem_filter.mp hp).2)
    _ = ∑ p ∈ labeledPairs L, ∫⁻ s in Ioc 0 T, pairHeatAverage w s (a p.1 - a p.2) :=
      lintegral_finsetSum _ fun p _ => measurable_pairHeatAverage hw _
    _ ≤ ∑ _p ∈ labeledPairs L, planarKato w T :=
      Finset.sum_le_sum fun p _ => le_iSup (fun a => ∫⁻ s in Ioc 0 T, pairHeatAverage w s a) _
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, labeledPairs_card]

end C187.PassB
