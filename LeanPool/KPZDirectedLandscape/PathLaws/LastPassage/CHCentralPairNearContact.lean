/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHBridgeMaximumReflection
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.Provider.BridgeEndpoints

/-! # Two-bridge near-contact calculation -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.DL

/-- The two-row determinant for endpoint gaps `a` and `b`, used in the
reflection calculation for the auxiliary to Corwin–Hammond Proposition 5.6.
The identity expands `brownian_chamber_bridge_ratio`. -/
theorem ch_central_pair_two_row_det (T : ℝ≥0) (a b : ℝ) :
    Matrix.det (Matrix.of fun i j : Fin 2 =>
      gaussianPDFReal (![0, a] i) T (![0, b] j)) =
    gaussianPDFReal 0 T 0 * gaussianPDFReal a T b *
      (1 - Real.exp (-a * b / T)) := by
  -- Expand the determinant and compare the crossed and uncrossed exponents.
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [gaussianPDFReal_def]
  have he : -(b - 0) ^ 2 / (2 * (T : ℝ)) + -(0 - a) ^ 2 / (2 * (T : ℝ)) =
      (-(0 - 0) ^ 2 / (2 * (T : ℝ)) + -(b - a) ^ 2 / (2 * (T : ℝ))) +
        (-a * b / T) := by ring
  have hexp := Real.exp_add (-(0 - 0) ^ 2 / (2 * (T : ℝ)) +
    -(b - a) ^ 2 / (2 * (T : ℝ))) (-a * b / T)
  rw [← he, Real.exp_add, Real.exp_add] at hexp
  linear_combination -(Real.sqrt (2 * Real.pi * (T : ℝ)))⁻¹ ^ 2 * hexp

/-- The strict ordering mass for two bridges with endpoint gaps `a` and `b`,
from `brownian_chamber_bridge_ratio` and `ch_central_pair_two_row_det`.
This is the reflection calculation for Corwin–Hammond Proposition 5.6. -/
theorem ch_central_pair_order_mass (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (Measure.pi fun i : Fin 2 => (brownianBridgeLaw hT (![0,a] i) (![0,b] i)
      standardWienerPathLaw : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)))
      {X | ∀ t, StrictMono (fun i => X i t)} =
      ENNReal.ofReal (1 - Real.exp (-a * b / T)) := by
  -- Apply the accepted chamber ratio to the ordered endpoint vectors.
  have hx : StrictMono (![0,a] : Fin 2 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hy : StrictMono (![0,b] : Fin 2 → ℝ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  rw [brownian_chamber_bridge_ratio T hT _ _ hx hy]
  rw [show Matrix.det (fun i j : Fin 2 => gaussianPDFReal (![0,a] i) T (![0,b] j)) =
    Matrix.det (Matrix.of fun i j : Fin 2 => gaussianPDFReal (![0,a] i) T (![0,b] j)) from rfl,
    ch_central_pair_two_row_det]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  -- Cancel the strictly positive Gaussian density product.
  have hp : 0 < gaussianPDFReal 0 T 0 * gaussianPDFReal a T b :=
    mul_pos (gaussianPDFReal_pos 0 T 0 (by exact_mod_cast hT.ne'))
      (gaussianPDFReal_pos a T b (by exact_mod_cast hT.ne'))
  rw [ENNReal.ofReal_mul hp.le]
  rw [ENNReal.div_eq_inv_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top, one_mul]

/-- Subtracting the deterministic endpoint chord translates a bridge's endpoint
parameters, by the affine sampler `brownianBridgePath` used in the reflection
calculation for Corwin–Hammond Proposition 5.6. -/
theorem ch_bridge_sub_endpoint_chord (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x y c d : ℝ) :
    (brownianBridgeLaw hT x y standardWienerPathLaw :
      Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)).map
      (fun p => p - brownianBridgePath hT c d (ContinuousMap.const _ 0)) =
    brownianBridgeLaw hT (x - c) (y - d) standardWienerPathLaw := by
  -- Push subtraction through the affine bridge sampler.
  change ((standardWienerPathLaw : Measure NonnegativePath).map
    (brownianBridgePath hT x y)).map _ = _
  rw [Measure.map_map (by fun_prop) (measurable_brownianBridgePath hT x y)]
  change (standardWienerPathLaw : Measure NonnegativePath).map _ =
    (standardWienerPathLaw : Measure NonnegativePath).map (brownianBridgePath hT (x-c) (y-d))
  congr 1
  funext w
  ext u
  simp [brownianBridgePath, ContinuousMap.const, ContinuousMap.coe_mk]
  ring

/-- Subtracting a common lower-endpoint chord transfers the normalized strict
ordering mass to arbitrary pinned heights, using `ch_bridge_sub_endpoint_chord`
and `ch_central_pair_order_mass` (Corwin–Hammond Proposition 5.6, auxiliary
reflection calculation). -/
theorem ch_central_pair_order_mass_pinned (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x y a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (Measure.pi fun i : Fin 2 => (brownianBridgeLaw hT (![x,x+a] i) (![y,y+b] i)
      standardWienerPathLaw : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)))
      {X | ∀ t, StrictMono (fun i => X i t)} =
      ENNReal.ofReal (1 - Real.exp (-a * b / T)) := by
  let P : Fin 2 → Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) := fun i =>
    brownianBridgeLaw hT (![x,x+a] i) (![y,y+b] i) standardWienerPathLaw
  let C := brownianBridgePath hT x y (ContinuousMap.const _ 0)
  let F := fun (X : Fin 2 → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) i => X i - C
  have hF : Measurable F := by fun_prop
  -- Rowwise affine transport identifies the finite product with normalized bridges.
  have hmap : (Measure.pi P).map F = Measure.pi (fun i : Fin 2 =>
      (brownianBridgeLaw hT (![0,a] i) (![0,b] i) standardWienerPathLaw :
        Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))) := by
    rw [show F = (fun X i => (fun p => p - C) (X i)) from rfl,
      Measure.pi_map_pi (f := fun _ p => p - C)]
    · congr 1
      funext i
      change (brownianBridgeLaw hT (![x,x+a] i) (![y,y+b] i) standardWienerPathLaw :
        Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)).map
          (fun p => p - brownianBridgePath hT x y (ContinuousMap.const _ 0)) = _
      rw [ch_bridge_sub_endpoint_chord]
      fin_cases i <;> simp
    · intro i
      exact (show Measurable (fun p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) => p - C) by
        fun_prop).aemeasurable
  have hm : MeasurableSet {X : Fin 2 → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) |
      ∀ t, StrictMono (fun i => X i t)} := measurableSet_ordered_paths
  have hpre : F ⁻¹' {X | ∀ t, StrictMono (fun i => X i t)} =
      {X | ∀ t, StrictMono (fun i => X i t)} := by
    ext X
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, F, ContinuousMap.sub_apply]
    constructor <;> intro h t i j hij
    · have q := h t hij
      linarith
    · have q := h t hij
      linarith
  -- Subtracting the same chord preserves all pairwise comparisons.
  have h := ch_central_pair_order_mass T hT a b ha hb
  rw [← hmap, Measure.map_apply hF hm, hpre] at h
  exact h

/-- The strict gap-above-δ mass with positive shifted endpoint gaps, obtained
by shifting the upper coordinate and applying `ch_central_pair_order_mass_pinned`.
This is the reflection calculation for the auxiliary to Corwin–Hammond
Proposition 5.6. -/
theorem ch_central_pair_shifted_order_mass (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x y a b δ : ℝ) (ha : δ < a) (hb : δ < b) :
    (Measure.pi fun i : Fin 2 => (brownianBridgeLaw hT (![x,x+a] i) (![y,y+b] i)
      standardWienerPathLaw : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)))
      {X | ∀ t, X 0 t + δ < X 1 t} =
      ENNReal.ofReal (1 - Real.exp (-((a-δ) * (b-δ)) / T)) := by
  let P : Fin 2 → Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) := fun i =>
    brownianBridgeLaw hT (![x,x+a] i) (![y,y+b] i) standardWienerPathLaw
  let S := fun p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) => p - ContinuousMap.const _ δ
  let F := fun (X : Fin 2 → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) i =>
    (if i = 0 then id else S) (X i)
  have hS : Measurable S := by fun_prop
  have hF : Measurable F := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i = 0
    · subst i
      simp only [F, ite_true, id_eq]
      exact (measurable_pi_apply 0 : Measurable (fun X : Fin 2 → C(Set.Icc (0 : ℝ) (T : ℝ),
        ℝ) => X 0))
    · simp only [F, hi, ite_false]
      exact hS.comp (measurable_pi_apply i : Measurable (fun X : Fin 2 → C(Set.Icc (0 : ℝ) (T : ℝ),
        ℝ) => X i))
  have hshift : ∀ u v : ℝ,
      (brownianBridgeLaw hT u v standardWienerPathLaw :
        Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)).map S =
      brownianBridgeLaw hT (u-δ) (v-δ) standardWienerPathLaw := by
    intro u v
    have hc : brownianBridgePath hT δ δ (ContinuousMap.const _ 0) =
        ContinuousMap.const _ δ := by
      ext t
      simp [brownianBridgePath, ContinuousMap.const, ContinuousMap.coe_mk]
    simpa only [S, hc] using ch_bridge_sub_endpoint_chord T hT u v δ δ
  -- Map the finite product by shifting only its upper row.
  have hmap : (Measure.pi P).map F = Measure.pi (fun i : Fin 2 =>
      (brownianBridgeLaw hT (![x,x+(a-δ)] i) (![y,y+(b-δ)] i)
        standardWienerPathLaw : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))) := by
    rw [show F = (fun X i => (if i = 0 then id else S) (X i)) from rfl,
      Measure.pi_map_pi (f := fun i => if i = 0 then id else S)]
    · congr 1
      funext i
      fin_cases i
      · simp [P, Measure.map_id]
      · change (brownianBridgeLaw hT (x+a) (y+b) standardWienerPathLaw :
          Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)).map S =
          brownianBridgeLaw hT (x+(a-δ)) (y+(b-δ)) standardWienerPathLaw
        rw [hshift]
        congr 2 <;> ring
    · intro i
      by_cases hi : i = 0
      · simp only [hi, ite_true]
        exact measurable_id.aemeasurable
      · simp only [hi, ite_false]
        exact hS.aemeasurable
  have hm : MeasurableSet {X : Fin 2 → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) |
      ∀ t, StrictMono (fun i => X i t)} := measurableSet_ordered_paths
  have hpre : F ⁻¹' {X | ∀ t, StrictMono (fun i => X i t)} =
      {X | ∀ t, X 0 t + δ < X 1 t} := by
    ext X
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · intro h t
      have q := h t (show (0 : Fin 2) < 1 by decide)
      simp [F, S] at q
      linarith
    · intro h t i j hij
      have ht := h t
      fin_cases i <;> fin_cases j <;> simp_all [F, S]
      linarith
  -- Strict order after shifting is exactly the strict gap event.
  have h := ch_central_pair_order_mass_pinned T hT x y (a-δ) (b-δ)
    (sub_pos.mpr ha) (sub_pos.mpr hb)
  rw [← hmap, Measure.map_apply hF hm, hpre] at h
  simpa only [P, neg_mul] using h

/-- If an endpoint gap is at most δ, the shifted strict-order event is null,
by the exact bridge endpoint law `Provider.brownianBridgeLaw_endpoints_ae`
(Corwin–Hammond Proposition 5.6, auxiliary reflection calculation). -/
theorem ch_central_pair_shifted_order_mass_zero (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x y a b δ : ℝ) (hsmall : a ≤ δ ∨ b ≤ δ) :
    (Measure.pi fun i : Fin 2 => (brownianBridgeLaw hT (![x,x+a] i) (![y,y+b] i)
      standardWienerPathLaw : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)))
      {X | ∀ t, X 0 t + δ < X 1 t} = 0 := by
  let P : Fin 2 → Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) := fun i =>
    brownianBridgeLaw hT (![x,x+a] i) (![y,y+b] i) standardWienerPathLaw
  have h0 := Provider.brownianBridgeLaw_endpoints_ae standardWienerPathLaw
    standardWienerPathLaw_isBrownian hT x y
  have h1 := Provider.brownianBridgeLaw_endpoints_ae standardWienerPathLaw
    standardWienerPathLaw_isBrownian hT (x+a) (y+b)
  have h0' : ∀ᵐ X ∂(Measure.pi P),
      X 0 ⟨0, le_rfl, hT.le⟩ = x ∧ X 0 ⟨T, hT.le, le_rfl⟩ = y := by
    exact (measurePreserving_eval P 0).quasiMeasurePreserving.ae h0
  have h1' : ∀ᵐ X ∂(Measure.pi P),
      X 1 ⟨0, le_rfl, hT.le⟩ = x+a ∧ X 1 ⟨T, hT.le, le_rfl⟩ = y+b := by
    exact (measurePreserving_eval P 1).quasiMeasurePreserving.ae h1
  change (Measure.pi P) _ = 0
  have hn : ∀ᵐ X ∂(Measure.pi P), ¬ (∀ t, X 0 t + δ < X 1 t) := by
    filter_upwards [h0', h1'] with X hX0 hX1 horder
    rcases hsmall with hs | hs
    · have h := horder ⟨0, le_rfl, hT.le⟩
      rw [hX0.1, hX1.1] at h
      linarith
    · have h := horder ⟨T, hT.le, le_rfl⟩
      rw [hX0.2, hX1.2] at h
      linarith
  simpa only [not_not] using ae_iff.mp hn

-- The reflection exponents differ by at most their distance on the negative axis.
private theorem ch_exp_difference_le (u v : ℝ) (hv : 0 ≤ v) (hvu : v ≤ u) :
    Real.exp (-v) - Real.exp (-u) ≤ u - v := by
  have hz : 0 ≤ u - v := sub_nonneg.mpr hvu
  have hc : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv)
  have hd : Real.exp (-(u-v)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz)
  have he := Real.add_one_le_exp (-(u-v))
  have hf : Real.exp (-u) = Real.exp (-v) * Real.exp (-(u-v)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hh := mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hd)
  nlinarith only [he, hf, hh]

/-- Auxiliary reflection estimate for Corwin–Hammond Proposition 5.6: for
independent standard bridges with positive endpoint gaps, strict ordering with
a gap at most δ somewhere has probability at most δ(a+b)/T. This uses the
two-row chamber ratio and endpoint shifts; the printed proof instead uses a
stopping domain and Lemma 2.12. -/
theorem ch_central_pair_near_contact (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x y a b δ : ℝ) (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) :
    (Measure.pi fun i : Fin 2 => (brownianBridgeLaw hT (![x,x+a] i) (![y,y+b] i)
      standardWienerPathLaw : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))).real
      {X | (∀ t, X 0 t < X 1 t) ∧ ∃ t, X 1 t - X 0 t ≤ δ} ≤
      δ * (a+b) / T := by
  let μ := Measure.pi fun i : Fin 2 => (brownianBridgeLaw hT (![x,x+a] i)
    (![y,y+b] i) standardWienerPathLaw : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))
  let E : Set (Fin 2 → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) :=
    {X | ∀ t, X 0 t < X 1 t}
  let G : Set (Fin 2 → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) :=
    {X | ∀ t, X 0 t + δ < X 1 t}
  have hGsub : G ⊆ E := by
    intro X hX t
    have h := hX t
    linarith
  have hGmeas : MeasurableSet G := by
    have hm : MeasurableSet {p : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) | ∀ t, δ < p t} := by
      apply IsOpen.measurableSet
      simpa [Set.range_subset_iff] using
        (ContinuousMap.isOpen_setOfPred_range_subset (X := Set.Icc (0 : ℝ) (T : ℝ))
          (show IsOpen (Set.Ioi δ) from isOpen_Ioi))
    have hd : Measurable (fun X : Fin 2 → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) => X 1 - X 0) := by
      fun_prop
    convert hm.preimage hd using 1
    ext X
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, G, ContinuousMap.sub_apply]
    constructor <;> intro h t <;> have := h t <;> linarith
  have hEeq : E = {X | ∀ t, StrictMono (fun i => X i t)} := by
    ext X
    simp only [E, Set.mem_ofPred_eq]
    constructor
    · intro h t i j hij
      have ht := h t
      fin_cases i <;> fin_cases j <;> simp_all
    · intro h t
      exact h t (show (0 : Fin 2) < 1 by decide)
  have hE : μ.real E = 1 - Real.exp (-(a*b/(T : ℝ))) := by
    rw [hEeq]
    change ((Measure.pi fun i : Fin 2 => (brownianBridgeLaw hT (![x,x+a] i)
      (![y,y+b] i) standardWienerPathLaw : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))) _).toReal = _
    rw [ch_central_pair_order_mass_pinned T hT x y a b ha hb,
      ENNReal.toReal_ofReal]
    · congr 2
      ring
    · have he : Real.exp (-(a*b/(T : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (mul_nonneg ha.le hb.le) hT.le))
      rw [show -a * b / (T : ℝ) = -(a*b/(T : ℝ)) by ring]
      linarith
  have hnear : {X : Fin 2 → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) |
      (∀ t, X 0 t < X 1 t) ∧ ∃ t, X 1 t - X 0 t ≤ δ} = E \ G := by
    ext X
    simp only [E, G, Set.mem_sdiff, Set.mem_ofPred_eq, not_forall, not_lt]
    constructor
    · rintro ⟨h, t, ht⟩
      exact ⟨h, t, by linarith⟩
    · rintro ⟨h, t, ht⟩
      exact ⟨h, t, by linarith⟩
  rw [hnear]
  by_cases hsmall : a ≤ δ ∨ b ≤ δ
  · -- If an endpoint gap is small, the full order mass is already sufficient.
    have hz : μ G = 0 := ch_central_pair_shifted_order_mass_zero T hT x y a b δ hsmall
    have hμ : μ.real (E \ G) = μ.real E := by
      rw [measureReal_sdiff hGsub hGmeas (measure_ne_top μ E)]
      simp only [Measure.real, hz, ENNReal.toReal_zero, sub_zero]
    have hab : 0 ≤ a*b/(T : ℝ) := div_nonneg (mul_nonneg ha.le hb.le) hT.le
    have hexp := ch_exp_difference_le (a*b/(T : ℝ)) 0 (le_refl 0) hab
    simp only [neg_zero, Real.exp_zero, sub_zero] at hexp
    have hprod : a*b ≤ δ*(a+b) := by
      rcases hsmall with h | h
      · nlinarith [mul_nonneg hδ.le ha.le, mul_nonneg (sub_nonneg.mpr h) hb.le]
      · nlinarith [mul_nonneg hδ.le hb.le, mul_nonneg (sub_nonneg.mpr h) ha.le]
    have hdiv := div_le_div_of_nonneg_right hprod hT.le
    change μ.real (E \ G) ≤ _
    linarith
  · -- With positive shifted gaps, subtract the shifted strict-order mass.
    have hA : δ < a := lt_of_not_ge (fun h => hsmall (Or.inl h))
    have hB : δ < b := lt_of_not_ge (fun h => hsmall (Or.inr h))
    have hG : μ.real G = 1 - Real.exp (-((a-δ)*(b-δ)/(T : ℝ))) := by
      change ((Measure.pi fun i : Fin 2 => (brownianBridgeLaw hT (![x,x+a] i)
        (![y,y+b] i) standardWienerPathLaw : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))) _).toReal = _
      rw [ch_central_pair_shifted_order_mass T hT x y a b δ hA hB,
        ENNReal.toReal_ofReal]
      · congr 2
        ring
      · have he : Real.exp (-((a-δ)*(b-δ)/(T : ℝ))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr
            (div_nonneg (mul_nonneg (sub_nonneg.mpr hA.le) (sub_nonneg.mpr hB.le)) hT.le))
        rw [show -((a-δ)*(b-δ)) / (T : ℝ) = -((a-δ)*(b-δ)/(T : ℝ)) by ring]
        linarith
    have hv : 0 ≤ (a-δ)*(b-δ)/(T : ℝ) :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hA.le) (sub_nonneg.mpr hB.le)) hT.le
    have hp : (a-δ)*(b-δ) ≤ a*b := by
      nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hA.le), mul_nonneg hδ.le hb.le]
    have hvu := div_le_div_of_nonneg_right hp hT.le
    have hexp := ch_exp_difference_le (a*b/(T : ℝ)) ((a-δ)*(b-δ)/(T : ℝ)) hv hvu
    have hdiff : a*b/(T : ℝ) - (a-δ)*(b-δ)/(T : ℝ) ≤ δ*(a+b)/T := by
      have : a*b - (a-δ)*(b-δ) ≤ δ*(a+b) := by nlinarith [sq_nonneg δ]
      simpa only [sub_div] using div_le_div_of_nonneg_right this hT.le
    change μ.real (E \ G) ≤ _
    rw [measureReal_sdiff hGsub hGmeas (measure_ne_top μ E), hE, hG]
    linarith

end PathLaws.DL
