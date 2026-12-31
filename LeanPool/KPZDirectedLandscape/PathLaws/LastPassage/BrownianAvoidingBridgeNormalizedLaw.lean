/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAvoidingBridgeLawContinuity
public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.AffineRescaling

/-! Normalized expectations for avoiding bridge couplings. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.DL

/-- The normalized bounded-test expectations converge when the limiting
acceptance mass is positive, by `tendsto_normalizedBridge_avoiding_numerator`
(Corwin–Hammond, Lemma 2.5 and equation (58)). -/
theorem tendsto_normalizedBridge_avoiding_expectation {n : ℕ}
    (x y : Fin n → ℝ) (barrier : C(Set.Icc (0 : ℝ) 1, ℝ)) (c : ℝ)
    (xs ys : ℕ → Fin n → ℝ) (bs : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ)) (cs : ℕ → ℝ)
    (hx : Filter.Tendsto xs Filter.atTop (nhds x))
    (hy : Filter.Tendsto ys Filter.atTop (nhds y))
    (hb : Filter.Tendsto bs Filter.atTop (nhds barrier))
    (hc : Filter.Tendsto cs Filter.atTop (nhds c))
    (hcpos : 0 < c) (hxo : StrictMono x) (hyo : StrictMono y)
    (hxb : ∀ i, barrier ⟨0, by norm_num⟩ < x i)
    (hyb : ∀ i, barrier ⟨1, by norm_num⟩ < y i)
    (test : (Fin n → C(Set.Icc (0 : ℝ) 1, ℝ)) → ℝ)
    (htest : Continuous test) (M : ℝ) (hM : ∀ X, ‖test X‖ ≤ M) :
    let μ : Measure (Fin n → NonnegativePath) :=
      Measure.pi fun _ => (standardWienerPathLaw : Measure NonnegativePath)
    let A := fun b : C(Set.Icc (0 : ℝ) 1, ℝ) =>
      {X : Fin n → C(Set.Icc (0 : ℝ) 1, ℝ) |
        (∀ i u, b u < X i u) ∧ ∀ u, StrictMono (fun i => X i u)}
    let R := fun (a b : Fin n → ℝ) (s : ℝ) (w : Fin n → NonnegativePath) i =>
      normalizedBridgePath (a i) (b i) s (w i)
    0 < (∫ w, (A barrier).indicator (fun _ => (1 : ℝ)) (R x y c w) ∂μ) →
    Filter.Tendsto
      (fun k => (∫ w, (A (bs k)).indicator test (R (xs k) (ys k) (cs k) w) ∂μ) /
        (∫ w, (A (bs k)).indicator (fun _ => (1 : ℝ)) (R (xs k) (ys k) (cs k) w) ∂μ))
      Filter.atTop (nhds ((∫ w, (A barrier).indicator test (R x y c w) ∂μ) /
        (∫ w, (A barrier).indicator (fun _ => (1 : ℝ)) (R x y c w) ∂μ))) := by
  intro μ A R hpos
  -- Apply dominated convergence to the test and to the constant-one test.
  have hn := tendsto_normalizedBridge_avoiding_numerator x y barrier c xs ys bs cs
    hx hy hb hc hcpos hxo hyo hxb hyb test htest M hM
  have hd := tendsto_normalizedBridge_avoiding_numerator x y barrier c xs ys bs cs
    hx hy hb hc hcpos hxo hyo hxb hyb (fun _ => 1) continuous_const 1 (by simp)
  -- Division is continuous at the positive limiting acceptance mass.
  exact hn.2.2.div hd.2.2 (ne_of_gt hpos)

/-- The coupled rows have the product of their coordinate laws, by
`Measure.pi_map_pi` and `measurable_normalizedBridgePath`. -/
theorem map_normalizedBridge_product {n : ℕ} (x y : Fin n → ℝ) (c : ℝ) :
    (Measure.pi (fun _ : Fin n => (standardWienerPathLaw : Measure NonnegativePath))).map
      (fun w i => normalizedBridgePath (x i) (y i) c (w i)) =
    Measure.pi (fun i => (standardWienerPathLaw : Measure NonnegativePath).map
      (normalizedBridgePath (x i) (y i) c)) := by
  -- Apply the coordinatewise product-map identity.
  exact Measure.pi_map_pi (fun i => (measurable_normalizedBridgePath (x i) (y i) c).aemeasurable)


/-- The physical bridge, parametrized by the unit interval, has the coupled
normalized law, by `map_affineBridgeRescale_brownianBridgeLaw`
(Corwin–Hammond, Lemma 2.5). -/
theorem map_physicalBridge_eq_normalized (L : ℝ≥0) (hL : 0 < L) (a x y : ℝ) :
    let H : (a : ℝ) + (L : ℝ) * 0 < a + (L : ℝ) * 1 := by
      have hp : (0 : ℝ) < L := by exact_mod_cast hL
      linarith
    (brownianBridgeLaw H x y standardWienerPathLaw :
      Measure C(Set.Icc (a + (L : ℝ) * 0) (a + (L : ℝ) * 1), ℝ)).map
      (fun p => p.comp (BrownianBridgeGibbs.affineIntervalTime L a)) =
    (standardWienerPathLaw : Measure NonnegativePath).map
      (normalizedBridgePath x y (Real.sqrt L)) := by
  intro H
  let s := Real.sqrt (L : ℝ)
  have hs : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast hL)
  let F : C(Set.Icc (0 : ℝ) 1, ℝ) → C(Set.Icc (0 : ℝ) 1, ℝ) :=
    fun p => ContinuousMap.const _ x + (y - x) •
      (⟨fun u => (u : ℝ), continuous_subtypeVal⟩ : C(Set.Icc (0 : ℝ) 1, ℝ)) + s • p
  have hF : Measurable F := by
    apply Continuous.measurable
    dsimp [F]
    fun_prop
  let G := BrownianBridgeGibbs.affineBridgeRescale (a := 0) (b := 1)
    L a (-(s⁻¹ * x)) (s⁻¹ * (x-y))
  -- Center and rescale the physical bridge to the standard unit bridge.
  have hm := BrownianBridgeGibbs.map_affineBridgeRescale_brownianBridgeLaw
    (a := 0) (b := 1) (by norm_num) L hL a (-(s⁻¹ * x)) (s⁻¹ * (x-y)) x y
    standardWienerPathLaw standardWienerPathLaw standardWienerPathLaw_isBrownian
    standardWienerPathLaw_isBrownian
  have hm' : (brownianBridgeLaw H x y standardWienerPathLaw :
      Measure C(Set.Icc (a + (L : ℝ) * 0) (a + (L : ℝ) * 1), ℝ)).map G =
      (brownianBridgeLaw (by norm_num : (0 : ℝ) < 1) 0 0 standardWienerPathLaw :
        Measure C(Set.Icc (0 : ℝ) 1, ℝ)) := by
    convert hm using 1; dsimp [s]; ring_nf
  -- Undo the scaling and add back the endpoint chord.
  have hfG : F ∘ G = fun p => p.comp (BrownianBridgeGibbs.affineIntervalTime L a) := by
    funext p
    ext u
    change x + (y-x) * u.val + s * (s⁻¹ * p (BrownianBridgeGibbs.affineIntervalTime L a u) +
      -(s⁻¹*x) + (s⁻¹*(x-y))*u.val) = p (BrownianBridgeGibbs.affineIntervalTime L a u)
    field_simp [ne_of_gt hs]; ring
  have hfB : F ∘ brownianBridgePath (by norm_num : (0 : ℝ) < 1) 0 0 =
      normalizedBridgePath x y s := by
    funext w
    rfl
  -- Map the two identified laws through the inverse affine transformation.
  have he := congrArg (fun μ : Measure C(Set.Icc (0 : ℝ) 1, ℝ) => μ.map F) hm'
  rw [Measure.map_map hF (BrownianBridgeGibbs.continuous_affineBridgeRescale L a _ _).measurable,
    hfG] at he
  change _ = ((standardWienerPathLaw : Measure NonnegativePath).map
    (brownianBridgePath _ 0 0)).map F at he
  rw [Measure.map_map hF (measurable_brownianBridgePath _ 0 0), hfB] at he
  exact he


/-- The unit-time image of the independent physical bridge product is the
coupled product, by `map_physicalBridge_eq_normalized` and `Measure.pi_map_pi`
(Corwin–Hammond, Lemma 2.5). -/
theorem map_physicalBridge_product_eq_normalized {n : ℕ} (L : ℝ≥0) (hL : 0 < L)
    (a : ℝ) (x y : Fin n → ℝ) :
    let H : (a : ℝ) + (L : ℝ) * 0 < a + (L : ℝ) * 1 := by
      have hp : (0 : ℝ) < L := by exact_mod_cast hL
      linarith
    (Measure.pi (fun i => (brownianBridgeLaw H (x i) (y i) standardWienerPathLaw :
      Measure C(Set.Icc (a + (L : ℝ) * 0) (a + (L : ℝ) * 1), ℝ)))).map
      (fun p i => (p i).comp (BrownianBridgeGibbs.affineIntervalTime L a)) =
    (Measure.pi (fun _ : Fin n => (standardWienerPathLaw : Measure NonnegativePath))).map
      (fun w i => normalizedBridgePath (x i) (y i) (Real.sqrt L) (w i)) := by
  intro H
  -- Map the independent physical coordinates and identify each scalar law.
  rw [Measure.pi_map_pi (fun _ => (by
    apply Continuous.measurable
    fun_prop : Measurable (fun p : C(Set.Icc (a + (L : ℝ) * 0)
      (a + (L : ℝ) * 1), ℝ) => p.comp (BrownianBridgeGibbs.affineIntervalTime L a))).aemeasurable),
    map_normalizedBridge_product]
  congr 1
  funext i
  exact map_physicalBridge_eq_normalized L hL a (x i) (y i)


/-- The coupled indicator integrals are the integrals against the restricted
product law, by `map_normalizedBridge_product` and `integral_indicator`
(Corwin–Hammond, equation (58)). -/
theorem normalizedBridge_indicator_integrals {n : ℕ} (x y : Fin n → ℝ) (c : ℝ)
    (barrier : C(Set.Icc (0 : ℝ) 1, ℝ))
    (test : (Fin n → C(Set.Icc (0 : ℝ) 1, ℝ)) → ℝ)
    (htest : Continuous test) (M : ℝ) (hM : ∀ X, ‖test X‖ ≤ M) :
    let μ : Measure (Fin n → NonnegativePath) :=
      Measure.pi fun _ => (standardWienerPathLaw : Measure NonnegativePath)
    let R := fun (w : Fin n → NonnegativePath) i => normalizedBridgePath (x i) (y i) c (w i)
    let Q := μ.map R
    let A := {X : Fin n → C(Set.Icc (0 : ℝ) 1, ℝ) |
      (∀ i u, barrier u < X i u) ∧ ∀ u, StrictMono (fun i => X i u)}
    Integrable (fun w => A.indicator test (R w)) μ ∧
    Integrable test (Q.restrict A) ∧
    (∫ w, A.indicator test (R w) ∂μ) = ∫ X in A, test X ∂Q := by
  intro μ R Q A
  have hR : Measurable R := by
    apply Measurable.of_eval
    intro i
    exact (measurable_normalizedBridgePath (x i) (y i) c).comp (measurable_pi_apply i)
  have hA : MeasurableSet A := measurableSet_normalizedBridge_avoiding barrier
  let : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2
    inferInstance
  -- A bounded test and its indicator are integrable under the product law.
  have hq : Integrable test Q := Integrable.of_bound htest.aestronglyMeasurable M
    (Filter.Eventually.of_forall hM)
  have hi : Integrable (A.indicator test) Q := hq.indicator hA
  have hp : Integrable (fun w => A.indicator test (R w)) μ :=
    (integrable_map_measure (htest.measurable.indicator hA).aestronglyMeasurable
      hR.aemeasurable).1 hi
  refine ⟨hp, hq.integrableOn, ?_⟩
  -- Change variables to the coupled law, then restrict to the avoiding event.
  rw [← integral_map_of_stronglyMeasurable hR
    (htest.stronglyMeasurable.indicator hA), integral_indicator hA]


/-- Bounded tests under the normalized restrictions of the transported physical
bridge products converge as the positive window lengths, endpoints and barrier
converge, provided the limiting acceptance mass is positive. This combines
`map_physicalBridge_product_eq_normalized` and
`tendsto_normalizedBridge_avoiding_expectation` (Corwin–Hammond, equation (58)). -/
theorem tendsto_physicalBridge_avoiding_expectation {n : ℕ}
    (L : {l : ℝ≥0 // 0 < l}) (Ls : ℕ → {l : ℝ≥0 // 0 < l})
    (t : ℝ) (ts : ℕ → ℝ)
    (x y : Fin n → ℝ) (xs ys : ℕ → Fin n → ℝ)
    (barrier : C(Set.Icc (0 : ℝ) 1, ℝ))
    (bs : ℕ → C(Set.Icc (0 : ℝ) 1, ℝ))
    (hL : Filter.Tendsto (fun k => (Ls k : ℝ≥0) : ℕ → ℝ≥0) Filter.atTop (nhds (L : ℝ≥0)))
    (hx : Filter.Tendsto xs Filter.atTop (nhds x))
    (hy : Filter.Tendsto ys Filter.atTop (nhds y))
    (hb : Filter.Tendsto bs Filter.atTop (nhds barrier))
    (hxo : StrictMono x) (hyo : StrictMono y)
    (hxb : ∀ i, barrier ⟨0, by norm_num⟩ < x i)
    (hyb : ∀ i, barrier ⟨1, by norm_num⟩ < y i)
    (test : (Fin n → C(Set.Icc (0 : ℝ) 1, ℝ)) → ℝ)
    (htest : Continuous test) (M : ℝ) (hM : ∀ X, ‖test X‖ ≤ M) :
    let A := fun b : C(Set.Icc (0 : ℝ) 1, ℝ) =>
      {X : Fin n → C(Set.Icc (0 : ℝ) 1, ℝ) |
        (∀ i u, b u < X i u) ∧ ∀ u, StrictMono (fun i => X i u)}
    let Q := fun (l : {l : ℝ≥0 // 0 < l}) (z : ℝ) (a b : Fin n → ℝ) =>
      let H : (z : ℝ) + (l.val : ℝ) * 0 < z + (l.val : ℝ) * 1 := by
        have hp : (0 : ℝ) < l.val := by exact_mod_cast l.property
        linarith
      (Measure.pi (fun i => (brownianBridgeLaw H (a i) (b i) standardWienerPathLaw :
        Measure C(Set.Icc (z + (l.val : ℝ) * 0) (z + (l.val : ℝ) * 1), ℝ)))).map
        (fun p i => (p i).comp (BrownianBridgeGibbs.affineIntervalTime l.val z))
    Integrable (fun _ => (1 : ℝ)) ((Q L t x y).restrict (A barrier)) ∧
    (0 < (∫ _X in A barrier, (1 : ℝ) ∂(Q L t x y)) →
      (∀ k, Integrable test ((Q (Ls k) (ts k) (xs k) (ys k)).restrict (A (bs k))) ∧
        Integrable (fun _ => (1 : ℝ)) ((Q (Ls k) (ts k) (xs k) (ys k)).restrict (A (bs k)))) ∧
      Integrable test ((Q L t x y).restrict (A barrier)) ∧
      (∀ᶠ k in Filter.atTop, 0 < (∫ _X in A (bs k), (1 : ℝ) ∂(Q (Ls k) (ts k) (xs k) (ys k)))) ∧
      Filter.Tendsto
        (fun k => (∫ X in A (bs k), test X ∂(Q (Ls k) (ts k) (xs k) (ys k))) /
          (∫ _X in A (bs k), (1 : ℝ) ∂(Q (Ls k) (ts k) (xs k) (ys k)))) Filter.atTop
        (nhds ((∫ X in A barrier, test X ∂(Q L t x y)) /
          (∫ _X in A barrier, (1 : ℝ) ∂(Q L t x y))))) := by
  intro A Q
  let μ : Measure (Fin n → NonnegativePath) :=
    Measure.pi fun _ => (standardWienerPathLaw : Measure NonnegativePath)
  let R := fun (a b : Fin n → ℝ) (s : ℝ) (w : Fin n → NonnegativePath) i =>
    normalizedBridgePath (a i) (b i) s (w i)
  have hQ (l : {l : ℝ≥0 // 0 < l}) (z : ℝ) (a b : Fin n → ℝ) :
      Q l z a b = μ.map (R a b (Real.sqrt l.val)) :=
    map_physicalBridge_product_eq_normalized l.val l.property z a b
  have hi (l : {l : ℝ≥0 // 0 < l}) (z : ℝ) (a b : Fin n → ℝ)
      (barr : C(Set.Icc (0 : ℝ) 1, ℝ)) (f : (Fin n → C(Set.Icc (0 : ℝ) 1, ℝ)) → ℝ)
      (hf : Continuous f) (B : ℝ) (hB : ∀ X, ‖f X‖ ≤ B) :
      Integrable f ((Q l z a b).restrict (A barr)) ∧
      (∫ w, (A barr).indicator f (R a b (Real.sqrt l.val) w) ∂μ) =
        ∫ X in A barr, f X ∂(Q l z a b) := by
    rw [hQ]
    exact (normalizedBridge_indicator_integrals a b (Real.sqrt l.val) barr f hf B hB).2
  have hone := hi L t x y barrier (fun _ => 1) continuous_const 1 (by simp)
  refine ⟨hone.1, fun hp => ?_⟩
  -- The numerator and acceptance integrals are those of the coupled law.
  have htesteq := hi L t x y barrier test htest M hM
  have hseq (k) := hi (Ls k) (ts k) (xs k) (ys k) (bs k) test htest M hM
  have hseqone (k) := hi (Ls k) (ts k) (xs k) (ys k) (bs k) (fun _ => 1)
    continuous_const 1 (by simp)
  refine ⟨fun k => ⟨(hseq k).1, (hseqone k).1⟩, htesteq.1, ?_⟩
  -- Continuity of the square root converts convergence of positive lengths.
  have hs : Filter.Tendsto (fun k => Real.sqrt (Ls k).val) Filter.atTop
      (nhds (Real.sqrt L.val)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp
      (NNReal.continuous_coe.continuousAt.tendsto.comp hL)
  have hspos : 0 < Real.sqrt (L.val : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast L.property)
  have hm := (tendsto_normalizedBridge_avoiding_numerator x y barrier (Real.sqrt L.val)
    xs ys bs (fun k => Real.sqrt (Ls k).val) hx hy hb hs hspos hxo hyo hxb hyb
    (fun _ => 1) continuous_const 1 (by simp)).2.2
  change Filter.Tendsto (fun k => ∫ w, (A (bs k)).indicator (fun _ => (1 : ℝ))
    (R (xs k) (ys k) (Real.sqrt (Ls k).val) w) ∂μ) Filter.atTop
      (nhds (∫ w, (A barrier).indicator (fun _ => (1 : ℝ)) (R x y (Real.sqrt L.val) w) ∂μ)) at hm
  simp only [(hseqone _).2, hone.2] at hm
  refine ⟨hm.eventually (eventually_gt_nhds hp), ?_⟩
  have ht := tendsto_normalizedBridge_avoiding_expectation x y barrier (Real.sqrt L.val)
    xs ys bs (fun k => Real.sqrt (Ls k).val) hx hy hb hs hspos hxo hyo hxb hyb test htest M hM
    (by rw [hone.2]; exact hp)
  change Filter.Tendsto (fun k =>
    (∫ w, (A (bs k)).indicator test (R (xs k) (ys k) (Real.sqrt (Ls k).val) w) ∂μ) /
    (∫ w, (A (bs k)).indicator (fun _ => (1 : ℝ)) (R (xs k) (ys k) (Real.sqrt (Ls k).val) w) ∂μ))
    Filter.atTop (nhds ((∫ w, (A barrier).indicator test (R x y (Real.sqrt L.val) w) ∂μ) /
    (∫ w, (A barrier).indicator (fun _ => (1 : ℝ)) (R x y (Real.sqrt L.val) w) ∂μ))) at ht
  simp only [(hseq _).2, (hseqone _).2, htesteq.2, hone.2] at ht
  exact ht


/-- Restricting the transported physical product to strict avoidance is the
transport of the physical product restricted to the corresponding event, by
`Measure.restrict_map` (Corwin–Hammond, equation (58)). -/
theorem physicalBridge_avoiding_restriction {n : ℕ} (L : ℝ≥0) (hL : 0 < L)
    (a : ℝ) (x y : Fin n → ℝ) (barrier : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    let H : (a : ℝ) + (L : ℝ) * 0 < a + (L : ℝ) * 1 := by
      have hp : (0 : ℝ) < L := by exact_mod_cast hL
      linarith
    let P := Measure.pi (fun i => (brownianBridgeLaw H (x i) (y i) standardWienerPathLaw :
      Measure C(Set.Icc (a + (L : ℝ) * 0) (a + (L : ℝ) * 1), ℝ)))
    let T := fun p i => (p i).comp (BrownianBridgeGibbs.affineIntervalTime L a)
    let A := {X : Fin n → C(Set.Icc (0 : ℝ) 1, ℝ) |
      (∀ i u, barrier u < X i u) ∧ ∀ u, StrictMono (fun i => X i u)}
    ((P.map T) A)⁻¹ • ((P.map T).restrict A) =
      ((P.map T) A)⁻¹ • ((P.restrict (T ⁻¹' A)).map T) := by
  intro H P T A
  -- The coordinatewise time parametrization is measurable.
  have hT : Measurable T := by
    apply Measurable.of_eval
    intro i
    have hc : Continuous (fun p : C(Set.Icc (a + (L : ℝ) * 0)
        (a + (L : ℝ) * 1), ℝ) => p.comp (BrownianBridgeGibbs.affineIntervalTime L a)) := by
      fun_prop
    exact hc.measurable.comp (measurable_pi_apply i)
  -- Restriction commutes with the measurable transport, including normalization.
  rw [Measure.restrict_map hT (measurableSet_normalizedBridge_avoiding barrier)]


/-- The integral under a normalized restriction is the quotient of its
restricted integral by the acceptance mass, by `integral_smul_measure` and
`integral_indicator_one` (Corwin–Hammond, equation (58)). -/
theorem integral_normalized_avoiding_restriction {n : ℕ}
    (Q : Measure (Fin n → C(Set.Icc (0 : ℝ) 1, ℝ)))
    (barrier : C(Set.Icc (0 : ℝ) 1, ℝ))
    (f : (Fin n → C(Set.Icc (0 : ℝ) 1, ℝ)) → ℝ) :
    let A := {X : Fin n → C(Set.Icc (0 : ℝ) 1, ℝ) |
      (∀ i u, barrier u < X i u) ∧ ∀ u, StrictMono (fun i => X i u)}
    0 < Q A → Integrable f (Q.restrict A) →
    Integrable (fun _ => (1 : ℝ)) (Q.restrict A) →
    Integrable f ((Q A)⁻¹ • Q.restrict A) ∧
    (∫ X, f X ∂((Q A)⁻¹ • Q.restrict A)) =
      (∫ X in A, f X ∂Q) / (∫ _X in A, (1 : ℝ) ∂Q) := by
  intro A hp hf hone
  -- Positivity makes the inverse mass finite, preserving integrability.
  refine ⟨hf.smul_measure (ENNReal.inv_ne_top.mpr (ne_of_gt hp)), ?_⟩
  -- Scalar multiplication of the restricted measure gives the quotient.
  rw [integral_smul_measure, setIntegral_const]
  simp [Measure.real, ENNReal.toReal_inv, smul_eq_mul, div_eq_mul_inv, mul_comm]

end PathLaws.DL
