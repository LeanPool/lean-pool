/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVParabolicBridgeClearance
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianAvoidingBridgeMonotone
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.BridgeSpatialScale

/-! Physical-time bridge transport for Dauvergne–Virág Lemma 7.3, Step 3. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set PathLaws.BrownianBridgeGibbs PathLaws.DL
open scoped NNReal

namespace PathLaws

noncomputable section

/-- The inverse of unit-time parametrization on a positive interval, used in
Dauvergne–Virág Lemma 7.3, Step 3. -/
def dvInverseBridgeTime {T : ℝ} (hT : 0 < T) : C(Icc (0 : ℝ) T, Icc (0 : ℝ) 1) :=
  ⟨fun u => ⟨u.val / T, div_nonneg u.property.1 hT.le, (div_le_one hT).2 u.property.2⟩,
    by fun_prop⟩

/-- Physical-time and variance-two transport of a unit-time path in
Dauvergne–Virág Lemma 7.3, Step 3. -/
def dvPhysicalBridgePath {T : ℝ} (hT : 0 < T)
    (p : C(Icc (0 : ℝ) 1, ℝ)) : C(Icc (0 : ℝ) T, ℝ) :=
  Real.sqrt 2 • p.comp (dvInverseBridgeTime hT)

/-- The transport is measurable by continuity of evaluation, as used in
Dauvergne–Virág Lemma 7.3, Step 3. -/
theorem measurable_dvPhysicalBridgePath {T : ℝ} (hT : 0 < T) :
    Measurable (dvPhysicalBridgePath hT) := by
  apply Continuous.measurable
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : C(Icc (0 : ℝ) 1, ℝ) × Icc (0 : ℝ) T =>
    Real.sqrt 2 * q.1 (dvInverseBridgeTime hT q.2))
  exact continuous_const.mul (Continuous.eval continuous_fst
    ((dvInverseBridgeTime hT).continuous.comp continuous_snd))

/-- The unit-time bridge law maps to the literal variance-two physical bridge
law by `map_bridgeTimeChange_brownianBridgeLaw` and
`map_smul_brownianBridgeLaw_variance_two` (DV Lemma 7.3, Step 3). -/
theorem map_dvPhysicalBridgePath_unitBridgeKernel {T : ℝ} (hT : 0 < T)
    (x y : ℝ) :
    (unitBridgeKernel standardWienerPathLaw
      (⟨T, hT⟩, (x / Real.sqrt 2, y / Real.sqrt 2)) :
        Measure C(Icc (0 : ℝ) 1, ℝ)).map (dvPhysicalBridgePath hT) =
    (brownianBridgeLaw hT x y (scaledPathLaw 2 standardWienerPathLaw) :
      Measure C(Icc (0 : ℝ) T, ℝ)) := by
  -- The two time changes cancel pointwise on the physical interval.
  have hinv (p : C(Icc (0 : ℝ) T, ℝ)) :
      dvPhysicalBridgePath hT (bridgeTimeChange hT p) = Real.sqrt 2 • p := by
    ext u
    change Real.sqrt 2 * p (bridgeUnitTime hT (dvInverseBridgeTime hT u)) =
      Real.sqrt 2 * p u
    congr 1
    congr 1
    apply Subtype.ext
    change 0 + (T - 0) * (u.val / T) = u.val
    simp only [zero_add, sub_zero]
    exact mul_div_cancel₀ _ hT.ne'
  -- Push the bridge law through the two maps and apply spatial scaling.
  rw [← map_smul_brownianBridgeLaw_variance_two hT standardWienerPathLaw]
  have hmap := map_bridgeTimeChange_brownianBridgeLaw standardWienerPathLaw hT
    (x / Real.sqrt 2) (y / Real.sqrt 2)
  simp only [sub_zero] at hmap
  rw [← hmap]
  rw [Measure.map_map (measurable_dvPhysicalBridgePath hT)
    (continuous_bridgeTimeChange hT).measurable]
  congr 1
  funext p
  exact hinv p

/-- Coordinatewise physical transport maps the independent unit bridge product
to `dvBridgeProduct`, by `Measure.pi_map_pi` and
`map_dvPhysicalBridgePath_unitBridgeKernel` (DV Lemma 7.3, Step 3). -/
theorem map_dvPhysicalBridgePath_product {n : ℕ} {T : ℝ} (hT : 0 < T)
    (x y : Fin (n + 1) → ℝ) :
    (Measure.pi fun i => (unitBridgeKernel standardWienerPathLaw
      (⟨T, hT⟩, (x i / Real.sqrt 2, y i / Real.sqrt 2)) :
        Measure C(Icc (0 : ℝ) 1, ℝ))).map
          (fun p i => dvPhysicalBridgePath hT (p i)) =
      dvBridgeProduct hT x y standardWienerPathLaw := by
  -- Push each independent coordinate through the single-bridge transport.
  rw [Measure.pi_map_pi (fun _ => (measurable_dvPhysicalBridgePath hT).aemeasurable)]
  unfold dvBridgeProduct
  congr 1
  funext i
  exact map_dvPhysicalBridgePath_unitBridgeKernel hT (x i) (y i)

/-- The physical and unit clocks are inverse, as required for the bridge
transport in DV Lemma 7.3, Step 3. -/
theorem dvInverseBridgeTime_bridgeUnitTime {T : ℝ} (hT : 0 < T)
    (u : Icc (0 : ℝ) 1) : dvInverseBridgeTime hT (bridgeUnitTime hT u) = u := by
  -- Cancel the positive duration in the unit clock.
  apply Subtype.ext
  change (0 + (T - 0) * u.val) / T = u.val
  simp only [zero_add, sub_zero]
  exact mul_div_cancel_left₀ _ hT.ne'

/-- The unit and physical clocks are inverse, as required for the bridge
transport in DV Lemma 7.3, Step 3. -/
theorem bridgeUnitTime_dvInverseBridgeTime {T : ℝ} (hT : 0 < T)
    (u : Icc (0 : ℝ) T) : bridgeUnitTime hT (dvInverseBridgeTime hT u) = u := by
  -- Cancel the positive duration in the physical clock.
  apply Subtype.ext
  change 0 + (T - 0) * (u.val / T) = u.val
  simp only [zero_add, sub_zero]
  exact mul_div_cancel₀ _ hT.ne'

/-- The physical strict avoidance event pulls back exactly to the normalized
avoidance event, by the inverse clock and positive spatial scaling
(DV Lemma 7.3, Step 3). -/
theorem dvPhysicalBridgePath_preimage_avoiding {n : ℕ} {T : ℝ} (hT : 0 < T)
    (wall : C(Icc (0 : ℝ) T, ℝ)) :
    (fun p : Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ) =>
      fun i => dvPhysicalBridgePath hT (p i)) ⁻¹'
      {p | (∀ i u, wall u < p i u) ∧ ∀ u, StrictMono (fun i => p i u)} =
    {p | (∀ i u, wall (bridgeUnitTime hT u) / Real.sqrt 2 < p i u) ∧
      ∀ u, StrictMono (fun i => p i u)} := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  ext p
  change ((∀ i u, wall u < Real.sqrt 2 * p i (dvInverseBridgeTime hT u)) ∧
    ∀ u, StrictMono (fun i => Real.sqrt 2 * p i (dvInverseBridgeTime hT u))) ↔ _
  constructor
  · rintro ⟨hw, ho⟩
    -- Evaluate the physical inequalities at the forward clock.
    constructor
    · intro i u
      have h := hw i (bridgeUnitTime hT u)
      rw [dvInverseBridgeTime_bridgeUnitTime] at h
      exact (div_lt_iff₀ hs).2 (by simpa [mul_comm] using h)
    · intro u i j hij
      have h := ho (bridgeUnitTime hT u) hij
      rw [dvInverseBridgeTime_bridgeUnitTime] at h
      exact lt_of_mul_lt_mul_left h hs.le
  · rintro ⟨hw, ho⟩
    -- Evaluate the normalized inequalities at the inverse clock.
    constructor
    · intro i u
      have h := hw i (dvInverseBridgeTime hT u)
      rw [bridgeUnitTime_dvInverseBridgeTime] at h
      have h' := (div_lt_iff₀ hs).1 h
      simpa [mul_comm] using h'
    · intro u i j hij
      exact mul_lt_mul_of_pos_left (ho (dvInverseBridgeTime hT u) hij) hs

/-- Conditioning the normalized product on strict avoidance transports to the
literal conditioned physical product, by `map_cond_preimage` and
`map_dvPhysicalBridgePath_product` (DV Lemma 7.3, Step 3). -/
theorem map_dvPhysicalBridgePath_conditioned {n : ℕ} {T : ℝ} (hT : 0 < T)
    (x y : Fin (n + 1) → ℝ) (wall : C(Icc (0 : ℝ) T, ℝ)) :
    (cond (Measure.pi fun i => (unitBridgeKernel standardWienerPathLaw
      (⟨T, hT⟩, (x i / Real.sqrt 2, y i / Real.sqrt 2)) :
        Measure C(Icc (0 : ℝ) 1, ℝ)))
      {p | (∀ i u, wall (bridgeUnitTime hT u) / Real.sqrt 2 < p i u) ∧
        ∀ u, StrictMono (fun i => p i u)}).map
          (fun p i => dvPhysicalBridgePath hT (p i)) =
    cond (dvBridgeProduct hT x y standardWienerPathLaw)
      {p | (∀ i u, wall u < p i u) ∧ ∀ u, StrictMono (fun i => p i u)} := by
  -- Identify the conditioning event as an exact preimage, then map the product.
  have hm : Measurable (fun p : Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ) =>
      fun i => dvPhysicalBridgePath hT (p i)) :=
    Measurable.of_eval fun i => (measurable_dvPhysicalBridgePath hT).comp
      (measurable_pi_apply i)
  rw [← dvPhysicalBridgePath_preimage_avoiding hT wall,
    map_cond_preimage _ _ hm _ (measurableSet_physical_avoiding T wall),
    map_dvPhysicalBridgePath_product]

/-- Pointwise ordered physical paths compare clearance probabilities under their
coupling, by the downward closure of `dvBridgeClearance` (DV Lemma 7.3,
Step 3). -/
theorem dvBridgeClearance_le_of_ordered_coupling {n : ℕ} {T δ v₀ v₁ : ℝ}
    (Q : Measure ((Fin (n + 1) → C(Icc (0 : ℝ) T, ℝ)) ×
      (Fin (n + 1) → C(Icc (0 : ℝ) T, ℝ))))
    (horder : ∀ᵐ z ∂Q, ∀ i u, z.1 i u ≤ z.2 i u) :
    (Q.map Prod.snd) (dvBridgeClearance δ v₀ v₁) ≤
      (Q.map Prod.fst) (dvBridgeClearance δ v₀ v₁) := by
  -- Pull both clearance events back to the joint law.
  rw [Measure.map_apply measurable_snd measurableSet_dvBridgeClearance,
    Measure.map_apply measurable_fst measurableSet_dvBridgeClearance]
  apply measure_mono_ae
  filter_upwards [horder] with z hz
  intro hc u
  -- The upper path clears the chord only if the lower path clears it too.
  have hh := hz (Fin.last n) u
  have hc' := hc u
  linarith

/-- The physical variance-two avoiding bridge products admit an all-times
ordered coupling, by `brownian_avoiding_bridge_ordered_coupling` and
`map_dvPhysicalBridgePath_conditioned` (DV Lemma 7.3, Step 3). -/
theorem dvPhysicalBridge_ordered_coupling (T : ℝ) (hT : 0 < T) (n : ℕ)
    (f g : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (x y X Y : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (hy : StrictMono y) (hX : StrictMono X) (hY : StrictMono Y)
    (hfx : ∀ i, f 0 < x i) (hfy : ∀ i, f T < y i)
    (hgX : ∀ i, g 0 < X i) (hgY : ∀ i, g T < Y i)
    (hxx : ∀ i, x i ≤ X i) (hyy : ∀ i, y i ≤ Y i)
    (hfg : ∀ t ∈ Icc 0 T, f t ≤ g t) :
    ∃ Q : ProbabilityMeasure ((Fin (n + 1) → C(Icc (0 : ℝ) T, ℝ)) ×
      (Fin (n + 1) → C(Icc (0 : ℝ) T, ℝ))),
      (Q.map Prod.fst : Measure _) = cond (dvBridgeProduct hT x y standardWienerPathLaw)
        {p | (∀ i u, f u.val < p i u) ∧ ∀ u, StrictMono (fun i => p i u)} ∧
      (Q.map Prod.snd : Measure _) = cond (dvBridgeProduct hT X Y standardWienerPathLaw)
        {p | (∀ i u, g u.val < p i u) ∧ ∀ u, StrictMono (fun i => p i u)} ∧
      (∀ᵐ z ∂(Q : Measure ((Fin (n + 1) → C(Icc (0 : ℝ) T, ℝ)) ×
        (Fin (n + 1) → C(Icc (0 : ℝ) T, ℝ)))), ∀ i u, z.1 i u ≤ z.2 i u) := by
  -- Scale endpoints and walls together before applying the normalized coupling.
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  let f' : ℝ → ℝ := fun t => f t / Real.sqrt 2
  let g' : ℝ → ℝ := fun t => g t / Real.sqrt 2
  have hf' : ContinuousOn f' (Icc 0 T) := hf.div_const _
  have hg' : ContinuousOn g' (Icc 0 T) := hg.div_const _
  obtain ⟨R, hR₁, hR₂, hRord⟩ :=
    brownian_avoiding_bridge_ordered_coupling T hT n f' g' hf' hg'
      (fun i => x i / Real.sqrt 2) (fun i => y i / Real.sqrt 2)
      (fun i => X i / Real.sqrt 2) (fun i => Y i / Real.sqrt 2)
      (fun _ _ h => div_lt_div_of_pos_right (hx h) hs)
      (fun _ _ h => div_lt_div_of_pos_right (hy h) hs)
      (fun _ _ h => div_lt_div_of_pos_right (hX h) hs)
      (fun _ _ h => div_lt_div_of_pos_right (hY h) hs)
      (fun i => div_lt_div_of_pos_right (hfx i) hs)
      (fun i => div_lt_div_of_pos_right (hfy i) hs)
      (fun i => div_lt_div_of_pos_right (hgX i) hs)
      (fun i => div_lt_div_of_pos_right (hgY i) hs)
      (fun i => div_le_div_of_nonneg_right (hxx i) hs.le)
      (fun i => div_le_div_of_nonneg_right (hyy i) hs.le)
      (fun t ht => div_le_div_of_nonneg_right (hfg t ht) hs.le)
  let U := fun (p : Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ)) i => dvPhysicalBridgePath hT (p i)
  have hU : Measurable U := Measurable.of_eval fun i =>
    (measurable_dvPhysicalBridgePath hT).comp (measurable_pi_apply i)
  let F := fun z : (Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ)) ×
      (Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ)) => (U z.1, U z.2)
  have hF : Measurable F := (hU.comp measurable_fst).prodMk (hU.comp measurable_snd)
  let Q := R.map F
  refine ⟨Q, ?_, ?_, ?_⟩
  · -- The first projection is exactly the conditioned physical product.
    change Measure.map Prod.fst (Measure.map F (R : Measure _)) = _
    rw [Measure.map_map measurable_fst hF]
    change Measure.map (U ∘ Prod.fst) (R : Measure ((Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ)) × (Fin (n +
      1) → C(Icc (0 : ℝ) 1, ℝ)))) = _
    rw [← Measure.map_map hU measurable_fst]
    change Measure.map U (R.map Prod.fst : Measure _) = _
    rw [hR₁]
    exact map_dvPhysicalBridgePath_conditioned hT x y ⟨fun t => f t.val, hf.domRestrict⟩
  · -- The second projection uses the same transport with its own wall.
    change Measure.map Prod.snd (Measure.map F (R : Measure _)) = _
    rw [Measure.map_map measurable_snd hF]
    change Measure.map (U ∘ Prod.snd) (R : Measure ((Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ)) × (Fin (n +
      1) → C(Icc (0 : ℝ) 1, ℝ)))) = _
    rw [← Measure.map_map hU measurable_snd]
    change Measure.map U (R.map Prod.snd : Measure _) = _
    rw [hR₂]
    exact map_dvPhysicalBridgePath_conditioned hT X Y ⟨fun t => g t.val, hg.domRestrict⟩
  · -- Positive scaling preserves order at the inverse physical clock.
    have hord : ∀ᵐ z ∂(R : Measure ((Fin (n + 1) → C(Icc (0 : ℝ) 1, ℝ)) × (Fin (n + 1) → C(Icc (0 :
      ℝ) 1, ℝ)))), ∀ i u, z.1 i u ≤ z.2 i u := by
      apply (ae_iff_measure_eq (PathLaws.AvoidingWalk.isClosed_interpolated_order (n + 1)
        1).measurableSet.nullMeasurableSet).2
      simpa only [measure_univ] using hRord
    change ∀ᵐ z ∂(Measure.map F (R : Measure _)), ∀ i u, z.1 i u ≤ z.2 i u
    apply (ae_map_iff hF.aemeasurable ?_).2
    · filter_upwards [hord] with z hz i u
      exact mul_le_mul_of_nonneg_left (hz i (dvInverseBridgeTime hT u)) hs.le
    · exact (PathLaws.AvoidingWalk.isClosed_interpolated_order (n + 1) T).measurableSet
/-- Ordered physical avoiding bridge products compare their clearance
probabilities by `dvPhysicalBridge_ordered_coupling` and
`dvBridgeClearance_le_of_ordered_coupling` (DV Lemma 7.3, Step 3). -/
theorem dvPhysicalBridge_clearance_mono (T : ℝ) (hT : 0 < T) (n : ℕ)
    (f g : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (x y X Y : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (hy : StrictMono y) (hX : StrictMono X) (hY : StrictMono Y)
    (hfx : ∀ i, f 0 < x i) (hfy : ∀ i, f T < y i)
    (hgX : ∀ i, g 0 < X i) (hgY : ∀ i, g T < Y i)
    (hxx : ∀ i, x i ≤ X i) (hyy : ∀ i, y i ≤ Y i)
    (hfg : ∀ t ∈ Icc 0 T, f t ≤ g t) (δ v₀ v₁ : ℝ) :
    cond (dvBridgeProduct hT X Y standardWienerPathLaw)
      {p | (∀ i u, g u.val < p i u) ∧ ∀ u, StrictMono (fun i => p i u)}
      (dvBridgeClearance δ v₀ v₁) ≤
    cond (dvBridgeProduct hT x y standardWienerPathLaw)
      {p | (∀ i u, f u.val < p i u) ∧ ∀ u, StrictMono (fun i => p i u)}
      (dvBridgeClearance δ v₀ v₁) := by
  -- The joint law has the requested marginals and pointwise order.
  obtain ⟨Q, h₁, h₂, ho⟩ := dvPhysicalBridge_ordered_coupling T hT n f g hf hg
    x y X Y hx hy hX hY hfx hfy hgX hgY hxx hyy hfg
  have hc := dvBridgeClearance_le_of_ordered_coupling (n := n) (T := T) (δ := δ) (v₀ := v₀) (v₁
    := v₁)
    (Q : Measure _) ho
  -- Replace its projected measures by the literal conditioned products.
  change (Q.map Prod.snd : Measure (Fin (n + 1) → C(Icc (0 : ℝ) T, ℝ))) _ ≤
    (Q.map Prod.fst : Measure (Fin (n + 1) → C(Icc (0 : ℝ) T, ℝ))) _ at hc
  rw [h₂, h₁] at hc
  exact hc

/-- The comparison with the actual parabolic avoidance law follows from
`dvPhysicalBridge_clearance_mono` (DV Lemma 7.3, Step 3). -/
theorem dvPhysicalBridge_parabolic_clearance_mono (T : ℝ) (hT : 0 < T) (n : ℕ)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 T)) (c : ℝ)
    (x y X Y : Fin (n + 1) → ℝ)
    (hx : StrictMono x) (hy : StrictMono y) (hX : StrictMono X) (hY : StrictMono Y)
    (hfx : ∀ i, f 0 < x i) (hfy : ∀ i, f T < y i)
    (hgX : ∀ i, c < X i) (hgY : ∀ i, c - T ^ 2 < Y i)
    (hxx : ∀ i, x i ≤ X i) (hyy : ∀ i, y i ≤ Y i)
    (hfg : ∀ t ∈ Icc 0 T, f t ≤ c - t ^ 2) (δ v₀ v₁ : ℝ) :
    cond (dvBridgeProduct hT X Y standardWienerPathLaw) (dvParabolicAvoidance c)
      (dvBridgeClearance δ v₀ v₁) ≤
    cond (dvBridgeProduct hT x y standardWienerPathLaw)
      {p | (∀ i u, f u.val < p i u) ∧ ∀ u, StrictMono (fun i => p i u)}
      (dvBridgeClearance δ v₀ v₁) := by
  -- Adjacent strict order and bottom-wall avoidance are equivalent to all-row avoidance.
  have he : dvParabolicAvoidance (n := n) (T := T) c =
      {p | (∀ i u, c - u.val ^ 2 < p i u) ∧ ∀ u, StrictMono (fun i => p i u)} := by
    ext p
    constructor
    · rintro ⟨ho, hl⟩
      have hm : ∀ u, StrictMono (fun i => p i u) := fun u =>
        Fin.strictMono_iff_lt_succ.mpr (fun i => ho i u)
      exact ⟨fun i u => lt_of_lt_of_le (hl u) ((hm u).monotone (Fin.zero_le i)), hm⟩
    · rintro ⟨hl, ho⟩
      exact ⟨fun i u => Fin.strictMono_iff_lt_succ.mp (ho u) i, hl 0⟩
  -- Apply the ordered comparison with the parabolic wall.
  rw [he]
  have hg : ContinuousOn (fun t : ℝ => c - t ^ 2) (Icc 0 T) := by fun_prop
  exact dvPhysicalBridge_clearance_mono T hT n f (fun t => c - t ^ 2) hf hg
    x y X Y hx hy hX hY hfx hfy (by simpa using hgX) hgY hxx hyy hfg δ v₀ v₁
end
end PathLaws
