/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberBlockObservation

/-! # Restricted endpoint bridge kernel for chamber blocks -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws

open Polymer.OCY

/-- The joint order indicator used by the restricted bridge kernel and its
normalization, with order tested by `chamberBlockInteriorOrder`. -/
noncomputable def chamberBlockOrderIndicator {N : ℕ} {I : Finset (Fin (N + 1))}
    {T a b : ℝ≥0} (hbt : b ≤ T)
    (o : InteriorBlockObservation I T a b) (z : {i // i ∈ I} → InteriorBlockWindow a b) :
    ℝ≥0∞ :=
  {p : InteriorBlockObservation I T a b × ({i // i ∈ I} → InteriorBlockWindow a b) |
    chamberBlockInteriorOrder hbt p.1 p.2}.indicator (fun _ => 1) (o, z)

/-- The independent endpoint bridge kernel restricted to strict order against
all observed complementary paths, using `free_toda_interior_block_joint`. -/
noncomputable def chamberBlockRestrictedBridge {N : ℕ} (I : Finset (Fin (N + 1)))
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) {T a b : ℝ≥0} (hab : a < b) (hbt : b ≤ T) :
    Kernel (InteriorBlockObservation I T a b) ({i // i ∈ I} → InteriorBlockWindow a b) := by
  classical
  let κ : Kernel (InteriorBlockObservation I T a b) ({i // i ∈ I} → InteriorBlockWindow a b)
    := (blockBridgeKernel (show (a : ℝ) < b from hab) W).comap
    (interiorBlockEndpoints hab hbt) (measurable_endpoints hab hbt)
  exact κ.withDensity (chamberBlockOrderIndicator hbt)

/-- Each fiber of `chamberBlockRestrictedBridge` is the endpoint bridge product
restricted to the glued strict-order event, by `blockBridgeKernel_apply`. -/
theorem chamberBlockRestrictedBridge_apply {N : ℕ} (I : Finset (Fin (N + 1)))
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) {T a b : ℝ≥0} (hab : a < b) (hbt : b ≤ T)
    (o : InteriorBlockObservation I T a b) :
    chamberBlockRestrictedBridge I W hab hbt o =
      (Measure.pi fun i : {i : Fin (N + 1) // i ∈ I} =>
        (brownianBridgeLaw (show (a : ℝ) < b from hab) (interiorBlockEndpoints hab hbt o i).1
          (interiorBlockEndpoints hab hbt o i).2 W : Measure (InteriorBlockWindow a b))).restrict
            {z | chamberBlockInteriorOrder hbt o z} := by
  classical
  -- The joint order event is measurable, so the indicator gives the restriction.
  let E := {p : InteriorBlockObservation I T a b ×
    ({i // i ∈ I} → InteriorBlockWindow a b) | chamberBlockInteriorOrder hbt p.1 p.2}
  have hE : MeasurableSet E := measurableSet_chamberBlockInteriorOrder I hbt
  have hd : Measurable (Function.uncurry (chamberBlockOrderIndicator (I := I) (a := a) hbt)) := by
    exact measurable_const.indicator hE
  have hsection : MeasurableSet {z | chamberBlockInteriorOrder hbt o z} :=
    hE.preimage (measurable_const.prodMk measurable_id)
  let κ₀ := blockBridgeKernel (J := {i : Fin (N + 1) // i ∈ I})
    (show (a : ℝ) < b from hab) W
  let κ := κ₀.comap (interiorBlockEndpoints hab hbt) (measurable_endpoints hab hbt)
  have hweight : chamberBlockOrderIndicator hbt o =
      {z | chamberBlockInteriorOrder hbt o z}.indicator 1 := by
    funext z
    by_cases hz : chamberBlockInteriorOrder hbt o z <;>
      simp only [chamberBlockOrderIndicator, Set.indicator_apply, Set.mem_ofPred_eq, hz,
        ite_true, ite_false, Pi.one_apply]
  change κ.withDensity (chamberBlockOrderIndicator hbt) o = _
  calc
    _ = (κ o).withDensity (chamberBlockOrderIndicator hbt o) :=
      Kernel.withDensity_apply κ hd o
    _ = (κ o).restrict {z | chamberBlockInteriorOrder hbt o z} := by
      rw [hweight]
      exact withDensity_indicator_one hsection
    _ = _ := congrArg (fun μ => μ.restrict {z | chamberBlockInteriorOrder hbt o z})
      (blockBridgeKernel_apply (show (a : ℝ) < b from hab) W (interiorBlockEndpoints hab hbt o))

/-- Normalize a bounded kernel weight on positive-mass fibers. Use the original
Markov kernel on zero-mass fibers, which do not occur under the weighted exterior marginal.
The density factorization uses `Measure.withDensity_compProd_withDensity`. -/
theorem compProd_normalized_weight_zero_fallback {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [SFinite μ] (κ : Kernel α β) [IsMarkovKernel κ]
    (f : α → β → ℝ≥0∞) (hf : Measurable (Function.uncurry f))
    (hbound : ∀ a b, f a b ≤ 1) (c : α → ℝ≥0∞) (hc : Measurable c) :
    let m : α → ℝ≥0∞ := fun a => ∫⁻ b, f a b ∂κ a
    let J := (μ ⊗ₘ κ).withDensity (fun p => c p.1 * f p.1 p.2)
    ∃ K : Kernel α β, IsMarkovKernel K ∧
      (∀ a, m a ≠ 0 → K a = (m a)⁻¹ • (κ a).withDensity (f a)) ∧
      (∀ᵐ a ∂J.fst, m a ≠ 0) ∧ J = J.fst ⊗ₘ K := by
  intro m J
  -- Integrate the bounded measurable weight to obtain a finite measurable mass.
  have hm : Measurable m := hf.lintegral_kernel_prod_right'
  have hmf (a : α) : m a ≠ ⊤ := by
    have hle : m a ≤ 1 := by
      calc
        m a ≤ ∫⁻ b, (1 : ℝ≥0∞) ∂κ a := lintegral_mono (hbound a)
        _ = 1 := by simp
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  -- Normalize on positive-mass fibers and retain the original kernel otherwise.
  let g : α → β → ℝ≥0∞ := fun a b => if m a = 0 then 1 else (m a)⁻¹ * f a b
  have hg : Measurable (Function.uncurry g) := by
    exact measurable_const.ite (measurableSet_eq_fun (hm.comp measurable_fst) measurable_const)
      ((hm.comp measurable_fst).inv.mul hf)
  let K := κ.withDensity g
  have hK : IsMarkovKernel K := by
    constructor
    intro a
    constructor
    rw [show K a Set.univ = ∫⁻ b, g a b ∂κ a by
      rw [Kernel.withDensity_apply' _ hg, Measure.restrict_univ]]
    by_cases ha : m a = 0
    · simp [g, ha]
    · simp only [g, ite_eq_right ha]
      rw [lintegral_const_mul _ hf.of_uncurry_left]
      exact ENNReal.inv_mul_cancel ha (hmf a)
  let : IsMarkovKernel K := hK
  have hmarg : Measurable (fun a => c a * m a) := hc.mul hm
  -- Factor the joint density; zero-mass fibers have zero weight almost everywhere.
  have he : (μ.withDensity (fun a => c a * m a)) ⊗ₘ K = J := by
    rw [Measure.withDensity_compProd_withDensity hmarg hg]
    apply withDensity_congr_ae
    have hleft : Measurable (fun p : α × β => c p.1 * m p.1 * g p.1 p.2) :=
      (hmarg.comp measurable_fst).mul hg
    have hright : Measurable (fun p : α × β => c p.1 * f p.1 p.2) :=
      (hc.comp measurable_fst).mul hf
    apply Measure.ae_compProd_of_ae_ae (measurableSet_eq_fun hleft hright)
    apply ae_of_all
    intro a
    by_cases ha : m a = 0
    · have hf0 := (lintegral_eq_zero_iff (μ := κ a) hf.of_uncurry_left).1 ha
      filter_upwards [hf0] with b hb
      rw [ha, show f a b = 0 from hb]
      simp
    · apply ae_of_all
      intro b
      change c a * m a * g a b = c a * f a b
      rw [show g a b = (m a)⁻¹ * f a b by simp [g, ha]]
      rw [mul_assoc (c a), ← mul_assoc (m a), ENNReal.mul_inv_cancel ha (hmf a), one_mul]
  -- Identify the exterior marginal and exclude zero-mass fibers under it.
  have hfst : J.fst = μ.withDensity (fun a => c a * m a) := by
    rw [← he, Measure.fst_compProd]
  refine ⟨K, hK, ?_, ?_, ?_⟩
  · intro a ha
    rw [Kernel.withDensity_apply _ hg, ← withDensity_smul _ hf.of_uncurry_left]
    congr 1
    funext b
    simp [g, ha, smul_eq_mul]
  · rw [hfst, ae_withDensity_iff hmarg]
    exact ae_of_all _ fun a h ha => h (by simp [ha])
  · rw [hfst, he]


/-- The free compact path law has the observed endpoint-bridge decomposition,
by `free_toda_interior_block_joint` and `brownianChamberPathsKernel_apply`. -/
theorem brownianChamber_free_block_joint (N : ℕ) (I : Finset (Fin (N + 1)))
    {T a b : ℝ≥0} (hab : a < b) (hbt : b ≤ T) (x : BrownianChamber (N + 1)) :
    let P := brownianChamberPathsKernel (N + 1) T x.val
    let O := chamberBlockObserve I T a b
    let U := chamberBlockSegment I hbt
    let κ := (blockBridgeKernel (show (a : ℝ) < b from hab) DL.standardWienerPathLaw).comap
      (interiorBlockEndpoints hab hbt) (measurable_endpoints hab hbt)
    P.map (fun X => (O X, U X)) = (P.map O) ⊗ₘ κ := by
  classical
  intro P O U κ
  let W := DL.standardWienerPathLaw
  let B := brownianInputLaw N W
  let F : InputPaths N → (Fin (N + 1) → C(Icc (0 : ℝ) T, ℝ)) :=
    fun w i => brownianChamberPath T (x.val i) (w i)
  have hF : Measurable F := (continuous_brownianChamberPaths_joint T).measurable.comp
    (measurable_const.prodMk measurable_id)
  have hO : Measurable O := measurable_chamberBlockObserve I T a b
  have hU : Measurable U := measurable_chamberBlockSegment I hbt
  -- The product of shifted compact Wiener paths is the actual free kernel.
  have hP : B.map F = P := by
    dsimp [B, brownianInputLaw, P, F, W]
    rw [brownianChamberPathsKernel_apply, ← Measure.pi_map_pi]
    intro i
    exact ((continuous_brownianChamberPath_joint T).measurable.comp
      (measurable_const.prodMk measurable_id)).aemeasurable
  -- Transfer both observations through the compact-path map.
  have hOU : (fun w => (O (F w), U (F w))) =
      (fun w => (observeInteriorBlock I T a b x.val w, interiorBlockSegment I a b x.val w)) := by
    funext w
    exact Prod.ext (chamberBlockObserve_paths I T a b x.val w)
      (chamberBlockSegment_paths I hbt x.val w)
  have hObs : (fun w => O (F w)) = observeInteriorBlock I T a b x.val := by
    funext w
    exact chamberBlockObserve_paths I T a b x.val w
  have hj := free_toda_interior_block_joint N I W DL.standardWienerPathLaw_isBrownian
    x.val hab hbt
  change B.map _ = (B.map _) ⊗ₘ κ at hj
  rw [← hP, Measure.map_map (hO.prodMk hU) hF, Measure.map_map hO hF]
  change B.map (fun w => (O (F w), U (F w))) = (B.map (fun w => O (F w))) ⊗ₘ κ
  rw [hOU, hObs]
  exact hj

private theorem map_density {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    (P : Measure Ω) (f : Ω → D) (hf : Measurable f) (r : D → ℝ≥0∞) (hr : Measurable r) :
    (P.withDensity (fun w => r (f w))).map f = (P.map f).withDensity r := by
  apply Measure.ext_of_lintegral
  intro g hg
  -- Change variables in the weighted integral on the observation space.
  rw [lintegral_map hg hf, lintegral_withDensity_eq_lintegral_mul P
    (f := fun w => r (f w)) (g := fun w => g (f w)) (hr.comp hf) (hg.comp hf)]
  simp only [Pi.mul_apply]
  rw [← lintegral_map (f := fun d => r d * g d) (hr.mul hg) hf,
    lintegral_withDensity_eq_lintegral_mul _ hr hg]
  rfl

/-- The compact Doob joint law is the free block decomposition weighted by
exterior survival and terminal Vandermonde times the interval order indicator,
by `brownianChamberDoobPathLaw` and `brownianChamber_free_block_joint`. -/
theorem brownianChamberDoob_block_weighted_joint (N : ℕ) (I : Finset (Fin (N + 1)))
    {T a b : ℝ≥0} (hab : a < b) (hbt : b ≤ T) (x : BrownianChamber (N + 1)) :
    let P := brownianChamberPathsKernel (N + 1) T x.val
    let O := chamberBlockObserve I T a b
    let U := chamberBlockSegment I hbt
    let κ := (blockBridgeKernel (show (a : ℝ) < b from hab) DL.standardWienerPathLaw).comap
      (interiorBlockEndpoints hab hbt) (measurable_endpoints hab hbt)
    let c := fun o : InteriorBlockObservation I T a b =>
      {o | chamberBlockExteriorOrder o}.indicator (fun o => ENNReal.ofReal
        ((Matrix.vandermonde (interiorBlockTerminal hbt o)).det /
          (Matrix.vandermonde x.val).det)) o
    let f := fun o z => {p : InteriorBlockObservation I T a b × ({i // i ∈ I} → InteriorBlockWindow
      a b) | chamberBlockInteriorOrder hbt p.1 p.2}.indicator (fun _ => (1 : ℝ≥0∞)) (o, z)
    (brownianChamberDoobPathLaw T x).map (fun X => (O X, U X)) =
      ((P.map O) ⊗ₘ κ).withDensity (fun p => c p.1 * f p.1 p.2) := by
  classical
  intro P O U κ c f
  have hO : Measurable O := measurable_chamberBlockObserve I T a b
  have hU : Measurable U := measurable_chamberBlockSegment I hbt
  have hc : Measurable c := (measurable_chamberBlockTerminalDensity I hbt x).indicator
    (measurableSet_chamberBlockExteriorOrder I T a b)
  have hf : Measurable (Function.uncurry f) :=
    measurable_const.indicator (measurableSet_chamberBlockInteriorOrder I hbt)
  let η := fun p : InteriorBlockObservation I T a b × ({i // i ∈ I} → InteriorBlockWindow a b)
    => c p.1 * f p.1 p.2
  have hη : Measurable η := (hc.comp measurable_fst).mul hf
  have hs : MeasurableSet (brownianChamberSurvival (n := N + 1) T) :=
    measurableSet_ordered_paths
  have hd : Measurable (fun X : Fin (N + 1) → C(Icc (0 : ℝ) T, ℝ) => ENNReal.ofReal
      ((Matrix.vandermonde (brownianChamberEndpoint T X)).det /
        (Matrix.vandermonde x.val).det)) := by
    have h := (measurable_chamberBlockTerminalDensity I hbt x).comp hO
    convert h using 1
    funext X
    exact (chamberBlockTerminalDensity_observe I hbt x X).symm
  -- Survival and terminal density are exactly the two factors read from the joint observation.
  have heq : (fun X : Fin (N + 1) → C(Icc (0 : ℝ) T, ℝ) => η (O X, U X)) =
      (fun X => (brownianChamberSurvival T).indicator 1 X * ENNReal.ofReal
        ((Matrix.vandermonde (brownianChamberEndpoint T X)).det /
          (Matrix.vandermonde x.val).det)) := by
    funext X
    rw [← chamberBlockTerminalDensity_observe (a := a) I hbt x X]
    by_cases hsX : X ∈ brownianChamberSurvival T
    · have h := (brownianChamberSurvival_block_factor (a := a) I hbt X).mp hsX
      simp [η, c, f, O, U, h.1, h.2, hsX]
    · have h := mt (brownianChamberSurvival_block_factor (a := a) I hbt X).mpr hsX
      simp only [not_and_or] at h
      rcases h with he | hi
      · simp [η, c, f, O, U, he, hsX]
      · simp [η, c, f, O, U, hi, hsX]
  -- Push the factored density to the observed space and use the free joint law.
  have hQ : brownianChamberDoobPathLaw T x = P.withDensity (fun X => η (O X, U X)) := by
    rw [heq]
    rw [show (fun X : Fin (N + 1) → C(Icc (0 : ℝ) T, ℝ) =>
      (brownianChamberSurvival T).indicator 1 X * ENNReal.ofReal
        ((Matrix.vandermonde (brownianChamberEndpoint T X)).det / (Matrix.vandermonde x.val).det)) =
      ((brownianChamberSurvival T).indicator 1 * fun X => ENNReal.ofReal
        ((Matrix.vandermonde (brownianChamberEndpoint T X)).det / (Matrix.vandermonde x.val).det))
          from rfl,
      withDensity_mul P (f := (brownianChamberSurvival T).indicator 1) (g := fun X => ENNReal.ofReal
        ((Matrix.vandermonde (brownianChamberEndpoint T X)).det / (Matrix.vandermonde x.val).det))
        (measurable_const.indicator hs) hd, withDensity_indicator_one hs]
    rfl
  rw [hQ, map_density P _ (hO.prodMk hU) η hη,
    brownianChamber_free_block_joint N I hab hbt x]

local instance doobPathProbability {n : ℕ} (T : ℝ≥0) (x : BrownianChamber n) :
    IsProbabilityMeasure (brownianChamberDoobPathLaw T x) :=
  ⟨brownianChamberDoobPathLaw_mass T x⟩

/-- Fixed-start Brownian chamber block Gibbs law: the actual observed joint
law disintegrates into the exterior marginal and the product of endpoint
bridges restricted to strict order. The bridge-order probability is positive
on that marginal almost surely. Sources `brownianChamberDoobPathLaw`,
`free_toda_interior_block_joint`, and `compProd_normalized_weight_zero_fallback`. -/
theorem brownianChamberDoob_block_gibbs (N : ℕ) (I : Finset (Fin (N + 1)))
    {T a b : ℝ≥0} (hab : a < b) (hbt : b ≤ T) (x : BrownianChamber (N + 1)) :
    let Q := brownianChamberDoobPathLaw T x
    let O := chamberBlockObserve I T a b
    let U := chamberBlockSegment I hbt
    let F := fun o : InteriorBlockObservation I T a b => Measure.pi fun i =>
      (brownianBridgeLaw (show (a : ℝ) < b from hab) (interiorBlockEndpoints hab hbt o i).1
        (interiorBlockEndpoints hab hbt o i).2 DL.standardWienerPathLaw :
          Measure (InteriorBlockWindow a b))
    let E := fun o => {z | chamberBlockInteriorOrder hbt o z}
    ∃ K : Kernel (InteriorBlockObservation I T a b) ({i // i ∈ I} → InteriorBlockWindow a b),
      IsMarkovKernel K ∧
      (∀ᵐ o ∂Q.map O, 0 < F o (E o) ∧
        K o = (F o (E o))⁻¹ • (F o).restrict (E o)) ∧
      Q.map (fun X => (O X, U X)) = (Q.map O) ⊗ₘ K ∧
      condDistrib U O Q =ᵐ[Q.map O] K := by
  classical
  intro Q O U F E
  let P := brownianChamberPathsKernel (N + 1) T x.val
  let κ := (blockBridgeKernel (show (a : ℝ) < b from hab) DL.standardWienerPathLaw).comap
    (interiorBlockEndpoints (I := I) hab hbt) (measurable_endpoints hab hbt)
  let c := fun o : InteriorBlockObservation I T a b =>
    {o | chamberBlockExteriorOrder o}.indicator (fun o => ENNReal.ofReal
      ((Matrix.vandermonde (interiorBlockTerminal hbt o)).det /
        (Matrix.vandermonde x.val).det)) o
  let f := chamberBlockOrderIndicator (I := I) (a := a) hbt
  let J := ((P.map O) ⊗ₘ κ).withDensity (fun p => c p.1 * f p.1 p.2)
  have hO : Measurable O := measurable_chamberBlockObserve I T a b
  have hU : Measurable U := measurable_chamberBlockSegment I hbt
  have hc : Measurable c := (measurable_chamberBlockTerminalDensity I hbt x).indicator
    (measurableSet_chamberBlockExteriorOrder I T a b)
  have hf : Measurable (Function.uncurry f) :=
    measurable_const.indicator (measurableSet_chamberBlockInteriorOrder I hbt)
  have hb : ∀ o z, f o z ≤ 1 := by
    intro o z
    by_cases h : chamberBlockInteriorOrder hbt o z <;> simp [f, chamberBlockOrderIndicator, h]
  -- The free compact path kernel is Markov, so its exterior marginal is finite.
  have hP : IsMarkovKernel (brownianChamberPathsKernel (N + 1) T) := by
    unfold brownianChamberPathsKernel
    exact Kernel.IsMarkovKernel.map _ (continuous_brownianChamberPaths_joint T).measurable
  let : IsMarkovKernel (brownianChamberPathsKernel (N + 1) T) := hP
  let : IsProbabilityMeasure P := inferInstance
  let : IsProbabilityMeasure (P.map O) := (Measure.isProbabilityMeasure_map_iff hO.aemeasurable).2
    inferInstance
  let : IsMarkovKernel κ := inferInstance
  -- Normalize the interval indicator, with a harmless fallback at zero mass.
  obtain ⟨K, hK, hKpos, hpos, hj⟩ :=
    compProd_normalized_weight_zero_fallback (P.map O) κ f hf hb c hc
  let : IsMarkovKernel K := hK
  have hJ : Q.map (fun X => (O X, U X)) = J :=
    brownianChamberDoob_block_weighted_joint N I hab hbt x
  have hfst : J.fst = Q.map O := by
    rw [← hJ, Measure.fst_map_prodMk hO hU]
  have hrestrict (o : InteriorBlockObservation I T a b) :
      (κ o).withDensity (f o) = (F o).restrict (E o) := by
    rw [← Kernel.withDensity_apply _ hf]
    change chamberBlockRestrictedBridge I DL.standardWienerPathLaw hab hbt o = _
    exact chamberBlockRestrictedBridge_apply I DL.standardWienerPathLaw hab hbt o
  have hmass (o : InteriorBlockObservation I T a b) :
      (∫⁻ z, f o z ∂κ o) = F o (E o) := by
    rw [← Measure.restrict_univ (μ := κ o), ← withDensity_apply _ MeasurableSet.univ,
      hrestrict, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  -- The joint identity identifies the actual marginal and hence the conditional law.
  change J = J.fst ⊗ₘ K at hj
  have hJoint : Q.map (fun X => (O X, U X)) = (Q.map O) ⊗ₘ K := by
    rw [hJ, hj, hfst]
  refine ⟨K, hK, ?_, hJoint, ?_⟩
  · rw [hfst] at hpos
    filter_upwards [hpos] with o ho
    have hm : F o (E o) ≠ 0 := by simpa only [hmass] using ho
    exact ⟨pos_iff_ne_zero.mpr hm, by simpa only [hmass, hrestrict] using hKpos o ho⟩
  · exact condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hO hU hJoint

end PathLaws
