/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianOrderedBridgeSuffixLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryBridgeComponents
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.BridgeSpatialScale
public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.OCY.TodaDoobInteriorBlockBridge

/-! Endpoint dependence needed for DOV Definition D:bridge-rep. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.LastPassage.AiryBridgeRepresentationLaw

open PathLaws.DL
open PathLaws.LastPassage.AiryBridgeGraph
open PathLaws.LastPassage.AiryBridgeComponents
open PathLaws.Polymer.OCY

/-- The component partition of the finite graph in DOV Definition
D:bridge-graph, represented by its connectivity indicator. -/
noncomputable def componentIndicator {n ℓ : ℕ} (δ : ℝ)
    (x : Fin n → Fin (ℓ + 1) → ℝ) (u v : Vertex n ℓ) : Bool := by
  classical
  exact decide (Walk δ x u v)

/-- The connectivity partition is measurable in the observations, by
`measurable_adjacency` and `Walk` (DOV Definition D:bridge-graph). -/
theorem measurable_componentIndicator {n ℓ : ℕ} (δ : ℝ) :
    Measurable (componentIndicator (n := n) (ℓ := ℓ) δ) := by
  classical
  -- Connectivity is a deterministic function of the finite adjacency matrix.
  let F : (Vertex n ℓ → Vertex n ℓ → Bool) → Vertex n ℓ → Vertex n ℓ → Bool :=
    fun a u v => decide (Relation.ReflTransGen (fun p q => a p q = true) u v)
  have hF : Measurable F := measurable_of_finite F
  have heq : F ∘ adjacency δ = componentIndicator δ := by
    funext x u v
    simp only [Function.comp_apply, F, componentIndicator, Walk]
    exact decide_eq_decide.mpr Iff.rfl
  rw [← heq]
  exact hF.comp (measurable_adjacency δ)

/-- The restricted ordered bridge product depends jointly measurably on both
endpoint vectors, by `blockBridgeKernel`, `blockBridgeKernel_apply`, and
`measurableSet_ordered_paths` (DOV Definition D:bridge-rep). -/
theorem measurable_orderedBridgeRestricted_endpoints {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) :
    Measurable (fun q : (Fin n → ℝ) × (Fin n → ℝ) =>
      orderedBridgeRestricted T hT q.1 q.2) := by
  let A := {X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) |
    ∀ u, StrictMono (fun i => X i u)}
  have hA : MeasurableSet A := measurableSet_ordered_paths
  let F (q : (Fin n → ℝ) × (Fin n → ℝ)) (i : Fin n) : ℝ × ℝ :=
    (q.1 i, q.2 i)
  have hF : Measurable F := Measurable.of_eval fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  let κ := (PathLaws.Polymer.OCY.blockBridgeKernel hT standardWienerPathLaw).restrict hA
  -- Reindex the endpoints and restrict the existing product bridge kernel.
  convert κ.measurable.comp hF using 1
  funext q
  change orderedBridgeRestricted T hT q.1 q.2 = κ (F q)
  dsimp only [κ]
  rw [Kernel.restrict_apply, PathLaws.Polymer.OCY.blockBridgeKernel_apply]
  rfl

/-- The ordered bridge probability law depends jointly measurably on its
ascending endpoint vectors, by `measurable_orderedBridgeRestricted_endpoints`
and `orderedBrownianBridgeKernel` (DOV Definition D:bridge-rep). -/
theorem measurable_orderedBrownianBridgeKernel_endpoints {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) :
    Measurable (fun q : {x : Fin n → ℝ // StrictMono x} ×
        {y : Fin n → ℝ // StrictMono y} =>
      orderedBrownianBridgeKernel T hT q.1.val q.2) := by
  -- Both the restricted law and its normalizing mass vary measurably.
  have hm : Measurable (fun q : {x : Fin n → ℝ // StrictMono x} ×
      {y : Fin n → ℝ // StrictMono y} => orderedBridgeRestricted T hT q.1.val q.2.val) :=
    (measurable_orderedBridgeRestricted_endpoints T hT).comp
      ((measurable_subtypeVal.comp measurable_fst).prodMk
        (measurable_subtypeVal.comp measurable_snd))
  apply Measure.measurable_of_measurable_coe
  intro E hE
  change Measurable (fun q : {x : Fin n → ℝ // StrictMono x} ×
      {y : Fin n → ℝ // StrictMono y} =>
    (orderedBridgeRestricted T hT q.1.val q.2.val univ)⁻¹ *
      orderedBridgeRestricted T hT q.1.val q.2.val E)
  exact ((Measure.measurable_coe MeasurableSet.univ).comp hm).inv.mul
    ((Measure.measurable_coe hE).comp hm)

/-- The ordered bridge restriction obtained by spatial
rescaling to variance two (DOV Definition D:bridge-rep). -/
noncomputable def varianceTwoBridgeRestricted {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x y : Fin n → ℝ) :
    Measure (Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ)) :=
  (orderedBridgeRestricted T hT (fun i => x i / Real.sqrt 2)
    (fun i => y i / Real.sqrt 2)).map (fun X i => (Real.sqrt 2) • X i)

/-- Independent spatially rescaled bridges have the variance-two product law,
by `map_smul_brownianBridgeLaw_variance_two` (DOV Definition D:bridge-rep). -/
theorem map_varianceTwoBridgeProduct {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x y : Fin n → ℝ) :
    (Measure.pi (fun i => (brownianBridgeLaw hT (x i / Real.sqrt 2)
      (y i / Real.sqrt 2) standardWienerPathLaw :
        Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)))).map
      (fun X i => Real.sqrt 2 • X i) =
    Measure.pi (fun i => (brownianBridgeLaw hT (x i) (y i)
      (scaledPathLaw 2 standardWienerPathLaw) :
        Measure C(Icc (0 : ℝ) (T : ℝ), ℝ))) := by
  -- Coordinatewise transport preserves the finite product of independent laws.
  rw [Measure.pi_map_pi (fun _ => (measurable_const_smul (Real.sqrt 2)).aemeasurable)]
  congr 1
  funext i
  -- Each coordinate is the accepted variance-two bridge scaling.
  exact map_smul_brownianBridgeLaw_variance_two hT standardWienerPathLaw

/-- The rescaled restriction is the variance-two product restricted to strict
ordering, by `map_varianceTwoBridgeProduct` (DOV Definition D:bridge-rep). -/
theorem varianceTwoBridgeRestricted_eq {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x y : Fin n → ℝ) :
    varianceTwoBridgeRestricted T hT x y =
      (Measure.pi (fun i => (brownianBridgeLaw hT (x i) (y i)
        (scaledPathLaw 2 standardWienerPathLaw) :
          Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)))).restrict
        {X | ∀ u, StrictMono (fun i => X i u)} := by
  let S := fun X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
    fun i => Real.sqrt 2 • X i
  let A := {X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) |
    ∀ u, StrictMono (fun i => X i u)}
  have hS : Measurable S :=
    .of_eval fun i => (measurable_const_smul (Real.sqrt 2)).comp (measurable_pi_apply i)
  have hA : MeasurableSet A := measurableSet_ordered_paths
  have hpre : S ⁻¹' A = A := by
    -- Positive spatial scaling preserves and reflects strict order at every time.
    ext X
    change (∀ u, StrictMono (fun i => Real.sqrt 2 * X i u)) ↔
      (∀ u, StrictMono (fun i => X i u))
    constructor <;> intro h u i j hij
    · exact (mul_lt_mul_iff_right₀ (show (0 : ℝ) < Real.sqrt 2 from Real.sqrt_pos.2 (by
      norm_num))).1 (h u hij)
    · exact (mul_lt_mul_iff_right₀ (show (0 : ℝ) < Real.sqrt 2 from Real.sqrt_pos.2 (by
      norm_num))).2 (h u hij)
  -- Transport the finite product, then pull back the measurable ordering event.
  change ((Measure.pi (fun i => (brownianBridgeLaw hT (x i / Real.sqrt 2)
    (y i / Real.sqrt 2) standardWienerPathLaw :
      Measure C(Icc (0 : ℝ) (T : ℝ), ℝ)))).restrict A).map S = _
  rw [← hpre, ← Measure.restrict_map hS hA, map_varianceTwoBridgeProduct]

/-- The variance-two rescaling has positive survival mass at strictly ordered
endpoints, by `ordered_bridge_paths_pos` (DOV Definition D:bridge-rep). -/
theorem varianceTwoBridgeRestricted_pos {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x y : Fin n → ℝ)
    (hx : StrictMono x) (hy : StrictMono y) :
    0 < varianceTwoBridgeRestricted T hT x y univ := by
  have hs : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hx' : StrictMono (fun i => x i / Real.sqrt 2) :=
    fun _ _ hij => div_lt_div_of_pos_right (hx hij) hs
  have hy' : StrictMono (fun i => y i / Real.sqrt 2) :=
    fun _ _ hij => div_lt_div_of_pos_right (hy hij) hs
  -- Positive spatial rescaling leaves the total survival mass unchanged.
  have hm : Measurable (fun X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
      fun i => (Real.sqrt 2) • X i) :=
    .of_eval fun i => (measurable_const_smul (Real.sqrt 2)).comp (measurable_pi_apply i)
  rw [varianceTwoBridgeRestricted, Measure.map_apply hm MeasurableSet.univ,
    Set.preimage_univ, orderedBridgeRestricted, Measure.restrict_apply_univ]
  exact ordered_bridge_paths_pos T hT _ _ hx' hy'

/-- Normalize the spatially rescaled ordered bridge restriction on strictly
ordered endpoint vectors (DOV Definition D:bridge-rep). -/
noncomputable def varianceTwoBridgeLaw {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x y : {z : Fin n → ℝ // StrictMono z}) :
    Measure (Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ)) :=
  (varianceTwoBridgeRestricted T hT x.val y.val univ)⁻¹ •
    varianceTwoBridgeRestricted T hT x.val y.val

/-- The variance-two bridge law is the spatial pushforward of the ordered
Brownian bridge kernel at divided endpoints (DOV Definition D:bridge-rep). -/
theorem varianceTwoBridgeLaw_eq_map_orderedBrownianBridgeKernel {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x y : {z : Fin n → ℝ // StrictMono z}) :
    varianceTwoBridgeLaw T hT x y =
      (orderedBrownianBridgeKernel T hT
        (fun i => x.val i / Real.sqrt 2)
        (⟨fun i => y.val i / Real.sqrt 2,
          fun _ _ hij => div_lt_div_of_pos_right (y.property hij)
            (Real.sqrt_pos.2 (by norm_num))⟩ : {z : Fin n → ℝ // StrictMono z})).map
        (fun X i => (Real.sqrt 2) • X i) := by
  let M := orderedBridgeRestricted T hT
    (fun i => x.val i / Real.sqrt 2) (fun i => y.val i / Real.sqrt 2)
  have hS : Measurable (fun X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
      fun i => (Real.sqrt 2) • X i) :=
    Measurable.of_eval fun i =>
      (measurable_const_smul (Real.sqrt 2)).comp (measurable_pi_apply i)
  -- The measurable spatial map preserves the normalizing total mass.
  change (M.map _ univ)⁻¹ • M.map _ = ((M univ)⁻¹ • M).map _
  rw [Measure.map_smul _ hS.aemeasurable, Measure.map_apply hS MeasurableSet.univ,
    Set.preimage_univ]

/-- The rescaled ordered bridge law is a probability measure, using
`orderedBrownianBridgeKernel_isMarkov` (DOV Definition D:bridge-rep). -/
theorem varianceTwoBridgeLaw_isProbability {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (x y : {z : Fin n → ℝ // StrictMono z}) :
    IsProbabilityMeasure (varianceTwoBridgeLaw T hT x y) := by
  -- Kernel markovity supplies unit mass, preserved by spatial pushforward.
  rw [varianceTwoBridgeLaw_eq_map_orderedBrownianBridgeKernel T hT x y]
  let y' : {z : Fin n → ℝ // StrictMono z} :=
    ⟨fun i => y.val i / Real.sqrt 2,
      fun _ _ hij => div_lt_div_of_pos_right (y.property hij)
        (Real.sqrt_pos.2 (by norm_num))⟩
  let _ : IsProbabilityMeasure
      (orderedBrownianBridgeKernel T hT (fun i => x.val i / Real.sqrt 2) y') :=
    (orderedBrownianBridgeKernel_isMarkov T hT
      (fun i => x.val i / Real.sqrt 2)
      (fun _ _ hij => div_lt_div_of_pos_right (x.property hij)
        (Real.sqrt_pos.2 (by norm_num)))).isProbabilityMeasure y'
  infer_instance

/-- The variance-two ordered bridge law is measurable in both endpoints, by
`measurable_orderedBrownianBridgeKernel_endpoints` (DOV Definition D:bridge-rep). -/
theorem measurable_varianceTwoBridgeLaw_endpoints {n : ℕ} (T : ℝ≥0)
    (hT : (0 : ℝ) < T) :
    Measurable (fun q : {x : Fin n → ℝ // StrictMono x} ×
        {y : Fin n → ℝ // StrictMono y} => varianceTwoBridgeLaw T hT q.1 q.2) := by
  let S := fun X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
    fun i => (Real.sqrt 2) • X i
  have hS : Measurable S :=
    .of_eval fun i => (measurable_const_smul (Real.sqrt 2)).comp (measurable_pi_apply i)
  let scale : {x : Fin n → ℝ // StrictMono x} → {x : Fin n → ℝ // StrictMono x} :=
    fun x => ⟨fun i => x.val i / Real.sqrt 2,
      fun _ _ hij => div_lt_div_of_pos_right (x.property hij) (Real.sqrt_pos.2 (by norm_num))⟩
  have hscale : Measurable scale := by
    apply Measurable.subtype_mk
    exact Measurable.of_eval fun i => ((measurable_pi_apply i).comp
      measurable_subtypeVal).div_const _
  -- Normalize before rescaling, using the shared spatial pushforward identity.
  have hm := (Measure.measurable_map S hS).comp
    ((measurable_orderedBrownianBridgeKernel_endpoints T hT).comp
      ((hscale.comp measurable_fst).prodMk (hscale.comp measurable_snd)))
  convert hm using 1
  funext q
  exact varianceTwoBridgeLaw_eq_map_orderedBrownianBridgeKernel T hT q.1 q.2

/-- Grid observations with strictly decreasing physical row order, on a fixed
adjacency fiber of DOV Definition D:bridge-graph. -/
abbrev LegalFiber {n ℓ : ℕ} (δ : ℝ) (a : Vertex n ℓ → Vertex n ℓ → Bool) :=
  {x : Fin n → Fin (ℓ + 1) → ℝ // adjacency δ x = a ∧
    ∀ r, StrictAnti (fun i => x i r)}

/-- Endpoints in increasing value order for a fixed decreasing enumeration of
component rows, as in DOV Definition D:bridge-rep. -/
def componentEndpoint {n ℓ m : ℕ} {δ : ℝ}
    {a : Vertex n ℓ → Vertex n ℓ → Bool} (rows : Fin m → Fin n)
    (hrows : StrictAnti rows) (r : Fin (ℓ + 1)) (x : LegalFiber δ a) :
    {z : Fin m → ℝ // StrictMono z} :=
  ⟨fun i => x.val (rows i) r, fun _ _ hij => x.property.2 r (hrows hij)⟩

/-- Component endpoint vectors are measurable on each adjacency fiber, by
`measurable_pi_apply` (DOV Definition D:bridge-rep). -/
theorem measurable_componentEndpoint {n ℓ m : ℕ} {δ : ℝ}
    {a : Vertex n ℓ → Vertex n ℓ → Bool} (rows : Fin m → Fin n)
    (hrows : StrictAnti rows) (r : Fin (ℓ + 1)) :
    Measurable (componentEndpoint (δ := δ) (a := a) rows hrows r) := by
  -- Each vector coordinate is one fixed grid evaluation.
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro i
  exact (measurable_pi_apply r).comp ((measurable_pi_apply (rows i)).comp measurable_subtypeVal)


/-- The rows connected to a vertex in its cell, for a fixed adjacency matrix
in DOV Definition D:bridge-graph. -/
noncomputable def componentRows {n ℓ : ℕ}
    (a : Vertex n ℓ → Vertex n ℓ → Bool) (v : Vertex n ℓ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i =>
    Relation.ReflTransGen (fun p q => a p q = true) v (i, v.2))

/-- Enumerate the component rows in decreasing rank, so the corresponding
endpoint values increase (DOV Definition D:bridge-rep). -/
noncomputable def componentRowEnumeration {n ℓ : ℕ}
    (a : Vertex n ℓ → Vertex n ℓ → Bool) (v : Vertex n ℓ) :
    Fin (componentRows a v).card → Fin n :=
  fun i => (componentRows a v).orderEmbOfFin rfl i.rev

/-- The enumeration reverses the order-preserving finite enumeration of the
component rows, by `Finset.orderEmbOfFin` (DOV Definition D:bridge-rep). -/
theorem componentRowEnumeration_strictAnti {n ℓ : ℕ}
    (a : Vertex n ℓ → Vertex n ℓ → Bool) (v : Vertex n ℓ) :
    StrictAnti (componentRowEnumeration a v) := by
  -- The order embedding is increasing, while `Fin.rev` reverses order.
  exact ((componentRows a v).orderEmbOfFin rfl).strictMono.comp_strictAnti
    Fin.rev_strictAnti

/-- The enumeration covers exactly the rows of the graph component, by
`Finset.orderIsoOfFin` (DOV Definition D:bridge-graph). -/
theorem componentRowEnumeration_range {n ℓ : ℕ}
    (a : Vertex n ℓ → Vertex n ℓ → Bool) (v : Vertex n ℓ) :
    Set.range (componentRowEnumeration a v) = ↑(componentRows a v) := by
  -- Reversal is surjective, so composition preserves the order embedding's range.
  change Set.range ((componentRows a v).orderEmbOfFin rfl ∘ Fin.rev) =
    ↑(componentRows a v)
  rw [Fin.rev_surjective.range_comp, Finset.range_orderEmbOfFin]

/-- The two ordered endpoint vectors of a component are measurable on the
fixed adjacency fiber, by `measurable_componentEndpoint` (DOV Definition
D:bridge-rep). -/
theorem measurable_componentEndpointPair {n ℓ : ℕ} {δ : ℝ}
    (a : Vertex n ℓ → Vertex n ℓ → Bool) (v : Vertex n ℓ) :
    Measurable (fun x : LegalFiber δ a =>
      (componentEndpoint (componentRowEnumeration a v)
        (componentRowEnumeration_strictAnti a v) ⟨v.2.val, by omega⟩ x,
       componentEndpoint (componentRowEnumeration a v)
        (componentRowEnumeration_strictAnti a v) ⟨v.2.val + 1, by omega⟩ x)) := by
  -- Both endpoint maps are fixed coordinate evaluations on this fiber.
  exact (measurable_componentEndpoint _ _ _).prodMk (measurable_componentEndpoint _ _ _)

/-- Both endpoint vectors for the fixed component in DOV Definition D:bridge-rep. -/
noncomputable def componentEndpointPair {n ℓ : ℕ} {δ : ℝ}
    (a : Vertex n ℓ → Vertex n ℓ → Bool) (v : Vertex n ℓ) :
    LegalFiber δ a →
      {z : Fin (componentRows a v).card → ℝ // StrictMono z} ×
        {z : Fin (componentRows a v).card → ℝ // StrictMono z} :=
  fun x =>
    (componentEndpoint (componentRowEnumeration a v)
      (componentRowEnumeration_strictAnti a v) ⟨v.2.val, by omega⟩ x,
     componentEndpoint (componentRowEnumeration a v)
      (componentRowEnumeration_strictAnti a v) ⟨v.2.val + 1, by omega⟩ x)

/-- The variance-two component law is measurable on each fixed adjacency
fiber, by `measurable_componentEndpointPair` and
`measurable_varianceTwoBridgeLaw_endpoints` (DOV Definition D:bridge-rep). -/
theorem measurable_componentVarianceTwoBridgeLaw {n ℓ : ℕ} {δ : ℝ}
    (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (a : Vertex n ℓ → Vertex n ℓ → Bool) (v : Vertex n ℓ) :
    Measurable (fun x : LegalFiber δ a =>
      varianceTwoBridgeLaw (n := (componentRows a v).card) T hT
        (componentEndpointPair a v x).1 (componentEndpointPair a v x).2) := by
  -- The fiber fixes the number and enumeration of rows at both endpoints.
  have hE : Measurable (componentEndpointPair (δ := δ) a v) :=
    measurable_componentEndpointPair a v
  -- Compose the endpoint pair with the fixed-dimensional normalized law.
  exact (measurable_varianceTwoBridgeLaw_endpoints (n := (componentRows a v).card) T hT).comp hE

/-- On a fixed fiber the enumerated rows are exactly those connected in the
actual observation graph, by `Walk` (DOV Definition D:bridge-graph). -/
theorem mem_componentRows_iff_walk {n ℓ : ℕ} {δ : ℝ}
    (a : Vertex n ℓ → Vertex n ℓ → Bool) (v : Vertex n ℓ)
    (x : LegalFiber δ a) (i : Fin n) :
    i ∈ componentRows a v ↔ Walk δ x.val v (i, v.2) := by
  -- Replace the fixed adjacency matrix by the adjacency of the observation.
  classical
  simp only [componentRows, Finset.mem_filter, Finset.mem_univ, true_and, Walk]
  rw [x.property.1]


/-- A component is labelled by its least row in its cell, in the finite graph
of DOV Definition D:bridge-graph. -/
def ComponentRepresentative {n ℓ : ℕ}
    (a : Vertex n ℓ → Vertex n ℓ → Bool) (v : Vertex n ℓ) : Prop :=
  ∀ j : Fin n, j < v.1 →
    ¬ Relation.ReflTransGen (fun p q => a p q = true) v (j, v.2)

/-- The finite set of least-row component labels in DOV Definition D:bridge-rep. -/
abbrev ComponentLabel {n ℓ : ℕ} (a : Vertex n ℓ → Vertex n ℓ → Bool) :=
  {v : Vertex n ℓ // ComponentRepresentative a v}

/-- A finite product of measurable probability-measure families is measurable,
using `Measure.pi_pi` on the generating measurable rectangles. -/
theorem measurable_finite_probability_product {ι : Type*} [Fintype ι]
    {α : Type*} [MeasurableSpace α] {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] (μ : ∀ i, α → Measure (β i))
    (hμ : ∀ i, Measurable (μ i)) [∀ i x, IsProbabilityMeasure (μ i x)] :
    Measurable (fun x => Measure.pi (fun i => μ i x)) := by
  classical
  -- Rectangles generate the finite product sigma algebra.
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_pi.symm isPiSystem_pi
  rintro _ ⟨s, hs, rfl⟩
  have hs' : ∀ i, MeasurableSet (s i) := fun i => hs i (mem_univ i)
  -- On each rectangle, the product formula gives a finite product of evaluations.
  simp_rw [Measure.pi_pi]
  exact Finset.measurable_prod _ (fun i _ => (Measure.measurable_coe (hs' i)).comp (hμ i))

/-- The independent component and cell law on a fixed graph fiber, with each
component indexed by its least row (DOV Definition D:bridge-rep). -/
noncomputable def componentProductLaw {n ℓ : ℕ} {δ : ℝ}
    (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (a : Vertex n ℓ → Vertex n ℓ → Bool) (x : LegalFiber δ a) :
    Measure (∀ v : ComponentLabel a,
      Fin (componentRows a v.val).card → C(Icc (0 : ℝ) (T : ℝ), ℝ)) := by
  classical
  exact Measure.pi (fun v => varianceTwoBridgeLaw T hT
    (componentEndpointPair a v.val x).1 (componentEndpointPair a v.val x).2)

/-- The product component law is measurable on a fixed adjacency fiber, by
`measurable_componentVarianceTwoBridgeLaw` and `Measure.pi_pi`
(DOV Definition D:bridge-rep). -/
theorem measurable_componentProductLaw {n ℓ : ℕ} {δ : ℝ}
    (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (a : Vertex n ℓ → Vertex n ℓ → Bool) :
    Measurable (componentProductLaw (δ := δ) T hT a) := by
  classical
  -- Every component law is a probability law, and its endpoints are measurable.
  let μ := fun (v : ComponentLabel a) (x : LegalFiber δ a) =>
    varianceTwoBridgeLaw T hT (componentEndpointPair a v.val x).1
      (componentEndpointPair a v.val x).2
  have : ∀ v x, IsProbabilityMeasure (μ v x) := fun v x =>
    varianceTwoBridgeLaw_isProbability T hT _ _
  exact measurable_finite_probability_product μ
    (fun v => measurable_componentVarianceTwoBridgeLaw T hT a v.val)


/-- Every component sample has its prescribed endpoints and remains ordered,
using `ae_orderedBrownianBridgeKernel` and positive spatial scaling
(DOV Definition D:bridge-rep). -/
theorem ae_varianceTwoBridgeLaw {n : ℕ} (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x y : {z : Fin n → ℝ // StrictMono z}) :
    ∀ᵐ X ∂varianceTwoBridgeLaw T hT x y,
      (∀ i, X i ⟨0, le_rfl, hT.le⟩ = x.val i) ∧
      (∀ i, X i ⟨T, T.val_nonneg, le_rfl⟩ = y.val i) ∧
      (∀ u, StrictMono (fun i => X i u)) := by
  let s : ℝ := Real.sqrt 2
  have hs : 0 < s := Real.sqrt_pos.2 (by norm_num)
  let x' : {z : Fin n → ℝ // StrictMono z} :=
    ⟨fun i => x.val i / s, fun _ _ hij => div_lt_div_of_pos_right (x.property hij) hs⟩
  let y' : {z : Fin n → ℝ // StrictMono z} :=
    ⟨fun i => y.val i / s, fun _ _ hij => div_lt_div_of_pos_right (y.property hij) hs⟩
  let S := fun X : Fin n → C(Icc (0 : ℝ) (T : ℝ), ℝ) => fun i => s • X i
  have hS : Measurable S := .of_eval fun i =>
    (measurable_const_smul s).comp (measurable_pi_apply i)
  -- The shared spatial pushforward identity transports the kernel support.
  have heq : varianceTwoBridgeLaw T hT x y =
      (orderedBrownianBridgeKernel T hT x'.val y').map S := by
    simpa [s, x', y', S] using
      varianceTwoBridgeLaw_eq_map_orderedBrownianBridgeKernel T hT x y
  rw [heq]
  -- The unit-variance endpoints and ordering transport through positive scaling.
  apply (ae_map_iff hS.aemeasurable ?_).2
  · filter_upwards [ae_orderedBrownianBridgeKernel T hT x'.val y'] with X hX
    refine ⟨?_, ?_, ?_⟩
    · intro i
      change s * X i _ = x.val i
      rw [hX.1 i]
      exact mul_div_cancel₀ _ (ne_of_gt hs)
    · intro i
      change s * X i _ = y.val i
      rw [hX.2.1 i]
      exact mul_div_cancel₀ _ (ne_of_gt hs)
    · intro u i j hij
      exact mul_lt_mul_of_pos_left (hX.2.2 u hij) hs
  · simpa only [ofPred_and, ofPred_forall, inter_assoc, Function.comp_apply] using
    ((MeasurableSet.iInter fun i => measurableSet_eq_fun
        ((ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)) measurable_const).inter
      (MeasurableSet.iInter fun i => measurableSet_eq_fun
        ((ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)) measurable_const)).inter
      measurableSet_ordered_paths


/-- All component samples simultaneously have the observed endpoints and
strict ordering, by `ae_varianceTwoBridgeLaw` and the finite product law
(DOV Definition D:bridge-rep). -/
theorem ae_componentProductLaw_endpoints {n ℓ : ℕ} {δ : ℝ}
    (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (a : Vertex n ℓ → Vertex n ℓ → Bool) (x : LegalFiber δ a) :
    ∀ᵐ X ∂componentProductLaw T hT a x, ∀ v : ComponentLabel a,
      (∀ i, X v i ⟨0, le_rfl, hT.le⟩ = (componentEndpointPair a v.val x).1.val i) ∧
      (∀ i, X v i ⟨T, T.val_nonneg, le_rfl⟩ = (componentEndpointPair a v.val x).2.val i) ∧
      (∀ u, StrictMono (fun i => X v i u)) := by
  classical
  let μ := fun v : ComponentLabel a => varianceTwoBridgeLaw T hT
    (componentEndpointPair a v.val x).1 (componentEndpointPair a v.val x).2
  have : ∀ v, IsProbabilityMeasure (μ v) := fun v =>
    varianceTwoBridgeLaw_isProbability T hT _ _
  -- Coordinate projection transfers each component's almost-sure endpoint event.
  apply Filter.eventually_all.mpr
  intro v
  exact Measure.tendsto_eval_ae_ae (μ := μ) (i := v)
    (ae_varianceTwoBridgeLaw T hT _ _)


/-- Each coordinate of the independent component product has its prescribed
variance-two bridge law, by `measurePreserving_eval`
(DOV Definition D:bridge-rep). -/
theorem componentProductLaw_marginal {n ℓ : ℕ} {δ : ℝ}
    (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (a : Vertex n ℓ → Vertex n ℓ → Bool) (x : LegalFiber δ a)
    (v : ComponentLabel a) :
    (componentProductLaw T hT a x).map (fun X => X v) =
      varianceTwoBridgeLaw T hT (componentEndpointPair a v.val x).1
        (componentEndpointPair a v.val x).2 := by
  classical
  let μ := fun v : ComponentLabel a => varianceTwoBridgeLaw T hT
    (componentEndpointPair a v.val x).1 (componentEndpointPair a v.val x).2
  have : ∀ v, IsProbabilityMeasure (μ v) := fun v =>
    varianceTwoBridgeLaw_isProbability T hT _ _
  -- Projecting a finite product of probability measures recovers its factor.
  exact (measurePreserving_eval μ v).map_eq

end PathLaws.LastPassage.AiryBridgeRepresentationLaw
