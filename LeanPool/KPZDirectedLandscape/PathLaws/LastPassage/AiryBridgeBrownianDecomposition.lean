/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryBridgeConcatenatedLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryMeshBridgeResidualIndependence
import Mathlib.Probability.Independence.InfinitePi

/-! Component product splitting for DOV Definition D:bridge-rep. -/

@[expose] public section

namespace PathLaws.LastPassage.AiryBridgeBrownianDecomposition

open MeasureTheory Set
open PathLaws.LastPassage.AiryBridgeGraph
open PathLaws.LastPassage.AiryBridgeRepresentationLaw PathLaws.LastPassage.AiryBridgeConcatenatedLaw
open scoped NNReal

/-- Components consisting of one row in the fixed graph of DOV Definition
D:bridge-rep. -/
def SingletonComponent {n ℓ : ℕ} {a : Vertex n ℓ → Vertex n ℓ → Bool}
    (v : ComponentLabel a) : Prop := (componentRows a v.val).card = 1

/-- Decide whether the component consists of one row in the fixed graph. -/
noncomputable local instance {n ℓ : ℕ} {a : Vertex n ℓ → Vertex n ℓ → Bool} :
    DecidablePred (SingletonComponent (a := a)) := Classical.decPred _

/-- Decide membership in the representative set of the fixed graph. -/
noncomputable local instance {n ℓ : ℕ} (a : Vertex n ℓ → Vertex n ℓ → Bool) :
    DecidablePred (ComponentRepresentative a) := Classical.decPred _

/-- Splitting the component coordinates of `componentProductLaw` into singleton
and nonsingleton components gives the independent product of their prescribed
laws, for a fixed legal observation (DOV Definition D:bridge-rep). -/
theorem componentProductLaw_split {n ℓ : ℕ} {δ : ℝ}
    (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (a : Vertex n ℓ → Vertex n ℓ → Bool) (x : LegalFiber δ a) :
    let E := fun v : ComponentLabel a =>
      Fin (componentRows a v.val).card → C(Icc (0 : ℝ) (T : ℝ), ℝ)
    let μ := fun v : ComponentLabel a => varianceTwoBridgeLaw T hT
      (componentEndpointPair a v.val x).1 (componentEndpointPair a v.val x).2
    (componentProductLaw T hT a x).map
      (MeasurableEquiv.piEquivPiSubtypeProd E SingletonComponent) =
      (Measure.pi (fun v : {v : ComponentLabel a // SingletonComponent v} => μ v)).prod
        (Measure.pi (fun v : {v : ComponentLabel a // ¬ SingletonComponent v} => μ v)) := by
  classical
  dsimp only
  let μ := fun v : ComponentLabel a => varianceTwoBridgeLaw T hT
    (componentEndpointPair a v.val x).1 (componentEndpointPair a v.val x).2
  have : ∀ v, IsProbabilityMeasure (μ v) := fun v =>
    varianceTwoBridgeLaw_isProbability T hT _ _
  -- The finite product equivalence separates the two disjoint coordinate sets.
  simpa only [componentProductLaw, μ] using
    (measurePreserving_piEquivPiSubtypeProd μ SingletonComponent).map_eq

/-- The cell and row of a singleton component in the finite graph of
DOV Definition D:bridge-graph. -/
def singletonCellRow {n ℓ : ℕ} {a : Vertex n ℓ → Vertex n ℓ → Bool}
    (v : {v : ComponentLabel a // SingletonComponent v}) : Fin ℓ × Fin n :=
  (v.val.val.2, v.val.val.1)

/-- Distinct singleton component labels select distinct cell-row coordinates,
using the least-row `ComponentLabel` in DOV Definition D:bridge-rep. -/
theorem singletonCellRow_injective {n ℓ : ℕ}
    {a : Vertex n ℓ → Vertex n ℓ → Bool} :
    Function.Injective (singletonCellRow (a := a)) := fun _ _ h =>
  Subtype.ext (Subtype.ext (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))

open ProbabilityTheory PathLaws PathLaws.DL PathLaws.FeynmanKacRegularityAux
open PathLaws.LastPassage.AiryMeshBridgeResidualIndependence

/-- The centered variance-two cell residual read from the original Wiener row,
using `cellResidual_increment_apply` (DOV Definition D:bridge-rep). -/
noncomputable def selectedResidual {n ℓ : ℕ}
    {a : Vertex n ℓ → Vertex n ℓ → Bool}
    (s : Fin (ℓ + 1) → ℝ≥0)
    (w : Fin n → C(ℝ≥0, ℝ))
    (v : {v : ComponentLabel a // SingletonComponent v}) :
    C(Icc (0 : ℝ) ((s v.val.val.2.succ - s v.val.val.2.castSucc : ℝ≥0) : ℝ), ℝ) :=
  cellResidual (s v.val.val.2.succ - s v.val.val.2.castSucc)
    (vectorIncrementPathOn (s v.val.val.2.castSucc)
      (s v.val.val.2.succ - s v.val.val.2.castSucc) w) v.val.val.1

/-- The selected residual is measurable in the original Wiener rows, by
`measurable_vectorIncrementPathOn` and `measurable_cellResidual`
(DOV Definition D:bridge-rep). -/
theorem measurable_selectedResidual {n ℓ : ℕ}
    {a : Vertex n ℓ → Vertex n ℓ → Bool}
    (s : Fin (ℓ + 1) → ℝ≥0)
    (v : {v : ComponentLabel a // SingletonComponent v}) :
    Measurable (fun w => selectedResidual s w v) := by
  exact (measurable_pi_apply _).comp ((measurable_cellResidual _).comp
    (measurable_vectorIncrementPathOn _ _))

/-- Each selected residual has the centered variance-two bridge marginal, by
`mesh_residual_product_law` and the finite product projections in
DOV Definition D:bridge-rep. -/
theorem selectedResidual_marginal {n ℓ : ℕ}
    {a : Vertex n ℓ → Vertex n ℓ → Bool}
    (W : Fin n → ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : ∀ j, IsBrownianReal (fun t w => w t) (W j).toMeasure)
    (s : Fin (ℓ + 1) → ℝ≥0) (hs : StrictMono s)
    (v : {v : ComponentLabel a // SingletonComponent v}) :
    (Measure.pi (fun j => (W j : Measure C(ℝ≥0, ℝ)))).map
      (fun w => selectedResidual s w v) =
    (brownianBridgeLaw (show (0 : ℝ) <
      (s v.val.val.2.succ - s v.val.val.2.castSucc : ℝ≥0) from
      NNReal.coe_pos.mpr (tsub_pos_of_lt (hs Fin.castSucc_lt_succ))) 0 0
        (scaledPathLaw 2 (W v.val.val.1)) : Measure C(Icc (0 : ℝ)
          ((s v.val.val.2.succ - s v.val.val.2.castSucc : ℝ≥0) : ℝ), ℝ)) := by
  classical
  let P := Measure.pi (fun j => (W j : Measure C(ℝ≥0, ℝ)))
  let R := fun (w : Fin n → C(ℝ≥0, ℝ)) (i : Fin ℓ) => cellResidual (s i.succ - s i.castSucc)
    (vectorIncrementPathOn (s i.castSucc) (s i.succ - s i.castSucc) w)
  have hR : Measurable R := Measurable.of_eval fun i =>
    (measurable_cellResidual _).comp (measurable_vectorIncrementPathOn _ _)
  let Q := fun i : Fin ℓ => Measure.pi (fun j : Fin n =>
    (brownianBridgeLaw (show (0 : ℝ) < (s i.succ - s i.castSucc : ℝ≥0) from
      NNReal.coe_pos.mpr (tsub_pos_of_lt (hs Fin.castSucc_lt_succ))) 0 0
      (scaledPathLaw 2 (W j)) : Measure C(Icc (0 : ℝ)
        ((s i.succ - s i.castSucc : ℝ≥0) : ℝ), ℝ)))
  have hRlaw : P.map R = Measure.pi Q := mesh_residual_product_law W hW s hs
  -- Project first the selected cell, then its selected row.
  change P.map (((fun z => z v.val.val.1) ∘ (fun z => z v.val.val.2)) ∘ R) = _
  rw [← Measure.map_map ((measurable_pi_apply _).comp (measurable_pi_apply _)) hR, hRlaw]
  rw [← Measure.map_map (measurable_pi_apply _) (measurable_pi_apply _)]
  rw [(measurePreserving_eval Q v.val.val.2).map_eq]
  exact (measurePreserving_eval _ v.val.val.1).map_eq

/-- The selected residuals jointly have their independent centered bridge laws,
by `mesh_residual_product_law` and the injective component selector
(DOV Definition D:bridge-rep). -/
theorem selectedResidual_product_law {n ℓ : ℕ}
    {a : Vertex n ℓ → Vertex n ℓ → Bool}
    (W : Fin n → ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : ∀ j, IsBrownianReal (fun t w => w t) (W j).toMeasure)
    (s : Fin (ℓ + 1) → ℝ≥0) (hs : StrictMono s) :
    (Measure.pi (fun j => (W j : Measure C(ℝ≥0, ℝ)))).map
      (fun w v => selectedResidual s w v) =
    Measure.pi (fun v : {v : ComponentLabel a // SingletonComponent v} =>
      (brownianBridgeLaw (show (0 : ℝ) <
        (s v.val.val.2.succ - s v.val.val.2.castSucc : ℝ≥0) from
        NNReal.coe_pos.mpr (tsub_pos_of_lt (hs Fin.castSucc_lt_succ))) 0 0
          (scaledPathLaw 2 (W v.val.val.1)) : Measure C(Icc (0 : ℝ)
            ((s v.val.val.2.succ - s v.val.val.2.castSucc : ℝ≥0) : ℝ), ℝ))) := by
  classical
  let P := Measure.pi (fun j => (W j : Measure C(ℝ≥0, ℝ)))
  let R := fun (w : Fin n → C(ℝ≥0, ℝ)) (i : Fin ℓ) =>
    cellResidual (s i.succ - s i.castSucc)
      (vectorIncrementPathOn (s i.castSucc) (s i.succ - s i.castSucc) w)
  have hR : Measurable R := Measurable.of_eval fun i =>
    (measurable_cellResidual _).comp (measurable_vectorIncrementPathOn _ _)
  let Q := fun i : Fin ℓ => Measure.pi (fun j : Fin n =>
    (brownianBridgeLaw (show (0 : ℝ) < (s i.succ - s i.castSucc : ℝ≥0) from
      NNReal.coe_pos.mpr (tsub_pos_of_lt (hs Fin.castSucc_lt_succ))) 0 0
      (scaledPathLaw 2 (W j)) : Measure C(Icc (0 : ℝ)
        ((s i.succ - s i.castSucc : ℝ≥0) : ℝ), ℝ)))
  have hRlaw : P.map R = Measure.pi Q := mesh_residual_product_law W hW s hs
  have hcell (i : Fin ℓ) : P.map (fun w => R w i) = Q i := by
    change P.map ((fun x => x i) ∘ R) = Q i
    rw [← Measure.map_map (measurable_pi_apply i) hR, hRlaw]
    exact (measurePreserving_eval Q i).map_eq
  -- The product law gives independence between cells and within each cell.
  have hc : iIndepFun (fun i w => R w i) P := by
    apply (iIndepFun_iff_map_fun_eq_pi_map
      (fun i => ((measurable_pi_apply i).comp hR).aemeasurable)).2
    change P.map R = Measure.pi (fun i => P.map (fun w => R w i))
    rw [hRlaw]
    congr 1
    funext i
    exact (hcell i).symm
  have hr (i : Fin ℓ) : iIndepFun (fun j w => R w i j) P := by
    apply (iIndepFun_iff_map_fun_eq_pi_map
      (fun j => ((measurable_pi_apply j).comp
        ((measurable_pi_apply i).comp hR)).aemeasurable)).2
    change P.map (fun w => R w i) = Measure.pi (fun j => P.map (fun w => R w i j))
    rw [hcell i]
    dsimp only [Q]
    congr 1
    funext j
    change _ = P.map (((fun z => z j) ∘ (fun w => R w i)))
    rw [← Measure.map_map (measurable_pi_apply j) (show Measurable (fun w => R w i) from
      (measurable_pi_apply i).comp hR), hcell i]
    change _ = (Q i).map (fun z => z j)
    exact (measurePreserving_eval (fun j : Fin n =>
      (brownianBridgeLaw (show (0 : ℝ) < (s i.succ - s i.castSucc : ℝ≥0) from
        NNReal.coe_pos.mpr (tsub_pos_of_lt (hs Fin.castSucc_lt_succ))) 0 0
        (scaledPathLaw 2 (W j)) : Measure C(Icc (0 : ℝ)
          ((s i.succ - s i.castSucc : ℝ≥0) : ℝ), ℝ))) j).map_eq.symm
  have hall : iIndepFun (fun p : Fin ℓ × Fin n => fun w => R w p.1 p.2) P :=
    iIndepFun_uncurry' (fun i j => (measurable_pi_apply j).comp
      ((measurable_pi_apply i).comp hR)) hc hr
  -- Select distinct cell-row pairs and identify each marginal.
  have hsel := hall.precomp (singletonCellRow_injective (a := a))
  have heq := hsel.map_fun_eq_pi_map (fun v => (measurable_selectedResidual s v).aemeasurable)
  change P.map (fun w v => selectedResidual s w v) = _ at heq
  rw [heq]
  congr 1
  funext v
  exact selectedResidual_marginal W hW s hs v

/-- Adding the endpoint chord transports a centered bridge law to the bridge
law with those endpoints, by the defining `brownianBridgePath` formula
(DOV Definition D:bridge-rep). -/
theorem centeredBridge_add_chord {T : ℝ} (hT : 0 < T)
    (x y : ℝ) (W : ProbabilityMeasure C(ℝ≥0, ℝ)) :
    (brownianBridgeLaw hT 0 0 W : Measure C(Icc (0 : ℝ) T, ℝ)).map
      (fun p => p + brownianBridgePath hT x y (ContinuousMap.const ℝ≥0 0)) =
    (brownianBridgeLaw hT x y W : Measure C(Icc (0 : ℝ) T, ℝ)) := by
  have hm : Measurable (fun p : C(Icc (0 : ℝ) T, ℝ) =>
      p + brownianBridgePath hT x y (ContinuousMap.const ℝ≥0 0)) :=
    measurable_id.add measurable_const
  -- Both bridges are computed from the same path; only the chord changes.
  change ((W : Measure C(ℝ≥0, ℝ)).map (brownianBridgePath hT 0 0)).map _ =
    (W : Measure C(ℝ≥0, ℝ)).map (brownianBridgePath hT x y)
  rw [Measure.map_map hm (measurable_brownianBridgePath hT 0 0)]
  apply Measure.map_congr
  filter_upwards with w
  ext u
  change (w ⟨u.val - 0, sub_nonneg.mpr u.property.1⟩ - (u.val - 0) / (T - 0) * w ⟨T - 0,
      sub_nonneg.mpr hT.le⟩
    + 0 + (u.val - 0) / (T - 0) * (0 - 0)) +
    (0 - (u.val - 0) / (T - 0) * 0 + x + (u.val - 0) / (T - 0) * (y - x)) =
    w ⟨u.val - 0, sub_nonneg.mpr u.property.1⟩ - (u.val - 0) / (T - 0) * w ⟨T - 0,
        sub_nonneg.mpr hT.le⟩ + x +
      (u.val - 0) / (T - 0) * (y - x)
  ring

/-- The singleton sampler adds the observed chord to the residual of the same
Wiener row, as in DOV Definition D:bridge-rep. -/
noncomputable def singletonBridge {n ℓ : ℕ} {δ : ℝ}
    {a : Vertex n ℓ → Vertex n ℓ → Bool}
    (x : LegalFiber δ a) (s : Fin (ℓ + 1) → ℝ≥0) (hs : StrictMono s)
    (w : Fin n → C(ℝ≥0, ℝ))
    (v : {v : ComponentLabel a // SingletonComponent v}) :
    C(Icc (0 : ℝ) ((s v.val.val.2.succ - s v.val.val.2.castSucc : ℝ≥0) : ℝ), ℝ) :=
  selectedResidual s w v + brownianBridgePath
    (show (0 : ℝ) < (s v.val.val.2.succ - s v.val.val.2.castSucc : ℝ≥0) from
      NNReal.coe_pos.mpr (tsub_pos_of_lt (hs Fin.castSucc_lt_succ)))
    (x.val v.val.val.1 v.val.val.2.castSucc) (x.val v.val.val.1 v.val.val.2.succ)
    (ContinuousMap.const ℝ≥0 0)

private abbrev SingletonLabel {n ℓ : ℕ} (a : Vertex n ℓ → Vertex n ℓ → Bool) :=
  {v : ComponentLabel a // SingletonComponent v}

private abbrev CellPath (T : ℝ≥0) := C(Icc (0 : ℝ) (T : ℝ), ℝ)

private abbrev duration {ℓ : ℕ} (s : Fin (ℓ + 1) → ℝ≥0) (r : Fin ℓ) :=
  s r.succ - s r.castSucc

private theorem duration_pos {ℓ : ℕ} {s : Fin (ℓ + 1) → ℝ≥0}
    (hs : StrictMono s) (r : Fin ℓ) : (0 : ℝ) < duration s r :=
  NNReal.coe_pos.mpr (tsub_pos_of_lt (hs Fin.castSucc_lt_succ))

private noncomputable def chordAddition {n ℓ : ℕ} {δ : ℝ}
    {a : Vertex n ℓ → Vertex n ℓ → Bool}
    (x : LegalFiber δ a) (s : Fin (ℓ + 1) → ℝ≥0) (hs : StrictMono s)
    (v : SingletonLabel a) :
    CellPath (duration s v.val.val.2) → CellPath (duration s v.val.val.2) :=
  fun p => p + brownianBridgePath (duration_pos hs v.val.val.2)
    (x.val v.val.val.1 v.val.val.2.castSucc) (x.val v.val.val.1 v.val.val.2.succ)
    (ContinuousMap.const ℝ≥0 0)

private theorem measurable_chordAddition {n ℓ : ℕ} {δ : ℝ}
    {a : Vertex n ℓ → Vertex n ℓ → Bool}
    (x : LegalFiber δ a) (s : Fin (ℓ + 1) → ℝ≥0) (hs : StrictMono s)
    (v : SingletonLabel a) :
    Measurable (chordAddition x s hs v) :=
  measurable_id.add measurable_const

private noncomputable abbrev wienerRows (n : ℕ) : Measure (Fin n → C(ℝ≥0, ℝ)) :=
  Measure.pi (fun _ => (standardWienerPathLaw : Measure C(ℝ≥0, ℝ)))

private noncomputable abbrev varianceTwoWiener := scaledPathLaw 2 standardWienerPathLaw
/-- Adding the observed chords to the selected residuals of the same Wiener rows
gives the independent scalar endpoint bridge laws, by `selectedResidual_product_law`
and `centeredBridge_add_chord` (DOV Definition D:bridge-rep). -/
theorem singletonBridge_product_law {n ℓ : ℕ} {δ : ℝ}
    {a : Vertex n ℓ → Vertex n ℓ → Bool}
    (x : LegalFiber δ a) (s : Fin (ℓ + 1) → ℝ≥0) (hs : StrictMono s) :
    (Measure.pi (fun _ : Fin n => (standardWienerPathLaw : Measure C(ℝ≥0, ℝ)))).map
      (fun w (v : {v : ComponentLabel a // SingletonComponent v}) =>
        singletonBridge x s hs w v) =
      Measure.pi (fun v : {v : ComponentLabel a // SingletonComponent v} =>
        (brownianBridgeLaw (NNReal.coe_pos.mpr (tsub_pos_of_lt
          (hs (show v.val.val.2.castSucc < v.val.val.2.succ from Fin.castSucc_lt_succ))))
          (x.val v.val.val.1 v.val.val.2.castSucc) (x.val v.val.val.1 v.val.val.2.succ)
          (scaledPathLaw 2 standardWienerPathLaw) : Measure C(Icc (0 : ℝ)
            ((s v.val.val.2.succ - s v.val.val.2.castSucc : ℝ≥0) : ℝ), ℝ))) := by
  classical
  let E := fun v : SingletonLabel a => CellPath (duration s v.val.val.2)
  let R : (Fin n → C(ℝ≥0, ℝ)) → (∀ v, E v) := fun w v => selectedResidual s w v
  let F : ∀ v, E v → E v := chordAddition x s hs
  let μ : ∀ v, Measure (E v) := fun v =>
    brownianBridgeLaw (duration_pos hs v.val.val.2) 0 0 varianceTwoWiener
  let ν : ∀ v, Measure (E v) := fun v =>
    brownianBridgeLaw (duration_pos hs v.val.val.2)
      (x.val v.val.val.1 v.val.val.2.castSucc) (x.val v.val.val.1 v.val.val.2.succ)
          varianceTwoWiener
  have hF (v : SingletonLabel a) : Measurable (F v) := measurable_chordAddition x s hs v
  have hR : Measurable R := Measurable.of_eval (measurable_selectedResidual s)
  -- First select the residuals from the original rows, then add chords coordinatewise.
  have hres : (wienerRows n).map R = Measure.pi μ :=
    selectedResidual_product_law (fun _ => standardWienerPathLaw)
      (fun _ => standardWienerPathLaw_isBrownian) s hs
  have hfactor (v : SingletonLabel a) : (μ v).map (F v) = ν v :=
    centeredBridge_add_chord _ _ _ _
  have (v : SingletonLabel a) : SigmaFinite ((μ v).map (F v)) := by
    rw [hfactor]
    dsimp only [ν]
    infer_instance
  let G : (∀ v, E v) → (∀ v, E v) := fun z v => F v (z v)
  have hG : Measurable G := Measurable.of_eval fun v => (hF v).comp (measurable_pi_apply v)
  change (wienerRows n).map (G ∘ R) = Measure.pi ν
  rw [← Measure.map_map hG hR, hres]
  exact (Measure.pi_map_pi (fun v => (hF v).aemeasurable)).trans
    (congrArg Measure.pi (funext hfactor))

private theorem singleton_enumeration {n ℓ : ℕ}
    {a : Vertex n ℓ → Vertex n ℓ → Bool} (v : SingletonLabel a)
    (i : Fin (componentRows a v.val.val).card) :
    componentRowEnumeration a v.val.val i = v.val.val.1 := by
  classical
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp v.property
  have hself : v.val.val.1 ∈ componentRows a v.val.val := by
    simp only [componentRows, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Relation.ReflTransGen.refl
  have hi : componentRowEnumeration a v.val.val i ∈ componentRows a v.val.val := by
    rw [← Finset.mem_coe, ← componentRowEnumeration_range]
    exact ⟨i, rfl⟩
  rw [hj, Finset.mem_singleton] at hself hi
  exact hi.trans hself.symm

private theorem singleton_kernel {m : ℕ} (hm : m = 1)
    {U T : ℝ≥0} (h : U = T) (hU : (0 : ℝ) < U) (hT : (0 : ℝ) < T)
    (b c : ℝ) (x y : {z : Fin m → ℝ // StrictMono z})
    (hx : ∀ i, x.val i = b) (hy : ∀ i, y.val i = c) :
    let F : CellPath U → (Fin m → CellPath T) := fun p _ => h ▸ p
    (brownianBridgeLaw hU b c varianceTwoWiener : Measure (CellPath U)).map F =
      varianceTwoBridgeLaw T hT x y := by
  subst U
  subst m
  dsimp only
  let ν : ProbabilityMeasure (CellPath T) := brownianBridgeLaw hT b c varianceTwoWiener
  let μ : Fin 1 → Measure (CellPath T) := fun _ => ν
  have hprod : (ν : Measure (CellPath T)).map (fun p (_ : Fin 1) => p) = Measure.pi μ := by
    let e : (Fin 1 → CellPath T) ≃ᵐ CellPath T :=
      MeasurableEquiv.funUnique (Fin 1) (CellPath T)
    have h₁ : (Measure.pi μ).map e = (ν : Measure (CellPath T)) :=
      (measurePreserving_eval μ 0).map_eq
    have h₂ := congrArg (Measure.map e.symm) h₁
    rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id] at h₂
    exact h₂.symm
  have hrestrict : varianceTwoBridgeRestricted T hT x.val y.val = Measure.pi μ := by
    rw [varianceTwoBridgeRestricted_eq]
    have horder : {X : Fin 1 → CellPath T | ∀ u, StrictMono (fun i => X i u)} = univ :=
      Set.eq_univ_of_forall fun X u => Subsingleton.strictMono (fun i => X i u)
    rw [horder, Measure.restrict_univ]
    exact congrArg Measure.pi (funext fun i => by rw [hx i, hy i])
  -- The one-row order event is full, so its normalization has mass one.
  rw [varianceTwoBridgeLaw, hrestrict, measure_univ, inv_one, one_smul]
  exact hprod

private noncomputable abbrev meshNN (t : ℝ) (ht : 0 < t) (ℓ : ℕ) (hℓ : 0 < ℓ)
    (r : Fin (ℓ + 1)) : ℝ≥0 :=
  ⟨meshTime t ℓ r, (AiryBridgeCellGluing.meshTime_mem t ht ℓ hℓ r).1⟩

private theorem meshNN_strictMono (t : ℝ) (ht : 0 < t) (ℓ : ℕ) (hℓ : 0 < ℓ) :
    StrictMono (meshNN t ht ℓ hℓ) :=
  Fin.strictMono_iff_lt_succ.mpr fun r => meshTime_lt t ht ℓ hℓ r

private noncomputable abbrev meshDuration (t : ℝ) (ht : 0 < t) (ℓ : ℕ) : ℝ≥0 :=
  ⟨t / ℓ, by positivity⟩

private theorem meshNN_duration (t : ℝ) (ht : 0 < t) (ℓ : ℕ) (hℓ : 0 < ℓ)
    (r : Fin ℓ) : duration (meshNN t ht ℓ hℓ) r = meshDuration t ht ℓ := by
  apply NNReal.eq
  rw [NNReal.coe_sub ((meshNN_strictMono t ht ℓ hℓ) Fin.castSucc_lt_succ).le]
  exact meshTime_succ_sub_castSucc t ℓ r

private def repeatPath {m : ℕ} {U T : ℝ≥0} (h : U = T)
    (p : CellPath U) (_ : Fin m) : CellPath T := h ▸ p

private theorem measurable_repeatPath {m : ℕ} {U T : ℝ≥0} (h : U = T) :
    Measurable (repeatPath (m := m) h) := by
  subst U
  exact Measurable.of_eval fun _ => measurable_id

/-- The singleton component field uses the observed chord and the original Wiener
increment, transported to the uniform duration of DOV Definition D:bridge-rep. -/
@[no_expose] noncomputable def singletonComponents {n ℓ : ℕ} {δ : ℝ}
    {a : Vertex n ℓ → Vertex n ℓ → Bool} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (x : LegalFiber δ a) (w : Fin n → C(ℝ≥0, ℝ))
    (v : {v : ComponentLabel a // SingletonComponent v}) :
    Fin (componentRows a v.val.val).card → C(Icc (0 : ℝ) (t / ℓ), ℝ) :=
  repeatPath (meshNN_duration t ht ℓ hℓ v.val.val.2)
    (singletonBridge x (meshNN t ht ℓ hℓ) (meshNN_strictMono t ht ℓ hℓ) w v)

private theorem singletonComponents_factor {n ℓ : ℕ} {δ : ℝ}
    {a : Vertex n ℓ → Vertex n ℓ → Bool} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (x : LegalFiber δ a) (v : SingletonLabel a) :
    let T := meshDuration t ht ℓ
    let hT : (0 : ℝ) < T := by change 0 < t / (ℓ : ℝ); positivity
    let s := meshNN t ht ℓ hℓ
    let μ : Measure (CellPath (duration s v.val.val.2)) :=
      brownianBridgeLaw (duration_pos (meshNN_strictMono t ht ℓ hℓ) v.val.val.2)
        (x.val v.val.val.1 v.val.val.2.castSucc) (x.val v.val.val.1 v.val.val.2.succ)
            varianceTwoWiener
    μ.map (repeatPath (meshNN_duration t ht ℓ hℓ v.val.val.2)) =
      varianceTwoBridgeLaw T hT (componentEndpointPair a v.val.val x).1
        (componentEndpointPair a v.val.val x).2 := by
  dsimp only
  -- Every index in the singleton enumeration reads the representative's endpoints.
  refine singleton_kernel v.property _ _ _ _ _ _ _ (fun i => ?_) (fun i => ?_)
  · change x.val (componentRowEnumeration a v.val.val i) v.val.val.2.castSucc = _
    rw [singleton_enumeration v i]
  · change x.val (componentRowEnumeration a v.val.val i) v.val.val.2.succ = _
    rw [singleton_enumeration v i]

/-- The singleton field has exactly the singleton component product of
`componentProductLaw_split` (DOV Definition D:bridge-rep). -/
theorem singletonComponents_product_law {n ℓ : ℕ} {δ : ℝ}
    {a : Vertex n ℓ → Vertex n ℓ → Bool} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (x : LegalFiber δ a) :
    let T : ℝ≥0 := ⟨t / ℓ, by positivity⟩
    let hT : (0 : ℝ) < T := by change 0 < t / (ℓ : ℝ); positivity
    (Measure.pi (fun _ : Fin n => (standardWienerPathLaw : Measure C(ℝ≥0, ℝ)))).map
      (singletonComponents t ht hℓ x) =
      Measure.pi (fun v : {v : ComponentLabel a // SingletonComponent v} =>
        varianceTwoBridgeLaw T hT (componentEndpointPair a v.val.val x).1
          (componentEndpointPair a v.val.val x).2) := by
  classical
  intro T hT
  let s := meshNN t ht ℓ hℓ
  let hs := meshNN_strictMono t ht ℓ hℓ
  let E := fun v : SingletonLabel a => CellPath (duration s v.val.val.2)
  let D := fun v : SingletonLabel a => Fin (componentRows a v.val.val).card → CellPath T
  let S : (Fin n → C(ℝ≥0, ℝ)) → (∀ v, E v) := fun w v => singletonBridge x s hs w v
  let F : ∀ v, E v → D v := fun v => repeatPath (meshNN_duration t ht ℓ hℓ v.val.val.2)
  let G : (∀ v, E v) → (∀ v, D v) := fun z v => F v (z v)
  let μ : ∀ v, Measure (E v) := fun v =>
    brownianBridgeLaw (duration_pos hs v.val.val.2)
      (x.val v.val.val.1 v.val.val.2.castSucc) (x.val v.val.val.1 v.val.val.2.succ)
          varianceTwoWiener
  let ν : ∀ v, Measure (D v) := fun v =>
    varianceTwoBridgeLaw T hT (componentEndpointPair a v.val.val x).1
      (componentEndpointPair a v.val.val x).2
  have hS : Measurable S := Measurable.of_eval fun v =>
    (measurable_chordAddition x s hs v).comp (measurable_selectedResidual s v)
  have hF (v : SingletonLabel a) : Measurable (F v) := measurable_repeatPath _
  have hG : Measurable G := Measurable.of_eval fun v => (hF v).comp (measurable_pi_apply v)
  have hSmap : (wienerRows n).map S = Measure.pi μ := singletonBridge_product_law x s hs
  have hfactor (v : SingletonLabel a) : (μ v).map (F v) = ν v :=
    singletonComponents_factor t ht hℓ x v
  have (v : SingletonLabel a) : SigmaFinite ((μ v).map (F v)) := by
    rw [hfactor]
    have := varianceTwoBridgeLaw_isProbability T hT (componentEndpointPair a v.val.val x).1
      (componentEndpointPair a v.val.val x).2
    infer_instance
  -- Move the common-duration embedding through the product using the scalar equality.
  change (wienerRows n).map (G ∘ S) = Measure.pi ν
  rw [← Measure.map_map hG hS, hSmap]
  exact (Measure.pi_map_pi (fun v => (hF v).aemeasurable)).trans
    (congrArg Measure.pi (funext hfactor))

private theorem measurable_singletonComponents_fixed {n ℓ : ℕ} {δ : ℝ}
    {a : Vertex n ℓ → Vertex n ℓ → Bool}
    (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) (x : LegalFiber δ a) :
    Measurable (singletonComponents t ht hℓ x) :=
  Measurable.of_eval fun v => (measurable_repeatPath _).comp
    ((measurable_chordAddition x _ (meshNN_strictMono t ht ℓ hℓ) v).comp
      (measurable_selectedResidual _ v))

/-- At a fixed legal observation, sample independent Wiener rows and independent
nonsingleton components, then assemble the bridges while retaining the original
rows (DOV Definition D:bridge-rep and proof of Theorem T:airy-lp, Step 1). -/
noncomputable def jointComponentLaw {n ℓ : ℕ} {δ : ℝ}
    {a : Vertex n ℓ → Vertex n ℓ → Bool}
    (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) (x : LegalFiber δ a) :
    Measure ((Fin n → C(ℝ≥0, ℝ)) × (∀ v : ComponentLabel a,
      Fin (componentRows a v.val).card → C(Icc (0 : ℝ) (t / ℓ), ℝ))) := by
  classical
  let T : ℝ≥0 := ⟨t / ℓ, by positivity⟩
  let hT : (0 : ℝ) < T := by change 0 < t / (ℓ : ℝ); positivity
  let D := fun v : ComponentLabel a => Fin (componentRows a v.val).card → C(Icc (0 : ℝ) (T : ℝ), ℝ)
  let e := MeasurableEquiv.piEquivPiSubtypeProd D SingletonComponent
  let ν := Measure.pi (fun v : {v : ComponentLabel a // ¬ SingletonComponent v} =>
    varianceTwoBridgeLaw T hT (componentEndpointPair a v.val.val x).1
      (componentEndpointPair a v.val.val x).2)
  exact ((Measure.pi (fun _ : Fin n => standardWienerPathLaw.toMeasure)).prod ν).map fun p =>
    (p.1, e.symm (singletonComponents t ht hℓ x p.1, p.2))

/-- The fixed-observation assembly retains the Wiener product and recovers the
full bridge component product by `componentProductLaw_split`
(DOV Definition D:bridge-rep). -/
theorem jointComponentLaw_marginals {n ℓ : ℕ} {δ : ℝ}
    {a : Vertex n ℓ → Vertex n ℓ → Bool}
    (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) (x : LegalFiber δ a) :
    let T : ℝ≥0 := ⟨t / ℓ, by positivity⟩
    let hT : (0 : ℝ) < T := by change 0 < t / (ℓ : ℝ); positivity
    (jointComponentLaw t ht hℓ x).map Prod.fst =
      Measure.pi (fun _ : Fin n => (standardWienerPathLaw : Measure C(ℝ≥0, ℝ))) ∧
    (jointComponentLaw t ht hℓ x).map Prod.snd = componentProductLaw T hT a x := by
  classical
  dsimp only
  let T := meshDuration t ht ℓ
  let hT : (0 : ℝ) < T := by change 0 < t / (ℓ : ℝ); positivity
  let D := fun v : ComponentLabel a => Fin (componentRows a v.val).card → CellPath T
  let e := MeasurableEquiv.piEquivPiSubtypeProd D SingletonComponent
  let μ := fun v : ComponentLabel a => varianceTwoBridgeLaw T hT
    (componentEndpointPair a v.val x).1 (componentEndpointPair a v.val x).2
  let ν := Measure.pi (fun v : {v : ComponentLabel a // ¬ SingletonComponent v} => μ v)
  let S : (Fin n → C(ℝ≥0, ℝ)) → (∀ v : SingletonLabel a, D v.val) :=
    singletonComponents t ht hℓ x
  let P := (wienerRows n).prod ν
  let F := Prod.map S (id : (∀ v : {v : ComponentLabel a // ¬ SingletonComponent v},
    D v) → _)
  let G := fun p => (p.1, e.symm (F p))
  have hS : Measurable S := measurable_singletonComponents_fixed t ht hℓ x
  have hF : Measurable F := hS.prodMap measurable_id
  have hG : Measurable G := measurable_fst.prodMk (e.symm.measurable.comp hF)
  have (v : ComponentLabel a) : IsProbabilityMeasure (μ v) :=
    varianceTwoBridgeLaw_isProbability T hT _ _
  constructor
  · change (P.map G).map Prod.fst = wienerRows n
    rw [Measure.map_map measurable_fst hG]
    change P.map Prod.fst = wienerRows n
    exact measurePreserving_fst.map_eq
  · change (P.map G).map Prod.snd = componentProductLaw T hT a x
    rw [Measure.map_map measurable_snd hG]
    change P.map (e.symm ∘ F) = _
    rw [← Measure.map_map e.symm.measurable hF]
    have hprod : P.map F = ((wienerRows n).map S).prod ν := by
      simpa only [Measure.map_id] using
        (Measure.map_prod_map (wienerRows n) ν hS measurable_id).symm
    have hsingleton : (wienerRows n).map S = Measure.pi (fun v : SingletonLabel a => μ v) :=
      singletonComponents_product_law t ht hℓ x
    rw [hprod, hsingleton]
    have hsplit : (componentProductLaw T hT a x).map e =
        (Measure.pi (fun v : SingletonLabel a => μ v)).prod ν :=
      componentProductLaw_split T hT a x
    change ((Measure.pi (fun v : SingletonLabel a => μ v)).prod ν).map e.symm = _
    rw [← hsplit, Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]

private theorem repeatPath_apply {m : ℕ} {U T : ℝ≥0} (h : U = T)
    (p : CellPath U) (j : Fin m) (u : Icc (0 : ℝ) (T : ℝ)) :
    repeatPath h p j u = p ⟨u.val, u.property.1, h.symm ▸ u.property.2⟩ := by
  subst U
  rfl

/-- The singleton field is the observed chord plus the centered increment of
its original Wiener row, by `cellResidual_increment_apply` (DOV T:airy-lp, Step 1). -/
theorem singletonComponents_apply {n ℓ : ℕ} {δ : ℝ}
    {a : Vertex n ℓ → Vertex n ℓ → Bool} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (x : LegalFiber δ a) (w : Fin n → C(ℝ≥0, ℝ)) (v : {v : ComponentLabel a // SingletonComponent
      v})
    (j : Fin (componentRows a v.val.val).card) (u : Icc (0 : ℝ) (t / ℓ)) :
    let i := v.val.val.1
    let r := v.val.val.2
    let L : ℝ≥0 := ⟨meshTime t ℓ r.castSucc, (AiryBridgeCellGluing.meshTime_mem t ht ℓ hℓ _).1⟩
    let U : ℝ≥0 := ⟨meshTime t ℓ r.succ, (AiryBridgeCellGluing.meshTime_mem t ht ℓ hℓ _).1⟩
    let θ := u.val / (t / ℓ)
    singletonComponents t ht hℓ x w v j u =
      Real.sqrt 2 * (w i (L + ⟨u.val, u.property.1⟩) - w i L - θ * (w i U - w i L)) +
        (x.val i r.castSucc + θ * (x.val i r.succ - x.val i r.castSucc)) := by
  intro i r L U θ
  let s := meshNN t ht ℓ hℓ
  let q := duration s r
  have hq : q = meshDuration t ht ℓ := meshNN_duration t ht ℓ hℓ r
  have hLU : L + q = U := add_tsub_cancel_of_le
    ((meshNN_strictMono t ht ℓ hℓ) Fin.castSucc_lt_succ).le
  -- Read the residual in the original clock before evaluating the chord.
  unfold singletonComponents
  erw [repeatPath_apply]
  change cellResidual q (vectorIncrementPathOn L q w) i _ +
    (brownianBridgePath (duration_pos (meshNN_strictMono t ht ℓ hℓ) r)
      (x.val i r.castSucc) (x.val i r.succ) (ContinuousMap.const ℝ≥0 0)) _ = _
  rw [cellResidual_increment_apply, hLU]
  have hqreal : (q : ℝ) = t / ℓ := congrArg NNReal.toReal hq
  change Real.sqrt 2 * (w i (L + ⟨u.val, u.property.1⟩) - w i L - u.val / (q : ℝ) *
      (w i U - w i L)) +
    (0 - (u.val - 0) / ((q : ℝ) - 0) * 0 + x.val i r.castSucc +
      (u.val - 0) / ((q : ℝ) - 0) * (x.val i r.succ - x.val i r.castSucc)) = _
  simp only [hqreal, mul_zero, sub_zero, zero_add, θ]

/-- At each legal observation the original Wiener rows and nonsingleton
components have their independent product law (DOV T:airy-lp, Step 1). -/
theorem jointComponentLaw_nonsingleton {n ℓ : ℕ} {δ : ℝ} {a : Vertex n ℓ → Vertex n ℓ → Bool}
    (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) (x : LegalFiber δ a) :
    let T : ℝ≥0 := ⟨t / ℓ, by positivity⟩
    let hT : (0 : ℝ) < T := by change 0 < t / (ℓ : ℝ); positivity
    (jointComponentLaw t ht hℓ x).map
      (fun p => (p.1, fun v : {v : ComponentLabel a // ¬ SingletonComponent v} => p.2 v.val)) =
      (Measure.pi (fun _ : Fin n => standardWienerPathLaw.toMeasure)).prod (Measure.pi
        (fun v : {v : ComponentLabel a // ¬ SingletonComponent v} =>
          varianceTwoBridgeLaw T hT (componentEndpointPair a v.val.val x).1 (componentEndpointPair a
            v.val.val x).2)) := by
  classical
  intro T hT
  let e := MeasurableEquiv.piEquivPiSubtypeProd
    (fun v : ComponentLabel a => Fin (componentRows a v.val).card → CellPath T) SingletonComponent
  let N := ∀ v : {v : ComponentLabel a // ¬ SingletonComponent v},
    Fin (componentRows a v.val.val).card → CellPath T
  have hS : Measurable (fun (p : (Fin n → C(ℝ≥0, ℝ)) × N) =>
      (singletonComponents t ht hℓ x p.1, p.2)) :=
    ((measurable_singletonComponents_fixed t ht hℓ x).comp measurable_fst).prodMk measurable_snd
  have hf := measurable_fst.prodMk (e.symm.measurable.comp hS)
  -- The nonsingleton projection inverts its side of the component assembly.
  unfold jointComponentLaw
  erw [Measure.map_map (measurable_fst.prodMk ((measurable_snd.comp e.measurable).comp
    measurable_snd)) hf]
  change Measure.map (fun p : (Fin n → C(ℝ≥0, ℝ)) × N =>
    (p.1, (e (e.symm (singletonComponents t ht hℓ x p.1, p.2))).2)) _ = _
  simp only [MeasurableEquiv.apply_symm_apply, Prod.eta, Measure.map_id']
  rfl
end PathLaws.LastPassage.AiryBridgeBrownianDecomposition
