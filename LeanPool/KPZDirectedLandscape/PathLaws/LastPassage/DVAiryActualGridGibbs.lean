/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryBridgeCellGluing
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryBridgeGridMixture
public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.LineEnsembleExterior
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.RescaledMelonGibbsBoundaryKernel
public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.OCY.TodaDoobInteriorBlockBridge
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Probability.Kernel.CondDistrib

/-! The shared observation in DV (62) and the physical cell laws preceding (64). -/

@[expose] public section

open MeasureTheory Set
open ProbabilityTheory
open scoped ENNReal
open PathLaws.BrownianBridgeGibbs
open PathLaws.LastPassage.AiryBridgeGraph
open PathLaws.LastPassage.AiryBridgeCellGluing
open PathLaws.DL

namespace PathLaws.LastPassage.DVAiryActualGridGibbs

noncomputable section

/-- The endpoint grid and the entire lower row in DV (62). -/
def gridObservation (k ℓ : ℕ) (t : ℝ) (L : LineEnsemble) :
    (Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc (0 : ℝ) t, ℝ) :=
  (observations (2 * k) ℓ t L, (L (2 * k)).restrict (Icc (0 : ℝ) t))

/-- The observation in DV (62) is measurable. -/
theorem measurable_gridObservation (k ℓ : ℕ) (t : ℝ) :
    Measurable (gridObservation k ℓ t) := by
  apply (measurable_observations (2 * k) ℓ t).prodMk
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  exact (ContinuousMap.measurable_eval u.val).comp (measurable_pi_apply (2 * k))

/-- The literal top-row restrictions to the physical cells in the conditional law preceding DV (64).
-/
def gridCells (k ℓ : ℕ) (t : ℝ) (L : LineEnsemble) :
    (r : Fin ℓ) → Fin (2 * k) →
      C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ) :=
  fun _ i => (L i.val).restrict _

/-- Measurability of physical cell restrictions follows in Lean from the coordinate evaluations. -/
theorem measurable_gridCells (k ℓ : ℕ) (t : ℝ) : Measurable (gridCells k ℓ t) := by
  apply measurable_pi_iff.mpr
  intro r
  apply measurable_pi_iff.mpr
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  exact (ContinuousMap.measurable_eval u.val).comp (measurable_pi_apply i.val)

/-- The physical variance-two bridge product, restricted to strict row order
and strict avoidance of the observed lower row on one cell, as in the conditional law preceding DV
(64). -/
def gridCellRestrictedLaw {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (h : (Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc (0 : ℝ) t, ℝ))
    (r : Fin ℓ) : Measure (Fin (2 * k) →
      C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ)) :=
  let hab : meshTime t ℓ r.castSucc < meshTime t ℓ r.succ := meshTime_lt t ht ℓ hℓ r
  (Measure.pi (fun i => (brownianBridgeLaw hab (h.1 i r.castSucc) (h.1 i r.succ)
    (scaledPathLaw 2 standardWienerPathLaw) : Measure
      C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ)))).restrict
    {f | ∀ u, StrictAnti (fun i => f i u) ∧
      ∀ i, h.2 ((cellHomeomorph t ht ℓ hℓ r).symm u).val < f i u}

/-- The normalized physical cell law in the paragraph preceding DV (64), with the literal
inverse-mass convention when the restricted measure has zero mass. -/
def gridCellLaw {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (h : (Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc (0 : ℝ) t, ℝ))
    (r : Fin ℓ) : Measure (Fin (2 * k) →
      C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ)) :=
  (gridCellRestrictedLaw t ht hℓ h r Set.univ)⁻¹ • gridCellRestrictedLaw t ht hℓ h r

/-- The product of the physical cell laws asserted before DV (64). -/
def gridFiber {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (h : (Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc (0 : ℝ) t, ℝ)) :
    Measure ((r : Fin ℓ) → Fin (2 * k) →
      C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ)) :=
  Measure.pi (gridCellLaw t ht hℓ h)

/-- The strict acceptance event of the physical cell law preceding DV (64). -/
def gridCellEvent {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (r : Fin ℓ) : Set (((Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc (0 : ℝ) t, ℝ)) ×
      (Fin (2 * k) → C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ))) :=
  {p | ∀ u, StrictAnti (fun i => p.2 i u) ∧
    ∀ i, p.1.2 ((cellHomeomorph t ht ℓ hℓ r).symm u).val < p.2 i u}

/-- Lean proves Borel measurability of the physical acceptance event by compact projection. -/
theorem measurableSet_gridCellEvent {k ℓ : ℕ} (t : ℝ) (ht : 0 < t)
    (hℓ : 0 < ℓ) (r : Fin ℓ) : MeasurableSet (gridCellEvent (k := k) t ht hℓ r) := by
  let A := (Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc (0 : ℝ) t, ℝ)
  let B := Fin (2 * k) → C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ)
  let U := Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ)
  -- A failed row or wall inequality is closed in the data and cell time.
  have hc : IsClosed {q : (A × B) × U |
      (∃ i j, i < j ∧ q.1.2 i q.2 ≤ q.1.2 j q.2) ∨
      ∃ i, q.1.2 i q.2 ≤ q.1.1.2 ((cellHomeomorph t ht ℓ hℓ r).symm q.2).val} := by
    apply IsClosed.union
    · change IsClosed {q : (A × B) × U | ∃ i j, i < j ∧ q.1.2 i q.2 ≤ q.1.2 j q.2}
      have hh : IsClosed (⋃ i : Fin (2 * k), ⋃ j : Fin (2 * k), ⋃ (_ : i < j),
        {q : (A × B) × U | q.1.2 i q.2 ≤ q.1.2 j q.2}) :=
        isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
          isClosed_iUnion_of_finite fun _ => isClosed_le (by fun_prop) (by fun_prop)
      have heq : {q : (A × B) × U | ∃ i j, i < j ∧ q.1.2 i q.2 ≤ q.1.2 j q.2} =
          ⋃ i : Fin (2 * k), ⋃ j : Fin (2 * k), ⋃ (_ : i < j),
            {q : (A × B) × U | q.1.2 i q.2 ≤ q.1.2 j q.2} := by
        ext q
        simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
      exact heq.symm ▸ hh
    · change IsClosed {q : (A × B) × U | ∃ i,
        q.1.2 i q.2 ≤ q.1.1.2 ((cellHomeomorph t ht ℓ hℓ r).symm q.2).val}
      have hh : IsClosed (⋃ i : Fin (2 * k), {q : (A × B) × U |
        q.1.2 i q.2 ≤ q.1.1.2 ((cellHomeomorph t ht ℓ hℓ r).symm q.2).val}) :=
        isClosed_iUnion_of_finite fun i => isClosed_le (by fun_prop) (by
          dsimp only [A]
          fun_prop)
      have heq : {q : (A × B) × U | ∃ i,
          q.1.2 i q.2 ≤ q.1.1.2 ((cellHomeomorph t ht ℓ hℓ r).symm q.2).val} =
          ⋃ i : Fin (2 * k), {q : (A × B) × U |
            q.1.2 i q.2 ≤ q.1.1.2 ((cellHomeomorph t ht ℓ hℓ r).symm q.2).val} := by
        ext q
        simp only [mem_iUnion, mem_ofPred_eq]
      exact heq.symm ▸ hh
  have hp := isClosedMap_fst_of_compactSpace _ hc
  -- Compactness of the cell makes the projection of all failures closed.
  have he : gridCellEvent (k := k) t ht hℓ r =
      (Prod.fst '' {q : (A × B) × U |
        (∃ i j, i < j ∧ q.1.2 i q.2 ≤ q.1.2 j q.2) ∨
        ∃ i, q.1.2 i q.2 ≤ q.1.1.2 ((cellHomeomorph t ht ℓ hℓ r).symm q.2).val})ᶜ := by
    ext p
    constructor
    · intro h ⟨⟨z, u⟩, hz, heq⟩
      change z = p at heq
      subst z
      rcases hz with ⟨i, j, hij, hbad⟩ | ⟨i, hbad⟩
      · exact (h u).1 hij |>.not_ge hbad
      · exact ((h u).2 i).not_ge hbad
    · intro h u
      constructor
      · intro i j hij
        by_contra hn
        exact h ⟨(p, u), Or.inl ⟨i, j, hij, le_of_not_gt hn⟩, rfl⟩
      · intro i
        by_contra hn
        exact h ⟨(p, u), Or.inr ⟨i, le_of_not_gt hn⟩, rfl⟩
  rw [he]
  exact hp.measurableSet.compl

/-- The free variance-two cell bridges, by `blockBridgeKernel`. -/
def gridCellFreeKernel {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (r : Fin ℓ) : Kernel ((Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc (0 : ℝ) t, ℝ))
      (Fin (2 * k) → C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ)) :=
  let hab : meshTime t ℓ r.castSucc < meshTime t ℓ r.succ := meshTime_lt t ht ℓ hℓ r
  (PathLaws.Polymer.OCY.blockBridgeKernel (J := Fin (2 * k)) hab
    (scaledPathLaw 2 standardWienerPathLaw)).comap
    (fun h i => (h.1 i r.castSucc, h.1 i r.succ)) (by fun_prop)

/-- The free bridge sampler is Markov, by `blockBridgeKernel_isMarkov`. -/
instance gridCellFreeKernel_markov {k ℓ : ℕ} (t : ℝ) (ht : 0 < t)
    (hℓ : 0 < ℓ) (r : Fin ℓ) : IsMarkovKernel (gridCellFreeKernel (k := k) t ht hℓ r) := by
  unfold gridCellFreeKernel
  infer_instance

/-- The measurable kernel for the normalized physical cell law preceding DV (64),
constructed using `normalizedSectionKernel` and `blockBridgeKernel_apply`. -/
def gridCellKernel {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) (r : Fin ℓ) :
    Kernel ((Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc (0 : ℝ) t, ℝ))
      (Fin (2 * k) → C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ)) :=
  normalizedSectionKernel (gridCellFreeKernel t ht hℓ r)
    (gridCellEvent t ht hℓ r) (measurableSet_gridCellEvent t ht hℓ r)

/-- Evaluating the kernel gives the literal normalized physical bridge law of
the conditional law preceding DV (64), by `blockBridgeKernel_apply`. -/
theorem gridCellKernel_apply {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (r : Fin ℓ) (h : (Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc (0 : ℝ) t, ℝ)) :
    gridCellKernel t ht hℓ r h = gridCellLaw t ht hℓ h r := by
  -- Evaluate the endpoint bridge product and its acceptance section.
  simp only [gridCellKernel, normalizedSectionKernel, Kernel.coe_mk,
    gridCellFreeKernel, Kernel.comap_apply, PathLaws.Polymer.OCY.blockBridgeKernel_apply,
    gridCellLaw, gridCellRestrictedLaw, gridCellEvent, preimage_ofPred_eq,
    Measure.restrict_apply_univ]

/-- The normalized cell kernel has mass at most one, by `prob_le_one`. -/
theorem gridCellKernel_univ_le_one {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (r : Fin ℓ) (h : (Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc (0 : ℝ) t, ℝ)) :
    gridCellKernel t ht hℓ r h univ ≤ 1 := by
  change ProbabilityTheory.cond (gridCellFreeKernel t ht hℓ r h)
    (Prod.mk h ⁻¹' gridCellEvent t ht hℓ r) univ ≤ 1
  exact MeasureTheory.prob_le_one

/-- Finite mass of the cell kernel follows from `gridCellKernel_univ_le_one`. -/
instance gridCellKernel_finite {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (r : Fin ℓ) : IsFiniteKernel (gridCellKernel (k := k) t ht hℓ r) :=
  ⟨⟨1, ENNReal.one_lt_top, gridCellKernel_univ_le_one t ht hℓ r⟩⟩

/-- Each physical cell law is finite, by `gridCellKernel_univ_le_one`. -/
instance gridCellLaw_finite {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (h : (Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc (0 : ℝ) t, ℝ))
    (r : Fin ℓ) : IsFiniteMeasure (gridCellLaw t ht hℓ h r) := by
  rw [← gridCellKernel_apply t ht hℓ r h]
  infer_instance

/-- The product fiber is finite, by `gridCellLaw_finite` and `Measure.pi`. -/
instance gridFiber_finite {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (h : (Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc (0 : ℝ) t, ℝ)) :
    IsFiniteMeasure (gridFiber t ht hℓ h) := by
  unfold gridFiber
  infer_instance

/-- The physical product fiber is measurable, by `Measure.pi_pi` and
`Measurable.measure_of_isPiSystem`. This gives a Lean measurability proof for the product law
preceding DV (64). -/
theorem measurable_gridFiber {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) :
    Measurable (gridFiber (k := k) t ht hℓ) := by
  classical
  -- On a rectangle the product law evaluates as a product of measurable masses.
  have hr (s : (r : Fin ℓ) → Set (Fin (2 * k) →
      C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ)))
      (hs : ∀ r, MeasurableSet (s r)) :
      Measurable (fun h => gridFiber (k := k) t ht hℓ h (univ.pi s)) := by
    simp only [gridFiber, Measure.pi_pi]
    apply Finset.measurable_prod
    intro r _
    simpa only [← gridCellKernel_apply t ht hℓ r] using
      (gridCellKernel t ht hℓ r).measurable_coe (hs r)
  -- Rectangles generate the product field; their univ case controls total mass.
  apply Measurable.measure_of_isPiSystem generateFrom_pi.symm isPiSystem_pi
  · rintro _ ⟨s, hs, rfl⟩
    exact hr s (fun i => hs i (mem_univ i))
  · simpa only [pi_univ] using hr (fun _ => univ) (fun _ => MeasurableSet.univ)

/-- The finite product kernel has the physical fiber `gridFiber`, by
`measurable_gridFiber`. -/
def gridKernel {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) :
    Kernel ((Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc (0 : ℝ) t, ℝ))
      ((r : Fin ℓ) → Fin (2 * k) →
        C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ)) where
  toFun := gridFiber t ht hℓ
  measurable' := measurable_gridFiber t ht hℓ

/-- The product kernel is finite, since each factor has mass at most one
by `gridCellKernel_univ_le_one`. -/
instance gridKernel_finite {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ) :
    IsFiniteKernel (gridKernel (k := k) t ht hℓ) := by
  refine ⟨⟨1, ENNReal.one_lt_top, fun h => ?_⟩⟩
  change gridFiber t ht hℓ h univ ≤ 1
  have hu : (univ.pi (fun r : Fin ℓ =>
      (univ : Set (Fin (2 * k) → C(Icc (meshTime t ℓ r.castSucc)
        (meshTime t ℓ r.succ), ℝ))))) = univ := pi_univ univ
  rw [← hu, gridFiber, Measure.pi_pi]
  exact Finset.prod_le_one fun r _ => by
    rw [← gridCellKernel_apply t ht hℓ r h]
    exact gridCellKernel_univ_le_one t ht hℓ r h

private theorem meshTime_mono (t : ℝ) (ht : 0 ≤ t) (ℓ : ℕ)
    (a b : Fin (ℓ + 1)) (hab : a ≤ b) : meshTime t ℓ a ≤ meshTime t ℓ b := by
  unfold meshTime
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg ℓ)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hab) ht

private theorem mesh_node_exterior (t : ℝ) (ht : 0 ≤ t) (ℓ : ℕ)
    (r : Fin ℓ) (j : Fin (ℓ + 1)) :
    meshTime t ℓ j ∉ Ioo (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ) := by
  intro h
  by_cases hj : j.val ≤ r.val
  · have hle := meshTime_mono t ht ℓ j r.castSucc (by exact hj)
    exact (not_lt_of_ge hle) h.1
  · have hle := meshTime_mono t ht ℓ r.succ j (by change r.val + 1 ≤ j.val; omega)
    exact (not_lt_of_ge hle) h.2

private theorem other_cell_exterior (t : ℝ) (ht : 0 ≤ t) (ℓ : ℕ)
    (r s : Fin ℓ) (hrs : s ≠ r)
    (u : Icc (meshTime t ℓ s.castSucc) (meshTime t ℓ s.succ)) :
    u.val ∉ Ioo (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ) := by
  intro hu
  by_cases hsr : s.val < r.val
  · have hle := meshTime_mono t ht ℓ s.succ r.castSucc
      (by change s.val + 1 ≤ r.val; omega)
    exact (not_lt_of_ge (le_trans u.2.2 hle)) hu.1
  · have hle := meshTime_mono t ht ℓ r.succ s.castSucc
      (by change r.val + 1 ≤ s.val; have := Fin.val_ne_of_ne hrs; omega)
    exact (not_lt_of_ge (le_trans hle u.2.1)) hu.2

/-- The exterior field is a subfield of the line-ensemble Borel field, by
`lineEnsembleExterior` (Aggarwal–Huang, Definition 2.2). -/
theorem lineEnsembleExterior_le (k m : ℕ) (a b : ℝ) :
    lineEnsembleExterior k m a b ≤ (inferInstance : MeasurableSpace LineEnsemble) := by
  unfold lineEnsembleExterior
  refine iSup_le fun i => iSup_le fun t => iSup_le fun _ => ?_
  exact ((ContinuousMap.measurable_eval t).comp (measurable_pi_apply i)).comap_le

/-- The observation from DV (62), including its endpoint grid and full lower
row, is measurable in each cell exterior. Lean uses the endpoint coordinates
and `measurable_exterior_curve` followed by restriction to `[0,t]`. -/
theorem measurable_gridObservation_exterior (k ℓ : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (hk : 0 < k) (r : Fin ℓ) :
    Measurable[lineEnsembleExterior 0 (2 * k - 1)
      (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), inferInstance]
      (gridObservation k ℓ t) := by
  let _ := lineEnsembleExterior 0 (2 * k - 1)
    (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ)
  apply Measurable.prodMk
  · apply measurable_pi_iff.mpr
    intro i
    apply measurable_pi_iff.mpr
    intro j
    apply measurable_exterior_eval
    intro h
    exact mesh_node_exterior t ht ℓ r j h.2
  · have hc := PathLaws.BrownianBridgeGibbs.measurable_exterior_curve 0 (2 * k - 1)
      (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ) (2 * k) (by
        simp only [Set.mem_Icc]
        omega)
    have hr : Measurable (fun f : C(ℝ, ℝ) => f.restrict (Icc (0 : ℝ) t)) := by
      apply ContinuousMap.measurable_iff_eval.mpr
      intro u
      exact ContinuousMap.measurable_eval u.val
    exact hr.comp (by simpa only [Function.comp_apply] using hc)

/-- Every other closed physical cell, including a shared endpoint, is
measurable in the exterior of the selected cell. This Lean fact supports the
conditional product assertion preceding DV (64). -/
theorem measurable_gridCell_exterior (k ℓ : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (r s : Fin ℓ) (hrs : s ≠ r) :
    Measurable[lineEnsembleExterior 0 (2 * k - 1)
      (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), inferInstance]
      (fun L => gridCells k ℓ t L s) := by
  let _ := lineEnsembleExterior 0 (2 * k - 1)
    (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ)
  apply measurable_pi_iff.mpr
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  apply measurable_exterior_eval
  intro h
  exact other_cell_exterior t ht ℓ r s hrs u h.2

/-- The tuple of all other physical cells is measurable in the selected
cell's exterior. Lean uses this to factor rectangle tests for the conditional
product assertion preceding DV (64). -/
theorem measurable_gridOtherCells_exterior (k ℓ : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (r : Fin ℓ) :
    Measurable[lineEnsembleExterior 0 (2 * k - 1)
      (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), inferInstance]
      (fun L => fun s : {s : Fin ℓ // s ≠ r} => gridCells k ℓ t L s.val) := by
  let _ := lineEnsembleExterior 0 (2 * k - 1)
    (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ)
  apply measurable_pi_iff.mpr
  intro s
  exact measurable_gridCell_exterior k ℓ t ht r s.val s.property

/-- A bounded exterior weight can be factored through a single-cell conditional
expectation, by `condExp_stronglyMeasurable_mul_of_bound` and `integral_condExp`.
This is the one-cell step in Lean's proof of the product assertion preceding DV (64). -/
theorem integral_mul_eq_of_condExp {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {w f g : Ω → ℝ} (hw : StronglyMeasurable[m] w)
    (hf : Integrable f μ) (C : ℝ) (hwC : ∀ᵐ x ∂μ, ‖w x‖ ≤ C)
    (hfg : μ[f | m] =ᵐ[μ] g) :
    ∫ x, w x * f x ∂μ = ∫ x, w x * g x ∂μ := by
  -- Pull the bounded exterior factor out of the conditional expectation.
  have hp := condExp_stronglyMeasurable_mul_of_bound hm hw hf C hwC
  -- Integrating the conditional expectation removes the conditioning.
  calc
    ∫ x, w x * f x ∂μ = ∫ x, μ[w * f | m] x ∂μ :=
      (integral_condExp hm).symm
    _ = ∫ x, w x * g x ∂μ := by
      apply integral_congr_ae
      filter_upwards [hp, hfg] with x hp' hg'
      simpa only [Pi.mul_apply, hg'] using hp'

/-- Iterating `integral_mul_eq_of_condExp` factors bounded rectangle tests from
single-cell conditional expectations in Lean's proof of the product assertion
preceding DV (64). Each replacement is
measurable in every exterior; every unreplaced test is measurable in all other
exteriors. -/
theorem integral_finset_prod_eq_of_condExp {Ω ι : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] (m : ι → MeasurableSpace Ω)
    (hm : ∀ i, m i ≤ m₀) (f g : ι → Ω → ℝ)
    (hf : ∀ i, Integrable (f i) μ)
    (hcross : ∀ i j, i ≠ j → Measurable[m i, inferInstance] (f j))
    (hg : ∀ i j, Measurable[m i, inferInstance] (g j))
    (hfb : ∀ i x, ‖f i x‖ ≤ 1) (hgb : ∀ i x, ‖g i x‖ ≤ 1)
    (hcond : ∀ i, μ[f i | m i] =ᵐ[μ] g i)
    (s : Finset ι) (w : Ω → ℝ)
    (hw : ∀ i, Measurable[m i, inferInstance] w) (hwb : ∀ x, ‖w x‖ ≤ 1) :
    ∫ x, w x * ∏ i ∈ s, f i x ∂μ = ∫ x, w x * ∏ i ∈ s, g i x ∂μ := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => simp only [Finset.prod_empty, mul_one]
  | @insert i s hi ih =>
    have hmeas : Measurable[m i, inferInstance] (fun x => w x * ∏ j ∈ s, f j x) :=
      (hw i).mul (s.measurable_fun_prod fun j hj => hcross i j (by
        intro e; subst j; exact hi hj))
    have hbound : ∀ x, ‖w x * ∏ j ∈ s, f j x‖ ≤ 1 := by
      intro x
      calc
        ‖w x * ∏ j ∈ s, f j x‖ = ‖w x‖ * ‖∏ j ∈ s, f j x‖ := norm_mul _ _
        _ ≤ 1 * 1 := mul_le_mul (hwb x)
          ((Finset.norm_prod_le s _).trans (Finset.prod_le_one₀
            (fun _ _ => norm_nonneg _) (fun j _ => hfb j x))) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul _
    have hone := integral_mul_eq_of_condExp (hm i) hmeas.stronglyMeasurable
      (hf i) 1 (Filter.Eventually.of_forall hbound) (hcond i)
    have hnext := ih (fun x => w x * g i x)
      (fun j => (hw j).mul (hg j i)) (fun x => by
        rw [norm_mul]
        calc
          ‖w x‖ * ‖g i x‖ ≤ 1 * 1 :=
            mul_le_mul (hwb x) (hgb i x) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul _)
    simp only [Finset.prod_insert hi] at ⊢
    calc
      ∫ x, w x * (f i x * ∏ j ∈ s, f j x) ∂μ =
          ∫ x, (w x * ∏ j ∈ s, f j x) * f i x ∂μ := by
            congr 1; funext x; ring
      _ = ∫ x, (w x * ∏ j ∈ s, f j x) * g i x ∂μ := hone
      _ = ∫ x, (w x * g i x) * ∏ j ∈ s, f j x ∂μ := by
            congr 1; funext x; ring
      _ = ∫ x, (w x * g i x) * ∏ j ∈ s, g j x ∂μ := hnext
      _ = ∫ x, w x * (g i x * ∏ j ∈ s, g j x) ∂μ := by
            congr 1; funext x; ring


private theorem indicator_condExp_of_condDistrib {Ω A B : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B] [StandardBorelSpace B]
    [Nonempty B] {μ : Measure Ω} [IsFiniteMeasure μ] {E : Ω → A} {Y : Ω → B}
    {κ : Ω → Measure B} (hE : Measurable E) (hY : Measurable Y)
    (hc : ∀ᵐ x ∂μ, condDistrib Y E μ (E x) = κ x)
    {s : Set B} (hs : MeasurableSet s) :
    μ⟦Y ⁻¹' s | MeasurableSpace.comap E inferInstance⟧ =ᵐ[μ] fun x => (κ x).real s := by
  -- Integrating indicator tests gives Mathlib's conditional expectation identity.
  refine (condDistrib_ae_eq_condExp hE hY hs).symm.trans ?_
  filter_upwards [hc] with x hx
  rw [hx]

/-- The joint law and conditional product assertion preceding DV (64), starting
from the shared observation in (62) and the same-ensemble single-cell Gibbs
input `hcell`. The compact projection argument, exterior measurability, and
rectangle iteration below are Lean derivations supporting that assertion; the
conditional law given the observation is the product of the physical cell laws. -/
theorem grid_gibbs_of_cell_condDistrib {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (t : ℝ) (ht : 0 < t) (μ : Measure LineEnsemble) [IsProbabilityMeasure μ]
    (hcell : ∀ r : Fin ℓ,
      let E := exteriorObservation 0 (2 * k - 1) (meshTime t ℓ r.castSucc)
        (meshTime t ℓ r.succ)
      ∀ᵐ L ∂μ, condDistrib (fun L => gridCells k ℓ t L r) E μ (E L) =
        gridCellLaw t ht hℓ (gridObservation k ℓ t L) r) :
    μ.map (fun L => (gridObservation k ℓ t L, gridCells k ℓ t L)) =
        μ.map (gridObservation k ℓ t) ⊗ₘ gridKernel (k := k) t ht hℓ ∧
      condDistrib (gridCells k ℓ t) (gridObservation k ℓ t) μ =ᵐ[μ.map (gridObservation k ℓ t)]
        gridKernel (k := k) t ht hℓ := by
  classical
  let H := gridObservation k ℓ t
  let Y := gridCells k ℓ t
  let K := gridKernel (k := k) t ht hℓ
  let m := fun r : Fin ℓ => lineEnsembleExterior 0 (2 * k - 1)
    (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ)
  have hH : Measurable H := measurable_gridObservation k ℓ t
  have hY : Measurable Y := measurable_gridCells k ℓ t
  have hm (r) : m r ≤ (inferInstance : MeasurableSpace LineEnsemble) := lineEnsembleExterior_le _ _
    _ _
  have hHE (r) : Measurable[m r, inferInstance] H :=
    measurable_gridObservation_exterior k ℓ t ht.le hk r
  let J := μ.map (fun L => (H L, Y L))
  let Q := μ.map H ⊗ₘ K
  -- Test the joint law on an observation event and one event from each cell.
  have hrect (a : Set _) (ha : MeasurableSet a) (s : (r : Fin ℓ) → Set
      (Fin (2 * k) → C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ)))
      (hs : ∀ r, MeasurableSet (s r)) : J (a ×ˢ univ.pi s) = Q (a ×ˢ univ.pi s) := by
    let R := univ.pi s
    have hR : MeasurableSet R := MeasurableSet.pi countable_univ fun r _ => hs r
    let f := fun r L => ((Y · r) ⁻¹' s r).indicator (fun _ => (1 : ℝ)) L
    let g := fun r L => (gridCellKernel t ht hℓ r (H L) (s r)).toReal
    let w := (H ⁻¹' a).indicator (fun _ => (1 : ℝ))
    have hy (r) : Measurable (Y · r) := (measurable_pi_apply r).comp hY
    have hf (r) : Integrable (f r) μ := (integrable_const 1).indicator (hy r (hs r))
    have hcross (i j) (hij : i ≠ j) : Measurable[m i, inferInstance] (f j) :=
      measurable_const.indicator (measurable_gridCell_exterior k ℓ t ht.le i j hij.symm (hs j))
    have hg (i j) : Measurable[m i, inferInstance] (g j) :=
      ((gridCellKernel t ht hℓ j).measurable_coe (hs j)).ennreal_toReal.comp (hHE i)
    have hfb (r L) : ‖f r L‖ ≤ 1 := by
      by_cases h : Y L r ∈ s r <;> simp [f, h]
    have hgb (r L) : ‖g r L‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr
        ((measure_mono (subset_univ _)).trans (gridCellKernel_univ_le_one t ht hℓ r (H L)))
    have hw (r) : Measurable[m r, inferInstance] w :=
      measurable_const.indicator (hHE r ha)
    have hwb (L) : ‖w L‖ ≤ 1 := by
      by_cases h : H L ∈ a <;> simp [w, h]
    -- Convert each full-exterior Gibbs identity into the corresponding indicator test.
    have hc (r) : μ[f r | m r] =ᵐ[μ] g r := by
      rw [show m r = _ from lineEnsembleExterior_eq_comap _ _ _ _]
      apply indicator_condExp_of_condDistrib (hE := ?_) (hY := hy r) _ (hs r)
      · exact measurable_iff_comap_le.mpr (lineEnsembleExterior_eq_comap _ _ _ _ ▸ hm r)
      · simpa only [gridCellKernel_apply] using hcell r
    -- Replace each cell test while leaving the observation and other cells exterior-measurable.
    have hprod := integral_finset_prod_eq_of_condExp m hm f g hf hcross hg hfb hgb hc
      Finset.univ w hw hwb
    have hfprod (L) : w L * ∏ r, f r L =
        ((fun L => (H L, Y L)) ⁻¹' (a ×ˢ R)).indicator (fun _ => (1 : ℝ)) L := by
      by_cases haL : H L ∈ a
      · by_cases hYL : ∀ r, Y L r ∈ s r
        · simp [w, f, R, haL, hYL]
        · obtain ⟨r, hr⟩ := not_forall.mp hYL
          have hz : ∏ j, f j L = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ r) (by simp [f, hr])
          simp [w, R, haL, hYL, hz]
      · simp [w, R, haL]
    have hgprod (L) : w L * ∏ r, g r L =
        ((a.indicator (fun h => K h R) ∘ H) L).toReal := by
      have hmass : K (H L) R = ∏ r, gridCellKernel t ht hℓ r (H L) (s r) := by
        change gridFiber t ht hℓ (H L) (univ.pi s) = _
        simp only [gridFiber, Measure.pi_pi, gridCellKernel_apply]
      by_cases haL : H L ∈ a
      · simp [w, g, haL, hmass, ENNReal.toReal_prod]
      · simp [w, haL]
    -- The two real integrals are the finite rectangle masses.
    have htest : Measurable (a.indicator (fun h => K h R)) :=
      (K.measurable_coe hR).indicator ha
    have hfin (L) : a.indicator (fun h => K h R) (H L) < ∞ := by
      by_cases haL : H L ∈ a
      · rw [indicator_of_mem haL]
        exact measure_lt_top _ _
      · rw [indicator_of_notMem haL]
        exact ENNReal.zero_lt_top
    have hleft := (hH.prodMk hY) (ha.prod hR)
    simp_rw [hfprod, hgprod] at hprod
    rw [integral_indicator_const 1 hleft, smul_eq_mul, mul_one, integral_toReal (htest.comp
      hH).aemeasurable
      (Filter.Eventually.of_forall hfin)] at hprod
    simp only [Function.comp_apply] at hprod
    rw [← lintegral_map htest hH,
      lintegral_indicator ha] at hprod
    change (μ.map (fun L => (H L, Y L))) (a ×ˢ R) = (μ.map H ⊗ₘ K) (a ×ˢ R)
    rw [Measure.map_apply (hH.prodMk hY) (ha.prod hR), Measure.compProd_apply_prod ha hR]
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (by
      rw [← Measure.compProd_apply_prod ha hR]
      exact measure_ne_top Q _)).mp hprod
  -- The observation sets and finite cell rectangles generate the joint field.
  have hj : J = Q := by
    let S := image2 (· ×ˢ ·) {a : Set ((Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc (0 : ℝ) t, ℝ)) |
      MeasurableSet a}
      (pi univ '' pi univ fun r : Fin ℓ => {s : Set
        (Fin (2 * k) → C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ)) |
          MeasurableSet s})
    refine Measure.ext_of_generateFrom_of_cover_subset (S := S) (T := {univ}) ?_
      (MeasurableSpace.isPiSystem_measurableSet.prod isPiSystem_pi) ?_ (countable_singleton _) (by
        simp)
      (fun _ _ => measure_ne_top J _) ?_
    · exact (generateFrom_eq_prod MeasurableSpace.generateFrom_measurableSet generateFrom_pi
        isCountablySpanning_measurableSet
        (IsCountablySpanning.pi fun _ => isCountablySpanning_measurableSet)).symm
    · rw [singleton_subset_iff, ← univ_prod_univ]
      refine ⟨univ, ?_, univ, ?_, rfl⟩
      · simpa only [mem_ofPred_eq] using (MeasurableSet.univ : MeasurableSet
          (univ : Set ((Fin (2 * k) → Fin (ℓ + 1) → ℝ) × C(Icc (0 : ℝ) t, ℝ))))
      · refine ⟨fun _ => univ, ?_, pi_univ univ⟩
        intro r _
        simp only [mem_ofPred_eq, MeasurableSet.univ]
    · rintro _ ⟨a, ha, _, ⟨s, hs, rfl⟩, rfl⟩
      exact hrect a ha s (fun r => hs r (mem_univ r))
  -- Conditional-distribution uniqueness identifies the kernel on observed data.
  exact ⟨hj, condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hH hY hj⟩

end
end PathLaws.LastPassage.DVAiryActualGridGibbs
