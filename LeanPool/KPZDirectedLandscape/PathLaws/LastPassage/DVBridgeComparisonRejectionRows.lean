/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVBridgeSpliceComponentProjection
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVGoodExteriorClearance
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVConditionedIncrementSuffix
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryBrownianSliceAbsoluteContinuity

/-! The suffix and retained-row marginals in Dauvergne–Virág Lemma 7.3. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set PathLaws.DL
open PathLaws.LastPassage.AiryBridgeGraph
open PathLaws.LastPassage.AiryBridgeConcatenatedLaw
open PathLaws.LastPassage.AiryBridgeRepresentationLaw
open PathLaws.LastPassage.DVRaisedGridChannels
open PathLaws.LastPassage.DVBridgeSpliceComponentProjection
open PathLaws.LastPassage.DVBridgeSpliceEvents
open PathLaws.LastPassage.DVBridgeSpliceProjection
open PathLaws.LastPassage.DVBridgeSpliceSuffixLaw
open scoped NNReal

namespace PathLaws.LastPassage

noncomputable section

/-- The forward clock from elapsed time to the physical cell in the grid of
Dauvergne–Virág Lemma 7.3. -/
def dvSuffixCellTime (t : ℝ) (ℓ : ℕ) (r : Fin ℓ) :
    C(Icc (0 : ℝ) (t / ℓ), Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ)) :=
  ⟨fun u => ⟨meshTime t ℓ r.castSucc + u.val,
    le_add_of_nonneg_right u.property.1, by
      have hu : (u : ℝ) ≤ t / ℓ := u.property.2
      have hd := meshTime_succ_sub_castSucc t ℓ r
      linarith only [hu, hd]⟩, by fun_prop⟩

/-- Elapsed and physical clocks undo one another on a mesh cell, as used in
the conditioning construction before Dauvergne–Virág (64). -/
theorem dv_suffix_cell_clocks (t : ℝ) (ℓ : ℕ) (r : Fin ℓ) :
    (∀ u, meshCellClock t ℓ r (dvSuffixCellTime t ℓ r u) = u) ∧
    (∀ u, dvSuffixCellTime t ℓ r (meshCellClock t ℓ r u) = u) := by
  constructor
  · intro u
    apply Subtype.ext
    change meshTime t ℓ r.castSucc + u.val - meshTime t ℓ r.castSucc = u.val
    ring
  · intro u
    apply Subtype.ext
    change meshTime t ℓ r.castSucc + (u.val - meshTime t ℓ r.castSucc) = u.val
    ring

/-- Translating the physical cell to elapsed time transports its conditioned
variance-two bridge product and literal wall. This Lean derivation uses
`map_shiftRows_conditioned_bridgeLaw` in the intervalwise application in
Dauvergne–Virág (63). -/
theorem dv_suffix_conditioned_cell_time {n ℓ : ℕ} (t : ℝ) (ht : 0 < t)
    (hℓ : 0 < ℓ) (r : Fin ℓ) (x y : Fin n → ℝ)
    (wall : C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ)) :
    let hT : (0 : ℝ) < t / ℓ := by positivity
    let h : meshTime t ℓ r.castSucc < meshTime t ℓ r.succ :=
      meshTime_lt t ht ℓ hℓ r
    let W := scaledPathLaw 2 standardWienerPathLaw
    (cond (Measure.pi fun i => (brownianBridgeLaw h (x i) (y i) W :
      Measure C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ)))
      {p | (∀ i u, wall u < p i u) ∧ ∀ u, StrictMono (fun i => p i u)}).map
        (fun p i => (p i).comp (dvSuffixCellTime t ℓ r)) =
    cond (Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i) W :
      Measure C(Icc (0 : ℝ) (t / ℓ), ℝ)))
      {p | (∀ i u, wall (dvSuffixCellTime t ℓ r u) < p i u) ∧
        ∀ u, StrictMono (fun i => p i u)} := by
  intro hT h W
  let a := meshTime t ℓ r.castSucc
  have hleft : a + 0 = meshTime t ℓ r.castSucc := add_zero a
  have hright : a + t / ℓ = meshTime t ℓ r.succ := by
    have hd := meshTime_succ_sub_castSucc t ℓ r
    change meshTime t ℓ r.succ - a = t / ℓ at hd
    linarith only [hd]
  let E := chGapShiftRowsEquiv a hleft hright n
  let A : Set (Fin n → C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ)) :=
    {p | (∀ i u, wall u < p i u) ∧ ∀ u, StrictMono (fun i => p i u)}
  have hback (p : Fin n → C(Icc (0 : ℝ) (t / ℓ), ℝ)) (i : Fin n) :
      E.symm p i = (p i).comp (meshCellClock t ℓ r) := by
    ext u
    change p i ⟨-a + u.val, _⟩ = p i (meshCellClock t ℓ r u)
    apply congrArg (p i)
    apply Subtype.ext
    change -a + u.val = u.val - a
    ring
  -- The inverse clock reads the same wall inequalities and order at every time.
  have hpre : E.symm ⁻¹' A =
      {p | (∀ i u, wall (dvSuffixCellTime t ℓ r u) < p i u) ∧
        ∀ u, StrictMono (fun i => p i u)} := by
    ext p
    change ((∀ i u, wall u < E.symm p i u) ∧
      ∀ u, StrictMono (fun i => E.symm p i u)) ↔ _
    simp only [hback, ContinuousMap.comp_apply]
    constructor
    · rintro ⟨hw, ho⟩
      constructor
      · intro i u
        simpa only [(dv_suffix_cell_clocks t ℓ r).1 u] using hw i (dvSuffixCellTime t ℓ r u)
      · intro u
        simpa only [(dv_suffix_cell_clocks t ℓ r).1 u] using ho (dvSuffixCellTime t ℓ r u)
    · rintro ⟨hw, ho⟩
      refine ⟨?_, fun u => ho (meshCellClock t ℓ r u)⟩
      intro i u
      simpa only [(dv_suffix_cell_clocks t ℓ r).2 u] using hw i (meshCellClock t ℓ r u)
  -- The forward map of the general transport is the elapsed-to-physical clock.
  change (ProbabilityTheory.cond _ A).map (chGapShiftRows a hleft hright) = _
  calc
    _ = ProbabilityTheory.cond _ (E.symm ⁻¹' A) :=
      map_shiftRows_conditioned_bridgeLaw hT h a hleft hright n x y W A
    _ = _ := by rw [hpre]

/-- Adding the same chord to a free bridge shifts its two pins by
`map_bridge_add_chord` in the intervalwise application of Dauvergne–Virág (63). -/
theorem dv_suffix_bridge_add_chord (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x y a b : ℝ) (W : ProbabilityMeasure C(ℝ≥0, ℝ)) :
    (brownianBridgeLaw hT x y W : Measure (BridgePath T)).map
      (fun p => p + pinChord T a b) =
    brownianBridgeLaw hT (x + a) (y + b) W :=
  map_bridge_add_chord T hT x y a b

/-- A common chord transports the wall-conditioned suffix bridge product and
its wall, preserving strict order. This Lean derivation supplies the
conditioned height change for the intervalwise application in Dauvergne–Virág
(63). -/
theorem dv_suffix_conditioned_add_chord {n : ℕ} (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (x y : Fin (n + 1) → ℝ) (wall : BridgePath T) (a b : ℝ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) :
    (cond (Measure.pi fun i => (brownianBridgeLaw hT (x i) (y i) W :
      Measure (BridgePath T)))
      {p | (∀ i u, wall u < p i u) ∧ ∀ u, StrictMono (fun i => p i u)}).map
        (fun p i => p i + pinChord T a b) =
    cond (Measure.pi fun i => (brownianBridgeLaw hT (x i + a) (y i + b) W :
      Measure (BridgePath T)))
      {p | (∀ i u, (wall + pinChord T a b) u < p i u) ∧
        ∀ u, StrictMono (fun i => p i u)} := by
  let F : (Fin (n + 1) → BridgePath T) → (Fin (n + 1) → BridgePath T) :=
    fun p i => p i + pinChord T a b
  let E : Set (Fin (n + 1) → BridgePath T) :=
    {p | (∀ i u, (wall + pinChord T a b) u < p i u) ∧
      ∀ u, StrictMono (fun i => p i u)}
  have hF : Measurable F := by fun_prop
  have hE : MeasurableSet E := measurableSet_physical_avoiding T (wall + pinChord T a b)
  have hpre : F ⁻¹' E = {p | (∀ i u, wall u < p i u) ∧
      ∀ u, StrictMono (fun i => p i u)} := by
    ext p
    simp only [F, E, mem_preimage, mem_ofPred_eq, add_apply,
      StrictMono, add_lt_add_iff_right]
  -- The event is the preimage of the shifted wall event.
  rw [← hpre, map_cond_preimage _ F hF E hE]
  congr 1
  -- Independence lets the scalar bridge identity act on every coordinate.
  rw [Measure.pi_map_pi (fun _ => (by fun_prop : Measurable
    (fun p : BridgePath T => p + pinChord T a b)).aemeasurable)]
  simp only [dv_suffix_bridge_add_chord]

private theorem measurableSet_cell_avoiding {n : ℕ} {a b : ℝ}
    (wall : C(Set.Icc a b, ℝ)) :
    MeasurableSet {X : Fin n → C(Set.Icc a b, ℝ) |
      (∀ i u, wall u < X i u) ∧ ∀ u, StrictMono (fun i => X i u)} := by
  -- Reversing the rows preserves wall avoidance and reverses the strict order.
  let reverse := fun (X : Fin n → C(Set.Icc a b, ℝ)) (i : Fin n) => X i.rev
  have hreverse : Measurable reverse := Measurable.of_eval fun i => measurable_pi_apply i.rev
  convert (measurableSet_strict_topBlock wall).preimage hreverse using 1
  ext X
  simp only [mem_ofPred_eq, mem_preimage]
  constructor
  · rintro ⟨hw, ho⟩
    refine ⟨fun i u => hw i.rev u, ?_⟩
    intro u i j hij
    exact ho u (Fin.rev_lt_rev.mpr hij)
  · rintro ⟨hw, ho⟩
    refine ⟨fun i u => ?_, ?_⟩
    · simpa only [reverse, Fin.rev_rev] using hw i.rev u
    · intro u i j hij
      simpa only [reverse, Fin.rev_rev] using ho u (Fin.rev_lt_rev.mpr hij)

/-- Bottom-to-top indexing of the suffix for the application of DV Lemma 7.3
(56) on the cells in (63). -/
def suffixRowsEquiv {N : ℕ} (J : Fin N) :
    Fin (N - J.val - 1 + 1) ≃ {i : Fin N // ¬ i.val < J.val} where
  toFun i := ⟨suffixRow J i, by
    have hi := i.isLt
    have hj := J.isLt
    change ¬ N - 1 - i.val < J.val
    omega⟩
  invFun i := ⟨N - 1 - i.val.val, by
    have hi := i.val.isLt
    have hj := i.property
    omega⟩
  left_inv i := by
    apply Fin.ext
    have hi := i.isLt
    unfold suffixRow
    dsimp
    omega
  right_inv i := by
    apply Subtype.ext
    apply Fin.ext
    have hi := i.val.isLt
    unfold suffixRow
    dsimp
    omega

/-- Reversing the suffix labels of `spliceKernel_suffix_law` puts the literal
wall-conditioned bridge product in increasing height order, as required in
the intervalwise application of Dauvergne–Virág Lemma 7.3 (56) in (63). -/
theorem dv_suffix_conditioned_reindex {N : ℕ} {a b : ℝ} (hab : a < b)
    (J : Fin N) (x y : Fin N → ℝ) (wall : C(Icc a b, ℝ)) :
    let W := scaledPathLaw 2 standardWienerPathLaw
    (cond (Measure.pi fun i : {i : Fin N // ¬ i.val < J.val} =>
      (brownianBridgeLaw hab (x i.val) (y i.val) W : Measure C(Icc a b, ℝ)))
      {p | (∀ u i j, i.val < j.val → p j u < p i u) ∧
        ∀ u i, wall u < p i u}).map
      (fun p i => p (suffixRowsEquiv J i)) =
    cond (Measure.pi fun i =>
      (brownianBridgeLaw hab (x (suffixRow J i)) (y (suffixRow J i)) W :
        Measure C(Icc a b, ℝ)))
      {p | (∀ i u, wall u < p i u) ∧ ∀ u, StrictMono (fun i => p i u)} := by
  intro W
  let e := suffixRowsEquiv J
  let f := MeasurableEquiv.piCongrLeft (fun _ : Fin (N - J.val - 1 + 1) =>
    C(Icc a b, ℝ)) e.symm
  let E : Set (Fin (N - J.val - 1 + 1) → C(Icc a b, ℝ)) :=
    {p | (∀ i u, wall u < p i u) ∧ ∀ u, StrictMono (fun i => p i u)}
  have hf (p : {i : Fin N // ¬ i.val < J.val} → C(Icc a b, ℝ))
      (i : Fin (N - J.val - 1 + 1)) : f p i = p (e i) := by
    rw [show f = MeasurableEquiv.piCongrLeft (fun _ => C(Icc a b, ℝ)) e.symm from rfl,
      MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    rfl
  have he (i j : Fin (N - J.val - 1 + 1)) : (e j).val < (e i).val ↔ i < j := by
    change N - 1 - j.val < N - 1 - i.val ↔ i.val < j.val
    have hi := i.isLt
    have hj := j.isLt
    omega
  have hE : MeasurableSet E := measurableSet_cell_avoiding wall
  have hfun : (fun p i => p (e i)) = f := by
    funext p i
    exact (hf p i).symm
  rw [show (fun p i => p (suffixRowsEquiv J i)) = f from hfun]
  change (ProbabilityTheory.cond _ _).map f = ProbabilityTheory.cond _ E
  have hpre : f ⁻¹' E = {p | (∀ u i j, i.val < j.val → p j u < p i u) ∧
      ∀ u i, wall u < p i u} := by
    ext p
    change ((∀ i u, wall u < f p i u) ∧ ∀ u, StrictMono fun i => f p i u) ↔
      (∀ u i j, i.val < j.val → p j u < p i u) ∧ ∀ u i, wall u < p i u
    simp only [hf]
    constructor
    · rintro ⟨hw, ho⟩
      constructor
      · intro u i j hij
        obtain ⟨i, rfl⟩ := e.surjective i
        obtain ⟨j, rfl⟩ := e.surjective j
        exact ho u ((he j i).mp hij)
      · intro u i
        obtain ⟨i, rfl⟩ := e.surjective i
        exact hw i u
    · exact fun ⟨ho, hw⟩ => ⟨fun i u => hw u (e i), fun u _ _ hij => ho u _ _ ((he _ _).mpr hij)⟩
  rw [← hpre, map_cond_preimage _ f f.measurable E hE]
  congr 1
  have hrow (i : {i : Fin N // ¬ i.val < J.val}) : suffixRow J (e.symm i) = i.val :=
    congrArg Subtype.val (e.apply_symm_apply i)
  have hi := Measure.pi_map_piCongrLeft e.symm (fun i =>
    (brownianBridgeLaw hab (x (suffixRow J i)) (y (suffixRow J i)) W :
      Measure C(Icc a b, ℝ)))
  simpa only [hrow] using hi

/-- The physical suffix marginal at a nonsentinel cut, indexed bottom to top.
This Lean derivation uses `spliceKernel_suffix_law` for the intervalwise
application of DV Lemma 7.3 (56) in (63). -/
theorem dv_splice_suffix_reindexed {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (δ : ℝ) (hδ : 0 < δ) (hk : 0 < k) (r : Fin ℓ)
    (h : {h // h ∈ DVBridgeSpliceEvents.legalObservations k ℓ t ht hℓ hk})
    (J : Fin (2 * k)) (hJ : DVBridgeSpliceEvents.spliceCut δ hk r h.val.1 = J.val) :
    let wall : C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ) :=
      h.val.2.comp ⟨fun u => ((AiryBridgeCellGluing.cellHomeomorph t ht ℓ hℓ r).symm u).val,
        continuous_subtypeVal.comp (AiryBridgeCellGluing.cellHomeomorph t ht ℓ hℓ
          r).symm.continuous⟩
    (DVBridgeSpliceKernel.spliceKernel t ht hℓ δ hk h).map
      (fun z i => z r (suffixRow J i)) =
    cond (Measure.pi fun i => (brownianBridgeLaw (meshTime_lt t ht ℓ hℓ r)
      (h.val.1 (suffixRow J i) r.castSucc) (h.val.1 (suffixRow J i) r.succ)
      (scaledPathLaw 2 standardWienerPathLaw)).toMeasure)
      {p | (∀ i u, wall u < p i u) ∧ ∀ u, StrictMono (fun i => p i u)} := by
  intro wall
  have hphysical := DVBridgeSpliceSuffixLaw.spliceKernel_suffix_law t ht hℓ δ hδ hk r h
  simp only [DVBridgeSpliceSuffixLaw.suffixEvent] at hphysical
  generalize DVBridgeSpliceEvents.spliceCut δ hk r h.val.1 = cut at hphysical hJ
  subst cut
  have hmap : Measurable (fun p : {i : Fin (2 * k) // ¬ i.val < J.val} →
      C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ) =>
        fun i => p (suffixRowsEquiv J i)) :=
    Measurable.of_eval fun i => measurable_pi_apply (suffixRowsEquiv J i)
  have hrestrict : Measurable (fun z : (r : Fin ℓ) → Fin (2 * k) →
      C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ) =>
        fun i : {i : Fin (2 * k) // ¬ i.val < J.val} => z r i.val) :=
    Measurable.of_eval fun i => (measurable_pi_apply i.val).comp (measurable_pi_apply r)
  have hreindexed := dv_suffix_conditioned_reindex (meshTime_lt t ht ℓ hℓ r) J
    (fun i => h.val.1 i r.castSucc) (fun i => h.val.1 i r.succ) wall
  -- Apply the reversed coordinate projection after the accepted suffix projection.
  refine Eq.trans ?_ hreindexed
  exact (Measure.map_map hmap hrestrict).symm.trans
    (congrArg (Measure.map (fun p i => p (suffixRowsEquiv J i))) hphysical)

/-- The suffix of the splice law after translating the clock and shifting all
rows by a common chord. This Lean derivation puts the physical marginal in
the form required to apply DV Lemma 7.3 (56) and (61) in each cell of (63). -/
theorem dv_splice_suffix_shifted {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (δ : ℝ) (hδ : 0 < δ) (hk : 0 < k) (r : Fin ℓ)
    (h : {h // h ∈ DVBridgeSpliceEvents.legalObservations k ℓ t ht hℓ hk})
    (J : Fin (2 * k)) (hJ : DVBridgeSpliceEvents.spliceCut δ hk r h.val.1 = J.val)
    (s₀ s₁ : ℝ) :
    let T : ℝ≥0 := ⟨t / ℓ, by positivity⟩
    let hT : (0 : ℝ) < T := by exact div_pos ht (Nat.cast_pos.mpr hℓ)
    let wall : BridgePath T :=
      h.val.2.comp ⟨fun u => ((AiryBridgeCellGluing.cellHomeomorph t ht ℓ hℓ r).symm
        (dvSuffixCellTime t ℓ r u)).val, by
          exact continuous_subtypeVal.comp
            ((AiryBridgeCellGluing.cellHomeomorph t ht ℓ hℓ r).symm.continuous.comp
              (dvSuffixCellTime t ℓ r).continuous)⟩
    (DVBridgeSpliceKernel.spliceKernel t ht hℓ δ hk h).map
      (fun z i => (z r (suffixRow J i)).comp (dvSuffixCellTime t ℓ r) + pinChord T s₀ s₁) =
    cond (dvBridgeProduct hT (fun i => h.val.1 (suffixRow J i) r.castSucc + s₀)
      (fun i => h.val.1 (suffixRow J i) r.succ + s₁) standardWienerPathLaw)
      {p | (∀ i u, (wall + pinChord T s₀ s₁) u < p i u) ∧
        ∀ u, StrictMono (fun i => p i u)} := by
  intro T hT wall
  let x := fun i => h.val.1 (suffixRow J i) r.castSucc
  let y := fun i => h.val.1 (suffixRow J i) r.succ
  let W := scaledPathLaw 2 standardWienerPathLaw
  let R := fun z : (j : Fin ℓ) → Fin (2 * k) →
    C(Icc (meshTime t ℓ j.castSucc) (meshTime t ℓ j.succ), ℝ) =>
      fun i => z r (suffixRow J i)
  let F := fun p : Fin (2 * k - J.val - 1 + 1) →
    C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ) =>
      fun i => ((p i).comp (dvSuffixCellTime t ℓ r) : BridgePath T)
  let H := fun p : Fin (2 * k - J.val - 1 + 1) → BridgePath T =>
    fun i => p i + pinChord T s₀ s₁
  have hR : Measurable R := Measurable.of_eval fun i =>
    (measurable_pi_apply (suffixRow J i)).comp (measurable_pi_apply r)
  have hF : Measurable F := Measurable.of_eval fun i =>
    (ContinuousMap.continuous_precomp _).measurable.comp (measurable_pi_apply i)
  have hH : Measurable H := by fun_prop
  let physicalWall : C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ) :=
    h.val.2.comp ⟨fun u => ((AiryBridgeCellGluing.cellHomeomorph t ht ℓ hℓ r).symm u).val,
      continuous_subtypeVal.comp (AiryBridgeCellGluing.cellHomeomorph t ht ℓ hℓ r).symm.continuous⟩
  have hshift := dv_suffix_conditioned_add_chord T hT x y wall s₀ s₁ W
  have hclock := dv_suffix_conditioned_cell_time t ht hℓ r x y physicalWall
  have hrows := dv_splice_suffix_reindexed t ht hℓ δ hδ hk r h J hJ
  -- Compose first the row projection, then the clock, then the height change.
  change (DVBridgeSpliceKernel.spliceKernel t ht hℓ δ hk h).map (H ∘ F ∘ R) = _
  rw [← Measure.map_map hH (hF.comp hR), ← Measure.map_map hF hR]
  exact (congrArg (fun μ => (μ.map F).map H) hrows).trans
    ((congrArg (Measure.map H) hclock).trans hshift)

/-- The complement of shifted chord clearance pulls back to the strict
cellwise failure in DV (63). A common chord cancels from the gap. -/
theorem dv_splice_suffix_failure_preimage {k ℓ : ℕ} (t : ℝ) (ht : 0 < t)
    (hℓ : 0 < ℓ) (r : Fin ℓ) (δ : ℝ)
    (x : Fin (2 * k) → Fin (ℓ + 1) → ℝ) (J : Fin (2 * k)) (s₀ s₁ : ℝ) :
    let T : ℝ≥0 := ⟨t / ℓ, by positivity⟩
    let i : Fin (2 * k) := ⟨J.val - 1, by have := J.isLt; omega⟩
    (fun z : (j : Fin ℓ) → Fin (2 * k) →
      C(Icc (meshTime t ℓ j.castSucc) (meshTime t ℓ j.succ), ℝ) =>
        fun l => ((z r (suffixRow J l)).comp (dvSuffixCellTime t ℓ r) : BridgePath T) + pinChord T
          s₀ s₁) ⁻¹'
      (dvBridgeClearance δ (x i r.castSucc + s₀) (x i r.succ + s₁))ᶜ =
    {z | ∃ u, DVBridgeSpliceEvents.cellChord t r x i u - z r J u < δ} := by
  intro T i
  have hlast : suffixRow J (Fin.last (2 * k - J.val - 1)) = J := by
    apply Fin.ext
    have := J.isLt
    change 2 * k - 1 - (2 * k - J.val - 1) = J.val
    omega
  have hgap (z : (j : Fin ℓ) → Fin (2 * k) →
      C(Icc (meshTime t ℓ j.castSucc) (meshTime t ℓ j.succ), ℝ))
      (u : Icc (0 : ℝ) (t / ℓ)) :
      (x i r.castSucc + s₀ + u.val / (t / ℓ) * (x i r.succ + s₁ - (x i r.castSucc + s₀))) -
        (((z r J).comp (dvSuffixCellTime t ℓ r) : BridgePath T) + pinChord T s₀ s₁) u =
      DVBridgeSpliceEvents.cellChord t r x i (dvSuffixCellTime t ℓ r u) -
        z r J (dvSuffixCellTime t ℓ r u) := by
    have hc : DVBridgeSpliceEvents.cellChord t r x i (dvSuffixCellTime t ℓ r u) =
        (1 - u.val / (t / ℓ)) * x i r.castSucc + u.val / (t / ℓ) * x i r.succ := by
      simp only [DVBridgeSpliceEvents.cellChord, dvSuffixCellTime, ContinuousMap.coe_mk,
        meshTime_succ_sub_castSucc, add_sub_cancel_left]
    rw [hc]
    change _ - (z r J (dvSuffixCellTime t ℓ r u) +
      (s₀ + u.val / (t / ℓ) * (s₁ - s₀))) = _
    ring
  ext z
  simp only [mem_preimage, mem_compl_iff, dvBridgeClearance, mem_ofPred_eq, hlast,
    not_forall, not_le]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨dvSuffixCellTime t ℓ r u, (hgap z u) ▸ hu⟩
  · rintro ⟨u, hu⟩
    refine ⟨meshCellClock t ℓ r u, ?_⟩
    have hg := hgap z (meshCellClock t ℓ r u)
    rw [(dv_suffix_cell_clocks t ℓ r).2] at hg
    exact hg.symm ▸ hu

/-- The strict failure probability in DV (63) is the complement of the
clearance probability under the time- and height-shifted suffix marginal. -/
theorem dv_splice_suffix_failure_law {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (δ : ℝ) (hδ : 0 < δ) (hk : 0 < k) (r : Fin ℓ)
    (h : {h // h ∈ DVBridgeSpliceEvents.legalObservations k ℓ t ht hℓ hk})
    (J : Fin (2 * k)) (hJ : DVBridgeSpliceEvents.spliceCut δ hk r h.val.1 = J.val)
    (s₀ s₁ : ℝ) :
    let T : ℝ≥0 := ⟨t / ℓ, by positivity⟩
    let hT : (0 : ℝ) < T := by exact div_pos ht (Nat.cast_pos.mpr hℓ)
    let wall : BridgePath T :=
      h.val.2.comp ⟨fun u => ((AiryBridgeCellGluing.cellHomeomorph t ht ℓ hℓ r).symm
        (dvSuffixCellTime t ℓ r u)).val, by
          exact continuous_subtypeVal.comp
            ((AiryBridgeCellGluing.cellHomeomorph t ht ℓ hℓ r).symm.continuous.comp
              (dvSuffixCellTime t ℓ r).continuous)⟩
    let i : Fin (2 * k) := ⟨J.val - 1, by have := J.isLt; omega⟩
    DVBridgeSpliceKernel.spliceKernel t ht hℓ δ hk h
      {z | ∃ u, DVBridgeSpliceEvents.cellChord t r h.val.1 i u - z r J u < δ} =
    cond (dvBridgeProduct hT (fun i => h.val.1 (suffixRow J i) r.castSucc + s₀)
      (fun i => h.val.1 (suffixRow J i) r.succ + s₁) standardWienerPathLaw)
      {p | (∀ i u, (wall + pinChord T s₀ s₁) u < p i u) ∧
        ∀ u, StrictMono (fun i => p i u)}
      (dvBridgeClearance δ (h.val.1 i r.castSucc + s₀) (h.val.1 i r.succ + s₁))ᶜ := by
  intro T hT wall i
  let F := fun z : (j : Fin ℓ) → Fin (2 * k) →
    C(Icc (meshTime t ℓ j.castSucc) (meshTime t ℓ j.succ), ℝ) =>
      fun l => ((z r (suffixRow J l)).comp (dvSuffixCellTime t ℓ r) : BridgePath T) +
        pinChord T s₀ s₁
  let E : Set (Fin (2 * k - J.val - 1 + 1) → BridgePath T) :=
    (dvBridgeClearance δ (h.val.1 i r.castSucc + s₀) (h.val.1 i r.succ + s₁))ᶜ
  have hF : Measurable F := by
    apply Measurable.of_eval
    intro l
    have hf : Measurable fun z :
        (j : Fin ℓ) → Fin (2 * k) → C(Icc (meshTime t ℓ j.castSucc)
          (meshTime t ℓ j.succ), ℝ) =>
          ((z r (suffixRow J l)).comp (dvSuffixCellTime t ℓ r) : BridgePath T) :=
      (ContinuousMap.continuous_precomp (dvSuffixCellTime t ℓ r)).measurable.comp
        ((measurable_pi_apply (suffixRow J l)).comp (measurable_pi_apply r))
    exact hf.add measurable_const
  have hE : MeasurableSet E := measurableSet_dvBridgeClearance.compl
  have hpre : F ⁻¹' E =
      {z | ∃ u, DVBridgeSpliceEvents.cellChord t r h.val.1 i u - z r J u < δ} :=
    dv_splice_suffix_failure_preimage t ht hℓ r δ h.val.1 J s₀ s₁
  -- Evaluate the transported law on the measurable complement of clearance.
  rw [← hpre, ← Measure.map_apply hF hE]
  exact congrArg (fun μ : Measure (Fin (2 * k - J.val - 1 + 1) → BridgePath T) => μ E)
    (dv_splice_suffix_shifted t ht hℓ δ hδ hk r h J hJ s₀ s₁)

/-- A bridge path on the physical interval of one cell in DV (62). -/
abbrev DVPhysicalPath (t : ℝ) (ℓ : ℕ) (r : Fin ℓ) :=
  C(Icc (meshTime t ℓ r.castSucc) (meshTime t ℓ r.succ), ℝ)

/-- Arrays of bridge paths indexed by cell and row in DV (63)–(64). -/
abbrev DVPhysicalCells (k ℓ : ℕ) (t : ℝ) :=
  (r : Fin ℓ) → Fin (2 * k) → DVPhysicalPath t ℓ r

/-- The conditioned physical cell marginal in the construction preceding
DV (64) is supplied by `spliceKernel_cell_marginal`. -/
theorem dv_splice_cell_law {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (δ : ℝ) (hδ : 0 < δ) (hk : 0 < k)
    (h : {h // h ∈ legalObservations k ℓ t ht hℓ hk}) (r : Fin ℓ) :
    (DVBridgeSpliceKernel.spliceKernel t ht hℓ δ hk h).map (Function.eval r) =
    cond (DVAiryActualGridGibbs.gridCellFreeKernel t ht hℓ r h.val)
      (spliceCellSection t ht hℓ δ hk r h.val) :=
  spliceKernel_cell_marginal t ht hℓ δ hδ hk h r

/-- Every retained row has the corresponding wall-free component-coordinate
law, using the full-prefix product identity in the construction before DV (64). -/
theorem dv_splice_retained_elapsed_law {k ℓ : ℕ} (t : ℝ) (ht : 0 < t) (hℓ : 0 < ℓ)
    (δ : ℝ) (hδ : 0 < δ) (hk : 0 < k) (r : Fin ℓ)
    (h : {h // h ∈ legalObservations k ℓ t ht hℓ hk})
    (i : {i : Fin (2 * k) // i.val < spliceCut δ hk r h.val.1}) :
    let T : ℝ≥0 := ⟨t / ℓ, by positivity⟩
    let hT : (0 : ℝ) < T := div_pos ht (Nat.cast_pos.mpr hℓ)
    let g := adjacency δ h.val.1
    let x : LegalFiber δ g := ⟨h.val.1, rfl, h.property.1⟩
    let j := prefixIndexEquiv δ hδ hk r h.val.1 h.property.1 i
    let pins := componentEndpointPair g j.1.val.val x
    (DVBridgeSpliceKernel.spliceKernel t ht hℓ δ hk h).map
      (fun z : DVPhysicalCells k ℓ t => (z r i.val).comp (dvSuffixCellTime t ℓ r)) =
    (varianceTwoBridgeLaw T hT pins.1 pins.2).map (fun z => z j.2) := by
  classical
  intro T hT g x j pins
  let C := DVPhysicalPath t ℓ r
  let P := {i : Fin (2 * k) // i.val < spliceCut δ hk r h.val.1}
  let V := {v : ComponentLabel (adjacency δ h.val.1) //
    v.val.2 = r ∧ v.val.1.val < spliceCut δ hk r h.val.1}
  let _ : Fintype V := Fintype.ofFinite V
  let e := prefixIndexEquiv δ hδ hk r h.val.1 h.property.1
  let R : ((v : V) → Fin (componentRows g v.val.val).card → C) → P → C :=
    fun z p => z (e p).1 (e p).2
  let H : C → BridgePath T := fun p => p.comp (dvSuffixCellTime t ℓ r)
  let B (v : V) := varianceTwoBridgeLaw T hT
    (componentEndpointPair g v.val.val x).1 (componentEndpointPair g v.val.val x).2
  let F (v : V) : (Fin (componentRows g v.val.val).card → BridgePath T) →
      (Fin (componentRows g v.val.val).card → C) :=
    fun z p => (z p).comp (meshCellClock t ℓ r)
  let M (v : V) := (B v).map (F v)
  have hR : Measurable R := Measurable.of_eval fun p =>
    (measurable_pi_apply (e p).2).comp (measurable_pi_apply (e p).1)
  have hH : Measurable H := (ContinuousMap.continuous_precomp _).measurable
  have hF (v : V) : Measurable (F v) := Measurable.of_eval fun p =>
    (ContinuousMap.continuous_precomp _).measurable.comp (measurable_pi_apply p)
  have (v : V) : IsProbabilityMeasure (B v) := varianceTwoBridgeLaw_isProbability T hT _ _
  have (v : V) : IsProbabilityMeasure (M v) := Measure.isProbabilityMeasure_map_iff (hF
    v).aemeasurable |>.mpr inferInstance
  have hM (v : V) : M v = cond (Measure.pi fun p =>
      (brownianBridgeLaw (meshTime_lt t ht ℓ hℓ r)
        (h.val.1 (componentRowEnumeration g v.val.val p) r.castSucc)
        (h.val.1 (componentRowEnumeration g v.val.val p) r.succ)
        (scaledPathLaw 2 standardWienerPathLaw)).toMeasure)
      {z | ∀ u, StrictMono (fun p => z p u)} :=
    map_componentLaw_physical_cell t ht hℓ g x v.val r v.property.1
  -- Read a single retained rank from the full product of conditioned components.
  have hprefix := conditioned_cell_prefix_law t ht hℓ δ hk r h.val h.property
  have hproduct := conditioned_component_prefix_law t ht hℓ δ hδ hk r h.val h.property
  have hprefix' := hprefix.trans hproduct.symm
  let K := DVBridgeSpliceKernel.spliceKernel t ht hℓ δ hk h
  let A := cond (DVAiryActualGridGibbs.gridCellFreeKernel t ht hℓ r h.val)
      (spliceCellSection t ht hℓ δ hk r h.val)
  have hprod : A.map (fun z (p : P) => z p.val) = (Measure.pi M).map R := by
    exact hprefix'.trans (congrArg (fun m => (Measure.pi m).map R) (funext hM)).symm
  have hCell : K.map (Function.eval r) = A := dv_splice_cell_law t ht hℓ δ hδ hk h r
  have hrestrict : Measurable (fun z : Fin (2 * k) → C => fun p : P => z p.val) :=
    Measurable.of_eval fun p => measurable_pi_apply p.val
  have hread : Measurable (fun z : P → C => H (z i)) := hH.comp (measurable_pi_apply i)
  have hread' : Measurable (fun z : Fin (2 * k) → C => H (z i.val)) :=
    hH.comp (measurable_pi_apply i.val)
  let E : (Fin (componentRows g j.1.val.val).card → C) → BridgePath T :=
    fun z => H (z j.2)
  have hE : Measurable E := hH.comp (measurable_pi_apply j.2)
  change K.map (fun z => H (z r i.val)) = _
  calc
    _ = A.map (fun z => H (z i.val)) := by
      rw [← hCell, Measure.map_map hread' (measurable_pi_apply r)]
      rfl
    _ = ((Measure.pi M).map R).map (fun z => H (z i)) := by
      rw [← hprod, Measure.map_map hread hrestrict]
      rfl
    _ = (M j.1).map E := by
      rw [Measure.map_map hread hR, ← (measurePreserving_eval (μ := M) j.1).map_eq,
        Measure.map_map hE (measurable_pi_apply j.1)]
      rfl
    _ = _ := by
      change ((B j.1).map (F j.1)).map E = _
      rw [Measure.map_map hE (hF j.1)]
      apply congrArg (fun f => (B j.1).map f)
      funext z
      ext u
      change z j.2 (meshCellClock t ℓ r (dvSuffixCellTime t ℓ r u)) = z j.2 u
      exact congrArg (z j.2) ((dv_suffix_cell_clocks t ℓ r).1 u)

end
end PathLaws.LastPassage
