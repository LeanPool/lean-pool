/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianEntranceBlockGibbs
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianMelonEntranceLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.OrderedPathCouplingAux

/-! # Brownian melon compact window block law -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws

open Polymer.OCY DL

/-- The reversed Brownian melon window has the entrance block Gibbs law,
by `brownianMelonLaw_reversed_entranceWindow` and
`brownianChamberEntrance_block_gibbs`. -/
theorem brownianMelon_reversed_block_gibbs (N : ℕ) (I : Finset (Fin (N + 1)))
    {T a b s : ℝ≥0} (hab : a < b) (hbt : b ≤ T) (hs : 0 < s) :
    let Q := (brownianMelonLaw (N + 1) : Measure (Fin (N + 1) → NonnegativePath)).map
      (fun w => brownianChamberEntranceGlobalRestrict s T hs
        (brownianChamberEntrancePositiveRestrict (fun i => w (Fin.rev i))))
    let O := chamberBlockObserve I T a b
    let U := chamberBlockSegment I hbt
    let F := fun o : InteriorBlockObservation I T a b => Measure.pi fun i =>
      (brownianBridgeLaw (show (a : ℝ) < b from hab) (interiorBlockEndpoints hab hbt o i).1
        (interiorBlockEndpoints hab hbt o i).2 standardWienerPathLaw :
          Measure (InteriorBlockWindow a b))
    let E := fun o => {z | chamberBlockInteriorOrder hbt o z}
    ∃ K : Kernel (InteriorBlockObservation I T a b) ({i // i ∈ I} → InteriorBlockWindow a b),
      IsMarkovKernel K ∧
      (∀ᵐ o ∂Q.map O, 0 < F o (E o) ∧
        K o = (F o (E o))⁻¹ • (F o).restrict (E o)) ∧
      Q.map (fun X => (O X, U X)) = (Q.map O) ⊗ₘ K ∧
      condDistrib U O Q =ᵐ[Q.map O] K := by
  intro Q O U F E
  -- Transfer the observed joint law along the accepted window identity.
  have hQ : Q = brownianChamberEntranceWindow (N + 1) s T :=
    brownianMelonLaw_reversed_entranceWindow (N + 1) s T hs
  obtain ⟨K, hK, hpos, hjoint, _⟩ := brownianChamberEntrance_block_gibbs N I hab hbt hs
  let : IsMarkovKernel K := hK
  have hpos' : ∀ᵐ o ∂Q.map O, 0 < F o (E o) ∧
      K o = (F o (E o))⁻¹ • (F o).restrict (E o) := by
    rw [hQ]
    exact hpos
  have hjoint' : Q.map (fun X => (O X, U X)) = (Q.map O) ⊗ₘ K := by
    rw [hQ]
    exact hjoint
  -- The transferred joint law identifies the actual conditional distribution.
  exact ⟨K, hK, hpos', hjoint',
    condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
      (measurable_chamberBlockObserve I T a b) (measurable_chamberBlockSegment I hbt) hjoint'⟩

/-- Reverse the selected row labels using the finite involution `Fin.revPerm`. -/
def melonBlockReverseRows {N : ℕ} (I : Finset (Fin (N + 1))) : Finset (Fin (N + 1)) :=
  I.image Fin.rev

/-- Membership in the reversed row set is membership of the reversed label,
by involutivity of `Fin.rev`. -/
theorem mem_melonBlockReverseRows {N : ℕ} (I : Finset (Fin (N + 1))) (i : Fin (N + 1)) :
    i ∈ melonBlockReverseRows I ↔ i.rev ∈ I := by
  simp only [melonBlockReverseRows, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, hji⟩
    simpa [← hji] using hj
  · intro hi
    exact ⟨i.rev, hi, Fin.rev_rev i⟩

/-- Reversal gives an equivalence between the selected rows and their reversed
labels, by `Fin.rev_rev`. -/
def melonBlockSelectedReverse {N : ℕ} (I : Finset (Fin (N + 1))) :
    {i // i ∈ I} ≃ {i // i ∈ melonBlockReverseRows I} where
  toFun i := ⟨i.val.rev, (mem_melonBlockReverseRows I i.val.rev).2 (by simp [i.property])⟩
  invFun i := ⟨i.val.rev, (mem_melonBlockReverseRows I i.val).1 i.property⟩
  left_inv i := by ext; simp
  right_inv i := by ext; simp

/-- Reversal also identifies the complementary rows, by `Fin.rev_rev`. -/
def melonBlockComplementReverse {N : ℕ} (I : Finset (Fin (N + 1))) :
    {i // i ∉ I} ≃ {i // i ∉ melonBlockReverseRows I} where
  toFun i := ⟨i.val.rev, by simpa [mem_melonBlockReverseRows] using i.property⟩
  invFun i := ⟨i.val.rev, by simpa [mem_melonBlockReverseRows] using i.property⟩
  left_inv i := by ext; simp
  right_inv i := by ext; simp

/-- Reversal reindexes selected path windows by the measurable coordinate
permutation `MeasurableEquiv.piCongrLeft`. -/
def melonBlockWindowReverse {N : ℕ} (I : Finset (Fin (N + 1))) (a b : ℝ≥0) :
    ({i // i ∈ I} → InteriorBlockWindow a b) ≃ᵐ
      ({i // i ∈ melonBlockReverseRows I} → InteriorBlockWindow a b) :=
  MeasurableEquiv.piCongrLeft (fun _ => InteriorBlockWindow a b) (melonBlockSelectedReverse I)

/-- Reversal reindexes both selected exterior paths and complementary full
paths, using `MeasurableEquiv.piCongrLeft`. -/
def melonBlockObservationReverse {N : ℕ} (I : Finset (Fin (N + 1))) (T a b : ℝ≥0) :
    InteriorBlockObservation I T a b ≃ᵐ
      InteriorBlockObservation (melonBlockReverseRows I) T a b :=
  (MeasurableEquiv.piCongrLeft (fun _ => C(InteriorBlockExterior T a b, ℝ))
    (melonBlockSelectedReverse I)).prodCongr
  (MeasurableEquiv.piCongrLeft (fun _ => InteriorBlockWindow 0 T)
    (melonBlockComplementReverse I))

/-- Independent path laws are carried to the precomposed product by row
reversal, by `Measure.pi_map_piCongrLeft`. -/
theorem melonBlockWindowReverse_pi {N : ℕ} (I : Finset (Fin (N + 1))) (a b : ℝ≥0)
    (μ : {i // i ∈ I} → Measure (InteriorBlockWindow a b)) [∀ i, SigmaFinite (μ i)] :
    (Measure.pi μ).map (melonBlockWindowReverse I a b) =
      Measure.pi (fun i => μ ((melonBlockSelectedReverse I).symm i)) := by
  -- Apply the finite product measure reindexing in the inverse direction.
  let e := melonBlockSelectedReverse I
  have h := Measure.pi_map_piCongrLeft e (fun i => μ (e.symm i))
  simpa [melonBlockWindowReverse, e] using h

/-- The interval paths formed from the observation are strictly decreasing
in the original melon labels, using `interiorBlockWindowPaths`. -/
def melonBlockInteriorOrder {N : ℕ} {I : Finset (Fin (N + 1))} {T a b : ℝ≥0}
    (hbt : b ≤ T) (o : InteriorBlockObservation I T a b)
    (z : {i // i ∈ I} → InteriorBlockWindow a b) : Prop :=
  ∀ u, StrictAnti (fun i => interiorBlockWindowPaths hbt o z i u)

/-- Reversing observation and window coordinates reverses the full glued row,
by `interiorBlockWindowPaths`. -/
theorem melonBlockWindowPaths_reverse {N : ℕ} (I : Finset (Fin (N + 1)))
    {T a b : ℝ≥0} (hbt : b ≤ T) (o : InteriorBlockObservation I T a b)
    (z : {i // i ∈ I} → InteriorBlockWindow a b) (i : Fin (N + 1)) :
    interiorBlockWindowPaths hbt (melonBlockObservationReverse I T a b o)
      (melonBlockWindowReverse I a b z) i = interiorBlockWindowPaths hbt o z i.rev := by
  classical
  -- Both the selected and complementary branches use the reversed label.
  by_cases hi : i.rev ∈ I
  · have hi' : i ∈ melonBlockReverseRows I := (mem_melonBlockReverseRows I i).2 hi
    simp [interiorBlockWindowPaths, hi, hi', melonBlockWindowReverse,
      MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
      melonBlockSelectedReverse]
  · have hi' : i ∉ melonBlockReverseRows I := fun h => hi ((mem_melonBlockReverseRows I i).1 h)
    simp only [interiorBlockWindowPaths, dite_eq_right hi, dite_eq_right hi']
    ext u
    change (MeasurableEquiv.piCongrLeft (fun _ => InteriorBlockWindow 0 T)
      (melonBlockComplementReverse I) o.2 ⟨i, hi'⟩) _ = _
    have he : (⟨i, hi'⟩ : {i // i ∉ melonBlockReverseRows I}) =
        melonBlockComplementReverse I ⟨i.rev, hi⟩ := by ext; simp [melonBlockComplementReverse]
    rw [he, MeasurableEquiv.piCongrLeft_apply_apply]
    rfl

/-- Decreasing full-row order in the melon is increasing order after row
reversal, using `melonBlockWindowPaths_reverse` and `Fin.rev_lt_rev`. -/
theorem melonBlockInteriorOrder_reverse {N : ℕ} (I : Finset (Fin (N + 1)))
    {T a b : ℝ≥0} (hbt : b ≤ T) (o : InteriorBlockObservation I T a b)
    (z : {i // i ∈ I} → InteriorBlockWindow a b) :
    melonBlockInteriorOrder hbt o z ↔
      chamberBlockInteriorOrder hbt (melonBlockObservationReverse I T a b o)
        (melonBlockWindowReverse I a b z) := by
  -- Strict reversal swaps the two labels in each comparison.
  simp only [melonBlockInteriorOrder, chamberBlockInteriorOrder, StrictAnti, StrictMono]
  simp_rw [melonBlockWindowPaths_reverse]
  constructor
  · intro h u i j hij
    exact h u (Fin.rev_lt_rev.mpr hij)
  · intro h u i j hij
    simpa using h u (Fin.rev_lt_rev.mpr hij)

/-- The bridge endpoints are preserved when selected observations are
reindexed, by `interiorBlockEndpoints` and `melonBlockSelectedReverse`. -/
theorem melonBlockEndpoints_reverse {N : ℕ} (I : Finset (Fin (N + 1)))
    {T a b : ℝ≥0} (hab : a < b) (hbt : b ≤ T)
    (o : InteriorBlockObservation I T a b) (i : {i // i ∈ I}) :
    interiorBlockEndpoints hab hbt (melonBlockObservationReverse I T a b o)
      (melonBlockSelectedReverse I i) = interiorBlockEndpoints hab hbt o i := by
  -- Both endpoint evaluations use the same selected exterior path.
  have h : (melonBlockObservationReverse I T a b o).1 (melonBlockSelectedReverse I i) = o.1 i := by
    change MeasurableEquiv.piCongrLeft (fun _ => C(InteriorBlockExterior T a b, ℝ))
      (melonBlockSelectedReverse I) o.1 (melonBlockSelectedReverse I i) = o.1 i
    exact MeasurableEquiv.piCongrLeft_apply_apply _ _ _
  simp only [interiorBlockEndpoints, h]

/-- Independent endpoint bridge products are transported by the same selected
row reversal as the observations, by `melonBlockWindowReverse_pi`. -/
theorem melonBlockEndpointBridges_reverse {N : ℕ} (I : Finset (Fin (N + 1)))
    {T a b : ℝ≥0} (hab : a < b) (hbt : b ≤ T)
    (o : InteriorBlockObservation I T a b) :
    (Measure.pi (fun i => (brownianBridgeLaw (show (a : ℝ) < b from hab)
      (interiorBlockEndpoints hab hbt o i).1 (interiorBlockEndpoints hab hbt o i).2
      standardWienerPathLaw : Measure (InteriorBlockWindow a b)))).map
        (melonBlockWindowReverse I a b) =
    Measure.pi (fun i => (brownianBridgeLaw (show (a : ℝ) < b from hab)
      (interiorBlockEndpoints hab hbt (melonBlockObservationReverse I T a b o) i).1
      (interiorBlockEndpoints hab hbt (melonBlockObservationReverse I T a b o) i).2
      standardWienerPathLaw : Measure (InteriorBlockWindow a b))) := by
  -- Reindex the product and identify each pair of observed endpoints.
  rw [melonBlockWindowReverse_pi]
  congr 1
  funext i
  have h := melonBlockEndpoints_reverse I hab hbt o ((melonBlockSelectedReverse I).symm i)
  simpa using congrArg (fun p : ℝ × ℝ =>
    (brownianBridgeLaw (show (a : ℝ) < b from hab) p.1 p.2 standardWienerPathLaw :
      Measure (InteriorBlockWindow a b))) h.symm

/-- Observing a row-reversed compact path is the same as reversing both
parts of the observation, by `chamberBlockObserve`. -/
theorem melonBlockObserve_reverse {N : ℕ} (I : Finset (Fin (N + 1))) (T a b : ℝ≥0)
    (X : Fin (N + 1) → InteriorBlockWindow 0 T) :
    chamberBlockObserve (melonBlockReverseRows I) T a b (fun i => X i.rev) =
      melonBlockObservationReverse I T a b (chamberBlockObserve I T a b X) := by
  -- Check each selected exterior and each complementary coordinate.
  apply Prod.ext
  · funext i
    let j := (melonBlockSelectedReverse I).symm i
    have he : melonBlockSelectedReverse I j = i := (melonBlockSelectedReverse I).apply_symm_apply i
    rw [← he]
    change _ = MeasurableEquiv.piCongrLeft (fun _ => C(InteriorBlockExterior T a b, ℝ))
      (melonBlockSelectedReverse I) _ (melonBlockSelectedReverse I j)
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    simp [chamberBlockObserve, melonBlockSelectedReverse]
  · funext i
    let j := (melonBlockComplementReverse I).symm i
    have he : melonBlockComplementReverse I j = i := (melonBlockComplementReverse
      I).apply_symm_apply i
    rw [← he]
    change _ = MeasurableEquiv.piCongrLeft (fun _ => InteriorBlockWindow 0 T)
      (melonBlockComplementReverse I) _ (melonBlockComplementReverse I j)
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    simp [chamberBlockObserve, melonBlockComplementReverse]

/-- Restricting selected segments commutes with row reversal, by
`chamberBlockSegment`. -/
theorem melonBlockSegment_reverse {N : ℕ} (I : Finset (Fin (N + 1)))
    {T a b : ℝ≥0} (hbt : b ≤ T) (X : Fin (N + 1) → InteriorBlockWindow 0 T) :
    chamberBlockSegment (melonBlockReverseRows I) hbt (fun i => X i.rev) =
      melonBlockWindowReverse I a b (chamberBlockSegment I hbt X) := by
  -- The same restricted path occurs at each pair of reversed labels.
  funext i
  let j := (melonBlockSelectedReverse I).symm i
  have he : melonBlockSelectedReverse I j = i := (melonBlockSelectedReverse I).apply_symm_apply i
  rw [← he]
  change _ = MeasurableEquiv.piCongrLeft (fun _ => InteriorBlockWindow a b)
    (melonBlockSelectedReverse I) _ (melonBlockSelectedReverse I j)
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  simp [chamberBlockSegment, melonBlockSelectedReverse]

/-- Descending glued order is measurable, by
`measurableSet_chamberBlockInteriorOrder` and `melonBlockInteriorOrder_reverse`. -/
theorem measurableSet_melonBlockInteriorOrder {N : ℕ} (I : Finset (Fin (N + 1)))
    {T a b : ℝ≥0} (hbt : b ≤ T) :
    MeasurableSet {p : InteriorBlockObservation I T a b ×
      ({i // i ∈ I} → InteriorBlockWindow a b) | melonBlockInteriorOrder hbt p.1 p.2} := by
  -- Pull back the increasing-order event through both coordinate permutations.
  have he : {p : InteriorBlockObservation I T a b ×
      ({i // i ∈ I} → InteriorBlockWindow a b) | melonBlockInteriorOrder hbt p.1 p.2} =
      (fun p => (melonBlockObservationReverse I T a b p.1,
        melonBlockWindowReverse I a b p.2)) ⁻¹'
        {p | chamberBlockInteriorOrder hbt p.1 p.2} := by
    ext p
    exact melonBlockInteriorOrder_reverse I hbt p.1 p.2
  rw [he]
  exact (measurableSet_chamberBlockInteriorOrder (melonBlockReverseRows I) hbt).preimage
    ((melonBlockObservationReverse I T a b).measurable.comp measurable_fst |>.prodMk
      ((melonBlockWindowReverse I a b).measurable.comp measurable_snd))

/-- Row reversal transports the independent endpoint bridge product restricted
to descending order, by `melonBlockEndpointBridges_reverse` and
`melonBlockInteriorOrder_reverse`. -/
theorem melonBlockRestrictedBridges_reverse {N : ℕ} (I : Finset (Fin (N + 1)))
    {T a b : ℝ≥0} (hab : a < b) (hbt : b ≤ T)
    (o : InteriorBlockObservation I T a b) :
    ((Measure.pi (fun i => (brownianBridgeLaw (show (a : ℝ) < b from hab)
      (interiorBlockEndpoints hab hbt o i).1 (interiorBlockEndpoints hab hbt o i).2
      standardWienerPathLaw : Measure (InteriorBlockWindow a b)))).restrict
        {z | melonBlockInteriorOrder hbt o z}).map (melonBlockWindowReverse I a b) =
    (Measure.pi (fun i => (brownianBridgeLaw (show (a : ℝ) < b from hab)
      (interiorBlockEndpoints hab hbt (melonBlockObservationReverse I T a b o) i).1
      (interiorBlockEndpoints hab hbt (melonBlockObservationReverse I T a b o) i).2
      standardWienerPathLaw : Measure (InteriorBlockWindow a b)))).restrict
        {z | chamberBlockInteriorOrder hbt (melonBlockObservationReverse I T a b o) z} := by
  -- The descending event is the inverse image of the ascending event.
  have he : (melonBlockWindowReverse I a b) ⁻¹'
      {z | chamberBlockInteriorOrder hbt (melonBlockObservationReverse I T a b o) z} =
      {z | melonBlockInteriorOrder hbt o z} := by
    ext z
    exact (melonBlockInteriorOrder_reverse I hbt o z).symm
  rw [← he, ← MeasurableEquiv.restrict_map, melonBlockEndpointBridges_reverse]

private theorem compProd_reverse_equivs {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (e : A ≃ᵐ B) (f : C ≃ᵐ D) (μ : Measure B) [IsProbabilityMeasure μ]
    (κ : Kernel B D) [IsMarkovKernel κ] :
    ((μ ⊗ₘ κ).map (fun p => (e.symm p.1, f.symm p.2))) =
      (μ.map e.symm) ⊗ₘ ((κ.comap e e.measurable).map f.symm) := by
  let L := (κ.comap e e.measurable).map f.symm
  let : IsMarkovKernel L := Kernel.IsMarkovKernel.map _ f.symm.measurable
  -- Mapping and then undoing the exterior equivalence gives the same fiber.
  have hκ : κ.map f.symm = L.comap e.symm e.symm.measurable := by
    ext x s hs
    rw [Kernel.comap_apply, show L = (κ.comap e e.measurable).map f.symm from rfl,
      Kernel.map_apply _ f.symm.measurable, Kernel.map_apply _ f.symm.measurable,
      Kernel.comap_apply, e.apply_symm_apply]
  -- Transport the composition product with the accepted kernel identity.
  exact map_compProd_of_map_kernel_eq μ κ L e.symm.measurable f.symm.measurable hκ

/-- Reversal preserves the probability that the endpoint bridge product is
ordered, by `melonBlockEndpointBridges_reverse` and
`melonBlockInteriorOrder_reverse`. -/
theorem melonBlockOrderMass_reverse {N : ℕ} (I : Finset (Fin (N + 1)))
    {T a b : ℝ≥0} (hab : a < b) (hbt : b ≤ T)
    (o : InteriorBlockObservation I T a b) :
    (Measure.pi (fun i => (brownianBridgeLaw (show (a : ℝ) < b from hab)
      (interiorBlockEndpoints hab hbt o i).1 (interiorBlockEndpoints hab hbt o i).2
      standardWienerPathLaw : Measure (InteriorBlockWindow a b))))
        {z | melonBlockInteriorOrder hbt o z} =
    (Measure.pi (fun i => (brownianBridgeLaw (show (a : ℝ) < b from hab)
      (interiorBlockEndpoints hab hbt (melonBlockObservationReverse I T a b o) i).1
      (interiorBlockEndpoints hab hbt (melonBlockObservationReverse I T a b o) i).2
      standardWienerPathLaw : Measure (InteriorBlockWindow a b))))
        {z | chamberBlockInteriorOrder hbt (melonBlockObservationReverse I T a b o) z} := by
  -- Evaluate the transported restricted measure on the whole window space.
  have h := congrArg (fun μ : Measure ({i // i ∈ melonBlockReverseRows I} →
    InteriorBlockWindow a b) => μ Set.univ) (melonBlockRestrictedBridges_reverse I hab hbt o)
  rw [Measure.map_apply (melonBlockWindowReverse I a b).measurable MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Set.univ_inter] at h
  exact h

/-- On the positive relative-time window of the actual Brownian melon, the
selected descending rows are independent endpoint bridges conditioned on
strict order against all complementary rows. This transports
`brownianMelon_reversed_block_gibbs` through the row permutations, using
`brownianMelonLaw_reversed_entranceWindow` for the relative-clock law. -/
theorem brownianMelon_block_gibbs (N : ℕ) (I : Finset (Fin (N + 1)))
    {T a b s : ℝ≥0} (hab : a < b) (hbt : b ≤ T) (hs : 0 < s) :
    let Q := (brownianMelonLaw (N + 1) : Measure (Fin (N + 1) → NonnegativePath)).map
      (fun w => brownianChamberEntranceGlobalRestrict s T hs
        (brownianChamberEntrancePositiveRestrict w))
    let O := chamberBlockObserve I T a b
    let U := chamberBlockSegment I hbt
    let F := fun o : InteriorBlockObservation I T a b => Measure.pi fun i =>
      (brownianBridgeLaw (show (a : ℝ) < b from hab) (interiorBlockEndpoints hab hbt o i).1
        (interiorBlockEndpoints hab hbt o i).2 standardWienerPathLaw :
          Measure (InteriorBlockWindow a b))
    let E := fun o => {z | melonBlockInteriorOrder hbt o z}
    ∃ K : Kernel (InteriorBlockObservation I T a b) ({i // i ∈ I} → InteriorBlockWindow a b),
      IsMarkovKernel K ∧
      (∀ᵐ o ∂Q.map O, 0 < F o (E o) ∧
        K o = (F o (E o))⁻¹ • (F o).restrict (E o)) ∧
      Q.map (fun X => (O X, U X)) = (Q.map O) ⊗ₘ K ∧
      condDistrib U O Q =ᵐ[Q.map O] K := by
  classical
  intro Q O U F E
  let J := melonBlockReverseRows I
  let e := melonBlockObservationReverse I T a b
  let f := melonBlockWindowReverse I a b
  let R : (Fin (N + 1) → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) →
      (Fin (N + 1) → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) := fun X i => X i.rev
  let Qa := (brownianMelonLaw (N + 1) : Measure (Fin (N + 1) → NonnegativePath)).map
      (fun w => brownianChamberEntranceGlobalRestrict s T hs
        (brownianChamberEntrancePositiveRestrict (fun i => w i.rev)))
  let Oa := chamberBlockObserve J T a b
  let Ua := chamberBlockSegment (a := a) J hbt
  let Fa := fun o : InteriorBlockObservation J T a b => Measure.pi fun i =>
      (brownianBridgeLaw (show (a : ℝ) < b from hab) (interiorBlockEndpoints hab hbt o i).1
        (interiorBlockEndpoints hab hbt o i).2 standardWienerPathLaw :
          Measure (InteriorBlockWindow a b))
  let Ea := fun o : InteriorBlockObservation J T a b => {z | chamberBlockInteriorOrder hbt o z}
  have hR : Measurable R := Measurable.of_eval fun i => measurable_pi_apply i.rev
  have hD : Measurable (fun w : Fin (N + 1) → NonnegativePath =>
      brownianChamberEntranceGlobalRestrict s T hs (brownianChamberEntrancePositiveRestrict w)) :=
    (measurable_brownianChamberEntranceGlobalRestrict s T hs).comp
      (measurable_brownianChamberEntrancePositiveRestrict (N + 1))
  -- Row reversal commutes with restricting and translating the positive-time window.
  have hQR : Q.map R = Qa := by
    dsimp [Q, Qa]
    rw [Measure.map_map hR hD]
    rfl
  have hQ : Qa.map R = Q := by
    rw [← hQR, Measure.map_map hR hR]
    have hid : R ∘ R = id := by funext X i; simp [R]
    rw [hid, Measure.map_id]
  let : IsProbabilityMeasure Qa := by
    rw [show Qa = brownianChamberEntranceWindow (N + 1) s T from
      brownianMelonLaw_reversed_entranceWindow (N + 1) s T hs]
    exact brownianChamberEntranceWindow_isProbabilityMeasure _ _ _ hs
  let : IsProbabilityMeasure Q := by
    rw [← hQ]
    exact (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2 inferInstance
  have hO : Measurable O := measurable_chamberBlockObserve I T a b
  have hU : Measurable U := measurable_chamberBlockSegment I hbt
  have hOa : Measurable Oa := measurable_chamberBlockObserve J T a b
  have hUa : Measurable Ua := measurable_chamberBlockSegment J hbt
  -- Reversing compact paths transports both components of the observation.
  have hObs' (X : Fin (N + 1) → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) :
      O (R X) = e.symm (Oa X) := by
    apply e.injective
    rw [← melonBlockObserve_reverse I T a b (R X)]
    simp [R, Oa, J]
  have hSeg' (X : Fin (N + 1) → C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) :
      U (R X) = f.symm (Ua X) := by
    apply f.injective
    rw [← melonBlockSegment_reverse I hbt (R X)]
    simp [R, Ua, J]
  have hmarg : (Q.map O) = (Qa.map Oa).map e.symm := by
    rw [← hQ, Measure.map_map hO hR, Measure.map_map e.symm.measurable hOa]
    exact congrArg (fun g => Qa.map g) (funext hObs')
  have hjmap : Q.map (fun X => (O X, U X)) =
      (Qa.map (fun X => (Oa X, Ua X))).map (fun p => (e.symm p.1, f.symm p.2)) := by
    rw [← hQ, Measure.map_map (hO.prodMk hU) hR,
      Measure.map_map (show Measurable (fun p => (e.symm p.1, f.symm p.2)) from
        (e.symm.measurable.comp measurable_fst).prodMk (f.symm.measurable.comp measurable_snd))
          (hOa.prodMk hUa)]
    exact congrArg (fun g => Qa.map g) (funext fun X => Prod.ext (hObs' X) (hSeg' X))
  -- Use the common ascending kernel, then permute both observed coordinates.
  obtain ⟨K₀, hK₀, hpos₀, hj₀, _⟩ := brownianMelon_reversed_block_gibbs N J hab hbt hs
  let : IsMarkovKernel K₀ := hK₀
  let K := (K₀.comap e e.measurable).map f.symm
  let : IsMarkovKernel K := Kernel.IsMarkovKernel.map _ f.symm.measurable
  let : IsProbabilityMeasure (Qa.map Oa) :=
    (Measure.isProbabilityMeasure_map_iff hOa.aemeasurable).2 inferInstance
  have hjoint : Q.map (fun X => (O X, U X)) = (Q.map O) ⊗ₘ K := by
    rw [hjmap, hj₀, compProd_reverse_equivs e f (Qa.map Oa) K₀, ← hmarg]
  -- Pull the ascending positive-mass certificate back to descending observations.
  have hpos : ∀ᵐ o ∂Q.map O, 0 < Fa (e o) (Ea (e o)) ∧
      K₀ (e o) = (Fa (e o) (Ea (e o)))⁻¹ • (Fa (e o)).restrict (Ea (e o)) := by
    have hh : ∀ᵐ x ∂(Q.map O).map e, 0 < Fa x (Ea x) ∧
        K₀ x = (Fa x (Ea x))⁻¹ • (Fa x).restrict (Ea x) := by
      rw [hmarg, Measure.map_map e.measurable e.symm.measurable]
      simpa using hpos₀
    exact ae_of_ae_map e.measurable.aemeasurable hh
  refine ⟨K, inferInstance, ?_, hjoint, ?_⟩
  · filter_upwards [hpos] with o ho
    -- Reversal preserves the order mass and maps the restricted bridge product.
    have hmass : F o (E o) = Fa (e o) (Ea (e o)) :=
      melonBlockOrderMass_reverse I hab hbt o
    refine ⟨by rw [hmass]; exact ho.1, ?_⟩
    change ((K₀.comap e e.measurable).map f.symm) o = _
    -- Push the normalized restriction back through the inverse window permutation.
    rw [Kernel.map_apply _ f.symm.measurable, Kernel.comap_apply, ho.2,
      Measure.map_smul _ f.symm.measurable.aemeasurable, ← hmass]
    have hr : ((F o).restrict (E o)).map f = (Fa (e o)).restrict (Ea (e o)) :=
      melonBlockRestrictedBridges_reverse I hab hbt o
    rw [← hr, Measure.map_map f.symm.measurable f.measurable]
    simp
  · exact condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hO hU hjoint

end PathLaws
