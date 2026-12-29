/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import Mathlib.Topology.ContinuousMap.Compact
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryBridgeCellGluing
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHBridgeVectorSplitLaw
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHMeasurableWallConditioning
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AvoidingWalkConditioningLimit

/-! Continuous-floor feasibility, displacement, and residual gluing for Corwin–Hammond Lemma 5.10.
-/

@[expose] public section
open Set
namespace PathLaws.DL

private theorem open_forall_time {U X : Type*} [TopologicalSpace U] [CompactSpace U]
    [TopologicalSpace X] {p : X × U → Prop} (hp : IsOpen {q | p q}) :
    IsOpen {x | ∀ t, p (x,t)} := by
  have hc : IsClosed {x : X | ∃ t : U, ¬ p (x,t)} := by
    have heq : {x : X | ∃ t : U, ¬ p (x,t)} = Prod.fst '' {q : X × U | ¬ p q} := by
      ext x
      simp
    rw [heq]
    exact isClosedMap_fst_of_compactSpace _ hp.isClosed_compl
  convert hc.isOpen_compl using 1
  ext x
  simp

/-- With a continuous floor, the strip-feasible set of actual midpoint heights
in Corwin–Hammond Lemma 5.10 is open and consists of strictly decreasing vectors.
It is stable under nonnegative antitone displacements, which cover the strictly decreasing positive
displacements in Definition 5.11. Compact-time openness uses continuity of the floor. -/
theorem ch_strip_feasible_displacement
    {U : Type*} [TopologicalSpace U] [CompactSpace U] {n : ℕ}
    (β : Fin (n + 1) → C(U, ℝ)) (w h : C(U, ℝ))
    (hh : ∀ t, 0 ≤ h t) {s : U} (hs : h s = 1) (hβ : ∀ i, β i s = 0) :
    let Q := {z : Fin (n+1) → ℝ | ∀ t : U,
      StrictAnti (fun i => β i t + h t * z i) ∧
      ∀ i, w t < β i t + h t * z i}
    IsOpen Q ∧ (∀ z ∈ Q, StrictAnti z) ∧
      ∀ z ∈ Q, ∀ d : Fin (n+1) → ℝ, Antitone d →
        (∀ i, 0 ≤ d i) → z + d ∈ Q := by
  -- Joint continuity of each row value in the vector and time.
  have row (i : Fin (n+1)) : Continuous (fun q : (Fin (n+1) → ℝ) × U =>
      β i q.2 + h q.2 * q.1 i) := by
    fun_prop
  -- Compactness of time preserves openness of each strict comparison.
  have hopen (i j : Fin (n+1)) : IsOpen {z : Fin (n+1) → ℝ |
      ∀ t, β j t + h t * z j < β i t + h t * z i} := by
    apply open_forall_time (p := fun q : (Fin (n+1) → ℝ) × U => β j q.2 + h q.2 * q.1 j < β i q.2 +
      h q.2 * q.1 i)
    exact isOpen_lt (row j) (row i)
  have hwall (i : Fin (n+1)) : IsOpen {z : Fin (n+1) → ℝ |
      ∀ t, w t < β i t + h t * z i} := by
    apply open_forall_time (p := fun q : (Fin (n+1) → ℝ) × U => w q.2 < β i q.2 + h q.2 * q.1 i)
    exact isOpen_lt (w.continuous.comp continuous_snd) (row i)
  constructor
  · -- There are only finitely many row pairs and rows.
    have heq : {z : Fin (n+1) → ℝ | ∀ t : U,
        StrictAnti (fun i => β i t + h t * z i) ∧
        ∀ i, w t < β i t + h t * z i} =
        (⋂ i, ⋂ j, ⋂ (_ : i < j), {z | ∀ t, β j t + h t * z j < β i t + h t * z i}) ∩
        (⋂ i, {z | ∀ t, w t < β i t + h t * z i}) := by
      ext z
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, StrictAnti]
      constructor
      · intro hz
        exact ⟨fun i j hij t => (hz t).1 hij, fun i t => (hz t).2 i⟩
      · rintro ⟨ha, hb⟩ t
        exact ⟨fun i j hij => ha i j hij t, fun i => hb i t⟩
    rw [heq]
    exact (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => hopen i j).inter
      (isOpen_iInter_of_finite hwall)
  constructor
  · -- At the sampled time the fixed bridge pieces vanish and the weight is one.
    intro z hz i j hij
    simpa [hs, hβ] using (hz s).1 hij
  · -- Multiplying an antitone nonnegative displacement preserves both inequalities.
    intro z hz d hd hd0 t
    constructor
    · intro i j hij
      have hmul : h t * d j ≤ h t * d i := mul_le_mul_of_nonneg_left (hd hij.le) (hh t)
      have hstrict := (hz t).1 hij
      simp only [Pi.add_apply, mul_add]
      linarith
    · intro i
      have hmul : 0 ≤ h t * d i := mul_nonneg (hh t) (hd0 i)
      have hstrict := (hz t).2 i
      simp only [Pi.add_apply, mul_add]
      linarith


/-- With a continuous floor in Corwin–Hammond Lemma 5.10, compactness makes the
joint graph on residual-row values and trial midpoint heights open. -/
theorem ch_strip_graph_open
    {U : Type*} [TopologicalSpace U] [CompactSpace U] {n : ℕ}
    (w h a b : C(U, ℝ)) (x y : Fin (n + 1) → ℝ) :
    IsOpen {q : (Fin (n+1) → C(U, ℝ)) × (Fin (n+1) → ℝ) |
      ∀ t, StrictAnti (fun i => q.1 i t + a t * x i + b t * y i + h t * q.2 i) ∧
        ∀ i, w t < q.1 i t + a t * x i + b t * y i + h t * q.2 i} := by
  have row (i : Fin (n+1)) : Continuous (fun q :
      ((Fin (n+1) → C(U, ℝ)) × (Fin (n+1) → ℝ)) × U =>
      q.1.1 i q.2 + a q.2 * x i + b q.2 * y i + h q.2 * q.1.2 i) := by
    fun_prop
  have hopen (i j : Fin (n+1)) : IsOpen {q :
      (Fin (n+1) → C(U, ℝ)) × (Fin (n+1) → ℝ) |
      ∀ t, q.1 j t + a t * x j + b t * y j + h t * q.2 j <
        q.1 i t + a t * x i + b t * y i + h t * q.2 i} := by
    apply open_forall_time (p := fun q :
        ((Fin (n+1) → C(U, ℝ)) × (Fin (n+1) → ℝ)) × U =>
        q.1.1 j q.2 + a q.2 * x j + b q.2 * y j + h q.2 * q.1.2 j <
        q.1.1 i q.2 + a q.2 * x i + b q.2 * y i + h q.2 * q.1.2 i)
    exact isOpen_lt (row j) (row i)
  have hwall (i : Fin (n+1)) : IsOpen {q :
      (Fin (n+1) → C(U, ℝ)) × (Fin (n+1) → ℝ) |
      ∀ t, w t < q.1 i t + a t * x i + b t * y i + h t * q.2 i} := by
    apply open_forall_time (p := fun q :
        ((Fin (n+1) → C(U, ℝ)) × (Fin (n+1) → ℝ)) × U =>
        w q.2 < q.1.1 i q.2 + a q.2 * x i + b q.2 * y i + h q.2 * q.1.2 i)
    exact isOpen_lt (w.continuous.comp continuous_snd) (row i)
  have heq : {q : (Fin (n+1) → C(U, ℝ)) × (Fin (n+1) → ℝ) |
      ∀ t, StrictAnti (fun i => q.1 i t + a t * x i + b t * y i + h t * q.2 i) ∧
        ∀ i, w t < q.1 i t + a t * x i + b t * y i + h t * q.2 i} =
      (⋂ i, ⋂ j, ⋂ (_ : i < j), {q | ∀ t,
        q.1 j t + a t * x j + b t * y j + h t * q.2 j <
        q.1 i t + a t * x i + b t * y i + h t * q.2 i}) ∩
      (⋂ i, {q | ∀ t, w t < q.1 i t + a t * x i + b t * y i + h t * q.2 i}) := by
    ext q
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, StrictAnti]
    constructor
    · intro hq
      exact ⟨fun i j hij t => (hq t).1 hij, fun i t => (hq t).2 i⟩
    · rintro ⟨ha, hb⟩ t
      exact ⟨fun i j hij => ha i j hij t, fun i => hb i t⟩
  rw [heq]
  exact (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => hopen i j).inter (isOpen_iInter_of_finite hwall)

/-- With a continuous floor in Corwin–Hammond Lemma 5.10, the strict feasible graph
is Borel measurable jointly in residual-row values and the trial midpoint. -/
theorem ch_strip_graph_measurable
    {U : Type*} [TopologicalSpace U] [CompactSpace U] [T2Space U]
    [SecondCountableTopology U] {n : ℕ}
    (w h a b : C(U, ℝ)) (x y : Fin (n + 1) → ℝ) :
    MeasurableSet {q : (Fin (n+1) → C(U, ℝ)) × (Fin (n+1) → ℝ) |
      ∀ t, StrictAnti (fun i => q.1 i t + a t * x i + b t * y i + h t * q.2 i) ∧
        ∀ i, w t < q.1 i t + a t * x i + b t * y i + h t * q.2 i} :=
  (ch_strip_graph_open w h a b x y).measurableSet

/-- Pulling back the continuous-floor Borel graph for Corwin–Hammond Lemma 5.10
along a measurable residual-row map gives a measurable graph in observations and trial heights.
This pullback is a Lean derivation of a measurability detail omitted in the
source proof; the gluing application is `CHResidual.measurable_observed_feasible_graph`. -/
theorem ch_strip_observed_graph_measurable
    {U Ω : Type*} [TopologicalSpace U] [CompactSpace U] [T2Space U]
    [SecondCountableTopology U] [MeasurableSpace Ω] {n : ℕ}
    (w h a b : C(U, ℝ)) (x y : Fin (n + 1) → ℝ)
    (η : Ω → Fin (n + 1) → C(U, ℝ)) (hη : Measurable η) :
    MeasurableSet {q : Ω × (Fin (n+1) → ℝ) |
      ∀ t, StrictAnti (fun i => η q.1 i t + a t * x i + b t * y i + h t * q.2 i) ∧
        ∀ i, w t < η q.1 i t + a t * x i + b t * y i + h t * q.2 i} := by
  exact (ch_strip_graph_measurable w h a b x y).preimage
    ((hη.comp measurable_fst).prodMk measurable_snd)


/-- In Corwin–Hammond Lemma 5.10 and equation (43), the actual-height
noncrossing event in centered-noise coordinates is the preimage under `N ↦ a + N`
of the actual-height feasible section, as approved in the 2026-12-15
“Lemma 5.10 feasible trial heights” source correction. -/
theorem ch_strip_centered_event_preimage
    {U : Type*} {n : ℕ} (β : Fin (n + 1) → U → ℝ) (w h : U → ℝ)
    (a : Fin (n + 1) → ℝ) :
    {N : Fin (n+1) → ℝ | ∀ t, StrictAnti (fun i => β i t + h t * (a i + N i)) ∧
      ∀ i, w t < β i t + h t * (a i + N i)} =
    (fun N : Fin (n+1) → ℝ => a + N) ⁻¹'
      {z | ∀ t, StrictAnti (fun i => β i t + h t * z i) ∧
        ∀ i, w t < β i t + h t * z i} := rfl

namespace CHResidual
open PathLaws.LastPassage.AiryBridgeCellGluing

/-- The physical time interval in Corwin–Hammond Lemma 5.10. -/
abbrev Interval (T : ℝ) := Set.Icc (0 : ℝ) T
/-- The first centered bridge-piece interval in Corwin–Hammond Lemma 5.10. -/
abbrev LeftInterval := Set.Icc (0 : ℝ) 1
/-- The second centered bridge-piece interval in Corwin–Hammond Lemma 5.10. -/
abbrev RightInterval (T : ℝ) := Set.Icc (1 : ℝ) T

/-- The closed halves of the interval meeting at time 1 (Corwin–Hammond Lemma 5.10). -/
def cellCover (T : ℝ) : Bool → Set (Interval T)
  | false => {t | (t : ℝ) ≤ 1}
  | true => {t | 1 ≤ (t : ℝ)}

/-- The closed-cover cells for the two pieces of Corwin–Hammond Lemma 5.10 are closed. -/
theorem closed_cover (T : ℝ) (b : Bool) : IsClosed (cellCover T b) := by
  cases b
  · exact isClosed_le continuous_subtypeVal continuous_const
  · exact isClosed_le continuous_const continuous_subtypeVal

/-- The two cells in Corwin–Hammond Lemma 5.10 cover the physical interval. -/
theorem union_cover (T : ℝ) : ⋃ b, cellCover T b = univ := by
  apply eq_univ_of_forall
  intro t
  rcases le_total (t : ℝ) 1 with h | h
  · exact mem_iUnion.mpr ⟨false, h⟩
  · exact mem_iUnion.mpr ⟨true, h⟩

/-- Identify the left closed-cover cell with the first physical piece interval. -/
def leftMap (T : ℝ) : C(cellCover T false, LeftInterval) :=
  ⟨fun t => ⟨t.val, ⟨t.val.property.1, t.property⟩⟩, by fun_prop⟩
/-- Identify the right closed-cover cell with the second physical piece interval. -/
def rightMap (T : ℝ) : C(cellCover T true, RightInterval T) :=
  ⟨fun t => ⟨t.val, ⟨t.property, t.val.property.2⟩⟩, by fun_prop⟩

/-- The two continuous centered pieces from the split at time 1 in
Corwin–Hammond Lemma 2.8, used in the bridge decomposition of Lemma 5.10.
Both vanish at the split; the midpoint random value contributes separately
with the same piecewise linear tent weight on the two pieces. -/
abbrev Pieces (T : ℝ) (hT : 1 ≤ T) :=
  {p : C(LeftInterval, ℝ) × C(RightInterval T, ℝ) // p.1 ⟨1, ⟨by norm_num, le_rfl⟩⟩ = 0 ∧
    p.2 ⟨1, ⟨le_rfl, hT⟩⟩ = 0}

/-- Transport the two centered pieces to the closed-cover cells. -/
def parts (T : ℝ) (hT : 1 ≤ T) (p : Pieces T hT) : ∀ b, C(cellCover T b, ℝ)
  | false => p.val.1.comp (leftMap T)
  | true => p.val.2.comp (rightMap T)

/-- The centered pieces of Corwin–Hammond Lemma 5.10 agree on the overlap. -/
theorem compat (T : ℝ) (hT : 1 ≤ T) (p : Pieces T hT) :
    PathLaws.Compatible (cellCover T) (parts T hT p) := by
  intro i j t hi hj
  -- Distinct cells meet only at time 1, where both pieces vanish.
  cases i <;> cases j
  · rfl
  · have ht : (t : ℝ) = 1 := le_antisymm hi hj
    have hl : leftMap T ⟨t, hi⟩ = (⟨1, ⟨by norm_num, le_rfl⟩⟩ : LeftInterval) := Subtype.ext ht
    have hr : rightMap T ⟨t, hj⟩ = (⟨1, ⟨le_rfl, hT⟩⟩ : RightInterval T) := Subtype.ext ht
    change p.val.1 (leftMap T ⟨t, hi⟩) = p.val.2 (rightMap T ⟨t, hj⟩)
    rw [hl, hr, p.property.1, p.property.2]
  · have ht : (t : ℝ) = 1 := le_antisymm hj hi
    have hl : leftMap T ⟨t, hj⟩ = (⟨1, ⟨by norm_num, le_rfl⟩⟩ : LeftInterval) := Subtype.ext ht
    have hr : rightMap T ⟨t, hi⟩ = (⟨1, ⟨le_rfl, hT⟩⟩ : RightInterval T) := Subtype.ext ht
    change p.val.2 (rightMap T ⟨t, hi⟩) = p.val.1 (leftMap T ⟨t, hj⟩)
    rw [hl, hr, p.property.1, p.property.2]
  · rfl

/-- Glue the centered bridge pieces of Corwin–Hammond Lemma 5.10 along time 1. -/
noncomputable def glue (T : ℝ) (hT : 1 ≤ T) (p : Pieces T hT) : C(Interval T, ℝ) :=
  closedGlue (cellCover T) (closed_cover T) (union_cover T) ⟨parts T hT p, compat T hT p⟩

/-- The closed-cover gluing of the centered pieces in Corwin–Hammond Lemma 5.10
is measurable, by `AiryBridgeCellGluing.measurable_closedGlue`. -/
theorem measurable_glue (T : ℝ) (hT : 1 ≤ T) : Measurable (glue T hT) := by
  -- Transport each observed piece continuously, then apply measurable gluing.
  apply (measurable_closedGlue (cellCover T) (closed_cover T) (union_cover T)).comp
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro b
  cases b
  · exact (ContinuousMap.continuous_precomp (leftMap T)).measurable.comp
      (measurable_fst.comp measurable_subtypeVal)
  · exact (ContinuousMap.continuous_precomp (rightMap T)).measurable.comp
      (measurable_snd.comp measurable_subtypeVal)


/-- The glued residual recovers either physical piece, as in Corwin–Hammond
Lemma 5.10, by `AiryBridgeCellGluing.closedGlue_apply`. -/
theorem glue_apply (T : ℝ) (hT : 1 ≤ T) (p : Pieces T hT)
    (b : Bool) (t : cellCover T b) : glue T hT p t = parts T hT p b t :=
  closedGlue_apply (cellCover T) (closed_cover T) (union_cover T) _ b t

/-- The residual glued in Corwin–Hammond Lemma 5.10 vanishes at the midpoint. -/
theorem glue_midpoint (T : ℝ) (hT : 1 ≤ T) (p : Pieces T hT) :
    glue T hT p ⟨1, ⟨by norm_num, hT⟩⟩ = 0 := by
  have h := glue_apply T hT p false ⟨⟨1, ⟨by norm_num, hT⟩⟩, by change (1 : ℝ) ≤ 1; rfl⟩
  simpa [parts, leftMap] using h.trans p.property.1

/-- The observed residual family in Corwin–Hammond Lemma 5.10 is measurable
for the sigma-algebra generated by the two observed centered pieces. -/
theorem measurable_observed_glue {Ω : Type*} {n : ℕ} (T : ℝ) (hT : 1 ≤ T)
    (obs : Ω → Fin (n + 1) → Pieces T hT) :
    let σ := MeasurableSpace.comap (fun ω i => (obs ω i).val)
      (inferInstance : MeasurableSpace (Fin (n+1) → C(LeftInterval, ℝ) × C(RightInterval T, ℝ)))
    @Measurable Ω (Fin (n+1) → C(Interval T, ℝ)) σ _
      (fun ω i => glue T hT (obs ω i)) := by
  let raw : Ω → Fin (n+1) → C(LeftInterval, ℝ) × C(RightInterval T, ℝ) :=
    fun ω i => (obs ω i).val
  let : MeasurableSpace Ω := MeasurableSpace.comap raw
    (inferInstance : MeasurableSpace (Fin (n+1) → C(LeftInterval, ℝ) × C(RightInterval T, ℝ)))
  have hr : Measurable raw := comap_measurable raw
  apply Measurable.of_eval
  intro i
  apply (measurable_glue T hT).comp
  apply Measurable.subtype_mk
  exact (measurable_pi_apply i).comp hr

/-- Restricting the observed residuals from Corwin–Hammond Lemma 5.10 to a
compact time domain preserves their measurability. -/
theorem measurable_observed_restrict {Ω U : Type*} {n : ℕ}
    [TopologicalSpace U] (T : ℝ) (hT : 1 ≤ T)
    (obs : Ω → Fin (n + 1) → Pieces T hT) (r : C(U, Interval T)) :
    let σ := MeasurableSpace.comap (fun ω i => (obs ω i).val)
      (inferInstance : MeasurableSpace (Fin (n+1) → C(LeftInterval, ℝ) × C(RightInterval T, ℝ)))
    @Measurable Ω (Fin (n+1) → C(U, ℝ)) σ _
      (fun ω i => (glue T hT (obs ω i)).comp r) := by
  let : MeasurableSpace Ω := MeasurableSpace.comap (fun ω i => (obs ω i).val)
    (inferInstance : MeasurableSpace (Fin (n+1) → C(LeftInterval, ℝ) × C(RightInterval T, ℝ)))
  apply Measurable.of_eval
  intro i
  exact (ContinuousMap.continuous_precomp r).measurable.comp
    ((measurable_pi_apply i).comp (measurable_observed_glue T hT obs))


/-- For a continuous floor in Corwin–Hammond Lemma 5.10, the Borel actual-height graph on
residual-row
values pulls back measurably through the gluing of the two observed centered
pieces and restriction to compact time. This supplies a Lean derivation of the
measurability detail omitted in the source proof. -/
theorem measurable_observed_feasible_graph {Ω U : Type*} {n : ℕ}
    [TopologicalSpace U] [CompactSpace U] [T2Space U] [SecondCountableTopology U]
    (T : ℝ) (hT : 1 ≤ T) (obs : Ω → Fin (n + 1) → Pieces T hT)
    (r : C(U, Interval T)) (w h a b : C(U, ℝ)) (x y : Fin (n + 1) → ℝ) :
    letI : MeasurableSpace Ω := MeasurableSpace.comap (fun ω i => (obs ω i).val)
      (inferInstance : MeasurableSpace (Fin (n+1) → C(LeftInterval, ℝ) × C(RightInterval T, ℝ)))
    MeasurableSet {q : Ω × (Fin (n+1) → ℝ) |
      ∀ t, StrictAnti (fun i => glue T hT (obs q.1 i) (r t) +
        a t * x i + b t * y i + h t * q.2 i) ∧
      ∀ i, w t < glue T hT (obs q.1 i) (r t) +
        a t * x i + b t * y i + h t * q.2 i} := by
  let : MeasurableSpace Ω := MeasurableSpace.comap (fun ω i => (obs ω i).val)
    (inferInstance : MeasurableSpace (Fin (n+1) → C(LeftInterval, ℝ) × C(RightInterval T, ℝ)))
  exact ch_strip_observed_graph_measurable w h a b x y
    (fun ω i => (glue T hT (obs ω i)).comp r) (measurable_observed_restrict T hT obs r)

end CHResidual
end PathLaws.DL
