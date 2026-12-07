/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CompactContinuityQuantization
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.MeasureTheory.MeasurableSpace.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.MeasureTheory.OuterMeasure.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Common refinements of continuity quantizations

The common refinement of two finite continuity quantizations is obtained by
intersecting their fibers and retaining exactly the nonempty intersections.
The resulting finite code is surjective, its fibers still have null
frontiers, and it inherits the mesh and nontriviality properties of the
appropriate input partition. This is the refinement step in Kamae (1973),
compact-metric reduction, Section 3.2, pp. 123–124.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open MeasureTheory
open scoped BigOperators

noncomputable section

/-- A quantization refines another when its labels determine the coarser
labels. Kamae (1973), compact-metric reduction, Section 3.2. -/
def QuantizationRefines
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {P : Measure X}
    (fine coarse : CompactQuantization X P) : Prop :=
  ∃ h : Fin fine.size → Fin coarse.size,
    ∀ x : X, h (fine.code x) = coarse.code x

/-- A positive-measure cell of one finite quantization has a positive-measure
intersection with some cell of any other finite quantization. -/
private theorem exists_positive_common_cell
    {X : Type*} [MetricSpace X] [MeasurableSpace X] {P : Measure X}
    (q u : CompactQuantization X P) (a : Fin q.size)
    (ha : 0 < P (quantizationCell q a)) :
    ∃ b : Fin u.size,
      0 < P (quantizationCell q a ∩ quantizationCell u b) := by
  classical
  let cells : Fin u.size → Set X :=
    fun b => quantizationCell q a ∩ quantizationCell u b
  have hcover : quantizationCell q a ⊆ ⋃ b : Fin u.size, cells b := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨u.code x, ?_⟩
    exact ⟨hx, by simp [quantizationCell]⟩
  have hmass :
      P (quantizationCell q a) ≤
        ∑ b : Fin u.size, P (cells b) := by
    calc
      P (quantizationCell q a) ≤ P (⋃ b : Fin u.size, cells b) :=
        measure_mono hcover
      _ ≤ ∑ b : Fin u.size, P (cells b) :=
        measure_iUnion_fintype_le P cells
  by_contra h
  have hzero : ∀ b : Fin u.size, P (cells b) = 0 := by
    intro b
    apply le_antisymm
    · apply le_of_not_gt
      intro hb
      exact h ⟨b, hb⟩
    · exact zero_le
  have hle : P (quantizationCell q a) ≤ 0 := by
    calc
      P (quantizationCell q a) ≤ ∑ b : Fin u.size, P (cells b) := hmass
      _ = 0 := by simp [hzero]
  exact (not_le_of_gt ha) hle

/-- Any two finite continuity quantizations admit a common finite continuity
refinement. The refinement inherits the mesh estimate from its first input
and preserves two positive cells whenever that input has them. Kamae (1973),
compact-metric reduction, Section 3.2, pp. 123–124. -/
theorem exists_common_continuity_refinement
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {P : Measure X}
    (q u : CompactQuantization X P) :
    ∃ v : CompactQuantization X P,
      QuantizationRefines v q ∧
      QuantizationRefines v u ∧
      (∀ ε : ℝ, QuantizationMeshLt q ε →
        QuantizationMeshLt v ε) ∧
      (NontrivialQuantization q → NontrivialQuantization v) := by
  classical
  let fiber : Fin q.size × Fin u.size → Set X :=
    fun p => quantizationCell q p.1 ∩ quantizationCell u p.2
  let I : Type := {p : Fin q.size × Fin u.size // (fiber p).Nonempty}
  let : Fintype I := Fintype.ofFinite I
  have hI : Nonempty I := by
    obtain ⟨x, _hx⟩ := q.onto ⟨0, q.size_pos⟩
    exact ⟨⟨(q.code x, u.code x),
      ⟨x, by simp [fiber, quantizationCell]⟩⟩⟩
  have hcard : 0 < Fintype.card I :=
    Fintype.card_pos_iff.mpr hI
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let defaultIndex : I := Classical.choice hI
  let pack : Fin q.size × Fin u.size → I :=
    fun p =>
      if hp : (fiber p).Nonempty then ⟨p, hp⟩ else defaultIndex
  have pack_of_nonempty {p : Fin q.size × Fin u.size}
      (hp : (fiber p).Nonempty) :
      pack p = ⟨p, hp⟩ := by
    simp [pack, hp]
  have fiber_nonempty_at (x : X) :
      (fiber (q.code x, u.code x)).Nonempty := by
    exact ⟨x, by simp [fiber, quantizationCell]⟩
  have pack_pair (x : X) :
      pack (q.code x, u.code x) =
        ⟨(q.code x, u.code x), fiber_nonempty_at x⟩ :=
    pack_of_nonempty (fiber_nonempty_at x)
  let code : X → Fin (Fintype.card I) :=
    fun x => e (pack (q.code x, u.code x))
  have hcodeMeasurable : Measurable code := by
    exact (measurable_of_finite e).comp
      ((measurable_of_finite pack).comp
        (q.measurable_code.prodMk u.measurable_code))
  have fiber_code (a : Fin (Fintype.card I)) :
      code ⁻¹' ({a} : Set (Fin (Fintype.card I))) =
        fiber (e.symm a).val := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hx
      have heq :
          e (pack (q.code x, u.code x)) = e (e.symm a) := by
        simpa [code] using hx.trans (e.apply_symm_apply a).symm
      have hpack :
          pack (q.code x, u.code x) = e.symm a :=
        e.injective heq
      have hval := congrArg Subtype.val hpack
      rw [pack_pair x] at hval
      change q.code x = (e.symm a).val.1 ∧
        u.code x = (e.symm a).val.2
      exact ⟨congrArg Prod.fst hval, congrArg Prod.snd hval⟩
    · intro hx
      have hxpair :
          q.code x = (e.symm a).val.1 ∧
            u.code x = (e.symm a).val.2 := by
        simpa [fiber, quantizationCell] using hx
      have hpack :
          pack (q.code x, u.code x) = e.symm a := by
        rw [pack_pair x]
        apply Subtype.ext
        exact Prod.ext hxpair.1 hxpair.2
      calc
        code x = e (pack (q.code x, u.code x)) := rfl
        _ = e (e.symm a) := congrArg e hpack
        _ = a := e.apply_symm_apply a
  let v : CompactQuantization X P :=
    { size := Fintype.card I
      size_pos := hcard
      code := code
      measurable_code := hcodeMeasurable
      onto := by
        intro a
        let i : I := e.symm a
        obtain ⟨x, hx⟩ := i.property
        have hxpair :
            q.code x = i.val.1 ∧ u.code x = i.val.2 := by
          simpa [fiber, quantizationCell] using hx
        have hpack :
            pack (q.code x, u.code x) = i := by
          rw [pack_pair x]
          apply Subtype.ext
          exact Prod.ext hxpair.1 hxpair.2
        refine ⟨x, ?_⟩
        calc
          code x = e (pack (q.code x, u.code x)) := rfl
          _ = e i := congrArg e hpack
          _ = a := e.apply_symm_apply a
      null_frontier := by
        intro a
        rw [fiber_code a]
        simp only [fiber, quantizationCell]
        exact null_frontier_inter
          (q.null_frontier (e.symm a).val.1)
          (u.null_frontier (e.symm a).val.2) }
  have hRefinesQ : QuantizationRefines v q := by
    refine ⟨fun a => (e.symm a).val.1, ?_⟩
    intro x
    change (e.symm (code x)).val.1 = q.code x
    simp [code, pack_pair]
  have hRefinesU : QuantizationRefines v u := by
    refine ⟨fun a => (e.symm a).val.2, ?_⟩
    intro x
    change (e.symm (code x)).val.2 = u.code x
    simp [code, pack_pair]
  have hNontrivial :
      NontrivialQuantization q → NontrivialQuantization v := by
    rintro ⟨a, b, hab, ha, hb⟩
    obtain ⟨a', ha'⟩ := exists_positive_common_cell q u a ha
    obtain ⟨b', hb'⟩ := exists_positive_common_cell q u b hb
    have hfa : (fiber (a, a')).Nonempty := by
      by_contra h
      have hempty : fiber (a, a') = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp h
      have hpos : 0 < P (fiber (a, a')) := by
        simpa [fiber] using ha'
      rw [hempty] at hpos
      simp at hpos
    have hfb : (fiber (b, b')).Nonempty := by
      by_contra h
      have hempty : fiber (b, b') = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp h
      have hpos : 0 < P (fiber (b, b')) := by
        simpa [fiber] using hb'
      rw [hempty] at hpos
      simp at hpos
    let ia : I := ⟨(a, a'), hfa⟩
    let ib : I := ⟨(b, b'), hfb⟩
    have hsubsetA :
        fiber (a, a') ⊆ quantizationCell v (e ia) := by
      intro x hx
      have hxpair : q.code x = a ∧ u.code x = a' := by
        simpa [fiber, quantizationCell] using hx
      have hpack : pack (q.code x, u.code x) = ia := by
        rw [pack_pair x]
        apply Subtype.ext
        exact Prod.ext hxpair.1 hxpair.2
      change code x = e ia
      simpa [code] using congrArg e hpack
    have hsubsetB :
        fiber (b, b') ⊆ quantizationCell v (e ib) := by
      intro x hx
      have hxpair : q.code x = b ∧ u.code x = b' := by
        simpa [fiber, quantizationCell] using hx
      have hpack : pack (q.code x, u.code x) = ib := by
        rw [pack_pair x]
        apply Subtype.ext
        exact Prod.ext hxpair.1 hxpair.2
      change code x = e ib
      simpa [code] using congrArg e hpack
    have hposA :
        0 < P (quantizationCell v (e ia)) :=
      lt_of_lt_of_le (by simpa [fiber] using ha') (measure_mono hsubsetA)
    have hposB :
        0 < P (quantizationCell v (e ib)) :=
      lt_of_lt_of_le (by simpa [fiber] using hb') (measure_mono hsubsetB)
    have hne : e ia ≠ e ib := by
      intro heq
      have hia : ia = ib := e.injective heq
      have hpair := congrArg Subtype.val hia
      exact hab (congrArg Prod.fst hpair)
    exact ⟨e ia, e ib, hne, hposA, hposB⟩
  refine ⟨v, hRefinesQ, hRefinesU, ?_, hNontrivial⟩
  intro ε hε x y hxy
  change code x = code y at hxy
  have hpack :
      pack (q.code x, u.code x) =
        pack (q.code y, u.code y) :=
    e.injective hxy
  have hpair :
      (q.code x, u.code x) = (q.code y, u.code y) := by
    have hval := congrArg Subtype.val hpack
    rw [pack_pair x, pack_pair y] at hval
    exact hval
  exact hε x y (congrArg Prod.fst hpair)


end

end Agafonov.Kamae1973
