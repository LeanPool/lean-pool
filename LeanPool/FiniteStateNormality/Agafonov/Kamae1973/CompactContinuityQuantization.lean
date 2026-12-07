/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.CompactContinuityBalls
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.OuterMeasure.Basic
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Linarith
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Finite continuity quantizations of compact metric probability spaces

A non-Dirac probability measure on a compact metric space admits arbitrarily
fine finite Borel partitions whose fibers are nonempty and have null
topological frontiers. The construction keeps a positive-mass split and
reindexes the finitely many realized membership signatures.
This is the continuity-partition construction in the compact-metric reduction
of Kamae (1973), Theorem 4, Section 3.2.
-/

@[expose] public section



namespace Agafonov.Kamae1973

open Set MeasureTheory Topology
open scoped BigOperators

noncomputable section

/-- A finite Borel quantization with nonempty fibers and continuity cells,
as used in the compact-alphabet reduction of Kamae (1973), Theorem 4. -/
structure CompactQuantization
    (X : Type*) [MetricSpace X] [MeasurableSpace X]
    (P : Measure X) where
  /-- Number of cells in the quantization. -/
  size : ℕ
  size_pos : 0 < size
  /-- Measurable cell index assigned to each alphabet element. -/
  code : X → Fin size
  measurable_code : Measurable code
  onto : Function.Surjective code
  null_frontier :
    ∀ a : Fin size, P (frontier (code ⁻¹' {a})) = 0

/-- One fiber of a continuity quantization. -/
def quantizationCell
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {P : Measure X} (q : CompactQuantization X P)
    (a : Fin q.size) : Set X :=
  {x | q.code x = a}

/-- Every fiber of a quantization has diameter strictly below the mesh. -/
def QuantizationMeshLt
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {P : Measure X} (q : CompactQuantization X P)
    (ε : ℝ) : Prop :=
  ∀ x y : X, q.code x = q.code y → dist x y < ε

/-- Two different quantization cells have positive probability. -/
def NontrivialQuantization
    {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {P : Measure X} (q : CompactQuantization X P) : Prop :=
  ∃ a b : Fin q.size, a ≠ b ∧
    0 < P (quantizationCell q a) ∧
    0 < P (quantizationCell q b)

/-- Every short interval contains a radius whose centered ball has
probability-null frontier. This is the exceptional-spheres step of
Kamae (1973), compact-metric reduction, Section 3.1. -/
private theorem exists_small_continuity_radius
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (x : X) (δ : ℝ) (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r < δ ∧
      P (frontier (Metric.ball x r)) = 0 := by
  have hc := countable_positive_sphere_radii P x
  have hunc : ¬ (Set.Ioo (0 : ℝ) δ).Countable := by
    intro h
    have h0 : MeasureTheory.volume (Set.Ioo (0 : ℝ) δ) = 0 := h.measure_zero _
    rw [Real.volume_Ioo, sub_zero] at h0
    exact (ENNReal.ofReal_pos.mpr hδ).ne' h0
  have hnot :
      ¬ Set.Ioo (0 : ℝ) δ ⊆
        {r : ℝ | 0 < P (Metric.sphere x r)} := by
    intro hsub
    exact hunc (hc.mono hsub)
  obtain ⟨r, hr, hn⟩ := Set.not_subset.mp hnot
  have hsphere : P (Metric.sphere x r) = 0 :=
    le_antisymm (le_of_not_gt hn) bot_le
  refine ⟨r, hr.1, hr.2, ?_⟩
  exact measure_mono_null Metric.frontier_ball_subset_sphere hsphere

/-- Intersecting finitely many null-frontier sets retains a null frontier. -/
private theorem null_frontier_finiteInter
    {X I : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (P : Measure X) (A : I → Set X)
    (hA : ∀ i, P (frontier (A i)) = 0)
    (s : Finset I) :
    P (frontier (⋂ i ∈ s, A i)) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert i s hi ih =>
      rw [Finset.set_biInter_insert]
      exact null_frontier_inter (hA i) ih

/-- A finite Boolean signature records membership in every set of a
finite family. -/
private noncomputable def membershipSignature
    {X I : Type*} (A : I → Set X) (x : X) : I → Bool := by
  classical
  exact fun i => if x ∈ A i then true else false

private theorem membershipSignature_measurable
    {X I : Type*} [MeasurableSpace X] {mBool : MeasurableSpace Bool}
    (A : I → Set X) (hA : ∀ i, MeasurableSet (A i)) :
    @Measurable X (I → Bool) _ (letI := mBool; inferInstance) (membershipSignature A) := by
  let : MeasurableSpace Bool := mBool
  classical
  rw [measurable_pi_iff]
  intro i
  change Measurable (fun x : X => if x ∈ A i then true else false)
  exact Measurable.ite (hA i) measurable_const measurable_const

/-- Two points with equal signatures belong to exactly the same members
of the finite family. -/
private theorem membershipSignature_same_mem
    {X I : Type*} (A : I → Set X) {x y : X}
    (h : membershipSignature A x = membershipSignature A y) (i : I) :
    x ∈ A i ↔ y ∈ A i := by
  classical
  have hi := congrFun h i
  by_cases hx : x ∈ A i <;> by_cases hy : y ∈ A i <;>
    simp [membershipSignature, hx, hy] at hi ⊢

/-- Each Boolean membership atom is a finite intersection of the original
continuity sets or their complements, hence also a continuity set. -/
private theorem membershipSignature_fiber_null
    {X I : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [Finite I] (P : Measure X) (A : I → Set X)
    (hA : ∀ i, P (frontier (A i)) = 0) (u : I → Bool) :
    P (frontier {x : X | membershipSignature A x = u}) = 0 := by
  classical
  let := Fintype.ofFinite I
  let S : I → Set X := fun i =>
    if u i = true then A i else (A i)ᶜ
  have hS (i : I) : P (frontier (S i)) = 0 := by
    by_cases h : u i = true
    · simpa [S, h] using hA i
    · simpa [S, h, frontier_compl] using hA i
  have hset :
      {x : X | membershipSignature A x = u} =
        ⋂ i ∈ (Finset.univ : Finset I), S i := by
    ext x
    have hpoint (i : I) :
        membershipSignature A x i = u i ↔ x ∈ S i := by
      cases hbit : u i with
      | false =>
          by_cases hx : x ∈ A i <;>
            simp [membershipSignature, S, hbit, hx]
      | true =>
          by_cases hx : x ∈ A i <;>
            simp [membershipSignature, S, hbit, hx]
    constructor
    · intro hx
      simp only [Set.mem_iInter]
      intro i _
      exact (hpoint i).mp (congrFun hx i)
    · intro hx
      simp only [Set.mem_iInter] at hx
      funext i
      apply (hpoint i).mpr
      exact hx i (Finset.mem_univ i)
  rw [hset]
  exact null_frontier_finiteInter P S hS Finset.univ

/-- A set of positive mass contains a positive-mass fiber of every
finite-valued map. This is finite subadditivity of measure. -/
private theorem exists_positive_fiber
    {X Y : Type*} [MeasurableSpace X] [Finite Y]
    (P : Measure X) (f : X → Y) (s : Set X)
    (hs : 0 < P s) :
    ∃ y : Y, 0 < P {x : X | x ∈ s ∧ f x = y} := by
  classical
  let := Fintype.ofFinite Y
  by_contra hn
  have hz (y : Y) :
      P {x : X | x ∈ s ∧ f x = y} = 0 := by
    have hnot : ¬ 0 < P {x : X | x ∈ s ∧ f x = y} := by
      intro hy
      exact hn ⟨y, hy⟩
    exact le_antisymm (le_of_not_gt hnot) bot_le
  have hsub : s ⊆
      ⋃ y ∈ (Finset.univ : Finset Y),
        {x : X | x ∈ s ∧ f x = y} := by
    intro x hx
    exact Set.mem_iUnion.mpr
      ⟨f x, Set.mem_iUnion.mpr
        ⟨Finset.mem_univ _, ⟨hx, rfl⟩⟩⟩
  have hle : P s ≤ 0 := by
    calc
      P s ≤ P (⋃ y ∈ (Finset.univ : Finset Y),
          {x : X | x ∈ s ∧ f x = y}) := measure_mono hsub
      _ ≤ ∑ y ∈ (Finset.univ : Finset Y),
          P {x : X | x ∈ s ∧ f x = y} :=
        measure_biUnion_finset_le _ _
      _ = 0 := by simp [hz]
  exact (not_le_of_gt hs) hle

private theorem nonempty_of_positive_measure
    {X : Type*} [MeasurableSpace X] (P : Measure X)
    {s : Set X} (hs : 0 < P s) : s.Nonempty := by
  by_contra hn
  have he : s = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
  simp [he] at hs

/-- Reindex only the realized membership signatures. This construction has
surjective finite labels even when some of its nonempty atoms have zero
probability. A distinguished membership coordinate keeps the original
nontrivial split. -/
private theorem exists_quantization_of_finite_continuity_cover
    {X I : Type*} [MetricSpace X] [MeasurableSpace X]
    [Nonempty X] [Finite I]
    (P : Measure X) (A : I → Set X)
    (hAm : ∀ i, MeasurableSet (A i))
    (hAf : ∀ i, P (frontier (A i)) = 0)
    (ε : ℝ)
    (hcover : ∀ x : X,
      ∃ i : I, x ∈ A i ∧ ∀ y ∈ A i, dist x y < ε)
    (special : I) (hpos : 0 < P (A special))
    (hposc : 0 < P ((A special)ᶜ)) :
    ∃ q : CompactQuantization X P,
      QuantizationMeshLt q ε ∧ NontrivialQuantization q := by
  classical
  let := Fintype.ofFinite I
  let T : Type _ :=
    {u : I → Bool // u ∈ Set.range (membershipSignature A)}
  let : Fintype T := Fintype.ofFinite T
  let base : X := Classical.choice (inferInstance : Nonempty X)
  let : Nonempty T :=
    ⟨⟨membershipSignature A base, ⟨base, rfl⟩⟩⟩
  let e : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  let code : X → Fin (Fintype.card T) :=
    fun x => e ⟨membershipSignature A x, ⟨x, rfl⟩⟩
  have hcode_meas : Measurable code := by
    dsimp [code]
    exact (measurable_of_finite e).comp
      ((membershipSignature_measurable (mBool := inferInstance) A hAm).subtype_mk)
  have hcode_onto : Function.Surjective code := by
    intro a
    rcases (e.symm a).property with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    change e (⟨membershipSignature A x, ⟨x, rfl⟩⟩ : T) = a
    have hsub :
        (⟨membershipSignature A x, ⟨x, rfl⟩⟩ : T) = e.symm a :=
      Subtype.ext hx
    rw [hsub]
    exact e.apply_symm_apply a
  have hcode_fiber (a : Fin (Fintype.card T)) :
      code ⁻¹' ({a} : Set (Fin (Fintype.card T))) =
        {x : X | membershipSignature A x = (e.symm a).val} := by
    ext x
    change code x = a ↔
      membershipSignature A x = (e.symm a).val
    constructor
    · intro hx
      have hsub :
          (⟨membershipSignature A x, ⟨x, rfl⟩⟩ : T) = e.symm a :=
        e.injective (hx.trans (e.apply_symm_apply a).symm)
      exact congrArg Subtype.val hsub
    · intro hx
      have hsub :
          (⟨membershipSignature A x, ⟨x, rfl⟩⟩ : T) = e.symm a :=
        Subtype.ext hx
      change e (⟨membershipSignature A x, ⟨x, rfl⟩⟩ : T) = a
      rw [hsub]
      exact e.apply_symm_apply a
  have hcode_null (a : Fin (Fintype.card T)) :
      P (frontier (code ⁻¹' {a})) = 0 := by
    rw [hcode_fiber]
    exact membershipSignature_fiber_null P A hAf _
  have hcode_same (x y : X) (hxy : code x = code y) :
      membershipSignature A x = membershipSignature A y := by
    have hsub :
        (⟨membershipSignature A x, ⟨x, rfl⟩⟩ : T) =
          (⟨membershipSignature A y, ⟨y, rfl⟩⟩ : T) :=
      e.injective hxy
    exact congrArg Subtype.val hsub
  have hmesh (x y : X) (hxy : code x = code y) :
      dist x y < ε := by
    obtain ⟨i, hxi, hsmall⟩ := hcover x
    have hyi : y ∈ A i :=
      (membershipSignature_same_mem A (hcode_same x y hxy) i).mp hxi
    exact hsmall y hyi
  obtain ⟨a, ha⟩ := exists_positive_fiber P code (A special) hpos
  obtain ⟨b, hb⟩ := exists_positive_fiber P code ((A special)ᶜ) hposc
  have hab : a ≠ b := by
    intro hab
    obtain ⟨x, hx⟩ :=
      nonempty_of_positive_measure P ha
    obtain ⟨y, hy⟩ :=
      nonempty_of_positive_measure P hb
    have hxy : code x = code y := hx.2.trans (hab.trans hy.2.symm)
    have hsame :=
      (membershipSignature_same_mem A (hcode_same x y hxy) special).mp hx.1
    exact hy.1 hsame
  let q : CompactQuantization X P :=
    { size := Fintype.card T
      size_pos := Fintype.card_pos
      code := code
      measurable_code := hcode_meas
      onto := hcode_onto
      null_frontier := hcode_null }
  refine ⟨q, ?_, ?_⟩
  · exact hmesh
  · refine ⟨a, b, hab, ?_, ?_⟩
    · apply lt_of_lt_of_le ha
      apply measure_mono
      intro x hx
      exact hx.2
    · apply lt_of_lt_of_le hb
      apply measure_mono
      intro x hx
      exact hx.2

/-- Every non-Dirac compact metric probability law has a fine finite
continuity quantization with at least two positive-mass cells, including
nonempty zero-mass fibers. Kamae (1973), compact-metric reduction,
Section 3.2. -/
theorem exists_fine_continuity_quantization
    {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : Measure X) [IsProbabilityMeasure P]
    (hP : ¬ IsDiracMeasure P)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ q : CompactQuantization X P,
      QuantizationMeshLt q ε ∧ NontrivialQuantization q := by
  classical
  let : Nonempty X := nonempty_of_isProbabilityMeasure P
  obtain ⟨center, rad, hrad, hnull, hpositive, hproper⟩ :=
    exists_nontrivial_continuity_ball P hP
  let B : Set X := Metric.ball center rad
  have hBmeas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hBpos : 0 < P B := hpositive
  have hBcompl : 0 < P (Bᶜ) := by
    have hsum : P B + P (Bᶜ) = 1 :=
      prob_add_prob_compl hBmeas
    by_contra hn
    have hz : P (Bᶜ) = 0 :=
      le_antisymm (le_of_not_gt hn) bot_le
    rw [hz, add_zero] at hsum
    exact (ne_of_lt hproper) hsum
  have hhalf : 0 < ε / 2 := half_pos hε
  choose radii hrPos hrSmall hrNull using
    (fun x : X =>
      exists_small_continuity_radius P x (ε / 2) hhalf)
  let U : X → Set X := fun x => Metric.ball x (radii x)
  have hneighborhood (x : X) : U x ∈ 𝓝 x :=
    Metric.ball_mem_nhds x (hrPos x)
  obtain ⟨s, hcover⟩ := finite_cover_nhds hneighborhood
  let J : Type _ := {c : X // c ∈ s}
  let I : Type _ := Option J
  let A : I → Set X := fun i =>
    match i with
    | none => B
    | some c => U c.val
  have hAm (i : I) : MeasurableSet (A i) := by
    cases i with
    | none => exact hBmeas
    | some c => exact Metric.isOpen_ball.measurableSet
  have hAf (i : I) : P (frontier (A i)) = 0 := by
    cases i with
    | none => exact hnull
    | some c => exact hrNull c.val
  have hsmallCover (x : X) :
      ∃ i : I, x ∈ A i ∧ ∀ y ∈ A i, dist x y < ε := by
    have hx : x ∈ ⋃ c ∈ s, U c := by
      rw [hcover]
      trivial
    rcases Set.mem_iUnion.mp hx with ⟨c, hc⟩
    rcases Set.mem_iUnion.mp hc with ⟨hcs, hcx⟩
    refine ⟨some ⟨c, hcs⟩, hcx, ?_⟩
    intro y hy
    have hxc : dist x c < radii c := Metric.mem_ball.mp hcx
    have hcy : dist c y < radii c := by
      simpa only [dist_comm] using (Metric.mem_ball.mp hy)
    have htri : dist x y ≤ dist x c + dist c y :=
      dist_triangle x c y
    linarith [hrSmall c]
  exact exists_quantization_of_finite_continuity_cover
    P A hAm hAf ε hsmallCover (none : I)
    (by simpa [A] using hBpos)
    (by simpa [A] using hBcompl)

end

end Agafonov.Kamae1973
