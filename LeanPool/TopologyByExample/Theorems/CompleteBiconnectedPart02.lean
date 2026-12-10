/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.GDelta.Basic
public import LeanPool.TopologyByExample.Theorems.CompleteBiconnectedPart01
public import LeanPool.TopologyByExample.Theorems.DispersionPoint
public import LeanPool.TopologyByExample.Theorems.MillerGraphPerturbations
public import LeanPool.TopologyByExample.Theorems.MillerStageCurves
public import LeanPool.TopologyByExample.Theorems.MillerStripGraphs

/-!
# Complete metric biconnected space theorems (part 2)

Consolidated module combining the following components:
- `CompleteBiconnectedCantorFusion`: Relative perfect-set fusion with thin relational images
- `CompleteBiconnectedCantorExtension`: Relative Cantor extension in an indecomposable continuum
- `CompleteBiconnectedCantorHomeomorphSequences`: Prescribing convergent sequences in relative
  Cantor homeomorphisms
- `CompleteBiconnectedCantorCentersSequences`: Orienting a Cantor parametrization at a
  prescribed port
- `CompleteBiconnectedCarrierTransfer`: Transfer from a carrier with a common connected-set core
- `CompleteBiconnectedCompactGraphPerturbations`: Avoiding closed sets with thin vertical
  sections
- `CompleteBiconnectedCompactGraphStages`: Finite stages for avoidance of countably many compact
  obstacles
- `CompleteBiconnectedCompactGraphFusion`: Graph fusion with finite intersections with closed
  obstacles
- `CompleteBiconnectedCompactGraphDense`: Dense-trace graphs with finite obstacle intersections
- `CompleteBiconnectedCompactGraphCurves`: Miller local curves with finite intersections with
  compact obstacles

This file was written by Codex (OpenAI's AI model) and Gemini (Google's AI model) working under
the direction of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

/-! ## Relative perfect-set fusion with thin relational images -/

noncomputable section
open Set Topology TopologicalSpace Metric

namespace TopologyByExample.Conj5Cantor

variable {X : Type*} [MetricSpace X] [CompactSpace X] [PerfectSpace X]

/-- Iterating the finite steps gives a relative perfect extension with designated gaps. -/
theorem exists_perfect_extension_with_gaps
    {D T U : Set X} {obstacle : ℕ → Set X} {relations : ℕ → Set (X × X)}
    (hD : Dense D) (hTc : IsCompact T) (hT : T.Countable)
    (hU : IsOpen U) (hTU : T ⊆ U)
    (hBc : ∀ i, IsClosed (obstacle i)) (hB : ∀ i, IsNowhereDense (obstacle i))
    (hTB : ∀ i, T ∩ obstacle i ⊆ D)
    (hRc : ∀ i, IsClosed (relations i))
    (hRs : ∀ i x y, (x, y) ∈ relations i → (y, x) ∈ relations i)
    (hR : ∀ i x, IsNowhereDense {y | (x, y) ∈ relations i})
    (hInd : ∀ i, ∀ x ∈ D ∪ T, ∀ y ∈ D ∪ T, (x, y) ∈ relations i → x = y)
    (target : ℕ → ℕ) (window : ℕ → Set X)
    (hWo : ∀ n, IsOpen (window n)) (hWn : ∀ n, (window n).Nonempty) :
    ∃ P : Set X, IsCompact P ∧ Perfect P ∧ T ⊆ P ∧ P ⊆ U ∧
      P ⊆ closure (D ∩ P) ∧
      (∀ i, ∀ x ∈ P, ∀ y ∈ P, (x, y) ∈ relations i → x = y) ∧
      (∀ i, P ∩ obstacle i ⊆ D) ∧
      ∀ n, ∃ W : Set X, IsOpen W ∧ W.Nonempty ∧ closure W ⊆ window n ∧
        Disjoint (relationImage (relations (target n)) (closure W)) P := by
  classical
  let initial : FusionState D T obstacle 0 :=
    ⟨∅, fun i ↦ Fin.elim0 i, U, hU, by simp,
      by simpa using hTU, fun i ↦ Fin.elim0 i⟩
  have hnext (n : ℕ) (s : FusionState D T obstacle n) :=
    exists_fusionStep hD hTc hT hBc hB hRc hRs hR hInd target window hWo hWn n s
  let next (n : ℕ) (s : FusionState D T obstacle n) := (hnext n s).choose
  let s : ∀ n, FusionState D T obstacle n := Nat.rec initial next
  have hs (n : ℕ) : FusionStep D T relations obstacle target window n (s n) (s (n + 1)) :=
    (hnext n (s n)).choose_spec
  exact exists_fusionLimit hTc hTB s hs

/-- Relative perfect extension with every closed relational image nowhere dense. -/
theorem exists_perfect_relation_extension [Nonempty X]
    {D T U : Set X} {obstacle : ℕ → Set X} {relations : ℕ → Set (X × X)}
    (hD : Dense D) (hTc : IsCompact T) (hT : T.Countable)
    (hU : IsOpen U) (hTU : T ⊆ U)
    (hBc : ∀ i, IsClosed (obstacle i)) (hB : ∀ i, IsNowhereDense (obstacle i))
    (hTB : ∀ i, T ∩ obstacle i ⊆ D)
    (hRc : ∀ i, IsClosed (relations i))
    (hRs : ∀ i x y, (x, y) ∈ relations i → (y, x) ∈ relations i)
    (hR : ∀ i x, IsNowhereDense {y | (x, y) ∈ relations i})
    (hInd : ∀ i, ∀ x ∈ D ∪ T, ∀ y ∈ D ∪ T, (x, y) ∈ relations i → x = y) :
    ∃ P : Set X, IsCompact P ∧ Perfect P ∧ T ⊆ P ∧ P ⊆ U ∧
      P ⊆ closure (D ∩ P) ∧
      (∀ i, ∀ x ∈ P, ∀ y ∈ P, (x, y) ∈ relations i → x = y) ∧
      (∀ i, P ∩ obstacle i ⊆ D) ∧
      ∀ i, IsNowhereDense (relationImage (relations i) P) := by
  obtain ⟨V, hV, _, _⟩ := (isBasis_countableBasis X).exists_nonempty_subset
    (Set.univ_nonempty : (univ : Set X).Nonempty) isOpen_univ
  let : Nonempty (countableBasis X) := ⟨⟨V, hV⟩⟩
  obtain ⟨schedule, hschedule⟩ := exists_surjective_nat (ℕ × countableBasis X)
  let target (n : ℕ) := (schedule n).1
  let window (n : ℕ) := ((schedule n).2 : Set X)
  obtain ⟨P, hPc, hPperfect, hTP, hPU, hPD, hPi, hPB, hgap⟩ :=
    exists_perfect_extension_with_gaps hD hTc hT hU hTU hBc hB hTB hRc hRs hR hInd
      target window (fun n ↦ isOpen_of_mem_countableBasis (schedule n).2.property)
      (fun n ↦ nonempty_of_mem_countableBasis (schedule n).2.property)
  refine ⟨P, hPc, hPperfect, hTP, hPU, hPD, hPi, hPB, ?_⟩
  intro i
  apply (isCompact_relationImage (hRc i) hPc).isClosed.isNowhereDense_iff.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨V, hV, hxV, hVI⟩ := (isBasis_countableBasis X).exists_subset_of_mem_open
    hx isOpen_interior
  obtain ⟨n, hn⟩ := hschedule (i, ⟨V, hV⟩)
  obtain ⟨W, _, hWn, hWV, hWP⟩ := hgap n
  have hWV' : closure W ⊆ V := by simpa [window, hn] using hWV
  have hWP' : Disjoint (relationImage (relations i) (closure W)) P := by
    simpa [target, hn] using hWP
  obtain ⟨w, hw⟩ := hWn
  obtain ⟨p, hp, hpw⟩ := interior_subset (hVI (hWV' (subset_closure hw)))
  exact disjoint_left.mp hWP' ⟨w, subset_closure hw, hRs i p w hpw⟩ hp

end TopologyByExample.Conj5Cantor
end

/-! ## Relative Cantor extension in an indecomposable continuum -/

noncomputable section
open Set Topology TopologicalSpace Metric

namespace TopologyByExample.Conj5Cantor

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- A proper closed composant transversal in a compact metric space is totally disconnected. -/
theorem isTotallyDisconnected_of_composant_independent {P : Set X}
    (hPc : IsClosed P) (hPp : P ≠ univ)
    (hPi : ∀ x ∈ P, ∀ y ∈ P, y ∈ composant x → x = y) : IsTotallyDisconnected P := by
  intro S hSP hS x hx y hy
  apply hPi x (hSP hx) y (hSP hy)
  refine ⟨closure S, isClosed_closure.isCompact, hS.closure, ?_, subset_closure hx,
    subset_closure hy⟩
  intro he
  apply hPp
  exact eq_univ_of_univ_subset (he ▸ closure_minimal hSP hPc)

/-- Saturation by composants is the countable union of closed relational images. -/
theorem composantSaturation_eq_iUnion (P : Set X) :
    (⋃ x ∈ P, composant x) =
      ⋃ U : countableBasis X, relationImage (componentRelation U.valᶜ) P := by
  ext y
  simp only [mem_iUnion, relationImage, mem_ofPred_eq, composant_eq_iUnion]
  constructor
  · rintro ⟨x, hx, U, hy⟩
    exact ⟨U, x, hx, hy⟩
  · rintro ⟨U, x, hx, hy⟩
    exact ⟨x, hx, U, hy⟩

/-- The composant saturation of a compact set has a G-delta complement. -/
theorem isGδ_compl_composantSaturation {P : Set X} (hPc : IsCompact P) :
    IsGδ (⋃ x ∈ P, composant x)ᶜ := by
  rw [composantSaturation_eq_iUnion, compl_iUnion]
  apply IsGδ.iInter
  intro U
  exact (isCompact_relationImage
    (isClosed_componentRelation (isOpen_of_mem_countableBasis U.property).isClosed_compl)
    hPc).isClosed.isOpen_compl.isGδ

/-- Full relative Cantor extension with meager composant saturation and prescribed avoidance. -/
theorem exists_relative_composant_cantor [ConnectedSpace X] [Nontrivial X]
    (hX : IndecomposableSpace X) {D T U B : Set X}
    (hD : Dense D) (hTc : IsCompact T) (hT : T.Countable) (hTn : T.Nonempty)
    (hU : IsOpen U) (hTU : T ⊆ U) (hBσ : IsGδ Bᶜ) (hB : IsMeagre B)
    (hTB : T ∩ B ⊆ D)
    (hInd : ∀ x ∈ D ∪ T, ∀ y ∈ D ∪ T, y ∈ composant x → x = y) :
    ∃ P : Set X, P.Nonempty ∧ IsCompact P ∧ Perfect P ∧ IsTotallyDisconnected P ∧
      T ⊆ P ∧ P ⊆ U ∧ P ⊆ closure (D ∩ P) ∧
      (∀ x ∈ P, ∀ y ∈ P, y ∈ composant x → x = y) ∧ P ∩ B ⊆ D ∧
      IsMeagre (⋃ x ∈ P, composant x) ∧ IsGδ (⋃ x ∈ P, composant x)ᶜ := by
  obtain ⟨V, hV, _, _⟩ := (isBasis_countableBasis X).exists_nonempty_subset
    (Set.univ_nonempty : (univ : Set X).Nonempty) isOpen_univ
  let : Nonempty (countableBasis X) := ⟨⟨V, hV⟩⟩
  obtain ⟨enumerate, henumerate⟩ := exists_surjective_nat (countableBasis X)
  let relations (i : ℕ) := componentRelation ((enumerate i).val)ᶜ
  obtain ⟨O, hOo, hBO⟩ := hBσ.eq_iInter_nat
  let obstacle (i : ℕ) := (O i)ᶜ
  have hBunion : B = ⋃ i, obstacle i := by
    rw [← compl_compl B, hBO, compl_iInter]
  have hBi (i : ℕ) : obstacle i ⊆ B := by
    rw [hBunion]
    exact subset_iUnion obstacle i
  have hBic (i : ℕ) : IsClosed (obstacle i) := (hOo i).isClosed_compl
  have hBin (i : ℕ) : IsNowhereDense (obstacle i) :=
    (hBic i).isNowhereDense_iff.mpr (interior_eq_empty_iff_dense_compl.mpr
      (dense_of_mem_residual (IsMeagre.mono (hBi i) hB)))
  have hRc (i : ℕ) : IsClosed (relations i) :=
    isClosed_componentRelation (isOpen_of_mem_countableBasis (enumerate i).property).isClosed_compl
  have hRs (i : ℕ) (x y : X) (h : (x, y) ∈ relations i) : (y, x) ∈ relations i :=
    componentRelation_symm h
  have hR (i : ℕ) (x : X) : IsNowhereDense {y | (x, y) ∈ relations i} :=
    isNowhereDense_componentRelation hX (enumerate i) x
  have hRi (i : ℕ) : ∀ x ∈ D ∪ T, ∀ y ∈ D ∪ T, (x, y) ∈ relations i → x = y := by
    intro x hx y hy hxy
    apply hInd x hx y hy
    rw [composant_eq_iUnion]
    exact mem_iUnion.mpr ⟨enumerate i, hxy⟩
  obtain ⟨P, hPc, hPperfect, hTP, hPU, hPD, hPi, hPB, hPs⟩ :=
    exists_perfect_relation_extension hD hTc hT hU hTU hBic hBin
      (fun i x hx ↦ hTB ⟨hx.1, hBi i hx.2⟩) hRc hRs hR hRi
  have hPi' : ∀ x ∈ P, ∀ y ∈ P, y ∈ composant x → x = y := by
    intro x hx y hy hxy
    rw [composant_eq_iUnion] at hxy
    obtain ⟨W, hW⟩ := mem_iUnion.mp hxy
    obtain ⟨i, hi⟩ := henumerate W
    exact hPi i x hx y hy (by simpa [relations, hi, componentRelation, composantPiece] using hW)
  have hPs' : IsMeagre (⋃ x ∈ P, composant x) := by
    rw [composantSaturation_eq_iUnion]
    apply isMeagre_iUnion
    intro W
    obtain ⟨i, hi⟩ := henumerate W
    simpa [relations, hi] using (hPs i).isMeagre
  have hPproper : P ≠ univ := by
    obtain ⟨x, hx⟩ := (dense_of_mem_residual hPs').nonempty
    intro he
    apply hx
    exact mem_iUnion₂.mpr ⟨x, he ▸ mem_univ x, mem_composant_self x⟩
  refine ⟨P, hTn.mono hTP, hPc, hPperfect,
    isTotallyDisconnected_of_composant_independent hPc.isClosed hPproper hPi',
    hTP, hPU, hPD, hPi', ?_, hPs', isGδ_compl_composantSaturation hPc⟩
  intro x hx
  rw [hBunion] at hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx.2
  exact hPB i ⟨hx.1, hi⟩

end TopologyByExample.Conj5Cantor
end

/-! ## Prescribing convergent sequences in relative Cantor homeomorphisms -/

noncomputable section
open Set Topology TopologicalSpace Filter Metric
open TopologyByExample.ClopenPatterns
open scoped OnePoint

namespace TopologyByExample.Conj5CantorHomeomorph

/-- A closure point outside a set is the limit of an injective sequence in that set. -/
theorem exists_injective_sequence_tendsto {X : Type*} [MetricSpace X]
    {A : Set X} {x : X} (hx : x ∈ closure A) (hxA : x ∉ A) :
    ∃ a : ℕ → X, Function.Injective a ∧ (∀ n, a n ∈ A) ∧ Tendsto a atTop (𝓝 x) := by
  have step (n : ℕ) (old : ∀ m, m < n → X) :
      ∃ y ∈ A, dist x y < 1 / (n + 1 : ℝ) ∧ ∀ m (hm : m < n), y ≠ old m hm := by
    let F := (range (fun m : Fin n ↦ old m.val m.isLt)) ∩ ({x} : Set X)ᶜ
    have hF : F.Finite := (finite_range _).subset inter_subset_left
    have hxF : x ∉ F := fun h ↦ h.2 rfl
    have hε : 0 < 1 / (n + 1 : ℝ) := by positivity
    obtain ⟨y, hyU, hyA⟩ := mem_closure_iff.mp hx
      (ball x (1 / (n + 1 : ℝ)) ∩ Fᶜ) (isOpen_ball.inter hF.isClosed.isOpen_compl)
      ⟨mem_ball_self hε, hxF⟩
    refine ⟨y, hyA, by simpa [dist_comm] using hyU.1, ?_⟩
    intro m hm he
    apply hyU.2
    refine ⟨⟨⟨m, hm⟩, he.symm⟩, ?_⟩
    intro hyx
    exact hxA (mem_singleton_iff.mp hyx ▸ hyA)
  let a : ℕ → X := Nat.lt_wfRel.wf.fix fun n old ↦ (step n old).choose
  have ha (n : ℕ) : a n ∈ A ∧ dist x (a n) < 1 / (n + 1 : ℝ) ∧
      ∀ m < n, a n ≠ a m := by
    have he : a n = (step n (fun m _ ↦ a m)).choose := WellFounded.fix_eq _ _ n
    rw [he]
    exact (step n (fun m _ ↦ a m)).choose_spec
  refine ⟨a, ?_, fun n ↦ (ha n).1, ?_⟩
  · intro m n he
    rcases lt_trichotomy m n with hlt | heq | hlt
    · exact ((ha n).2.2 m hlt he.symm).elim
    · exact heq
    · exact ((ha m).2.2 n hlt he).elim
  · apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_comm]
    apply lt_trans (ha n).2.1
    apply lt_of_le_of_lt _ hN
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right hn 1

/-- An injective convergent sequence avoiding its limit embeds its one-point compactification. -/
theorem injective_sequenceMap {X : Type*} [TopologicalSpace X]
    {a : ℕ → X} {x : X} (ha : Tendsto a atTop (𝓝 x))
    (hi : Function.Injective a) (hne : ∀ n, a n ≠ x) :
    Function.Injective (OnePoint.continuousMapMkNat a x ha) := by
  intro p q
  refine OnePoint.rec ?_ (fun m ↦ ?_) p <;> clear p
  · refine OnePoint.rec ?_ (fun n ↦ ?_) q
    · exact fun _ ↦ rfl
    · intro h
      exact (hne n h.symm).elim
  · refine OnePoint.rec ?_ (fun n ↦ ?_) q
    · intro h
      exact (hne m h).elim
    · intro h
      exact congrArg (fun n : ℕ ↦ (n : OnePoint ℕ)) (hi h)

/-- A relative Cantor homeomorphism can map two injective convergent sequences term by term. -/
theorem exists_homeomorph_sequences {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y] [ZeroDimensionalSpace X] [ZeroDimensionalSpace Y]
    [PerfectSpace X] [PerfectSpace Y] [Nonempty X] [Nonempty Y]
    {D : Set X} {E : Set Y} (hD : Dense D) (hDc : D.Countable)
    (hE : Dense E) (hEc : E.Countable)
    {a : ℕ → X} {b : ℕ → Y} {x : X} {y : Y}
    (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 y))
    (hai : Function.Injective a) (hbi : Function.Injective b)
    (hax : ∀ n, a n ≠ x) (hby : ∀ n, b n ≠ y)
    (hxy : x ∈ D ↔ y ∈ E) (hab : ∀ n, a n ∈ D ↔ b n ∈ E) :
    ∃ e : X ≃ₜ Y, e x = y ∧ (∀ n, e (a n) = b n) ∧ e '' D = E := by
  let f := OnePoint.continuousMapMkNat a x ha
  let g := OnePoint.continuousMapMkNat b y hb
  let k (z : OnePoint ℕ) := (f z, g z)
  let K := range k
  have hKc : IsCompact K := isCompact_range (f.continuous.prodMk g.continuous)
  have hf : Function.Injective f := injective_sequenceMap ha hai hax
  have hg : Function.Injective g := injective_sequenceMap hb hbi hby
  let : Countable (OnePoint ℕ) := inferInstanceAs (Countable (Option ℕ))
  have hKcount : K.Countable := countable_range k
  let initial : MatchingState D E := {
    graph := K
    compact_graph := hKc
    fst_inj := by
      rintro p ⟨m, rfl⟩ q ⟨n, rfl⟩ hmn
      exact congrArg k (hf hmn)
    snd_inj := by
      rintro p ⟨m, rfl⟩ q ⟨n, rfl⟩ hmn
      exact congrArg k (hg hmn)
    fst_thin := Conj5Cantor.isNowhereDense_of_isCompact_countable
      (hKc.image continuous_fst) (hKcount.image _)
    snd_thin := Conj5Cantor.isNowhereDense_of_isCompact_countable
      (hKc.image continuous_snd) (hKcount.image _)
    dense_agree := by
      rintro p ⟨z, rfl⟩
      exact OnePoint.rec hxy hab z
    pairs := ∅
    finite_pairs := finite_empty
    corresponds := corresponds_empty
    respects := fun _ h ↦ h.elim }
  obtain ⟨e, he, hDE⟩ := exists_homeomorph_of_matchingState hD hDc hE hEc initial
  exact ⟨e, he (k ∞) (mem_range_self _),
    fun n ↦ he (k (n : OnePoint ℕ)) (mem_range_self _), hDE⟩

end TopologyByExample.Conj5CantorHomeomorph
end

/-! ## Orienting a Cantor parametrization at a prescribed port -/

noncomputable section
open Set Topology TopologicalSpace Filter Metric

namespace TopologyByExample.Conj5CantorCenters

open MillerPlane Conj5CantorHomeomorph

/-- Every dense Cantor set accumulates from the left at each regular coordinate. -/
theorem mem_closure_left_dense {D : Set cantorSet} (hD : Dense D)
    {x : cantorSet} (hx : x ∉ exceptionalCoordinates) :
    x ∈ closure (D ∩ {z | (z : ℝ) < (x : ℝ)}) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨z, hz⟩ := exists_cantor_between_left hx (by linarith : (x : ℝ) - ε < x)
  let U : Set cantorSet := (Subtype.val : cantorSet → ℝ) ⁻¹' Ioo ((x : ℝ) - ε) x
  have hU : IsOpen U := isOpen_Ioo.preimage continuous_subtype_val
  obtain ⟨y, hyU, hyD⟩ := hD.inter_open_nonempty U hU ⟨z, hz⟩
  refine ⟨y, ⟨hyD, hyU.2⟩, ?_⟩
  change dist (x : ℝ) y < ε
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hyU.2)]
  linarith [hyU.1]

/-- A dense set supplies an injective left-approaching sequence at every regular coordinate. -/
theorem exists_left_sequence {D : Set cantorSet} (hD : Dense D)
    {x : cantorSet} (hx : x ∉ exceptionalCoordinates) :
    ∃ a : ℕ → cantorSet, Function.Injective a ∧
      (∀ n, a n ∈ D ∧ (a n : ℝ) < (x : ℝ)) ∧ Tendsto a atTop (𝓝 x) := by
  exact exists_injective_sequence_tendsto (mem_closure_left_dense hD hx)
    (fun h ↦ lt_irrefl (x : ℝ) h.2)

/-- The ternary Cantor set, as a space, has no isolated points. -/
theorem cantor_perfectSpace : PerfectSpace cantorSet := by
  constructor
  rw [preperfect_iff_nhds]
  intro x _ U hU
  obtain ⟨V, hVU, hVo, hxV⟩ := _root_.mem_nhds_iff.mp hU
  obtain ⟨y, hyV, hyx⟩ := exists_cantor_point_avoiding_countable
    (countable_singleton x) hVo ⟨x, hxV⟩
  exact ⟨y, ⟨hVU hyV, mem_univ _⟩, hyx⟩

/-- A prescribed dense-set accumulation can be approached from the left in the source Cantor set. -/
theorem exists_homeomorph_with_left_sequence {Y : Type*} [MetricSpace Y]
    [CompactSpace Y] [ZeroDimensionalSpace Y] [PerfectSpace Y] [Nonempty Y]
    {D : Set cantorSet} {E A : Set Y} (hD : Dense D) (hDc : D.Countable)
    (hE : Dense E) (hEc : E.Countable) {x : cantorSet} {y : Y}
    (hx : x ∉ exceptionalCoordinates) (hxD : x ∈ D) (hyE : y ∈ E)
    (hy : y ∈ closure A) (hyA : y ∉ A) (hAE : A ⊆ E) :
    ∃ (e : cantorSet ≃ₜ Y) (a : ℕ → cantorSet), e x = y ∧ e '' D = E ∧
      Function.Injective a ∧ (∀ n, a n ∈ D ∧ (a n : ℝ) < (x : ℝ) ∧ e (a n) ∈ A) ∧
      Tendsto a atTop (𝓝 x) := by
  let : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  let : TotallyDisconnectedSpace cantorSet :=
    totallyDisconnectedSpace_subtype_iff.mpr
      BernsteinMeagreReservoir.totallyDisconnected_cantorSet
  let : PerfectSpace cantorSet := cantor_perfectSpace
  let : Nonempty cantorSet := ⟨x⟩
  obtain ⟨a, hai, haD, ha⟩ := exists_left_sequence hD hx
  obtain ⟨b, hbi, hbA, hb⟩ := exists_injective_sequence_tendsto hy hyA
  have hax (n : ℕ) : a n ≠ x := by
    intro he
    exact lt_irrefl (x : ℝ) (he ▸ (haD n).2)
  have hby (n : ℕ) : b n ≠ y := fun he ↦ hyA (he ▸ hbA n)
  obtain ⟨e, hex, hea, heD⟩ := exists_homeomorph_sequences hD hDc hE hEc
    ha hb hai hbi hax hby ⟨fun _ ↦ hyE, fun _ ↦ hxD⟩
    (fun n ↦ ⟨fun _ ↦ hAE (hbA n), fun _ ↦ (haD n).1⟩)
  refine ⟨e, a, hex, heD, hai, fun n ↦ ⟨(haD n).1, (haD n).2, ?_⟩, ha⟩
  rw [hea n]
  exact hbA n

end TopologyByExample.Conj5CantorCenters
end

/-! ## Transfer from a carrier with a common connected-set core -/

section
open Set Topology Function

namespace TopologyByExample

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]

omit [TopologicalSpace M] in
/-- A nondegenerate connected set has nondegenerate image under a continuous map
whose fibers are totally disconnected. -/
theorem not_subsingleton_image_of_totallyDisconnected_fibers {f : X → M}
    (hf : ∀ m, IsTotallyDisconnected (f ⁻¹' {m})) {A : Set X}
    (hA : IsPreconnected A) (hAn : ¬A.Subsingleton) : ¬(f '' A).Subsingleton := by
  intro h
  obtain ⟨x, hx, y, hy, hxy⟩ := not_subsingleton_iff.mp hAn
  have hsub : A ⊆ f ⁻¹' {f x} := by
    intro z hz
    exact h (mem_image_of_mem f hz) (mem_image_of_mem f hx)
  exact hxy (hf (f x) A hsub hA hx hy)

/-- A light map transfers pairwise intersection of connected sets when the
intersection occurs over singleton fibers. -/
theorem biconnectedSpace_of_core_intersection [PreconnectedSpace X] {f : X → M}
    (hcont : Continuous f) (hf : ∀ m, IsTotallyDisconnected (f ⁻¹' {m}))
    (D : Set M) (hD : ∀ m ∈ D, (f ⁻¹' {m}).Subsingleton)
    (hinter : ∀ A B : Set M, IsPreconnected A → IsPreconnected B →
      ¬A.Subsingleton → ¬B.Subsingleton → (A ∩ B ∩ D).Nonempty) :
    BiconnectedSpace X where
  partition_subsingleton A B hA hB hdis _ := by
    by_cases hAn : A.Subsingleton
    · exact Or.inl hAn
    by_cases hBn : B.Subsingleton
    · exact Or.inr hBn
    obtain ⟨m, ⟨⟨x, hx, hxm⟩, ⟨y, hy, hym⟩⟩, hmD⟩ :=
      hinter (f '' A) (f '' B) (hA.image f hcont.continuousOn)
        (hB.image f hcont.continuousOn)
        (not_subsingleton_image_of_totallyDisconnected_fibers hf hA hAn)
        (not_subsingleton_image_of_totallyDisconnected_fibers hf hB hBn)
    have hxy : x = y := hD m hmD hxm hym
    exact False.elim (disjoint_left.mp hdis hx (hxy ▸ hy))

/-- An infinite space with preconnected punctures has no dispersion point. -/
theorem not_hasDispersionPoint_of_preconnected_punctures [Infinite X]
    (h : ∀ x : X, IsPreconnected ({x}ᶜ : Set X)) : ¬HasDispersionPoint X := by
  intro hd
  obtain ⟨x, hx⟩ := hd.exists_point
  exact (finite_singleton x).infinite_compl (hx _ subset_rfl (h x)).finite

end TopologyByExample
end

/-! ## Avoiding closed sets with thin vertical sections -/

noncomputable section
open Set Topology TopologicalSpace

namespace TopologyByExample.MillerGraphs

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [ZeroDimensionalSpace X] [T1Space X]

/-- A finite clopen partition turns compatible local constant choices into a continuous map. -/
theorem exists_map_of_local_choices (f : C(X, ℝ)) (F : Finset (X × ℝ))
    (E : Set (X × ℝ)) (hE : IsClosed E) {ε : ℝ} (hε : 0 < ε)
    (hy : ∀ x : X, ∃ y : ℝ, dist y (f x) < ε ∧ (x, y) ∉ E ∧
      ∀ p ∈ F, p.1 = x → y = p.2) :
    ∃ g : C(X, ℝ), dist g f < ε ∧ (∀ x, (x, g x) ∉ E) ∧
      ∀ p ∈ F, g p.1 = p.2 := by
  classical
  choose y hyd hyE hyp using hy
  let A (x : X) : Set X :=
    Prod.fst '' {p : X × ℝ | p ∈ F ∧ y x ≠ p.2}
  have hAc (x : X) : IsClosed (A x) :=
    ((show {p : X × ℝ | p ∈ F ∧ y x ≠ p.2}.Finite from
      F.finite_toSet.subset fun _ h ↦ h.1).image Prod.fst).isClosed
  have hxA (x : X) : x ∉ A x := by
    rintro ⟨p, ⟨hp, hpy⟩, hpx⟩
    exact hpy (hyp x p hp hpx)
  let V (x : X) : Set X :=
    {z | (z, y x) ∉ E} ∩ {z | dist (y x) (f z) < ε} ∩ (A x)ᶜ
  have hVo (x : X) : IsOpen (V x) :=
    ((hE.isOpen_compl.preimage (continuous_id.prodMk continuous_const)).inter
      (isOpen_lt (continuous_const.dist f.continuous) continuous_const)).inter
        (hAc x).isOpen_compl
  have hxV (x : X) : x ∈ V x := ⟨⟨hyE x, hyd x⟩, hxA x⟩
  choose U hUc hxU hUV using fun x ↦ exists_isClopen_mem_of_isOpen (hVo x) (hxV x)
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover U (fun x ↦ (hUc x).isOpen)
    (fun x _ ↦ mem_iUnion.mpr ⟨x, hxU x⟩)
  let D : I → Set X := fun i ↦ U i
  obtain ⟨C, hCc, _, hCD, hcover, hdis⟩ := exists_clopen_partition_of_clopen_cover
    (Z := fun _ : I ↦ (∅ : Set X)) (D := D) (fun _ ↦ isClosed_empty)
    (fun i ↦ hUc i) (fun _ ↦ empty_subset _)
    (by intro i hi j hj hij; simp)
  have hcont (i : I) : Continuous ((C i).indicator (fun _ ↦ y i)) :=
    (hCc i).continuous_indicator continuous_const
  let g : C(X, ℝ) := ⟨fun x ↦ ∑ i : I, (C i).indicator (fun _ ↦ y i) x,
    by fun_prop⟩
  have hchoose (x : X) : ∃ i : I, x ∈ C i := by
    have hx : x ∈ ⋃ i : I, D i := by
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hI (mem_univ x))
      exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
    exact mem_iUnion.mp (hcover hx)
  have hvalue (x : X) (i : I) (hxi : x ∈ C i) : g x = y i := by
    change (∑ j : I, (C j).indicator (fun _ ↦ y j) x) = y i
    rw [Finset.sum_eq_single i]
    · exact indicator_of_mem hxi _
    · intro j _ hji
      apply indicator_of_notMem
      intro hxj
      exact Set.disjoint_left.mp (hdis (mem_univ j) (mem_univ i) hji) hxj hxi
    · simp
  refine ⟨g, (ContinuousMap.dist_lt_iff hε).mpr ?_, ?_, ?_⟩
  · intro x
    obtain ⟨i, hxi⟩ := hchoose x
    rw [hvalue x i hxi]
    exact (hUV i (hCD i hxi)).1.2
  · intro x
    obtain ⟨i, hxi⟩ := hchoose x
    rw [hvalue x i hxi]
    exact (hUV i (hCD i hxi)).1.1
  · intro p hp
    obtain ⟨i, hpi⟩ := hchoose p.1
    rw [hvalue p.1 i hpi]
    by_contra hne
    exact (hUV i (hCD i hpi)).2 ⟨p, ⟨hp, hne⟩, rfl⟩

/-- A thin closed obstacle can be avoided while preserving finitely many safe graph points. -/
theorem exists_pinned_avoid_closed (f : C(X, ℝ)) (F : Finset (X × ℝ))
    (hF : ∀ p ∈ F, f p.1 = p.2) (E : Set (X × ℝ)) (hE : IsClosed E)
    (hthin : ∀ x : X, IsNowhereDense {y : ℝ | (x, y) ∈ E})
    (hFE : ∀ p ∈ F, p ∉ E) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C(X, ℝ), dist g f < ε ∧ (∀ x, (x, g x) ∉ E) ∧
      ∀ p ∈ F, g p.1 = p.2 := by
  apply exists_map_of_local_choices f F E hE hε
  intro x
  by_cases hx : ∃ p ∈ F, p.1 = x
  · obtain ⟨p, hp, hpx⟩ := hx
    refine ⟨f x, by simpa using hε, ?_, ?_⟩
    · simpa only [← hpx, hF p hp, Prod.eta] using hFE p hp
    · intro q hq hqx
      simpa only [← hqx] using hF q hq
  · have hc : IsClosed {y : ℝ | (x, y) ∈ E} :=
      hE.preimage (continuous_const.prodMk continuous_id)
    have hd : Dense {y : ℝ | (x, y) ∉ E} :=
      interior_eq_empty_iff_dense_compl.mp (hc.isNowhereDense_iff.mp (hthin x))
    obtain ⟨y, hyb, hyE⟩ := hd.inter_open_nonempty (Metric.ball (f x) ε)
      Metric.isOpen_ball ⟨f x, by simpa using hε⟩
    exact ⟨y, hyb, hyE, fun p hp hpx ↦ False.elim (hx ⟨p, hp, hpx⟩)⟩

omit [CompactSpace X] [ZeroDimensionalSpace X] [T1Space X] in
/-- Dense complements of all vertical sections give a dense complement in the product. -/
theorem dense_compl_of_dense_sections (E : Set (X × ℝ))
    (hE : ∀ x : X, Dense {y : ℝ | (x, y) ∉ E}) : Dense Eᶜ := by
  rintro ⟨x, y⟩
  have hc : Continuous (fun z : ℝ ↦ (x, z)) := continuous_const.prodMk continuous_id
  apply closure_mono (show (fun z : ℝ ↦ (x, z)) '' {z | (x, z) ∉ E} ⊆ Eᶜ from ?_)
    (mem_closure_image hc.continuousAt (hE x y))
  rintro _ ⟨z, hz, rfl⟩
  exact hz

omit [CompactSpace X] [ZeroDimensionalSpace X] [T1Space X] in
/-- A dense set remains dense after deleting a closed set with nowhere-dense sections. -/
theorem dense_sdiff_of_thin_closed {T E : Set (X × ℝ)} (hT : Dense T) (hE : IsClosed E)
    (hthin : ∀ x : X, IsNowhereDense {y : ℝ | (x, y) ∈ E}) : Dense (T \ E) := by
  have hd : Dense Eᶜ := dense_compl_of_dense_sections E fun x ↦
    interior_eq_empty_iff_dense_compl.mp
      ((hE.preimage (continuous_const.prodMk continuous_id)).isNowhereDense_iff.mp (hthin x))
  exact hT.inter_of_isOpen_right hd hE.isOpen_compl

omit [ZeroDimensionalSpace X] [T1Space X] in
/-- Avoidance of a closed obstacle by a graph has a positive uniform stability margin. -/
theorem exists_avoidance_radius (f : C(X, ℝ)) (E : Set (X × ℝ))
    (hE : IsClosed E) (hf : ∀ x, (x, f x) ∉ E) :
    ∃ r : ℝ, 0 < r ∧ ∀ g : C(X, ℝ), dist g f ≤ 2 * r → ∀ x, (x, g x) ∉ E := by
  have he : ∀ᶠ g : C(X, ℝ) in 𝓝 f, ∀ x, (x, g x) ∉ E := by
    have h := isCompact_univ.eventually_forall_of_forall_eventually
      (x₀ := f) (P := fun g x ↦ (x, g x) ∉ E) fun x _ ↦ ?_
    · simpa only [mem_univ, forall_true_left] using h
    · have hc : Continuous (fun p : C(X, ℝ) × X ↦ (p.2, p.1 p.2)) :=
        continuous_snd.prodMk continuous_eval
      exact (hE.isOpen_compl.preimage hc).mem_nhds (hf x)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨δ / 4, by positivity, ?_⟩
  intro g hg
  exact hsub (show dist g f < δ by linarith)

/-- A dense-set hit can reuse an old pin, even when the old pins lie outside the new dense set. -/
theorem exists_pinned_hit_or_old (T : Set (X × ℝ)) (hT : Dense T) (f : C(X, ℝ))
    (F : Finset (X × ℝ)) (hF : ∀ p ∈ F, f p.1 = p.2)
    {U : Set X} (hU : IsOpen U) (hUne : U.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C(X, ℝ), ∃ p, (p ∈ F ∨ p ∈ T) ∧ p.1 ∈ U ∧ g p.1 = p.2 ∧
      dist g f < ε ∧ ∀ q ∈ F, g q.1 = q.2 := by
  classical
  by_cases hp : ∃ p ∈ F, p.1 ∈ U
  · obtain ⟨p, hpF, hpU⟩ := hp
    exact ⟨f, p, Or.inl hpF, hpU, hF p hpF, by simpa using hε, hF⟩
  · let V : Set (X × ℝ) := {p | p.1 ∈ U ∧ dist p.2 (f p.1) < ε}
    have hVo : IsOpen V := (hU.preimage continuous_fst).inter
      (isOpen_lt (continuous_snd.dist (f.continuous.comp continuous_fst)) continuous_const)
    obtain ⟨x, hx⟩ := hUne
    have hVne : V.Nonempty := ⟨(x, f x), hx, by simpa using hε⟩
    obtain ⟨p, hpV, hpT⟩ := hT.inter_open_nonempty V hVo hVne
    have hnew : ∀ q ∈ F, q.1 ≠ p.1 := by
      intro q hq he
      exact hp ⟨q, hq, he ▸ hpV.1⟩
    obtain ⟨g, hgdist, hgp, hgF⟩ := exists_pinned_modification f F hε hnew hpV.2
    exact ⟨g, p, Or.inr hpT, hpV.1, hgp, hgdist,
      fun q hq ↦ (hgF q hq).trans (hF q hq)⟩

end TopologyByExample.MillerGraphs
end

/-! ## Finite stages for avoidance of countably many compact obstacles -/

noncomputable section
open Set Topology TopologicalSpace

namespace TopologyByExample.MillerGraphs

variable {X : Type*} [MetricSpace X]

/-- The part of an obstacle separated from the bases of finitely many exceptional pins. -/
def protectedObstacle (E : Set (X × ℝ)) (F : Finset (X × ℝ)) (n : ℕ) : Set (X × ℝ) :=
  E ∩ {p | ∀ q ∈ F, 1 / ((n : ℝ) + 1) ≤ dist p.1 q.1}

/-- Restricted obstacles are closed. -/
theorem isClosed_protectedObstacle {E : Set (X × ℝ)} (hE : IsClosed E)
    (F : Finset (X × ℝ)) (n : ℕ) : IsClosed (protectedObstacle E F n) := by
  unfold protectedObstacle
  simp only [ofPred_forall]
  exact hE.inter (isClosed_iInter fun q ↦ isClosed_iInter fun _ ↦
    isClosed_le continuous_const (continuous_fst.dist continuous_const))

/-- Restriction preserves thin vertical sections. -/
theorem nowhereDense_protectedObstacle {E : Set (X × ℝ)}
    (hE : ∀ x : X, IsNowhereDense {y : ℝ | (x, y) ∈ E})
    (F : Finset (X × ℝ)) (n : ℕ) (x : X) :
    IsNowhereDense {y : ℝ | (x, y) ∈ protectedObstacle E F n} :=
  (hE x).mono fun _ h ↦ h.1

/-- An exceptional pin is absent from its restricted obstacle. -/
theorem notMem_protectedObstacle_of_mem {E : Set (X × ℝ)} {F : Finset (X × ℝ)}
    {p : X × ℝ} (hp : p ∈ F) (n : ℕ) : p ∉ protectedObstacle E F n := by
  intro h
  have hn : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hh := h.2 p hp
  simp only [dist_self] at hh
  exact (not_le_of_gt hn) hh

/-- A finite prefix of a family of obstacles. -/
def obstacleUnion (E : ℕ → Set (X × ℝ)) (n : ℕ) : Set (X × ℝ) :=
  ⋃ j : Fin (n + 1), E j

/-- Finite unions of closed obstacles are closed. -/
theorem isClosed_obstacleUnion {E : ℕ → Set (X × ℝ)} (hE : ∀ j, IsClosed (E j))
    (n : ℕ) : IsClosed (obstacleUnion E n) :=
  isClosed_iUnion_of_finite fun j ↦ hE j

omit [MetricSpace X] in
/-- Finite unions of obstacles with thin sections still have thin sections. -/
theorem nowhereDense_obstacleUnion {E : ℕ → Set (X × ℝ)}
    (hE : ∀ j (x : X), IsNowhereDense {y : ℝ | (x, y) ∈ E j}) (n : ℕ) (x : X) :
    IsNowhereDense {y : ℝ | (x, y) ∈ obstacleUnion E n} := by
  simpa only [obstacleUnion, mem_iUnion, ofPred_exists] using
    IsNowhereDense.iUnion (fun j : Fin (n + 1) ↦ hE j x)

variable [CompactSpace X]

/-- A graph stage retains exact pins, finite exception lists, and a stable protected region. -/
structure CompactStage (T : Set (X × ℝ)) (E : ℕ → Set (X × ℝ)) (n : ℕ) where
  /-- The continuous graph function. -/
  map : C(X, ℝ)
  /-- Exact graph points retained forever. -/
  pins : Finset (X × ℝ)
  /-- All pins belong to the dense interpolation set. -/
  pins_mem : ∀ p ∈ pins, p ∈ T
  /-- The graph passes through every pin. -/
  pins_eq : ∀ p ∈ pins, map p.1 = p.2
  /-- Finite lists of pins exempted when an obstacle is registered. -/
  exceptions : ℕ → Finset (X × ℝ)
  /-- Every registered exception is retained as a pin. -/
  exceptions_subset : ∀ j, j ≤ n → exceptions j ⊆ pins
  /-- All pins added after registration avoid the full obstacle. -/
  pins_safe : ∀ j, j ≤ n → ∀ p ∈ pins, p ∈ exceptions j ∨ p ∉ E j
  /-- Retained positive uniform tail radii. -/
  radius : ℕ → ℝ
  /-- Every tail radius is positive. -/
  radius_pos : ∀ i, 0 < radius i
  /-- A ball about the current graph avoids the finitely many protected obstacles. -/
  avoids : ∀ g : C(X, ℝ), dist g map ≤ 2 * radius n → ∀ j, j ≤ n →
    ∀ x, (x, g x) ∉ protectedObstacle (E j) (exceptions j) n

variable [ZeroDimensionalSpace X]

/-- An initial stage starts close to a prescribed graph and has no exceptional pins. -/
theorem exists_initial_compactStage (T : Set (X × ℝ)) (E : ℕ → Set (X × ℝ))
    (hE : ∀ j, IsClosed (E j))
    (hthin : ∀ j (x : X), IsNowhereDense {y : ℝ | (x, y) ∈ E j})
    (f : C(X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : CompactStage T E 0, dist P.map f + P.radius 0 < ε := by
  classical
  obtain ⟨g, hgf, hgE, _⟩ := exists_pinned_avoid_closed f ∅ (by simp) (E 0)
    (hE 0) (hthin 0) (by simp) (half_pos hε)
  obtain ⟨δ, hδ, hgδ⟩ := exists_avoidance_radius g (E 0) (hE 0) hgE
  let r := min δ (ε / 4)
  have hr : 0 < r := lt_min hδ (by positivity)
  refine ⟨{ map := g
            pins := ∅
            pins_mem := by simp
            pins_eq := by simp
            exceptions := fun _ ↦ ∅
            exceptions_subset := by simp
            pins_safe := by simp
            radius := fun _ ↦ r
            radius_pos := fun _ ↦ hr
            avoids := ?_ }, ?_⟩
  · intro h hh j hj x hx
    have hj0 : j = 0 := by omega
    subst j
    exact hgδ h (hh.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))) x hx.1
  · change dist g f + r < ε
    have := min_le_right δ (ε / 4)
    dsimp [r]
    linarith

/-- A stage extension registers one obstacle, inserts one hit, and protects all current annuli. -/
theorem exists_next_compactStage (T : Set (X × ℝ)) (hT : Dense T)
    (E : ℕ → Set (X × ℝ)) (hE : ∀ j, IsClosed (E j))
    (hthin : ∀ j (x : X), IsNowhereDense {y : ℝ | (x, y) ∈ E j})
    (n : ℕ) (P : CompactStage T E n) {U : Set X}
    (hU : IsOpen U) (hUne : U.Nonempty) :
    ∃ Q : CompactStage T E (n + 1),
      (∀ i, i ≤ n → Q.radius i = P.radius i) ∧
      (∀ i, i ≤ n → Q.exceptions i = P.exceptions i) ∧ P.pins ⊆ Q.pins ∧
      (∀ i, i ≤ n → dist P.map Q.map ≤ P.radius i / 2 / 2 ^ n) ∧
      ∃ p ∈ Q.pins, p.1 ∈ U := by
  classical
  let δ : Fin (n + 1) → ℝ := fun i ↦ P.radius i / 2 / 2 ^ n
  have hδ (i : Fin (n + 1)) : 0 < δ i := by
    have := P.radius_pos i
    dsimp [δ]
    positivity
  let η : ℝ := Finset.univ.inf' Finset.univ_nonempty δ
  have hη : 0 < η := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hδ i
  let T' := T \ obstacleUnion E (n + 1)
  have hT' : Dense T' := dense_sdiff_of_thin_closed hT
    (isClosed_obstacleUnion hE (n + 1)) (nowhereDense_obstacleUnion hthin (n + 1))
  obtain ⟨u, p, hp, hpU, hup, huP, huF⟩ := exists_pinned_hit_or_old T' hT'
    P.map P.pins P.pins_eq hU hUne (half_pos hη)
  let G := insert p P.pins
  let A := Function.update P.exceptions (n + 1) P.pins
  have hGT : ∀ q ∈ G, q ∈ T := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hp.elim (P.pins_mem q) (fun h ↦ h.1)
    · exact P.pins_mem q hq
  have huG : ∀ q ∈ G, u q.1 = q.2 := by
    intro q hq
    exact (Finset.mem_insert.mp hq).elim (fun h ↦ h ▸ hup) (huF q)
  have hOldSafe (j : ℕ) (hj : j ≤ n + 1) (q : X × ℝ) (hq : q ∈ P.pins) :
      q ∈ A j ∨ q ∉ E j := by
    by_cases he : j = n + 1
    · left
      simpa only [A, he, Function.update_self] using hq
    · simpa only [A, Function.update_of_ne he] using P.pins_safe j (by omega) q hq
  have hSafe (j : ℕ) (hj : j ≤ n + 1) (q : X × ℝ) (hq : q ∈ G) :
      q ∈ A j ∨ q ∉ E j := by
    rcases Finset.mem_insert.mp hq with rfl | hq
    · rcases hp with hp | hp
      · exact hOldSafe j hj q hp
      · right
        intro hpe
        exact hp.2 (mem_iUnion.mpr ⟨⟨j, by omega⟩, hpe⟩)
    · exact hOldSafe j hj q hq
  let B := obstacleUnion (fun j ↦ protectedObstacle (E j) (A j) (n + 1)) (n + 1)
  have hBc : IsClosed B := isClosed_obstacleUnion
    (fun j ↦ isClosed_protectedObstacle (hE j) (A j) (n + 1)) (n + 1)
  have hBt (x : X) : IsNowhereDense {y : ℝ | (x, y) ∈ B} :=
    nowhereDense_obstacleUnion
      (fun j ↦ nowhereDense_protectedObstacle (hthin j) (A j) (n + 1)) (n + 1) x
  have hGB : ∀ q ∈ G, q ∉ B := by
    intro q hq hqB
    obtain ⟨j, hj⟩ := mem_iUnion.mp hqB
    rcases hSafe j (by omega) q hq with hqA | hqE
    · exact notMem_protectedObstacle_of_mem hqA (n + 1) hj
    · exact hqE hj.1
  obtain ⟨g, hgu, hgB, hgG⟩ := exists_pinned_avoid_closed u G huG B hBc hBt hGB
    (half_pos hη)
  have hgP : dist g P.map < η := (dist_triangle g u P.map).trans_lt (by linarith)
  obtain ⟨r, hr, hrg⟩ := exists_avoidance_radius g B hBc hgB
  let Q : CompactStage T E (n + 1) :=
    { map := g
      pins := G
      pins_mem := hGT
      pins_eq := hgG
      exceptions := A
      exceptions_subset := by
        intro j hj
        by_cases he : j = n + 1
        · simpa only [A, he, Function.update_self] using Finset.subset_insert p P.pins
        · simpa only [A, Function.update_of_ne he] using
            (P.exceptions_subset j (by omega)).trans (Finset.subset_insert p P.pins)
      pins_safe := hSafe
      radius := Function.update P.radius (n + 1) r
      radius_pos := by
        intro i
        by_cases hi : i = n + 1
        · simpa only [hi, Function.update_self] using hr
        · simpa only [Function.update_of_ne hi] using P.radius_pos i
      avoids := by
        intro h hh j hj x hx
        apply hrg h (by simpa only [Function.update_self] using hh) x
        exact mem_iUnion.mpr ⟨⟨j, by omega⟩, hx⟩ }
  refine ⟨Q, (fun i hi ↦ Function.update_of_ne (by omega) _ _),
    (fun i hi ↦ Function.update_of_ne (by omega) _ _), Finset.subset_insert _ _, ?_, ?_⟩
  · intro i hi
    rw [dist_comm]
    exact hgP.le.trans (Finset.inf'_le δ (Finset.mem_univ (⟨i, by omega⟩ : Fin (n + 1))))
  · exact ⟨p, Finset.mem_insert_self _ _, hpU⟩

end TopologyByExample.MillerGraphs
end

/-! ## Graph fusion with finite intersections with closed obstacles -/

noncomputable section
open Set Topology TopologicalSpace Filter

namespace TopologyByExample.MillerGraphs

variable {X : Type*} [MetricSpace X] [CompactSpace X] [ZeroDimensionalSpace X]

/-- A graph can meet each thin closed obstacle in finitely many exact interpolation points. -/
theorem exists_compact_graph_of_sequences (T : Set (X × ℝ)) (hT : Dense T)
    (E : ℕ → Set (X × ℝ)) (hE : ∀ j, IsClosed (E j))
    (hthin : ∀ j (x : X), IsNowhereDense {y : ℝ | (x, y) ∈ E j})
    (U : ℕ → Set X) (hU : ∀ n, IsOpen (U n)) (hUne : ∀ n, (U n).Nonempty)
    (f : C(X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C(X, ℝ), dist g f < ε ∧
      (∀ j, ∃ F : Finset (X × ℝ), (∀ p ∈ F, p ∈ T) ∧
        ∀ x, (x, g x) ∈ E j → (x, g x) ∈ F) ∧
      ∀ n, ∃ x ∈ U n, (x, g x) ∈ T := by
  classical
  obtain ⟨P₀, hP₀⟩ := exists_initial_compactStage T E hE hthin f hε
  choose next hradius hexceptions hpins hstep hhit using fun n (P : CompactStage T E n) ↦
    exists_next_compactStage T hT E hE hthin n P (hU n) (hUne n)
  let P : (n : ℕ) → CompactStage T E n := Nat.rec P₀ next
  let r : ℕ → ℝ := fun i ↦ (P i).radius i
  let u : ℕ → C(X, ℝ) := fun n ↦ (P n).map
  have rpos (i : ℕ) : 0 < r i := (P i).radius_pos i
  have radius_eq (i n : ℕ) (hin : i ≤ n) : (P n).radius i = r i := by
    induction n with
    | zero =>
      have hi : i = 0 := by omega
      subst i
      rfl
    | succ n ih =>
      by_cases he : i = n + 1
      · subst i
        rfl
      · have hn : i ≤ n := by omega
        exact (hradius n (P n) i hn).trans (ih hn)
  have exceptions_eq (i n : ℕ) (hin : i ≤ n) :
      (P n).exceptions i = (P i).exceptions i := by
    induction n with
    | zero =>
      have hi : i = 0 := by omega
      subst i
      rfl
    | succ n ih =>
      by_cases he : i = n + 1
      · subst i
        rfl
      · have hn : i ≤ n := by omega
        exact (hexceptions n (P n) i hn).trans (ih hn)
  have hbound (i n : ℕ) (hin : i ≤ n) : dist (u n) (u (n + 1)) ≤ r i / 2 / 2 ^ n := by
    have h := hstep n (P n) i hin
    rw [radius_eq i n hin] at h
    exact h
  have hcauchy : CauchySeq u := cauchySeq_of_le_geometric_two (C := r 0)
    (fun n ↦ hbound 0 n (Nat.zero_le n))
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hcauchy
  have herror (i : ℕ) : dist (u i) g ≤ r i := by
    let v : ℕ → C(X, ℝ) := fun n ↦ u (max i n)
    have hvs (n : ℕ) : dist (v n) (v (n + 1)) ≤ r i / 2 / 2 ^ n := by
      have hr := rpos i
      by_cases hin : i ≤ n
      · simpa only [v, max_eq_right hin, max_eq_right (show i ≤ n + 1 by omega)]
          using hbound i n hin
      · simp only [v, max_eq_left (show n ≤ i by omega),
          max_eq_left (show n + 1 ≤ i by omega), dist_self]
        positivity
    have heq : v =ᶠ[atTop] u := by
      filter_upwards [eventually_ge_atTop i] with n hn
      exact congrArg u (max_eq_right hn)
    have hv : Tendsto v atTop (𝓝 g) := hg.congr' heq.symm
    have hb := dist_le_of_le_geometric_two_of_tendsto₀ (C := r i) hvs hv
    simpa only [v, max_eq_left (Nat.zero_le i)] using hb
  have hretained {i j : ℕ} (hij : i ≤ j) : (P i).pins ⊆ (P j).pins := by
    induction j, hij using Nat.le_induction with
    | base => exact Finset.Subset.refl _
    | succ j hij ih => exact ih.trans (hpins j (P j))
  have hpersistent (i : ℕ) (p : X × ℝ) (hp : p ∈ (P i).pins) : g p.1 = p.2 := by
    have heq : (fun n ↦ u n p.1) =ᶠ[atTop] (fun _ ↦ p.2) := by
      filter_upwards [eventually_ge_atTop i] with n hn
      exact (P n).pins_eq p (hretained hn hp)
    have hlim : Tendsto (fun n ↦ u n p.1) atTop (𝓝 (g p.1)) :=
      (continuous_eval_const p.1).continuousAt.tendsto.comp hg
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' heq.symm)
  refine ⟨g, ?_, ?_, ?_⟩
  · have he := herror 0
    have ht := dist_triangle g (u 0) f
    rw [dist_comm g (u 0)] at ht
    change dist P₀.map f + r 0 < ε at hP₀
    change dist (u 0) f + r 0 < ε at hP₀
    linarith
  · intro j
    let F := (P j).exceptions j
    have hFp (p : X × ℝ) (hp : p ∈ F) : p ∈ (P j).pins :=
      (P j).exceptions_subset j le_rfl hp
    refine ⟨F, fun p hp ↦ (P j).pins_mem p (hFp p hp), ?_⟩
    intro x hxE
    by_contra hxF
    have hdist (p : X × ℝ) (hp : p ∈ F) : 0 < dist x p.1 := by
      apply dist_pos.mpr
      intro he
      have hgy := hpersistent j p (hFp p hp)
      have hpEq : (x, g x) = p := Prod.ext he (by simpa only [he] using hgy)
      exact hxF (hpEq.symm ▸ hp)
    have hev : ∀ᶠ n : ℕ in atTop, ∀ p ∈ F, 1 / ((n : ℝ) + 1) < dist x p.1 := by
      rw [eventually_all_finset]
      intro p hp
      exact tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (hdist p hp))
    obtain ⟨n, hn, hnp⟩ := (eventually_ge_atTop j |>.and hev).exists
    have hr := rpos n
    have hgr : dist g (P n).map ≤ 2 * (P n).radius n := by
      have hh := herror n
      rw [dist_comm] at hh
      change dist g (P n).map ≤ r n at hh
      change dist g (P n).map ≤ 2 * r n
      linarith
    apply (P n).avoids g hgr j hn x
    refine ⟨hxE, ?_⟩
    intro p hp
    rw [exceptions_eq j n hn] at hp
    exact (hnp p hp).le
  · intro n
    obtain ⟨p, hp, hpU⟩ := hhit n (P n)
    refine ⟨p.1, hpU, ?_⟩
    rw [hpersistent (n + 1) p hp]
    exact (P (n + 1)).pins_mem p hp

end TopologyByExample.MillerGraphs
end

/-! ## Dense-trace graphs with finite obstacle intersections -/

noncomputable section
open Set Topology TopologicalSpace

namespace TopologyByExample.MillerGraphs

variable {X : Type*} [MetricSpace X] [CompactSpace X] [ZeroDimensionalSpace X]
    [SecondCountableTopology X] [Nonempty X]

/-- A continuous graph with dense prescribed trace meets each thin closed obstacle finitely. -/
theorem exists_dense_compact_graph (T : Set (X × ℝ)) (hT : Dense T)
    (E : ℕ → Set (X × ℝ)) (hE : ∀ j, IsClosed (E j))
    (hthin : ∀ j (x : X), IsNowhereDense {y : ℝ | (x, y) ∈ E j})
    (f : C(X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C(X, ℝ), dist g f < ε ∧
      (∀ j, ∃ F : Finset (X × ℝ), (∀ p ∈ F, p ∈ T) ∧
        ∀ x, (x, g x) ∈ E j → (x, g x) ∈ F) ∧
      Dense {x | (x, g x) ∈ T} := by
  classical
  obtain ⟨B, hBc, hBempty, hBbasis⟩ := exists_countable_basis X
  have hBne : B.Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨V, hVB, _, _⟩ := hBbasis.exists_subset_of_mem_open (mem_univ x) isOpen_univ
    exact ⟨V, hVB⟩
  obtain ⟨U, hU⟩ := hBc.exists_eq_range hBne
  have hUB (n : ℕ) : U n ∈ B := hU ▸ mem_range_self n
  obtain ⟨g, hg, hfinite, hhit⟩ := exists_compact_graph_of_sequences T hT E hE hthin U
    (fun n ↦ hBbasis.isOpen (hUB n))
    (fun n ↦ Set.nonempty_iff_ne_empty.mpr (fun he ↦ hBempty (he ▸ hUB n))) f hε
  refine ⟨g, hg, hfinite, hBbasis.dense_iff.mpr ?_⟩
  intro V hVB _
  obtain ⟨n, rfl⟩ := hU ▸ hVB
  obtain ⟨x, hxU, hxT⟩ := hhit n
  exact ⟨x, hxU, hxT⟩

/-- Singleton obstacles add avoidance of a nonempty disjoint countable set. -/
theorem exists_dense_compact_graph_avoiding (T H : Set (X × ℝ)) (hT : Dense T)
    (hH : H.Countable) (hHne : H.Nonempty) (hdis : Disjoint H T)
    (E : ℕ → Set (X × ℝ)) (hE : ∀ j, IsClosed (E j))
    (hthin : ∀ j (x : X), IsNowhereDense {y : ℝ | (x, y) ∈ E j})
    (f : C(X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C(X, ℝ), dist g f < ε ∧ (∀ p ∈ H, g p.1 ≠ p.2) ∧
      (∀ j, ∃ F : Finset (X × ℝ), (∀ p ∈ F, p ∈ T) ∧
        ∀ x, (x, g x) ∈ E j → (x, g x) ∈ F) ∧
      Dense {x | (x, g x) ∈ T} := by
  classical
  obtain ⟨q, hq⟩ := hH.exists_eq_range hHne
  let A (n : ℕ) := E (Nat.unpair n).1 ∪ {q (Nat.unpair n).2}
  have hAc (n : ℕ) : IsClosed (A n) := (hE _).union isClosed_singleton
  have hAt (n : ℕ) (x : X) : IsNowhereDense {y : ℝ | (x, y) ∈ A n} := by
    have hs : IsNowhereDense ({(q (Nat.unpair n).2).2} : Set ℝ) := by
      simp [IsNowhereDense]
    have hh : IsNowhereDense {y : ℝ | (x, y) ∈ ({q (Nat.unpair n).2} : Set (X × ℝ))} :=
      hs.mono fun y hy ↦ congrArg Prod.snd hy
    exact (hthin _ x).union hh
  obtain ⟨g, hgf, hfinite, hdense⟩ := exists_dense_compact_graph T hT A hAc hAt f hε
  refine ⟨g, hgf, ?_, ?_, hdense⟩
  · intro p hp he
    obtain ⟨n, rfl⟩ := hq ▸ hp
    obtain ⟨F, hFT, hFG⟩ := hfinite (Nat.pair 0 n)
    have hm : ((q n).1, g (q n).1) ∈ A (Nat.pair 0 n) := by
      simp only [A, Nat.unpair_pair, he, Prod.eta, mem_union, mem_singleton_iff]
      exact Or.inr trivial
    have hqt := hFT _ (hFG _ hm)
    rw [he] at hqt
    exact hdis.notMem_of_mem_left (hq ▸ mem_range_self n) hqt
  · intro j
    obtain ⟨F, hFT, hFG⟩ := hfinite (Nat.pair j 0)
    refine ⟨F, hFT, fun x hx ↦ hFG x ?_⟩
    exact Or.inl (by simpa only [Nat.unpair_pair] using hx)

/-- A graph inside an open strip avoids a countable set and has finite obstacle intersections. -/
theorem exists_compact_graph_in_strip (T H : Set (X × ℝ)) (hTc : T.Countable)
    (hH : H.Countable) (hdis : Disjoint H T)
    (E : ℕ → Set (X × ℝ)) (hE : ∀ j, IsClosed (E j))
    (hthin : ∀ j (x : X), IsNowhereDense {y : ℝ | (x, y) ∈ E j})
    {a b : ℝ} (hab : a < b)
    (hT : {p : X × ℝ | p.2 ∈ Ioo a b} ⊆ closure T) :
    ∃ g : C(X, ℝ), (∀ x, g x ∈ Ioo a b) ∧ (∀ p ∈ H, g p.1 ≠ p.2) ∧
      (∀ j, (E j ∩ range (fun x ↦ (x, g x))).Finite ∧
        E j ∩ range (fun x ↦ (x, g x)) ⊆ T) ∧ Dense {x | (x, g x) ∈ T} := by
  classical
  let S : Set (X × ℝ) := {p | p.2 ∈ Ioo a b}
  let D : Set (X × ℝ) := T ∪ Sᶜ
  have hD : Dense D := by
    intro p
    by_cases hp : p ∈ S
    · exact closure_mono subset_union_left (hT hp)
    · exact subset_closure (Or.inr hp)
  obtain ⟨p, hpS, hpT⟩ := exists_strip_point_notMem hTc hab
  let K : Set (X × ℝ) := insert p (H ∩ S)
  have hKc : K.Countable := (hH.mono inter_subset_left).insert p
  have hKD : Disjoint K D := by
    apply disjoint_left.mpr
    intro z hz hzD
    have hzS : z ∈ S := by
      rcases hz with rfl | hz
      · exact hpS
      · exact hz.2
    have hzT : z ∉ T := by
      rcases hz with rfl | hz
      · exact hpT
      · exact hdis.notMem_of_mem_left hz.1
    exact hzD.elim hzT (fun h ↦ h hzS)
  let f : C(X, ℝ) := ContinuousMap.const X ((a + b) / 2)
  obtain ⟨g, hgf, havoid, hfinite, hdense⟩ := exists_dense_compact_graph_avoiding D K hD
    hKc (insert_nonempty _ _) hKD E hE hthin f (show 0 < (b - a) / 4 by linarith)
  have hgS (x : X) : g x ∈ Ioo a b := by
    have hx := (ContinuousMap.dist_apply_le_dist x).trans_lt hgf
    change dist (g x) ((a + b) / 2) < (b - a) / 4 at hx
    rw [Real.dist_eq, abs_lt] at hx
    constructor <;> linarith [hx.1, hx.2]
  refine ⟨g, hgS, ?_, ?_, ?_⟩
  · intro z hz he
    have hzS : z ∈ S := by change z.2 ∈ Ioo a b; rw [← he]; exact hgS z.1
    exact havoid z (mem_insert_of_mem _ ⟨hz, hzS⟩) he
  · intro j
    obtain ⟨F, hFD, hFG⟩ := hfinite j
    have hsub : E j ∩ range (fun x ↦ (x, g x)) ⊆ (F : Set (X × ℝ)) := by
      rintro _ ⟨hx, x, rfl⟩
      exact hFG x hx
    refine ⟨F.finite_toSet.subset hsub, ?_⟩
    rintro z ⟨hz, x, rfl⟩
    exact (hFD _ (hFG x hz)).resolve_right (fun h ↦ h (hgS x))
  · apply hdense.mono
    intro x hx
    exact hx.resolve_right (fun h ↦ h (hgS x))

end TopologyByExample.MillerGraphs
end

/-! ## Miller local curves with finite intersections with compact obstacles -/

noncomputable section
open Set Topology

namespace TopologyByExample.MillerGraphs

/-- Two separated global graphs retain finite intersections with obstacles on a Cantor window. -/
theorem exists_two_compact_graphs {C : Set ℝ} (hC : IsClosed C) (hCne : C.Nonempty)
    [CompactSpace C] [ZeroDimensionalSpace C]
    (T : Set (C × ℝ)) (hTc : T.Countable) (H : Set (ℝ × ℝ)) (hH : H.Countable)
    (hdis : ∀ p ∈ T, ((p.1 : ℝ), p.2) ∉ H)
    (E : ℕ → Set (C × ℝ)) (hE : ∀ j, IsClosed (E j))
    (hthin : ∀ j (x : C), IsNowhereDense {y : ℝ | (x, y) ∈ E j})
    {c d : ℝ} (hcd : c < d)
    (hT : {p : C × ℝ | p.2 ∈ Ioo c d} ⊆ closure T) :
    ∃ F G : C(ℝ, ℝ), (∀ x, c < F x ∧ F x < G x ∧ G x < d) ∧
      (∀ p ∈ H, F p.1 ≠ p.2 ∧ G p.1 ≠ p.2) ∧
      Dense {x : C | (x, F x) ∈ T} ∧ Dense {x : C | (x, G x) ∈ T} ∧
      (∀ j, (E j ∩ range (fun x : C ↦ (x, F x))).Finite ∧
        E j ∩ range (fun x : C ↦ (x, F x)) ⊆ T) ∧
      (∀ j, (E j ∩ range (fun x : C ↦ (x, G x))).Finite ∧
        E j ∩ range (fun x : C ↦ (x, G x)) ⊆ T) := by
  let : Nonempty C := hCne.to_subtype
  let K : Set (C × ℝ) := (fun p : C × ℝ ↦ ((p.1 : ℝ), p.2)) ⁻¹' H
  have hK : K.Countable := hH.preimage (injective_stripInclusion C)
  have hKT : Disjoint K T := disjoint_left.mpr fun p hpK hpT ↦ hdis p hpT hpK
  let e : ℝ := (d - c) / 10
  have he : 0 < e := by dsimp [e]; linarith
  have hed : d = c + 10 * e := by dsimp [e]; ring
  have hlow : {p : C × ℝ | p.2 ∈ Ioo (c + 2 * e) (c + 3 * e)} ⊆ closure T := by
    intro p hp
    apply hT
    change c < p.2 ∧ p.2 < d
    constructor <;> linarith [hp.1, hp.2]
  have hhigh : {p : C × ℝ | p.2 ∈ Ioo (c + 7 * e) (c + 8 * e)} ⊆ closure T := by
    intro p hp
    apply hT
    change c < p.2 ∧ p.2 < d
    constructor <;> linarith [hp.1, hp.2]
  obtain ⟨f, hf, hfa, hfE, hfT⟩ := exists_compact_graph_in_strip T K hTc hK hKT E hE hthin
    (show c + 2 * e < c + 3 * e by linarith) hlow
  obtain ⟨g, hg, hga, hgE, hgT⟩ := exists_compact_graph_in_strip T K hTc hK hKT E hE hthin
    (show c + 7 * e < c + 8 * e by linarith) hhigh
  obtain ⟨F, hFf, hF, hFa⟩ := exists_avoiding_extension hC hCne f
    (show c + 2 * e < c + 3 * e by linarith) hf H hH
    (fun p hp hpx ↦ hfa (⟨p.1, hpx⟩, p.2) hp) he
  obtain ⟨G, hGg, hG, hGa⟩ := exists_avoiding_extension hC hCne g
    (show c + 7 * e < c + 8 * e by linarith) hg H hH
    (fun p hp hpx ↦ hga (⟨p.1, hpx⟩, p.2) hp) he
  refine ⟨F, G, ?_, (fun p hp ↦ ⟨hFa p hp, hGa p hp⟩), ?_, ?_, ?_, ?_⟩
  · intro x
    have hFx := hF x
    have hGx := hG x
    exact ⟨by linarith [hFx.1], by linarith [hFx.2, hGx.1], by linarith [hGx.2]⟩
  · simpa only [hFf] using hfT
  · simpa only [hGg] using hgT
  · simpa only [hFf] using hfE
  · simpa only [hGg] using hgE

end TopologyByExample.MillerGraphs

namespace TopologyByExample.MillerPlane

open MillerGraphs

/-- An actual local Miller curve avoids countably many points and meets every thin closed
carrier obstacle in finitely many prescribed points. -/
theorem exists_localCurve_compact {δ : Set carrier} (hδc : δ.Countable)
    {H : Set (ℝ × ℝ)} (hH : H.Countable)
    (hδH : Disjoint ((Subtype.val : carrier → ℝ × ℝ) '' δ) H)
    (K : ℕ → Set (ℝ × ℝ)) (hKc : ∀ j, IsClosed (K j))
    (hKK : ∀ j, K j ⊆ carrier)
    (hthin : ∀ j (x : cantorSet), IsNowhereDense {y : ℝ | ((x : ℝ), y) ∈ K j})
    (x : cantorSet) {l r c d : ℝ} (hl : l < (x : ℝ)) (hr : (x : ℝ) < r)
    (hc : -1 ≤ c) (hcd : c < d) (hd : d ≤ 1)
    (hδ : ∀ p : carrier, p.val ∈ Ioo l r ×ˢ Ioo c d → p ∈ closure δ) :
    ∃ J : LocalCurve ((Subtype.val : carrier → ℝ × ℝ) '' δ),
      Disjoint J.curve H ∧ J.curve ⊆ Ioo l r ×ˢ Ioo c d ∧
      ∀ j, (J.curve ∩ K j).Finite ∧
        J.curve ∩ K j ⊆ (Subtype.val : carrier → ℝ × ℝ) '' δ := by
  obtain ⟨a, b, hla, hax, hxb, hbr, ha, hb, haH, hbH, hxC⟩ :=
    exists_cantorWindow x.property hl hr (hH.image Prod.fst)
  let C := cantorWindow a b
  let Δ := (Subtype.val : carrier → ℝ × ℝ) '' δ
  let incl : C × ℝ → ℝ × ℝ := fun p ↦ ((p.1 : ℝ), p.2)
  let T := incl ⁻¹' Δ
  let E (j : ℕ) := incl ⁻¹' K j
  let : CompactSpace C := isCompact_iff_compactSpace.mp (isCompact_cantorWindow a b)
  let : ZeroDimensionalSpace C := zeroDimensionalSpace_cantorWindow a b
  have hT : {p : C × ℝ | p.2 ∈ Ioo c d} ⊆ closure T := by
    intro p hp
    exact local_trace_in_window ha hb (fun z hz ↦
      ⟨hla.trans_le hz.2.1, hz.2.2.trans_lt hbr⟩) hc hd hδ hp
  have hE (j : ℕ) : IsClosed (E j) :=
    (hKc j).preimage ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hEt (j : ℕ) (z : C) : IsNowhereDense {y : ℝ | (z, y) ∈ E j} :=
    hthin j ⟨z, z.property.1⟩
  obtain ⟨F, G, hFG, havoid, hFT, hGT, hFE, hGE⟩ :=
    exists_two_compact_graphs (isCompact_cantorWindow a b).isClosed ⟨x, hxC⟩
      T ((hδc.image Subtype.val).preimage (injective_stripInclusion C)) H hH
      (fun p hp ↦ hδH.notMem_of_mem_left hp) E hE hEt hcd hT
  let hfg : ∀ z, F z < G z := fun z ↦ (hFG z).2.1
  have hJsub : graphCurve F G hfg a b ⊆ Icc a b ×ˢ Ioo c d := by
    intro p hp
    obtain ⟨hx, hy⟩ := graphCurve_bounds F G hfg hp
    exact ⟨hx, lt_of_lt_of_le (hFG p.1).1 hy.1, lt_of_le_of_lt hy.2 (hFG p.1).2.2⟩
  let J : LocalCurve Δ := ⟨a, b, F, G, hfg, ha, hb, ⟨x, hxC⟩,
    fun p hp ↦ ⟨lt_of_le_of_lt hc (hJsub hp).2.1,
      lt_of_lt_of_le (hJsub hp).2.2 hd⟩, hFT, hGT⟩
  refine ⟨J, ?_, ?_, ?_⟩
  · apply disjoint_left.mpr
    intro p hpJ hpH
    have hpa : p.1 ≠ a := fun he ↦ haH ⟨p, hpH, he⟩
    have hpb : p.1 ≠ b := fun he ↦ hbH ⟨p, hpH, he⟩
    rcases ((mem_graphCurve_iff_of_ne_caps F G hfg hpa hpb).mp hpJ).2 with h | h
    · exact (havoid p hpH).1 h.symm
    · exact (havoid p hpH).2 h.symm
  · intro p hp
    have h := hJsub hp
    exact ⟨⟨hla.trans_le h.1.1, h.1.2.trans_lt hbr⟩, h.2⟩
  · intro j
    let S := (E j ∩ range (fun z : C ↦ (z, F z))) ∪
      (E j ∩ range (fun z : C ↦ (z, G z)))
    have hSf : S.Finite := (hFE j).1.union (hGE j).1
    have hST : S ⊆ T := union_subset (hFE j).2 (hGE j).2
    have hsub : J.curve ∩ K j ⊆ incl '' S := by
      intro p hp
      have hbound := hJsub hp.1
      have hpc : p.1 ∈ cantorSet := fst_mem_cantorSet (hKK j hp.2)
        ⟨hc.trans hbound.2.1.le, hbound.2.2.le.trans hd⟩
      have hpC : p.1 ∈ C := ⟨hpc, hbound.1⟩
      have hpi := cantorWindow_subset_Ioo ha hb hpC
      rcases ((mem_graphCurve_iff_of_ne_caps F G hfg
        (ne_of_gt hpi.1) (ne_of_lt hpi.2)).mp hp.1).2 with hpF | hpG
      · refine ⟨(⟨p.1, hpC⟩, p.2), Or.inl ⟨hp.2, ?_⟩, rfl⟩
        exact ⟨⟨p.1, hpC⟩, Prod.ext rfl hpF.symm⟩
      · refine ⟨(⟨p.1, hpC⟩, p.2), Or.inr ⟨hp.2, ?_⟩, rfl⟩
        exact ⟨⟨p.1, hpC⟩, Prod.ext rfl hpG.symm⟩
    refine ⟨(hSf.image incl).subset hsub, ?_⟩
    intro p hp
    obtain ⟨q, hq, rfl⟩ := hsub hp
    exact hST hq

end TopologyByExample.MillerPlane
end
