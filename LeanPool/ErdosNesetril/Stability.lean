/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Stability.LossCount
public import LeanPool.ErdosNesetril.Stability.Canonical

/-! The three mean identities (16) expressed as sums over oriented edges. -/

@[expose] public section

/- EN.Stability.CycleMissing -/
section
/- EN.Stability.LossDensities -/
section


namespace EN.Stability

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)

/-- The wedge consisting of the marked edge and one inactive leaf. -/
def wedgePattern : Pattern :=
  ⟨⟨0, ⟨1, (0, 1), (0, 1), fun i => if i = 1 then 1 else 0⟩⟩, by decide⟩

/-- The triangle with both marks on the same edge. -/
def trianglePattern : Pattern :=
  ⟨⟨1, ⟨7, (0, 1), (0, 1), fun _ => 0⟩⟩, by decide⟩

theorem wedgePattern_outside : wedgePattern ∉ P5 := by decide

theorem trianglePattern_outside : trianglePattern ∉ P5 := by decide +kernel

/-- The doubled mark in the wedge measures the weighted mean slack. -/
theorem wedge_mean :
    tK wedgePattern H w D =
      (∑ e, w e ^ 2 * edgeSlack H D e) / (2 * W₂ H w) := by
  rw [tK_eq_doubleMarkedDensity H w D wedgePattern (by rfl)]
  have h :
      doubleMarkedDensity H w D wedgePattern.data.adjacent wedgePattern.data.firstMark
        (fun i => (wedgePattern.data.leaves i).val) =
      doubleMarkedDensity H w D edgeAdj (0, 1) (fun i => if i = 1 then 1 else 0) := by
    congr
    · funext i j
      fin_cases i <;> fin_cases j <;> decide
    · funext i
      fin_cases i <;> decide
  rw [h, doubleMarkedDensity_oneLeaf, sum_markedMaps_over_darts]
  norm_num
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1
  have hflip :
      (∑ d : H.Dart, w (dartEdge H d) ^ 2 * (1 - (H.degree d.snd : ℝ) / D)) =
        ∑ d : H.Dart, w (dartEdge H d) ^ 2 * (1 - (H.degree d.fst : ℝ) / D) := by
    let σ : H.Dart ≃ H.Dart := ⟨SimpleGraph.Dart.symm, SimpleGraph.Dart.symm,
      SimpleGraph.Dart.symm_symm, SimpleGraph.Dart.symm_symm⟩
    apply Fintype.sum_equiv σ
    intro d
    have hs : dartEdge H d.symm = dartEdge H d := by
      apply Subtype.ext
      exact d.edge_symm
    change _ = w (dartEdge H d.symm) ^ 2 * (1 - (H.degree d.snd : ℝ) / D)
    rw [hs]
  have hsum := sum_dartWeight H (fun e => w e ^ 2 * edgeSlack H D e)
  have hd (d : H.Dart) :
      w (dartEdge H d) ^ 2 * edgeSlack H D (dartEdge H d) =
       w (dartEdge H d) ^ 2 * (1 - (H.degree d.snd : ℝ) / D) +
       w (dartEdge H d) ^ 2 * (1 - (H.degree d.fst : ℝ) / D) := by
    rw [show dartEdge H d = ⟨s(d.fst, d.snd), H.mem_edgeSet.mpr d.adj⟩ from rfl,
      edgeSlack_mk D d.adj]
    ring
  simp only [hd, Finset.sum_add_distrib, ← hflip] at hsum
  rw [← two_mul] at hsum
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) hsum

/-- The numerator of the triangle density is the oriented sum of common-neighbour counts. -/
theorem triangle_mean :
    tK trianglePattern H w D =
      (∑ d : H.Dart, w (dartEdge H d) ^ 2 * (commonCount H d.fst d.snd : ℝ)) /
        (2 * (D : ℝ) * W₂ H w) := by
  rw [tK_eq_doubleMarkedDensity H w D trianglePattern (by rfl)]
  have h :
      doubleMarkedDensity H w D trianglePattern.data.adjacent trianglePattern.data.firstMark
        (fun i => (trianglePattern.data.leaves i).val) =
      doubleMarkedDensity H w D (extendAdj edgeAdj (fun _ => true))
        ((0 : Fin 2).castSucc, (1 : Fin 2).castSucc) (fun _ => 0) := by
    congr
    · funext i j
      fin_cases i <;> fin_cases j <;> decide
  rw [h, doubleMarkedDensity_noLeaves, markedMapSum_extendAdj H w edgeAdj (0, 1)]
  have hmove (π : Fin 2 → V) :
      (∑ z : V, if RespectsAdjacency H edgeAdj π ∧ activeSignature H π z = (fun _ => true)
        then weightAt H w (π 0) (π 1) ^ 2 else 0) =
        if RespectsAdjacency H edgeAdj π then
          ∑ z : V, if activeSignature H π z = (fun _ => true)
            then weightAt H w (π 0) (π 1) ^ 2 else 0
        else 0 := by
    by_cases hp : RespectsAdjacency H edgeAdj π <;> simp [hp]
  simp_rw [hmove]
  rw [sum_markedMaps_over_darts]
  norm_num
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.sum_filter]
  have hset : Finset.univ.filter (fun z =>
      activeSignature H ![d.fst, d.snd] z = fun _ => true) =
        H.neighborFinset d.fst ∩ H.neighborFinset d.snd := by
    ext z
    simp [funext_iff, Fin.forall_fin_two, activeSignature]
  rw [hset]
  simp [commonCount, mul_comm]

private theorem pathSignatures_iff (x y a d : V) :
    activeSignature H ![x, y] a = leftSignature ∧
      activeSignature H (Fin.snoc ![x, y] a) d = rightSignature ↔
      (a, d) ∈ (exclusiveNeighbors H x y ×ˢ exclusiveNeighbors H y x).filter
        (fun p => ¬H.Adj p.1 p.2) := by
  have hfirst :
      activeSignature H ![x, y] a = leftSignature ↔ H.Adj x a ∧ ¬H.Adj y a := by
    by_cases hx : H.Adj x a <;> by_cases hy : H.Adj y a <;>
      simp [funext_iff, Fin.forall_fin_two, activeSignature, leftSignature, hx, hy]
  have hsecond :
      activeSignature H (Fin.snoc ![x, y] a) d = rightSignature ↔
        ¬H.Adj x d ∧ H.Adj y d ∧ ¬H.Adj a d := by
    constructor
    · intro h
      have h₀ := congrFun h (0 : Fin 3)
      have h₁ := congrFun h (1 : Fin 3)
      have h₂ := congrFun h (Fin.last 2)
      have h₀' : ¬H.Adj x d := by
        change (decide (H.Adj x d) = false) at h₀
        simpa using h₀
      have h₁' : H.Adj y d := by
        change (decide (H.Adj y d) = true) at h₁
        simpa using h₁
      exact ⟨h₀', h₁', by simpa [activeSignature, rightSignature] using h₂⟩
    · rintro ⟨h₀, h₁, h₂⟩
      funext i
      fin_cases i
      · change decide (H.Adj x d) = false
        simp [h₀]
      · change decide (H.Adj y d) = true
        simp [h₁]
      · change decide (H.Adj a d) = false
        simp [h₂]
  rw [hfirst, hsecond]
  simp only [exclusiveNeighbors, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_inter,
    Finset.mem_filter, Finset.mem_product, SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨⟨hxa, hya⟩, hxd, hyd, had⟩
    have hay : a ≠ y := fun e => had (e.symm ▸ hyd)
    have hdx : d ≠ x := fun e => had (e.symm ▸ hxa.symm)
    exact ⟨⟨⟨hxa, fun h => h.elim hay (fun hh => hya hh.2)⟩,
       ⟨hyd, fun h => h.elim hdx (fun hh => hxd hh.2)⟩⟩, had⟩
  · rintro ⟨⟨⟨hxa, ha⟩, ⟨hyd, hd⟩⟩, had⟩
    exact ⟨⟨hxa, fun hy => ha (Or.inr ⟨hxa, hy⟩)⟩,
      fun hx => hd (Or.inr ⟨hyd, hx⟩), hyd, had⟩

/-- The numerator of the path density is the oriented sum of induced-path counts. -/
theorem path_mean :
    tK pathPattern H w D =
      (∑ d : H.Dart, w (dartEdge H d) ^ 2 * (pathCount H d.fst d.snd : ℝ)) /
        (2 * (D : ℝ) ^ 2 * W₂ H w) := by
  rw [← pathDensity_eq, doubleMarkedDensity_noLeaves]
  norm_num
  congr 1
  change markedMapSum H w (extendAdj pathThreeAdj rightSignature)
      ((0 : Fin 3).castSucc, (1 : Fin 3).castSucc) = _
  rw [markedMapSum_extendAdj H w pathThreeAdj (0, 1) rightSignature, sum_snoc]
  simp only [pathThreeAdj, respectsAdjacency_extendAdj]
  have hmove (π : Fin 2 → V) :
      (∑ a : V, ∑ d : V, if (RespectsAdjacency H edgeAdj π ∧ activeSignature H π a =
        leftSignature) ∧
        activeSignature H (Fin.snoc π a) d = rightSignature then
          weightAt H w (π 0) (π 1) ^ 2 else 0) =
      if RespectsAdjacency H edgeAdj π then
        ∑ a : V, ∑ d : V, if activeSignature H π a = leftSignature ∧
          activeSignature H (Fin.snoc π a) d = rightSignature then
            weightAt H w (π 0) (π 1) ^ 2 else 0
      else 0 := by
    by_cases hπ : RespectsAdjacency H edgeAdj π <;> simp [hπ]
  have h₀ (π : Fin 2 → V) (a : V) : Fin.snoc (α := fun _ => V) π a 0 = π 0 :=
    Fin.snoc_castSucc (α := fun _ => V) a π (0 : Fin 2)
  have h₁ (π : Fin 2 → V) (a : V) : Fin.snoc (α := fun _ => V) π a 1 = π 1 :=
    Fin.snoc_castSucc (α := fun _ => V) a π (1 : Fin 2)
  simp only [h₀, h₁, hmove]
  rw [sum_markedMaps_over_darts]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, weightAt_dart, pathSignatures_iff]
  let S := (exclusiveNeighbors H e.fst e.snd ×ˢ exclusiveNeighbors H e.snd e.fst).filter
    (fun p => ¬H.Adj p.1 p.2)
  let f (p : V × V) := if p ∈ S then w (dartEdge H e) ^ 2 else 0
  change (∑ a : V, ∑ d : V, f (a, d)) = w (dartEdge H e) ^ 2 * (S.card : ℝ)
  rw [← Fintype.sum_prod_type f]
  unfold f
  rw [← Finset.sum_filter]
  simp [mul_comm]

end EN.Stability
end

/- EN.Stability.LossBound -/
section
/- Lemma 6.3 of the manuscript. -/

namespace EN.Stability

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)

private theorem weightedConflict_le (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hne : w ≠ 0) :
    (∑ e, w e ^ 2 * ((closedConflictSet H e).card : ℝ)) ≤
      (D : ℝ) ^ 2 * W₂ H w *
        (1 + tK pathPattern H w D + tK trianglePattern H w D) := by
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hw2 := W₂_pos hne
  let A := ∑ e, w e ^ 2 * ((closedConflictSet H e).card : ℝ)
  have hle : 2 * A ≤
      ∑ d : H.Dart,
        ((D : ℝ) ^ 2 * w (dartEdge H d) ^ 2 +
          w (dartEdge H d) ^ 2 * (pathCount H d.fst d.snd : ℝ) +
          (D : ℝ) * (w (dartEdge H d) ^ 2 * (commonCount H d.fst d.snd : ℝ))) := by
    unfold A
    rw [← sum_dartWeight H]
    refine Finset.sum_le_sum fun d _ => ?_
    have h := card_closedConflict_refined H d.adj hmax
    have hc :
        ((closedConflictSet H (dartEdge H d)).card : ℝ) ≤
          (D : ℝ) ^ 2 + (pathCount H d.fst d.snd : ℝ) +
            (D : ℝ) * (commonCount H d.fst d.snd : ℝ) := by exact_mod_cast h
    calc
      _ ≤ w (dartEdge H d) ^ 2 * _ := mul_le_mul_of_nonneg_left hc (sq_nonneg _)
      _ = _ := by ring
  have hp := (eq_div_iff (by positivity : 2 * (D : ℝ) ^ 2 * W₂ H w ≠ 0)).mp
    (path_mean H w D)
  have ht := (eq_div_iff (by positivity : 2 * (D : ℝ) * W₂ H w ≠ 0)).mp
    (triangle_mean H w D)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← hp, ← ht] at hle
  rw [sum_dartWeight H (fun e => w e ^ 2)] at hle
  change A ≤ _
  have htgt :
      (2 : ℝ) * ((D : ℝ) ^ 2 * W₂ H w *
         (1 + tK pathPattern H w D + tK trianglePattern H w D)) =
        (D : ℝ) ^ 2 * (2 * W₂ H w) +
          tK pathPattern H w D * (2 * (D : ℝ) ^ 2 * W₂ H w) +
          (D : ℝ) * (tK trianglePattern H w D * (2 * (D : ℝ) * W₂ H w)) := by
    ring
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
  rw [htgt]
  exact hle

/-- The linear wedge error in Section 6. -/
theorem normalized_loss_le (hD : 0 < D) (hmax : H.maxDegree ≤ D)
    (hw : ∀ e, 0 ≤ w e) (hne : w ≠ 0) :
    (∑ e, w e * loss H D w e) / ((D : ℝ) ^ 2 * W₂ H w) ≤
      2 + 2 * tK pathPattern H w D + 2 * tK trianglePattern H w D +
        70 * tK wedgePattern H w D := by
  have h := sum_loss_le_conflict_and_slack hmax hw
  have ha := weightedConflict_le H w D hD hmax hne
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hp := W₂_pos hne
  have hs := (eq_div_iff (by positivity : 2 * W₂ H w ≠ 0)).mp (wedge_mean H w D)
  rw [← hs] at h
  apply (div_le_iff₀ (by positivity : 0 < (D : ℝ) ^ 2 * W₂ H w)).mpr
  linarith only [h, ha]

end EN.Stability
end

/- EN.Stability.SmallCycle -/
section
/- The small-cycle-density case of Lemma 6.1. -/

namespace EN.Stability

open scoped BigOperators

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)

/-- The loss saving sought in Lemma 6.1. -/
noncomputable def stabilitySaving : ℝ := 1 / 10 ^ 26

/-- The cycle-density threshold used in the two cases of Lemma 6.1. -/
noncomputable def minimumCycleDensity : ℝ := 1 / 1000

/-- A weighting that violates the desired loss bound must have small exceptional mass. -/
theorem badPatternMass_lt_of_loss_gt (ineq : MainInequality.{u})
    (hD : 1 ≤ D) (hmax : H.maxDegree ≤ D) (hw : ∀ e, 0 ≤ w e) (hne : w ≠ 0)
    (hloss : (5 / 2 - stabilitySaving) * (D : ℝ) ^ 2 * W₂ H w <
      ∑ e, w e * loss H D w e) :
    badPatternMass H w D < 1 / (10 : ℝ) ^ 22 := by
  have h := ineq V H D hD hmax w hw hne
  change _ ≤ ((5 / 2 : ℝ) - (c₀ : ℝ) * badPatternMass H w D) *
    (D : ℝ) ^ 2 * W₂ H w at h
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hp := W₂_pos hne
  have hh := lt_of_mul_lt_mul_right (hloss.trans_le h) hp.le
  have hh' := lt_of_mul_lt_mul_right hh (sq_nonneg (D : ℝ))
  norm_num [stabilitySaving, c₀] at hh' ⊢
  linarith

/-- Large loss forces path density above 1/5 and hence a positive cycle density. -/
theorem cycle_of_loss_gt (hd : 0 < D) (hmax : H.maxDegree ≤ D)
    (hw : ∀ e, 0 ≤ w e) (hne : w ≠ 0)
    (hε : badPatternMass H w D < 1 / (10 : ℝ) ^ 22)
    (hloss : (5 / 2 - stabilitySaving) * (D : ℝ) ^ 2 * W₂ H w <
      ∑ e, w e * loss H D w e) : minimumCycleDensity ≤ tK cyclePattern H w D := by
  have hdpos : (0 : ℝ) < D := by exact_mod_cast hd
  have hp := W₂_pos hne
  have hlow : 5 / 2 - stabilitySaving <
      (∑ e, w e * loss H D w e) / ((D : ℝ) ^ 2 * W₂ H w) := by
    rw [lt_div_iff₀ (by positivity), ← mul_assoc]
    exact hloss
  have hwedge := tK_le_badPatternMass wedgePattern wedgePattern_outside hmax hw
  have htriangle := tK_le_badPatternMass trianglePattern trianglePattern_outside hmax hw
  have hnorm := normalized_loss_le H w D hd hmax hw hne
  have hP : 1 / 5 < tK pathPattern H w D := by
    norm_num [stabilitySaving] at hlow hε
    linarith only [hlow, hnorm, hwedge, htriangle, hε]
  have hpath := pathDensity_sq_le_cycle H w D hd hmax hw hne
  norm_num [minimumCycleDensity] at hε ⊢
  nlinarith only [hpath, hε, hP]

end EN.Stability
end

/- EN.Stability.CycleRegion -/
section
/- Extracting five disjoint parts from the signatures of a faithful cycle. -/

namespace EN.Stability

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj]

/-- The two prescribed parts at position i, with indices modulo five. -/
def prescribedParts (P : Fin 5 → Finset V) (i : Fin 5) : Finset V :=
  P (i - 1) ∪ P (i + 1)

/-- A nearly saturated five-cycle region as defined in Section 6. -/
structure NearlySaturatedRegion (D : ℕ) where
  /-- The five vertex classes indexed in cyclic order. -/
  part : Fin 5 → Finset V
  disjoint : Pairwise (fun i j => Disjoint (part i) (part j))
  size_bound (i : Fin 5) : (1 / 2 - 1 / (10 : ℝ) ^ 8) * D ≤ (part i).card
  missing_bound (i : Fin 5) (v : V) (hv : v ∈ part i) :
    ((prescribedParts part i \ H.neighborFinset v).card : ℝ) ≤ (D : ℝ) / 10 ^ 9

/-- The indices of the two neighbours of a vertex in the five-cycle. -/
def cycleSides (i : Fin 5) : Finset (Fin 5) := {i - 1, i + 1}

/-- The subset of the five cycle positions whose images are adjacent to z. -/
def cycleSignature (φ : Fin 5 → V) (z : V) : Finset (Fin 5) :=
  Finset.univ.filter fun j => H.Adj z (φ j)

/-- The part with the same signature as position i of the cycle. -/
def cyclePart (φ : Fin 5 → V) (i : Fin 5) : Finset V :=
  Finset.univ.filter fun z => cycleSignature H φ z = cycleSides i

/-- Vertices with a nonempty signature different from the five prescribed pairs. -/
def badCycleVertices (φ : Fin 5 → V) : Finset V :=
  Finset.univ.filter fun z =>
    (cycleSignature H φ z).Nonempty ∧ ∀ i, cycleSignature H φ z ≠ cycleSides i

/-- The sum of the five degree deficits of the marked cycle. -/
def cycleDeficiency (D : ℕ) (φ : Fin 5 → V) : ℕ :=
  ∑ i : Fin 5, (D - H.degree (φ i))

private theorem cycleSides_injective : Function.Injective cycleSides := by decide

private theorem cycleSides_mem_iff (i j : Fin 5) :
    i ∈ cycleSides j ↔ j = i - 1 ∨ j = i + 1 := by
  revert i j
  decide

theorem exists_distinguishing_cycle_neighbor {i j : Fin 5} (hij : i ≠ j) :
    ∃ k, k ∈ cycleSides i ∧ k ∉ cycleSides j := by
  revert hij i j
  decide

omit [DecidableEq V] in
theorem cyclePart_disjoint (φ : Fin 5 → V) :
    Pairwise (fun i j => Disjoint (cyclePart H φ i) (cyclePart H φ j)) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro z hi hj
  exact hij (cycleSides_injective ((Finset.mem_filter.mp hi).2.symm.trans
    (Finset.mem_filter.mp hj).2))

theorem prescribedParts_subset_neighbors (φ : Fin 5 → V) (i : Fin 5) :
    prescribedParts (cyclePart H φ) i ⊆ H.neighborFinset (φ i) := by
  intro z hz
  unfold prescribedParts at hz
  obtain ⟨j, hj, hzj⟩ : ∃ j, (j = i - 1 ∨ j = i + 1) ∧ z ∈ cyclePart H φ j := by
    rcases Finset.mem_union.mp hz with hl | hr
    · exact ⟨_, Or.inl rfl, hl⟩
    · exact ⟨_, Or.inr rfl, hr⟩
  have hs := (Finset.mem_filter.mp hzj).2
  have hi : i ∈ cycleSignature H φ z := by
    rw [hs]
    exact (cycleSides_mem_iff i j).mpr hj
  exact (H.mem_neighborFinset (φ i) z).mpr ((Finset.mem_filter.mp hi).2.symm)

theorem neighbors_subset_prescribedParts_union_bad (φ : Fin 5 → V) (i : Fin 5) :
    H.neighborFinset (φ i) ⊆ prescribedParts (cyclePart H φ) i ∪ badCycleVertices H φ := by
  intro z hz
  have hi : i ∈ cycleSignature H φ z :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((H.mem_neighborFinset (φ i) z).mp hz).symm⟩
  by_cases h : ∃ j, cycleSignature H φ z = cycleSides j
  · obtain ⟨j, hj⟩ := h
    have hp : z ∈ cyclePart H φ j := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hj⟩
    have hh := (cycleSides_mem_iff i j).mp (hj ▸ hi)
    apply Finset.mem_union_left
    rcases hh with rfl | rfl
    · exact Finset.mem_union_left _ hp
    · exact Finset.mem_union_right _ hp
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨⟨i, hi⟩, fun j hj => h ⟨j, hj⟩⟩⟩)

private theorem cyclic_side_arithmetic (p : Fin 5 → ℝ) (i : Fin 5) :
    let a := fun j : Fin 5 => p (j - 1) + p (j + 1)
    2 * p i = a (i - 1) + a (i + 1) + a i - a (i + 2) - a (i - 2) := by
  have ids (j : Fin 5) :
      (j - 1) - 1 = j - 2 ∧ (j - 1) + 1 = j ∧
      (j + 1) - 1 = j ∧ (j + 1) + 1 = j + 2 ∧
      (j + 2) - 1 = j + 1 ∧ (j + 2) + 1 = j - 2 ∧
      (j - 2) - 1 = j + 2 ∧ (j - 2) + 1 = j - 1 := by
    revert j
    decide
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := ids i
  simp only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈]
  ring

omit [DecidableEq V] in
/-- The size bound for the untrimmed signature parts in Lemma 6.1. -/
theorem cyclePart_card_lower (D : ℕ) (φ : Fin 5 → V) (hmax : H.maxDegree ≤ D)
    (ζ : ℝ) (hbad : ((badCycleVertices H φ).card : ℝ) + cycleDeficiency H D φ ≤ 62 * ζ * D)
    (i : Fin 5) :
    (D : ℝ) / 2 - 93 * ζ * (D : ℝ) ≤ ((cyclePart H φ i).card : ℝ) := by
  classical
  let a (j : Fin 5) : ℝ := ((cyclePart H φ (j - 1)).card : ℝ) + (cyclePart H φ (j + 1)).card
  have ha (j : Fin 5) : a j = ((prescribedParts (cyclePart H φ) j).card : ℝ) := by
    unfold a prescribedParts
    have hne : j - 1 ≠ j + 1 := by
      revert j
      decide
    rw [Finset.card_union_of_disjoint (cyclePart_disjoint H φ hne), Nat.cast_add]
  have hi j : H.degree (φ j) ≤ D := (H.degree_le_maxDegree (φ j)).trans hmax
  have hU (j : Fin 5) : a j ≤ D := by
    rw [ha]
    exact_mod_cast (Finset.card_le_card (prescribedParts_subset_neighbors H φ j)).trans (hi j)
  have hL (j : Fin 5) : (D : ℝ) - 62 * ζ * (D : ℝ) ≤ a j := by
    rw [ha]
    have h := (Finset.card_le_card (neighbors_subset_prescribedParts_union_bad H φ j)).trans
      (Finset.card_union_le _ _)
    have hd : (H.degree (φ j) : ℝ) ≤ ((prescribedParts (cyclePart H φ) j).card : ℝ) +
        ((badCycleVertices H φ).card : ℝ) := by exact_mod_cast h
    have hc : (D - H.degree (φ j) : ℕ) ≤ cycleDeficiency H D φ :=
      Finset.single_le_sum (f := fun i => D - H.degree (φ i))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have hc' : (D : ℝ) - H.degree (φ j) ≤ (cycleDeficiency H D φ : ℝ) := by
      rw [← Nat.cast_sub (hi j)]
      exact_mod_cast hc
    linarith
  have hbalance := cyclic_side_arithmetic (fun j : Fin 5 => ((cyclePart H φ j).card : ℝ)) i
  change 2 * ((cyclePart H φ i).card : ℝ) =
    a (i - 1) + a (i + 1) + a i - a (i + 2) - a (i - 2) at hbalance
  linarith only [hbalance, hL (i - 1), hL (i + 1), hL i, hU (i + 2), hU (i - 2)]

/-- The total missing incidences, counting each missing pair from both ends. -/
def cycleMissingIncidences (φ : Fin 5 → V) : ℕ :=
  ∑ i : Fin 5, ∑ v ∈ cyclePart H φ i,
    (prescribedParts (cyclePart H φ) i \ H.neighborFinset v).card

omit [DecidableEq V] in
/-- A cycle position that has the prescribed signature belongs to its assigned part. -/
theorem cycleVertex_mem_part (φ : Fin 5 → V)
    (hφ : ∀ i j, H.Adj (φ i) (φ j) ↔ j ∈ cycleSides i) (i : Fin 5) :
    φ i ∈ cyclePart H φ i := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  ext j
  simp [cycleSignature, hφ]

omit [Fintype V] [DecidableEq V] [DecidableRel H.Adj] in
/-- A faithful map of a five-cycle is injective since no two positions
have the same neighbourhood. -/
theorem faithfulCycle_injective (φ : Fin 5 → V)
    (hφ : ∀ i j, H.Adj (φ i) (φ j) ↔ j ∈ cycleSides i) : Function.Injective φ := by
  intro i j h
  by_contra hij
  obtain ⟨k, hi, hj⟩ := exists_distinguishing_cycle_neighbor hij
  exact hj ((hφ j k).mp (h ▸ (hφ i k).mpr hi))

/-- A cycle with controlled defects and missing incidences yields a nearly saturated
five-cycle region, and all the original cycle vertices lie in its parts. -/
theorem region_of_goodCycle (D : ℕ) (φ : Fin 5 → V) (hD : 0 < D) (hmax : H.maxDegree ≤ D)
    (hφ : ∀ i j, H.Adj (φ i) (φ j) ↔ j ∈ cycleSides i)
    (ζ : ℝ) (hζ : ζ ≤ 1 / (10 : ℝ) ^ 19)
    (hbad : ((badCycleVertices H φ).card : ℝ) + cycleDeficiency H D φ ≤ 62 * ζ * D)
    (hmiss : (cycleMissingIncidences H φ : ℝ) ≤ 20 * ζ * (D : ℝ) ^ 2) :
    ∃ r : NearlySaturatedRegion H D, ∀ i, φ i ∈ r.part i := by
  classical
  let P := cyclePart H φ
  let missing (i : Fin 5) (v : V) : ℕ :=
    (prescribedParts P i \ H.neighborFinset v).card
  let Q (i : Fin 5) : Finset V :=
    (P i).filter fun v => (missing i v : ℝ) ≤ (D : ℝ) / 10 ^ 9
  have hQ (i : Fin 5) : Q i ⊆ P i := Finset.filter_subset _ _
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hsize (i : Fin 5) : (1 / 2 - 1 / (10 : ℝ) ^ 8) * D ≤ (Q i).card := by
    have hremove :
        ((P i \ Q i).card : ℝ) * ((D : ℝ) / 10 ^ 9) ≤
          ∑ v ∈ P i \ Q i, (missing i v : ℝ) := by
      simp only [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun v hv => ?_
      have hh := Finset.mem_sdiff.mp hv
      exact le_of_not_ge (fun hh' => hh.2 (Finset.mem_filter.mpr ⟨hh.1, hh'⟩))
    have hcard : ((P i \ Q i).card : ℝ) ≤ (2 * (10 : ℝ) ^ 10) * ζ * D := by
      have hsum :
          (∑ v ∈ P i \ Q i, (missing i v : ℝ)) ≤ cycleMissingIncidences H φ := by
        norm_cast
        have hsub : P i \ Q i ⊆ P i := Finset.sdiff_subset
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _).trans
          (Finset.single_le_sum (f := fun i => ∑ v ∈ P i, missing i v)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      apply le_of_mul_le_mul_right _ (by positivity : 0 < (D : ℝ) / 10 ^ 9)
      calc
        _ ≤ (20 : ℝ) * ζ * (D : ℝ) ^ 2 := hremove.trans (hsum.trans hmiss)
        _ = _ := by ring
    have hall := cyclePart_card_lower H D φ hmax ζ hbad i
    have hsum : ((P i \ Q i).card : ℝ) + (Q i).card = (P i).card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card (hQ i)
    have hnum : (93 + 2 * (10 : ℝ) ^ 10) * ζ * D ≤ ((D : ℝ) / 10 ^ 8) := by
      calc
        _ ≤ (93 + 2 * (10 : ℝ) ^ 10) * (1 / (10 : ℝ) ^ 19) * D := by gcongr
        _ ≤ (1 / (10 : ℝ) ^ 8) * D := by
          apply mul_le_mul_of_nonneg_right _ hD'.le
          norm_num
        _ = _ := by ring
    change (D : ℝ) / 2 - 93 * ζ * (D : ℝ) ≤ (P i).card at hall
    linarith only [hnum, hall, hsum, hcard]
  refine ⟨⟨Q, fun i j hij => (cyclePart_disjoint H φ hij).mono (hQ _) (hQ _), hsize, ?_⟩, ?_⟩
  · intro i v hv
    have hsub : prescribedParts Q i \ H.neighborFinset v ⊆
        prescribedParts P i \ H.neighborFinset v := by
      exact Finset.sdiff_subset_sdiff (Finset.union_subset_union (hQ _) (hQ _)) le_rfl
    have hc : ((prescribedParts Q i \ H.neighborFinset v).card : ℝ) ≤ missing i v := by
      exact_mod_cast Finset.card_le_card hsub
    exact hc.trans (Finset.mem_filter.mp hv).2
  · intro i
    refine Finset.mem_filter.mpr ⟨cycleVertex_mem_part H φ hφ i, ?_⟩
    have hs := prescribedParts_subset_neighbors H φ i
    change ((prescribedParts P i \ H.neighborFinset (φ i)).card : ℝ) ≤ _
    rw [Finset.sdiff_eq_empty_iff_subset.mpr hs, Finset.card_empty, Nat.cast_zero]
    positivity

end EN.Stability
end

/- EN.Stability.CycleWeight -/
section
/- The weighted cycle selection in the large-density case of Lemma 6.1. -/

namespace EN.Stability

open scoped BigOperators

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ)

/-- The adjacency matrix of the cycle with cyclically ordered positions. -/
def cycleAdjacency (i j : Fin 5) : Bool := decide (j ∈ cycleSides i)

/-- A faithful map of the cyclically labelled five-cycle. -/
def FaithfulCycle (φ : Fin 5 → V) : Prop :=
  ∀ i j, H.Adj (φ i) (φ j) ↔ j ∈ cycleSides i

instance (φ : Fin 5 → V) : Decidable (FaithfulCycle H φ) := by
  unfold FaithfulCycle
  infer_instance

/-- The squared marked-edge weight of a faithful cycle map. -/
noncomputable def cycleWeight (φ : Fin 5 → V) : ℝ :=
  if FaithfulCycle H φ then weightAt H w (φ 0) (φ 1) ^ 2 else 0

omit [Fintype V] [DecidableEq V] [DecidableRel H.Adj] in
theorem faithfulCycle_iff (φ : Fin 5 → V) :
    FaithfulCycle H φ ↔ RespectsAdjacency H cycleAdjacency φ := by
  unfold FaithfulCycle RespectsAdjacency cycleAdjacency
  constructor
  · intro h i j _
    exact decide_eq_true_iff.trans (h i j).symm
  · intro h i j
    by_cases hij : i = j
    · subst j
      have hside : ∀ i : Fin 5, i ∉ cycleSides i := by decide
      simp [hside]
    · exact (h i j hij).symm.trans decide_eq_true_iff

/-- The cycle density times its normalizing denominator is the total cycle weight. -/
omit [DecidableEq V] in
theorem cycleWeights_sum (D : ℕ) (hD : 0 < D) (hne : w ≠ 0) :
    (∑ φ : Fin 5 → V, cycleWeight H w φ) = 2 * (D : ℝ) ^ 3 * W₂ H w * tK cyclePattern H w D := by
  let σ : Equiv.Perm (Fin 5) := Equiv.ofBijective ![0, 3, 2, 1, 4] (by decide)
  have heq :
      doubleMarkedDensity H w D cycleAdjacency (0, 1) (fun _ => 0) =
        tK cyclePattern H w D := by
    rw [tK_eq_doubleMarkedDensity H w D cyclePattern (by rfl)]
    exact doubleMarkedDensity_relabel H w D σ _ _ _ _ _ _
      (show ∀ i j, _ from by decide) (fun _ => rfl) (Or.inl rfl)
  rw [← heq, doubleMarkedDensity_noLeaves]
  norm_num
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hw₂ := W₂_pos hne
  field_simp
  congr 1
  unfold cycleWeight
  funext φ
  exact if_congr (faithfulCycle_iff H φ) rfl rfl

/-- A finite weighted sum with positive total weight has a point of positive
weight whose score is at most the weighted average bound. -/
private theorem exists_weighted_score_le {A : Type*} [Fintype A] (weight score : A → ℝ)
    (hpos : 0 < ∑ a, weight a) (hn : ∀ a, 0 ≤ weight a) (b : ℝ)
    (havg : (∑ a, weight a * score a) ≤ b * ∑ a, weight a) :
    ∃ a, 0 < weight a ∧ score a ≤ b := by
  classical
  by_contra! hall
  have hx : ∃ a, 0 < weight a := by
    by_contra! h
    exact hpos.not_ge (Finset.sum_nonpos fun a _ => h a)
  obtain ⟨a, ha⟩ := hx
  rw [Finset.mul_sum] at havg
  have hstrict : (∑ a, b * weight a) < ∑ a, weight a * score a := by
    apply Finset.sum_lt_sum
    · intro a _
      by_cases hw : 0 < weight a
      · rw [mul_comm b]
        exact mul_le_mul_of_nonneg_left (hall a hw).le hw.le
      · have hz : weight a = 0 := le_antisymm (le_of_not_gt hw) (hn a)
        simp [hz]
    · exact ⟨a, Finset.mem_univ _, by rw [mul_comm b]; exact mul_lt_mul_of_pos_left (hall a ha) ha⟩
  exact hstrict.not_ge havg

/-- The two moment bounds of the large-cycle-density case yield a nearly saturated
region meeting an edge of positive weight. Missing incidences are counted from both ends. -/
theorem region_of_cycle_moments (D : ℕ) (hD : 0 < D) (hmax : H.maxDegree ≤ D)
    (hw : ∀ e, 0 ≤ w e) (hne : w ≠ 0) (hε : badPatternMass H w D < 1 / (10 : ℝ) ^ 22)
    (hcycle : minimumCycleDensity ≤ tK cyclePattern H w D)
    (hbad : (∑ φ : Fin 5 → V, cycleWeight H w φ *
      (((badCycleVertices H φ).card : ℝ) + (cycleDeficiency H D φ : ℝ))) ≤
        31 * badPatternMass H w D * (2 * (D : ℝ) ^ 4 * W₂ H w))
    (hmiss : (∑ φ : Fin 5 → V, cycleWeight H w φ * (cycleMissingIncidences H φ : ℝ)) ≤
        10 * badPatternMass H w D * (2 * (D : ℝ) ^ 5 * W₂ H w)) :
    ∃ r : NearlySaturatedRegion H D, ∃ e : Edge H, 0 ≠ w e ∧
      ∃ i, ∃ v ∈ e.val, v ∈ r.part i := by
  let ε := badPatternMass H w D
  let θ := minimumCycleDensity
  let ζ := ε / θ
  let bad (φ : Fin 5 → V) : ℝ := (badCycleVertices H φ).card + (cycleDeficiency H D φ : ℝ)
  let miss (φ : Fin 5 → V) : ℝ := cycleMissingIncidences H φ
  let score (φ : Fin 5 → V) := bad φ / (31 * (D : ℝ)) + miss φ / (10 * (D : ℝ) ^ 2)
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hw₂ := W₂_pos hne
  have hθ : 0 < θ := by norm_num [θ, minimumCycleDensity]
  have hζ : ζ ≤ 1 / (10 : ℝ) ^ 19 := by
    apply (div_le_iff₀ hθ).mpr
    norm_num [θ, minimumCycleDensity] at hε ⊢
    exact hε.le
  have hweights := cycleWeights_sum H w D hD hne
  have htotal : 0 < ∑ φ : Fin 5 → V, cycleWeight H w φ := by
    rw [hweights]
    exact mul_pos (by positivity) (lt_of_lt_of_le hθ hcycle)
  have hn (φ : Fin 5 → V) : 0 ≤ cycleWeight H w φ := by unfold cycleWeight; split <;> positivity
  have hε' : 0 ≤ ε := Finset.sum_nonneg fun K _ => tK_nonneg K hmax hw
  have havg : (∑ φ, cycleWeight H w φ * score φ) ≤ 2 * ζ * ∑ φ, cycleWeight H w φ := by
    have hscale₁ : (31 * (D : ℝ) * ε) * (2 * (D : ℝ) ^ 3 * W₂ H w) =
        31 * ε * (2 * (D : ℝ) ^ 4 * W₂ H w) := by ring
    have hscale₂ : (10 * (D : ℝ) ^ 2 * ε) * (2 * (D : ℝ) ^ 3 * W₂ H w) =
        10 * ε * (2 * (D : ℝ) ^ 5 * W₂ H w) := by ring
    have hterm₁ : (∑ φ, cycleWeight H w φ * bad φ) / (31 * (D : ℝ)) ≤
        ε * (2 * (D : ℝ) ^ 3 * W₂ H w) := by
      apply (div_le_iff₀ (by positivity)).mpr
      convert hbad using 1
      rw [← hscale₁]
      ring
    have hterm₂ : (∑ φ, cycleWeight H w φ * miss φ) / (10 * (D : ℝ) ^ 2) ≤
        ε * (2 * (D : ℝ) ^ 3 * W₂ H w) := by
      apply (div_le_iff₀ (by positivity)).mpr
      convert hmiss using 1
      rw [← hscale₂]
      ring
    have hsum : (∑ φ, cycleWeight H w φ * score φ) =
        (∑ φ, cycleWeight H w φ * bad φ) / (31 * (D : ℝ)) +
        (∑ φ, cycleWeight H w φ * miss φ) / (10 * (D : ℝ) ^ 2) := by
      simp only [score, mul_add, mul_div_assoc', Finset.sum_add_distrib, ← Finset.sum_div]
    rw [hsum, hweights]
    have hc : ε ≤ ζ * tK cyclePattern H w D := by
      calc
        ε = ζ * θ := by unfold ζ; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hcycle (div_nonneg hε' hθ.le)
    calc
      _ ≤ ε * (2 * (D : ℝ) ^ 3 * W₂ H w) + ε * (2 * (D : ℝ) ^ 3 * W₂ H w) :=
        add_le_add hterm₁ hterm₂
      _ = (2 * ε) * (2 * (D : ℝ) ^ 3 * W₂ H w) := by ring
      _ ≤ (2 * (ζ * tK cyclePattern H w D)) * (2 * (D : ℝ) ^ 3 * W₂ H w) := by gcongr
      _ = _ := by ring
  obtain ⟨φ, hφpos, hscore⟩ := exists_weighted_score_le _ _ htotal hn _ havg
  have hφ : FaithfulCycle H φ := by
    by_contra hf
    simp [cycleWeight, hf] at hφpos
  have hB : bad φ ≤ 62 * ζ * (D : ℝ) := by
    have hnonneg : 0 ≤ miss φ / (10 * (D : ℝ) ^ 2) := by unfold miss; positivity
    change bad φ / (31 * (D : ℝ)) + miss φ / (10 * (D : ℝ) ^ 2) ≤ 2 * ζ at hscore
    calc
      _ ≤ 2 * ζ * (31 * (D : ℝ)) :=
        (div_le_iff₀ (by positivity)).mp (by linarith)
      _ = _ := by ring
  have hM : miss φ ≤ 20 * ζ * (D : ℝ) ^ 2 := by
    have hnonneg : 0 ≤ bad φ / (31 * (D : ℝ)) := by unfold bad; positivity
    change bad φ / (31 * (D : ℝ)) + miss φ / (10 * (D : ℝ) ^ 2) ≤ 2 * ζ at hscore
    calc
      _ ≤ 2 * ζ * (10 * (D : ℝ) ^ 2) :=
        (div_le_iff₀ (by positivity)).mp (by linarith)
      _ = _ := by ring
  obtain ⟨r, hr⟩ := region_of_goodCycle H D φ hD hmax hφ ζ hζ hB hM
  have ha : H.Adj (φ 0) (φ 1) := (hφ _ _).mpr (by decide)
  let e : Edge H := ⟨s(φ 0, φ 1), H.mem_edgeSet.mpr ha⟩
  refine ⟨r, e, ?_, 0, φ 0, Sym2.mem_mk_left _ _, hr 0⟩
  have he : 0 < w e ^ 2 := by
    simpa [cycleWeight, hφ, weightAt, ha, e] using hφpos
  exact fun h => (ne_of_gt he) (by rw [← h]; norm_num)

end EN.Stability
end

/- EN.Stability.CycleDeficiency -/
section
/- The inactive-leaf contributions to the first weighted cycle estimate. -/

namespace EN.Stability

open scoped BigOperators

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)

/-- The canonical position of the inactive leaf for each cyclic label. -/
def cycleLeafParent (i : Fin 5) : Fin 5 := ![3, 3, 4, 1, 4] i

/-- The canonical representative data for a cycle with one inactive leaf. -/
def cycleLeafData (i : Fin 5) : LabelledPattern 5 :=
  { cyclePatternData with leaves := fun j => if j = cycleLeafParent i then 1 else 0 }

/-- A relabelling of the cyclic order that puts the chosen leaf in canonical position. -/
def cycleLeafRelabel (i : Fin 5) : Fin 5 → Fin 5 :=
  if i = 0 ∨ i = 2 then ![3, 0, 4, 1, 2] else ![0, 3, 2, 1, 4]

theorem cycleLeaf_valid (i : Fin 5) : (cycleLeafData i).valid := by
  fin_cases i <;> decide +kernel

/-- The pattern obtained from the marked cycle by attaching one inactive leaf. -/
def cycleLeafPattern (i : Fin 5) : Pattern := ⟨⟨3, cycleLeafData i⟩, cycleLeaf_valid i⟩

private theorem cycleLeaf_outside (i : Fin 5) : cycleLeafPattern i ∉ P5 := by
  intro h
  have hzero := h.1 (cycleLeafParent i)
  change (if cycleLeafParent i = cycleLeafParent i then (1 : Fin 6) else 0) = 0 at hzero
  simp at hzero

private theorem cycleLeaf_relabel_spec (i : Fin 5) :
    Function.Bijective (cycleLeafRelabel i) ∧
    (∀ j k, cycleAdjacency j k = (cycleLeafData i).adjacent (cycleLeafRelabel i j)
      (cycleLeafRelabel i k)) ∧
    (∀ j, (if j = i then 1 else 0 : ℕ) = ((cycleLeafData i).leaves (cycleLeafRelabel i j)).val) ∧
    (((cycleLeafRelabel i 0, cycleLeafRelabel i 1) = (cycleLeafData i).firstMark) ∨
     ((cycleLeafRelabel i 1, cycleLeafRelabel i 0) = (cycleLeafData i).firstMark)) := by
  revert i
  decide

/-- A marked cycle with an inactive leaf has the same density in cyclic
order and in canonical order. -/
omit [DecidableEq V] in
theorem cycleLeafDensity_eq (i : Fin 5) :
    doubleMarkedDensity H w D cycleAdjacency (0, 1) (fun j => if j = i then 1 else 0) =
      tK (cycleLeafPattern i) H w D := by
  obtain ⟨hbij, hadj, hleaves, hmark⟩ := cycleLeaf_relabel_spec i
  let σ := Equiv.ofBijective (cycleLeafRelabel i) hbij
  rw [tK_eq_doubleMarkedDensity H w D (cycleLeafPattern i) (by rfl)]
  exact doubleMarkedDensity_relabel H w D σ _ _ _ _ _ _ hadj hleaves hmark

/-- Multiplying the one-leaf density by 2D⁴W₂ gives the weighted degree deficit at its parent. -/
omit [DecidableEq V] in
theorem cycleLeafWeight_eq (Dpos : 0 < D) (hmax : H.maxDegree ≤ D) (hne : w ≠ 0) (i : Fin 5) :
    (∑ φ, cycleWeight H w φ * (↑(D - H.degree (φ i) : ℕ) : ℝ)) =
      2 * (D : ℝ) ^ 4 * W₂ H w * tK (cycleLeafPattern i) H w D := by
  have hD : (0 : ℝ) < D := by exact_mod_cast Dpos
  have hp := W₂_pos hne
  rw [← cycleLeafDensity_eq, doubleMarkedDensity_oneLeaf]
  norm_num
  have hnum (φ : Fin 5 → V) :
      (if RespectsAdjacency H cycleAdjacency φ then
        weightAt H w (φ 0) (φ 1) ^ 2 * (1 - (H.degree (φ i) : ℝ) / D)
        else 0) =
        cycleWeight H w φ * ((D - H.degree (φ i) : ℕ) : ℝ) / D := by
    have hdeg := (H.degree_le_maxDegree (φ i)).trans hmax
    rw [Nat.cast_sub hdeg]
    unfold cycleWeight
    simp only [faithfulCycle_iff]
    split
    · field_simp
    · simp
  simp_rw [hnum, ← Finset.sum_div]
  field_simp

/-- The five inactive extensions contribute at most five times the exceptional mass. -/
omit [DecidableEq V] in
theorem cycleDeficiency_weight_le (hD : 0 < D) (hmax : H.maxDegree ≤ D) (hne : w ≠ 0)
    (hw : ∀ e, 0 ≤ w e) :
    (∑ φ : Fin 5 → V, cycleWeight H w φ * (cycleDeficiency H D φ : ℝ)) ≤
      5 * badPatternMass H w D * (2 * (D : ℝ) ^ 4 * W₂ H w) := by
  let B := 2 * (D : ℝ) ^ 4 * W₂ H w
  have hB : 0 ≤ B := by unfold B; have := W₂_pos hne; positivity
  unfold cycleDeficiency
  simp_rw [Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ i : Fin 5, B * tK (cycleLeafPattern i) H w D := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact cycleLeafWeight_eq H w D hD hmax hne i
    _ ≤ ∑ _i : Fin 5, B * badPatternMass H w D :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (tK_le_badPatternMass _ (cycleLeaf_outside i) hmax hw) hB
    _ = _ := by simp [B]; ring

end EN.Stability
end

/- EN.Stability.CycleActive -/
section
/- The active extensions of the cycle in the large-density case of Lemma 6.1. -/

namespace EN.Stability

open scoped BigOperators

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)

/-- The indicator of the neighbourhood in the five-cycle of position i. -/
def prescribedSignature (i : Fin 5) : Fin 5 → Bool := fun j => decide (j ∈ cycleSides i)

/-- The 26 nonempty signatures other than the five allowed pairs. -/
def badActiveSignatures : Finset (Fin 5 → Bool) :=
  Finset.univ.filter fun s => (∃ i, s i = true) ∧ ∀ j, s ≠ prescribedSignature j

theorem badActiveSignatures_card : badActiveSignatures.card = 26 := by decide

omit [Fintype V] [DecidableEq V] in
theorem activeSignature_eq_iff (φ : Fin 5 → V) (z : V) (S : Finset (Fin 5)) :
    activeSignature H φ z = (fun j => decide (j ∈ S)) ↔ cycleSignature H φ z = S := by
  constructor
  · intro h
    ext j
    have hj := congrFun h j
    have hiff : H.Adj (φ j) z ↔ j ∈ S := by
      simpa only [activeSignature, decide_eq_decide] using hj
    simp [cycleSignature, H.adj_comm (u := z), hiff]
  · intro h
    funext j
    have hj : j ∈ cycleSignature H φ z ↔ j ∈ S := h ▸ Iff.rfl
    simp only [cycleSignature, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [activeSignature, decide_eq_decide]
    exact (H.adj_comm (φ j) z).trans hj

omit [DecidableEq V] in
private theorem activeSignature_mem_bad (φ : Fin 5 → V) (z : V) :
    activeSignature H φ z ∈ badActiveSignatures ↔ z ∈ badCycleVertices H φ := by
  have hnonempty : (∃ i, activeSignature H φ z i = true) ↔ (cycleSignature H φ z).Nonempty := by
    simp only [Finset.Nonempty, cycleSignature, Finset.mem_filter, Finset.mem_univ, true_and,
      activeSignature, decide_eq_true_eq]
    exact exists_congr fun i => H.adj_comm (φ i) z
  have hsig (j : Fin 5) :
      activeSignature H φ z = prescribedSignature j ↔ cycleSignature H φ z = cycleSides j :=
    activeSignature_eq_iff H φ z (cycleSides j)
  simp only [badActiveSignatures, badCycleVertices, Finset.mem_filter, Finset.mem_univ,
    true_and, hnonempty, ne_eq, hsig]

/-- The density of the cyclically labelled marked cycle extended at one active position. -/
noncomputable def cycleExtensionDensity (s : Fin 5 → Bool) : ℝ :=
  doubleMarkedDensity H w D (extendAdj cycleAdjacency s)
    ((0 : Fin 5).castSucc, (1 : Fin 5).castSucc) (fun _ => 0)

omit [DecidableEq V] in
/-- Counting the bad signatures once per vertex evaluates the corresponding
sum of one-active-position extension densities. -/
theorem badCycleVertices_weight_eq (hD : 0 < D) (hne : w ≠ 0) :
    (∑ φ : Fin 5 → V, cycleWeight H w φ * ((badCycleVertices H φ).card : ℝ)) =
      (2 * (D : ℝ) ^ 4 * W₂ H w) *
        ∑ s ∈ badActiveSignatures, cycleExtensionDensity H w D s := by
  classical
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hp := W₂_pos hne
  have hstd (s : Fin 5 → Bool) :
      (2 * (D : ℝ) ^ 4 * W₂ H w) * cycleExtensionDensity H w D s =
        markedMapSum H w (extendAdj cycleAdjacency s)
          ((0 : Fin 5).castSucc, (1 : Fin 5).castSucc) := by
    rw [cycleExtensionDensity, doubleMarkedDensity_noLeaves]
    norm_num
    field_simp
  rw [Finset.mul_sum]
  simp_rw [hstd]
  rw [markedMapSum_sum_signatures H w cycleAdjacency (0, 1)]
  refine Finset.sum_congr rfl fun φ _ => ?_
  have hset : Finset.univ.filter (fun z => activeSignature H φ z ∈ badActiveSignatures) =
      badCycleVertices H φ := by
    ext z
    simp [activeSignature_mem_bad]
  rw [hset]
  simp only [cycleWeight, faithfulCycle_iff]
  split <;> simp

/-- To bound the active contribution, it suffices to bound the density of each
of the 26 exceptional signatures. -/
omit [DecidableEq V] in
theorem badCycleVertices_weight_le (hD : 0 < D) (hne : w ≠ 0)
    (hext : ∀ s ∈ badActiveSignatures, cycleExtensionDensity H w D s ≤ badPatternMass H w D) :
    (∑ φ : Fin 5 → V, cycleWeight H w φ * ((badCycleVertices H φ).card : ℝ)) ≤
      26 * badPatternMass H w D * (2 * (D : ℝ) ^ 4 * W₂ H w) := by
  rw [badCycleVertices_weight_eq H w D hD hne]
  have hp := W₂_pos hne
  have hsum := Finset.sum_le_sum hext
  rw [Finset.sum_const, badActiveSignatures_card, nsmul_eq_mul] at hsum
  rw [mul_comm (26 * badPatternMass H w D)]
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

end EN.Stability
end

/- EN.Stability.CyclePatterns -/
section
/- Why the active extensions used in Lemma 6.1 lie outside ℘₅. -/

namespace EN.Stability

open scoped BigOperators

/-- The adjacency-preserving and reflecting map required for membership in ℘₅. -/
def AdmitsCycleMap {n : ℕ} (adj : Fin n → Fin n → Bool) : Prop :=
  ∃ φ : Fin n → Fin 5, ∀ i j, adj i j = cycleAdjacency (φ i) (φ j)

private theorem cycleAdjacency_symm (i j : Fin 5) :
    cycleAdjacency i j = cycleAdjacency j i := by
  revert i j
  decide

private theorem cycleAdjacency_diag (i : Fin 5) : cycleAdjacency i i = false := by
  revert i
  decide

private theorem cycleAdjacency_mark : cycleAdjacency 0 1 = true := by decide

private theorem cycleAdjacency_membership (i j : Fin 5) :
    cycleAdjacency i j = true ↔ i + 1 = j ∨ j + 1 = i := by
  revert i j
  decide

private theorem cycleAdjacency_connected : ConnectedAdj cycleAdjacency := by decide

private theorem extendAdj_symm {n : ℕ} {adj : Fin n → Fin n → Bool}
    (h : ∀ i j, adj i j = adj j i) (s : Fin n → Bool) (i j : Fin (n + 1)) :
    extendAdj adj s i j = extendAdj adj s j i := by
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp [extendAdj, h]

private theorem extendAdj_diag {n : ℕ} {adj : Fin n → Fin n → Bool}
    (h : ∀ i, adj i i = false) (s : Fin n → Bool) (i : Fin (n + 1)) :
    extendAdj adj s i i = false := by
  induction i using Fin.lastCases <;> simp [extendAdj, h]

private theorem cycleMap_surjective (φ : Fin 5 → Fin 5)
    (h : ∀ i j, cycleAdjacency i j = cycleAdjacency (φ i) (φ j)) :
    Function.Surjective φ := by
  apply Finite.surjective_of_injective
  intro i j heq
  by_contra hij
  obtain ⟨k, hi, hj⟩ := exists_distinguishing_cycle_neighbor hij
  have hsame : cycleAdjacency i k = cycleAdjacency j k := by rw [h i k, h j k, heq]
  simp [cycleAdjacency, hi, hj] at hsame

private theorem cycleSignature_determined (φ : Fin 5 → Fin 5)
    (h : ∀ i j, cycleAdjacency i j = cycleAdjacency (φ i) (φ j))
    (z : Fin 5) :
    ∃ i, (fun j => cycleAdjacency z (φ j)) = prescribedSignature i := by
  obtain ⟨i, hi⟩ := cycleMap_surjective φ h z
  exact ⟨i, funext fun j => hi ▸ (h i j).symm⟩

/-- An active extension with a nonempty exceptional signature has no faithful map to the
  five-cycle. -/
theorem cycleBadSignature_noMap (s : Fin 5 → Bool) (hs : s ∈ badActiveSignatures) :
    ¬AdmitsCycleMap (extendAdj cycleAdjacency s) := by
  rintro ⟨ψ, hψ⟩
  let φ := Fin.init ψ
  have hbase (i j : Fin 5) : cycleAdjacency i j = cycleAdjacency (φ i) (φ j) := by
    simpa [extendAdj, φ, Fin.init] using hψ i.castSucc j.castSucc
  obtain ⟨i, hi⟩ := cycleSignature_determined φ hbase (ψ (Fin.last 5))
  have heq : s = prescribedSignature i := by
    rw [← hi]
    funext j
    simpa only [extendAdj, Fin.snoc_last, Fin.snoc_castSucc, φ, Fin.init] using
      hψ (Fin.last 5) j.castSucc
  exact (Finset.mem_filter.mp hs).2.2 i heq

/-- The adjacency matrix after adding two vertices with prescribed signatures,
with the added vertices nonadjacent to each other. -/
def cycleNonedgeExtension (i j : Fin 5) : Fin 7 → Fin 7 → Bool :=
  extendAdj (extendAdj cycleAdjacency (prescribedSignature i))
    (Fin.snoc (prescribedSignature j) false)

private theorem cycleSides_spec (i : Fin 5) :
    ∀ j, prescribedSignature i j = cycleAdjacency i j := fun _ => rfl

/-- Missing an edge between consecutive signatures prevents a faithful map to the cycle. -/
theorem cycleNonedgeExtension_noMap {i j : Fin 5} (hij : j ∈ cycleSides i) :
    ¬AdmitsCycleMap (cycleNonedgeExtension i j) := by
  rintro ⟨ψ, hψ⟩
  let φ := Fin.init (Fin.init ψ)
  let x := ψ (Fin.last 5).castSucc
  let y := ψ (Fin.last 6)
  have hbase (k l : Fin 5) : cycleAdjacency k l = cycleAdjacency (φ k) (φ l) := by
    simpa [cycleNonedgeExtension, extendAdj, φ, Fin.init] using
      hψ k.castSucc.castSucc l.castSucc.castSucc
  obtain ⟨i', hi'⟩ := cycleMap_surjective φ hbase x
  obtain ⟨j', hj'⟩ := cycleMap_surjective φ hbase y
  have hx (k : Fin 5) : prescribedSignature i k = prescribedSignature i' k := by
    calc
      _ = cycleAdjacency x (φ k) := by
        simpa only [cycleNonedgeExtension, extendAdj, Fin.snoc_last, Fin.snoc_castSucc,
          x, φ, Fin.init] using
          hψ (Fin.last 5).castSucc k.castSucc.castSucc
      _ = _ := hi' ▸ (hbase i' k).symm
  have hy (k : Fin 5) : prescribedSignature j k = prescribedSignature j' k := by
    calc
      _ = cycleAdjacency y (φ k) := by
        simpa only [cycleNonedgeExtension, extendAdj, Fin.snoc_last, Fin.snoc_castSucc,
          y, φ, Fin.init] using hψ (Fin.last 6) k.castSucc.castSucc
      _ = _ := hj' ▸ (hbase j' k).symm
  have hsig_inj : Function.Injective prescribedSignature := by decide
  have ei := hsig_inj (funext hx)
  have ej := hsig_inj (funext hy)
  subst i' j'
  have hEdge : cycleAdjacency x y = true := by
    rw [← hi', ← hj', ← hbase]
    exact decide_eq_true hij
  have hNoEdge : false = cycleAdjacency x y := by
    simpa only [cycleNonedgeExtension, extendAdj, Fin.snoc_last, Fin.snoc_castSucc, x, y] using
      hψ (Fin.last 5).castSucc (Fin.last 6)
  rw [hEdge] at hNoEdge
  contradiction

section Host

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)

/-- A connected active diagram that cannot map faithfully to C₅ contributes
one exceptional pattern density. -/
omit [DecidableEq V] in
theorem doubleMarkedDensity_le_bad_of_noMap (n : Fin 6)
    (adj : Fin (n.val + 2) → Fin (n.val + 2) → Bool)
    (hs : ∀ i j, adj i j = adj j i) (hl : ∀ i, adj i i = false) (hc : ConnectedAdj adj)
    (mark : Fin (n.val + 2) × Fin (n.val + 2)) (he : adj mark.1 mark.2 = true)
    (hmap : ¬AdmitsCycleMap adj) (hD : H.maxDegree ≤ D) (hw : ∀ e, 0 ≤ w e) :
    doubleMarkedDensity H w D adj mark (fun _ => 0) ≤ badPatternMass H w D := by
  obtain ⟨K, σ, hadj, hleaf, hmark, hrepeat⟩ := exists_pattern_of_activeAdj n adj hs hl hc mark he
  have hout : K ∉ P5 := by
    rintro ⟨_, ψ, hψ⟩
    apply hmap
    refine ⟨ψ ∘ σ, fun i j => ?_⟩
    apply Bool.eq_iff_iff.mpr
    exact (Iff.of_eq (congrArg (· = true) (hadj i j))).trans
      ((hψ (σ i) (σ j)).trans (cycleAdjacency_membership _ _).symm)
  have hd :
      doubleMarkedDensity H w D adj mark (fun _ => 0) = tK K H w D := by
    rw [tK_eq_doubleMarkedDensity H w D K hrepeat]
    exact doubleMarkedDensity_relabel H w D σ _ _ _ _ _ _ hadj
      (fun i => by rw [hleaf]; rfl) hmark
  rw [hd]
  exact tK_le_badPatternMass K hout hD hw

/-- Each bad active signature contributes at most the total exceptional mass. -/
omit [DecidableEq V] in
theorem cycleExtensionDensity_le_bad (s : Fin 5 → Bool) (h : s ∈ badActiveSignatures)
    (hD : H.maxDegree ≤ D) (hw : ∀ e, 0 ≤ w e) :
    cycleExtensionDensity H w D s ≤ badPatternMass H w D := by
  exact doubleMarkedDensity_le_bad_of_noMap H w D 4 _ (extendAdj_symm cycleAdjacency_symm s)
    (extendAdj_diag cycleAdjacency_diag s) (connectedAdj_extend cycleAdjacency_connected
      (Finset.mem_filter.mp h).2.1) _
    (by simpa only [extendAdj, Prod.fst, Prod.snd, Fin.snoc_castSucc] using cycleAdjacency_mark)
    (cycleBadSignature_noMap s h) hD hw

/-- The density of two added nonadjacent vertices with prescribed cycle signatures. -/
noncomputable def cycleMissDensity (i j : Fin 5) : ℝ :=
  doubleMarkedDensity H w D (cycleNonedgeExtension i j)
    ((0 : Fin 5).castSucc.castSucc, (1 : Fin 5).castSucc.castSucc) (fun _ => 0)

/-- The missing-pair extensions between prescribed parts lie outside ℘₅. -/
omit [DecidableEq V] in
theorem cycleMissDensity_le_bad {i j : Fin 5} (hij : j ∈ cycleSides i)
    (hD : H.maxDegree ≤ D) (hw : ∀ e, 0 ≤ w e) :
    cycleMissDensity H w D i j ≤ badPatternMass H w D := by
  have hsig (k : Fin 5) : ∃ l, prescribedSignature k l = true := by
    refine ⟨k + 1, ?_⟩
    simp [prescribedSignature, cycleSides]
  have hsecond : ∃ l : Fin 6, Fin.snoc (α := fun _ => Bool) (prescribedSignature j) false l = true
    := by
    obtain ⟨l, h⟩ := hsig j
    exact ⟨l.castSucc, by simpa using h⟩
  exact doubleMarkedDensity_le_bad_of_noMap H w D 5 _
    (extendAdj_symm (extendAdj_symm cycleAdjacency_symm _) _)
    (extendAdj_diag (extendAdj_diag cycleAdjacency_diag _) _)
    (connectedAdj_extend (connectedAdj_extend cycleAdjacency_connected (hsig i)) hsecond)
    _ (by simpa only [cycleNonedgeExtension, extendAdj, Prod.fst, Prod.snd, Fin.snoc_castSucc]
          using cycleAdjacency_mark)
    (cycleNonedgeExtension_noMap hij) hD hw

end Host

end EN.Stability
end

/- EN.Stability.CycleMissing -/
section
/- The pair-count identity for the missing edges between the signature parts. -/

namespace EN.Stability

open scoped BigOperators

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ)

/-- The ordered pairs in the two indicated parts that are missing an edge. -/
def cycleMissingPairs (φ : Fin 5 → V) (i j : Fin 5) : Finset (V × V) :=
  (cyclePart H φ i ×ˢ cyclePart H φ j).filter fun p => ¬H.Adj p.1 p.2

private theorem cycleMissingPairs_card (φ : Fin 5 → V) (i j : Fin 5) :
    (cycleMissingPairs H φ i j).card =
      ∑ v ∈ cyclePart H φ i, (cyclePart H φ j \ H.neighborFinset v).card := by
  rw [cycleMissingPairs, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h : cyclePart H φ j \ H.neighborFinset v =
      (cyclePart H φ j).filter (fun u => ¬H.Adj v u) := by
    ext u
    simp
  rw [h, Finset.card_filter]

theorem cycleMissingIncidences_eq_pairs (φ : Fin 5 → V) :
    cycleMissingIncidences H φ =
      ∑ i : Fin 5, ((cycleMissingPairs H φ i (i - 1)).card + (cycleMissingPairs H φ i (i + 1)).card)
        := by
  unfold cycleMissingIncidences
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [cycleMissingPairs_card, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold prescribedParts
  rw [Finset.union_sdiff_distrib]
  have hne : ∀ i : Fin 5, i - 1 ≠ i + 1 := by decide
  exact Finset.card_union_of_disjoint ((cyclePart_disjoint H φ (hne i)).mono
    Finset.sdiff_subset Finset.sdiff_subset)

omit [Fintype V] [DecidableEq V] in
private theorem extendSignature (φ : Fin 5 → V) (z z' : V) :
    activeSignature H (Fin.snoc φ z) z' =
      Fin.snoc (activeSignature H φ z') (decide (H.Adj z z')) := by
  funext k
  induction k using Fin.lastCases <;> simp only [activeSignature, Fin.snoc_last, Fin.snoc_castSucc]

omit [DecidableEq V] in
private theorem mem_cycleMissingPairs_iff (φ : Fin 5 → V) (i j : Fin 5) (z z' : V) :
    (z, z') ∈ cycleMissingPairs H φ i j ↔
      activeSignature H φ z = prescribedSignature i ∧
      activeSignature H (Fin.snoc φ z) z' = Fin.snoc (prescribedSignature j) false := by
  simp only [cycleMissingPairs, Finset.mem_filter, Finset.mem_product,
    cyclePart, Finset.mem_univ, true_and]
  have H₁ : activeSignature H φ z = prescribedSignature i ↔ cycleSignature H φ z = cycleSides i :=
    activeSignature_eq_iff H φ z (cycleSides i)
  have H₂ : activeSignature H φ z' = prescribedSignature j ↔ cycleSignature H φ z' = cycleSides j :=
    activeSignature_eq_iff H φ z' (cycleSides j)
  simp only [extendSignature, Fin.snoc_inj, H₁, H₂, decide_eq_false_iff_not]
  tauto

omit [DecidableEq V] in
/-- Evaluating the nonedge extension yields the weighted missing-pair count. -/
theorem cycleMissDensity_weight_eq (hD : 0 < D) (hne : w ≠ 0) (i j : Fin 5) :
    (∑ φ : Fin 5 → V, cycleWeight H w φ * ((cycleMissingPairs H φ i j).card : ℝ)) =
      (2 * (D : ℝ) ^ 5 * W₂ H w) * cycleMissDensity H w D i j := by
  classical
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hp := W₂_pos hne
  rw [cycleMissDensity, doubleMarkedDensity_noLeaves]
  norm_num
  field_simp
  change _ = markedMapSum H w (extendAdj (extendAdj cycleAdjacency (prescribedSignature i))
    (Fin.snoc (prescribedSignature j) false))
      (((0 : Fin 5).castSucc).castSucc, ((1 : Fin 5).castSucc).castSucc)
  rw [markedMapSum_extendAdj H w _ ((0 : Fin 5).castSucc, (1 : Fin 5).castSucc), sum_snoc (n := 5)]
  simp only [respectsAdjacency_extendAdj, Fin.snoc_castSucc]
  refine Finset.sum_congr rfl fun φ _ => ?_
  unfold cycleWeight
  simp only [faithfulCycle_iff]
  by_cases hφ : RespectsAdjacency H cycleAdjacency φ
  · simp only [hφ, true_and, ite_true]
    let f (p : V × V) := if p ∈ cycleMissingPairs H φ i j then
      weightAt H w (φ 0) (φ 1) ^ 2 else 0
    simp only [← mem_cycleMissingPairs_iff]
    change _ = ∑ z : V, ∑ z' : V, f (z, z')
    rw [← Fintype.sum_prod_type f]
    unfold f
    rw [← Finset.sum_filter]
    simp [mul_comm]
  · simp [hφ]

/-- The total weighted missing incidences are bounded by the contributions of
ten ordered consecutive signatures. -/
theorem cycleMissingIncidences_weight_le (hD : 0 < D) (hmax : H.maxDegree ≤ D)
    (hw : ∀ e, 0 ≤ w e) (hne : w ≠ 0) :
    (∑ φ : Fin 5 → V, cycleWeight H w φ * (cycleMissingIncidences H φ : ℝ)) ≤
      10 * badPatternMass H w D * (2 * (D : ℝ) ^ 5 * W₂ H w) := by
  let M := 2 * (D : ℝ) ^ 5 * W₂ H w
  have hp := W₂_pos hne
  have hM : 0 ≤ M := by unfold M; positivity
  simp_rw [cycleMissingIncidences_eq_pairs H, Nat.cast_sum, Nat.cast_add, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [mul_add, Finset.sum_add_distrib, cycleMissDensity_weight_eq H w D hD hne]
  rw [← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ _i : Fin 5, (M * badPatternMass H w D + M * badPatternMass H w D) := by
      refine Finset.sum_le_sum fun i _ => add_le_add ?_ ?_
      · exact mul_le_mul_of_nonneg_left
          (cycleMissDensity_le_bad H w D (show i - 1 ∈ cycleSides i by simp [cycleSides]) hmax hw)
            hM
      · exact mul_le_mul_of_nonneg_left
          (cycleMissDensity_le_bad H w D (show i + 1 ∈ cycleSides i by simp [cycleSides]) hmax hw)
            hM
    _ = _ := by simp [M]; ring

end EN.Stability
end
end

/- EN.Stability -/
section
/- The stability inequality of Section 6, assuming Proposition 3.6. -/

namespace EN

open scoped BigOperators

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]
variable (H : SimpleGraph V) [DecidableRel H.Adj]

/-- An edge meets a region when one of its endpoints belongs to a part. -/
def Stability.MeetsRegion {D : ℕ} (r : Stability.NearlySaturatedRegion H D) (e : Edge H) : Prop :=
  ∃ i, ∃ v ∈ e.val, v ∈ r.part i

open Stability in
/-- Lemma 6.1. Unless a nearly saturated five-cycle region meets the support,
the weighted loss has a fixed improvement on the constant 5/2. -/
theorem stability (ineq : MainInequality.{u}) (D : ℕ) (hD : 10 ≤ D)
    (hmax : H.maxDegree ≤ D) (F : Finset (Edge H))
    (hregion : ∀ r : NearlySaturatedRegion H D, ∀ e ∈ F, ¬MeetsRegion H r e)
    (w : Edge H → ℝ) (hw : ∀ e, 0 ≤ w e) (hF : ∀ e, e ∉ F → w e = 0) :
    (∑ e, w e * loss H D w e) ≤
      (5 / 2 - stabilitySaving) * (D : ℝ) ^ 2 * W₂ H w := by
  classical
  by_cases hzero : w = 0
  · simp [hzero, W₂]
  by_contra! hlt
  have hd : 0 < D := by omega
  have hd' : (0 : ℝ) < D := by exact_mod_cast hd
  have hp := W₂_pos hzero
  have hε := badPatternMass_lt_of_loss_gt H w D ineq (by omega) hmax hw hzero hlt
  have hcycle := cycle_of_loss_gt H w D hd hmax hw hzero hε hlt
  have hbad := badCycleVertices_weight_le H w D hd hzero
    (fun s hs => cycleExtensionDensity_le_bad H w D s hs hmax hw)
  have hdef := cycleDeficiency_weight_le H w D hd hmax hzero hw
  have hcombined : (∑ φ : Fin 5 → V, cycleWeight H w φ *
    (((badCycleVertices H φ).card : ℝ) + (cycleDeficiency H D φ : ℝ))) ≤
      31 * badPatternMass H w D * (2 * (D : ℝ) ^ 4 * W₂ H w) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    calc
      _ ≤ _ := add_le_add hbad hdef
      _ = _ := by ring
  have hmissing := cycleMissingIncidences_weight_le H w D hd hmax hw hzero
  obtain ⟨r, e, he, hm⟩ := region_of_cycle_moments H w D hd hmax hw hzero hε
    hcycle hcombined hmissing
  have he' : e ∈ F := by
    by_contra hn
    exact he (hF e hn).symm
  exact hregion r e he' hm

end EN
end
