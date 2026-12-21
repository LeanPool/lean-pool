/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteExtremalGeodesicContinuity
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteDisjointAttainment

/-! # Finite extremal geodesic measurable -/

@[expose] public section

open Set MeasureTheory
open scoped BigOperators

namespace PathLaws.DL

/-- DOV L:mono-path: path length is jointly continuous in the profiles and jumps, using `continuous_jumpCoordinate`. -/
theorem continuous_pathLength_joint {k : ℕ} (xy : TimeInterval) :
    Continuous (fun p : RowProfiles k × jumpSimplex k xy => pathLength p.1 xy p.2) := by
  -- Evaluate each varying row at its two continuous jump coordinates.
  unfold pathLength
  apply continuous_finsetSum
  intro j _
  exact (((continuous_apply j).comp continuous_fst).eval
    ((continuous_jumpCoordinate xy j.succ).comp continuous_snd)).sub
    (((continuous_apply j).comp continuous_fst).eval
    ((continuous_jumpCoordinate xy j.castSucc).comp continuous_snd))

/-- DOV L:mono-path: the graph of optimizing jump tuples is closed, using `lastPassage_attained_ordinary`. -/
theorem isClosed_optimizerGraph {k : ℕ} (xy : TimeInterval) :
    IsClosed {p : RowProfiles k × jumpSimplex k xy |
      pathLength p.1 xy p.2 = lastPassage p.1 xy} := by
  -- Compare against every competitor, using attainment to identify the graph.
  have he : {p : RowProfiles k × jumpSimplex k xy |
      pathLength p.1 xy p.2 = lastPassage p.1 xy} =
      ⋂ u : jumpSimplex k xy, {p | pathLength p.1 xy u ≤ pathLength p.1 xy p.2} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter]
    obtain ⟨v, hv, hm⟩ := lastPassage_attained_ordinary p.1 xy
    constructor
    · intro h u
      rw [h, ← hv]
      exact hm u
    · intro h
      apply le_antisymm
      · rw [← hv]; exact hm p.2
      · rw [← hv]; exact h v
  rw [he]
  exact isClosed_iInter fun u => isClosed_le
    ((continuous_pathLength_joint xy).comp (continuous_fst.prodMk continuous_const))
    (continuous_pathLength_joint xy)

/-- DOV L:mono-path: greatest optimizer coordinate superlevels are closed, using `extremalOptimizer_spec`. -/
theorem isClosed_greatestOptimizer_superlevel {k : ℕ} (xy : TimeInterval)
    (i : Fin k) (a : ℝ) :
    IsClosed {f : RowProfiles k | a ≤ (greatestOptimizer f xy).val i} := by
  let : CompactSpace (jumpSimplex k xy) :=
    isCompact_iff_compactSpace.mp (isCompact_jumpSimplex_ordinary k xy)
  -- Project the closed graph with the coordinate threshold imposed.
  have hc : IsClosed {p : RowProfiles k × jumpSimplex k xy | pathLength p.1 xy p.2 = lastPassage p.1
    xy ∧ a ≤ p.2.val i} := (isClosed_optimizerGraph xy).inter
    (isClosed_le continuous_const ((continuous_apply i).comp
      (continuous_subtype_val.comp continuous_snd)))
  have hp := isClosedMap_fst_of_compactSpace _ hc
  convert hp using 1
  ext f
  simp only [mem_ofPred_eq, mem_image, Prod.exists]
  symm
  constructor
  · rintro ⟨g, t, ⟨ht, ha⟩, rfl⟩
    exact ha.trans ((extremalOptimizer_spec g xy).2.2 t ht |>.2 i)
  · intro ha
    exact ⟨f, greatestOptimizer f xy, ⟨(extremalOptimizer_spec f xy).2.1, ha⟩, rfl⟩

/-- DOV L:mono-path: least optimizer coordinate sublevels are closed, using `extremalOptimizer_spec`. -/
theorem isClosed_leastOptimizer_sublevel {k : ℕ} (xy : TimeInterval)
    (i : Fin k) (a : ℝ) :
    IsClosed {f : RowProfiles k | (leastOptimizer f xy).val i ≤ a} := by
  let : CompactSpace (jumpSimplex k xy) :=
    isCompact_iff_compactSpace.mp (isCompact_jumpSimplex_ordinary k xy)
  -- Project the closed graph with the coordinate threshold imposed.
  have hc : IsClosed {p : RowProfiles k × jumpSimplex k xy | pathLength p.1 xy p.2 = lastPassage p.1
    xy ∧ p.2.val i ≤ a} := (isClosed_optimizerGraph xy).inter
    (isClosed_le ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))
      continuous_const)
  have hp := isClosedMap_fst_of_compactSpace _ hc
  convert hp using 1
  ext f
  simp only [mem_ofPred_eq, mem_image, Prod.exists]
  symm
  constructor
  · rintro ⟨g, t, ⟨ht, ha⟩, rfl⟩
    exact ((extremalOptimizer_spec g xy).2.2 t ht |>.1 i).trans ha
  · intro ha
    exact ⟨f, leastOptimizer f xy, ⟨(extremalOptimizer_spec f xy).1, ha⟩, rfl⟩

/-- DOV L:mono-path: the canonical greatest optimizer is measurable by `isClosed_greatestOptimizer_superlevel`. -/
theorem measurable_greatestOptimizer {k : ℕ} (xy : TimeInterval) :
    Measurable (fun f : RowProfiles k => greatestOptimizer f xy) := by
  -- Closed coordinate superlevels give measurable coordinates and tuple.
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro i
  apply measurable_of_Ici
  intro a
  exact (isClosed_greatestOptimizer_superlevel xy i a).measurableSet

/-- DOV L:mono-path: the canonical least optimizer is measurable by `isClosed_leastOptimizer_sublevel`. -/
theorem measurable_leastOptimizer {k : ℕ} (xy : TimeInterval) :
    Measurable (fun f : RowProfiles k => leastOptimizer f xy) := by
  -- Closed coordinate sublevels give measurable coordinates and tuple.
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro i
  apply measurable_of_Iic
  intro a
  exact (isClosed_leastOptimizer_sublevel xy i a).measurableSet

/-- DOV L:zk-tilde: disjointness of paths encoded by measurable jump tuples is measurable by
`adjacentDisjoint_iff_jump_inequalities` and `zeroJump_adjacentDisjoint_iff`. -/
theorem measurableSet_adjacentDisjoint_of_measurable_jumps {k : ℕ} {ℓ : ℤ}
    (xy uv : TimeInterval) (hx : xy.val.1 ≤ uv.val.1) (hy : xy.val.2 ≤ uv.val.2)
    (t : RowProfiles k → jumpSimplex k xy) (u : RowProfiles k → jumpSimplex k uv)
    (ht : Measurable t) (hu : Measurable u) :
    MeasurableSet {f | ∃ (π : Path k ℓ xy) (ρ : Path k ℓ uv),
      HasJumpTimes π (t f) ∧ HasJumpTimes ρ (u f) ∧ AdjacentDisjoint π ρ} := by
  classical
  -- Each tuple has a path, and the closed jump inequalities characterize disjointness.
  cases k with
  | zero =>
      by_cases h : xy.val.2 ≤ uv.val.1
      · have he : {f | ∃ (π : Path 0 ℓ xy) (ρ : Path 0 ℓ uv),
            HasJumpTimes π (t f) ∧ HasJumpTimes ρ (u f) ∧ AdjacentDisjoint π ρ} = univ := by
          ext f
          simp only [mem_ofPred_eq, mem_univ, iff_true]
          obtain ⟨π, hπ⟩ := jump_tuple_has_path ℓ (t f)
          obtain ⟨ρ, hρ⟩ := jump_tuple_has_path ℓ (u f)
          exact ⟨π, ρ, hπ, hρ, (zeroJump_adjacentDisjoint_iff π ρ hx hy).2 h⟩
        rw [he]; exact MeasurableSet.univ
      · have he : {f | ∃ (π : Path 0 ℓ xy) (ρ : Path 0 ℓ uv),
            HasJumpTimes π (t f) ∧ HasJumpTimes ρ (u f) ∧ AdjacentDisjoint π ρ} = ∅ := by
          ext f
          simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
          rintro ⟨π, ρ, _, _, hd⟩
          exact h ((zeroJump_adjacentDisjoint_iff π ρ hx hy).1 hd)
        rw [he]; exact MeasurableSet.empty
  | succ k =>
      by_cases h : uv.val.1 < xy.val.2
      · have he : {f | ∃ (π : Path (k + 1) ℓ xy) (ρ : Path (k + 1) ℓ uv),
            HasJumpTimes π (t f) ∧ HasJumpTimes ρ (u f) ∧ AdjacentDisjoint π ρ} =
            {f | (t f).val 0 ≤ uv.val.1 ∧ xy.val.2 ≤ (u f).val (Fin.last k) ∧
              ∀ j : Fin k, (t f).val j.succ ≤ max uv.val.1 ((u f).val j.castSucc)} := by
          ext f
          simp only [mem_ofPred_eq]
          constructor
          · rintro ⟨π, ρ, hπ, hρ, hd⟩
            exact (adjacentDisjoint_iff_jump_inequalities π ρ (t f) (u f) hπ hρ hx hy).1 hd h
          · intro hs
            obtain ⟨π, hπ⟩ := jump_tuple_has_path ℓ (t f)
            obtain ⟨ρ, hρ⟩ := jump_tuple_has_path ℓ (u f)
            exact ⟨π, ρ, hπ, hρ,
              (adjacentDisjoint_iff_jump_inequalities π ρ (t f) (u f) hπ hρ hx hy).2 (fun _ => hs)⟩
        rw [he]
        have ht' (i : Fin (k + 1)) : Measurable (fun f => (t f).val i) :=
          (measurable_pi_apply i).comp (measurable_subtype_coe.comp ht)
        have hu' (i : Fin (k + 1)) : Measurable (fun f => (u f).val i) :=
          (measurable_pi_apply i).comp (measurable_subtype_coe.comp hu)
        have hc : MeasurableSet {f | ∀ j : Fin k, (t f).val j.succ ≤
            max uv.val.1 ((u f).val j.castSucc)} := by
          have heq : {f | ∀ j : Fin k, (t f).val j.succ ≤
              max uv.val.1 ((u f).val j.castSucc)} =
              ⋂ j : Fin k, {f | (t f).val j.succ ≤ max uv.val.1 ((u f).val j.castSucc)} := by
            ext f
            simp only [mem_ofPred_eq, mem_iInter]
          rw [heq]
          exact MeasurableSet.iInter fun j => measurableSet_le (ht' j.succ)
            ((measurable_const : Measurable (fun _ : RowProfiles (k + 1) => uv.val.1)).max (hu'
              j.castSucc))
        exact (measurableSet_le (ht' 0) measurable_const).inter
          ((measurableSet_le measurable_const (hu' (Fin.last k))).inter hc)
      · have he : {f | ∃ (π : Path (k + 1) ℓ xy) (ρ : Path (k + 1) ℓ uv),
            HasJumpTimes π (t f) ∧ HasJumpTimes ρ (u f) ∧ AdjacentDisjoint π ρ} = univ := by
          ext f
          simp only [mem_ofPred_eq, mem_univ, iff_true]
          obtain ⟨π, hπ⟩ := jump_tuple_has_path ℓ (t f)
          obtain ⟨ρ, hρ⟩ := jump_tuple_has_path ℓ (u f)
          exact ⟨π, ρ, hπ, hρ,
            (adjacentDisjoint_iff_jump_inequalities π ρ (t f) (u f) hπ hρ hx hy).2
              (fun hh => False.elim (h hh))⟩
        rw [he]; exact MeasurableSet.univ

/-- DOV L:close-not-dj: any pair of canonical extremal choices has a measurable
adjacent-disjoint event by `measurableSet_adjacentDisjoint_of_measurable_jumps`. -/
theorem measurableSet_extremal_adjacentDisjoint {k : ℕ} {ℓ : ℤ}
    (xy uv : TimeInterval) (hx : xy.val.1 ≤ uv.val.1) (hy : xy.val.2 ≤ uv.val.2)
    (leftGreat rightGreat : Bool) :
    MeasurableSet {f : RowProfiles k | ∃ (π : Path k ℓ xy) (ρ : Path k ℓ uv),
      HasJumpTimes π (if leftGreat then greatestOptimizer f xy else leastOptimizer f xy) ∧
      HasJumpTimes ρ (if rightGreat then greatestOptimizer f uv else leastOptimizer f uv) ∧
      AdjacentDisjoint π ρ} := by
  -- Apply the tuple criterion to each of the four canonical choices.
  cases leftGreat <;> cases rightGreat
  · exact measurableSet_adjacentDisjoint_of_measurable_jumps xy uv hx hy _ _
      (measurable_leastOptimizer xy) (measurable_leastOptimizer uv)
  · exact measurableSet_adjacentDisjoint_of_measurable_jumps xy uv hx hy _ _
      (measurable_leastOptimizer xy) (measurable_greatestOptimizer uv)
  · exact measurableSet_adjacentDisjoint_of_measurable_jumps xy uv hx hy _ _
      (measurable_greatestOptimizer xy) (measurable_leastOptimizer uv)
  · exact measurableSet_adjacentDisjoint_of_measurable_jumps xy uv hx hy _ _
      (measurable_greatestOptimizer xy) (measurable_greatestOptimizer uv)

end PathLaws.DL

end
