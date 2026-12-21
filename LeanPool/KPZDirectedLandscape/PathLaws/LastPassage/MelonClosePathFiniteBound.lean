/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PitmanGreeneEndpoint
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PitmanExtremalDisjointness

/-! # Melon close path finite bound -/

@[expose] public section

open Set

namespace PathLaws.DL

/-- DOV L:close-not-dj: disjointness of the two greatest optimizers implies
disjointness after replacing the earlier one by the least optimizer. -/
theorem greatest_disjoint_implies_least_disjoint {k : ℕ} {ℓ : ℤ}
    (f : RowProfiles k) (a b : TimeInterval)
    (ha : a.val.1 ≤ b.val.1) (hb : a.val.2 ≤ b.val.2)
    (p p' : Path k ℓ a) (q : Path k ℓ b)
    (hp : HasJumpTimes p (greatestOptimizer f a))
    (hp' : HasJumpTimes p' (leastOptimizer f a))
    (hq : HasJumpTimes q (greatestOptimizer f b))
    (hd : AdjacentDisjoint p q) : AdjacentDisjoint p' q := by
  -- The least optimizer is coordinatewise below the greatest one.
  have hle := ((extremalOptimizer_spec f a).2.2 _
    (extremalOptimizer_spec f a).2.1).1
  -- Moving the earlier jumps left preserves disjointness.
  exact adjacentDisjoint_of_jump_order p p' q q _ _ _ _ hp hp' hq hq
    ha hb hle (fun _ => le_rfl) hd

/-- DOV L:zk-tilde: the mixed-extremal disjointness events agree for input
rows and their canonical melon on nonnegative admissible intervals, by
`pitmanCanonicalAction_extremal_disjoint_iff`. -/
theorem pitman_mixed_disjoint_event_iff {k : ℕ} (ℓ : ℤ)
    (f : Fin (k + 1) → NonnegativePath) (xy : Fin 2 → TimeInterval)
    (h : DisjointFamilyAdmissible k ℓ xy) (hnonneg : ∀ i, 0 ≤ (xy i).val.1) :
    let F : RowProfiles k := fun j => ⟨fun t => f j.rev (Real.toNNReal t),
      (f j.rev).continuous.comp continuous_real_toNNReal⟩
    let G : RowProfiles k := fun j => ⟨fun t => pitmanCanonicalAction f j.rev (Real.toNNReal t),
      (pitmanCanonicalAction f j.rev).continuous.comp continuous_real_toNNReal⟩
    (∃ (p : Path k ℓ (xy 0)) (q : Path k ℓ (xy 1)),
      HasJumpTimes p (leastOptimizer F (xy 0)) ∧
      HasJumpTimes q (greatestOptimizer F (xy 1)) ∧ AdjacentDisjoint p q) ↔
    (∃ (p : Path k ℓ (xy 0)) (q : Path k ℓ (xy 1)),
      HasJumpTimes p (leastOptimizer G (xy 0)) ∧
      HasJumpTimes q (greatestOptimizer G (xy 1)) ∧ AdjacentDisjoint p q) := by
  dsimp only
  -- Construct paths representing each of the four extremal jump tuples.
  obtain ⟨p, hp⟩ := jump_tuple_has_path ℓ (leastOptimizer
    (fun j => ⟨fun t => f j.rev (Real.toNNReal t),
      (f j.rev).continuous.comp continuous_real_toNNReal⟩) (xy 0))
  obtain ⟨q, hq⟩ := jump_tuple_has_path ℓ (greatestOptimizer
    (fun j => ⟨fun t => f j.rev (Real.toNNReal t),
      (f j.rev).continuous.comp continuous_real_toNNReal⟩) (xy 1))
  obtain ⟨p', hp'⟩ := jump_tuple_has_path ℓ (leastOptimizer
    (fun j => ⟨fun t => pitmanCanonicalAction f j.rev (Real.toNNReal t),
      (pitmanCanonicalAction f j.rev).continuous.comp continuous_real_toNNReal⟩) (xy 0))
  obtain ⟨q', hq'⟩ := jump_tuple_has_path ℓ (greatestOptimizer
    (fun j => ⟨fun t => pitmanCanonicalAction f j.rev (Real.toNNReal t),
      (pitmanCanonicalAction f j.rev).continuous.comp continuous_real_toNNReal⟩) (xy 1))
  -- The accepted invariance applies to any representatives of the tuples.
  constructor
  · rintro ⟨r, s, hr, hs, hd⟩
    exact ⟨p', q', hp', hq',
      (pitmanCanonicalAction_extremal_disjoint_iff ℓ f xy h hnonneg
        r p' s q' hr hs hp' hq').1 hd⟩
  · rintro ⟨r, s, hr, hs, hd⟩
    exact ⟨p, q, hp, hq,
      (pitmanCanonicalAction_extremal_disjoint_iff ℓ f xy h hnonneg
        p r q s hp hq hr hs).2 hd⟩

/-- DOV L:close-not-dj: on ordered rows pinned at zero, the least optimizer
starting at zero jumps immediately. -/
theorem leastOptimizer_zero_jumps_of_ordered {n : ℕ} (f : RowProfiles n)
    (T : ℝ) (hT : 0 ≤ T) (hzero : ∀ i, f i 0 = 0)
    (horder : ∀ j : Fin n, ∀ s ∈ Icc (0 : ℝ) T, f j.castSucc s ≤ f j.succ s) :
    ∀ i, (leastOptimizer f ⟨(0, T), hT⟩).val i = 0 := by
  let xy : TimeInterval := ⟨(0, T), hT⟩
  let z : jumpSimplex n xy :=
    ⟨fun _ => 0, ⟨⟨fun _ => le_rfl, fun _ => hT⟩, fun _ _ _ => le_rfl⟩⟩
  -- The zero tuple has zero gap sum, while every other tuple has nonnegative gaps.
  have hz : gapSum f z = 0 := by simp [gapSum, gap, z, hzero]
  obtain ⟨p, hp, hmax⟩ := lastPassage_attained_ordinary f xy
  have hp₀ : 0 ≤ gapSum f p := by
    apply Finset.sum_nonneg
    intro i _
    exact sub_nonneg.mpr (horder i (p.val i) ⟨p.property.1.1 i, p.property.1.2 i⟩)
  -- The endpoint-minus-gap formula shows that the zero tuple is optimal.
  have hopt : pathLength f xy z = lastPassage f xy := by
    apply le_antisymm ((hmax z).trans_eq hp)
    rw [← hp, pathLength_eq_endpoints_sub_gapSum_aux, pathLength_eq_endpoints_sub_gapSum_aux, hz]
    linarith
  -- The least optimizer lies below that tuple and within the interval.
  intro i
  exact le_antisymm ((extremalOptimizer_spec f xy).2.2 z hopt |>.1 i)
    ((leastOptimizer f xy).property.1.1 i)

/-- DOV L:close-not-dj: the canonical melon has a zero-jump least optimizer
from time zero, using `pitmanCanonicalAction_ordered` and its pinning. -/
theorem melon_leastOptimizer_zero_jumps {n : ℕ} (f : Fin (n + 1) → NonnegativePath)
    (hzero : ∀ i, f i 0 = 0) (T : ℝ) (hT : 0 ≤ T) :
    ∀ i, (leastOptimizer
      (fun j => ⟨fun s => pitmanCanonicalAction f j.rev (Real.toNNReal s),
        (pitmanCanonicalAction f j.rev).continuous.comp continuous_real_toNNReal⟩)
      ⟨(0, T), hT⟩).val i = 0 := by
  let g : RowProfiles n := fun j =>
    ⟨fun s => pitmanCanonicalAction f j.rev (Real.toNNReal s),
      (pitmanCanonicalAction f j.rev).continuous.comp continuous_real_toNNReal⟩
  -- Canonical Pitman action preserves the zero pinning.
  have hgzero : ∀ i, g i 0 = 0 := by
    intro i
    change pitmanCanonicalAction f i.rev (Real.toNNReal 0) = 0
    simpa using pitmanCanonicalAction_zero f hzero i.rev
  -- Reversal puts the canonical output in increasing row order.
  have hgorder : ∀ j : Fin n, ∀ s ∈ Icc (0 : ℝ) T,
      g j.castSucc s ≤ g j.succ s := by
    intro j s _hs
    have hidx : (⟨(j.succ).rev.val + 1, by
        simp only [Fin.val_rev, Fin.val_succ]; omega⟩ : Fin (n + 1)) =
        (j.castSucc).rev := by
      apply Fin.ext
      simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
      omega
    change pitmanCanonicalAction f (j.castSucc).rev (Real.toNNReal s) ≤
      pitmanCanonicalAction f (j.succ).rev (Real.toNNReal s)
    rw [← hidx]
    exact pitmanCanonicalAction_ordered f hzero (j.succ).rev
      (by simp only [Fin.val_rev, Fin.val_succ]; omega) (Real.toNNReal s)
  -- Apply the zero-start optimizer calculation to the actual output.
  exact leastOptimizer_zero_jumps_of_ordered g T hT hgzero hgorder

/-- DOV L:close-not-dj: for a zero-jump earlier path, disjointness is
characterized by the physical time of the later path's final jump. -/
theorem adjacentDisjoint_zero_tuple_iff {k : ℕ} {ℓ : ℤ}
    {xy uv : TimeInterval} (π : Path (k + 1) ℓ xy) (ρ : Path (k + 1) ℓ uv)
    (t : jumpSimplex (k + 1) xy) (u : jumpSimplex (k + 1) uv)
    (hπ : HasJumpTimes π t) (hρ : HasJumpTimes ρ u)
    (hzero : xy.val.1 = 0) (hz : ∀ i, t.val i = 0)
    (hx : xy.val.1 ≤ uv.val.1) (hy : xy.val.2 ≤ uv.val.2) :
    AdjacentDisjoint π ρ ↔ (uv.val.1 < xy.val.2 → xy.val.2 ≤ u.val (Fin.last k)) := by
  -- The closed jump inequalities reduce to the final inequality.
  rw [adjacentDisjoint_iff_jump_inequalities π ρ t u hπ hρ hx hy]
  have hx₀ : 0 ≤ uv.val.1 := hzero ▸ hx
  constructor
  · exact fun h hover => (h hover).2.1
  · intro h hover
    exact ⟨by simpa [hz] using hx₀, h hover,
      fun j => by simpa [hz] using hx₀.trans (le_max_left uv.val.1 (u.val j.castSucc))⟩

/-- DOV L:close-not-dj and E:pbigg: shortening the
earlier interval to start at zero preserves the disjointness event when the
new endpoint remains inside the strict overlap. -/
theorem ordered_zero_start_disjoint_of_disjoint {k : ℕ} {ℓ : ℤ}
    (f : RowProfiles (k + 1)) (a b : TimeInterval) (T : ℝ) (hT : 0 ≤ T)
    (ha0 : 0 ≤ a.val.1)
    (ha : a.val.1 ≤ b.val.1) (hb : a.val.2 ≤ b.val.2)
    (hb0 : 0 ≤ b.val.1) (hTend : T ≤ a.val.2) (hover : b.val.1 < T)
    (p : Path (k + 1) ℓ a) (q : Path (k + 1) ℓ b)
    (hp : HasJumpTimes p (leastOptimizer f a))
    (hq : HasJumpTimes q (greatestOptimizer f b)) (hd : AdjacentDisjoint p q) :
    ∃ p' : Path (k + 1) ℓ ⟨(0, T), hT⟩,
      HasJumpTimes p' (leastOptimizer f ⟨(0, T), hT⟩) ∧ AdjacentDisjoint p' q := by
  -- Endpoint monotonicity moves the earlier least jump tuple to the left.
  have hm := (extremalOptimizer_mono f ⟨(0, T), hT⟩ a ha0 hTend).1
  obtain ⟨p', hp'⟩ := jump_tuple_has_path ℓ (leastOptimizer f ⟨(0, T), hT⟩)
  refine ⟨p', hp', ?_⟩
  -- The closed jump inequalities persist on the shortened interval.
  apply (adjacentDisjoint_iff_jump_inequalities p' q _ _ hp' hq hb0
    (hTend.trans hb)).2
  intro _
  have hi := (adjacentDisjoint_iff_jump_inequalities p q _ _ hp hq ha hb).1 hd
    (lt_of_lt_of_le hover hTend)
  exact ⟨(hm 0).trans hi.1, hTend.trans hi.2.1,
    fun j => (hm j.succ).trans (hi.2.2 j)⟩

end PathLaws.DL

end
