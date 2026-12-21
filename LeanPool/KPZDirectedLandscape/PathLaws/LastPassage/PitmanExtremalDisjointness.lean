/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteDisjointAttainment
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteExtremalGeodesicContinuity
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PitmanCanonicalMultipath

/-! # Pitman extremal disjointness -/

@[expose] public section

namespace PathLaws.DL

/-- DOV L:zk-tilde: moving the earlier jumps left and the later jumps right
preserves strict disjointness on the open overlap. -/
theorem adjacentDisjoint_of_jump_order {k : ℕ} {ℓ : ℤ} {a b : TimeInterval}
    (p p' : Path k ℓ a) (q q' : Path k ℓ b)
    (t t' : jumpSimplex k a) (u u' : jumpSimplex k b)
    (hp : HasJumpTimes p t) (hp' : HasJumpTimes p' t')
    (hq : HasJumpTimes q u) (hq' : HasJumpTimes q' u')
    (ha : a.val.1 ≤ b.val.1) (hb : a.val.2 ≤ b.val.2)
    (ht : ∀ i, t'.val i ≤ t.val i) (hu : ∀ i, u.val i ≤ u'.val i)
    (hd : AdjacentDisjoint p q) : AdjacentDisjoint p' q' := by
  -- The accepted jump characterization also covers endpoint and repeated jumps.
  cases k with
  | zero =>
    exact (zeroJump_adjacentDisjoint_iff p' q' ha hb).2
      ((zeroJump_adjacentDisjoint_iff p q ha hb).1 hd)
  | succ k =>
    apply (adjacentDisjoint_iff_jump_inequalities p' q' t' u' hp' hq' ha hb).2
    intro hover
    obtain ⟨hfirst, hlast, hinter⟩ :=
      (adjacentDisjoint_iff_jump_inequalities p q t u hp hq ha hb).1 hd hover
    exact ⟨(ht 0).trans hfirst, hlast.trans (hu (Fin.last k)),
      fun j => (ht j.succ).trans ((hinter j).trans (max_le_max le_rfl (hu j.castSucc)))⟩

/-- DOV L:zk-tilde: the opposite extremal optimizers are disjoint exactly
when the two-path value equals the sum of the individual values. -/
theorem extremal_disjoint_iff_lastPassage_sum {k : ℕ} {ℓ : ℤ}
    (f : RowProfiles k) (xy : Fin 2 → TimeInterval)
    (h : DisjointFamilyAdmissible k ℓ xy)
    (p : Path k ℓ (xy 0)) (q : Path k ℓ (xy 1))
    (hp : HasJumpTimes p (leastOptimizer f (xy 0)))
    (hq : HasJumpTimes q (greatestOptimizer f (xy 1))) :
    AdjacentDisjoint p q ↔
      lastPassage f (xy 0) + lastPassage f (xy 1) =
        disjointFamilyLastPassage f xy h := by
  classical
  have ha : (xy 0).val.1 ≤ (xy 1).val.1 := h.1 (by decide)
  have hb : (xy 0).val.2 ≤ (xy 1).val.2 := h.2.1 (by decide)
  obtain ⟨v, hv, hmax⟩ := disjointFamilyLastPassage_attained f xy h
  obtain ⟨v0, hv0, hmax0⟩ := lastPassage_attained_ordinary f (xy 0)
  obtain ⟨v1, hv1, hmax1⟩ := lastPassage_attained_ordinary f (xy 1)
  have bound (t : DisjointFamilyJumps k ℓ xy) :
      disjointFamilyLength f xy t ≤ lastPassage f (xy 0) + lastPassage f (xy 1) := by
    -- Each member is bounded by its individual last-passage value.
    have h0 := hmax0 (t.val 0)
    have h1 := hmax1 (t.val 1)
    rw [hv0] at h0
    rw [hv1] at h1
    simpa only [disjointFamilyLength, Fin.sum_univ_two] using add_le_add h0 h1
  constructor
  · intro hd
    -- The extremal pair is an admissible competitor and attains the upper bound.
    let paths : ∀ i, Path k ℓ (xy i) := Fin.cases p (fun i => Fin.cases q (fun j => Fin.elim0 j) i)
    have hpaths : ∀ i : Fin (2 - 1), AdjacentDisjoint
        (paths ⟨i.val, by omega⟩) (paths ⟨i.val + 1, by omega⟩) := by
      intro i
      have hi : i = 0 := Fin.ext (by omega)
      subst i
      change AdjacentDisjoint (paths 0) (paths 1)
      exact hd
    let ts : ∀ i, jumpSimplex k (xy i) :=
      Fin.cases (leastOptimizer f (xy 0)) (fun i => Fin.cases (greatestOptimizer f (xy 1)) (fun j
        => Fin.elim0 j) i)
    have hts : ∀ i, HasJumpTimes (paths i) (ts i) := by
      intro i
      fin_cases i
      · exact hp
      · exact hq
    let w : DisjointFamilyJumps k ℓ xy := ⟨ts, ⟨⟨paths, hpaths⟩, hts⟩⟩
    have hw := hmax w
    have hwval : disjointFamilyLength f xy w =
        lastPassage f (xy 0) + lastPassage f (xy 1) := by
      rw [disjointFamilyLength, Fin.sum_univ_two]
      change pathLength f (xy 0) (leastOptimizer f (xy 0)) +
        pathLength f (xy 1) (greatestOptimizer f (xy 1)) = _
      rw [(extremalOptimizer_spec f (xy 0)).1, (extremalOptimizer_spec f (xy 1)).2.1]
    rw [hwval, hv] at hw
    exact le_antisymm hw (hv ▸ bound v)
  · intro he
    -- Equality of the sums forces both members of an attaining pair to be optimal.
    have h0 := hmax0 (v.val 0)
    have h1 := hmax1 (v.val 1)
    rw [hv0] at h0
    rw [hv1] at h1
    have hvsum : pathLength f (xy 0) (v.val 0) + pathLength f (xy 1) (v.val 1) =
        lastPassage f (xy 0) + lastPassage f (xy 1) := by
      simpa only [disjointFamilyLength, Fin.sum_univ_two, ← he] using hv
    have hvopt0 : pathLength f (xy 0) (v.val 0) = lastPassage f (xy 0) := by linarith
    have hvopt1 : pathLength f (xy 1) (v.val 1) = lastPassage f (xy 1) := by linarith
    obtain ⟨r, hr⟩ := v.property
    have hd : AdjacentDisjoint (r.val 0) (r.val 1) := by
      have hh := r.property (0 : Fin (2 - 1))
      exact hh
    -- Replace both by the opposite extremizers using their coordinate order.
    exact adjacentDisjoint_of_jump_order (r.val 0) p (r.val 1) q
      (v.val 0) (leastOptimizer f (xy 0)) (v.val 1) (greatestOptimizer f (xy 1))
      (hr 0) hp (hr 1) hq ha hb
      ((extremalOptimizer_spec f (xy 0)).2.2 _ hvopt0).1
      ((extremalOptimizer_spec f (xy 1)).2.2 _ hvopt1).2 hd

/-- DOV L:zk-tilde: a singleton path family is admissible and has the
ordinary single-path last-passage value. -/
theorem singleton_family_lastPassage {k : ℕ} (ℓ : ℤ) (f : RowProfiles k)
    (a : TimeInterval) :
    ∃ h : DisjointFamilyAdmissible k ℓ (fun _ : Fin 1 => a),
      disjointFamilyLastPassage f (fun _ : Fin 1 => a) h = lastPassage f a := by
  classical
  -- An arbitrary jump tuple supplies the singleton family.
  obtain ⟨t, ht, hmax⟩ := lastPassage_attained_ordinary f a
  obtain ⟨p, hp⟩ := jump_tuple_has_path ℓ t
  let paths : ∀ _ : Fin 1, Path k ℓ a := fun _ => p
  have hd : ∀ i : Fin (1 - 1), AdjacentDisjoint
      (paths ⟨i.val, by omega⟩) (paths ⟨i.val + 1, by omega⟩) := by
    intro i
    exact Fin.elim0 i
  let v : DisjointFamilyJumps k ℓ (fun _ : Fin 1 => a) :=
    ⟨fun _ => t, ⟨⟨paths, hd⟩, fun _ => hp⟩⟩
  have h : DisjointFamilyAdmissible k ℓ (fun _ : Fin 1 => a) :=
    ⟨fun _ _ _ => le_rfl, fun _ _ _ => le_rfl, ⟨v⟩⟩
  refine ⟨h, ?_⟩
  -- Both suprema are attained and bound the other optimizer.
  obtain ⟨u, hu, hmaxu⟩ := disjointFamilyLastPassage_attained f _ h
  have hupper := hmax (u.val 0)
  have hlower := hmaxu v
  have huval : disjointFamilyLength f (fun _ : Fin 1 => a) u =
      pathLength f a (u.val 0) := by
    simp only [disjointFamilyLength, Fin.sum_univ_one]
  have hvval : disjointFamilyLength f (fun _ : Fin 1 => a) v = pathLength f a t := by
    simp only [disjointFamilyLength, Fin.sum_univ_one, v]
  rw [huval] at hu
  rw [hvval, huval] at hlower
  rw [← hu, ← ht]
  exact le_antisymm hupper hlower

/-- DOV L:zk-tilde: canonical Pitman action preserves each single-path
last-passage value, with the row reversal of the multipath interface. -/
theorem pitmanCanonicalAction_single_lastPassage {k : ℕ} (ℓ : ℤ)
    (f : Fin (k + 1) → NonnegativePath) (a : TimeInterval)
    (ha : 0 ≤ a.val.1) :
    lastPassage (fun j => ⟨fun t => f j.rev (Real.toNNReal t),
      (f j.rev).continuous.comp continuous_real_toNNReal⟩) a =
    lastPassage (fun j => ⟨fun t => pitmanCanonicalAction f j.rev (Real.toNNReal t),
      (pitmanCanonicalAction f j.rev).continuous.comp continuous_real_toNNReal⟩) a := by
  -- The singleton family has the single-path value on either profile.
  obtain ⟨h, hf⟩ := singleton_family_lastPassage ℓ
    (fun j => ⟨fun t => f j.rev (Real.toNNReal t),
      (f j.rev).continuous.comp continuous_real_toNNReal⟩) a
  obtain ⟨h', hg⟩ := singleton_family_lastPassage ℓ
    (fun j => ⟨fun t => pitmanCanonicalAction f j.rev (Real.toNNReal t),
      (pitmanCanonicalAction f j.rev).continuous.comp continuous_real_toNNReal⟩) a
  have hi := pitmanCanonicalAction_multipath ℓ f (fun _ : Fin 1 => a) h (fun _ => ha)
  rw [hf] at hi
  exact hi.trans hg

/-- DOV L:zk-tilde: canonical melonization preserves disjointness of the
earlier least and later greatest finite optimizers. The profiles are read in
the row-reversal convention of `pitmanCanonicalAction_multipath`. -/
theorem pitmanCanonicalAction_extremal_disjoint_iff {k : ℕ} (ℓ : ℤ)
    (f : Fin (k + 1) → NonnegativePath) (xy : Fin 2 → TimeInterval)
    (h : DisjointFamilyAdmissible k ℓ xy)
    (hnonneg : ∀ i, 0 ≤ (xy i).val.1) :
    let F : RowProfiles k := fun j => ⟨fun t => f j.rev (Real.toNNReal t),
      (f j.rev).continuous.comp continuous_real_toNNReal⟩
    let G : RowProfiles k := fun j => ⟨fun t => pitmanCanonicalAction f j.rev (Real.toNNReal t),
      (pitmanCanonicalAction f j.rev).continuous.comp continuous_real_toNNReal⟩
    ∀ (p p' : Path k ℓ (xy 0)) (q q' : Path k ℓ (xy 1)),
      HasJumpTimes p (leastOptimizer F (xy 0)) →
      HasJumpTimes q (greatestOptimizer F (xy 1)) →
      HasJumpTimes p' (leastOptimizer G (xy 0)) →
      HasJumpTimes q' (greatestOptimizer G (xy 1)) →
      (AdjacentDisjoint p q ↔ AdjacentDisjoint p' q') := by
  dsimp only
  intro p p' q q' hp hq hp' hq'
  -- The two criteria reduce disjointness to equality of last-passage values.
  rw [extremal_disjoint_iff_lastPassage_sum _ xy h p q hp hq,
    extremal_disjoint_iff_lastPassage_sum _ xy h p' q' hp' hq']
  -- Invariance applies to the two singleton intervals and to the pair.
  rw [pitmanCanonicalAction_single_lastPassage ℓ f (xy 0) (hnonneg 0),
    pitmanCanonicalAction_single_lastPassage ℓ f (xy 1) (hnonneg 1),
    pitmanCanonicalAction_multipath ℓ f xy h hnonneg]

end PathLaws.DL

end
