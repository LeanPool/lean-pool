/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteExtremalGeodesicContinuity
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FinitePathCode
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FinitePathSplicing

/-! # Finite extremal geodesic tree -/

@[expose] public section

namespace PathLaws.DL

/-- Lean completed-graph bookkeeping: occupied rows at two strictly ordered
times are ordered, including at simultaneous jumps. This uses the completed
graph of DOV SS:lpp for the two cuts in P:tree-structure. -/
theorem path_occupied_rows_mono {N : ℕ} {l r : Fin (N + 1)}
    {xy : TimeInterval} (γ : jumpSimplex (r.val - l.val) xy)
    {s t : ℝ} {a b : Fin (N + 1)} (hst : s < t)
    (ha : pathOccupies l r xy γ s a) (hb : pathOccupies l r xy γ t b) :
    a ≤ b := by
  -- A reversed row order would put one jump both before s and after t.
  obtain ⟨i, hi, his, _⟩ := ha
  obtain ⟨j, hj, _, hjt⟩ := hb
  by_contra h
  have hji : j.val < i.val := by
    have : b.val < a.val := (Fin.lt_def).mp (lt_of_not_ge h)
    omega
  have hm := γ.property.2
  -- Extended endpoint timestamps are monotone as well.
  have hmid : Simplex.withEndpoints (r.val - l.val) xy.val.1 xy.val.2 γ.val j.succ ≤
      Simplex.withEndpoints (r.val - l.val) xy.val.1 xy.val.2 γ.val i.castSucc := by
    let v : Fin (r.val - l.val) := ⟨i.val - 1, by have := i.isLt; omega⟩
    let w : Fin (r.val - l.val) := ⟨j.val, by have := i.isLt; omega⟩
    have ev : v.succ.castSucc = i.castSucc := Fin.ext (by dsimp [v]; omega)
    have ew : w.succ.castSucc = j.succ := Fin.ext (by dsimp [w])
    rw [← ev, ← ew]
    simpa only [Simplex.withEndpoints, ← Fin.succ_castSucc, Fin.cons_succ,
      Fin.snoc_castSucc] using
      hm (show w ≤ v by change j.val ≤ i.val - 1; omega)
  linarith

/-- DOV E:jump and §2.1: the actual path value is an occupied row of the
completed graph, including at simultaneous jumps. -/
theorem path_value_occupies {k : ℕ} {ℓ : ℤ} {xy : TimeInterval}
    (p : Path k ℓ xy) (t : jumpSimplex k xy) (hp : HasJumpTimes p t)
    (s : Set.Icc xy.val.1 xy.val.2) :
    ∃ q : Fin (k + 1), ℓ - (q.val : ℤ) = p.val s ∧
      pathOccupies 0 (Fin.last k) xy t s.val q := by
  -- The actual rank determines the row index in the completed graph.
  have hb := path_value_bounds p s
  let n := (ℓ - p.val s).toNat
  have hn : (n : ℤ) = ℓ - p.val s := Int.toNat_of_nonneg (by omega)
  have hnk : n ≤ k := by omega
  let q : Fin (k + 1) := ⟨n, by omega⟩
  refine ⟨q, by dsimp [q]; omega, q, ?_, ?_, ?_⟩
  · simp
  · -- The preceding jump has occurred, unless this is the first row.
    by_cases hz : n = 0
    · have he : q.castSucc = 0 := Fin.ext (by dsimp [q]; omega)
      simpa [he, Simplex.withEndpoints] using s.property.1
    · let j : Fin k := ⟨n - 1, by omega⟩
      have hj : t.val j ≤ s.val := by
        by_contra h
        have hbefore := (hp j s).1 (lt_of_not_ge h)
        dsimp [rowLevel, j] at hbefore
        omega
      have he : q.castSucc = j.succ.castSucc := Fin.ext (by dsimp [q, j]; omega)
      simpa [he, Simplex.withEndpoints] using hj
  · -- The next jump has not occurred, unless this is the last row.
    by_cases hz : n = k
    · have he : q.succ = Fin.last (k + 1) := Fin.ext (by dsimp [q]; omega)
      simpa [he, Simplex.withEndpoints] using s.property.2
    · let j : Fin k := ⟨n, by omega⟩
      have hj : s.val < t.val j := by
        by_contra h
        have hafter := (hp j s).2 (le_of_not_gt h)
        dsimp [rowLevel, j] at hafter
        omega
      have he : q.succ = j.succ.castSucc := Fin.ext (by dsimp [q, j])
      simpa [he, Simplex.withEndpoints] using hj.le

/-- Lean completed-graph bookkeeping: a common actual path point is a common
occupied point of the two graphs, including when several jumps coincide.
This connects the completed graph of DOV SS:lpp to the cuts in P:tree-structure. -/
theorem common_path_value_occupies {k : ℕ} {ℓ : ℤ} {xy uv : TimeInterval}
    (p : Path k ℓ xy) (q : Path k ℓ uv)
    (t : jumpSimplex k xy) (u : jumpSimplex k uv)
    (hp : HasJumpTimes p t) (hq : HasJumpTimes q u)
    (s : ℝ) (hs : s ∈ Set.Icc xy.val.1 xy.val.2)
    (hs' : s ∈ Set.Icc uv.val.1 uv.val.2)
    (heq : p.val ⟨s, hs⟩ = q.val ⟨s, hs'⟩) :
    ∃ r : Fin (k + 1), ℓ - (r.val : ℤ) = p.val ⟨s, hs⟩ ∧
      pathOccupies 0 (Fin.last k) xy t s r ∧
      pathOccupies 0 (Fin.last k) uv u s r := by
  -- Equal actual ranks identify the two occupied row indices.
  obtain ⟨a, ha, hpa⟩ := path_value_occupies p t hp ⟨s, hs⟩
  obtain ⟨b, hb, hqb⟩ := path_value_occupies q u hq ⟨s, hs'⟩
  have hab : a = b := by
    apply Fin.ext
    omega
  exact ⟨a, ha, hpa, hab ▸ hqb⟩

private theorem full_occupation_iff {k : ℕ} {xy : TimeInterval}
    (A : jumpSimplex k xy) (s : ℝ) (a : Fin (k + 1)) :
    pathOccupies 0 (Fin.last k) xy A s a ↔
      s ∈ Set.Icc xy.val.1 xy.val.2 ∧
      (∀ i : Fin k, i.val < a.val → A.val i ≤ s) ∧
      (∀ i : Fin k, a.val ≤ i.val → s ≤ A.val i) := by
  constructor
  · intro h
    have hb := pathOccupies_bounds (Fin.zero_le _) h
    obtain ⟨j, hj, hleft, hright⟩ := h
    have he : j = a := Fin.ext (by simpa using hj)
    subst j
    refine ⟨⟨hb.2.2.1, hb.2.2.2⟩, ?_, ?_⟩
    · -- Bound all incoming jumps by the entry timestamp.
      revert hleft
      refine Fin.cases ?_ (fun j => ?_) a
      · intro htime i hi
        clear htime
        exact (Nat.not_lt_zero i.val hi).elim
      · intro htime i hi
        change i.val < j.val + 1 at hi
        have h := A.property.2 (show i ≤ j by change i.val ≤ j.val; omega)
        exact h.trans (by simpa [Simplex.withEndpoints] using htime)
    · -- Bound all outgoing jumps by the exit timestamp.
      revert hright
      refine Fin.lastCases ?_ (fun j => ?_) a
      · intro htime i hi
        clear htime
        exact (Nat.not_le_of_lt i.isLt hi).elim
      · intro htime i hi
        exact (show s ≤ A.val j by simpa [Simplex.withEndpoints] using htime).trans
          (A.property.2 hi)
  · rintro ⟨hs, hpre, hsuf⟩
    -- The immediately adjacent timestamps suffice to bracket s.
    refine ⟨a, by simp, ?_, ?_⟩
    · revert hpre
      refine Fin.cases ?_ (fun j => ?_) a
      · intro _
        simpa [Simplex.withEndpoints] using hs.1
      · intro h
        simpa [Simplex.withEndpoints] using h j (Nat.lt_succ_self _)
    · revert hsuf
      refine Fin.lastCases ?_ (fun j => ?_) a
      · intro _
        simpa [Simplex.withEndpoints] using hs.2
      · intro h
        simpa [Simplex.withEndpoints] using h j le_rfl

private theorem exchange_full {k : ℕ} (f : RowProfiles k)
    {xy uv : TimeInterval} (A : jumpSimplex k xy) (B : jumpSimplex k uv)
    {s : ℝ} {a : Fin (k + 1)}
    (ha : pathOccupies 0 (Fin.last k) xy A s a)
    (hb : pathOccupies 0 (Fin.last k) uv B s a) :
    ∃ (xv uy : TimeInterval) (C : jumpSimplex k xv) (D : jumpSimplex k uy),
      xv.val = (xy.val.1, uv.val.2) ∧ uy.val = (uv.val.1, xy.val.2) ∧
      (∀ i, C.val i = if i.val < a.val then A.val i else B.val i) ∧
      (∀ i, D.val i = if i.val < a.val then B.val i else A.val i) ∧
      pathLength f xv C + pathLength f uy D = pathLength f xy A + pathLength f uv B := by
  -- Specialize the accepted exchange to the full common row range.
  obtain ⟨_, _, hC, hD, C, D, hCp, hCs, hDp, hDs, hlen⟩ :=
    finite_paths_exchange f (Fin.zero_le (Fin.last k)) (Fin.zero_le (Fin.last k))
      xy uv A B ha hb
  have hf (h : (0 : Fin (k + 1)) ≤ Fin.last k) : rowSlice f 0 (Fin.last k) h = f := by
    funext i
    exact congrArg f (Fin.ext (Nat.zero_add i.val))
  simp only [hf] at hlen
  refine ⟨⟨_, hC⟩, ⟨_, hD⟩, C, D, rfl, rfl, ?_, ?_, hlen⟩
  · intro i
    split_ifs with hi
    · exact hCp i i rfl (by simpa using hi)
    · exact hCs i i rfl (by simpa using Nat.le_of_not_lt hi)
  · intro i
    split_ifs with hi
    · exact hDp i i rfl (by simpa using hi)
    · exact hDs i i rfl (by simpa using Nat.le_of_not_lt hi)

private theorem exchanged_occupies_later {k : ℕ} {xy uv xv : TimeInterval}
    (A : jumpSimplex k xy) (B : jumpSimplex k uv) (C : jumpSimplex k xv)
    {s t : ℝ} {a b : Fin (k + 1)} (hst : s < t)
    (hxv : xv.val = (xy.val.1, uv.val.2))
    (hC : ∀ i, C.val i = if i.val < a.val then A.val i else B.val i)
    (hAs : pathOccupies 0 (Fin.last k) xy A s a)
    (hBs : pathOccupies 0 (Fin.last k) uv B s a)
    (hBt : pathOccupies 0 (Fin.last k) uv B t b) :
    pathOccupies 0 (Fin.last k) xv C t b := by
  -- At the later cut the retained prefix is already past and the suffix is unchanged.
  have hab : a.val ≤ b.val := path_occupied_rows_mono (l := 0) (r := Fin.last k) B hst hBs hBt
  have ha := (full_occupation_iff A s a).mp hAs
  have hb := (full_occupation_iff B t b).mp hBt
  apply (full_occupation_iff C t b).mpr
  refine ⟨?_, ?_, ?_⟩
  · rw [hxv]
    exact ⟨ha.1.1.trans hst.le, hb.1.2⟩
  · intro i hi
    rw [hC]
    split_ifs with h
    · exact (ha.2.1 i h).trans hst.le
    · exact hb.2.1 i hi
  · intro i hi
    rw [hC, ite_eq_right (Nat.not_lt_of_ge (hab.trans hi))]
    exact hb.2.2 i hi

private theorem exchange_middle {k : ℕ} (f : RowProfiles k)
    {xy uv : TimeInterval} (A : jumpSimplex k xy) (B : jumpSimplex k uv)
    {s t : ℝ} {a b : Fin (k + 1)} (hst : s < t)
    (hAs : pathOccupies 0 (Fin.last k) xy A s a)
    (hBs : pathOccupies 0 (Fin.last k) uv B s a)
    (hAt : pathOccupies 0 (Fin.last k) xy A t b)
    (hBt : pathOccupies 0 (Fin.last k) uv B t b) :
    ∃ (E : jumpSimplex k xy) (F : jumpSimplex k uv),
      (∀ i, a.val ≤ i.val → i.val < b.val → E.val i = B.val i ∧ F.val i = A.val i) ∧
      pathLength f xy E + pathLength f uv F = pathLength f xy A + pathLength f uv B := by
  -- Exchange at the first point and transport occupation to the later point.
  obtain ⟨xv, uy, C, D, hxv, huy, hC, hD, h₁⟩ := exchange_full f A B hAs hBs
  have hCt := exchanged_occupies_later A B C hst hxv hC hAs hBs hBt
  have hDt := exchanged_occupies_later B A D hst huy hD hBs hAs hAt
  -- A second exchange restores both terminal times and preserves total length.
  obtain ⟨xy', uv', E, F, hxy', huv', hE, hF, h₂⟩ := exchange_full f C D hCt hDt
  have exy : xy' = xy := Subtype.ext (by rw [hxy', hxv, huy])
  have euv : uv' = uv := Subtype.ext (by rw [huv', huy, hxv])
  subst xy'
  subst uv'
  refine ⟨E, F, ?_, h₂.trans h₁⟩
  intro i hai hib
  exact ⟨by rw [hE, ite_eq_left hib, hC, ite_eq_right (Nat.not_lt_of_ge hai)],
    by rw [hF, ite_eq_left hib, hD, ite_eq_right (Nat.not_lt_of_ge hai)]⟩

private theorem middle_jumps_eq {k : ℕ} (f : RowProfiles k)
    {xy uv : TimeInterval} (A : jumpSimplex k xy) (B : jumpSimplex k uv)
    (hA : pathLength f xy A = lastPassage f xy)
    (hB : pathLength f uv B = lastPassage f uv)
    (hext :
      ((∀ E : jumpSimplex k xy, pathLength f xy E = lastPassage f xy →
        ∀ i, A.val i ≤ E.val i) ∧
       (∀ F : jumpSimplex k uv, pathLength f uv F = lastPassage f uv →
        ∀ i, B.val i ≤ F.val i)) ∨
      ((∀ E : jumpSimplex k xy, pathLength f xy E = lastPassage f xy →
        ∀ i, E.val i ≤ A.val i) ∧
       (∀ F : jumpSimplex k uv, pathLength f uv F = lastPassage f uv →
        ∀ i, F.val i ≤ B.val i)))
    {s t : ℝ} {a b : Fin (k + 1)} (hst : s < t)
    (hAs : pathOccupies 0 (Fin.last k) xy A s a)
    (hBs : pathOccupies 0 (Fin.last k) uv B s a)
    (hAt : pathOccupies 0 (Fin.last k) xy A t b)
    (hBt : pathOccupies 0 (Fin.last k) uv B t b) :
    ∀ i : Fin k, a.val ≤ i.val → i.val < b.val → A.val i = B.val i := by
  -- DOV P:tree-structure invokes L:geod-btw and uniqueness of the common
  -- extremal restriction. The two exchanges implement this step in Lean.
  -- Each replacement length is at most the corresponding attained maximum.
  obtain ⟨E, F, hmiddle, hlen⟩ := exchange_middle f A B hst hAs hBs hAt hBt
  obtain ⟨X, hX, hmaxX⟩ := lastPassage_attained_ordinary f xy
  obtain ⟨Y, hY, hmaxY⟩ := lastPassage_attained_ordinary f uv
  have hE := (hmaxX E).trans_eq hX
  have hF := (hmaxY F).trans_eq hY
  -- Conservation of the sum forces both replacements to be maximizing.
  rw [hA, hB] at hlen
  have hEopt : pathLength f xy E = lastPassage f xy := by linarith only [hlen, hE, hF]
  have hFopt : pathLength f uv F = lastPassage f uv := by linarith only [hlen, hE, hF]
  -- Extremality in both directions forces equality of the middle coordinates.
  intro i hai hib
  obtain ⟨e, g⟩ := hmiddle i hai hib
  rcases hext with ⟨hminA, hminB⟩ | ⟨hmaxA, hmaxB⟩
  · exact le_antisymm ((hminA E hEopt i).trans_eq e) ((hminB F hFopt i).trans_eq g)
  · exact le_antisymm (g.symm.trans_le (hmaxB F hFopt i))
      (e.symm.trans_le (hmaxA E hEopt i))

private theorem path_le_of_jump_thresholds {k : ℕ} {ℓ : ℤ} {xy uv : TimeInterval}
    (p : Path k ℓ xy) (q : Path k ℓ uv)
    (A : jumpSimplex k xy) (B : jumpSimplex k uv)
    (hp : HasJumpTimes p A) (hq : HasJumpTimes q B)
    (z : ℝ) (hz : z ∈ Set.Icc xy.val.1 xy.val.2) (hz' : z ∈ Set.Icc uv.val.1 uv.val.2)
    (h : ∀ i, B.val i ≤ z → A.val i ≤ z) :
    p.val ⟨z, hz⟩ ≤ q.val ⟨z, hz'⟩ := by
  -- A reversed order of ranks would produce a cut crossed only by q.
  by_contra hn
  have hb := path_value_bounds q ⟨z, hz'⟩
  have hc := path_value_bounds p ⟨z, hz⟩
  let n := (ℓ - p.val ⟨z, hz⟩).toNat
  have hn' : (n : ℤ) = ℓ - p.val ⟨z, hz⟩ := Int.toNat_of_nonneg (by omega)
  let i : Fin k := ⟨n, by omega⟩
  have hB : B.val i ≤ z := by
    by_contra hi
    have hbefore := (hq i ⟨z, hz'⟩).1 (lt_of_not_ge hi)
    dsimp [rowLevel, i] at hbefore
    omega
  have hafter := (hp i ⟨z, hz⟩).2 (h i hB)
  dsimp [rowLevel, i] at hafter
  omega

/-- The cut inequalities DOV E:jump transfer coordinatewise jump-time order
to path ranks at every common time. This applies the endpoint monotonicity
of DOV L:mono-path to the actual ranks used in P:tree-structure. -/
theorem path_values_mono_of_jump_times {k : ℕ} {ℓ : ℤ} {xy uv : TimeInterval}
    (p : Path k ℓ xy) (q : Path k ℓ uv)
    (t : jumpSimplex k xy) (u : jumpSimplex k uv)
    (hp : HasJumpTimes p t) (hq : HasJumpTimes q u)
    (htu : ∀ j, t.val j ≤ u.val j)
    (s : ℝ) (hs : s ∈ Set.Icc xy.val.1 xy.val.2)
    (hs' : s ∈ Set.Icc uv.val.1 uv.val.2) :
    p.val ⟨s, hs⟩ ≤ q.val ⟨s, hs'⟩ := by
  -- A jump of q by time s implies the corresponding jump of p by transitivity.
  exact path_le_of_jump_thresholds p q t u hp hq s hs hs' (fun i hi =>
    (htu i).trans hi)

/-- The coincidence times of the actual finite paths in their common time
domain, as in DOV P:tree-structure. -/
def pathCoincidenceTimes {k : ℕ} {ℓ : ℤ} {xy uv : TimeInterval}
    (p : Path k ℓ xy) (q : Path k ℓ uv) : Set ℝ :=
  {s | ∃ (hs : s ∈ Set.Icc xy.val.1 xy.val.2) (hs' : s ∈ Set.Icc uv.val.1 uv.val.2),
    p.val ⟨s, hs⟩ = q.val ⟨s, hs'⟩}

private theorem coincidence_ordConnected {k : ℕ} {ℓ : ℤ} (f : RowProfiles k)
    {xy uv : TimeInterval} (p : Path k ℓ xy) (q : Path k ℓ uv)
    (A : jumpSimplex k xy) (B : jumpSimplex k uv)
    (hp : HasJumpTimes p A) (hq : HasJumpTimes q B)
    (hA : pathLength f xy A = lastPassage f xy)
    (hB : pathLength f uv B = lastPassage f uv)
    (hext :
      ((∀ E : jumpSimplex k xy, pathLength f xy E = lastPassage f xy →
        ∀ i, A.val i ≤ E.val i) ∧
       (∀ F : jumpSimplex k uv, pathLength f uv F = lastPassage f uv →
        ∀ i, B.val i ≤ F.val i)) ∨
      ((∀ E : jumpSimplex k xy, pathLength f xy E = lastPassage f xy →
        ∀ i, E.val i ≤ A.val i) ∧
       (∀ F : jumpSimplex k uv, pathLength f uv F = lastPassage f uv →
        ∀ i, F.val i ≤ B.val i))) :
    Set.OrdConnected (pathCoincidenceTimes p q) := by
  -- Two actual common points give the same cuts in the completed graphs.
  apply Set.ordConnected_iff.mpr
  rintro s ⟨hs, hs', heqs⟩ t ⟨ht, ht', heqt⟩ _ z hz
  by_cases hzs : z = s
  · subst z
    exact ⟨hs, hs', heqs⟩
  by_cases hzt : z = t
  · subst z
    exact ⟨ht, ht', heqt⟩
  have hsz := lt_of_le_of_ne hz.1 (Ne.symm hzs)
  have hzt' := lt_of_le_of_ne hz.2 hzt
  obtain ⟨a, _, hAs, hBs⟩ := common_path_value_occupies p q A B hp hq s hs hs' heqs
  obtain ⟨b, _, hAt, hBt⟩ := common_path_value_occupies p q A B hp hq t ht ht' heqt
  have hm := middle_jumps_eq f A B hA hB hext (hsz.trans hzt') hAs hBs hAt hBt
  -- Before the first cut both jumps have occurred at z. After the second
  -- cut neither has occurred. Between the cuts their timestamps agree.
  have hthreshold (i : Fin k) : A.val i ≤ z ↔ B.val i ≤ z := by
    by_cases hi : i.val < a.val
    · exact iff_of_true (((full_occupation_iff A s a).mp hAs).2.1 i hi |>.trans hz.1)
        (((full_occupation_iff B s a).mp hBs).2.1 i hi |>.trans hz.1)
    · by_cases hj : i.val < b.val
      · rw [hm i (Nat.le_of_not_lt hi) hj]
      · exact iff_of_false
          (not_le_of_gt (hzt'.trans_le (((full_occupation_iff A t b).mp hAt).2.2 i
            (Nat.le_of_not_lt hj))))
          (not_le_of_gt (hzt'.trans_le (((full_occupation_iff B t b).mp hBt).2.2 i
            (Nat.le_of_not_lt hj))))
  -- The actual rank is determined by the jumps taken by z, including ties.
  have hz₁ : z ∈ Set.Icc xy.val.1 xy.val.2 := ⟨hs.1.trans hz.1, hz.2.trans ht.2⟩
  have hz₂ : z ∈ Set.Icc uv.val.1 uv.val.2 := ⟨hs'.1.trans hz.1, hz.2.trans ht'.2⟩
  exact ⟨hz₁, hz₂, le_antisymm
    (path_le_of_jump_thresholds p q A B hp hq z hz₁ hz₂ fun i => (hthreshold i).mpr)
    (path_le_of_jump_thresholds q p B A hq hp z hz₂ hz₁ fun i => (hthreshold i).mp)⟩

private theorem coincidence_interval {k : ℕ} {ℓ : ℤ} {xy uv : TimeInterval}
    (hx : xy.val.1 ≤ uv.val.1) (hxy : uv.val.1 < xy.val.2) (hy : xy.val.2 ≤ uv.val.2)
    (p : Path k ℓ xy) (q : Path k ℓ uv)
    (hc : Set.OrdConnected (pathCoincidenceTimes p q))
    (hm : ∀ s (hs : s ∈ Set.Icc xy.val.1 xy.val.2) (hs' : s ∈ Set.Icc uv.val.1 uv.val.2),
      p.val ⟨s, hs⟩ ≤ q.val ⟨s, hs'⟩) :
    ∃ a b : ℝ, Set.Icc a b ⊆ Set.Icc uv.val.1 xy.val.2 ∧
      Set.Ioo a b ⊆ pathCoincidenceTimes p q ∧
      ∀ s (hs : s ∈ Set.Icc uv.val.1 xy.val.2), s ∉ Set.Icc a b →
        p.val ⟨s, ⟨hx.trans hs.1, hs.2⟩⟩ < q.val ⟨s, ⟨hs.1, hs.2.trans hy⟩⟩ := by
  -- Outside any closed enclosure, monotonicity is strict by noncoincidence.
  let I := pathCoincidenceTimes p q
  have hstrict (a b : ℝ) (hcontain : I ⊆ Set.Icc a b)
      (s : ℝ) (hs : s ∈ Set.Icc uv.val.1 xy.val.2) (hout : s ∉ Set.Icc a b) :
      p.val ⟨s, ⟨hx.trans hs.1, hs.2⟩⟩ < q.val ⟨s, ⟨hs.1, hs.2.trans hy⟩⟩ := by
    apply lt_of_le_of_ne (hm s _ _)
    intro he
    exact hout (hcontain ⟨_, _, he⟩)
  by_cases hI : I.Nonempty
  · -- The infimum and supremum bound the coincidence times within the overlap.
    have hsub : I ⊆ Set.Icc uv.val.1 xy.val.2 := by
      rintro s ⟨hs, hs', _⟩
      exact ⟨hs'.1, hs.2⟩
    have hbelow : BddBelow I := ⟨uv.val.1, fun _ hs => (hsub hs).1⟩
    have habove : BddAbove I := ⟨xy.val.2, fun _ hs => (hsub hs).2⟩
    have hcontain : I ⊆ Set.Icc (sInf I) (sSup I) := fun s hs =>
      ⟨csInf_le hbelow hs, le_csSup habove hs⟩
    refine ⟨sInf I, sSup I, ?_, ?_, hstrict _ _ hcontain⟩
    · intro s hs
      exact ⟨(le_csInf hI fun _ hz => (hsub hz).1).trans hs.1,
        hs.2.trans (csSup_le hI fun _ hz => (hsub hz).2)⟩
    · -- Each interior time is bracketed by coincidence times.
      intro s hs
      obtain ⟨u, hu, hus⟩ := (csInf_lt_iff hbelow hI).mp hs.1
      obtain ⟨v, hv, hsv⟩ := (lt_csSup_iff habove hI).mp hs.2
      exact (Set.ordConnected_iff.mp hc u hu v hv (hus.trans hsv).le) ⟨hus.le, hsv.le⟩
  · -- Reversed overlap endpoints give the empty closed interval.
    have hcontain : I ⊆ Set.Icc xy.val.2 uv.val.1 :=
      fun s hs => (hI ⟨s, hs⟩).elim
    refine ⟨xy.val.2, uv.val.1, ?_, ?_, hstrict _ _ hcontain⟩
    · exact (Set.Icc_eq_empty (not_le_of_gt hxy)).symm ▸ Set.empty_subset _
    · exact (Set.Ioo_eq_empty (not_lt_of_ge hxy.le)).symm ▸ Set.empty_subset _

/-- DOV P:tree-structure for the rightmost finite last passage paths. Their actual
coincidence times form an interval whose endpoints may be excluded. -/
theorem rightmost_paths_tree {k : ℕ} {ℓ : ℤ} (f : RowProfiles k)
    (xy uv : TimeInterval) (hx : xy.val.1 ≤ uv.val.1)
    (hxy : uv.val.1 < xy.val.2) (hy : xy.val.2 ≤ uv.val.2)
    (p : Path k ℓ xy) (q : Path k ℓ uv)
    (hp : HasJumpTimes p (greatestOptimizer f xy))
    (hq : HasJumpTimes q (greatestOptimizer f uv)) :
    Set.OrdConnected (pathCoincidenceTimes p q) ∧
      ∃ a b : ℝ, Set.Icc a b ⊆ Set.Icc uv.val.1 xy.val.2 ∧
        Set.Ioo a b ⊆ pathCoincidenceTimes p q ∧
        ∀ s (hs : s ∈ Set.Icc uv.val.1 xy.val.2), s ∉ Set.Icc a b →
          p.val ⟨s, ⟨hx.trans hs.1, hs.2⟩⟩ < q.val ⟨s, ⟨hs.1, hs.2.trans hy⟩⟩ := by
  -- Apply the two-cut argument to the canonical greatest optimizers.
  have h₁ := extremalOptimizer_spec f xy
  have h₂ := extremalOptimizer_spec f uv
  have hc := coincidence_ordConnected f p q _ _ hp hq h₁.2.1 h₂.2.1
    (Or.inr ⟨fun E hE => (h₁.2.2 E hE).2, fun F hF => (h₂.2.2 F hF).2⟩)
  -- Transfer endpoint monotonicity to the actual ranks and enclose the interval.
  have hm := extremalOptimizer_mono f xy uv hx hy
  exact ⟨hc, coincidence_interval hx hxy hy p q hc
    (path_values_mono_of_jump_times p q _ _ hp hq hm.2)⟩


/-- DOV P:tree-structure for the leftmost finite last passage paths. Their actual
coincidence times form an interval whose endpoints may be excluded. -/
theorem leftmost_paths_tree {k : ℕ} {ℓ : ℤ} (f : RowProfiles k)
    (xy uv : TimeInterval) (hx : xy.val.1 ≤ uv.val.1)
    (hxy : uv.val.1 < xy.val.2) (hy : xy.val.2 ≤ uv.val.2)
    (p : Path k ℓ xy) (q : Path k ℓ uv)
    (hp : HasJumpTimes p (leastOptimizer f xy))
    (hq : HasJumpTimes q (leastOptimizer f uv)) :
    Set.OrdConnected (pathCoincidenceTimes p q) ∧
      ∃ a b : ℝ, Set.Icc a b ⊆ Set.Icc uv.val.1 xy.val.2 ∧
        Set.Ioo a b ⊆ pathCoincidenceTimes p q ∧
        ∀ s (hs : s ∈ Set.Icc uv.val.1 xy.val.2), s ∉ Set.Icc a b →
          p.val ⟨s, ⟨hx.trans hs.1, hs.2⟩⟩ < q.val ⟨s, ⟨hs.1, hs.2.trans hy⟩⟩ := by
  -- Apply the two-cut argument to the canonical least optimizers.
  have h₁ := extremalOptimizer_spec f xy
  have h₂ := extremalOptimizer_spec f uv
  have hc := coincidence_ordConnected f p q _ _ hp hq h₁.1 h₂.1
    (Or.inl ⟨fun E hE => (h₁.2.2 E hE).1, fun F hF => (h₂.2.2 F hF).1⟩)
  -- Transfer endpoint monotonicity to the actual ranks and enclose the interval.
  have hm := extremalOptimizer_mono f xy uv hx hy
  exact ⟨hc, coincidence_interval hx hxy hy p q hc
    (path_values_mono_of_jump_times p q _ _ hp hq hm.1)⟩

end PathLaws.DL

end
