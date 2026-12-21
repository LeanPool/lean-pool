/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteExtremalGeodesicTree
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteExtremalCommonRank
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteExtremalOrderedStartRows
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetCentralOccupation
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteOccupiedPointComposition
import Mathlib.Tactic

/-! # Airy sheet occupation sandwich -/

@[expose] public section

namespace PathLaws.DL

/-- The actual rank occupies its ambient row in the completed graph. This is
`path_value_occupies` reindexed to a row slice, for DOV L:sheet-lem. -/
theorem path_value_occupies_ambient {N : ℕ} {l r : Fin (N + 1)}
    (hlr : l ≤ r) {xy : TimeInterval}
    (p : Path (r.val - l.val) (N + 1 - l.val) xy)
    (A : jumpSimplex (r.val - l.val) xy) (hp : HasJumpTimes p A)
    (s : Set.Icc xy.val.1 xy.val.2) :
    ∃ q : Fin (N + 1), (N + 1 : ℤ) - q.val = p.val s ∧
      pathOccupies l r xy A s.val q := by
  -- Reindex the occupied local row by the first ambient row.
  obtain ⟨j, hj, hocc⟩ := path_value_occupies p A hp s
  let q : Fin (N + 1) := ⟨l.val + j.val, by
    have := j.isLt
    have := r.isLt
    omega⟩
  refine ⟨q, ?_, ?_⟩
  · dsimp [q] at *
    omega
  · obtain ⟨i, hi, hleft, hright⟩ := hocc
    have hij : i = j := Fin.ext (by simpa using hi)
    subst i
    exact ⟨j, rfl, hleft, hright⟩

/-- DOV L:sheet-lem: the meeting of the same-end paths must lie beyond a
cut where their actual ranks differ. -/
theorem cut_lt_common_occupation_of_rank_ne {N : ℕ} (f : RowProfiles N)
    {l r w : Fin (N + 1)} (hlr : l ≤ r) {xy uv : TimeInterval}
    (hx : xy.val.1 ≤ uv.val.1) (hend : xy.val.2 = uv.val.2) {t R : ℝ}
    (ht : t ∈ Set.Icc xy.val.1 xy.val.2) (ht' : t ∈ Set.Icc uv.val.1 uv.val.2)
    (hty : t < xy.val.2)
    (p : Path (r.val - l.val) (N + 1 - l.val) xy)
    (q : Path (r.val - l.val) (N + 1 - l.val) uv)
    (hp : HasJumpTimes p (greatestOptimizer (rowSlice f l r hlr) xy))
    (hq : HasJumpTimes q (greatestOptimizer (rowSlice f l r hlr) uv))
    (ho : pathOccupies l r xy (greatestOptimizer (rowSlice f l r hlr) xy) R w)
    (ho' : pathOccupies l r uv (greatestOptimizer (rowSlice f l r hlr) uv) R w)
    (hne : p.val ⟨t, ht⟩ ≠ q.val ⟨t, ht'⟩) : t < R := by
  -- Shared occupation identifies the actual ranks at the meeting.
  have hR := greatestOptimizer_common_occupied_coincidence f hlr hend p q hp hq ho ho'
  have hy : xy.val.2 ∈ pathCoincidenceTimes p q := by
    have hu : xy.val.2 ∈ Set.Icc uv.val.1 uv.val.2 :=
      ⟨uv.property.trans hend.ge, hend.le⟩
    refine ⟨⟨xy.property, le_rfl⟩, hu, ?_⟩
    have he : (⟨xy.val.2, hu⟩ : Set.Icc uv.val.1 uv.val.2) =
        ⟨uv.val.2, uv.property, le_rfl⟩ := Subtype.ext hend
    rw [he, p.property.2.2.2, q.property.2.2.2]
  -- Coincidence from the meeting to the common end would include the cut.
  have htree := (rightmost_paths_tree (rowSlice f l r hlr) xy uv hx
    (ht'.1.trans_lt hty) hend.le p q hp hq).1
  by_contra! hRt
  obtain ⟨_, _, he⟩ := Set.ordConnected_iff.mp htree R hR _ hy
    (hRt.trans ht.2) ⟨hRt, ht.2⟩
  exact hne he

/-- Completed-graph carrier conversion for DOV L:sheet-lem: on a common
clock, entry bounded by the later outer path and exit bounded by the earlier
outer path transfer their common occupation to the intermediate row span. -/
theorem pathOccupies_of_ordered_shared_edges {N : ℕ}
    {a b k r w : Fin (N + 1)} (hab : a ≤ k) (hkb : k ≤ b) (hbr : b ≤ r)
    {t y v z R : ℝ} (hty : t ≤ y) (htv : t ≤ v) (htz : t ≤ z)
    (hyv : y ≤ v) (htR : t ≤ R) (hRy : R ≤ y)
    (A : jumpSimplex (r.val - b.val) ⟨(t, y), hty⟩)
    (B : jumpSimplex (r.val - a.val) ⟨(t, z), htz⟩)
    (C : jumpSimplex (r.val - k.val) ⟨(t, v), htv⟩)
    (hbw : b ≤ w) (hwr : w ≤ r)
    (ha : pathOccupies b r _ A R w) (hb : pathOccupies a r _ B R w)
    (hentry : ∀ (i : Fin (r.val - k.val)) (j : Fin (r.val - a.val)),
      k.val + i.val = a.val + j.val → C.val i ≤ B.val j)
    (hexit : ∀ (i : Fin (r.val - b.val)) (j : Fin (r.val - k.val)),
      b.val + i.val = k.val + j.val → A.val i ≤ C.val j) :
    pathOccupies k r _ C R w := by
  -- The common row has a unique index in each row slice.
  obtain ⟨ia, hia, _, haexit⟩ := ha
  obtain ⟨ib, hib, hbentry, _⟩ := hb
  let ic : Fin (r.val - k.val + 1) := ⟨w.val - k.val, by omega⟩
  refine ⟨ic, by dsimp [ic]; omega, ?_, ?_⟩
  · -- At the first row use the left endpoint; otherwise compare entering edges.
    by_cases hzero : w.val = k.val
    · have he : ic.castSucc = 0 := Fin.ext (by dsimp [ic]; omega)
      simpa [he, Simplex.withEndpoints] using htR
    · let i : Fin (r.val - k.val) := ⟨w.val - k.val - 1, by omega⟩
      let j : Fin (r.val - a.val) := ⟨w.val - a.val - 1, by omega⟩
      have ec : ic.castSucc = i.succ.castSucc := Fin.ext (by dsimp [ic, i]; omega)
      have eb : ib.castSucc = j.succ.castSucc := Fin.ext (by dsimp [j]; omega)
      have hh := hentry i j (by dsimp [i, j]; omega)
      simpa [ec, Simplex.withEndpoints] using hh.trans (by
        simpa [eb, Simplex.withEndpoints] using hbentry)
  · -- At the last row use the right endpoint; otherwise compare exiting edges.
    by_cases hlast : w.val = r.val
    · have he : ic.succ = Fin.last _ := Fin.ext (by dsimp [ic]; omega)
      simpa [he, Simplex.withEndpoints] using hRy.trans hyv
    · let i : Fin (r.val - b.val) := ⟨w.val - b.val, by omega⟩
      let j : Fin (r.val - k.val) := ⟨w.val - k.val, by omega⟩
      have ea : ia.succ = i.succ.castSucc := Fin.ext (by dsimp [i]; omega)
      have ec : ic.succ = j.succ.castSucc := Fin.ext (by dsimp [ic, j])
      have hh := hexit i j (by dsimp [i, j]; omega)
      simpa [ec, Simplex.withEndpoints] using (by
        have h : R ≤ A.val i := by simpa [ea, Simplex.withEndpoints] using haexit
        exact h.trans hh)

/-- DOV L:sheet-lem after E:mono-mono: common occupation by two greatest
optimizers on a common clock passes to a greatest optimizer whose starting
row and terminal time lie between theirs. -/
theorem greatestOptimizer_occupies_between_start_rows {N : ℕ} (f : RowProfiles N)
    {a b k r w : Fin (N + 1)} (hab : a ≤ k) (hkb : k ≤ b) (hbr : b ≤ r)
    {t y v z R : ℝ} (hty : t ≤ y) (htv : t ≤ v) (htz : t ≤ z)
    (hyv : y ≤ v) (hvz : v ≤ z) (htR : t ≤ R) (hRy : R ≤ y)
    (hbw : b ≤ w) (hwr : w ≤ r)
    (ha : pathOccupies b r ⟨(t, y), hty⟩
      (greatestOptimizer (rowSlice f b r hbr) ⟨(t, y), hty⟩) R w)
    (hb : pathOccupies a r ⟨(t, z), htz⟩
      (greatestOptimizer (rowSlice f a r (hab.trans (hkb.trans hbr)))
        ⟨(t, z), htz⟩) R w) :
    pathOccupies k r ⟨(t, v), htv⟩
      (greatestOptimizer (rowSlice f k r (hkb.trans hbr)) ⟨(t, v), htv⟩) R w := by
  -- Order the shared entry and exit edges using DOV L:mono-path.
  apply pathOccupies_of_ordered_shared_edges hab hkb hbr hty htv htz hyv htR hRy
    _ _ _ hbw hwr ha hb
  · intro i j hij
    exact greatestOptimizer_ordered_start_rows f a k r hab (hkb.trans hbr)
      t v z htv hvz j i hij.symm
  · intro i j hij
    exact greatestOptimizer_ordered_start_rows f k b r hkb hbr
      t y v hty hyv j i hij.symm

/-- DOV L:sheet-lem: an occupation after a cut persists on the greatest
suffix starting at the row occupied at the cut. -/
theorem greatestOptimizer_suffix_occupies {N : ℕ} (f : RowProfiles N)
    {l r a w : Fin (N + 1)} (hlr : l ≤ r) (xy : TimeInterval) {t R : ℝ}
    (htR : t < R)
    (ha : pathOccupies l r xy (greatestOptimizer (rowSlice f l r hlr) xy) t a)
    (hw : pathOccupies l r xy (greatestOptimizer (rowSlice f l r hlr) xy) R w) :
    let bounds := pathOccupies_bounds hlr ha
    pathOccupies a r ⟨(t, xy.val.2), bounds.2.2.2⟩
      (greatestOptimizer (rowSlice f a r bounds.2.1) ⟨(t, xy.val.2), bounds.2.2.2⟩) R w := by
  obtain ⟨hla, har, hxt, hty⟩ := pathOccupies_bounds hlr ha
  obtain ⟨hlw, hwr, hxR, hRy⟩ := pathOccupies_bounds hlr hw
  have haw : a ≤ w := path_occupied_rows_mono _ htR ha hw
  obtain ⟨j, hj, hjin, hjout⟩ := hw
  let i : Fin (r.val - a.val + 1) := ⟨w.val - a.val, by omega⟩
  refine ⟨i, by dsimp [i]; omega, ?_, ?_⟩
  · -- At the cut row the entry is the cut time; otherwise it is a shared edge.
    by_cases h : w.val = a.val
    · have he : i.castSucc = 0 := Fin.ext (by dsimp [i]; omega)
      simpa [he, Simplex.withEndpoints] using htR.le
    · let u : Fin (r.val - a.val) := ⟨w.val - a.val - 1, by omega⟩
      have ei : i.castSucc = u.succ.castSucc := Fin.ext (by dsimp [i, u]; omega)
      have ej : j.castSucc = (⟨a.val - l.val + u.val, by have := u.isLt; omega⟩ : Fin (r.val -
        l.val)).succ.castSucc := Fin.ext (by dsimp [u]; omega)
      have hc := greatestOptimizer_suffix_coordinates f hlr xy ha u
      rw [ej] at hjin
      simp only [Simplex.withEndpoints, ← Fin.succ_castSucc, Fin.cons_succ,
        Fin.snoc_castSucc] at hjin
      rw [ei]
      simpa only [Simplex.withEndpoints, ← Fin.succ_castSucc, Fin.cons_succ, Fin.snoc_castSucc,
        hc] using hjin
  · -- At the terminal row the exit is the endpoint; otherwise it is a shared edge.
    by_cases h : w.val = r.val
    · have he : i.succ = Fin.last _ := Fin.ext (by dsimp [i]; omega)
      simpa [he, Simplex.withEndpoints] using hRy
    · let u : Fin (r.val - a.val) := ⟨w.val - a.val, by omega⟩
      have ei : i.succ = u.succ.castSucc := Fin.ext (by dsimp [i, u])
      have ej : j.succ = (⟨a.val - l.val + u.val, by have := u.isLt; omega⟩ : Fin (r.val -
        l.val)).succ.castSucc := Fin.ext (by dsimp [u]; omega)
      have hc := greatestOptimizer_suffix_coordinates f hlr xy ha u
      rw [ej] at hjout
      simp only [Simplex.withEndpoints, ← Fin.succ_castSucc, Fin.cons_succ,
        Fin.snoc_castSucc] at hjout
      rw [ei]
      simpa only [Simplex.withEndpoints, ← Fin.succ_castSucc, Fin.cons_succ, Fin.snoc_castSucc,
        hc] using hjout

/-- DOV L:sheet-lem, between E:mono-mono and E:Sn: actual rank guards
at a cut turn an outer meeting into the signed terminal increment identity. -/
theorem greatestOptimizer_occupation_sandwich_cancellation {N : ℕ} (f : RowProfiles N)
    {l r k w : Fin (N + 1)} (hlr : l ≤ r) (hkr : k ≤ r)
    (x₁ x x₂ y z t R : ℝ) (hleft : x₁ ≤ x) (hright : x ≤ x₂)
    (hyz : y < z) (h₁y : x₁ ≤ y) (hxy : x ≤ y) (hxz : x ≤ z)
    (h₂z : x₂ ≤ z) (ht₁ : t ∈ Set.Icc x₁ y) (htx : t ∈ Set.Icc x y)
    (ht₂ : t ∈ Set.Icc x₂ z) (hty : t < y)
    (p : Path (r.val - l.val) (N + 1 - l.val) ⟨(x₁, y), h₁y⟩)
    (q : Path (r.val - l.val) (N + 1 - l.val) ⟨(x, y), hxy⟩)
    (v : Path (r.val - l.val) (N + 1 - l.val) ⟨(x₂, z), h₂z⟩)
    (hp : HasJumpTimes p (greatestOptimizer (rowSlice f l r hlr) ⟨(x₁, y), h₁y⟩))
    (hq : HasJumpTimes q (greatestOptimizer (rowSlice f l r hlr) ⟨(x, y), hxy⟩))
    (hv : HasJumpTimes v (greatestOptimizer (rowSlice f l r hlr) ⟨(x₂, z), h₂z⟩))
    (ho₁ : pathOccupies l r _ (greatestOptimizer (rowSlice f l r hlr) ⟨(x₁, y), h₁y⟩) R w)
    (ho₂ : pathOccupies l r _ (greatestOptimizer (rowSlice f l r hlr) ⟨(x₂, z), h₂z⟩) R w)
    (hneq : p.val ⟨t, ht₁⟩ ≠ q.val ⟨t, htx⟩)
    (hlo : p.val ⟨t, ht₁⟩ < (N + 1 : ℤ) - k.val)
    (hhi : (N + 1 : ℤ) - k.val < v.val ⟨t, ht₂⟩) :
    lastPassage (rowSlice f l r hlr) ⟨(x, z), hxz⟩ -
      lastPassage (rowSlice f l r hlr) ⟨(x, y), hxy⟩ =
    lastPassage (rowSlice f k r hkr) ⟨(t, z), ht₂.2⟩ -
      lastPassage (rowSlice f k r hkr) ⟨(t, y), hty.le⟩ := by
  -- The central paths inherit the outer common occupied point.
  obtain ⟨ocy, ocz⟩ := greatestOptimizer_occupies_central_intervals f hlr
    x₁ x x₂ y z hleft hright hyz.le h₁y hxy hxz h₂z ho₁ ho₂
  -- The same-end tree forces the meeting strictly after the selected cut.
  have htR : t < R := cut_lt_common_occupation_of_rank_ne f hlr (xy := ⟨(x₁, y), h₁y⟩) (uv := ⟨(x,
    y), hxy⟩) hleft rfl
    ht₁ htx hty p q hp hq ho₁ ocy hneq
  -- At the cut the actual outer ranks determine their occupied ambient rows.
  obtain ⟨a, haRank, ha⟩ := path_value_occupies_ambient hlr p _ hp ⟨t, ht₁⟩
  obtain ⟨b, hbRank, hb⟩ := path_value_occupies_ambient hlr v _ hv ⟨t, ht₂⟩
  have hbk : b ≤ k := by apply Fin.le_def.mpr; omega
  have hka : k ≤ a := by apply Fin.le_def.mpr; omega
  have har : a ≤ r := (pathOccupies_bounds hlr ha).2.1
  have haw : a ≤ w := path_occupied_rows_mono _ htR ha ho₁
  have hwr : w ≤ r := (pathOccupies_bounds hlr ho₁).2.1
  have hRy : R ≤ y := (pathOccupies_bounds hlr ho₁).2.2.2
  -- Transfer the two outer occupations to their greatest cut suffixes.
  have osa := greatestOptimizer_suffix_occupies f hlr _ htR ha ho₁
  have osb := greatestOptimizer_suffix_occupies f hlr _ htR hb ho₂
  -- Squeeze each terminal time between the ordered outer suffixes.
  have osy := greatestOptimizer_occupies_between_start_rows f hbk hka har
    hty.le hty.le (ht₂.2) le_rfl hyz.le htR.le hRy haw hwr osa osb
  have osz := greatestOptimizer_occupies_between_start_rows f hbk hka har
    hty.le (ht₂.2) (ht₂.2) hyz.le le_rfl htR.le hRy haw hwr osa osb
  -- Split all four maximizing paths at the common occupied point and cancel.
  exact lastPassage_terminal_increments_eq_of_common_occupation f l k r w hlr hkr
    x t y z hxy hxz hty.le (ht₂.2) _ _ _ _
    (extremalOptimizer_spec _ _).2.1 (extremalOptimizer_spec _ _).2.1
    (extremalOptimizer_spec _ _).2.1 (extremalOptimizer_spec _ _).2.1 R ocy ocz osy osz

end PathLaws.DL
