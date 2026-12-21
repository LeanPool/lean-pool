/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.OrderedMelonEndpointSum
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PitmanExtremalDisjointness
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PitmanEndpointReversal

/-! # Ordered melon mixed start -/

@[expose] public section

open Set

namespace PathLaws.DL

/-- DOV E:split-1: after the preterminal jumps, a mixed-start path occupies
its cutoff row. -/
theorem mixed_start_path_plateau (n q : ℕ) (hq : q ≤ n) (ℓ : ℤ)
    (x z : ℝ) (hxz : x ≤ z) (t : jumpSimplex n ⟨(x, z), hxz⟩)
    (π : Path n ℓ ⟨(x, z), hxz⟩) (hπ : HasJumpTimes π t)
    (ht : ∀ j, t.val j < z ↔ j.val < q)
    (s : ℝ) (hs : x < s) (hsz : s < z)
    (hafter : ∀ j, t.val j < z → t.val j < s) :
    π.val ⟨s, hs.le, hsz.le⟩ = ℓ - (q : ℤ) := by
  classical
  -- At the common time, precisely the preterminal jumps have been reached.
  have hc (j : Fin n) : t.val j ≤ s ↔ j.val < q := by
    constructor
    · intro hj
      exact (ht j).1 (lt_of_le_of_lt hj hsz)
    · intro hj
      exact (hafter j ((ht j).2 hj)).le
  have hcard : (Finset.univ.filter fun j => t.val j ≤ s).card = q := by
    by_cases h : q < n
    · have he : (Finset.univ.filter fun j => t.val j ≤ s) = Finset.Iio ⟨q, h⟩ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
        exact hc j
      rw [he, Fin.card_Iio]
    · have he : (Finset.univ.filter fun j => t.val j ≤ s) = Finset.univ := by
        apply Finset.filter_eq_self.mpr
        intro j _
        exact (hc j).2 (by have := j.isLt; omega)
      rw [he, Finset.card_univ, Fintype.card_fin]
      omega
  -- The accepted jump-count formula turns that cardinality into the row level.
  rw [path_value_eq_sub_reached π t hπ ⟨s, hs.le, hsz.le⟩, hcard]

/-- DOV E:split-1: strictly ordered plateau levels leave at least one row
for each preceding path. -/
theorem mixed_start_last_cutoff_bound (n k : ℕ) (ℓ : ℤ)
    (xy : Fin (k + 1) → TimeInterval)
    (π : DisjointPathFamily (fun _ => n) (fun _ => ℓ) xy)
    (q : Fin (k + 1) → ℕ) (hq : ∀ i, q i ≤ n)
    (s : ℝ) (hs : ∀ i, s ∈ Set.Ioo (xy i).val.1 (xy i).val.2)
    (hp : ∀ i, (π.val i).val ⟨s, (hs i).1.le, (hs i).2.le⟩ = ℓ - (q i : ℤ)) :
    q (Fin.last k) + k ≤ n := by
  -- Adjacent disjointness makes successive cutoffs strictly decrease.
  have hsucc (m : ℕ) (hm : m < k) :
      q ⟨m + 1, by omega⟩ < q ⟨m, by omega⟩ := by
    have hd := π.property ⟨m, by omega⟩ s (hs ⟨m, by omega⟩)
      (hs ⟨m + 1, by omega⟩)
    rw [hp, hp] at hd
    dsimp at hd
    omega
  -- Induct along the first k paths from the lowest cutoff bound n.
  have hbound (m : ℕ) (hm : m ≤ k) : q ⟨m, by omega⟩ + m ≤ n := by
    induction m with
    | zero => simpa using hq ⟨0, by omega⟩
    | succ m ih =>
      have hb := ih (by omega)
      have hd := hsucc m (by omega)
      omega
  convert hbound k (le_refl k) using 1
  congr 2

/-- DOV E:split-1: cutoff plateaus for an arbitrary time interval. -/
theorem mixed_start_path_plateau_interval (n q : ℕ) (hq : q ≤ n) (ℓ : ℤ)
    (xy : TimeInterval) (t : jumpSimplex n xy) (π : Path n ℓ xy)
    (hπ : HasJumpTimes π t)
    (ht : ∀ j, t.val j < xy.val.2 ↔ j.val < q)
    (s : ℝ) (hs : xy.val.1 < s) (hz : s < xy.val.2)
    (hafter : ∀ j, t.val j < xy.val.2 → t.val j < s) :
    π.val ⟨s, hs.le, hz.le⟩ = ℓ - (q : ℤ) := by
  -- Expose the interval endpoints and apply the mixed-start plateau.
  rcases xy with ⟨⟨x, z⟩, hxz⟩
  exact mixed_start_path_plateau n q hq ℓ x z hxz t π hπ ht s hs hz hafter

/-- DOV E:split-1: the last path of a mixed-start disjoint family has at
most n-k preterminal jumps. -/
theorem mixed_start_family_last_cutoff (n k : ℕ) (ℓ : ℤ) (x z : ℝ)
    (hx : 0 ≤ x) (hxz : x < z)
    (xy : Fin (k + 1) → TimeInterval)
    (hleft : ∀ i, 0 ≤ (xy i).val.1 ∧ (xy i).val.1 ≤ x)
    (hright : ∀ i, (xy i).val.2 = z)
    (t : DisjointFamilyJumps n ℓ xy) :
    ∃ q : ℕ, q + k ≤ n ∧
      ∀ j, ((t.val (Fin.last k)).val j < z ↔ j.val < q) := by
  have hszero : 0 ≤ z := hx.trans hxz.le
  -- Regard each tuple as starting at zero, and take its preterminal cutoff.
  let u (i : Fin (k + 1)) : jumpSimplex n ⟨(0, z), hszero⟩ :=
    ⟨(t.val i).val, ⟨⟨fun j => (hleft i).1.trans ((t.val i).property.1.1 j),
      fun j => by simpa only [hright i] using (t.val i).property.1.2 j⟩,
      (t.val i).property.2⟩⟩
  obtain ⟨s₀, _, hs₀z, hafter0⟩ :=
    endpoint_jumps_common_time n (k + 1) z (lt_of_le_of_lt hx hxz) u
  -- Raise the common time past x as well as all zero-start preterminal jumps.
  let s := (max x s₀ + z) / 2
  have hs : x < s := by dsimp [s]; have := le_max_left x s₀; linarith
  have hmaxz : max x s₀ < z := max_lt hxz hs₀z
  have hsz : s < z := by dsimp [s]; linarith
  have hafter (i : Fin (k + 1)) (j : Fin n) (hj : (t.val i).val j < z) :
      (t.val i).val j < s := by
    have hle : s₀ ≤ max x s₀ := le_max_right x s₀
    have hhalf : max x s₀ ≤ s := by dsimp [s]; linarith
    exact (hafter0 i j hj).trans_le (hle.trans hhalf)
  -- Take each preterminal cutoff from the transported zero-start tuple.
  have hcuts (i : Fin (k + 1)) :
      ∃ q : ℕ, q ≤ n ∧ ∀ j, ((t.val i).val j < z ↔ j.val < q) := by
    exact endpoint_jump_cutoff n z hszero (u i)
  choose q hq hcut using hcuts
  obtain ⟨π, hπ⟩ := t.property
  have hinterior (i : Fin (k + 1)) : s ∈ Set.Ioo (xy i).val.1 (xy i).val.2 :=
    ⟨lt_of_le_of_lt (hleft i).2 hs, by simpa only [hright i] using hsz⟩
  -- Plateau levels are strictly ordered, hence the last cutoff leaves k rows.
  have hp (i : Fin (k + 1)) :
      (π.val i).val ⟨s, (hinterior i).1.le, (hinterior i).2.le⟩ = ℓ - (q i : ℤ) := by
    apply mixed_start_path_plateau_interval n (q i) (hq i) ℓ (xy i) (t.val i)
      (π.val i) (hπ i)
    · simpa only [hright i] using hcut i
    · exact (hinterior i).1
    · exact (hinterior i).2
    · intro j hj
      apply hafter i j
      simpa only [hright i] using hj
  exact ⟨q (Fin.last k), mixed_start_last_cutoff_bound n k ℓ xy π q hq s hinterior hp,
    hcut (Fin.last k)⟩

/-- DOV E:split-1: a path over a degenerate time interval has zero length. -/
theorem mixed_start_degenerate_path_length (n : ℕ) (f : RowProfiles n)
    (xy : TimeInterval) (hxy : xy.val.1 = xy.val.2) (t : jumpSimplex n xy) :
    pathLength f xy t = 0 := by
  -- Every jump and both extended endpoints coincide.
  have hj (j : Fin n) : t.val j = xy.val.1 := by
    apply le_antisymm
    · simpa only [← hxy] using t.property.1.2 j
    · exact t.property.1.1 j
  have he (j : Fin (n + 2)) :
      PathLaws.Simplex.withEndpoints n xy.val.1 xy.val.2 t.val j = xy.val.1 := by
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [PathLaws.Simplex.withEndpoints]
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simp [PathLaws.Simplex.withEndpoints, hxy]
      · simpa only [PathLaws.Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_castSucc] using hj j
  -- Every row increment therefore vanishes.
  simp only [pathLength, he, sub_self, Finset.sum_const_zero]

/-- DOV E:split-1: a terminal row cut removes a zero-length suffix of the
last path and retains its prefix jumps. -/
theorem mixed_start_terminal_cut (a b : ℕ) (f : RowProfiles (a + b + 1))
    (xy : TimeInterval) (t : jumpSimplex (a + b + 1) xy)
    (ht : t.val ⟨a, by omega⟩ = xy.val.2) :
    ∃ (z : Set.Icc xy.val.1 xy.val.2) (l : jumpSimplex a (xy.leftOfSeam z)),
      z.val = xy.val.2 ∧ (∀ i : Fin a, l.val i = t.val ⟨i.val, by omega⟩) ∧
      pathLength f xy t =
        pathLength (prefixRows (a := a) (b := b + 1) f) (xy.leftOfSeam z) l := by
  -- Split at the first discarded jump, which is at the terminal time.
  obtain ⟨z, l, r, hz, hl, hr⟩ := split_jump_tuple (a := a) (b := b) t
  have hz' : z.val = xy.val.2 := hz.trans ht
  refine ⟨z, l, hz', hl, ?_⟩
  have hsplit := pathLength_split_adjacent_rows f xy z t l r
    (fun i => (hl i).symm) hz.symm (fun i => (hr i).symm)
  -- The suffix lives on a degenerate interval and contributes zero.
  have hrzero := mixed_start_degenerate_path_length b
    (adjacentRowSuffix (a := a) (b := b) f) (xy.rightOfSeam z) hz' r
  simpa only [hrzero, add_zero] using hsplit

/-- DOV E:split-1: a restricted tuple extends by terminal jumps without
changing its length. -/
theorem mixed_start_terminal_extend (a b : ℕ) (f : RowProfiles (a + b + 1))
    (xy : TimeInterval) (l : jumpSimplex a xy) :
    ∃ t : jumpSimplex (a + b + 1) xy,
      (∀ i : Fin a, t.val ⟨i.val, by omega⟩ = l.val i) ∧
      (∀ i : Fin (a + b + 1), a ≤ i.val → t.val i = xy.val.2) ∧
      pathLength f xy t = pathLength (prefixRows (a := a) (b := b + 1) f) xy l := by
  -- Rejoin the restricted tuple with a degenerate terminal suffix.
  let z : Set.Icc xy.val.1 xy.val.2 := ⟨xy.val.2, xy.property, le_rfl⟩
  have hleft : xy.leftOfSeam z = xy := by
    apply Subtype.ext
    rfl
  let l' : jumpSimplex a (xy.leftOfSeam z) := by
    rw [hleft]
    exact l
  let r : jumpSimplex b (xy.rightOfSeam z) :=
    ⟨fun _ => xy.val.2, ⟨⟨fun _ => le_rfl, fun _ => le_rfl⟩, fun _ _ _ => le_rfl⟩⟩
  obtain ⟨t, ht, hl, hr⟩ := rejoin_jump_tuple xy z l' r
  refine ⟨t, ?_, ?_, ?_⟩
  · intro i
    exact hl i
  · intro i hi
    by_cases he : i.val = a
    · have he' : i = ⟨a, by omega⟩ := Fin.ext he
      simpa only [he'] using ht
    · let j : Fin b := ⟨i.val - a - 1, by have := i.isLt; omega⟩
      have he' : i = ⟨a + 1 + j.val, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      rw [he', hr j]
  · -- The rejoined suffix has zero duration, so only the prefix remains.
    have hsplit := pathLength_split_adjacent_rows f xy z t l' r hl ht hr
    have hrzero := mixed_start_degenerate_path_length b
      (adjacentRowSuffix (a := a) (b := b) f) (xy.rightOfSeam z) rfl r
    rw [hrzero, add_zero] at hsplit
    have hpref : pathLength (prefixRows (a := a) (b := b + 1) f) (xy.leftOfSeam z) l' =
        pathLength (prefixRows (a := a) (b := b + 1) f) xy l := by
      dsimp [l']
      cases hleft
      rfl
    exact hsplit.trans hpref

/-- DOV E:split-1: the last path of a disjoint family splits at the terminal
time below the top block. -/
theorem mixed_start_family_terminal_cut (a b : ℕ) (ℓ : ℤ) (x z : ℝ)
    (hx : 0 ≤ x) (hxz : x < z)
    (xy : Fin (b + 2) → TimeInterval)
    (hleft : ∀ i, 0 ≤ (xy i).val.1 ∧ (xy i).val.1 ≤ x)
    (hright : ∀ i, (xy i).val.2 = z)
    (f : RowProfiles (a + b + 1)) (t : DisjointFamilyJumps (a + b + 1) ℓ xy) :
    ∃ (v : Set.Icc (xy (Fin.last (b + 1))).val.1 (xy (Fin.last (b + 1))).val.2)
      (l : jumpSimplex a ((xy (Fin.last (b + 1))).leftOfSeam v)),
      v.val = z ∧
      (∀ i : Fin a, l.val i = (t.val (Fin.last (b + 1))).val ⟨i.val, by omega⟩) ∧
      pathLength f (xy (Fin.last (b + 1))) (t.val (Fin.last (b + 1))) =
        pathLength (prefixRows (a := a) (b := b + 1) f)
          ((xy (Fin.last (b + 1))).leftOfSeam v) l := by
  -- The last cutoff is at most a, making the cut coordinate terminal.
  obtain ⟨q, hq, hcut⟩ :=
    mixed_start_family_last_cutoff (a + b + 1) (b + 1) ℓ x z hx hxz xy hleft hright t
  have hn : ¬(t.val (Fin.last (b + 1))).val ⟨a, by omega⟩ < z := by
    intro h
    have hh := (hcut ⟨a, by omega⟩).1 h
    change a < q at hh
    omega
  have ht : (t.val (Fin.last (b + 1))).val ⟨a, by omega⟩ =
      (xy (Fin.last (b + 1))).val.2 := by
    apply le_antisymm ((t.val _).property.1.2 _)
    rw [hright]
    exact le_of_not_gt hn
  -- Cut at that coordinate; the terminal suffix contributes no length.
  obtain ⟨v, l, hv, hl, hlen⟩ :=
    mixed_start_terminal_cut a b f (xy (Fin.last (b + 1))) (t.val _) ht
  exact ⟨v, l, hv.trans (hright _), hl, hlen⟩

/-- DOV E:split-1: a canonical plateau above a terminally truncated path
is strictly disjoint from it on the common open interval. -/
theorem mixed_start_endpoint_adjacent (n c a : ℕ) (hc : c ≤ n) (ha : a < n)
    (hac : a < c) (ℓ : ℤ) (x z : ℝ) (hx : 0 ≤ x) (hxz : x < z)
    (u : jumpSimplex n ⟨(0, z), hx.trans hxz.le⟩)
    (π : Path n ℓ ⟨(0, z), hx.trans hxz.le⟩) (hπ : HasJumpTimes π u)
    (hu : ∀ j, u.val j = if j.val < c then 0 else z)
    (v : jumpSimplex n ⟨(x, z), hxz.le⟩)
    (ρ : Path n ℓ ⟨(x, z), hxz.le⟩) (hρ : HasJumpTimes ρ v)
    (hv : v.val ⟨a, ha⟩ = z) : AdjacentDisjoint π ρ := by
  -- The canonical tuple places the first path on its plateau throughout (0,z).
  have hz : 0 < z := lt_of_le_of_lt hx hxz
  have hcut (j : Fin n) : u.val j < z ↔ j.val < c := by
    rw [hu j]
    split <;> simp_all
  intro s hs ht
  have hafter (j : Fin n) (hj : u.val j < z) : u.val j < s := by
    rw [hu j] at hj ⊢
    split <;> simp_all
  have hp := endpoint_path_plateau n c hc ℓ z (hx.trans hxz.le) u π hπ hcut
    s hs.1 hs.2 hafter
  -- The terminal cut keeps the later path strictly on the other side.
  have hq := (hρ ⟨a, ha⟩ ⟨s, ht.1.le, ht.2.le⟩).1 (by simpa [hv] using ht.2)
  dsimp [rowLevel] at hq
  change (π.val ⟨s, hs.1.le, hs.2.le⟩) < (ρ.val ⟨s, ht.1.le, ht.2.le⟩)
  rw [hp]
  omega

/-- DOV E:split-1: appending one path preserves a disjoint family when it
is disjoint from the last preceding path. -/
theorem mixed_start_append_path (n k : ℕ) (ℓ : ℤ)
    (xy : Fin (k + 1) → TimeInterval)
    (π : DisjointPathFamily (fun _ : Fin k => n) (fun _ => ℓ)
      (fun i => xy i.castSucc))
    (ρ : Path n ℓ (xy (Fin.last k)))
    (hboundary : ∀ i : Fin k, i.val + 1 = k → AdjacentDisjoint (π.val i) ρ) :
    ∃ σ : DisjointPathFamily (fun _ : Fin (k + 1) => n) (fun _ => ℓ) xy,
      (∀ i : Fin k, σ.val i.castSucc = π.val i) ∧ σ.val (Fin.last k) = ρ := by
  -- Extend the dependent path tuple by its last coordinate.
  let p : ∀ i, Path n ℓ (xy i) := Fin.lastCases ρ (fun i => π.val i)
  have hp (i : Fin k) : p i.castSucc = π.val i := by simp [p]
  have hp' : p (Fin.last k) = ρ := by simp [p]
  have hd : ∀ i : Fin (k + 1 - 1), AdjacentDisjoint
      (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, by omega⟩) := by
    intro i
    by_cases hi : i.val + 1 < k
    · -- Adjacent paths within the original family retain their order.
      let j : Fin (k - 1) := ⟨i.val, by omega⟩
      let i₁ : Fin k := ⟨i.val, by omega⟩
      let i₂ : Fin k := ⟨i.val + 1, by omega⟩
      have h₁ : (⟨i.val, by omega⟩ : Fin (k + 1)) = i₁.castSucc := Fin.ext rfl
      have h₂ : (⟨i.val + 1, by omega⟩ : Fin (k + 1)) = i₂.castSucc := Fin.ext rfl
      rw [h₁, h₂, hp, hp]
      exact π.property j
    · -- The last adjacent pair is the prescribed boundary pair.
      have hi' : i.val + 1 = k := by omega
      let i₁ : Fin k := ⟨i.val, by omega⟩
      have h₁ : (⟨i.val, by omega⟩ : Fin (k + 1)) = i₁.castSucc := Fin.ext rfl
      have h₂ : (⟨i.val + 1, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext hi'
      rw [h₁, h₂, hp, hp']
      exact hboundary i₁ hi'
  exact ⟨⟨p, hd⟩, hp, hp'⟩

/-- DOV E:split-1: compatible encoded tuples append to a disjoint family
with the same jumps. -/
theorem mixed_start_append_jumps (n k : ℕ) (ℓ : ℤ)
    (xy : Fin (k + 1) → TimeInterval)
    (u : ∀ i : Fin k, jumpSimplex n (xy i.castSucc))
    (v : jumpSimplex n (xy (Fin.last k)))
    (π : DisjointPathFamily (fun _ : Fin k => n) (fun _ => ℓ)
      (fun i => xy i.castSucc))
    (ρ : Path n ℓ (xy (Fin.last k)))
    (hπ : ∀ i, HasJumpTimes (π.val i) (u i)) (hρ : HasJumpTimes ρ v)
    (hboundary : ∀ i : Fin k, i.val + 1 = k → AdjacentDisjoint (π.val i) ρ) :
    ∃ t : DisjointFamilyJumps n ℓ xy,
      (∀ i, t.val i.castSucc = u i) ∧ t.val (Fin.last k) = v := by
  -- Append the paths, using the boundary inequality for the last pair.
  obtain ⟨σ, hσ, hσlast⟩ := mixed_start_append_path n k ℓ xy π ρ hboundary
  let w : ∀ i, jumpSimplex n (xy i) := Fin.lastCases v u
  have hw (i : Fin k) : w i.castSucc = u i := by simp [w]
  have hwlast : w (Fin.last k) = v := by simp [w]
  -- Each path keeps the jump tuple it had before adjoining the last path.
  have hj (i : Fin (k + 1)) : HasJumpTimes (σ.val i) (w i) := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [hσlast, hwlast]
      exact hρ
    · rw [hσ j, hw j]
      exact hπ j
  exact ⟨⟨w, σ, hj⟩, hw, hwlast⟩

/-- DOV E:split-1: the first paths of a mixed-start family obey the ordered
endpoint-family bound. -/
theorem mixed_start_first_paths_bound (n k : ℕ) (hk : k ≤ n + 1) (ℓ : ℤ) (z : ℝ) (hz : 0 < z)
    (f : RowProfiles n) (hzero : ∀ i, f i 0 = 0)
    (horder : ∀ j : Fin n, ∀ s ∈ Set.Icc (0 : ℝ) z, f j.castSucc s ≤ f j.succ s)
    (xy : Fin (k + 1) → TimeInterval)
    (hfirst : (fun i : Fin k => xy i.castSucc) = (fun _ => ⟨(0, z), hz.le⟩))
    (t : DisjointFamilyJumps n ℓ xy) :
    (∑ i : Fin k, pathLength f (xy i.castSucc) (t.val i.castSucc)) ≤
      ∑ i : Fin k, f ⟨n - i.val, by omega⟩ z := by
  -- Restrict the encoded family to its first k coordinates.
  obtain ⟨π, hπ⟩ := t.property
  let p : DisjointPathFamily (fun _ : Fin k => n) (fun _ => ℓ)
      (fun i => xy i.castSucc) :=
    ⟨fun i => π.val i.castSucc, by
      intro i
      exact π.property ⟨i.val, by omega⟩⟩
  let u : DisjointFamilyJumps n ℓ (fun i : Fin k => xy i.castSucc) :=
    ⟨fun i => t.val i.castSucc, p, fun i => hπ i.castSucc⟩
  -- Transport the endpoint intervals and compare with the endpoint optimum.
  have h : disjointFamilyLength f _ (hfirst ▸ u) ≤
      disjointFamilyLastPassage f (fun _ : Fin k => ⟨(0, z), hz.le⟩)
        (endpoint_family_admissible n k hk ℓ z hz.le) := by
    exact le_csSup (disjointFamilyLength_bddAbove (ℓ := ℓ) f _) ⟨hfirst ▸ u, rfl⟩
  have he (α β : Fin k → TimeInterval) (hab : α = β)
      (v : DisjointFamilyJumps n ℓ α) :
      disjointFamilyLength f β (hab ▸ v) = disjointFamilyLength f α v := by
    cases hab
    rfl
  rw [he] at h
  -- The ordered endpoint theorem evaluates that optimum as the row sum.
  rw [ordered_melon_endpoint_sum n k hk ℓ z hz.le f hzero horder] at h
  change (∑ i : Fin k, pathLength f (xy i.castSucc) (t.val i.castSucc)) ≤ _ at h
  simpa only [hzero, sub_zero] using h

/-- DOV E:split-1: every mixed-start family is bounded by the first plateau
rows and the restricted last-passage value. -/
theorem mixed_start_family_upper (a b : ℕ) (ℓ : ℤ) (x z : ℝ)
    (hx : 0 ≤ x) (hxz : x < z)
    (f : RowProfiles (a + b + 1)) (hzero : ∀ i, f i 0 = 0)
    (horder : ∀ j : Fin (a + b + 1), ∀ s ∈ Set.Icc (0 : ℝ) z,
      f j.castSucc s ≤ f j.succ s)
    (xy : Fin (b + 2) → TimeInterval)
    (hleft : ∀ i, 0 ≤ (xy i).val.1 ∧ (xy i).val.1 ≤ x)
    (hright : ∀ i, (xy i).val.2 = z)
    (hfirst : (fun i : Fin (b + 1) => xy i.castSucc) =
      (fun _ => ⟨(0, z), hx.trans hxz.le⟩))
    (t : DisjointFamilyJumps (a + b + 1) ℓ xy) :
    disjointFamilyLength f xy t ≤
      (∑ i : Fin (b + 1), f ⟨a + b + 1 - i.val, by omega⟩ z) +
        lastPassage (prefixRows (a := a) (b := b + 1) f) (xy (Fin.last (b + 1))) := by
  -- Bound the early paths by their ordered endpoint plateau rows.
  have hearly := mixed_start_first_paths_bound (a + b + 1) (b + 1) (by omega) ℓ z
    (lt_of_le_of_lt hx hxz) f hzero horder xy hfirst t
  -- Truncate the last tuple at the terminal time and bound its restricted length.
  obtain ⟨v, l, hv, _, hlen⟩ :=
    mixed_start_family_terminal_cut a b ℓ x z hx hxz xy hleft hright f t
  have hend : v.val = (xy (Fin.last (b + 1))).val.2 := hv.trans (hright _).symm
  have hinterval : (xy (Fin.last (b + 1))).leftOfSeam v =
      xy (Fin.last (b + 1)) := by
    apply Subtype.ext
    simp only [TimeInterval.leftOfSeam, hend, Prod.mk.eta]
  obtain ⟨m, hm, hmax⟩ := lastPassage_attained_ordinary
    (prefixRows (a := a) (b := b + 1) f)
    ((xy (Fin.last (b + 1))).leftOfSeam v)
  have hlast : pathLength f (xy (Fin.last (b + 1))) (t.val (Fin.last (b + 1))) ≤
      lastPassage (prefixRows (a := a) (b := b + 1) f) (xy (Fin.last (b + 1))) := by
    rw [hlen]
    have hh := hmax l
    rw [hm] at hh
    exact hh.trans_eq (congrArg (lastPassage (prefixRows (a := a) (b := b + 1) f)) hinterval)
  -- Split the family sum at its last coordinate.
  unfold disjointFamilyLength
  rw [Fin.sum_univ_castSucc]
  linarith

/-- DOV E:split-1: the mixed-start family supremum satisfies the ordered
endpoint and restricted-passage upper bound. -/
theorem mixed_start_lastPassage_upper (a b : ℕ) (ℓ : ℤ) (x z : ℝ)
    (hx : 0 ≤ x) (hxz : x < z)
    (f : RowProfiles (a + b + 1)) (hzero : ∀ i, f i 0 = 0)
    (horder : ∀ j : Fin (a + b + 1), ∀ s ∈ Set.Icc (0 : ℝ) z,
      f j.castSucc s ≤ f j.succ s)
    (xy : Fin (b + 2) → TimeInterval)
    (hleft : ∀ i, 0 ≤ (xy i).val.1 ∧ (xy i).val.1 ≤ x)
    (hright : ∀ i, (xy i).val.2 = z)
    (hfirst : (fun i : Fin (b + 1) => xy i.castSucc) =
      (fun _ => ⟨(0, z), hx.trans hxz.le⟩))
    (hadm : DisjointFamilyAdmissible (a + b + 1) ℓ xy) :
    disjointFamilyLastPassage f xy hadm ≤
      (∑ i : Fin (b + 1), f ⟨a + b + 1 - i.val, by omega⟩ z) +
        lastPassage (prefixRows (a := a) (b := b + 1) f) (xy (Fin.last (b + 1))) := by
  -- Admissibility supplies a nonempty range for the family supremum.
  obtain ⟨t₀⟩ := hadm.2.2
  unfold disjointFamilyLastPassage
  apply csSup_le (show (Set.range (disjointFamilyLength (ℓ := ℓ) f xy)).Nonempty from
    ⟨disjointFamilyLength f xy t₀, t₀, rfl⟩)
  rintro _ ⟨t, rfl⟩
  -- Apply the pathwise upper bound to each element of that range.
  exact mixed_start_family_upper a b ℓ x z hx hxz f hzero horder xy hleft hright hfirst t

private theorem mixed_start_family_attaining (a b : ℕ) (ℓ : ℤ) (x z : ℝ)
    (hx : 0 ≤ x) (hxz : x < z)
    (f : RowProfiles (a + b + 1)) (hzero : ∀ i, f i 0 = 0)
    (xy : Fin (b + 2) → TimeInterval)
    (hfirst : (fun i : Fin (b + 1) => xy i.castSucc) =
      (fun _ => ⟨(0, z), hx.trans hxz.le⟩))
    (hlast : xy (Fin.last (b + 1)) = ⟨(x, z), hxz.le⟩) :
    ∃ t : DisjointFamilyJumps (a + b + 1) ℓ xy, disjointFamilyLength f xy t =
      (∑ i : Fin (b + 1), f ⟨a + b + 1 - i.val, by omega⟩ z) +
        lastPassage (prefixRows (a := a) (b := b + 1) f) (xy (Fin.last (b + 1))) := by
  -- Extend a maximizing restricted tuple by jumps at the common terminal time.
  obtain ⟨l, hl, _⟩ := lastPassage_attained_ordinary
    (prefixRows (a := a) (b := b + 1) f) (xy (Fin.last (b + 1)))
  obtain ⟨v, _, hv, hvlen⟩ :=
    mixed_start_terminal_extend a b f (xy (Fin.last (b + 1))) l
  obtain ⟨ρ, hρ⟩ := jump_tuple_has_path ℓ v
  -- The first paths use the canonical endpoint tuples. Transport their
  -- certificates, lengths and boundary inequalities together.
  have hearly (uv : Fin (b + 1) → TimeInterval)
      (huv : uv = fun _ => ⟨(0, z), hx.trans hxz.le⟩) :
      ∃ u : DisjointFamilyJumps (a + b + 1) ℓ uv,
        ∃ π : DisjointPathFamily (fun _ => a + b + 1) (fun _ => ℓ) uv,
          (∀ i, HasJumpTimes (π.val i) (u.val i)) ∧
          (∀ i, AdjacentDisjoint (π.val i) ρ) ∧
          (∀ i, pathLength f (uv i) (u.val i) = f ⟨a + b + 1 - i.val, by omega⟩ z) := by
    subst uv
    obtain ⟨u, hu⟩ := endpoint_jump_family (a + b + 1) (b + 1) (by omega) ℓ z
      (hx.trans hxz.le)
    obtain ⟨π, hπ⟩ := u.property
    refine ⟨u, π, hπ, ?_, ?_⟩
    · -- On the open overlap the extension stays strictly below every early plateau.
      intro i
      have hb (uv : TimeInterval) (he : uv = ⟨(x, z), hxz.le⟩)
          (w : jumpSimplex (a + b + 1) uv) (p : Path (a + b + 1) ℓ uv)
          (hp : HasJumpTimes p w) (hw : w.val ⟨a, by omega⟩ = uv.val.2) :
          AdjacentDisjoint (π.val i) p := by
        subst uv
        exact mixed_start_endpoint_adjacent (a + b + 1) (a + b + 1 - i.val) a
          (Nat.sub_le _ _) (by omega) (by omega) ℓ x z hx hxz
          (u.val i) (π.val i) (hπ i) (hu i) w p hp hw
      exact hb _ hlast v ρ hρ (hv _ le_rfl)
    · -- Each early tuple contributes exactly the increment on its plateau row.
      intro i
      rw [endpoint_jump_length _ _ (Nat.sub_le _ _) z (hx.trans hxz.le) f (u.val i) (hu i),
        hzero, sub_zero]
  obtain ⟨u, π, hπ, hboundary, hulen⟩ := hearly _ hfirst
  -- Append the encoded paths and add the early increments and the restricted maximum.
  obtain ⟨t, ht, htlast⟩ := mixed_start_append_jumps (a + b + 1) (b + 1) ℓ xy
    u.val v π ρ hπ hρ (fun i _ => hboundary i)
  refine ⟨t, ?_⟩
  unfold disjointFamilyLength
  simp only [Fin.sum_univ_castSucc, ht, htlast, hulen, hvlen, hl]

/-- DOV E:split-1 in L:k-line-prior: the mixed-start family value is the
sum of the early paths' plateau rows and the passage on the remaining rows. -/
theorem ordered_melon_mixed_start_split (a k : ℕ) (ℓ : ℤ) (x z : ℝ)
    (hx : 0 ≤ x) (hxz : x < z)
    (f : RowProfiles (a + k)) (hzero : ∀ i, f i 0 = 0)
    (horder : ∀ j : Fin (a + k), ∀ s ∈ Set.Icc (0 : ℝ) z,
      f j.castSucc s ≤ f j.succ s)
    (xy : Fin (k + 1) → TimeInterval)
    (hfirst : (fun i : Fin k => xy i.castSucc) =
      (fun _ => ⟨(0, z), hx.trans hxz.le⟩))
    (hlast : xy (Fin.last k) = ⟨(x, z), hxz.le⟩)
    (hadm : DisjointFamilyAdmissible (a + k) ℓ xy) :
    disjointFamilyLastPassage f xy hadm =
      (∑ i : Fin k, f ⟨a + k - i.val, by omega⟩ z) +
        lastPassage (prefixRows (a := a) (b := k) f) ⟨(x, z), hxz.le⟩ := by
  cases k with
  | zero =>
    -- Identify the family with the canonical singleton and reuse its exact supremum.
    have hxy : xy = fun _ : Fin 1 => ⟨(x, z), hxz.le⟩ := by
      funext i
      have hi : i = Fin.last 0 := Fin.ext (by omega)
      rw [hi, hlast]
    subst xy
    have hrows : prefixRows (a := a) (b := 0) f = f := by
      funext j
      rfl
    obtain ⟨h, hh⟩ := singleton_family_lastPassage ℓ f ⟨(x, z), hxz.le⟩
    have hp : hadm = h := Subsingleton.elim _ _
    simpa [hrows, hp] using hh
  | succ b =>
    -- The given endpoints satisfy the common-time upper bound's interval conditions.
    have hearly (i : Fin (b + 1)) : xy i.castSucc = ⟨(0, z), hx.trans hxz.le⟩ :=
      congrFun hfirst i
    have hleft (i : Fin (b + 2)) : 0 ≤ (xy i).val.1 ∧ (xy i).val.1 ≤ x := by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [hlast]
        exact ⟨hx, le_rfl⟩
      · rw [hearly j]
        exact ⟨le_rfl, hx⟩
    have hright (i : Fin (b + 2)) : (xy i).val.2 = z := by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [hlast]
      · rw [hearly j]
    rw [← hlast]
    apply le_antisymm (mixed_start_lastPassage_upper a b ℓ x z hx hxz f hzero horder
      xy hleft hright hfirst hadm)
    -- The constructed family realizes the target sum in the bounded length range.
    obtain ⟨t, ht⟩ := mixed_start_family_attaining a b ℓ x z hx hxz f hzero xy hfirst hlast
    rw [← ht]
    exact le_csSup (disjointFamilyLength_bddAbove (ℓ := ℓ) f xy) ⟨t, rfl⟩

end PathLaws.DL
