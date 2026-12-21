/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteDisjointFamilyVariationalSplit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AdjacentPitmanTransform

/-! # Ordered melon endpoint sum -/

@[expose] public section

open Set
open scoped BigOperators NNReal

namespace PathLaws.DL

/-- The empty family has zero length in the family supremum of DOV, E:sWf-melon. -/
theorem disjointFamilyLastPassage_empty (n : ℕ) (ℓ : ℤ) (f : RowProfiles n)
    (xy : Fin 0 → TimeInterval) (h : DisjointFamilyAdmissible n ℓ xy) :
    disjointFamilyLastPassage f xy h = 0 := by
  -- Every encoded empty family has length zero, and admissibility supplies one.
  have hr : Set.range (disjointFamilyLength (ℓ := ℓ) f xy) = {0} := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      simp [disjointFamilyLength]
    · intro hx
      simp only [Set.mem_singleton_iff] at hx
      rcases h.2.2 with ⟨t⟩
      refine ⟨t, ?_⟩
      simp [disjointFamilyLength, hx]
  unfold disjointFamilyLastPassage
  rw [hr, csSup_singleton]

/-- DOV E:sWf-melon: endpoint jumps give a disjoint family whose interior
paths occupy the successive bottom rows. -/
theorem endpoint_jump_family (n k : ℕ) (hk : k ≤ n + 1) (ℓ : ℤ)
    (T : ℝ) (hT : 0 ≤ T) :
    let xy : Fin k → TimeInterval := fun _ => ⟨(0, T), hT⟩
    ∃ t : DisjointFamilyJumps n ℓ xy,
      ∀ i j, (t.val i).val j = if j.val < n - i.val then 0 else T := by
  classical
  let xy : Fin k → TimeInterval := fun _ => ⟨(0, T), hT⟩
  let t : ∀ i, jumpSimplex n (xy i) := fun i =>
    ⟨fun j => if j.val < n - i.val then 0 else T, by
      constructor
      · constructor
        · intro j
          dsimp [xy]
          split <;> simp_all
        · intro j
          dsimp [xy]
          split <;> simp_all
      · intro a b hab
        dsimp
        split <;> split <;> simp_all; omega⟩
  -- Encode the endpoint jump tuples by paths.
  choose π hπ using fun i => jump_tuple_has_path ℓ (t i)
  have hplateau (i : Fin k) (s : ℝ) (hs : 0 < s) (ht : s < T) :
      (π i).val ⟨s, hs.le, ht.le⟩ = ℓ - ((n - i.val : ℕ) : ℤ) := by
    let c := n - i.val
    have hc : c ≤ n := Nat.sub_le _ _
    have hb := path_value_bounds (π i) ⟨s, hs.le, ht.le⟩
    have hlo : ℓ - (c : ℤ) ≤ (π i).val ⟨s, hs.le, ht.le⟩ := by
      by_cases h : c < n
      · have hp := (hπ i ⟨c, h⟩ ⟨s, hs.le, ht.le⟩).1
        have hj : (t i).val ⟨c, h⟩ = T := by simp [t, c]
        rw [hj] at hp
        have hh := hp ht
        simpa [rowLevel] using hh
      · have : c = n := by omega
        simpa [this] using hb.1
    have hhi : (π i).val ⟨s, hs.le, ht.le⟩ ≤ ℓ - (c : ℤ) := by
      by_cases h : c = 0
      · simpa [h] using hb.2
      · have hc' : c - 1 < n := by omega
        have hp := (hπ i ⟨c - 1, hc'⟩ ⟨s, hs.le, ht.le⟩).2
        have hj : (t i).val ⟨c - 1, hc'⟩ = 0 := by
          change (if c - 1 < c then (0 : ℝ) else T) = 0
          simp only [ite_eq_left_iff]; intro hn; omega
        rw [hj] at hp
        have hh := hp hs.le
        dsimp [rowLevel] at hh
        have : c - 1 + 1 = c := by omega
        have hcint : ((c - 1 : ℕ) : ℤ) + 1 = (c : ℤ) := by exact_mod_cast this
        simpa only [Fin.val_succ, Nat.cast_add, Nat.cast_one, hcint] using hh
    exact le_antisymm hhi hlo
  -- Adjacent interior paths occupy strictly increasing integer levels.
  have hd : ∀ i : Fin (k - 1), AdjacentDisjoint
      (π ⟨i.val, by omega⟩) (π ⟨i.val + 1, by omega⟩) := by
    intro i s hs ht
    change 0 < s ∧ s < T at hs ht
    rw [hplateau _ s hs.1 hs.2, hplateau _ s ht.1 ht.2]
    have hi : i.val + 1 ≤ n := by omega
    have he : n - i.val = (n - (i.val + 1)) + 1 := by omega
    rw [he]
    push_cast
    omega
  refine ⟨⟨t, ⟨⟨π, hd⟩, hπ⟩⟩, ?_⟩
  intro i j
  rfl

/-- DOV E:sWf-melon: endpoint-jump families are admissible. -/
theorem endpoint_family_admissible (n k : ℕ) (hk : k ≤ n + 1) (ℓ : ℤ)
    (T : ℝ) (hT : 0 ≤ T) :
    DisjointFamilyAdmissible n ℓ (fun _ : Fin k => ⟨(0, T), hT⟩) := by
  -- Equal endpoint times are ordered, and the endpoint-jump construction is nonempty.
  refine ⟨monotone_const, monotone_const, ?_⟩
  obtain ⟨t, _⟩ := endpoint_jump_family n k hk ℓ T hT
  exact ⟨t⟩

private theorem endpoint_coordinates (n c : ℕ) (hc : c ≤ n) (T : ℝ)
    (v : Fin n → ℝ) (hv : ∀ j, v j = if j.val < c then 0 else T)
    (j : Fin (n + 2)) :
    PathLaws.Simplex.withEndpoints n 0 T v j = if j.val ≤ c then 0 else T := by
  -- The endpoint extension puts zero before the plateau and T afterwards.
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [PathLaws.Simplex.withEndpoints]
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [PathLaws.Simplex.withEndpoints, hc]
    · simp only [PathLaws.Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_castSucc,
        hv, Fin.val_succ, Fin.val_castSucc]
      congr 1

/-- DOV E:sWf-melon: an endpoint-jump tuple has only its plateau-row increment. -/
theorem endpoint_jump_length (n c : ℕ) (hc : c ≤ n) (T : ℝ) (hT : 0 ≤ T)
    (f : RowProfiles n) (t : jumpSimplex n ⟨(0, T), hT⟩)
    (ht : ∀ j, t.val j = if j.val < c then 0 else T) :
    pathLength f ⟨(0, T), hT⟩ t = f ⟨c, by omega⟩ T - f ⟨c, by omega⟩ 0 := by
  classical
  -- Only the coordinate straddling the cutoff has distinct endpoints.
  unfold pathLength
  rw [Finset.sum_eq_single ⟨c, by omega⟩]
  · rw [endpoint_coordinates n c hc T t.val ht, endpoint_coordinates n c hc T t.val ht]
    simp
  · intro j _ hj
    rw [endpoint_coordinates n c hc T t.val ht, endpoint_coordinates n c hc T t.val ht]
    have hj' : j.val ≠ c := by intro h; apply hj; exact Fin.ext h
    by_cases h : j.val < c
    · have h1 : j.val + 1 ≤ c := by omega
      have h2 : j.val ≤ c := by omega
      simp [h1, h2]
    · have h1 : ¬j.val + 1 ≤ c := by omega
      have h2 : ¬j.val ≤ c := by omega
      simp [h1, h2]
  · simp

/-- DOV E:sWf-melon: the prescribed disjoint family attains the sum of
its plateau-row increments. -/
theorem endpoint_family_length (n k : ℕ) (hk : k ≤ n + 1) (ℓ : ℤ)
    (T : ℝ) (hT : 0 ≤ T) (f : RowProfiles n) :
    let xy : Fin k → TimeInterval := fun _ => ⟨(0, T), hT⟩
    ∃ t : DisjointFamilyJumps n ℓ xy,
      disjointFamilyLength f xy t =
        ∑ i : Fin k, (f ⟨n - i.val, by omega⟩ T - f ⟨n - i.val, by omega⟩ 0) := by
  -- The constructed family has the prescribed endpoint jumps on each path.
  obtain ⟨t, ht⟩ := endpoint_jump_family n k hk ℓ T hT
  refine ⟨t, ?_⟩
  unfold disjointFamilyLength
  apply Finset.sum_congr rfl
  intro i _
  -- All increments except the path's plateau-row increment vanish.
  exact endpoint_jump_length n (n - i.val) (Nat.sub_le _ _) T hT f (t.val i) (ht i)

/-- DOV E:sWf-melon: the plateau-row sum is bounded by the actual family supremum. -/
theorem endpoint_family_lower_bound (n k : ℕ) (hk : k ≤ n + 1) (ℓ : ℤ)
    (T : ℝ) (hT : 0 ≤ T) (f : RowProfiles n) :
    (∑ i : Fin k, (f ⟨n - i.val, by omega⟩ T - f ⟨n - i.val, by omega⟩ 0)) ≤
      disjointFamilyLastPassage f (fun _ : Fin k => ⟨(0, T), hT⟩)
        (endpoint_family_admissible n k hk ℓ T hT) := by
  -- The exhibited family is a member of the bounded range defining the supremum.
  obtain ⟨t, ht⟩ := endpoint_family_length n k hk ℓ T hT f
  rw [← ht]
  exact le_csSup (disjointFamilyLength_bddAbove (ℓ := ℓ) f _) ⟨t, rfl⟩

/-- DOV E:sWf-melon: finitely many jumps admit a common interior time after
all jumps strictly before the terminal time. -/
theorem endpoint_jumps_common_time (n k : ℕ) (T : ℝ) (hT : 0 < T)
    (t : ∀ _ : Fin k, jumpSimplex n ⟨(0, T), hT.le⟩) :
    ∃ s : ℝ, 0 < s ∧ s < T ∧ ∀ i j, (t i).val j < T → (t i).val j < s := by
  classical
  -- Add zero to the finite set of strictly preterminal jump times.
  let v : Option (Fin k × Fin n) → ℝ := fun p =>
    match p with
    | none => 0
    | some (i, j) => if (t i).val j < T then (t i).val j else 0
  let hne : (Finset.univ : Finset (Option (Fin k × Fin n))).Nonempty :=
    ⟨none, Finset.mem_univ _⟩
  let m := Finset.univ.sup' hne v
  have hm0 : 0 ≤ m := by
    have h := Finset.le_sup' v (Finset.mem_univ (none : Option (Fin k × Fin n)))
    exact h
  have hmT : m < T := by
    apply (Finset.sup'_lt_iff hne).2
    intro p _
    cases p with
    | none => exact hT
    | some p =>
      rcases p with ⟨i, j⟩
      dsimp [v]
      split <;> assumption
  -- A midpoint lies above that finite maximum and below T.
  refine ⟨(m + T) / 2, by linarith, by linarith, ?_⟩
  intro i j hj
  have h := Finset.le_sup' v (Finset.mem_univ (some (i, j)))
  have hv : v (some (i, j)) = (t i).val j := by simp [v, hj]
  rw [hv] at h
  linarith

/-- DOV E:sWf-melon: the preterminal jumps form an initial segment. -/
theorem endpoint_jump_cutoff (n : ℕ) (T : ℝ) (hT : 0 ≤ T)
    (t : jumpSimplex n ⟨(0, T), hT⟩) :
    ∃ q : ℕ, q ≤ n ∧ ∀ j, ((t.val j < T) ↔ j.val < q) := by
  classical
  -- Count the preterminal jumps; weak monotonicity makes them an initial segment.
  let S := Finset.univ.filter fun j : Fin n => t.val j < T
  let q := S.card
  have hq : q ≤ n := by
    dsimp [q, S]
    exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)
  refine ⟨q, hq, ?_⟩
  intro j
  exact (Fin.lt_card_filter_univ_iff_apply_of_imp (fun i : Fin n => t.val i < T)
    (fun i j hji hi => lt_of_le_of_lt (t.property.2 hji) hi)).symm

/-- DOV E:sWf-melon: an ordered profile bounds a path by its plateau row
when the initial row values vanish. -/
theorem endpoint_path_length_upper (n q : ℕ) (hq : q ≤ n) (T : ℝ) (hT : 0 ≤ T)
    (f : RowProfiles n) (hzero : ∀ i, f i 0 = 0)
    (horder : ∀ j : Fin n, ∀ s ∈ Set.Icc (0 : ℝ) T,
      f j.castSucc s ≤ f j.succ s)
    (t : jumpSimplex n ⟨(0, T), hT⟩)
    (ht : ∀ j, t.val j < T ↔ j.val < q) :
    pathLength f ⟨(0, T), hT⟩ t ≤ f ⟨q, by omega⟩ T := by
  classical
  -- Replace preterminal jumps by zero and leave terminal jumps at T.
  let u : jumpSimplex n ⟨(0, T), hT⟩ :=
    ⟨fun j => if j.val < q then 0 else T, by
      constructor
      · constructor
        · intro j
          dsimp
          split <;> simp_all
        · intro j
          dsimp
          split <;> simp_all
      · intro a b hab
        dsimp
        split <;> split <;> simp_all; omega⟩
  have hgap : gapSum f u ≤ gapSum f t := by
    -- Earlier interfaces have nonnegative gaps; terminal interfaces agree.
    unfold gapSum
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j.val < q
    · have hz : gap f j (u.val j) = 0 := by
        simp [u, hj, gap, hzero]
      rw [hz]
      dsimp [gap]
      have h := horder j (t.val j) ⟨t.property.1.1 j, t.property.1.2 j⟩
      linarith
    · have hterm : t.val j = T := by
        have hn : ¬t.val j < T := fun h => hj ((ht j).1 h)
        exact le_antisymm (t.property.1.2 j) (le_of_not_gt hn)
      simp [u, hj, hterm]
  -- The gap formula transfers this comparison to path lengths.
  have hu := endpoint_jump_length n q hq T hT f u (fun _ => rfl)
  have ht' := pathLength_eq_endpoints_sub_gapSum_aux f ⟨(0, T), hT⟩ t
  have hu' := pathLength_eq_endpoints_sub_gapSum_aux f ⟨(0, T), hT⟩ u
  rw [hzero] at hu
  linarith

/-- DOV E:sWf-melon: at a time after all preterminal jumps, a path
occupies the row determined by its cutoff. -/
theorem endpoint_path_plateau (n q : ℕ) (hq : q ≤ n) (ℓ : ℤ)
    (T : ℝ) (hT : 0 ≤ T) (t : jumpSimplex n ⟨(0, T), hT⟩)
    (π : Path n ℓ ⟨(0, T), hT⟩) (hπ : HasJumpTimes π t)
    (ht : ∀ j, t.val j < T ↔ j.val < q)
    (s : ℝ) (hs : 0 < s) (hsT : s < T)
    (hafter : ∀ j, t.val j < T → t.val j < s) :
    π.val ⟨s, hs.le, hsT.le⟩ = ℓ - (q : ℤ) := by
  -- The two jump cuts adjacent to q give the upper and lower row bounds.
  have hb := path_value_bounds π ⟨s, hs.le, hsT.le⟩
  have hlo : ℓ - (q : ℤ) ≤ π.val ⟨s, hs.le, hsT.le⟩ := by
    by_cases h : q < n
    · have he : t.val ⟨q, h⟩ = T := by
        have hn : ¬t.val ⟨q, h⟩ < T := fun hh => by
          have := (ht ⟨q, h⟩).1 hh
          change q < q at this
          omega
        exact le_antisymm (t.property.1.2 _) (le_of_not_gt hn)
      have hh := (hπ ⟨q, h⟩ ⟨s, hs.le, hsT.le⟩).1 (by simpa [he] using hsT)
      simpa [rowLevel] using hh
    · have : q = n := by omega
      simpa [this] using hb.1
  have hhi : π.val ⟨s, hs.le, hsT.le⟩ ≤ ℓ - (q : ℤ) := by
    by_cases h : q = 0
    · simpa [h] using hb.2
    · have hj : q - 1 < n := by omega
      have htj : t.val ⟨q - 1, hj⟩ < T := (ht _).2 (by simp; omega)
      have hh := (hπ ⟨q - 1, hj⟩ ⟨s, hs.le, hsT.le⟩).2 (hafter _ htj).le
      dsimp [rowLevel] at hh
      have hqint : ((q - 1 : ℕ) : ℤ) + 1 = (q : ℤ) := by
        have : q - 1 + 1 = q := by omega
        exact_mod_cast this
      simpa only [Fin.val_succ, Nat.cast_add, Nat.cast_one, hqint] using hh
  exact le_antisymm hhi hlo

/-- DOV E:sWf-melon: disjointness bounds the sum by the bottom plateau rows. -/
theorem endpoint_family_length_upper_pos (n k : ℕ) (ℓ : ℤ)
    (T : ℝ) (hT : 0 < T) (f : RowProfiles n)
    (hzero : ∀ i, f i 0 = 0)
    (horder : ∀ j : Fin n, ∀ s ∈ Set.Icc (0 : ℝ) T,
      f j.castSucc s ≤ f j.succ s)
    (t : DisjointFamilyJumps n ℓ (fun _ : Fin k => ⟨(0, T), hT.le⟩)) :
    disjointFamilyLength f (fun _ : Fin k => ⟨(0, T), hT.le⟩) t ≤
      ∑ i : Fin k, f ⟨n - i.val, by omega⟩ T := by
  classical
  -- All paths have a plateau at one common interior time.
  obtain ⟨s, hs, hsT, hafter⟩ := endpoint_jumps_common_time n k T hT t.val
  choose q hq hcut using fun i => endpoint_jump_cutoff n T hT.le (t.val i)
  obtain ⟨π, hπ⟩ := t.property
  have hp (i : Fin k) := endpoint_path_plateau n (q i) (hq i) ℓ T hT.le
    (t.val i) (π.val i) (hπ i) (hcut i) s hs hsT (hafter i)
  -- Strictly ordered path levels force successive cutoffs to decrease.
  have hsucc (m : ℕ) (hm' : m + 1 < k) (hm : m < k) :
      q ⟨m + 1, hm'⟩ < q ⟨m, hm⟩ := by
    have hm0 : m < k - 1 := by omega
    have hd := π.property ⟨m, hm0⟩ s ⟨hs, hsT⟩ ⟨hs, hsT⟩
    rw [hp, hp] at hd
    dsimp at hd
    omega
  have hbound (m : ℕ) (hm : m < k) : q ⟨m, hm⟩ + m ≤ n := by
    induction m with
    | zero => exact hq _
    | succ m ih =>
      have hm0 : m < k := by omega
      have hb := ih hm0
      have hd := hsucc m hm hm0
      omega
  -- At T, row monotonicity compares each plateau with its prescribed row.
  have hmono : Monotone (fun j : Fin (n + 1) => f j T) :=
    Fin.monotone_iff_le_succ.mpr (fun j => horder j T ⟨hT.le, le_rfl⟩)
  unfold disjointFamilyLength
  apply Finset.sum_le_sum
  intro i _
  have hb := hbound i.val i.isLt
  change q i + i.val ≤ n at hb
  exact (endpoint_path_length_upper n (q i) (hq i) T hT.le f hzero horder
    (t.val i) (hcut i)).trans (hmono (by change q i ≤ n - i.val; omega))

/-- DOV E:sWf-melon: an ordered ensemble has the endpoint sum of its bottom rows. -/
theorem ordered_melon_endpoint_sum (n k : ℕ) (hk : k ≤ n + 1) (ℓ : ℤ)
    (T : ℝ) (hT : 0 ≤ T) (f : RowProfiles n)
    (hzero : ∀ i, f i 0 = 0)
    (horder : ∀ j : Fin n, ∀ s ∈ Set.Icc (0 : ℝ) T,
      f j.castSucc s ≤ f j.succ s) :
    disjointFamilyLastPassage f (fun _ : Fin k => ⟨(0, T), hT⟩)
      (endpoint_family_admissible n k hk ℓ T hT) =
      ∑ i : Fin k, (f ⟨n - i.val, by omega⟩ T - f ⟨n - i.val, by omega⟩ 0) := by
  classical
  -- The prescribed endpoint family gives the lower inequality.
  apply le_antisymm ?_ (endpoint_family_lower_bound n k hk ℓ T hT f)
  obtain ⟨t₀, _⟩ := endpoint_family_length n k hk ℓ T hT f
  unfold disjointFamilyLastPassage
  apply csSup_le (show (Set.range (disjointFamilyLength f (fun _ : Fin k => ⟨(0, T), hT⟩))).Nonempty
    from ⟨disjointFamilyLength f _ t₀, t₀, rfl⟩)
  rintro _ ⟨t, rfl⟩
  by_cases hpos : 0 < T
  · -- Positive time permits the common plateau comparison.
    have hb := endpoint_family_length_upper_pos n k ℓ T hpos f hzero horder t
    simpa only [hzero, sub_zero] using hb
  · -- At zero time every jump and every extended coordinate is zero.
    have hT0 : T = 0 := by linarith
    subst T
    have hz (i : Fin k) (j : Fin n) : (t.val i).val j = 0 :=
      le_antisymm ((t.val i).property.1.2 j) ((t.val i).property.1.1 j)
    have he (i : Fin k) (j : Fin (n + 2)) :
        PathLaws.Simplex.withEndpoints n 0 0 (t.val i).val j = 0 := by
      rw [endpoint_coordinates n 0 (Nat.zero_le n) 0 (t.val i).val
        (fun j => by simp [hz i j]) j]
      split <;> rfl
    simp only [disjointFamilyLength, pathLength, he, sub_self, Finset.sum_const_zero,
      le_refl]

/-- DOV E:sWf-melon: the ordered nonnegative-time paths evaluate to their first
terminal values in the disjoint-family last-passage formula. -/
theorem ordered_nonnegative_melon_endpoint_sum (n k : ℕ) (hk : k ≤ n + 1) (ℓ : ℤ)
    (T : ℝ≥0) (f : Fin (n + 1) → NonnegativePath)
    (hzero : ∀ i, f i 0 = 0)
    (horder : ∀ j : Fin n, ∀ s : ℝ≥0, f j.succ s ≤ f j.castSucc s) :
    disjointFamilyLastPassage
      (fun j => ⟨fun s => f j.rev (Real.toNNReal s),
        (f j.rev).continuous.comp continuous_real_toNNReal⟩)
      (fun _ : Fin k => ⟨(0, (T : ℝ)), T.coe_nonneg⟩)
      (endpoint_family_admissible n k hk ℓ (T : ℝ) T.coe_nonneg) =
      ∑ i : Fin k, f ⟨i.val, by omega⟩ T := by
  -- Reverse the indices to match the general theorem's increasing row order.
  let g : RowProfiles n := fun j => ⟨fun s => f j.rev (Real.toNNReal s),
    (f j.rev).continuous.comp continuous_real_toNNReal⟩
  have hz : ∀ i, g i 0 = 0 := by
    intro i
    simpa [g] using hzero i.rev
  have ho : ∀ j : Fin n, ∀ s ∈ Set.Icc (0 : ℝ) (T : ℝ),
      g j.castSucc s ≤ g j.succ s := by
    intro j s _hs
    have he : j.castSucc.rev = j.rev.succ := by
      apply Fin.ext
      simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
      omega
    have he' : j.succ.rev = j.rev.castSucc := by
      apply Fin.ext
      simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
      omega
    change f j.castSucc.rev (Real.toNNReal s) ≤ f j.succ.rev (Real.toNNReal s)
    rw [he, he']
    exact horder j.rev (Real.toNNReal s)
  -- Reverse the plateau indices back to the first k paths.
  have h := ordered_melon_endpoint_sum n k hk ℓ (T : ℝ) T.coe_nonneg g hz ho
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  have he : (⟨n - i.val, by omega⟩ : Fin (n + 1)).rev = ⟨i.val, by omega⟩ := by
    apply Fin.ext
    simp only [Fin.val_rev]
    omega
  change f ⟨i.val, by omega⟩ T =
    f (⟨n - i.val, by omega⟩ : Fin (n + 1)).rev (Real.toNNReal (T : ℝ)) -
    f (⟨n - i.val, by omega⟩ : Fin (n + 1)).rev (Real.toNNReal 0)
  simp only [he, Real.toNNReal_coe, Real.toNNReal_zero, hzero, sub_zero]

end PathLaws.DL
