/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.OrderedMelonMixedEnd

/-! # Ordered melon mixed end complement -/

@[expose] public section

open scoped BigOperators

namespace PathLaws.DL

variable {n k : ℕ} {τ z : ℝ} {ℓ : ℤ}

private theorem switch_family (hk : k ≤ n) (hτ : 0 < τ) (hz : τ ≤ z)
    (v : jumpSimplex k ⟨(τ, z), hz⟩) :
    ∃ t : DisjointFamilyJumps n ℓ (mixedEndIntervals k τ z hτ.le hz),
      ∀ i j, (t.val i).val j =
        if j.val < n - i.val then 0 else
          if j.val = n - i.val then Fin.cons (α := fun _ => ℝ) τ v.val i
          else (mixedEndIntervals k τ z hτ.le hz i).val.2 := by
  let xy := mixedEndIntervals k τ z hτ.le hz
  let s : Fin (k + 1) → ℝ := Fin.cons (α := fun _ => ℝ) τ v.val
  have hs : Monotone s := by
    -- Prefixing τ preserves weak order, including equal switches.
    intro a b hab
    revert hab
    refine Fin.cases (fun _ => ?_) (fun i => ?_) a
    · refine Fin.cases le_rfl (fun j => ?_) b
      exact v.property.1.1 j
    · refine Fin.cases (fun h => ?_) (fun j h => v.property.2 (Fin.succ_le_succ_iff.mp h)) b
      exact False.elim (by simp at h)
  have hbound (i : Fin (k + 1)) : τ ≤ s i ∧ s i ≤ (xy i).val.2 := by
    refine Fin.cases ⟨le_rfl, le_rfl⟩ (fun j => ?_) i
    simpa only [s, Fin.cons_succ, xy, mixedEndIntervals, Fin.val_succ, Nat.succ_ne_zero,
      ite_false] using ⟨v.property.1.1 j, v.property.1.2 j⟩
  let t : ∀ i, jumpSimplex n (xy i) := fun i =>
    ⟨fun j => if j.val < n - i.val then 0 else
      if j.val = n - i.val then s i else (xy i).val.2, by
      have hb := hbound i
      have he : 0 ≤ (xy i).val.2 := (xy i).property
      refine ⟨⟨fun j => ?_, fun j => ?_⟩, fun a b hab => ?_⟩
      all_goals dsimp only
      · split
        · exact le_rfl
        · split
          · exact hτ.le.trans hb.1
          · exact he
      · split
        · exact he
        · split
          · exact hb.2
          · exact le_rfl
      · change a.val ≤ b.val at hab
        by_cases ha : a.val < n - i.val
        · rw [ite_eq_left ha]
          split
          · exact le_rfl
          · split
            · exact hτ.le.trans hb.1
            · exact he
        · rw [ite_eq_right ha, ite_eq_right (by omega : ¬b.val < n - i.val)]
          by_cases hb' : b.val = n - i.val
          · rw [ite_eq_left hb', ite_eq_left (by omega : a.val = n - i.val)]
          · rw [ite_eq_right hb']
            split
            · exact hb.2
            · exact le_rfl⟩
  -- At the last coordinate interlacing compares the earlier end with the
  -- later switch or end. At interior coordinates the cutoffs differ by one.
  refine ⟨⟨t, (mixedEnd_disjoint_iff (ℓ := ℓ) hτ hz hk t).mpr ⟨?_, ?_⟩⟩, fun _ _ => rfl⟩
  · intro i j
    have hi : i.val + 1 ≤ n := by omega
    have hcut : n - i.val = (n - (i.val + 1)) + 1 := by omega
    have he : (xy i.castSucc).val.2 ≤ (xy i.succ).val.2 := by
      simp only [xy, mixedEndIntervals, Fin.val_castSucc, Fin.val_succ, Nat.succ_ne_zero,
        ite_false]
      split
      · exact hz
      · exact le_rfl
    by_cases hj : j.val + 1 = n
    · have hj' : j.succ = Fin.last n := Fin.ext hj
      rw [hj', Fin.snoc_last]
      change _ ≤ if j.val < n - (i.val + 1) then 0 else
        if j.val = n - (i.val + 1) then s i.succ else (xy i.succ).val.2
      rw [ite_eq_right (by omega)]
      split
      · have hi0 : i.val = 0 := by omega
        simpa only [xy, mixedEndIntervals, Fin.val_castSucc, hi0, ite_true] using
          (hbound i.succ).1
      · exact he
    · let a : Fin n := ⟨j.val + 1, by omega⟩
      have ha : j.succ = a.castSucc := Fin.ext rfl
      rw [ha, Fin.snoc_castSucc]
      change (if j.val + 1 < n - i.val then 0 else
          if j.val + 1 = n - i.val then s i.castSucc else (xy i.castSucc).val.2) ≤
        (if j.val < n - (i.val + 1) then 0 else
          if j.val = n - (i.val + 1) then s i.succ else (xy i.succ).val.2)
      simp only [hcut, Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]
      split
      · exact le_rfl
      · split
        · exact @hs i.castSucc i.succ (Nat.le_succ _)
        · exact he
  · intro i j hj
    change (if j.val < n - i.val then 0 else _) = 0
    exact ite_eq_left (by omega)

/-- The mixed-terminal endpoint pair admits a disjoint family, including a
zero-length terminal slab (DOV E:almost-fp). -/
theorem mixedEnd_admissible (hk : k ≤ n) (hτ : 0 < τ) (hz : τ ≤ z) (ℓ : ℤ) :
    DisjointFamilyAdmissible n ℓ (mixedEndIntervals k τ z hτ.le hz) := by
  -- Constant terminal-slab switches give a witness; endpoints are ordered.
  let v : jumpSimplex k ⟨(τ, z), hz⟩ := ⟨fun _ => τ, ⟨⟨fun _ => le_rfl, fun _ => hz⟩,
    monotone_const⟩⟩
  obtain ⟨t, _⟩ := switch_family (ℓ := ℓ) hk hτ hz v
  refine ⟨monotone_const, ?_, ⟨t⟩⟩
  intro i j hij
  change i.val ≤ j.val at hij
  simp only [mixedEndIntervals]
  split <;> split
  · exact le_rfl
  · exact hz
  · omega
  · exact le_rfl

private theorem extract_switches (hk : k ≤ n) (hτ : 0 < τ) (hz : τ ≤ z)
    (t : DisjointFamilyJumps n ℓ (mixedEndIntervals k τ z hτ.le hz))
    (hflat : ∀ i j, j.val < n - i.val → (t.val i).val j = 0) :
    ∃ v : jumpSimplex k ⟨(τ, z), hz⟩, ∀ i j, (t.val i).val j =
      if j.val < n - i.val then 0 else
        if j.val = n - i.val then Fin.cons (α := fun _ => ℝ) τ v.val i
        else (mixedEndIntervals k τ z hτ.le hz i).val.2 := by
  let xy := mixedEndIntervals k τ z hτ.le hz
  have hi := ((mixedEnd_disjoint_iff (ℓ := ℓ) hτ hz hk t.val).mp t.property).1
  -- The appended terminal coordinate provides the last-jump bound.
  have hlast (i : Fin k) (j : Fin n) (hj : j.val + 1 = n) :
      (xy i.castSucc).val.2 ≤ (t.val i.succ).val j := by
    have he : j.succ = Fin.last n := Fin.ext hj
    simpa only [he, Fin.snoc_last] using hi i j
  have hnext (i : Fin k) (j a : Fin n) (ha : a.val = j.val + 1) :
      (t.val i.castSucc).val a ≤ (t.val i.succ).val j := by
    have he : j.succ = a.castSucc := Fin.ext ha.symm
    simpa only [he, Fin.snoc_castSucc] using hi i j
  -- Interlacing propagates terminal jumps down the family. Beyond a survivor’s
  -- cutoff, the preceding path has already reached its terminal coordinate.
  have hterm (m : ℕ) (hm : m < k + 1) (j : Fin n)
      (hj : n - m < j.val) : (t.val ⟨m, hm⟩).val j = (xy ⟨m, hm⟩).val.2 := by
    induction m generalizing j with
    | zero => omega
    | succ m ih =>
      let i : Fin k := ⟨m, by omega⟩
      have hmpos : m ≠ 0 := by omega
      have he : (xy i.castSucc).val.2 = (xy i.succ).val.2 := by
        simp [xy, mixedEndIntervals, i, hmpos]
      apply le_antisymm ((t.val i.succ).property.1.2 j)
      rw [← he]
      by_cases h : j.val + 1 = n
      · exact hlast i j h
      · let a : Fin n := ⟨j.val + 1, by omega⟩
        have hh := hnext i j a rfl
        exact (ih (by omega) a (by dsimp [a]; omega)).ge.trans hh
  -- The only variable jump of each survivor is at its plateau cutoff.
  let c (i : Fin k) : Fin n := ⟨n - (i.val + 1), by have := i.isLt; omega⟩
  let v₀ (i : Fin k) : ℝ := (t.val i.succ).val (c i)
  -- At the cutoff, interlacing orders the switches themselves; the first
  -- survivor cannot switch before the early path ends.
  have hvmono : Monotone v₀ := by
    cases k with
    | zero => intro i; exact Fin.elim0 i
    | succ k =>
      apply Fin.monotone_iff_le_succ.mpr
      intro i
      let a : Fin (k + 1) := i.succ
      have ha : a.castSucc = i.castSucc.succ := Fin.ext rfl
      have h := hnext a (c a) (c i.castSucc) (by
        simp only [c, a, Fin.val_castSucc, Fin.val_succ]
        have := i.isLt
        omega)
      rw [ha] at h
      exact h
  have hvlo (i : Fin k) : τ ≤ v₀ i := by
    cases k with
    | zero => exact Fin.elim0 i
    | succ k =>
      have h := hlast (0 : Fin (k + 1)) (c 0) (by
        change n - (0 + 1) + 1 = n
        omega)
      exact h.trans (hvmono (Fin.zero_le i))
  let v : jumpSimplex k ⟨(τ, z), hz⟩ := ⟨v₀, ⟨⟨hvlo, fun i => by
    simpa only [mixedEndIntervals, Fin.val_succ, Nat.succ_ne_zero, ite_false] using
      (t.val i.succ).property.1.2 (c i)⟩, hvmono⟩⟩
  -- These cuts place every path on its plateau on (0, τ). After τ only
  -- the cutoff jump can change a survivor’s row before its terminal time.
  refine ⟨v, fun i j => ?_⟩
  split
  · exact hflat i j ‹_›
  · split
    · revert ‹j.val = n - i.val›
      refine Fin.cases (fun h => ?_) (fun a h => ?_) i
      · simp at h
        omega
      · have he : j = c a := Fin.ext h
        subst j
        rfl
    · exact hterm i.val i.isLt j (by omega)

private theorem survivor_length (f : RowProfiles n) (z s : ℝ) (hs : 0 ≤ s)
    (hsz : s ≤ z) (c : Fin n) (t : jumpSimplex n ⟨(0, z), hs.trans hsz⟩)
    (ht : ∀ j, t.val j = if j.val < c.val then 0 else if j.val = c.val then s else z) :
    pathLength f _ t = (f c.castSucc s - f c.castSucc 0) + (f c.succ z - f c.succ s) := by
  -- Compare with the plateau path: only the gap at the switch changes.
  let u : jumpSimplex n ⟨(0, z), hs.trans hsz⟩ :=
    ⟨fun j => if j.val < c.val then 0 else z, by
      refine ⟨⟨fun j => ?_, fun j => ?_⟩, fun a b hab => ?_⟩
      all_goals dsimp only
      · split
        · exact le_rfl
        · exact hs.trans hsz
      · split
        · exact hs.trans hsz
        · exact le_rfl
      · change a.val ≤ b.val at hab
        split <;> split
        · exact le_rfl
        · exact hs.trans hsz
        · omega
        · exact le_rfl⟩
  have hu := endpoint_jump_length n c.val c.isLt.le z (hs.trans hsz) f u (fun _ => rfl)
  have hd : gapSum f t - gapSum f u = gap f c s - gap f c z := by
    unfold gapSum
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single c]
    · simp only [ht, lt_irrefl, ite_false, ite_true, u]
    · intro j _ hj
      have hne : j.val ≠ c.val := fun h => hj (Fin.ext h)
      simp only [ht, u, ite_eq_right hne, sub_self]
    · simp
  rw [pathLength_eq_endpoints_sub_gapSum_aux] at hu ⊢
  change _ = f c.castSucc z - f c.castSucc 0 at hu
  unfold gap at hd
  linarith

private theorem switch_family_length (hk : k ≤ n) (hτ : 0 < τ) (hz : τ ≤ z)
    (f : RowProfiles n) (v : jumpSimplex k ⟨(τ, z), hz⟩)
    (t : DisjointFamilyJumps n ℓ (mixedEndIntervals k τ z hτ.le hz))
    (ht : ∀ i j, (t.val i).val j = if j.val < n - i.val then 0 else
        if j.val = n - i.val then Fin.cons (α := fun _ => ℝ) τ v.val i
        else (mixedEndIntervals k τ z hτ.le hz i).val.2) :
    disjointFamilyLength f _ t =
      (∑ i : Fin (k + 1), (mixedEndTopRows hk f i τ - mixedEndTopRows hk f i 0)) +
        ∑ i : Fin k, adjacentForwardCost (mixedEndTopRows hk f) ⟨(τ, z), hz⟩ v i := by
  -- The early path gives the first prefix increment. Each survivor adds its
  -- plateau increment and the adjacent two-row contribution on the last slab.
  have hfirst : pathLength f _ (t.val 0) =
      mixedEndTopRows hk f 0 τ - mixedEndTopRows hk f 0 0 := by
    apply endpoint_jump_length n n le_rfl τ hτ.le f (t.val 0)
    intro j
    have hj : j.val < n - (0 : Fin (k + 1)).val := j.isLt
    exact (ht 0 j).trans ((ite_eq_left hj).trans (ite_eq_left j.isLt).symm)
  have hsurv (i : Fin k) :
      pathLength f _ (t.val i.succ) =
        (mixedEndTopRows hk f i.succ τ - mixedEndTopRows hk f i.succ 0) +
          adjacentForwardCost (mixedEndTopRows hk f) ⟨(τ, z), hz⟩ v i := by
    let c : Fin n := ⟨n - (i.val + 1), by have := i.isLt; omega⟩
    have h := survivor_length f z (v.val i) (hτ.le.trans (v.property.1.1 i))
      (v.property.1.2 i) c (t.val i.succ) (by
        intro j
        simpa only [c, Fin.val_succ, Fin.cons_succ, mixedEndIntervals, Nat.succ_ne_zero,
          ite_false] using ht i.succ j)
    have he : c.succ = (⟨n - i.val, by omega⟩ : Fin (n + 1)) := Fin.ext (by
      dsimp [c]
      have := i.isLt
      omega)
    rw [he] at h
    unfold adjacentForwardCost mixedEndTopRows
    change pathLength f ⟨(0, z), hτ.le.trans hz⟩ (t.val i.succ) = (f c.castSucc τ - f c.castSucc 0)
      +
      ((f c.castSucc (v.val i) - f c.castSucc τ) +
        (f ⟨n - i.val, by omega⟩ z - f ⟨n - i.val, by omega⟩ (v.val i)))
    linarith
  unfold disjointFamilyLength
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ
    (fun i : Fin (k + 1) => mixedEndTopRows hk f i τ - mixedEndTopRows hk f i 0), hfirst]
  simp only [hsurv, Finset.sum_add_distrib]
  ring

/-- The mixed-terminal value is the common prefix value plus the supremum of
the adjacent survivor lengths (DOV E:almost-fp). -/
theorem ordered_melon_mixed_end_split (hk : k ≤ n) (ℓ : ℤ)
    (hτ : 0 < τ) (hz : τ ≤ z) (f : RowProfiles n)
    (hzero : ∀ i, f i 0 = 0)
    (horder : ∀ j : Fin n, ∀ s ∈ Set.Icc (0 : ℝ) z, f j.castSucc s ≤ f j.succ s) :
    disjointFamilyLastPassage f (mixedEndIntervals k τ z hτ.le hz)
        (mixedEnd_admissible hk hτ hz ℓ) =
      disjointFamilyLastPassage f (fun _ : Fin (k + 1) => ⟨(0, τ), hτ.le⟩)
        (endpoint_family_admissible n (k + 1) (by omega) ℓ τ hτ.le) +
      sSup (Set.range (fun v : jumpSimplex k ⟨(τ, z), hz⟩ =>
        ∑ i : Fin k, adjacentForwardCost (mixedEndTopRows hk f) ⟨(τ, z), hz⟩ v i)) := by
  let xy := mixedEndIntervals k τ z hτ.le hz
  let F := mixedEndTopRows hk f
  let slab : TimeInterval := ⟨(τ, z), hz⟩
  let A (v : jumpSimplex k slab) := ∑ i : Fin k, adjacentForwardCost F slab v i
  have hp := ordered_melon_endpoint_sum n (k + 1) (by omega) ℓ τ hτ.le f hzero
    (fun j s hs => horder j s ⟨hs.1, hs.2.trans hz⟩)
  rw [hp]
  change _ = (∑ i : Fin (k + 1), (F i τ - F i 0)) + sSup (Set.range A)
  -- Attainment lets us flatten an optimizer, then read off its survivor tuple.
  obtain ⟨t, ht, hmax⟩ := disjointFamilyLastPassage_attained f xy (mixedEnd_admissible hk hτ hz ℓ)
  obtain ⟨u, hu, htu⟩ := mixedEnd_flatten hk ℓ τ z hτ hz f hzero horder t
  obtain ⟨v, hv⟩ := extract_switches hk hτ hz u
    (fun i j hj => (hu i j).trans (ite_eq_left hj))
  have hlen := switch_family_length hk hτ hz f v u hv
  change disjointFamilyLength f xy u = _ + A v at hlen
  -- Every weak simplex point reconstructs a feasible family, so the extracted
  -- survivor tuple also attains the supremum of terminal-slab lengths.
  have hterminal (w : jumpSimplex k slab) : A w ≤ A v := by
    obtain ⟨p, hp⟩ := switch_family (ℓ := ℓ) hk hτ hz w
    have hw := switch_family_length hk hτ hz f w p hp
    change disjointFamilyLength f xy p = _ + A w at hw
    have hb := (hmax p).trans htu
    rw [hw, hlen] at hb
    exact le_of_add_le_add_left hb
  have hsup : sSup (Set.range A) = A v := by
    have hb : BddAbove (Set.range A) := ⟨A v, by rintro _ ⟨w, rfl⟩; exact hterminal w⟩
    exact le_antisymm (csSup_le ⟨A v, Set.mem_range_self v⟩
      (by rintro _ ⟨w, rfl⟩; exact hterminal w)) (le_csSup hb (Set.mem_range_self v))
  rw [← ht, hsup, ← hlen]
  exact le_antisymm htu (hmax u)

/-- The reverse-melon mixed-terminal value is the full top-row increment
minus backwards first passage across the terminal slab (DOV L:k-line-prior). -/
theorem ordered_melon_mixed_end_complement (hk : k ≤ n) (ℓ : ℤ)
    (hτ : 0 < τ) (hz : τ ≤ z) (f : RowProfiles n)
    (hzero : ∀ i, f i 0 = 0)
    (horder : ∀ j : Fin n, ∀ s ∈ Set.Icc (0 : ℝ) z, f j.castSucc s ≤ f j.succ s) :
    disjointFamilyLastPassage f (mixedEndIntervals k τ z hτ.le hz)
        (mixedEnd_admissible hk hτ hz ℓ) =
      (∑ i : Fin (k + 1), (f ⟨n - i.val, by omega⟩ z - f ⟨n - i.val, by omega⟩ 0)) -
        backwardFirstPassage (mixedEndTopRows hk f) ⟨(τ, z), hz⟩ := by
  -- Complement the adjacent survivor costs by the accepted backwards path.
  rw [ordered_melon_mixed_end_split hk ℓ hτ hz f hzero horder, adjacentForwardCost_sup,
    ordered_melon_endpoint_sum n (k + 1) (by omega) ℓ τ hτ.le f hzero
      (fun j s hs => horder j s ⟨hs.1, hs.2.trans hz⟩)]
  -- Adding the prefix telescopes the top-row increments over the two slabs.
  simp only [mixedEndTopRows, Finset.sum_sub_distrib]
  ring

end PathLaws.DL

end
