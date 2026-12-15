/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Set.Card

/-!
# Helpers for `thin_tails`: the pointwise tail inequality

Deterministic combinatorics of the proof of Lemma 6.3 (Part V, (6.7)). For a finite group `G` of at
most `m` sites with extended
values `y`, the sum over the group of `y 1{y > T}` is at most `2 M + m D 1{D > T}`, where `M` is the
largest value and `D`
the third largest (counting distinct sites): at most two sites exceed `D`, and every other term is
at most `D 1{D > T}`.
For a list in which each site occurs at most `m₀` times this gives the bound of the sum over the
list by `m₀` times the sum
over the visited groups, which is then dominated by the sums over the four chains of visited groups.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.ThinTailsAux

/-- The group of sites with a given rectangle index. -/
def grp (rect : ℤ × ℤ → ℤ × ℤ) (idx : ℤ × ℤ) : Set (ℤ × ℤ) := {k | rect k = idx}

/-- At most two sites of a finite set `s ⊆ G` have value strictly above the third largest value on
`G`.
-/
theorem card_filter_lt_third_le (G : Set (ℤ × ℤ)) (y : ℤ × ℤ → ℝ≥0∞) (s : Finset (ℤ × ℤ))
    (hs : (↑s : Set (ℤ × ℤ)) ⊆ G) :
    (s.filter fun k => (⨆ (t : Finset (ℤ × ℤ)) (_ : (↑t : Set (ℤ × ℤ)) ⊆ G ∧ t.card = 3),
      ⨅ j ∈ t, y j) < y k).card ≤ 2 := by
  classical
  by_contra h
  have h : 3 ≤ _ := Nat.lt_of_not_ge h
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq (s := s.filter fun k => (⨆ (t : Finset (ℤ ×
    ℤ))
    (_ : (↑t : Set (ℤ × ℤ)) ⊆ G ∧ t.card = 3), ⨅ j ∈ t, y j) < y k) (n := 3) h
  have hne : t.Nonempty := Finset.card_pos.1 (by rw [htc]; norm_num)
  obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_inf t hne y
  have hinf : ⨅ j ∈ t, y j = y k := by rw [← Finset.inf_eq_iInf]; exact hkeq
  have htG : (↑t : Set (ℤ × ℤ)) ⊆ G := fun j hj => hs (Finset.mem_filter.1 (hts hj)).1
  have hle : ⨅ j ∈ t, y j ≤ ⨆ (t : Finset (ℤ × ℤ)) (_ : (↑t : Set (ℤ × ℤ)) ⊆ G ∧ t.card = 3),
      ⨅ j ∈ t, y j :=
    le_iSup₂ (f := fun (t : Finset (ℤ × ℤ)) (_ : (↑t : Set (ℤ × ℤ)) ⊆ G ∧ t.card = 3) => ⨅ j ∈ t,
      y j)
      t ⟨htG, htc⟩
  have hlt := (Finset.mem_filter.1 (hts hk)).2
  rw [hinf] at hle
  exact absurd hle (not_le.2 hlt)

/-- The pointwise inequality of one group: `∑_{k ∈ G} y_k 1{y_k > T} ≤ 2 M + m D 1{D > T}` (Part V,
(6.7) without
multiplicities). -/
theorem group_sum_le {G : Set (ℤ × ℤ)} (hG : G.Finite) {m : ℕ} (hm : G.ncard ≤ m) (y : ℤ × ℤ → ℝ≥0∞)
    (T : ℝ≥0∞) :
    ∑ k ∈ hG.toFinset, (if T < y k then y k else 0) ≤
      2 * (⨆ k ∈ G, y k) + (m : ℝ≥0∞) * (Set.Ioi T).indicator id
        (⨆ (s : Finset (ℤ × ℤ)) (_ : (↑s : Set (ℤ × ℤ)) ⊆ G ∧ s.card = 3), ⨅ k ∈ s, y k) := by
  classical
  set D : ℝ≥0∞ := ⨆ (s : Finset (ℤ × ℤ)) (_ : (↑s : Set (ℤ × ℤ)) ⊆ G ∧ s.card = 3), ⨅ k ∈ s, y k
  with hD
  set M : ℝ≥0∞ := ⨆ k ∈ G, y k with hM
  rw [← Finset.sum_filter_add_sum_filter_not hG.toFinset (fun k => D < y k)]
  have hcard2 : (hG.toFinset.filter fun k => D < y k).card ≤ 2 :=
    card_filter_lt_third_le G y hG.toFinset (by simp)
  have hcardm : (hG.toFinset.filter fun k => ¬ D < y k).card ≤ m := by
    calc _ ≤ hG.toFinset.card := Finset.card_filter_le _ _
      _ = G.ncard := (Set.ncard_eq_toFinset_card G hG).symm
      _ ≤ m := hm
  have h1 : ∑ k ∈ hG.toFinset.filter (fun k => D < y k), (if T < y k then y k else 0) ≤ 2 * M := by
    calc _ ≤ ∑ k ∈ hG.toFinset.filter (fun k => D < y k), M := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkG : k ∈ G := hG.mem_toFinset.1 (Finset.mem_filter.1 hk).1
          have hyM : y k ≤ M := le_iSup₂ (f := fun k (_ : k ∈ G) => y k) k hkG
          split_ifs
          · exact hyM
          · exact zero_le
      _ = (hG.toFinset.filter fun k => D < y k).card • M := Finset.sum_const _
      _ ≤ 2 * M := by
          rw [nsmul_eq_mul]
          gcongr
          exact_mod_cast hcard2
  have h2 : ∑ k ∈ hG.toFinset.filter (fun k => ¬ D < y k), (if T < y k then y k else 0) ≤
      (m : ℝ≥0∞) * (Set.Ioi T).indicator id D := by
    calc _ ≤ ∑ k ∈ hG.toFinset.filter (fun k => ¬ D < y k), (Set.Ioi T).indicator id D := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkD : y k ≤ D := not_lt.1 (Finset.mem_filter.1 hk).2
          split_ifs with h
          · have hmem : D ∈ Set.Ioi T := lt_of_lt_of_le h hkD
            rw [Set.indicator_of_mem hmem]
            exact hkD
          · exact zero_le
      _ = (hG.toFinset.filter fun k => ¬ D < y k).card • (Set.Ioi T).indicator id D :=
      Finset.sum_const _
      _ ≤ (m : ℝ≥0∞) * (Set.Ioi T).indicator id D := by
          rw [nsmul_eq_mul]
          gcongr
  exact add_le_add h1 h2

/-- A list in which each site occurs at most `m₀` times has sum at most `m₀` times the sum over its
distinct sites.
-/
theorem list_sum_le (l : List (ℤ × ℤ)) (m₀ : ℕ) (hl : ∀ k, l.count k ≤ m₀) (g : ℤ × ℤ → ℝ≥0∞) :
    (l.map g).sum ≤ (m₀ : ℝ≥0∞) * ∑ k ∈ l.toFinset, g k := by
  classical
  rw [Finset.sum_list_map_count, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [nsmul_eq_mul]
  gcongr
  exact_mod_cast hl k

/-- The sum over the distinct sites of a list is at most the sum, over the visited groups, of the
sums over the groups.
-/
theorem fiber_sum_le (l : List (ℤ × ℤ)) (rect : ℤ × ℤ → ℤ × ℤ) (hfin : ∀ idx, (grp rect idx).Finite)
    (g : ℤ × ℤ → ℝ≥0∞) :
    ∑ k ∈ l.toFinset, g k ≤ ∑ idx ∈ l.toFinset.image rect, ∑ k ∈ (hfin idx).toFinset, g k := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := rect) (t := l.toFinset.image rect)
    (fun k hk => Finset.mem_image_of_mem _ hk)]
  refine Finset.sum_le_sum fun idx _ => Finset.sum_le_sum_of_subset ?_
  intro k hk
  have := (Finset.mem_filter.1 hk).2
  simpa [grp] using this

/-- A sum over a finite set of indices covered by four duplicate-free lists is at most the sum of
the four list sums.
-/
theorem sum_le_chains (R : Finset (ℤ × ℤ)) (ch : Fin 4 → List (ℤ × ℤ)) (hnd : ∀ i, (ch i).Nodup)
    (hcov : ∀ idx ∈ R, ∃ i, idx ∈ ch i) (h : ℤ × ℤ → ℝ≥0∞) :
    ∑ idx ∈ R, h idx ≤ ∑ i, ((ch i).map h).sum := by
  classical
  calc ∑ idx ∈ R, h idx ≤ ∑ idx ∈ R, ∑ i, if idx ∈ ch i then h idx else 0 := by
        refine Finset.sum_le_sum fun idx hidx => ?_
        obtain ⟨i, hi⟩ := hcov idx hidx
        calc h idx = if idx ∈ ch i then h idx else 0 := by simp [hi]
          _ ≤ _ := Finset.single_le_sum (f := fun i => if idx ∈ ch i then h idx else 0)
            (fun _ _ => zero_le) (Finset.mem_univ i)
    _ = ∑ i, ∑ idx ∈ R, if idx ∈ ch i then h idx else 0 := Finset.sum_comm
    _ ≤ ∑ i, ((ch i).map h).sum := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← List.sum_toFinset h (hnd i), ← Finset.sum_filter]
        exact Finset.sum_le_sum_of_subset fun idx hidx => by simpa using (Finset.mem_filter.1
        hidx).2

/-- The sum over a chain of `2 M + D` splits. -/
theorem chain_sum_split (ch : List (ℤ × ℤ)) (M D : ℤ × ℤ → ℝ≥0∞) :
    (ch.map fun idx => 2 * M idx + D idx).sum = 2 * (ch.map M).sum + (ch.map D).sum := by
  induction ch with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [mul_add]
    ring

/-- The pointwise inequality for a list in approximate order (Part V, (6.7) with multiplicities and
the four chains).
-/
theorem tail_sum_le (m m₀ : ℕ) (rect : ℤ × ℤ → ℤ × ℤ)
    (hcount : ∀ idx, (grp rect idx).Finite ∧ (grp rect idx).ncard ≤ m)
    (y : ℤ × ℤ → ℝ≥0∞) (T : ℝ≥0∞) (l : List (ℤ × ℤ)) (hl : ∀ k, l.count k ≤ m₀)
    (ch : Fin 4 → List (ℤ × ℤ)) (hnd : ∀ i, (ch i).Nodup) (hcov : ∀ k ∈ l, ∃ i, rect k ∈ ch i) :
    (l.map fun k => if T < y k then y k else 0).sum ≤ (m₀ : ℝ≥0∞) * ∑ i : Fin 4,
      (2 * ((ch i).map fun idx => ⨆ k ∈ grp rect idx, y k).sum +
        ((ch i).map fun idx => (m : ℝ≥0∞) * (Set.Ioi T).indicator id
          (⨆ (s : Finset (ℤ × ℤ)) (_ : (↑s : Set (ℤ × ℤ)) ⊆ grp rect idx ∧ s.card = 3),
            ⨅ k ∈ s, y k)).sum) := by
  classical
  refine (list_sum_le l m₀ hl _).trans ?_
  gcongr
  refine (fiber_sum_le l rect (fun idx => (hcount idx).1) _).trans ?_
  have hgroup : ∀ idx, ∑ k ∈ ((hcount idx).1).toFinset, (if T < y k then y k else 0) ≤
      2 * (⨆ k ∈ grp rect idx, y k) + (m : ℝ≥0∞) * (Set.Ioi T).indicator id
        (⨆ (s : Finset (ℤ × ℤ)) (_ : (↑s : Set (ℤ × ℤ)) ⊆ grp rect idx ∧ s.card = 3), ⨅ k ∈ s, y k)
        :=
    fun idx => group_sum_le (hcount idx).1 (hcount idx).2 y T
  refine (Finset.sum_le_sum fun idx _ => hgroup idx).trans ?_
  refine (sum_le_chains (l.toFinset.image rect) ch hnd ?_ _).trans ?_
  · intro idx hidx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hidx
    exact hcov k (List.mem_toFinset.1 hk)
  · refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
    exact chain_sum_split (ch i) (fun idx => ⨆ k ∈ grp rect idx, y k) _

/-- The chains of rectangle indices over which the maxima and third largest values are summed:
weakly increasing, without
repetition, in the box `[-I, I] × [-J, J]`. -/
def chainCond (I J : ℕ) (ch : List (ℤ × ℤ)) : Prop :=
  ch.Nodup ∧ ch.Pairwise (fun u v => u.1 ≤ v.1 ∧ u.2 ≤ v.2) ∧
    ∀ idx ∈ ch, |idx.1| ≤ (I : ℤ) ∧ |idx.2| ≤ (J : ℤ)

/-- The largest sum, over admissible chains of rectangles, of the rectangle maxima of the field. -/
noncomputable def supM {Ω : Type*} (rect : ℤ × ℤ → ℤ × ℤ) (I J : ℕ) (Y : ℤ × ℤ → Ω → ℝ≥0) (ω : Ω) :
ℝ≥0∞ :=
  ⨆ (ch : List (ℤ × ℤ)) (_ : chainCond I J ch), (ch.map fun idx => ⨆ k ∈ grp rect idx, (Y k ω :
  ℝ≥0∞)).sum

/-- The largest sum, over admissible chains of rectangles, of `m D 1{D > T}` for the third largest
values `D`.
-/
noncomputable def supD {Ω : Type*} (rect : ℤ × ℤ → ℤ × ℤ) (m I J : ℕ) (Y : ℤ × ℤ → Ω → ℝ≥0) (T : ℝ)
(ω : Ω) :
    ℝ≥0∞ :=
  ⨆ (ch : List (ℤ × ℤ)) (_ : chainCond I J ch),
    (ch.map fun idx => (m : ℝ≥0∞) * (Set.Ioi (ENNReal.ofReal T)).indicator id
      (⨆ (s : Finset (ℤ × ℤ)) (_ : (↑s : Set (ℤ × ℤ)) ⊆ grp rect idx ∧ s.card = 3),
        ⨅ k ∈ s, (Y k ω : ℝ≥0∞))).sum

/-- The tail sum of a list in approximate order is dominated by the maxima and third largest values
along the chains.
-/
theorem tail_le_sup {Ω : Type*} (m m₀ I J : ℕ) (rect : ℤ × ℤ → ℤ × ℤ)
    (hcount : ∀ idx, (grp rect idx).Finite ∧ (grp rect idx).ncard ≤ m)
    (Y : ℤ × ℤ → Ω → ℝ≥0) (T : ℝ) (hT : 0 ≤ T) (ω : Ω) (l : List (ℤ × ℤ)) (hl : ∀ k, l.count k ≤ m₀)
    (ch : Fin 4 → List (ℤ × ℤ)) (hch : ∀ i, chainCond I J (ch i)) (hcov : ∀ k ∈ l, ∃ i, rect k ∈ ch
    i) :
    (l.map fun k => if T < (Y k ω : ℝ) then (Y k ω : ℝ≥0∞) else 0).sum ≤
      ((m₀ : ℝ≥0∞) * 4) * (2 * supM rect I J Y ω + supD rect m I J Y T ω) := by
  have hy : ∀ k, T < ((Y k ω : ℝ≥0) : ℝ) ↔ ENNReal.ofReal T < (Y k ω : ℝ≥0∞) := fun k =>
    (ENNReal.ofReal_lt_iff_lt_toReal hT ENNReal.coe_ne_top).symm.trans (by simp)
  have hmap : (l.map fun k => if T < (Y k ω : ℝ) then (Y k ω : ℝ≥0∞) else 0) =
      (l.map fun k => if ENNReal.ofReal T < (Y k ω : ℝ≥0∞) then (Y k ω : ℝ≥0∞) else 0) :=
    List.map_congr_left fun k _ => by simp only [hy]
  rw [hmap]
  refine (tail_sum_le m m₀ rect hcount (fun k => (Y k ω : ℝ≥0∞)) (ENNReal.ofReal T) l hl ch
    (fun i => (hch i).1) hcov).trans ?_
  rw [mul_assoc]
  gcongr
  calc _ ≤ ∑ _i : Fin 4, (2 * supM rect I J Y ω + supD rect m I J Y T ω) := by
        refine Finset.sum_le_sum fun i _ => add_le_add ?_ ?_
        · gcongr
          exact le_iSup₂ (f := fun (ch : List (ℤ × ℤ)) (_ : chainCond I J ch) =>
            (ch.map fun idx => ⨆ k ∈ grp rect idx, (Y k ω : ℝ≥0∞)).sum) (ch i) (hch i)
        · exact le_iSup₂ (f := fun (ch : List (ℤ × ℤ)) (_ : chainCond I J ch) =>
            (ch.map fun idx => (m : ℝ≥0∞) * (Set.Ioi (ENNReal.ofReal T)).indicator id
              (⨆ (s : Finset (ℤ × ℤ)) (_ : (↑s : Set (ℤ × ℤ)) ⊆ grp rect idx ∧ s.card = 3),
                ⨅ k ∈ s, (Y k ω : ℝ≥0∞))).sum) (ch i) (hch i)
    _ = 4 * (2 * supM rect I J Y ω + supD rect m I J Y T ω) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num

/-- A supremum over lists of sums of measurable functions is measurable. -/
theorem measurable_chainSup {Ω : Type*} [MeasurableSpace Ω] (p : List (ℤ × ℤ) → Prop)
    (F : ℤ × ℤ → Ω → ℝ≥0∞) (hF : ∀ idx, Measurable (F idx)) :
    Measurable fun ω => ⨆ (ch : List (ℤ × ℤ)) (_ : p ch), (ch.map fun idx => F idx ω).sum := by
  refine Measurable.iSup fun ch => Measurable.iSup_Prop _ ?_
  induction ch with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hF a).add ih

end AhlbergHoffman.Strict.Improvement.ThinTailsAux
