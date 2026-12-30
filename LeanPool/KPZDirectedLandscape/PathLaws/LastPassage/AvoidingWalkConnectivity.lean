/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AvoidingWalkCornerOrder
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic

/-! Finite avoiding-walk configurations and their corner-flip connectivity. -/

@[expose] public section

namespace PathLaws.AvoidingWalk

/-- Corwin–Hammond, Lemmas 2.6 and 2.7, §6: the pointwise minimum of two
admissible configurations with the same boundary data is admissible. -/
theorem admissible_min {n m : ℕ} {S : Set (Fin (m + 2))}
    {b : Fin (m + 2) → ℤ} {l r : Fin n → ℤ} {p : Fin (m + 2) → ℤ}
    {x y : Heights n m} (hx : Admissible S b l r p x)
    (hy : Admissible S b l r p y) :
    Admissible S b l r p (fun i t => min (x i t) (y i t)) := by
  -- Endpoints and parity are inherited from whichever walk attains the minimum.
  rcases hx with ⟨hxl, hxr, hxstep, hxpar, hxrow, hxbar⟩
  rcases hy with ⟨hyl, hyr, hystep, hypar, hyrow, hybar⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; simp [hxl i, hyl i]
  · intro i; simp [hxr i, hyr i]
  · -- The minimum is one-Lipschitz, and adjacent heights have opposite parity.
    intro i s t hst
    have hs := hxstep i s t hst
    have ht := hystep i s t hst
    have hp := hxpar i s
    have hq := hypar i s
    have hp' := hxpar i t
    have hq' := hypar i t
    simp only [min_def]
    split <;> split <;> omega
  · intro i t
    simp only [min_def]
    split
    · exact hxpar i t
    · exact hypar i t
  · -- Strict row order is preserved by the minimum.
    intro i j t hij ht
    have hx' := hxrow i j t hij ht
    have hy' := hyrow i j t hij ht
    simp only [min_def]
    split <;> split <;> omega
  · intro i t ht
    have hx' := hxbar i t ht
    have hy' := hybar i t ht
    simp only [min_def]
    split <;> omega


/-- Corwin–Hammond, Lemmas 2.6 and 2.7, §6: the pointwise maximum of two
admissible configurations with the same boundary data is admissible. -/
theorem admissible_max {n m : ℕ} {S : Set (Fin (m + 2))}
    {b : Fin (m + 2) → ℤ} {l r : Fin n → ℤ} {p : Fin (m + 2) → ℤ}
    {x y : Heights n m} (hx : Admissible S b l r p x)
    (hy : Admissible S b l r p y) :
    Admissible S b l r p (fun i t => max (x i t) (y i t)) := by
  -- Endpoints and parity are inherited from whichever walk attains the maximum.
  rcases hx with ⟨hxl, hxr, hxstep, hxpar, hxrow, hxbar⟩
  rcases hy with ⟨hyl, hyr, hystep, hypar, hyrow, hybar⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; simp [hxl i, hyl i]
  · intro i; simp [hxr i, hyr i]
  · -- The maximum is one-Lipschitz, and adjacent heights have opposite parity.
    intro i s t hst
    have hs := hxstep i s t hst
    have ht := hystep i s t hst
    have hp := hxpar i s
    have hq := hypar i s
    have hp' := hxpar i t
    have hq' := hypar i t
    simp only [max_def]
    split <;> split <;> omega
  · intro i t
    simp only [max_def]
    split
    · exact hypar i t
    · exact hxpar i t
  · -- Strict row order is preserved by the maximum.
    intro i j t hij ht
    have hx' := hxrow i j t hij ht
    have hy' := hyrow i j t hij ht
    simp only [max_def]
    split <;> split <;> omega
  · intro i t ht
    have hx' := hxbar i t ht
    have hy' := hybar i t ht
    simp only [max_def]
    split <;> omega

/-- Corwin–Hammond, Lemmas 2.6 and 2.7, §6: each height is bounded by
its left endpoint plus or minus the elapsed number of steps. -/
theorem admissible_height_bounds {n m : ℕ} {S : Set (Fin (m + 2))}
    {b : Fin (m + 2) → ℤ} {l r : Fin n → ℤ} {p : Fin (m + 2) → ℤ}
    {x : Heights n m} (hx : Admissible S b l r p x) (i : Fin n)
    (t : Fin (m + 2)) :
    l i - (t.val : ℤ) ≤ x i t ∧ x i t ≤ l i + (t.val : ℤ) := by
  -- Induct over time, starting from the left endpoint.
  have h : ∀ k : ℕ, ∀ t : Fin (m + 2), t.val = k →
      l i - (k : ℤ) ≤ x i t ∧ x i t ≤ l i + (k : ℤ) := by
    intro k
    induction k with
    | zero =>
      intro t ht
      have ht0 : t = 0 := Fin.ext ht
      subst t
      simp [hx.1 i]
    | succ k ih =>
      intro t ht
      have hk : k < m + 2 := by have := t.isLt; omega
      let s : Fin (m + 2) := ⟨k, hk⟩
      have hs := ih s rfl
      have hstep := hx.2.2.1 i s t (by simp [s, ht])
      push_cast
      omega
  exact h t.val t rfl

/-- Corwin–Hammond, Lemmas 2.6 and 2.7, §6: admissible bridges form a
finite type, including when the row index type is empty. -/
theorem finite_admissible {n m : ℕ} (S : Set (Fin (m + 2)))
    (b : Fin (m + 2) → ℤ) (l r : Fin n → ℤ) (p : Fin (m + 2) → ℤ) :
    Finite {x : Heights n m // Admissible S b l r p x} := by
  -- Each coordinate belongs to a finite integer interval.
  let (i : Fin n) (t : Fin (m + 2)) :
      Finite {z : ℤ // z ∈ Set.Icc (l i - (t.val : ℤ)) (l i + (t.val : ℤ))} :=
    (Set.finite_Icc _ _).to_subtype
  -- The map into the product of these intervals remembers every coordinate.
  let f : {x : Heights n m // Admissible S b l r p x} →
      (∀ i : Fin n, ∀ t : Fin (m + 2),
        {z : ℤ // z ∈ Set.Icc (l i - (t.val : ℤ)) (l i + (t.val : ℤ))}) :=
    fun x i t => ⟨x.val i t, admissible_height_bounds x.property i t⟩
  apply Finite.of_injective f
  intro x y h
  apply Subtype.ext
  funext i t
  exact congrArg Subtype.val (congrFun (congrFun h i) t)

/-- Corwin–Hammond, Lemmas 2.6 and 2.7, §6: whenever an admissible
configuration exists, there is a pointwise least admissible configuration. -/
theorem exists_least_admissible {n m : ℕ} {S : Set (Fin (m + 2))}
    {b : Fin (m + 2) → ℤ} {l r : Fin n → ℤ} {p : Fin (m + 2) → ℤ}
    (h : ∃ x, Admissible S b l r p x) :
    ∃ x, Admissible S b l r p x ∧
      ∀ y, Admissible S b l r p y → ∀ i t, x i t ≤ y i t := by
  classical
  -- Minimize the sum of all heights over the finite admissible set.
  let A : Set (Heights n m) := {x | Admissible S b l r p x}
  let : Finite A := finite_admissible S b l r p
  let total : Heights n m → ℤ := fun x =>
    ∑ q : Fin n × Fin (m + 2), x q.1 q.2
  obtain ⟨x, hx, hmin⟩ := Set.exists_min_image A total (Set.toFinite A) h
  refine ⟨x, hx, ?_⟩
  intro y hy i t
  by_contra hn
  -- A lower coordinate would make the admissible pointwise minimum smaller.
  let z : Heights n m := fun j s => min (x j s) (y j s)
  have hz : Admissible S b l r p z := admissible_min hx hy
  have hle := hmin z hz
  have hlt : total z < total x := by
    apply Finset.sum_lt_sum
    · intro q _
      exact min_le_left _ _
    · refine ⟨(i, t), Finset.mem_univ _, ?_⟩
      change min (x i t) (y i t) < x i t
      exact lt_of_le_of_lt (min_le_right _ _) (lt_of_not_ge hn)
  exact (not_lt_of_ge hle) hlt

/-- Corwin–Hammond, Lemmas 2.6 and 2.7, §6: the minimum of bridges with
ordered boundary and barrier data is admissible for the lower data. -/
theorem admissible_min_ordered {n m : ℕ} {S : Set (Fin (m + 2))}
    {b c : Fin (m + 2) → ℤ} {l r L R : Fin n → ℤ} {p : Fin (m + 2) → ℤ}
    {x y : Heights n m} (hx : Admissible S b l r p x)
    (hy : Admissible S c L R p y)
    (hl : ∀ i, l i ≤ L i) (hr : ∀ i, r i ≤ R i)
    (hb : ∀ t ∈ S, b t ≤ c t) :
    Admissible S b l r p (fun i t => min (x i t) (y i t)) := by
  -- Ordered endpoints give the lower endpoints for the minimum.
  rcases hx with ⟨hxl, hxr, hxstep, hxpar, hxrow, hxbar⟩
  rcases hy with ⟨hyl, hyr, hystep, hypar, hyrow, hybar⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; simp [hxl i, hyl i, min_eq_left (hl i)]
  · intro i; simp [hxr i, hyr i, min_eq_left (hr i)]
  · -- Nearest-neighbor steps and common parity control the minimum.
    intro i s t hst
    have hs := hxstep i s t hst
    have ht := hystep i s t hst
    have hp := hxpar i s
    have hq := hypar i s
    have hp' := hxpar i t
    have hq' := hypar i t
    simp only [min_def]
    split <;> split <;> omega
  · intro i t
    simp only [min_def]
    split
    · exact hxpar i t
    · exact hypar i t
  · -- The minimum preserves strict separation of adjacent rows.
    intro i j t hij ht
    have hx' := hxrow i j t hij ht
    have hy' := hyrow i j t hij ht
    simp only [min_def]
    split <;> split <;> omega
  · -- The higher barrier also clears the lower one.
    intro i t ht
    have hx' := hxbar i t ht
    have hy' := hybar i t ht
    have hb' := hb t ht
    simp only [min_def]
    split <;> omega

/-- Corwin–Hammond, Lemmas 2.6 and 2.7, §6: least admissible bridges
are ordered when their endpoints and barriers are ordered. -/
theorem least_admissible_ordered {n m : ℕ} {S : Set (Fin (m + 2))}
    {b c : Fin (m + 2) → ℤ} {l r L R : Fin n → ℤ} {p : Fin (m + 2) → ℤ}
    {x y : Heights n m} (hx : Admissible S b l r p x)
    (hy : Admissible S c L R p y)
    (hleast : ∀ z, Admissible S b l r p z → ∀ i t, x i t ≤ z i t)
    (hl : ∀ i, l i ≤ L i) (hr : ∀ i, r i ≤ R i)
    (hb : ∀ t ∈ S, b t ≤ c t) : ∀ i t, x i t ≤ y i t := by
  -- Compare the lower least bridge to the admissible pointwise minimum.
  have hm := admissible_min_ordered hx hy hl hr hb
  intro i t
  exact le_trans (hleast _ hm i t) (min_le_right _ _)

/-- Corwin–Hammond, Lemmas 2.6 and 2.7, §6: an accepted change at an
interior site is reversed by the opposite change. -/
theorem update_reverse {n m : ℕ} {S : Set (Fin (m + 2))}
    {b : Fin (m + 2) → ℤ} {l r : Fin n → ℤ} {p : Fin (m + 2) → ℤ}
    {x : Heights n m} (hx : Admissible S b l r p x)
    (i : Fin n) (t : Fin (m + 2)) (d : ℤ)
    (ht : 0 < t.val ∧ t.val < m + 1)
    (ha : Admissible S b l r p (propose x i t d)) :
    update S b l r p (update S b l r p x i t d) i t (-d) = x := by
  classical
  -- The opposite proposal cancels at the selected site and fixes all others.
  have hc : propose (propose x i t d) i t (-d) = x := by
    funext j s
    by_cases h : j = i ∧ s = t
    · simp [propose, h]
    · simp [propose, h]
  -- Both proposals are accepted because their resulting states are admissible.
  simp [update, ht.1, ht.2, ha, hc, hx]

/-- Corwin–Hammond, Lemmas 2.6 and 2.7, §6: lowering an interior peak
is admissible when it lies strictly above a lower admissible bridge and the
next lower row agrees with that bridge at the constrained site. -/
theorem admissible_lower_peak {n m : ℕ} {S : Set (Fin (m + 2))}
    {b : Fin (m + 2) → ℤ} {l r : Fin n → ℤ} {p : Fin (m + 2) → ℤ}
    {x z : Heights n m} (hx : Admissible S b l r p x)
    (hz : Admissible S b l r p z) (i : Fin n) (t : Fin (m + 2))
    (ht : 0 < t.val ∧ t.val < m + 1) (hgt : z i t < x i t)
    (hpeak : ∀ s, (s.val + 1 = t.val ∨ t.val + 1 = s.val) → x i s < x i t)
    (hbelow : ∀ j, j.val = i.val + 1 → t ∈ S → x j t = z j t) :
    Admissible S b l r p (propose x i t (-2)) := by
  classical
  -- Common parity leaves at least two units between the two heights.
  have hgap : z i t ≤ x i t - 2 := by
    have hp := hx.2.2.2.1 i t
    have hq := hz.2.2.2.1 i t
    omega
  have ht0 : t ≠ 0 := by intro h; subst t; simp at ht
  have htlast : t ≠ Fin.last (m + 1) := by intro h; subst t; simp at ht
  -- Verify the endpoints, increments, parity, rows, and barrier.
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; simpa [propose, Ne.symm ht0] using hx.1 j
  · intro j; simpa [propose, Ne.symm htlast] using hx.2.1 j
  · intro j s u hsu
    have hs := hx.2.2.1 j s u hsu
    by_cases hj : j = i
    · subst j
      by_cases hst : s = t
      · subst s
        have hut : u ≠ t := by intro h; subst u; omega
        have hpk := hpeak u (Or.inr hsu.symm)
        simp [propose, hut]
        omega
      · by_cases hut : u = t
        · subst u
          have hpk := hpeak s (Or.inl hsu.symm)
          simp [propose, hst]
          omega
        · simpa [propose, hst, hut] using hs
    · simpa [propose, hj] using hs
  · intro j s
    by_cases h : j = i ∧ s = t
    · rcases h with ⟨rfl, rfl⟩
      simp [propose, hx.2.2.2.1]
    · simpa [propose, h] using hx.2.2.2.1 j s
  · -- The upper row only gets more room; the lower row agrees with z.
    intro j k s hjk hs
    have hrow := hx.2.2.2.2.1 j k s hjk hs
    by_cases hj : j = i ∧ s = t
    · rcases hj with ⟨rfl, rfl⟩
      have hk : k ≠ j := by intro h; subst k; omega
      have hzk := hz.2.2.2.2.1 j k s hjk hs
      have heq := hbelow k hjk hs
      simp [propose, hk]
      omega
    · by_cases hk : k = i ∧ s = t
      · rcases hk with ⟨rfl, rfl⟩
        have hj' : j ≠ k := by intro h; subst j; omega
        simp [propose, hj']
        omega
      · simpa [propose, hj, hk] using hrow
  · -- The lowered peak remains above z and hence above the barrier.
    intro j s hs
    by_cases h : j = i ∧ s = t
    · rcases h with ⟨rfl, rfl⟩
      have hb := hz.2.2.2.2.2 j s hs
      simp [propose]
      omega
    · simpa [propose, h] using hx.2.2.2.2.2 j s hs

/-- Corwin–Hammond, Lemmas 2.6 and 2.7, §6: a row of one bridge strictly
above an ordered bridge has an interior peak at a strict site. -/
theorem exists_peak_above {n m : ℕ} {S : Set (Fin (m + 2))}
    {b : Fin (m + 2) → ℤ} {l r : Fin n → ℤ} {p : Fin (m + 2) → ℤ}
    {x z : Heights n m} (hx : Admissible S b l r p x)
    (hz : Admissible S b l r p z) (i : Fin n)
    (hord : ∀ t, z i t ≤ x i t) (hdiff : ∃ t, z i t < x i t) :
    ∃ t, 0 < t.val ∧ t.val < m + 1 ∧ z i t < x i t ∧
      ∀ s, (s.val + 1 = t.val ∨ t.val + 1 = s.val) → x i s < x i t := by
  classical
  -- Choose a highest strict site; its strict component is bounded by the endpoints.
  let D : Set (Fin (m + 2)) := {t | z i t < x i t}
  obtain ⟨t, ht, hmax⟩ := Set.exists_max_image D (fun t => x i t) (Set.toFinite D) hdiff
  change z i t < x i t at ht
  have ht0 : 0 < t.val := by
    by_contra hn
    have he : t = 0 := by simpa using hn
    subst t
    have hxl := hx.1 i
    have hzl := hz.1 i
    change z i 0 < x i 0 at ht
    omega
  have htlast : t.val < m + 1 := by
    by_contra hn
    have he : t = Fin.last (m + 1) := Fin.ext (by simp; have := t.isLt; omega)
    subst t
    have hxr := hx.2.1 i
    have hzr := hz.2.1 i
    change z i (Fin.last (m + 1)) < x i (Fin.last (m + 1)) at ht
    omega
  refine ⟨t, ht0, htlast, ht, ?_⟩
  -- A strict neighbor is no higher by maximality; a boundary neighbor agrees
  -- with the lower bridge and is no higher by its nearest-neighbor step.
  intro s hs
  have ho := hord s
  by_cases hd : z i s < x i s
  · have hm := hmax s hd
    rcases hs with hs | hs
    · have step := hx.2.2.1 i s t hs.symm
      omega
    · have step := hx.2.2.1 i t s hs.symm
      omega
  · have heq : z i s = x i s := by omega
    have hp := hx.2.2.2.1 i t
    have hq := hz.2.2.2.1 i t
    rcases hs with hs | hs
    · have step := hz.2.2.1 i s t hs.symm
      omega
    · have step := hz.2.2.1 i t s hs.symm
      omega

/-- Corwin–Hammond, Lemmas 2.6 and 2.7, §6: any admissible bridge strictly
above another has an accepted downward corner flip which stays above it. -/
theorem exists_down_flip {n m : ℕ} {S : Set (Fin (m + 2))}
    {b : Fin (m + 2) → ℤ} {l r : Fin n → ℤ} {p : Fin (m + 2) → ℤ}
    {x z : Heights n m} (hx : Admissible S b l r p x)
    (hz : Admissible S b l r p z) (hord : ∀ i t, z i t ≤ x i t)
    (hne : x ≠ z) :
    ∃ i t, 0 < t.val ∧ t.val < m + 1 ∧
      Admissible S b l r p (propose x i t (-2)) ∧
      (∀ j s, z j s ≤ propose x i t (-2) j s) ∧
      propose x i t (-2) i t < x i t := by
  classical
  -- Choose the lowest row with a strict difference.
  have hd : ∃ i t, z i t < x i t := by
    by_contra h
    push Not at h
    apply hne
    funext i t
    exact le_antisymm (h i t) (hord i t)
  let D : Set (Fin n) := {i | ∃ t, z i t < x i t}
  obtain ⟨i, hi, hmax⟩ := Set.exists_max_image D (fun i => i.val) (Set.toFinite D) hd
  change ∃ t, z i t < x i t at hi
  -- A highest strict site in its component is a peak.
  obtain ⟨t, ht0, htlast, hgt, hpeak⟩ := exists_peak_above hx hz i (hord i) hi
  have hbelow : ∀ j, j.val = i.val + 1 → t ∈ S → x j t = z j t := by
    intro j hj _
    have hnot : ¬ ∃ s, z j s < x j s := by
      intro hjs
      have hm := hmax j hjs
      omega
    have hle : x j t ≤ z j t := by
      by_contra hn
      exact hnot ⟨t, lt_of_not_ge hn⟩
    exact le_antisymm hle (hord j t)
  have ha := admissible_lower_peak hx hz i t ⟨ht0, htlast⟩ hgt hpeak hbelow
  -- Parity leaves a gap of at least two at the lowered site.
  have hgap : z i t ≤ x i t - 2 := by
    have hp := hx.2.2.2.1 i t
    have hq := hz.2.2.2.1 i t
    omega
  refine ⟨i, t, ht0, htlast, ha, ?_, ?_⟩
  · intro j s
    by_cases h : j = i ∧ s = t
    · rcases h with ⟨rfl, rfl⟩
      simp [propose]
      omega
    · simpa [propose, h] using hord j s
  · simp [propose]

/-- Corwin–Hammond, Lemmas 2.6 and 2.7, §6: an accepted interior
corner update of size two between admissible configurations. -/
def CornerStep {n m : ℕ} (S : Set (Fin (m + 2)))
    (b : Fin (m + 2) → ℤ) (l r : Fin n → ℤ) (p : Fin (m + 2) → ℤ)
    (x y : Heights n m) : Prop :=
  ∃ i t d, (d = 2 ∨ d = -2) ∧ 0 < t.val ∧ t.val < m + 1 ∧
    Admissible S b l r p x ∧ Admissible S b l r p (propose x i t d) ∧
    y = update S b l r p x i t d

/-- Corwin–Hammond, Lemmas 2.6 and 2.7, §6: an accepted downward
corner update between admissible configurations. -/
def DownStep {n m : ℕ} (S : Set (Fin (m + 2)))
    (b : Fin (m + 2) → ℤ) (l r : Fin n → ℤ) (p : Fin (m + 2) → ℤ)
    (x y : Heights n m) : Prop :=
  ∃ i t, 0 < t.val ∧ t.val < m + 1 ∧ Admissible S b l r p x ∧
    Admissible S b l r p (propose x i t (-2)) ∧ y = update S b l r p x i t (-2)

/-- Corwin–Hammond, Lemmas 2.6 and 2.7, §6: an admissible bridge can
reach any admissible bridge below it by finitely many accepted down flips. -/
theorem reaches_lower {n m : ℕ} {S : Set (Fin (m + 2))}
    {b : Fin (m + 2) → ℤ} {l r : Fin n → ℤ} {p : Fin (m + 2) → ℤ}
    {x z : Heights n m} (hx : Admissible S b l r p x)
    (hz : Admissible S b l r p z) (hord : ∀ i t, z i t ≤ x i t) :
    Relation.ReflTransGen (DownStep S b l r p) x z := by
  classical
  -- Induct on the sum of the nonnegative coordinate differences.
  let weight : Heights n m → ℕ := fun y =>
    ∑ q : Fin n × Fin (m + 2), (y q.1 q.2 - z q.1 q.2).toNat
  have main : ∀ k, ∀ y, weight y = k → Admissible S b l r p y →
      (∀ i t, z i t ≤ y i t) →
      Relation.ReflTransGen (DownStep S b l r p) y z := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro y hw hy hyord
      by_cases heq : y = z
      · subst y
        exact Relation.ReflTransGen.refl
      · -- Lower the peak in the lowest row that differs from z.
        obtain ⟨i, t, ht0, htlast, ha, hbound, hlt⟩ :=
          exists_down_flip hy hz hyord heq
        let v := propose y i t (-2)
        have hvle : ∀ j s, v j s ≤ y j s := by
          intro j s
          by_cases h : j = i ∧ s = t
          · rcases h with ⟨rfl, rfl⟩; simp [v, propose]
          · simp [v, propose, h]
        have hvweight : weight v < weight y := by
          apply Finset.sum_lt_sum
          · intro q _
            apply Int.toNat_le_toNat
            have h := hvle q.1 q.2
            omega
          · refine ⟨(i, t), Finset.mem_univ _, ?_⟩
            change (v i t - z i t).toNat < (y i t - z i t).toNat
            have hnonneg : z i t ≤ v i t := hbound i t
            have hstrict : v i t < y i t := hlt
            apply (Int.toNat_lt_toNat (by omega)).2
            omega
        have hstep : DownStep S b l r p y v := by
          refine ⟨i, t, ht0, htlast, hy, ha, ?_⟩
          simp [v, update, ht0, htlast, ha]
        -- The sum strictly decreases, so the induction continues from v.
        have hrec := ih (weight v) (by omega) v rfl ha hbound
        exact Relation.ReflTransGen.head hstep hrec
  exact main (weight x) x rfl hx hord

/-- Corwin–Hammond, Lemmas 2.6 and 2.7, §6: every accepted corner
flip is an accepted corner flip in the reverse direction. -/
theorem cornerStep_symm {n m : ℕ} {S : Set (Fin (m + 2))}
    {b : Fin (m + 2) → ℤ} {l r : Fin n → ℤ} {p : Fin (m + 2) → ℤ}
    {x y : Heights n m} (h : CornerStep S b l r p x y) :
    CornerStep S b l r p y x := by
  classical
  obtain ⟨i, t, d, hd, ht0, htlast, hx, ha, rfl⟩ := h
  -- Acceptance identifies the updated state with its proposal.
  have hu : update S b l r p x i t d = propose x i t d := by
    simp [update, ht0, htlast, ha]
  rw [hu]
  -- The opposite proposal returns to the admissible starting bridge.
  have hc : propose (propose x i t d) i t (-d) = x := by
    funext j s
    by_cases h : j = i ∧ s = t
    · simp [propose, h]
    · simp [propose, h]
  have hreverse : Admissible S b l r p (propose (propose x i t d) i t (-d)) := by
    rw [hc]
    exact hx
  refine ⟨i, t, -d, ?_, ht0, htlast, ha, hreverse, ?_⟩
  · rcases hd with rfl | rfl <;> simp
  · simp [update, ht0, htlast, hc, hx]

/-- Corwin–Hammond, Lemmas 2.6 and 2.7, §6: any two admissible
configurations are connected by finitely many accepted corner flips. -/
theorem admissible_connected {n m : ℕ} {S : Set (Fin (m + 2))}
    {b : Fin (m + 2) → ℤ} {l r : Fin n → ℤ} {p : Fin (m + 2) → ℤ}
    {x y : Heights n m} (hx : Admissible S b l r p x)
    (hy : Admissible S b l r p y) :
    Relation.ReflTransGen (CornerStep S b l r p) x y := by
  -- Descend both configurations to their common least state.
  obtain ⟨z, hz, hleast⟩ := exists_least_admissible ⟨x, hx⟩
  have hdown : DownStep S b l r p ≤ CornerStep S b l r p := by
    intro u v h
    obtain ⟨i, t, ht0, htlast, hu, ha, hv⟩ := h
    exact ⟨i, t, -2, Or.inr rfl, ht0, htlast, hu, ha, hv⟩
  have hxz := (Relation.ReflTransGen.mono hdown) x z (reaches_lower hx hz (hleast x hx))
  have hyz := (Relation.ReflTransGen.mono hdown) y z (reaches_lower hy hz (hleast y hy))
  -- Reverse the second path and concatenate it with the first.
  have hrev : ∀ {u v}, Relation.ReflTransGen (CornerStep S b l r p) u v →
      Relation.ReflTransGen (CornerStep S b l r p) v u := by
    intro u v hpath
    induction hpath with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.head (cornerStep_symm hstep) ih
  exact hxz.trans (hrev hyz)

end PathLaws.AvoidingWalk
