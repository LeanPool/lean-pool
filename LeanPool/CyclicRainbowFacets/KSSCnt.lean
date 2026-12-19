/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
-- Ported to Lean Pool's module layout, dependency pins, and source standards.
module

public import LeanPool.CyclicRainbowFacets.Defs
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Sort

/-! # Finset prefix counts and Gale parity -/

@[expose] public section

namespace KSS2301

/-! # Prefix counts and a `ℕ`-indexed form of Gale's evenness criterion -/

theorem ifp {c : Prop} [Decidable c] {α : Type} {a b : α} (h : c) : (if c then a else b) = a := by
  simp [h]

theorem ifn {c : Prop} [Decidable c] {α : Type} {a b : α} (h : ¬ c) : (if c then a else b) = b := by
  simp [h]

/-- `cnt F x` is the number of elements of `F` below `x`. -/
def cnt (F : Finset ℕ) : ℕ → ℕ
  | 0 => 0
  | x + 1 => cnt F x + if x ∈ F then 1 else 0

@[simp] theorem cnt_zero (F : Finset ℕ) : cnt F 0 = 0 := rfl

theorem cnt_succ (F : Finset ℕ) (x : ℕ) :
    cnt F (x + 1) = cnt F x + if x ∈ F then 1 else 0 := rfl

theorem cnt_succ_mem {F : Finset ℕ} {x : ℕ} (h : x ∈ F) : cnt F (x + 1) = cnt F x + 1 := by
  rw [cnt_succ, ifp h]

theorem cnt_succ_not {F : Finset ℕ} {x : ℕ} (h : x ∉ F) : cnt F (x + 1) = cnt F x := by
  rw [cnt_succ, ifn h]; rfl

theorem cnt_congr_Ico {F G : Finset ℕ} {a b : ℕ} (hab : a ≤ b)
    (h : ∀ z, a ≤ z → z < b → (z ∈ F ↔ z ∈ G)) : cnt F b + cnt G a = cnt G b + cnt F a := by
  induction b, hab using Nat.le_induction with
  | base => omega
  | succ b hb ih =>
    have h1 := ih (fun z hz hzb => h z hz (by omega))
    have h2 := h b hb (by omega)
    by_cases hF : b ∈ F
    · have hG := h2.mp hF
      rw [cnt_succ_mem hF, cnt_succ_mem hG]; omega
    · have hG : b ∉ G := fun hg => hF (h2.mpr hg)
      rw [cnt_succ_not hF, cnt_succ_not hG]; omega

theorem cnt_congr {F G : Finset ℕ} {b : ℕ} (h : ∀ z, z < b → (z ∈ F ↔ z ∈ G)) :
    cnt F b = cnt G b := by
  have := cnt_congr_Ico (F := F) (G := G) (Nat.zero_le b) (fun z _ hz => h z hz)
  simpa using this

theorem cnt_eq_card_filter (F : Finset ℕ) (x : ℕ) : cnt F x = (F.filter (· < x)).card := by
  induction x with
  | zero => simp
  | succ x ih =>
    by_cases hx : x ∈ F
    · have : F.filter (· < x + 1) = insert x (F.filter (· < x)) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hz, hlt⟩
          by_cases hzx : z = x
          · left; exact hzx
          · right; exact ⟨hz, by omega⟩
        · rintro (rfl | ⟨hz, hlt⟩)
          · exact ⟨hx, by omega⟩
          · exact ⟨hz, by omega⟩
      rw [cnt_succ_mem hx, ih, this, Finset.card_insert_of_notMem (by simp)]
    · have : F.filter (· < x + 1) = F.filter (· < x) := by
        ext z
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hz, hlt⟩
          refine ⟨hz, ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
          · exact h
          · exact absurd (h ▸ hz) hx
        · rintro ⟨hz, hlt⟩
          exact ⟨hz, by omega⟩
      rw [cnt_succ_not hx, ih, this]

theorem cnt_eq_card {F : Finset ℕ} {n : ℕ} (h : ∀ x ∈ F, x < n) : cnt F n = F.card := by
  rw [cnt_eq_card_filter]
  congr 1
  exact Finset.filter_true_of_mem h

theorem cnt_mono (F : Finset ℕ) {a b : ℕ} (hab : a ≤ b) : cnt F a ≤ cnt F b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => rw [cnt_succ]; omega

/-- Gale's evenness criterion for a `D`-subset `F` of `{0, …, n-1}`, phrased via prefix-count
parities: the prefix count has constant parity on the complement of `F`. -/
def Gale (n D : ℕ) (F : Finset ℕ) : Prop :=
  (∀ x ∈ F, x < n) ∧ cnt F n = D ∧
    ∀ x y, x < n → y < n → x ∉ F → y ∉ F → cnt F x % 2 = cnt F y % 2

theorem Gale.lt {n D : ℕ} {F : Finset ℕ} (h : Gale n D F) {x : ℕ} (hx : x ∈ F) : x < n := h.1 x hx

theorem Gale.card {n D : ℕ} {F : Finset ℕ} (h : Gale n D F) : F.card = D := by
  rw [← cnt_eq_card h.1]; exact h.2.1

theorem Gale.par {n D : ℕ} {F : Finset ℕ} (h : Gale n D F) {x y : ℕ} (hx : x < n) (hy : y < n)
    (hxF : x ∉ F) (hyF : y ∉ F) : cnt F x % 2 = cnt F y % 2 := h.2.2 x y hx hy hxF hyF

/-- Rainbow: the colouring is injective on `F`. -/
def Rb (c : ℕ → ℕ) (F : Finset ℕ) : Prop := ∀ x ∈ F, ∀ y ∈ F, c x = c y → x = y

/-- `c` is a `D`-colouring of `{0, …, n-1}` for which `τ` and `σ` are rainbow and are the only
rainbow Gale facets. -/
def Valid (n D : ℕ) (τ σ : Finset ℕ) (c : ℕ → ℕ) : Prop :=
  (∀ x, x < n → c x < D) ∧ Rb c τ ∧ Rb c σ ∧ ∀ F, Gale n D F → Rb c F → F = τ ∨ F = σ

theorem Valid.symm {n D : ℕ} {τ σ : Finset ℕ} {c : ℕ → ℕ} (h : Valid n D τ σ c) :
    Valid n D σ τ c :=
  ⟨h.1, h.2.2.1, h.2.1, fun F hF hR => (h.2.2.2 F hF hR).symm⟩

theorem Rb.congr {c c' : ℕ → ℕ} {F : Finset ℕ} (h : Rb c' F) (hc : ∀ x ∈ F, c x = c' x) :
    Rb c F := by
  intro x hx y hy hxy
  rw [hc x hx, hc y hy] at hxy
  exact h x hx y hy hxy

/-- A rainbow Gale facet uses every colour. -/
theorem all_colors {n D : ℕ} {F : Finset ℕ} {c : ℕ → ℕ} (hF : Gale n D F)
    (hc : ∀ x, x < n → c x < D) (hR : Rb c F) (k : ℕ) (hk : k < D) : ∃ x ∈ F, c x = k := by
  classical
  have hsub : F.image c ⊆ Finset.range D := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact Finset.mem_range.mpr (hc x (hF.lt hx))
  have hcard : (F.image c).card = D := by
    rw [Finset.card_image_of_injOn, hF.card]
    intro x hx y hy hxy
    exact hR x hx y hy hxy
  have heq : F.image c = Finset.range D :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_range])
  have : k ∈ F.image c := by rw [heq]; exact Finset.mem_range.mpr hk
  rw [Finset.mem_image] at this
  exact this

/-- No isolated interior element. -/
theorem Gale.nosing {n D : ℕ} {F : Finset ℕ} (h : Gale n D F) {x : ℕ} (hx : x + 2 < n)
    (h0 : x ∉ F) (h2 : x + 2 ∉ F) : x + 1 ∉ F := by
  intro h1
  have := h.par (by omega) hx h0 h2
  rw [cnt_succ_mem h1, cnt_succ_not h0] at this
  omega

/-- Truncation of a Gale facet. -/
theorem Gale.trunc {n D : ℕ} {F : Finset ℕ} (h : Gale n D F) {N : ℕ} (hN : N ≤ n) :
    Gale N (cnt F N) (F.filter (· < N)) := by
  have hc : ∀ x, x ≤ N → cnt (F.filter (· < N)) x = cnt F x := by
    intro x hx
    apply cnt_congr
    intro z hz
    simp only [Finset.mem_filter]
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, by omega⟩
  refine ⟨?_, hc N le_rfl, ?_⟩
  · intro x hx
    exact (Finset.mem_filter.mp hx).2
  · intro x y hx hy hxF hyF
    rw [hc x hx.le, hc y hy.le]
    apply h.par (by omega) (by omega)
    · exact fun hm => hxF (Finset.mem_filter.mpr ⟨hm, hx⟩)
    · exact fun hm => hyF (Finset.mem_filter.mpr ⟨hm, hy⟩)

/-! ## Deleting and inserting a position -/

/-- The order embedding of `ℕ` skipping `g`. -/
def up (g x : ℕ) : ℕ := if x < g then x else x + 1

theorem up_of_lt {g x : ℕ} (h : x < g) : up g x = x := ifp h

theorem up_of_ge {g x : ℕ} (h : g ≤ x) : up g x = x + 1 := ifn (by omega)

theorem up_inj (g : ℕ) : Function.Injective (up g) := by
  intro a b h
  unfold up at h
  split_ifs at h <;> omega

theorem up_ne (g x : ℕ) : up g x ≠ g := by
  unfold up; split_ifs <;> omega

theorem exists_up {g y : ℕ} (h : y ≠ g) : ∃ x, up g x = y := by
  rcases Nat.lt_or_ge y g with h1 | h1
  · exact ⟨y, up_of_lt h1⟩
  · exact ⟨y - 1, by rw [up_of_ge (by omega)]; omega⟩

/-- Delete position `g`. -/
noncomputable def del (g : ℕ) (F : Finset ℕ) : Finset ℕ := F.preimage (up g) (up_inj g).injOn

@[simp] theorem mem_del {g x : ℕ} {F : Finset ℕ} : x ∈ del g F ↔ up g x ∈ F := by
  simp [del]

/-- Insert an empty position at `g`. -/
def ins (g : ℕ) (F : Finset ℕ) : Finset ℕ := F.map ⟨up g, up_inj g⟩

theorem mem_ins {g y : ℕ} {F : Finset ℕ} : y ∈ ins g F ↔ ∃ x ∈ F, up g x = y := by
  simp [ins]

@[simp] theorem up_mem_ins {g x : ℕ} {F : Finset ℕ} : up g x ∈ ins g F ↔ x ∈ F := by
  rw [mem_ins]
  constructor
  · rintro ⟨x', hx', h⟩
    rwa [← up_inj g h]
  · exact fun h => ⟨x, h, rfl⟩

@[simp] theorem not_mem_ins (g : ℕ) (F : Finset ℕ) : g ∉ ins g F := by
  rw [mem_ins]
  rintro ⟨x, _, h⟩
  exact up_ne g x h

@[simp] theorem del_ins (g : ℕ) (F : Finset ℕ) : del g (ins g F) = F := by
  ext x; simp

theorem ins_del {g : ℕ} {F : Finset ℕ} (h : g ∉ F) : ins g (del g F) = F := by
  ext y
  by_cases hy : y = g
  · subst hy; simp [h]
  · obtain ⟨x, rfl⟩ := exists_up hy
    simp

theorem ins_inj (g : ℕ) {F G : Finset ℕ} (h : ins g F = ins g G) : F = G := by
  rw [← del_ins g F, h, del_ins]

theorem del_inj {g : ℕ} {F G : Finset ℕ} (hF : g ∉ F) (hG : g ∉ G) (h : del g F = del g G) :
    F = G := by
  rw [← ins_del hF, h, ins_del hG]

theorem ins_card (g : ℕ) (F : Finset ℕ) : (ins g F).card = F.card := by
  simp [ins]

theorem cnt_del (g : ℕ) (F : Finset ℕ) (x : ℕ) :
    cnt F (up g x) = cnt (del g F) x + if g ∈ F ∧ g ≤ x then 1 else 0 := by
  induction x with
  | zero =>
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · rw [up_of_ge le_rfl, cnt_succ]
      by_cases h : 0 ∈ F <;> simp [h]
    · rw [up_of_lt hg, ifn (by omega)]; rfl
  | succ x ih =>
    have hs : cnt (del g F) (x + 1) = cnt (del g F) x + if up g x ∈ F then 1 else 0 := by
      rw [cnt_succ]; simp only [mem_del]
    rw [hs]
    rcases Nat.lt_trichotomy (x + 1) g with h | h | h
    · have e1 : up g (x + 1) = x + 1 := up_of_lt h
      have e2 : up g x = x := up_of_lt (by omega)
      have i1 : (if g ∈ F ∧ g ≤ x then 1 else 0) = 0 :=
        ifn (fun h' => by have := h'.2; omega)
      have i2 : (if g ∈ F ∧ g ≤ x + 1 then 1 else 0) = 0 :=
        ifn (fun h' => by have := h'.2; omega)
      rw [e2, i1] at ih
      rw [e1, e2, i2, cnt_succ]; omega
    · subst h
      have e1 : up (x + 1) (x + 1) = x + 2 := up_of_ge le_rfl
      have e2 : up (x + 1) x = x := up_of_lt (by omega)
      have i1 : (if x + 1 ∈ F ∧ x + 1 ≤ x then 1 else 0) = 0 :=
        ifn (fun h' => by have := h'.2; omega)
      rw [e2, i1] at ih
      rw [e1, e2, cnt_succ, cnt_succ]
      by_cases hg : x + 1 ∈ F
      · have i2 : (if x + 1 ∈ F ∧ x + 1 ≤ x + 1 then 1 else 0) = 1 := ifp ⟨hg, le_rfl⟩
        have i3 : (if x + 1 ∈ F then 1 else 0) = 1 := ifp hg
        rw [i2, i3]; omega
      · have i2 : (if x + 1 ∈ F ∧ x + 1 ≤ x + 1 then 1 else 0) = 0 := ifn (fun h' => hg h'.1)
        have i3 : (if x + 1 ∈ F then 1 else 0) = 0 := ifn hg
        rw [i2, i3]; omega
    · have e1 : up g (x + 1) = x + 2 := up_of_ge (by omega)
      have e2 : up g x = x + 1 := up_of_ge (by omega)
      have i : (if g ∈ F ∧ g ≤ x + 1 then 1 else 0) = (if g ∈ F ∧ g ≤ x then 1 else 0) :=
        if_congr ⟨fun h' => ⟨h'.1, by omega⟩, fun h' => ⟨h'.1, by omega⟩⟩ rfl rfl
      rw [e2] at ih
      rw [e1, e2, cnt_succ, i]; omega

theorem cnt_ins (g : ℕ) (F : Finset ℕ) (x : ℕ) : cnt (ins g F) (up g x) = cnt F x := by
  have := cnt_del g (ins g F) x
  rw [del_ins, ifn (fun h => not_mem_ins g F h.1)] at this
  simpa using this

theorem cnt_ins_self (g : ℕ) (F : Finset ℕ) : cnt (ins g F) g = cnt F g := by
  apply cnt_congr
  intro z hz
  rw [← up_of_lt hz, up_mem_ins, up_of_lt hz]

/-- Deleting an unused position preserves Gale's criterion. -/
theorem gale_del {n D g : ℕ} {F : Finset ℕ} (h : Gale (n + 1) D F) (hg : g ∉ F) (hgn : g ≤ n) :
    Gale n D (del g F) := by
  have hc : ∀ x, cnt (del g F) x = cnt F (up g x) := by
    intro x
    have := cnt_del g F x
    rw [ifn (fun h => hg h.1)] at this
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [mem_del] at hx
    have := h.lt hx
    unfold up at this
    split_ifs at this <;> omega
  · rw [hc, up_of_ge hgn]; exact h.2.1
  · intro x y hx hy hxF hyF
    rw [mem_del] at hxF hyF
    rw [hc, hc]
    apply h.par _ _ hxF hyF
    · unfold up; split_ifs <;> omega
    · unfold up; split_ifs <;> omega

/-- Inserting an empty position whose prefix parity agrees with the complement preserves Gale's
criterion. -/
theorem gale_ins {n D g : ℕ} {F : Finset ℕ} (h1 : ∀ x ∈ F, x < n) (h2 : cnt F n = D)
    (hgn : g ≤ n) (hg : ∀ z, z < n → z ∉ F → cnt F z % 2 = cnt F g % 2) :
    Gale (n + 1) D (ins g F) := by
  have key : ∀ y, y < n + 1 → y ∉ ins g F → cnt (ins g F) y % 2 = cnt F g % 2 := by
    intro y hy hyF
    by_cases hyg : y = g
    · subst hyg; rw [cnt_ins_self]
    · obtain ⟨x, rfl⟩ := exists_up hyg
      rw [up_mem_ins] at hyF
      rw [cnt_ins]
      apply hg x _ hyF
      unfold up at hy
      split_ifs at hy <;> omega
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    rw [mem_ins] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have := h1 x hx
    unfold up; split_ifs <;> omega
  · have := cnt_ins g F n
    rw [up_of_ge hgn] at this
    rw [this, h2]
  · intro x y hx hy hxF hyF
    rw [key x hx hxF, key y hy hyF]

/-- Peeling a member at the first or the last position. -/
theorem gale_del_mem {n D g : ℕ} {F : Finset ℕ} (h : Gale (n + 1) (D + 1) F) (hg : g ∈ F)
    (hg' : g = 0 ∨ g = n) : Gale n D (del g F) := by
  have hgn : g ≤ n := by have := h.lt hg; omega
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [mem_del] at hx
    have := h.lt hx
    unfold up at this
    split_ifs at this <;> omega
  · have := cnt_del g F n
    rw [up_of_ge hgn, ifp ⟨hg, hgn⟩, h.2.1] at this
    omega
  · intro x y hx hy hxF hyF
    rw [mem_del] at hxF hyF
    have hx' : up g x < n + 1 := by unfold up; split_ifs <;> omega
    have hy' : up g y < n + 1 := by unfold up; split_ifs <;> omega
    have hp := h.par hx' hy' hxF hyF
    have e1 := cnt_del g F x
    have e2 := cnt_del g F y
    rcases hg' with rfl | rfl
    · rw [ifp ⟨hg, by omega⟩] at e1 e2
      omega
    · rw [ifn (by omega)] at e1 e2
      omega

/-- Peeling two adjacent members. -/
theorem gale_del_two {n D v : ℕ} {F : Finset ℕ} (h : Gale (n + 2) (D + 2) F) (hv : v ∈ F)
    (hv' : v + 1 ∈ F) : Gale n D (del v (del v F)) := by
  have hvn : v ≤ n := by have := h.lt hv'; omega
  have hm : v ∈ del v F := by rw [mem_del, up_of_ge le_rfl]; exact hv'
  have hc : ∀ x, cnt F (up v (up v x)) = cnt (del v (del v F)) x
      + if v ≤ x then 2 else 0 := by
    intro x
    have e1 := cnt_del v F (up v x)
    have e2 := cnt_del v (del v F) x
    by_cases hx : v ≤ x
    · rw [ifp ⟨hv, by rw [up_of_ge hx]; omega⟩] at e1
      rw [ifp ⟨hm, hx⟩] at e2
      rw [ifp hx]; omega
    · rw [ifn (by rw [up_of_lt (by omega)]; omega)] at e1
      rw [ifn (fun h => hx h.2)] at e2
      rw [ifn hx]; omega
  have hup : ∀ x, x < n → up v (up v x) < n + 2 := by
    intro x hx; unfold up; split_ifs <;> omega
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [mem_del, mem_del] at hx
    have := h.lt hx
    unfold up at this
    split_ifs at this <;> omega
  · have := hc n
    rw [up_of_ge hvn, up_of_ge (by omega), ifp hvn, h.2.1] at this
    omega
  · intro x y hx hy hxF hyF
    rw [mem_del, mem_del] at hxF hyF
    have hp := h.par (hup x hx) (hup y hy) hxF hyF
    have e1 := hc x
    have e2 := hc y
    split_ifs at e1 e2 <;> omega

/-! ## Bridge from the `Fin n` formulation -/

theorem gale_of_isGaleFacet {n D : ℕ} (F : Finset (Fin n)) (h : IsGaleFacet D F) :
    Gale n D (F.map Fin.valEmbedding) := by
  obtain ⟨hcard, hev⟩ := h
  have hlt : ∀ x ∈ F.map Fin.valEmbedding, x < n := by
    intro x hx
    rw [Finset.mem_map] at hx
    obtain ⟨a, _, rfl⟩ := hx
    exact a.isLt
  have hmem : ∀ (x : ℕ) (hx : x < n), x ∈ F.map Fin.valEmbedding ↔ (⟨x, hx⟩ : Fin n) ∈ F := by
    intro x hx
    rw [Finset.mem_map]
    constructor
    · rintro ⟨a, ha, hax⟩
      have : a = ⟨x, hx⟩ := Fin.ext hax
      rwa [← this]
    · exact fun h => ⟨⟨x, hx⟩, h, rfl⟩
  have key : ∀ x y, x < y → ∀ hy : y < n, x ∉ F.map Fin.valEmbedding →
      y ∉ F.map Fin.valEmbedding →
      cnt (F.map Fin.valEmbedding) x % 2 = cnt (F.map Fin.valEmbedding) y % 2 := by
    intro x y hxy hy hxF hyF
    have hx : x < n := by omega
    have hE := hev ⟨x, hx⟩ ⟨y, hy⟩ ((hmem x hx).not.mp hxF) ((hmem y hy).not.mp hyF)
      (by simpa using hxy)
    have h1 : cnt (F.map Fin.valEmbedding) (x + 1) = cnt (F.map Fin.valEmbedding) x :=
      cnt_succ_not hxF
    have h2 : cnt (F.map Fin.valEmbedding) y = cnt (F.map Fin.valEmbedding) (x + 1)
        + (F.filter (fun z : Fin n => (⟨x, hx⟩ : Fin n) < z ∧ z < ⟨y, hy⟩)).card := by
      rw [cnt_eq_card_filter, cnt_eq_card_filter]
      have hB : (F.filter (fun z : Fin n => (⟨x, hx⟩ : Fin n) < z ∧ z < ⟨y, hy⟩)).card
          = ((F.map Fin.valEmbedding).filter (fun z => x < z ∧ z < y)).card := by
        rw [← Finset.card_map Fin.valEmbedding]
        congr 1
        ext z
        simp only [Finset.mem_map, Finset.mem_filter, Fin.valEmbedding_apply]
        constructor
        · rintro ⟨a, ⟨ha, h1, h2⟩, rfl⟩
          exact ⟨⟨a, ha, rfl⟩, h1, h2⟩
        · rintro ⟨⟨a, ha, rfl⟩, h1, h2⟩
          exact ⟨a, ⟨ha, h1, h2⟩, rfl⟩
      rw [hB, ← Finset.card_union_of_disjoint]
      · congr 1
        ext z
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hz, hlt⟩
          by_cases hzx : z < x + 1
          · left; exact ⟨hz, hzx⟩
          · right; exact ⟨hz, by omega, hlt⟩
        · rintro (⟨hz, hlt⟩ | ⟨hz, _, hlt⟩)
          · exact ⟨hz, by omega⟩
          · exact ⟨hz, hlt⟩
      · rw [Finset.disjoint_left]
        intro z hz1 hz2
        rw [Finset.mem_filter] at hz1 hz2
        omega
    rw [h2, h1]
    obtain ⟨r, hr⟩ := hE
    omega
  refine ⟨hlt, ?_, ?_⟩
  · rw [cnt_eq_card hlt, Finset.card_map, hcard]
  · intro x y hx hy hxF hyF
    rcases Nat.lt_trichotomy x y with h | h | h
    · exact key x y h hy hxF hyF
    · rw [h]
    · exact (key y x h hx hyF hxF).symm

end KSS2301

end
