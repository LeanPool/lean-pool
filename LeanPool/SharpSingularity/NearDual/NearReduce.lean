/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.NearDual.CRT
public import LeanPool.SharpSingularity.NearDual.LinAlg
public import LeanPool.SharpSingularity.TypeSum.Occupancy

/-!
# Reduction of near-dual sums to per-support quantities

A near-constant word `y` at distance at most `T < n/2` from the constants decomposes uniquely
as `y = c 1 + z` with `|supp z| ≤ T`. For a degree-three adjacency `A`, a set `S` with
`3|S| < n` leaves an untouched row, on which `A z` vanishes for `supp z ⊆ S` while
`A (c 1) = 3c`. This kills nonzero modes (via a Fourier decay hypothesis) and reduces the
near-dual sums of estimates (5) and (6) to sums over supports `S` of the quantities `W1`, `W2`.
Short supports are bounded through singleton rows: a kernel word supported in `S` vanishes
at every column hit by a singleton row of `S`.
-/

@[expose] public section


namespace SharpSingularity

open Finset Matrix

variable {n : ℕ}

/-- The support of a word. -/
def wsupp {m : ℕ} (z : Fin n → ZMod m) : Finset (Fin n) := univ.filter fun i => z i ≠ 0

theorem mem_wsupp {m : ℕ} {z : Fin n → ZMod m} {i : Fin n} : i ∈ wsupp z ↔ z i ≠ 0 := by
  simp [wsupp]

theorem wsupp_eq_empty {m : ℕ} {z : Fin n → ZMod m} : wsupp z = ∅ ↔ z = 0 := by
  constructor
  · intro h; funext i; by_contra hi
    have := mem_wsupp.mpr hi; rw [h] at this; simp at this
  · rintro rfl; ext i; simp [wsupp]

theorem zero_of_not_mem_wsupp {m : ℕ} {z : Fin n → ZMod m} {S : Finset (Fin n)}
    (hz : wsupp z ⊆ S) {j : Fin n} (hj : j ∉ S) : z j = 0 := by
  by_contra h; exact hj (hz (mem_wsupp.mpr h))

/-! ### Unique decomposition of near-constant words -/

theorem nearConst_iff {m : ℕ} (T : ℕ) (y : Fin n → ZMod m) :
    NearConst T y ↔ ∃ c, (univ.filter fun i => y i ≠ c).card ≤ T := by
  unfold NearConst
  exact exists_congr fun c => by rw [ncard_eq_card_filter]

theorem center_unique {m : ℕ} {T : ℕ} (h2T : 2 * T < n) {c c' : ZMod m}
    {z z' : Fin n → ZMod m} (hz : (wsupp z).card ≤ T) (hz' : (wsupp z').card ≤ T)
    (h : ∀ i, c + z i = c' + z' i) : c = c' := by
  by_contra hne
  have hsub : (univ : Finset (Fin n)) ⊆ wsupp z ∪ wsupp z' := by
    intro i _
    simp only [mem_union, mem_wsupp]
    by_contra h'
    push Not at h'
    have := h i
    rw [h'.1, h'.2, add_zero, add_zero] at this
    exact hne this
  have h1 := card_le_card hsub
  have h2 := card_union_le (wsupp z) (wsupp z')
  rw [card_univ, Fintype.card_fin] at h1
  omega

open Classical in
/-- **Unique decomposition** `y = c 1 + z`, `|supp z| ≤ T`, of near-constant words. -/
theorem sum_nearConst {m : ℕ} [NeZero m] {M : Type*} [AddCommMonoid M] (T : ℕ)
    (h2T : 2 * T < n) (F : (Fin n → ZMod m) → M) :
    ∑ y ∈ univ.filter (fun y : Fin n → ZMod m => NearConst T y), F y =
      ∑ c : ZMod m, ∑ z ∈ univ.filter (fun z : Fin n → ZMod m => (wsupp z).card ≤ T),
        F (fun i => c + z i) := by
  rw [show (∑ c : ZMod m, ∑ z ∈ univ.filter (fun z : Fin n → ZMod m => (wsupp z).card ≤ T),
      F (fun i => c + z i)) = ∑ x ∈ (univ : Finset (ZMod m)) ×ˢ
        univ.filter (fun z : Fin n → ZMod m => (wsupp z).card ≤ T), F (fun i => x.1 + x.2 i)
      from (sum_product' _ _ _).symm]
  symm
  refine sum_nbij (fun x => fun i => x.1 + x.2 i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    simp only [mem_product, mem_univ, true_and, mem_filter] at hx ⊢
    rw [nearConst_iff]
    refine ⟨x.1, le_trans (le_of_eq ?_) hx⟩
    congr 1; ext i; simp [mem_wsupp]
  · intro x hx x' hx' h
    simp only [mem_coe, mem_product, mem_filter, mem_univ, true_and] at hx hx'
    have h' : ∀ i, x.1 + x.2 i = x'.1 + x'.2 i := fun i => congrFun h i
    have hc := center_unique h2T hx hx' h'
    refine Prod.ext hc (funext fun i => ?_)
    have := h' i; rw [hc] at this; exact add_left_cancel this
  · intro y hy
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hy
    rw [nearConst_iff] at hy
    obtain ⟨c, hc⟩ := hy
    refine ⟨(c, fun i => y i - c), ?_, ?_⟩
    · simp only [mem_coe, mem_product, mem_filter, mem_univ, true_and]
      refine le_trans (le_of_eq ?_) hc
      congr 1; ext i; simp [mem_wsupp, sub_eq_zero]
    · funext i; simp

/-! ### Untouched rows -/

variable {A : Matrix (Fin n) (Fin n) ℤ}

/-- The rows touching `S`. -/
def touch (A : Matrix (Fin n) (Fin n) ℤ) (S : Finset (Fin n)) : Finset (Fin n) :=
  S.biUnion fun j => univ.filter fun i => A i j ≠ 0

theorem not_mem_touch {S : Finset (Fin n)} {i : Fin n} :
    i ∉ touch A S ↔ ∀ j ∈ S, A i j = 0 := by
  simp [touch]

theorem card_touch_le (hA : IsDeg3 A) (S : Finset (Fin n)) :
    (touch A S).card ≤ 3 * S.card := by
  refine card_biUnion_le.trans ?_
  calc ∑ j ∈ S, (univ.filter fun i => A i j ≠ 0).card ≤ ∑ _j ∈ S, 3 := by
        refine sum_le_sum fun j _ => ?_
        have h := hA.card_row_support j
        have : (univ.filter fun i => A i j ≠ 0) = univ.filter fun i => A j i ≠ 0 := by
          ext i; simp [hA.2.1 i j]
        rw [this]; exact h
    _ = 3 * S.card := by rw [sum_const, smul_eq_mul, mul_comm]

theorem mulVec_eq_zero_of_not_touch {ℓ : ℕ} {S : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ touch A S) {z : Fin n → ZMod ℓ} (hz : wsupp z ⊆ S) :
    (A.map (Int.cast : ℤ → ZMod ℓ) *ᵥ z) i = 0 := by
  rw [not_mem_touch] at hi
  simp only [mulVec, dotProduct, Matrix.map_apply]
  refine sum_eq_zero fun j _ => ?_
  by_cases hj : j ∈ S
  · rw [hi j hj]; simp
  · rw [zero_of_not_mem_wsupp hz hj, mul_zero]

theorem exists_not_touch (hA : IsDeg3 A) {S : Finset (Fin n)} (hS : 3 * S.card < n) :
    ∃ i, i ∉ touch A S := by
  by_contra h
  push Not at h
  have h1 := card_le_card (fun i _ => h i : (univ : Finset (Fin n)) ⊆ touch A S)
  rw [card_univ, Fintype.card_fin] at h1
  have := card_touch_le hA S
  omega

/-- **An untouched row.** -/
theorem exists_untouched_row (hA : IsDeg3 A) {S : Finset (Fin n)} (hS : S.card * 3 < n) :
    ∃ i, ∀ j ∈ S, A i j = 0 := by
  obtain ⟨i, hi⟩ := exists_not_touch hA (by omega : 3 * S.card < n)
  exact ⟨i, not_mem_touch.mp hi⟩

theorem mulVec_const (hA : IsDeg3 A) (ℓ : ℕ) (c : ZMod ℓ) :
    A.map (Int.cast : ℤ → ZMod ℓ) *ᵥ (fun _ => c) = fun _ => 3 * c := by
  funext i
  simp only [mulVec, dotProduct, Matrix.map_apply]
  rw [← sum_mul]
  have : ∑ j, ((A i j : ℤ) : ZMod ℓ) = ((∑ j, A i j : ℤ) : ZMod ℓ) := by push_cast; rfl
  rw [this, hA.2.2 i]
  norm_num

theorem card_wsupp_ge (hA : IsDeg3 A) {m : ℕ} {S : Finset (Fin n)} {v : Fin n → ZMod m}
    (hv : ∀ i, i ∉ touch A S → v i ≠ 0) : n - 3 * S.card ≤ (wsupp v).card := by
  have h1 : univ \ touch A S ⊆ wsupp v := fun i hi => mem_wsupp.mpr (hv i (mem_sdiff.mp hi).2)
  have h2 := card_le_card h1
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at h2
  have := card_touch_le hA S
  omega

theorem three_ne_zero_zmod {ℓ : ℕ} (hℓ : 3 < ℓ) : (3 : ZMod ℓ) ≠ 0 := by
  intro h
  have h' : ((3 : ℕ) : ZMod ℓ) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  omega

/-! ### Singleton rows -/

theorem singleton_row (hA : IsDeg3 A) {S : Finset (Fin n)} {i : Fin n}
    (hi : rowCnt A S i = 1) : ∃ j ∈ S, A i j = 1 ∧ ∀ j' ∈ S, j' ≠ j → A i j' = 0 := by
  unfold rowCnt at hi
  obtain ⟨j, hj, hne⟩ : ∃ j ∈ S, A i j ≠ 0 := by
    by_contra h
    push Not at h
    rw [sum_eq_zero h] at hi
    omega
  have hle : A i j ≤ 1 := hi ▸ single_le_sum (fun j _ => hA.1 i j) hj
  have h1 : A i j = 1 := by have := hA.1 i j; omega
  refine ⟨j, hj, h1, fun j' hj' hne' => ?_⟩
  have hsplit := add_sum_erase S (fun j => A i j) hj
  rw [hi, h1] at hsplit
  have h0 : ∑ x ∈ S.erase j, A i x = 0 := by omega
  exact (sum_eq_zero_iff_of_nonneg (fun x _ => hA.1 i x)).mp h0 j' (mem_erase.mpr ⟨hne', hj'⟩)

theorem mulVec_singleton_row {ℓ : ℕ} {S : Finset (Fin n)} {i j : Fin n}
    (h1 : A i j = 1) (h0 : ∀ j' ∈ S, j' ≠ j → A i j' = 0) {z : Fin n → ZMod ℓ}
    (hz : wsupp z ⊆ S) : (A.map (Int.cast : ℤ → ZMod ℓ) *ᵥ z) i = z j := by
  simp only [mulVec, dotProduct, Matrix.map_apply]
  rw [sum_eq_single j]
  · rw [h1]; simp
  · intro j' _ hne
    by_cases hj' : j' ∈ S
    · rw [h0 j' hj' hne]; simp
    · rw [zero_of_not_mem_wsupp hz hj', mul_zero]
  · intro h; exact absurd (mem_univ j) h

/-- A word supported in `S` whose syndrome vanishes on a singleton row of `S` vanishes at the
column of that row. -/
theorem eq_zero_at_singleton (hA : IsDeg3 A) {ℓ : ℕ} {S : Finset (Fin n)} {i : Fin n}
    (hi : rowCnt A S i = 1) {z : Fin n → ZMod ℓ} (hz : wsupp z ⊆ S)
    (hzi : (A.map (Int.cast : ℤ → ZMod ℓ) *ᵥ z) i = 0) :
    ∃ j ∈ S, z j = 0 ∧ ∀ z' : Fin n → ZMod ℓ, wsupp z' ⊆ S →
      (A.map (Int.cast : ℤ → ZMod ℓ) *ᵥ z') i = z' j := by
  obtain ⟨j, hj, h1, h0⟩ := singleton_row hA hi
  refine ⟨j, hj, ?_, fun z' hz' => mulVec_singleton_row h1 h0 hz'⟩
  rw [← mulVec_singleton_row h1 h0 hz, hzi]

/-- **Kernel words vanish at singleton-hit columns.** -/
theorem wsupp_subset_zSet (hA : IsDeg3 A) {ℓ : ℕ} {S : Finset (Fin n)}
    {z : Fin n → ZMod ℓ} (hz : wsupp z ⊆ S) (hker : A.map (Int.cast : ℤ → ZMod ℓ) *ᵥ z = 0) :
    wsupp z ⊆ zSet A S := by
  intro j hj
  have hjS := hz hj
  simp only [zSet, mem_filter]
  refine ⟨hjS, ?_⟩
  by_contra hne
  obtain ⟨i, hi⟩ : ∃ i, SingAt A S i j := by
    have : 0 < hCnt A S j := Nat.pos_of_ne_zero hne
    unfold hCnt at this
    obtain ⟨i, hi⟩ := card_pos.mp this
    exact ⟨i, (mem_filter.mp hi).2⟩
  obtain ⟨_, hrow, hij⟩ := hi
  obtain ⟨j', _, _, h0⟩ := singleton_row hA hrow
  have hjj : j = j' := by
    by_contra h
    have := h0 j hjS h
    omega
  subst hjj
  have h := mulVec_singleton_row hij h0 hz
  rw [hker, Pi.zero_apply] at h
  exact (mem_wsupp.mp hj) h.symm

theorem card_ker_subset_eq_kerOn (S : Finset (Fin n)) (ℓ : ℕ) [NeZero ℓ] :
    (univ.filter fun z : Fin n → ZMod ℓ =>
      wsupp z ⊆ S ∧ A.map (Int.cast : ℤ → ZMod ℓ) *ᵥ z = 0).card = kerOn A S ℓ := by
  unfold kerOn
  apply congrArg Finset.card
  ext z
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hs, hk⟩
    exact ⟨fun i hi => zero_of_not_mem_wsupp hs hi, hk⟩
  · rintro ⟨hs, hk⟩
    refine ⟨fun i hi => ?_, hk⟩
    by_contra h
    exact (mem_wsupp.mp hi) (hs i h)

/-- `#{z : supp z ⊆ S, A z = 0} = |ker_ℓ B_Z|`. -/
theorem card_ker_subset_eq (hA : IsDeg3 A) (S : Finset (Fin n)) (ℓ : ℕ) [NeZero ℓ] :
    (univ.filter fun z : Fin n → ZMod ℓ =>
      wsupp z ⊆ S ∧ A.map (Int.cast : ℤ → ZMod ℓ) *ᵥ z = 0).card = kerOn A (zSet A S) ℓ := by
  unfold kerOn
  apply congrArg Finset.card
  ext z
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hs, hk⟩
    refine ⟨fun i hi => ?_, hk⟩
    by_contra h
    exact hi (wsupp_subset_zSet hA hs hk (mem_wsupp.mpr h))
  · rintro ⟨hs, hk⟩
    refine ⟨fun i hi => ?_, hk⟩
    by_contra h
    exact (mem_wsupp.mp hi) (hs i fun h' => h (mem_filter.mp h').1)

/-- Words with support exactly `S` number at most `m^{|S|}`. -/
theorem card_wsupp_eq_le {m : ℕ} [NeZero m] (S : Finset (Fin n)) :
    (univ.filter fun z : Fin n → ZMod m => wsupp z = S).card ≤ m ^ S.card := by
  have hsub : (univ.filter fun z : Fin n → ZMod m => wsupp z = S) ⊆
      univ.filter fun z : Fin n → ZMod m => ∀ i ∈ univ \ S, z i = (0 : Fin n → ZMod m) i := by
    intro z hz
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, Pi.zero_apply] at hz ⊢
    intro i hi
    exact zero_of_not_mem_wsupp hz.le hi
  refine (card_le_card hsub).trans (le_of_eq ?_)
  rw [card_agree_on, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  have : S.card ≤ n := by simpa using card_le_card (subset_univ S)
  congr 1; omega

theorem card_wsupp_subset_le {m : ℕ} [NeZero m] (S : Finset (Fin n)) :
    (univ.filter fun z : Fin n → ZMod m => wsupp z ⊆ S).card ≤ m ^ S.card := by
  have hsub : (univ.filter fun z : Fin n → ZMod m => wsupp z ⊆ S) ⊆
      univ.filter fun z : Fin n → ZMod m => ∀ i ∈ univ \ S, z i = (0 : Fin n → ZMod m) i := by
    intro z hz
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, Pi.zero_apply] at hz ⊢
    intro i hi
    exact zero_of_not_mem_wsupp hz hi
  refine (card_le_card hsub).trans (le_of_eq ?_)
  rw [card_agree_on, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  have : S.card ≤ n := by simpa using card_le_card (subset_univ S)
  congr 1; omega

/-! ### Splitting by support -/

open Classical in
theorem sum_card_le_split {m : ℕ} [NeZero m] {M : Type*} [AddCommMonoid M] (T : ℕ)
    (Φ : (Fin n → ZMod m) → M) :
    ∑ z ∈ univ.filter (fun z : Fin n → ZMod m => (wsupp z).card ≤ T), Φ z =
      Φ 0 + ∑ S ∈ univ.filter (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card ≤ T),
        ∑ z ∈ univ.filter (fun z : Fin n → ZMod m => wsupp z = S), Φ z := by
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun z : Fin n → ZMod m => (wsupp z).card ≤ T)
    (t := univ.filter fun S : Finset (Fin n) => S.card ≤ T) (g := wsupp)
    (fun z hz => by simpa using hz) Φ]
  rw [← add_sum_erase _ _ (show (∅ : Finset (Fin n)) ∈
    univ.filter (fun S : Finset (Fin n) => S.card ≤ T) by simp)]
  congr 1
  · rw [show ((univ.filter fun z : Fin n → ZMod m => (wsupp z).card ≤ T).filter
        fun z => wsupp z = ∅) = {0} from ?_, sum_singleton]
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_singleton, wsupp_eq_empty]
    constructor
    · exact fun h => h.2
    · rintro rfl
      refine ⟨?_, rfl⟩
      simp [wsupp_eq_empty.mpr rfl]
  · have hE : (univ.filter fun S : Finset (Fin n) => S.card ≤ T).erase ∅ =
        univ.filter fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card ≤ T := by
      ext S
      simp only [mem_erase, mem_filter, mem_univ, true_and, Nat.one_le_iff_ne_zero, ne_eq,
        card_eq_zero]
    rw [hE]
    refine sum_congr rfl fun S hS => ?_
    congr 1
    ext z
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    intro h
    rw [h]
    exact (mem_filter.mp hS).2.2

open Classical in
theorem sum_nearConst_split {m : ℕ} [NeZero m] {M : Type*} [AddCommMonoid M] (T : ℕ)
    (h2T : 2 * T < n) (Φ : (Fin n → ZMod m) → M) :
    ∑ y ∈ univ.filter (fun y : Fin n → ZMod m => NearConst T y), Φ y =
      Φ 0 + ∑ S ∈ univ.filter (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card ≤ T),
        ∑ z ∈ univ.filter (fun z : Fin n → ZMod m => wsupp z = S), Φ z +
      ∑ c ∈ (univ : Finset (ZMod m)).erase 0,
        ∑ z ∈ univ.filter (fun z : Fin n → ZMod m => (wsupp z).card ≤ T), Φ (fun i => c + z i) := by
  rw [sum_nearConst T h2T, ← add_sum_erase _ _ (mem_univ 0)]
  congr 1
  rw [← sum_card_le_split T Φ]
  refine sum_congr rfl fun z _ => ?_
  congr 1
  funext i
  simp

open Classical in
/-- **Generic near-sum bound**: nonzero modes are controlled pointwise by `g`, and the zero
mode is split by supports. -/
theorem norm_nearConst_sub_le {m : ℕ} [NeZero m] (T : ℕ) (h2T : 2 * T < n)
    (Φ : (Fin n → ZMod m) → ℂ) (g : ZMod m → ℝ)
    (hg : ∀ c : ZMod m, c ≠ 0 → ∀ z : Fin n → ZMod m, (wsupp z).card ≤ T →
      ‖Φ (fun i => c + z i)‖ ≤ g c)
    (W : Finset (Fin n) → ℝ)
    (hW : ∀ S : Finset (Fin n), 1 ≤ S.card → S.card ≤ T →
      ‖∑ z ∈ univ.filter (fun z : Fin n → ZMod m => wsupp z = S), Φ z‖ ≤ W S) :
    ‖∑ y ∈ univ.filter (fun y : Fin n → ZMod m => NearConst T y), Φ y - Φ 0‖ ≤
      (∑ c ∈ (univ : Finset (ZMod m)).erase 0, g c) *
          ((univ.filter fun z : Fin n → ZMod m => (wsupp z).card ≤ T).card : ℝ) +
        ∑ S ∈ univ.filter (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card ≤ T), W S := by
  rw [sum_nearConst_split T h2T Φ, add_assoc, add_sub_cancel_left]
  refine (norm_add_le _ _).trans ?_
  rw [add_comm]
  refine add_le_add ?_ ?_
  · refine (norm_sum_le _ _).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun c hc => (norm_sum_le _ _).trans ?_
    have hc0 : c ≠ 0 := (mem_erase.mp hc).1
    refine (sum_le_sum fun z hz => hg c hc0 z (mem_filter.mp hz).2).trans (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul, mul_comm]
  · refine (norm_sum_le _ _).trans (sum_le_sum fun S hS => ?_)
    obtain ⟨h1, h2⟩ := (mem_filter.mp hS).2
    exact hW S h1 h2

/-! ### Casts along `p ∣ pr` -/

theorem wsupp_cast_subset {d k : ℕ} (z : Fin n → ZMod k) :
    wsupp (fun i => ((z i).cast : ZMod d)) ⊆ wsupp z := by
  intro i hi
  rw [mem_wsupp] at hi ⊢
  intro h
  rw [h, ZMod.cast_zero] at hi
  exact hi rfl

theorem cast_add_fun {d k : ℕ} (h : d ∣ k) (c : ZMod k) (z : Fin n → ZMod k) :
    (fun i => ((c + z i : ZMod k).cast : ZMod d)) =
      fun i => (c.cast : ZMod d) + ((z i).cast : ZMod d) := by
  funext i
  exact ZMod.cast_add h c (z i)

theorem eq_zero_of_casts {p r : ℕ} (hpr : Nat.Coprime p r) {c : ZMod (p * r)}
    (h1 : (c.cast : ZMod p) = 0) (h2 : (c.cast : ZMod r) = 0) : c = 0 := by
  have : ZMod.chineseRemainder hpr c = ZMod.chineseRemainder hpr 0 := by
    rw [chineseRemainder_apply, chineseRemainder_apply, h1, h2]
    simp
  exact (ZMod.chineseRemainder hpr).injective this

theorem wsupp_crt {p r : ℕ} (hpr : Nat.Coprime p r) (z : Fin n → ZMod (p * r)) :
    wsupp z = wsupp (fun i => ((z i).cast : ZMod p)) ∪ wsupp (fun i => ((z i).cast : ZMod r)) := by
  ext i
  simp only [mem_union, mem_wsupp]
  constructor
  · intro h
    by_contra h'
    push Not at h'
    exact h (eq_zero_of_casts hpr h'.1 h'.2)
  · rintro (h | h) hz <;> rw [hz, ZMod.cast_zero] at h <;> exact h rfl

theorem card_cast_eq_zero_le {p r : ℕ} [NeZero p] [NeZero (p * r)] (hpr : Nat.Coprime p r) :
    ((univ : Finset (ZMod (p * r))).filter fun c => (c.cast : ZMod r) = 0).card ≤ p := by
  have h := card_le_card_of_injOn (fun c : ZMod (p * r) => (c.cast : ZMod p))
    (s := (univ : Finset (ZMod (p * r))).filter fun c => (c.cast : ZMod r) = 0)
    (t := univ) (by intro a _; exact mem_univ _) ?_
  · simpa [ZMod.card] using h
  intro c hc c' hc' hcc
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hc hc'
  have h1 : ((c - c').cast : ZMod p) = 0 := by
    rw [ZMod.cast_sub (dvd_mul_right p r)]; exact sub_eq_zero.mpr hcc
  have h2 : ((c - c').cast : ZMod r) = 0 := by
    rw [ZMod.cast_sub (dvd_mul_left r p), hc, hc', sub_zero]
  exact sub_eq_zero.mp (eq_zero_of_casts hpr h1 h2)

theorem mulVec_shift (hA : IsDeg3 A) {ℓ : ℕ} (c : ZMod ℓ) (z : Fin n → ZMod ℓ) :
    A.map (Int.cast : ℤ → ZMod ℓ) *ᵥ (fun i => c + z i) =
      fun i => 3 * c + (A.map (Int.cast : ℤ → ZMod ℓ) *ᵥ z) i := by
  have : (fun i => c + z i) = (fun _ => c) + z := rfl
  rw [this, mulVec_add, mulVec_const hA]
  rfl

/-- A shifted syndrome `3c + A z` with `c ≠ 0` is nonzero on every row untouched by `supp z`. -/
theorem shift_ne_zero (hA : IsDeg3 A) {ℓ : ℕ} [Fact ℓ.Prime] (hℓ3 : 3 < ℓ) {c : ZMod ℓ}
    (hc : c ≠ 0) {a : ZMod ℓ} (ha : a ≠ 0) {S : Finset (Fin n)} {z : Fin n → ZMod ℓ}
    (hz : wsupp z ⊆ S) {i : Fin n} (hi : i ∉ touch A S) :
    (a • (A.map (Int.cast : ℤ → ZMod ℓ) *ᵥ (fun i => c + z i))) i ≠ 0 := by
  rw [mulVec_shift hA, Pi.smul_apply, smul_eq_mul, mulVec_eq_zero_of_not_touch hi hz, add_zero]
  exact mul_ne_zero ha (mul_ne_zero (three_ne_zero_zmod hℓ3) hc)

theorem norm_fhat_shift_le (hA : IsDeg3 A) {p : ℕ} [Fact p.Prime] (hp3 : 3 < p)
    (f : (Fin n → ZMod p) → ℝ) {K ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hf : ∀ v, v ≠ 0 → ‖fhat p f v‖ ≤ K * ρ ^ (wsupp v).card) (hK : 0 ≤ K) {T : ℕ}
    (hT : 3 * T < n) {c : ZMod p} (hc : c ≠ 0) {a : ZMod p} (ha : a ≠ 0)
    {S : Finset (Fin n)} (hS : S.card ≤ T) {z : Fin n → ZMod p} (hz : wsupp z ⊆ S) :
    ‖fhat p f (a • (A.map (Int.cast : ℤ → ZMod p) *ᵥ (fun i => c + z i)))‖ ≤
      K * ρ ^ (n - 3 * T) := by
  obtain ⟨i0, hi0⟩ := exists_not_touch hA (S := S) (by omega)
  have hv : ∀ i, i ∉ touch A S →
      (a • (A.map (Int.cast : ℤ → ZMod p) *ᵥ (fun i => c + z i))) i ≠ 0 :=
    fun i hi => shift_ne_zero hA hp3 hc ha hz hi
  have hne : a • (A.map (Int.cast : ℤ → ZMod p) *ᵥ (fun i => c + z i)) ≠ 0 := by
    intro h; exact hv i0 hi0 (by rw [h, Pi.zero_apply])
  refine (hf _ hne).trans (mul_le_mul_of_nonneg_left ?_ hK)
  refine pow_le_pow_of_le_one hρ0 hρ1 ?_
  have := card_wsupp_ge hA hv
  omega

/-! ### The two-prime reduction -/

/-- The per-support quantity of the two-prime near sum. -/
noncomputable def W2 (A : Matrix (Fin n) (Fin n) ℤ) {p : ℕ} [NeZero p] (r : ℕ) [NeZero r]
    (α : ZMod p) (f : (Fin n → ZMod p) → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ zr ∈ univ.filter (fun zr : Fin n → ZMod r =>
      wsupp zr ⊆ S ∧ A.map (Int.cast : ℤ → ZMod r) *ᵥ zr = 0),
    ∑ Sp ∈ S.powerset.filter (fun Sp => S \ wsupp zr ⊆ Sp),
      ‖∑ zp ∈ univ.filter (fun zp : Fin n → ZMod p => wsupp zp = Sp),
        fhat p f (α • (A.map (Int.cast : ℤ → ZMod p) *ᵥ zp))‖

theorem sum_wsupp_eq_two {p r : ℕ} [NeZero p] [NeZero r] [NeZero (p * r)]
    (hpr : Nat.Coprime p r) {M : Type*} [NonAssocSemiring M]
    (F : (Fin n → ZMod p) → M) (I : (Fin n → ZMod r) → Prop) [DecidablePred I]
    (S : Finset (Fin n)) :
    ∑ z ∈ univ.filter (fun z : Fin n → ZMod (p * r) => wsupp z = S),
        F (fun i => (z i).cast) * (if I (fun i => (z i).cast) then 1 else 0) =
      ∑ zr ∈ univ.filter (fun zr : Fin n → ZMod r => wsupp zr ⊆ S ∧ I zr),
        ∑ Sp ∈ S.powerset.filter (fun Sp => S \ wsupp zr ⊆ Sp),
          ∑ zp ∈ univ.filter (fun zp : Fin n → ZMod p => wsupp zp = Sp), F zp := by
  refine (Finset.sum_equiv (crtW hpr)
    (t := univ.filter fun w : (Fin n → ZMod p) × (Fin n → ZMod r) => wsupp w.1 ∪ wsupp w.2 = S)
    (g := fun w => F w.1 * if I w.2 then 1 else 0)
    (fun z => by simp [crtW_apply, wsupp_crt hpr z]) (fun z _ => rfl)).trans ?_
  rw [sum_filter, Fintype.sum_prod_type, sum_comm, sum_filter]
  refine sum_congr rfl fun zr _ => ?_
  by_cases hQ : wsupp zr ⊆ S ∧ I zr
  · simp only [hQ, and_self, ↓reduceIte, mul_one]
    rw [← sum_filter]
    rw [← sum_fiberwise_of_maps_to (s := univ.filter fun zp : Fin n → ZMod p =>
        wsupp zp ∪ wsupp zr = S) (t := S.powerset.filter fun Sp => S \ wsupp zr ⊆ Sp)
        (g := wsupp) ?_ F]
    · refine sum_congr rfl fun Sp hSp => ?_
      simp only [mem_filter, mem_powerset] at hSp
      congr 1
      ext zp
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_, h⟩
        rw [h]
        refine subset_antisymm (union_subset hSp.1 hQ.1) fun x hx => ?_
        by_cases hxr : x ∈ wsupp zr
        · exact mem_union_right _ hxr
        · exact mem_union_left _ (hSp.2 (mem_sdiff.mpr ⟨hx, hxr⟩))
    · intro zp hzp
      have h := (mem_filter.mp hzp).2
      simp only [mem_filter, mem_powerset]
      refine ⟨h ▸ subset_union_left, fun x hx => ?_⟩
      rw [← h] at hx
      obtain ⟨hx1, hx2⟩ := mem_sdiff.mp hx
      rcases mem_union.mp hx1 with h' | h'
      · exact h'
      · exact absurd h' hx2
  · simp only [hQ, ↓reduceIte]
    refine sum_eq_zero fun zp _ => ?_
    split_ifs with hU hI
    · exact absurd ⟨hU ▸ subset_union_right, hI⟩ hQ
    · rw [mul_zero]
    · rfl

open Classical in
/-- **The two-prime near-sum reduction.** -/
theorem near_two_reduce (hA : IsDeg3 A) {p r : ℕ} [NeZero p] [NeZero r] [NeZero (p * r)]
    (hp : p.Prime) (hr : r.Prime) (hpr : p ≠ r) (hp3 : 3 < p) (hr3 : 3 < r) {α : ZMod p}
    (hα : α ≠ 0) (f : (Fin n → ZMod p) → ℝ) {K ρ : ℝ} (hK : 0 ≤ K) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hf : ∀ v, v ≠ 0 → ‖fhat p f v‖ ≤ K * ρ ^ (wsupp v).card) {T : ℕ}
    (hT : 3 * T < n) :
    ‖∑ y ∈ univ.filter (fun y : Fin n → ZMod (p * r) => NearConst T y),
        fhat p f (α • (A.map (Int.cast : ℤ → ZMod p) *ᵥ fun i => ((y i).cast : ZMod p))) *
          (if A.map (Int.cast : ℤ → ZMod r) *ᵥ (fun i => ((y i).cast : ZMod r)) = 0
            then 1 else 0) - fhat p f 0‖ ≤
      (p : ℝ) * ((univ.filter fun z : Fin n → ZMod (p * r) => (wsupp z).card ≤ T).card : ℝ) *
          (K * ρ ^ (n - 3 * T)) +
        ∑ S ∈ univ.filter (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card ≤ T), W2 A r α f S := by
  have := Fact.mk hp
  have := Fact.mk hr
  have hcop : Nat.Coprime p r := (Nat.coprime_primes hp hr).mpr hpr
  set Φ : (Fin n → ZMod (p * r)) → ℂ := fun y =>
    fhat p f (α • (A.map (Int.cast : ℤ → ZMod p) *ᵥ fun i => ((y i).cast : ZMod p))) *
      (if A.map (Int.cast : ℤ → ZMod r) *ᵥ (fun i => ((y i).cast : ZMod r)) = 0 then 1 else 0)
    with hΦ
  have hΦ0 : Φ 0 = fhat p f 0 := by
    simp only [hΦ, Pi.zero_apply, ZMod.cast_zero]
    have h1 : (fun _ : Fin n => (0 : ZMod p)) = 0 := rfl
    have h2 : (fun _ : Fin n => (0 : ZMod r)) = 0 := rfl
    rw [h1, h2, mulVec_zero, mulVec_zero, smul_zero]
    simp
  set g : ZMod (p * r) → ℝ := fun c => if (c.cast : ZMod r) = 0 then K * ρ ^ (n - 3 * T) else 0
  have hg : ∀ c : ZMod (p * r), c ≠ 0 → ∀ z : Fin n → ZMod (p * r), (wsupp z).card ≤ T →
      ‖Φ (fun i => c + z i)‖ ≤ g c := by
    intro c hc z hz
    obtain ⟨i0, hi0⟩ := exists_not_touch hA (S := wsupp z) (by omega)
    simp only [hΦ, g]
    rw [cast_add_fun (dvd_mul_right p r), cast_add_fun (dvd_mul_left r p)]
    have hzr : wsupp (fun i => ((z i).cast : ZMod r)) ⊆ wsupp z := wsupp_cast_subset z
    have hzp : wsupp (fun i => ((z i).cast : ZMod p)) ⊆ wsupp z := wsupp_cast_subset z
    by_cases hcr : (c.cast : ZMod r) = 0
    · simp only [hcr, ↓reduceIte]
      have hcp : (c.cast : ZMod p) ≠ 0 := fun h => hc (eq_zero_of_casts hcop h hcr)
      rw [norm_mul]
      have hI : ‖(if A.map (Int.cast : ℤ → ZMod r) *ᵥ (fun i => (0 : ZMod r) +
          ((z i).cast : ZMod r)) = 0 then (1 : ℂ) else 0)‖ ≤ 1 := by
        split_ifs <;> simp
      calc _ ≤ K * ρ ^ (n - 3 * T) * 1 := mul_le_mul
              (norm_fhat_shift_le hA hp3 f hρ0 hρ1 hf hK hT hcp hα hz hzp) hI (norm_nonneg _)
              (by positivity)
        _ = _ := mul_one _
    · simp only [hcr, ↓reduceIte]
      have hne : A.map (Int.cast : ℤ → ZMod r) *ᵥ
          (fun i => (c.cast : ZMod r) + ((z i).cast : ZMod r)) ≠ 0 := by
        intro h
        have := shift_ne_zero hA hr3 hcr one_ne_zero hzr hi0
        rw [one_smul, h, Pi.zero_apply] at this
        exact this rfl
      simp [hne]
  have hW : ∀ S : Finset (Fin n), 1 ≤ S.card → S.card ≤ T →
      ‖∑ z ∈ univ.filter (fun z : Fin n → ZMod (p * r) => wsupp z = S), Φ z‖ ≤ W2 A r α f S := by
    intro S _ _
    have h := sum_wsupp_eq_two hcop
      (fun zp : Fin n → ZMod p => fhat p f (α • (A.map (Int.cast : ℤ → ZMod p) *ᵥ zp)))
      (fun zr : Fin n → ZMod r => A.map (Int.cast : ℤ → ZMod r) *ᵥ zr = 0) S
    refine (le_of_eq (congrArg norm h)).trans ?_
    unfold W2
    exact (norm_sum_le _ _).trans (sum_le_sum fun zr _ => norm_sum_le _ _)
  have hmain := norm_nearConst_sub_le T (by omega) Φ g hg _ hW
  rw [hΦ0] at hmain
  refine hmain.trans (add_le_add_left ?_ _)
  have hKρ : 0 ≤ K * ρ ^ (n - 3 * T) := by positivity
  have hsum : ∑ c ∈ (univ : Finset (ZMod (p * r))).erase 0, g c ≤ p * (K * ρ ^ (n - 3 * T)) := by
    calc ∑ c ∈ (univ : Finset (ZMod (p * r))).erase 0, g c ≤ ∑ c, g c :=
          sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun c _ _ => by
            simp only [g]; split_ifs <;> simp [hKρ]
      _ = ((univ.filter fun c : ZMod (p * r) => (c.cast : ZMod r) = 0).card : ℝ) *
            (K * ρ ^ (n - 3 * T)) := by
          simp only [g]; rw [← sum_filter, sum_const, nsmul_eq_mul]
      _ ≤ p * (K * ρ ^ (n - 3 * T)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_cast_eq_zero_le hcop) hKρ
  calc (∑ c ∈ (univ : Finset (ZMod (p * r))).erase 0, g c) *
        ((univ.filter fun z : Fin n → ZMod (p * r) => (wsupp z).card ≤ T).card : ℝ)
      ≤ p * (K * ρ ^ (n - 3 * T)) *
        ((univ.filter fun z : Fin n → ZMod (p * r) => (wsupp z).card ≤ T).card : ℝ) :=
        mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg _)
    _ = _ := by ring

/-! ### The one-prime reduction -/

/-- The per-support quantity of the one-prime near sum. -/
noncomputable def W1 (A : Matrix (Fin n) (Fin n) ℤ) {p : ℕ} [NeZero p]
    (f : (Fin n → ZMod p) → ℝ) (S : Finset (Fin n)) : ℝ :=
  ‖∑ zp ∈ univ.filter (fun zp : Fin n → ZMod p => wsupp zp = S),
    fhat p f (A.map (Int.cast : ℤ → ZMod p) *ᵥ zp)‖

open Classical in
/-- **The one-prime near-sum reduction.** -/
theorem near_one_reduce (hA : IsDeg3 A) {p : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 < p)
    (f : (Fin n → ZMod p) → ℝ) {K ρ : ℝ} (hK : 0 ≤ K) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hf : ∀ v, v ≠ 0 → ‖fhat p f v‖ ≤ K * ρ ^ (wsupp v).card) {T : ℕ} (hT : 3 * T < n) :
    ‖∑ y ∈ univ.filter (fun y : Fin n → ZMod p => NearConst T y),
        fhat p f (A.map (Int.cast : ℤ → ZMod p) *ᵥ y) - fhat p f 0‖ ≤
      (p : ℝ) * ((univ.filter fun z : Fin n → ZMod p => (wsupp z).card ≤ T).card : ℝ) *
          (K * ρ ^ (n - 3 * T)) +
        ∑ S ∈ univ.filter (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card ≤ T), W1 A f S := by
  have := Fact.mk hp
  set Φ : (Fin n → ZMod p) → ℂ := fun y => fhat p f (A.map (Int.cast : ℤ → ZMod p) *ᵥ y) with hΦ
  have hΦ0 : Φ 0 = fhat p f 0 := by simp only [hΦ, mulVec_zero]
  have hKρ : 0 ≤ K * ρ ^ (n - 3 * T) := by positivity
  have hg : ∀ c : ZMod p, c ≠ 0 → ∀ z : Fin n → ZMod p, (wsupp z).card ≤ T →
      ‖Φ (fun i => c + z i)‖ ≤ K * ρ ^ (n - 3 * T) := by
    intro c hc z hz
    have h := norm_fhat_shift_le hA hp3 f hρ0 hρ1 hf hK hT hc one_ne_zero hz subset_rfl
    rwa [one_smul] at h
  have hmain := norm_nearConst_sub_le T (by omega) Φ (fun _ => K * ρ ^ (n - 3 * T)) hg
    (W1 A f) (fun S _ _ => le_rfl)
  rw [hΦ0] at hmain
  refine hmain.trans (add_le_add_left ?_ _)
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  have : ((p - 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast Nat.sub_le p 1
  calc ((p - 1 : ℕ) : ℝ) * (K * ρ ^ (n - 3 * T)) *
        ((univ.filter fun z : Fin n → ZMod p => (wsupp z).card ≤ T).card : ℝ)
      ≤ p * (K * ρ ^ (n - 3 * T)) *
        ((univ.filter fun z : Fin n → ZMod p => (wsupp z).card ≤ T).card : ℝ) := by gcongr
    _ = _ := by ring

/-! ### Short supports -/

/-- Exactly-supported kernel words exist only without singleton rows. -/
theorem card_ker_wsupp_eq_le (hA : IsDeg3 A) {p : ℕ} [NeZero p] (S : Finset (Fin n)) :
    ((univ.filter fun zp : Fin n → ZMod p => wsupp zp = S).filter
      fun zp => A.map (Int.cast : ℤ → ZMod p) *ᵥ zp = 0).card ≤
      if mCnt A S = 0 then kerOn A S p else 0 := by
  split_ifs with hm
  · rw [← card_ker_subset_eq_kerOn]
    refine card_le_card fun zp hzp => ?_
    simp only [mem_filter, mem_univ, true_and] at hzp ⊢
    exact ⟨hzp.1.le, hzp.2⟩
  · refine le_of_eq (card_eq_zero.mpr (eq_empty_of_forall_notMem fun zp hzp => ?_))
    simp only [mem_filter, mem_univ, true_and] at hzp
    unfold mCnt at hm
    obtain ⟨i, hi⟩ := card_pos.mp (Nat.pos_of_ne_zero hm)
    obtain ⟨j, hj, hj0, _⟩ := eq_zero_at_singleton hA (mem_filter.mp hi).2 hzp.1.le
      (by rw [hzp.2, Pi.zero_apply])
    rw [← hzp.1] at hj
    exact (mem_wsupp.mp hj) hj0

/-- Kernel pairs `(zp, zr)` covering `S` exist only without singleton rows. -/
theorem card_ker_pair_le (hA : IsDeg3 A) {p r : ℕ} [NeZero p] (S : Finset (Fin n))
    {zr : Fin n → ZMod r} (hzr : wsupp zr ⊆ S)
    (hkr : A.map (Int.cast : ℤ → ZMod r) *ᵥ zr = 0) {Sp : Finset (Fin n)} (hSp : Sp ⊆ S)
    (hcov : S \ wsupp zr ⊆ Sp) :
    ((univ.filter fun zp : Fin n → ZMod p => wsupp zp = Sp).filter
      fun zp => A.map (Int.cast : ℤ → ZMod p) *ᵥ zp = 0).card ≤
      if mCnt A S = 0 then kerOn A S p else 0 := by
  split_ifs with hm
  · rw [← card_ker_subset_eq_kerOn]
    refine card_le_card fun zp hzp => ?_
    simp only [mem_filter, mem_univ, true_and] at hzp ⊢
    exact ⟨hzp.1 ▸ hSp, hzp.2⟩
  · refine le_of_eq (card_eq_zero.mpr (eq_empty_of_forall_notMem fun zp hzp => ?_))
    simp only [mem_filter, mem_univ, true_and] at hzp
    unfold mCnt at hm
    obtain ⟨i, hi⟩ := card_pos.mp (Nat.pos_of_ne_zero hm)
    obtain ⟨j, hj, h1, h0⟩ := singleton_row hA (mem_filter.mp hi).2
    have hr0 : zr j = 0 := by
      rw [← mulVec_singleton_row h1 h0 hzr, hkr, Pi.zero_apply]
    have hjp : j ∈ wsupp zp := by
      rw [hzp.1]; exact hcov (mem_sdiff.mpr ⟨hj, fun h => (mem_wsupp.mp h) hr0⟩)
    apply mem_wsupp.mp hjp
    rw [← mulVec_singleton_row h1 h0 (hzp.1 ▸ hSp : wsupp zp ⊆ S), hzp.2, Pi.zero_apply]

/-- A sum of Fourier coefficients bounded by `c₀ 1[v = 0] + ε₀`. -/
theorem norm_sum_fhat_le {p : ℕ} [NeZero p] (f : (Fin n → ZMod p) → ℝ) {c0 ε0 : ℝ}
    (hf : ∀ v, ‖fhat p f v‖ ≤ c0 * (if v = 0 then 1 else 0) + ε0)
    (X : Finset (Fin n → ZMod p)) (V : (Fin n → ZMod p) → (Fin n → ZMod p)) :
    ‖∑ zp ∈ X, fhat p f (V zp)‖ ≤
      c0 * ((X.filter fun zp => V zp = 0).card : ℝ) + ε0 * (X.card : ℝ) := by
  refine (norm_sum_le _ _).trans ((sum_le_sum fun zp _ => hf (V zp)).trans (le_of_eq ?_))
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, sum_boole, mul_comm ε0]

/-- **Short supports, one prime.** -/
theorem W1_le (hA : IsDeg3 A) {p : ℕ} [NeZero p] (f : (Fin n → ZMod p) → ℝ) {c0 ε0 : ℝ}
    (hc0 : 0 ≤ c0) (hε0 : 0 ≤ ε0)
    (hf : ∀ v, ‖fhat p f v‖ ≤ c0 * (if v = 0 then 1 else 0) + ε0) (S : Finset (Fin n)) :
    W1 A f S ≤ c0 * (if mCnt A S = 0 then (kerOn A S p : ℝ) else 0) + ε0 * (p : ℝ) ^ S.card := by
  unfold W1
  refine (norm_sum_fhat_le f hf _ _).trans (add_le_add ?_ ?_)
  · refine mul_le_mul_of_nonneg_left ?_ hc0
    have h := card_ker_wsupp_eq_le hA (p := p) S
    split_ifs at h ⊢ <;> exact_mod_cast h
  · refine mul_le_mul_of_nonneg_left ?_ hε0
    exact_mod_cast card_wsupp_eq_le S

private theorem add_mul_pow_le {m : ℕ} {c ε x count p r : ℝ}
    (hc : 0 ≤ c) (hε : 0 ≤ ε) (hx : 0 ≤ x) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hcount : count ≤ r ^ m) :
    c * x * 2 ^ m + ε * (p ^ m * count) * 2 ^ m ≤
      c * x * 4 ^ m + ε * (p ^ m * r ^ m) * 4 ^ m := by
  have hpow : (2 : ℝ) ^ m ≤ 4 ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hproduct := mul_le_mul_of_nonneg_left hcount (pow_nonneg hp m)
  exact add_le_add (mul_le_mul_of_nonneg_left hpow (mul_nonneg hc hx))
    (mul_le_mul (mul_le_mul_of_nonneg_left hproduct hε) hpow (by positivity) (by positivity))

/-- **Short supports, two primes.** -/
theorem W2_le (hA : IsDeg3 A) {p r : ℕ} [NeZero p] [NeZero r] (hp : p.Prime) {α : ZMod p}
    (hα : α ≠ 0) (f : (Fin n → ZMod p) → ℝ) {c0 ε0 : ℝ} (hc0 : 0 ≤ c0) (hε0 : 0 ≤ ε0)
    (hf : ∀ v, ‖fhat p f v‖ ≤ c0 * (if v = 0 then 1 else 0) + ε0) (S : Finset (Fin n)) :
    W2 A r α f S ≤
      c0 * (if mCnt A S = 0 then ((kerOn A S p * kerOn A S r : ℕ) : ℝ) else 0) * 4 ^ S.card +
        ε0 * ((p * r : ℕ) : ℝ) ^ S.card * 4 ^ S.card := by
  have := Fact.mk hp
  set X : ℝ := if mCnt A S = 0 then (kerOn A S p : ℝ) else 0 with hX
  set B : ℝ := c0 * X + ε0 * (p : ℝ) ^ S.card with hB
  have hX0 : 0 ≤ X := by rw [hX]; split_ifs <;> positivity
  have hB0 : 0 ≤ B := by positivity
  set Rr := univ.filter (fun zr : Fin n → ZMod r =>
      wsupp zr ⊆ S ∧ A.map (Int.cast : ℤ → ZMod r) *ᵥ zr = 0) with hRr
  -- each inner term is at most `B`
  have hterm : ∀ zr ∈ Rr, ∀ Sp ∈ S.powerset.filter (fun Sp => S \ wsupp zr ⊆ Sp),
      ‖∑ zp ∈ univ.filter (fun zp : Fin n → ZMod p => wsupp zp = Sp),
        fhat p f (α • (A.map (Int.cast : ℤ → ZMod p) *ᵥ zp))‖ ≤ B := by
    intro zr hzr Sp hSp
    simp only [hRr, mem_filter, mem_univ, true_and] at hzr
    simp only [mem_filter, mem_powerset] at hSp
    refine (norm_sum_fhat_le f hf _ _).trans (add_le_add ?_ ?_)
    · refine mul_le_mul_of_nonneg_left ?_ hc0
      have hsub : ((univ.filter fun zp : Fin n → ZMod p => wsupp zp = Sp).filter
          fun zp => α • (A.map (Int.cast : ℤ → ZMod p) *ᵥ zp) = 0) ⊆
          ((univ.filter fun zp : Fin n → ZMod p => wsupp zp = Sp).filter
          fun zp => A.map (Int.cast : ℤ → ZMod p) *ᵥ zp = 0) := by
        intro zp hzp
        simp only [mem_filter] at hzp ⊢
        exact ⟨hzp.1, (smul_eq_zero.mp hzp.2).resolve_left hα⟩
      have h := (card_le_card hsub).trans
        (card_ker_pair_le hA (p := p) S hzr.1 hzr.2 hSp.1 hSp.2)
      rw [hX]
      split_ifs at h ⊢ <;> exact_mod_cast h
    · refine mul_le_mul_of_nonneg_left ?_ hε0
      have h1 : ((univ.filter fun zp : Fin n → ZMod p => wsupp zp = Sp).card : ℝ) ≤
          (p : ℝ) ^ Sp.card := by exact_mod_cast card_wsupp_eq_le Sp
      exact h1.trans (pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) (card_le_card hSp.1))
  have hW : W2 A r α f S ≤ (Rr.card : ℝ) * (2 ^ S.card * B) := by
    unfold W2
    rw [← hRr]
    refine (sum_le_sum fun zr hzr => (sum_le_sum fun Sp hSp => hterm zr hzr Sp hSp)).trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun zr _ => ?_
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hB0
    have := (card_filter_le (S.powerset) fun Sp => S \ wsupp zr ⊆ Sp).trans
      (le_of_eq (card_powerset S))
    exact_mod_cast this
  have hR1 : (Rr.card : ℝ) = kerOn A S r := by
    rw [hRr]; exact_mod_cast card_ker_subset_eq_kerOn S r
  have hR2 : (Rr.card : ℝ) ≤ (r : ℝ) ^ S.card := by
    have h : Rr ⊆ univ.filter fun z : Fin n → ZMod r => wsupp z ⊆ S := by
      intro z hz
      simp only [hRr, mem_filter, mem_univ, true_and] at hz ⊢
      exact hz.1
    exact_mod_cast (card_le_card h).trans (card_wsupp_subset_le S)
  refine hW.trans ?_
  have hXR : X * Rr.card = if mCnt A S = 0 then ((kerOn A S p * kerOn A S r : ℕ) : ℝ) else 0 := by
    rw [hX, hR1]; split_ifs <;> push_cast <;> ring
  have hXR0 : 0 ≤ X * Rr.card := by positivity
  calc (Rr.card : ℝ) * (2 ^ S.card * B)
      = c0 * (X * Rr.card) * 2 ^ S.card + ε0 * ((p : ℝ) ^ S.card * Rr.card) * 2 ^ S.card := by
        rw [hB]; ring
    _ ≤ c0 * (X * Rr.card) * 4 ^ S.card + ε0 * ((p : ℝ) ^ S.card * (r : ℝ) ^ S.card) * 4 ^ S.card
      := add_mul_pow_le hc0 hε0 hXR0 (by positivity) (by positivity) hR2
    _ = _ := by rw [hXR]; push_cast; rw [mul_pow]

end SharpSingularity
