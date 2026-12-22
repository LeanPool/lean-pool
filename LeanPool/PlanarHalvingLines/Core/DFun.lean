/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import Mathlib.Data.Finset.Sort
public import LeanPool.PlanarHalvingLines.Core.System

/-! # Marked sets and the activity function of a planar sweep -/

@[expose] public section

namespace Halving

open Finset

namespace DFunAux

section Basic
variable {ι : Type*} [Fintype ι] (C : Sweep ι)

theorem mem_marked {k : ℕ} {s : ℝ} {i : ι} :
    i ∈ C.marked k s ↔ (univ.filter fun j => C.val i s < C.val j s).card < k := by
  unfold Sweep.marked
  rw [mem_filter]
  simp only [mem_univ, true_and]

theorem marked_of_le {k : ℕ} {s : ℝ} {i j : ι} (hi : i ∈ C.marked k s)
    (hij : C.val i s ≤ C.val j s) : j ∈ C.marked k s := by
  rw [mem_marked] at hi ⊢
  refine lt_of_le_of_lt (card_le_card ?_) hi
  intro r hr
  simp only [mem_filter, mem_univ, true_and] at hr ⊢
  exact lt_of_le_of_lt hij hr

theorem lt_of_not_marked {k : ℕ} {s : ℝ} {i j : ι} (hi : i ∉ C.marked k s)
    (hj : j ∈ C.marked k s) : C.val i s < C.val j s := by
  by_contra h
  exact hi (marked_of_le C hj (not_lt.1 h))

theorem marked_mono {k k' : ℕ} (h : k ≤ k') (s : ℝ) : C.marked k s ⊆ C.marked k' s := by
  intro i hi
  rw [mem_marked] at hi ⊢
  omega

theorem card_above_lt (s : ℝ) (i : ι) :
    (univ.filter fun j => C.val i s < C.val j s).card < Fintype.card ι := by
  rw [← card_univ]
  exact card_lt_card (filter_ssubset.2 ⟨i, mem_univ _, lt_irrefl _⟩)

theorem card_marked {k : ℕ} {s : ℝ} (hs : C.Generic s) :
    (C.marked k s).card = min k (Fintype.card ι) := by
  classical
  set rk : ι → ℕ := fun i => (univ.filter fun j => C.val i s < C.val j s).card with hrk
  have hlt : ∀ i, rk i < Fintype.card ι := card_above_lt C s
  have hanti : ∀ i j, C.val i s < C.val j s → rk j < rk i := by
    intro i j hij
    apply card_lt_card
    rw [ssubset_iff_of_subset]
    · exact ⟨j, by simp [hij], by simp⟩
    · intro r hr
      simp only [mem_filter, mem_univ, true_and] at hr ⊢
      exact hij.trans hr
  have hinj : Function.Injective rk := by
    intro i j hij
    by_contra hne
    have hv : C.val i s ≠ C.val j s := fun h => hne (hs h)
    rcases lt_or_gt_of_ne hv with h | h
    · exact (hanti i j h).ne hij.symm
    · exact (hanti j i h).ne hij
  have himg : univ.image rk = range (Fintype.card ι) := by
    apply eq_of_subset_of_card_le
    · intro n hn
      obtain ⟨i, -, rfl⟩ := mem_image.1 hn
      exact mem_range.2 (hlt i)
    · rw [card_image_of_injective _ hinj, card_range, card_univ]
  have hm : C.marked k s = univ.filter fun i => rk i < k := by
    ext i
    rw [mem_marked]
    simp [hrk]
  rw [hm, ← card_image_of_injective _ hinj, ← filter_image (p := (· < k)), himg]
  have : (range (Fintype.card ι)).filter (· < k) = range (min k (Fintype.card ι)) := by
    ext n
    simp only [mem_filter, mem_range, lt_min_iff]
    tauto
  rw [this, card_range]

theorem card_sdiff_comm [DecidableEq ι] {k : ℕ} {u v : ℝ} (hu : C.Generic u)
    (hv : C.Generic v) :
    (C.marked k v \ C.marked k u).card = (C.marked k u \ C.marked k v).card := by
  have h1 := card_sdiff_add_card_inter (C.marked k u) (C.marked k v)
  have h2 := card_sdiff_add_card_inter (C.marked k v) (C.marked k u)
  rw [inter_comm] at h2
  rw [card_marked C hu] at h1
  rw [card_marked C hv] at h2
  omega

omit [Fintype ι] in
theorem val_cross {i j : ι} {u s v : ℝ} (hus : u ≤ s) (hsv : s ≤ v)
    (hu : C.val i u < C.val j u) (hs : C.val j s ≤ C.val i s) : C.val j v ≤ C.val i v := by
  unfold Sweep.val at *
  rcases hus.lt_or_eq with hlt | heq
  · have hα : C.x j - C.x i < 0 := by
      by_contra h
      push Not at h
      nlinarith [mul_nonneg (sub_nonneg.2 hus) h]
    nlinarith [mul_nonneg (sub_nonneg.2 hsv) (neg_nonneg.2 hα.le)]
  · subst heq
    linarith

theorem activity_le_card (k : ℕ) (u v : ℝ) : C.activity k u v ≤ Fintype.card ι := by
  classical
  unfold Sweep.activity
  exact (card_filter_le _ _).trans_eq card_univ

theorem le_card_of_activity_pos {k : ℕ} {u v : ℝ} (h : 0 < C.activity k u v) :
    k ≤ Fintype.card ι := by
  classical
  unfold Sweep.activity at h
  obtain ⟨P, hP⟩ := card_pos.1 h
  rw [mem_filter] at hP
  obtain ⟨s, t, -, -, -, -, -, -, -, hPt⟩ := hP.2
  have h2 := (mem_marked C).not.1 hPt
  have h3 := card_above_lt C t P
  omega

theorem dist_ge [DecidableEq ι] {k c : ℕ} {u v : ℝ} (hu : C.Generic u) (hv : C.Generic v)
    (U : Finset ι)
    (hU : ∀ P ∈ U, P ∉ C.marked k u ∧ ∃ s, u ≤ s ∧ s ≤ v ∧ P ∈ C.marked k s) :
    min (c + 1) (U.card - c) ≤ (C.marked (k + c) u \ C.marked (k + c) v).card := by
  have hWcard : U.card - c ≤ (U.filter fun P => P ∉ C.marked (k + c) u).card := by
    have h1 := card_filter_add_card_filter_not (s := U) (fun P => P ∈ C.marked (k + c) u)
    have h2 : (U.filter fun P => P ∈ C.marked (k + c) u) ⊆
        C.marked (k + c) u \ C.marked k u := by
      intro P hP
      rw [mem_filter] at hP
      exact mem_sdiff.2 ⟨hP.2, (hU P hP.1).1⟩
    have h3 := card_le_card h2
    have h4 := card_sdiff_add_card_eq_card (marked_mono C (Nat.le_add_right k c) u)
    rw [card_marked C hu, card_marked C hu] at h4
    omega
  by_cases hcase : ∃ P ∈ U.filter (fun P => P ∉ C.marked (k + c) u), P ∉ C.marked (k + c) v
  · obtain ⟨P, hPW, hPv⟩ := hcase
    rw [mem_filter] at hPW
    obtain ⟨hPU, hPu⟩ := hPW
    obtain ⟨-, s, hus, hsv, hPs⟩ := hU P hPU
    have hAs : (univ.filter fun j => C.val P s < C.val j s).card < k := (mem_marked C).1 hPs
    have hT : (C.marked (k + c) u).card = k + c := by
      rw [card_marked C hu]
      have h1 := (mem_marked C).not.1 hPu
      have h2 := card_above_lt C u P
      omega
    have hsub : C.marked (k + c) u \ (univ.filter fun j => C.val P s < C.val j s) ⊆
        C.marked (k + c) u \ C.marked (k + c) v := by
      intro Q hQ
      rw [mem_sdiff, mem_filter] at hQ
      rw [mem_sdiff]
      refine ⟨hQ.1, fun hQv => hPv ?_⟩
      have hQs : C.val Q s ≤ C.val P s := by
        by_contra h
        exact hQ.2 ⟨mem_univ _, not_le.1 h⟩
      have hPQ : C.val P u < C.val Q u := lt_of_not_marked C hPu hQ.1
      exact marked_of_le C hQv (val_cross C hus hsv hPQ hQs)
    have h1 := le_card_sdiff (univ.filter fun j => C.val P s < C.val j s) (C.marked (k + c) u)
    have h2 := card_le_card hsub
    have h3 : min (c + 1) (U.card - c) ≤ c + 1 := min_le_left _ _
    omega
  · push Not at hcase
    have hsub : (U.filter fun P => P ∉ C.marked (k + c) u) ⊆
        C.marked (k + c) v \ C.marked (k + c) u := by
      intro P hP
      exact mem_sdiff.2 ⟨hcase P hP, (mem_filter.1 hP).2⟩
    have h1 := card_le_card hsub
    rw [card_sdiff_comm C hu hv] at h1
    have h2 : min (c + 1) (U.card - c) ≤ U.card - c := min_le_right _ _
    omega

/--
The existence condition `∃ U : Finset ι, b ≤ U.card ∧ ∀ P ∈ U, P ∉ C.marked k u ∧ ∃ s, u ≤ s
∧ s ≤ v ∧ P ∈ C.marked k s`.
-/
def ManyIn (k : ℕ) (u v b : ℝ) : Prop :=
  ∃ U : Finset ι, b ≤ U.card ∧
    ∀ P ∈ U, P ∉ C.marked k u ∧ ∃ s, u ≤ s ∧ s ≤ v ∧ P ∈ C.marked k s
/--
The existence condition `∃ U : Finset ι, b ≤ U.card ∧ ∀ P ∈ U, P ∈ C.marked k u ∧ ∃ s, u ≤ s
∧ s ≤ v ∧ C.Generic s ∧ P ∉ C.marked k s`.
-/
def ManyOut (k : ℕ) (u v b : ℝ) : Prop :=
  ∃ U : Finset ι, b ≤ U.card ∧
    ∀ P ∈ U, P ∈ C.marked k u ∧ ∃ s, u ≤ s ∧ s ≤ v ∧ C.Generic s ∧ P ∉ C.marked k s
theorem split_active (k : ℕ) (u v : ℝ) {b : ℝ} (hb : b ≤ C.activity k u v) :
    ManyIn C k u v (b / 2) ∨ ManyOut C k u v (b / 2) := by
  classical
  unfold Sweep.activity at hb
  have h1 := card_filter_add_card_filter_not
    (s := univ.filter fun P => C.Active k u v P) (fun P => P ∈ C.marked k u)
  have h3 : (((univ.filter fun P => C.Active k u v P).filter fun P => P ∈ C.marked k u).card : ℝ)
      + ((univ.filter fun P => C.Active k u v P).filter fun P => P ∉ C.marked k u).card
      = (univ.filter fun P => C.Active k u v P).card := by
    exact_mod_cast h1
  by_cases h : b / 2 ≤ ((univ.filter fun P => C.Active k u v P).filter
      fun P => P ∉ C.marked k u).card
  · left
    refine ⟨_, h, fun P hP => ?_⟩
    simp only [mem_filter, mem_univ, true_and] at hP
    obtain ⟨⟨s, t, hus, hsv, -, -, -, -, hPs, -⟩, hPu⟩ := hP
    exact ⟨hPu, s, hus, hsv, hPs⟩
  · right
    push Not at h
    refine ⟨(univ.filter fun P => C.Active k u v P).filter fun P => P ∈ C.marked k u,
      by linarith, fun P hP => ?_⟩
    simp only [mem_filter, mem_univ, true_and] at hP
    obtain ⟨⟨s, t, -, -, hut, htv, -, ht, -, hPt⟩, hPu⟩ := hP
    exact ⟨hPu, t, hut, htv, ht, hPt⟩

theorem quarter_le {x : ℝ} (hx : 0 ≤ x) {n c : ℕ} (hc : c = ⌊x / 4⌋₊) (hn : x / 2 ≤ n) :
    x / 4 ≤ ((min (c + 1) (n - c) : ℕ) : ℝ) := by
  subst hc
  have h1 := Nat.lt_floor_add_one (x / 4)
  have h2 := Nat.floor_le (show 0 ≤ x / 4 by positivity)
  have h3 : ⌊x / 4⌋₊ ≤ n := by
    have : (⌊x / 4⌋₊ : ℝ) ≤ n := by linarith
    exact_mod_cast this
  rw [Nat.cast_min, Nat.cast_sub h3]
  push_cast
  apply le_min <;> linarith

theorem dist_of_manyIn [DecidableEq ι] {k : ℕ} {u v x : ℝ} (hx : 0 ≤ x) (hu : C.Generic u)
    (hv : C.Generic v) (h : ManyIn C k u v (x / 2)) :
    x / 4 ≤ ((C.marked (k + ⌊x / 4⌋₊) u \ C.marked (k + ⌊x / 4⌋₊) v).card : ℝ) := by
  obtain ⟨U, hU, hUP⟩ := h
  have hd := dist_ge C (c := ⌊x / 4⌋₊) hu hv U hUP
  exact (quarter_le hx rfl hU).trans (by exact_mod_cast hd)

/--
The neg sweep given by `⟨fun i => -C.x i, fun i => -C.y i, fun _ _ h => C.hx (neg_injective
h)⟩`.
-/
def negSweep : Sweep ι :=
  ⟨fun i => -C.x i, fun i => -C.y i, fun _ _ h => C.hx (neg_injective h)⟩

omit [Fintype ι] in
theorem negSweep_val (i : ι) (s : ℝ) : (negSweep C).val i s = -C.val i s := by
  change s * -C.x i - -C.y i = -(s * C.x i - C.y i)
  ring

omit [Fintype ι] in
theorem negSweep_generic {s : ℝ} (hs : C.Generic s) : (negSweep C).Generic s := by
  intro a b h
  have h' : C.val a s = C.val b s := by
    have h2 := h
    simp only [negSweep_val] at h2
    linarith
  exact hs h'

theorem card_above_add_below {s : ℝ} (hs : C.Generic s) (i : ι) :
    (univ.filter fun j => C.val i s < C.val j s).card +
      (univ.filter fun j => C.val j s < C.val i s).card + 1 = Fintype.card ι := by
  classical
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset ι))
    (fun j => C.val i s < C.val j s)
  have h2 : (univ.filter fun j => ¬ C.val i s < C.val j s) =
      insert i (univ.filter fun j => C.val j s < C.val i s) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert, not_lt]
    constructor
    · intro h
      rcases h.lt_or_eq with h | h
      · exact Or.inr h
      · exact Or.inl (hs h)
    · rintro (rfl | h)
      · exact le_rfl
      · exact h.le
  rw [h2, card_insert_of_notMem (by simp), card_univ] at h1
  omega

theorem mem_negSweep_marked {k : ℕ} {s : ℝ} (hs : C.Generic s) (hk : k ≤ Fintype.card ι)
    (i : ι) : i ∈ (negSweep C).marked (Fintype.card ι - k) s ↔ i ∉ C.marked k s := by
  have h1 := card_above_add_below C hs i
  have h2 : (univ.filter fun j => (negSweep C).val i s < (negSweep C).val j s) =
      univ.filter fun j => C.val j s < C.val i s := by
    ext j
    simp only [mem_filter, mem_univ, true_and, negSweep_val, neg_lt_neg_iff]
  rw [mem_marked, mem_marked, h2]
  constructor
  · intro h h'
    omega
  · intro h
    omega

theorem manyOut_neg {k : ℕ} {u v b : ℝ} (hu : C.Generic u) (hk : k ≤ Fintype.card ι)
    (h : ManyOut C k u v b) : ManyIn (negSweep C) (Fintype.card ι - k) u v b := by
  obtain ⟨U, hU, hUP⟩ := h
  refine ⟨U, hU, fun P hP => ?_⟩
  obtain ⟨hPu, s, hus, hsv, hs, hPs⟩ := hUP P hP
  exact ⟨fun h' => (mem_negSweep_marked C hu hk P).1 h' hPu, s, hus, hsv,
    (mem_negSweep_marked C hs hk P).2 hPs⟩

end Basic

theorem AValues_bddAbove {m : ℕ} (hm : 1 ≤ m) : BddAbove (AValues m) := by
  refine ⟨1, ?_⟩
  rintro a ⟨-, N, C, k, I, hN, hI⟩
  have h1 := hI ⟨0, hm⟩
  have h2 : (C.activity k (I.u ⟨0, hm⟩) (I.v ⟨0, hm⟩) : ℝ) ≤ N := by
    exact_mod_cast (activity_le_card C k _ _).trans_eq (Fintype.card_fin N)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  exact le_of_mul_le_mul_right (by linarith : a * N ≤ 1 * N) hNpos

theorem A_nonneg (m : ℕ) : 0 ≤ A m := Real.sSup_nonneg fun _ ha => ha.1

theorem DValues_bddAbove {m : ℕ} (hm : 1 ≤ m) : BddAbove (DValues m) := by
  refine ⟨1, ?_⟩
  rintro a ⟨-, N, C, k, I, hN, hI⟩
  have h1 := hI ⟨0, hm⟩
  have h2 : (((C.marked k (I.u ⟨0, hm⟩)) \ (C.marked k (I.v ⟨0, hm⟩))).card : ℝ) ≤ N := by
    exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin N)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  exact le_of_mul_le_mul_right (by linarith : a * N ≤ 1 * N) hNpos

theorem Dfun_nonneg (m : ℕ) : 0 ≤ Dfun m := Real.sSup_nonneg fun _ ha => ha.1

theorem mem_DValues_of_sub {N m m' : ℕ} (hN : 0 < N) (C : Sweep (Fin N)) (k : ℕ)
    (u v : Fin m → ℝ) (gu : ∀ t, C.Generic (u t)) (gv : ∀ t, C.Generic (v t))
    (hlt : ∀ t, u t < v t) (hdisj : ∀ i j, i < j → v i ≤ u j)
    (S : Finset (Fin m)) (hS : m' ≤ S.card) {b : ℝ} (hb : 0 ≤ b)
    (hdist : ∀ t ∈ S, b * N ≤ ((C.marked k (u t)) \ (C.marked k (v t))).card) :
    b ∈ DValues m' := by
  let e : Fin m' → Fin m := fun i => S.orderEmbOfFin rfl (Fin.castLE hS i)
  have he : ∀ i, e i ∈ S := fun i => S.orderEmbOfFin_mem rfl _
  have hmono : StrictMono e := fun i j hij =>
    (S.orderEmbOfFin rfl).strictMono ((Fin.castLE_lt_castLE_iff hS).2 hij)
  exact ⟨hb, N, C, k,
    { u := fun i => u (e i)
      v := fun i => v (e i)
      gen_u := fun i => gu _
      gen_v := fun i => gv _
      lt := fun i => hlt _
      disj := fun i j hij => hdisj _ _ (hmono hij) }, hN, fun t => hdist _ (he t)⟩

theorem pairs_disjoint {N m : ℕ} (C : Sweep (Fin N)) (k : ℕ) (I : Intervals C m)
    {t t' : Fin m} (htt' : t < t') :
    Disjoint ((C.marked k (I.u t) \ C.marked k (I.v t)) ×ˢ
        (C.marked k (I.v t) \ C.marked k (I.u t)))
      ((C.marked k (I.u t') \ C.marked k (I.v t')) ×ˢ
        (C.marked k (I.v t') \ C.marked k (I.u t'))) := by
  rw [disjoint_left]
  rintro ⟨P, Q⟩ h1 h2
  simp only [mem_product, mem_sdiff] at h1 h2
  obtain ⟨⟨hPu, hPv⟩, hQv, hQu⟩ := h1
  obtain ⟨⟨hPu', -⟩, -, hQu'⟩ := h2
  have e1 : C.val Q (I.u t) < C.val P (I.u t) := lt_of_not_marked C hQu hPu
  have e2 : C.val P (I.v t) < C.val Q (I.v t) := lt_of_not_marked C hPv hQv
  have e3 : C.val Q (I.u t') < C.val P (I.u t') := lt_of_not_marked C hQu' hPu'
  have e4 := val_cross C (I.lt t).le (I.disj t t' htt') e1 e2.le
  linarith

theorem sum_sq_le {N m : ℕ} (C : Sweep (Fin N)) (k : ℕ) (I : Intervals C m) :
    ∑ t, (C.marked k (I.u t) \ C.marked k (I.v t)).card *
      (C.marked k (I.u t) \ C.marked k (I.v t)).card ≤ N * N := by
  have hdisj : ((univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint fun t =>
      (C.marked k (I.u t) \ C.marked k (I.v t)) ×ˢ
        (C.marked k (I.v t) \ C.marked k (I.u t)) := by
    intro t _ t' _ htt'
    rcases lt_or_gt_of_ne htt' with h | h
    · exact pairs_disjoint C k I h
    · exact (pairs_disjoint C k I h).symm
  have h1 := card_biUnion hdisj
  have h2 := card_le_univ (univ.biUnion fun t =>
      (C.marked k (I.u t) \ C.marked k (I.v t)) ×ˢ
        (C.marked k (I.v t) \ C.marked k (I.u t)))
  rw [h1, Fintype.card_prod, Fintype.card_fin] at h2
  calc ∑ t, (C.marked k (I.u t) \ C.marked k (I.v t)).card *
        (C.marked k (I.u t) \ C.marked k (I.v t)).card
      = ∑ t, ((C.marked k (I.u t) \ C.marked k (I.v t)) ×ˢ
          (C.marked k (I.v t) \ C.marked k (I.u t))).card := by
        refine sum_congr rfl fun t _ => ?_
        rw [card_product, card_sdiff_comm C (I.gen_u t) (I.gen_v t)]
    _ ≤ N * N := h2

/-- The numerical para sweep used in the dfun aux estimate. -/
noncomputable def paraSweep (n : ℕ) : Sweep (Fin n) :=
  ⟨fun i => ((i : ℕ) : ℝ), fun i => ((i : ℕ) : ℝ) ^ 2,
    fun _ _ h => Fin.ext (Nat.cast_injective h)⟩
theorem paraSweep_val (n : ℕ) (i : Fin n) (s : ℝ) :
    (paraSweep n).val i s = s * ((i : ℕ) : ℝ) - ((i : ℕ) : ℝ) ^ 2 := rfl

theorem paraSweep_generic (n j : ℕ) : (paraSweep n).Generic (2 * (j : ℝ) + 1 / 2) := by
  intro a b h
  simp only [paraSweep_val] at h
  have h2 : (((a : ℕ) : ℝ) - b) * (2 * j + 1 / 2 - a - b) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact Fin.ext (by exact_mod_cast sub_eq_zero.1 h3)
  · exfalso
    have h4 : ((4 * j + 1 : ℕ) : ℝ) = ((2 * ((a : ℕ) + b) : ℕ) : ℝ) := by
      push_cast
      linarith
    have h5 := Nat.cast_injective h4
    omega

/-- The numerical para intervals used in the dfun aux estimate. -/
noncomputable def paraIntervals (m : ℕ) : Intervals (paraSweep (m + 1)) m where
  u t := 2 * ((t : ℕ) : ℝ) + 1 / 2
  v t := 2 * (((t : ℕ) + 1 : ℕ) : ℝ) + 1 / 2
  gen_u t := paraSweep_generic _ _
  gen_v t := paraSweep_generic _ _
  lt t := by push_cast; linarith
  disj i j hij := by
    have h : (i : ℕ) + 1 ≤ (j : ℕ) := hij
    have h' : (((i : ℕ) + 1 : ℕ) : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h
    linarith

theorem paraIntervals_v (m : ℕ) (t : Fin m) :
    (paraIntervals m).v t = 2 * (((t : ℕ) + 1 : ℕ) : ℝ) + 1 / 2 := rfl

theorem one_le_activity (m : ℕ) (t : Fin m) :
    1 ≤ (paraSweep (m + 1)).activity 1 ((paraIntervals m).u t) ((paraIntervals m).v t) := by
  classical
  unfold Sweep.activity
  apply card_pos.2
  refine ⟨t.castSucc, ?_⟩
  rw [mem_filter]
  refine ⟨mem_univ _, (paraIntervals m).u t, (paraIntervals m).v t, le_rfl,
    ((paraIntervals m).lt t).le, ((paraIntervals m).lt t).le, le_rfl,
    (paraIntervals m).gen_u t, (paraIntervals m).gen_v t, ?_, ?_⟩
  · rw [mem_marked, Nat.lt_one_iff, card_eq_zero, filter_eq_empty_iff]
    intro j _
    simp only [paraIntervals, paraSweep_val, Fin.val_castSucc, not_lt]
    rcases le_or_gt (j : ℕ) (t : ℕ) with h | h
    · have h' : ((j : ℕ) : ℝ) ≤ (t : ℕ) := by exact_mod_cast h
      nlinarith [mul_nonneg (sub_nonneg.2 h')
        (by linarith : (0 : ℝ) ≤ ((t : ℕ) : ℝ) - (j : ℕ) + 1 / 2)]
    · have h' : ((t : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ ((j : ℕ) : ℝ) - (t : ℕ))
        (by linarith : (0 : ℝ) ≤ ((j : ℕ) : ℝ) - (t : ℕ) - 1 / 2)]
  · rw [mem_marked, not_lt]
    have hmem : t.succ ∈ univ.filter fun j => (paraSweep (m + 1)).val t.castSucc
        ((paraIntervals m).v t) < (paraSweep (m + 1)).val j ((paraIntervals m).v t) := by
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rw [paraSweep_val, paraSweep_val, paraIntervals_v, Fin.val_castSucc, Fin.val_succ]
      push_cast
      nlinarith
    exact Nat.one_le_iff_ne_zero.2 (card_ne_zero_of_mem hmem)

end DFunAux

open DFunAux in
theorem one_div_le_A {m : ℕ} (hm : 1 ≤ m) : 1 / ((m : ℝ) + 1) ≤ A m := by
  apply le_csSup (AValues_bddAbove hm)
  refine ⟨by positivity, m + 1, paraSweep (m + 1), 1, paraIntervals m, Nat.succ_pos m,
    fun t => ?_⟩
  have h := one_le_activity m t
  have h' : (1 : ℝ) ≤ ((paraSweep (m + 1)).activity 1 ((paraIntervals m).u t)
      ((paraIntervals m).v t) : ℝ) := by exact_mod_cast h
  have h1 : 1 / ((m : ℝ) + 1) * ((m + 1 : ℕ) : ℝ) = 1 := by
    push_cast
    field_simp
  rw [h1]
  exact h'

open DFunAux in
theorem Dfun_le_A {m : ℕ} (hm : 1 ≤ m) : Dfun m ≤ A m := by
  classical
  apply Real.sSup_le _ (A_nonneg m)
  rintro a ⟨ha0, N, C, k, I, hN, hI⟩
  apply le_csSup (AValues_bddAbove hm)
  refine ⟨ha0, N, C, k, I, hN, fun t => (hI t).trans ?_⟩
  have : (C.marked k (I.u t) \ C.marked k (I.v t)).card ≤ C.activity k (I.u t) (I.v t) := by
    unfold Sweep.activity
    apply card_le_card
    intro P hP
    rw [mem_sdiff] at hP
    rw [mem_filter]
    exact ⟨mem_univ _, I.u t, I.v t, le_rfl, (I.lt t).le, (I.lt t).le, le_rfl, I.gen_u t,
      I.gen_v t, hP.1, hP.2⟩
  exact_mod_cast this

open DFunAux in
theorem A_le_eight_Dfun {m : ℕ} (hm : 1 ≤ m) : A m ≤ 8 * Dfun ((m + 1) / 2) := by
  classical
  have hm' : 1 ≤ (m + 1) / 2 := by omega
  have hD0 : 0 ≤ Dfun ((m + 1) / 2) := Dfun_nonneg _
  apply Real.sSup_le _ (by linarith)
  rintro a ⟨ha0, N, C, k, I, hN, hI⟩
  rcases ha0.eq_or_lt with rfl | ha
  · linarith
  suffices hmem : a / 4 ∈ DValues ((m + 1) / 2) by
    have : a / 4 ≤ Dfun ((m + 1) / 2) := le_csSup (DValues_bddAbove hm') hmem
    linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have haN : 0 ≤ a * N := mul_nonneg ha.le hNpos.le
  have ha4 : 0 ≤ a / 4 := by linarith
  have hsplit : ∀ t, ManyIn C k (I.u t) (I.v t) (a * N / 2) ∨
      ManyOut C k (I.u t) (I.v t) (a * N / 2) :=
    fun t => split_active C k (I.u t) (I.v t) (hI t)
  have hkN : k ≤ Fintype.card (Fin N) := by
    apply le_card_of_activity_pos C (u := I.u ⟨0, hm⟩) (v := I.v ⟨0, hm⟩)
    have h1 := hI ⟨0, hm⟩
    have h2 : (0 : ℝ) < C.activity k (I.u ⟨0, hm⟩) (I.v ⟨0, hm⟩) :=
      lt_of_lt_of_le (mul_pos ha hNpos) h1
    exact_mod_cast h2
  have hcard : m ≤ (univ.filter fun t => ManyIn C k (I.u t) (I.v t) (a * N / 2)).card +
      (univ.filter fun t => ManyOut C k (I.u t) (I.v t) (a * N / 2)).card := by
    have h1 : (univ.filter fun t => ManyIn C k (I.u t) (I.v t) (a * N / 2)) ∪
        (univ.filter fun t => ManyOut C k (I.u t) (I.v t) (a * N / 2)) = univ := by
      ext t
      simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
      exact hsplit t
    have h2 := card_union_le (univ.filter fun t => ManyIn C k (I.u t) (I.v t) (a * N / 2))
      (univ.filter fun t => ManyOut C k (I.u t) (I.v t) (a * N / 2))
    rw [h1, card_univ, Fintype.card_fin] at h2
    exact h2
  by_cases hU : (m + 1) / 2 ≤ (univ.filter fun t => ManyIn C k (I.u t) (I.v t) (a * N / 2)).card
  · refine mem_DValues_of_sub hN C (k + ⌊a * N / 4⌋₊) I.u I.v I.gen_u I.gen_v I.lt I.disj _ hU
      ha4 ?_
    intro t ht
    have ht' : ManyIn C k (I.u t) (I.v t) (a * N / 2) := (mem_filter.1 ht).2
    calc a / 4 * N = a * N / 4 := by ring
      _ ≤ _ := dist_of_manyIn C haN (I.gen_u t) (I.gen_v t) ht'
  · have hM : (m + 1) / 2 ≤
        (univ.filter fun t => ManyOut C k (I.u t) (I.v t) (a * N / 2)).card := by omega
    refine mem_DValues_of_sub hN (negSweep C) (Fintype.card (Fin N) - k + ⌊a * N / 4⌋₊)
      I.u I.v (fun t => negSweep_generic C (I.gen_u t)) (fun t => negSweep_generic C (I.gen_v t))
      I.lt I.disj _ hM ha4 ?_
    intro t ht
    have ht' : ManyOut C k (I.u t) (I.v t) (a * N / 2) := (mem_filter.1 ht).2
    calc a / 4 * N = a * N / 4 := by ring
      _ ≤ _ := dist_of_manyIn (negSweep C) haN (negSweep_generic C (I.gen_u t))
          (negSweep_generic C (I.gen_v t)) (manyOut_neg C (I.gen_u t) hkN ht')

open DFunAux in
theorem Dfun_le_inv_sqrt {m : ℕ} (hm : 1 ≤ m) : Dfun m ≤ 1 / Real.sqrt m := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hsq : 0 < Real.sqrt m := Real.sqrt_pos.2 hmpos
  apply Real.sSup_le _ (by positivity)
  rintro a ⟨ha0, N, C, k, I, hN, hI⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsum := sum_sq_le C k I
  have hsumR : ∑ t, ((C.marked k (I.u t) \ C.marked k (I.v t)).card : ℝ) *
      ((C.marked k (I.u t) \ C.marked k (I.v t)).card : ℝ) ≤ (N : ℝ) * N := by
    exact_mod_cast hsum
  have hlow : ∑ _t : Fin m, (a * N) * (a * N) ≤
      ∑ t, ((C.marked k (I.u t) \ C.marked k (I.v t)).card : ℝ) *
        ((C.marked k (I.u t) \ C.marked k (I.v t)).card : ℝ) := by
    apply sum_le_sum
    intro t _
    have h1 := hI t
    have h0 : 0 ≤ a * N := mul_nonneg ha0 hNpos.le
    exact mul_le_mul h1 h1 h0 (h0.trans h1)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hlow
  have key : (m : ℝ) * a ^ 2 ≤ 1 := by
    have h := hlow.trans hsumR
    have h2 : (m : ℝ) * a ^ 2 * (N * N) ≤ 1 * (N * N) := by nlinarith
    exact le_of_mul_le_mul_right h2 (by positivity)
  rw [le_div_iff₀ hsq]
  have h1 : (a * Real.sqrt m) ^ 2 ≤ 1 := by
    rw [mul_pow, Real.sq_sqrt hmpos.le]
    linarith
  have h2 : 0 ≤ a * Real.sqrt m := mul_nonneg ha0 hsq.le
  nlinarith

end Halving
