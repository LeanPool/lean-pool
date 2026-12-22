/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Flags.TopSets
public import LeanPool.PlanarHalvingLines.Flags.Basic

/-! # Distinct slopes and crossings of generic perturbations -/

@[expose] public section

namespace Halving.Flags

open Finset

variable {N : ℕ}

theorem eq_csl_of_vl_eq {x y : Fin N → ℝ} {a b : Fin N} (hab : x a ≠ x b) {s : ℝ}
    (h : vl x y a s = vl x y b s) : s = csl x y a b := by
  unfold vl at h; unfold csl
  have : x b - x a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  field_simp
  linarith

theorem csl_mem {x y : Fin N → ℝ} {a b : Fin N} (hab : x a ≠ x b) {s1 s2 : ℝ} (h12 : s1 < s2)
    (h1 : vl x y b s1 < vl x y a s1) (h2 : vl x y a s2 ≤ vl x y b s2) :
    s1 < csl x y a b ∧ csl x y a b ≤ s2 := by
  unfold vl at h1 h2
  have hx : x a < x b := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact h
    · exfalso
      nlinarith
  have hpos : 0 < x b - x a := by linarith
  unfold csl
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_le_iff₀ hpos]; nlinarith

section Gen

variable (x y : Fin N → ℝ) (S : Finset ℝ) (hSne : S.Nonempty)

open Classical in
/--
The filtered set `((univ ×ˢ univ).filter (fun p : Fin N × Fin N => p.1 ≠ p.2)).image (fun p
=> csl x y p.1 p.2)` used by `Flags`.
-/
noncomputable def crossSet : Finset ℝ :=
  ((univ ×ˢ univ).filter (fun p : Fin N × Fin N => p.1 ≠ p.2)).image (fun p => csl x y p.1 p.2)

open Classical in
/--
The filtered set `S ∪ (crossSet x y).filter (fun c => S.min' hSne ≤ c ∧ c ≤ S.max' hSne)`
used by `Flags`.
-/
noncomputable def Zset : Finset ℝ :=
  S ∪ (crossSet x y).filter (fun c => S.min' hSne ≤ c ∧ c ≤ S.max' hSne)

open Classical in
/-- The numerical mid set used in the flags estimate. -/
noncomputable def midSet : Finset ℝ :=
  (((Zset x y S hSne) ×ˢ (Zset x y S hSne)).filter
    (fun p => p.1 < p.2 ∧ ∀ z ∈ Zset x y S hSne, ¬(p.1 < z ∧ z < p.2))).image
      (fun p => (p.1 + p.2) / 2)

/-- The st set given by `S ∪ midSet x y S hSne`. -/
noncomputable def stSet : Finset ℝ := S ∪ midSet x y S hSne

variable {x y S hSne}

theorem mem_crossSet {c : ℝ} : c ∈ crossSet x y ↔ ∃ a b, a ≠ b ∧ csl x y a b = c := by
  classical
  unfold crossSet; simp

theorem Zset_sub {z : ℝ} (hz : z ∈ Zset x y S hSne) : S.min' hSne ≤ z ∧ z ≤ S.max' hSne := by
  classical
  unfold Zset at hz
  rcases Finset.mem_union.mp hz with h | h
  · exact ⟨S.min'_le z h, S.le_max' z h⟩
  · exact (Finset.mem_filter.mp h).2

theorem stSet_sub {z : ℝ} (hz : z ∈ stSet x y S hSne) : S.min' hSne ≤ z ∧ z ≤ S.max' hSne := by
  classical
  unfold stSet at hz
  rcases Finset.mem_union.mp hz with h | h
  · exact ⟨S.min'_le z h, S.le_max' z h⟩
  · unfold midSet at h
    obtain ⟨⟨p1, p2⟩, hp, rfl⟩ := Finset.mem_image.mp h
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    have h1 := Zset_sub hp.1.1
    have h2 := Zset_sub hp.1.2
    constructor <;> linarith [hp.2.1]

theorem exists_st_between {c1 c2 : ℝ} (h1 : c1 ∈ Zset x y S hSne) (h2 : c2 ∈ Zset x y S hSne)
    (h : c1 < c2) : ∃ m ∈ stSet x y S hSne, c1 < m ∧ m < c2 := by
  classical
  set G := (Zset x y S hSne).filter (fun z => c1 < z) with hG
  have hGne : G.Nonempty := ⟨c2, Finset.mem_filter.mpr ⟨h2, h⟩⟩
  set z' := G.min' hGne
  have hz'G := G.min'_mem hGne
  rw [Finset.mem_filter] at hz'G
  have hz'c2 : z' ≤ c2 := G.min'_le c2 (Finset.mem_filter.mpr ⟨h2, h⟩)
  refine ⟨(c1 + z') / 2, ?_, by linarith [hz'G.2], by linarith [hz'G.2, hz'c2]⟩
  unfold stSet midSet
  refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(c1, z'), ?_, rfl⟩)
  simp only [Finset.mem_filter, Finset.mem_product]
  refine ⟨⟨h1, hz'G.1⟩, hz'G.2, fun z hz ⟨hz1, hz2⟩ => ?_⟩
  have := G.min'_le z (Finset.mem_filter.mpr ⟨hz, hz1⟩)
  linarith

theorem st_not_cross (hS : ∀ a b, a ≠ b → csl x y a b ∉ S) {s : ℝ}
    (hs : s ∈ stSet x y S hSne) {a b : Fin N} (hab : a ≠ b) : csl x y a b ≠ s := by
  classical
  intro he
  unfold stSet at hs
  rcases Finset.mem_union.mp hs with h | h
  · exact hS a b hab (he ▸ h)
  · unfold midSet at h
    obtain ⟨⟨p1, p2⟩, hp, hpe⟩ := Finset.mem_image.mp h
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    have hsZ : s ∈ Zset x y S hSne := by
      have hb := stSet_sub hs
      unfold Zset
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨mem_crossSet.mpr ⟨a, b, hab, he⟩, hb⟩)
    exact hp.2.2 s hsZ ⟨by simp only at hpe; linarith [hp.2.1],
        by simp only at hpe; linarith [hp.2.1]⟩

end Gen

section Seq

variable (st : Finset ℝ)

/-- The sq given by `if h : j < st.card then st.orderEmbOfFin rfl ⟨j, h⟩ else 0`. -/
noncomputable def sq (j : ℕ) : ℝ := if h : j < st.card then st.orderEmbOfFin rfl ⟨j, h⟩ else 0

variable {st}

theorem sq_mem {j : ℕ} (hj : j < st.card) : sq st j ∈ st := by
  unfold sq; rw [dite_eq_left hj]; exact Finset.orderEmbOfFin_mem _ _ _

theorem sq_lt {i j : ℕ} (hij : i < j) (hj : j < st.card) : sq st i < sq st j := by
  unfold sq
  rw [dite_eq_left (by omega), dite_eq_left hj]
  exact (st.orderEmbOfFin rfl).strictMono (show (⟨i, by omega⟩ : Fin st.card) < ⟨j, hj⟩ from hij)

theorem sq_surj {s : ℝ} (hs : s ∈ st) : ∃ j < st.card, sq st j = s := by
  have : s ∈ Set.range (st.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hs
  obtain ⟨⟨j, hj⟩, he⟩ := this
  exact ⟨j, hj, by unfold sq; rw [dite_eq_left hj]; exact he⟩

theorem sq_consec {j : ℕ} (hj : j + 1 < st.card) {s : ℝ} (hs : s ∈ st) :
    ¬(sq st j < s ∧ s < sq st (j + 1)) := by
  rintro ⟨h1, h2⟩
  obtain ⟨i, hi, rfl⟩ := sq_surj hs
  rcases lt_trichotomy i j with h | h | h
  · exact absurd (sq_lt h (by omega)) (not_lt.mpr h1.le)
  · subst h; exact lt_irrefl _ h1
  · rcases lt_trichotomy i (j + 1) with h' | h' | h'
    · omega
    · subst h'; exact lt_irrefl _ h2
    · exact absurd (sq_lt h' hi) (not_lt.mpr h2.le)

end Seq

section Build

variable {x y : Fin N → ℝ} {S : Finset ℝ} {hSne : S.Nonempty}

theorem unique_cross {j : ℕ} (hj : j + 1 < (stSet x y S hSne).card) {a b a' b' : Fin N}
    (hab : a ≠ b) (hab' : a' ≠ b')
    (h1 : csl x y a b ∈ Set.Ioo (sq (stSet x y S hSne) j) (sq (stSet x y S hSne) (j + 1)))
    (h2 : csl x y a' b' ∈ Set.Ioo (sq (stSet x y S hSne) j) (sq (stSet x y S hSne) (j + 1))) :
    csl x y a b = csl x y a' b' := by
  classical
  have hb0 := stSet_sub (sq_mem (st := stSet x y S hSne) (j := j) (by omega))
  have hb1 := stSet_sub (sq_mem (st := stSet x y S hSne) (j := j + 1) hj)
  have hZ : ∀ c ∈ Set.Ioo (sq (stSet x y S hSne) j) (sq (stSet x y S hSne) (j + 1)),
      c ∈ crossSet x y → c ∈ Zset x y S hSne := by
    intro c hc hcr
    unfold Zset
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hcr,
      by linarith [hc.1, hb0.1], by linarith [hc.2, hb1.2]⟩)
  have hz1 := hZ _ h1 (mem_crossSet.mpr ⟨a, b, hab, rfl⟩)
  have hz2 := hZ _ h2 (mem_crossSet.mpr ⟨a', b', hab', rfl⟩)
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨m, hm, hm1, hm2⟩ := exists_st_between hz1 hz2 h
    exact sq_consec hj hm ⟨h1.1.trans hm1, hm2.trans h2.2⟩
  · obtain ⟨m, hm, hm1, hm2⟩ := exists_st_between hz2 hz1 h
    exact sq_consec hj hm ⟨h2.1.trans hm1, hm2.trans h1.2⟩

theorem exists_stepSys (hN : 0 < N) (hx : Function.Injective x)
    (hpair : ∀ a b a' b', a ≠ b → a' ≠ b' → ¬((a = a' ∧ b = b') ∨ (a = b' ∧ b = a')) →
      csl x y a b ≠ csl x y a' b')
    (hS : ∀ a b, a ≠ b → csl x y a b ∉ S) (k : ℕ) (hk : k ≤ N) :
    ∃ St : StepSys N, St.x = x ∧ St.y = y ∧
      (∀ j ≤ St.T, St.M j = topSet x y k (St.σ j) ∧ GenAt x y (St.σ j) ∧
        St.σ j ∈ stSet x y S hSne) ∧
      (∀ s ∈ S, ∃ j ≤ St.T, St.σ j = s) ∧
      ∀ j < St.T, ∀ a b a' b', a ≠ b → a' ≠ b' →
        csl x y a b ∈ Set.Ioo (St.σ j) (St.σ (j + 1)) →
        csl x y a' b' ∈ Set.Ioo (St.σ j) (St.σ (j + 1)) →
          (a = a' ∧ b = b') ∨ (a = b' ∧ b = a') := by
  classical
  set st := stSet x y S hSne with hst
  have hSst : S ⊆ st := Finset.subset_union_left
  have hcard : 0 < st.card := Finset.card_pos.mpr (hSne.mono hSst)
  set T := st.card - 1 with hT
  set σ := sq st with hσ
  have hσmem : ∀ j ≤ T, σ j ∈ st := fun j hj => sq_mem (by omega)
  have hσlt : ∀ j < T, σ j < σ (j + 1) := fun j hj => sq_lt (by omega) (by omega)
  have hgen : ∀ j ≤ T, GenAt x y (σ j) := by
    intro j hj i i' he
    by_contra hne
    exact st_not_cross hS (hσmem j hj) hne (eq_csl_of_vl_eq (hx.ne hne) he).symm
  choose θ hθ using fun j => exists_sep_top (x := x) (y := y) k (σ j)
  have hM : ∀ j, thrSet x y σ θ j = topSet x y k (σ j) := by
    intro j; ext i; rw [mem_thrSet]; exact ((hθ j i).1).symm
  set Mt : ℕ → Finset (Fin N) := fun j => topSet x y k (σ j) with hMt
  have hcardM : ∀ j ≤ T, (Mt j).card = k := fun j hj => card_topSet (hgen j hj) hk
  have hDcard : ∀ j < T, (Mt (j + 1) \ Mt j).card = (Mt j \ Mt (j + 1)).card := by
    intro j hj
    have h1 := Finset.card_sdiff_add_card_inter (Mt j) (Mt (j + 1))
    have h2 := Finset.card_sdiff_add_card_inter (Mt (j + 1)) (Mt j)
    rw [Finset.inter_comm] at h2
    have := hcardM j (by omega); have := hcardM (j + 1) (by omega)
    omega
  have hswap : ∀ j < T, ∀ a ∈ Mt j \ Mt (j + 1), ∀ b ∈ Mt (j + 1) \ Mt j,
      csl x y a b ∈ Set.Ioo (σ j) (σ (j + 1)) := by
    intro j hj a ha b hb
    rw [Finset.mem_sdiff] at ha hb
    have hab : a ≠ b := fun e => hb.2 (e ▸ ha.1)
    have h1 : vl x y b (σ j) < vl x y a (σ j) := lt_of_not_top hb.2 ha.1
    have h2 : vl x y a (σ (j + 1)) < vl x y b (σ (j + 1)) := lt_of_not_top ha.2 hb.1
    obtain ⟨c1, c2⟩ := csl_mem (hx.ne hab) (hσlt j hj) h1 h2.le
    exact ⟨c1, lt_of_le_of_ne c2 (st_not_cross hS (hσmem (j + 1) (by omega)) hab)⟩
  have huniq : ∀ j < T, ∀ a b a' b', a ≠ b → a' ≠ b' →
      csl x y a b ∈ Set.Ioo (σ j) (σ (j + 1)) → csl x y a' b' ∈ Set.Ioo (σ j) (σ (j + 1)) →
      (a = a' ∧ b = b') ∨ (a = b' ∧ b = a') := by
    intro j hj a b a' b' hab hab' h1 h2
    by_contra hne
    exact hpair a b a' b' hab hab' hne
      (unique_cross (hSne := hSne) (show j + 1 < st.card by omega) hab hab' h1 h2)
  have hD1 : ∀ j < T, ∀ a ∈ Mt j \ Mt (j + 1), ∀ a' ∈ Mt j \ Mt (j + 1), a = a' := by
    intro j hj a ha a' ha'
    obtain ⟨b, hb⟩ : (Mt (j + 1) \ Mt j).Nonempty :=
      Finset.card_pos.mp (by rw [hDcard j hj]; exact Finset.card_pos.mpr ⟨a, ha⟩)
    have hab : a ≠ b := fun e => (Finset.mem_sdiff.mp hb).2 (e ▸ (Finset.mem_sdiff.mp ha).1)
    have ha'b : a' ≠ b := fun e => (Finset.mem_sdiff.mp hb).2 (e ▸ (Finset.mem_sdiff.mp ha').1)
    rcases huniq j hj a b a' b hab ha'b (hswap j hj a ha b hb) (hswap j hj a' ha' b hb) with h | h
    · exact h.1
    · exact absurd h.1 hab
  have hD2 : ∀ j < T, ∀ b ∈ Mt (j + 1) \ Mt j, ∀ b' ∈ Mt (j + 1) \ Mt j, b = b' := by
    intro j hj b hb b' hb'
    obtain ⟨a, ha⟩ : (Mt j \ Mt (j + 1)).Nonempty :=
      Finset.card_pos.mp (by rw [← hDcard j hj]; exact Finset.card_pos.mpr ⟨b, hb⟩)
    have hab : a ≠ b := fun e => (Finset.mem_sdiff.mp hb).2 (e ▸ (Finset.mem_sdiff.mp ha).1)
    have hab' : a ≠ b' := fun e => (Finset.mem_sdiff.mp hb').2 (e ▸ (Finset.mem_sdiff.mp ha).1)
    rcases huniq j hj a b a b' hab hab' (hswap j hj a ha b hb) (hswap j hj a ha b' hb') with h | h
    · exact h.2
    · exact absurd h.1 hab'
  set out : ℕ → Fin N := fun j =>
    if h : (Mt j \ Mt (j + 1)).Nonempty then (Mt j \ Mt (j + 1)).min' h else ⟨0, hN⟩ with hout
  set inn : ℕ → Fin N := fun j =>
    if h : (Mt (j + 1) \ Mt j).Nonempty then (Mt (j + 1) \ Mt j).min' h else ⟨0, hN⟩ with hinn
  have hsub_of_empty : ∀ j < T, ¬(Mt j \ Mt (j + 1)).Nonempty → Mt (j + 1) = Mt j := by
    intro j hj h
    have hsub : Mt j ⊆ Mt (j + 1) := by
      intro i hi
      by_contra hi'
      exact h ⟨i, Finset.mem_sdiff.mpr ⟨hi, hi'⟩⟩
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcardM j (by omega),
      hcardM (j + 1) (by omega)])).symm
  have hex : ∀ j < T, (Mt j \ Mt (j + 1)).Nonempty →
      out j ∈ Mt j \ Mt (j + 1) ∧ inn j ∈ Mt (j + 1) \ Mt j := by
    intro j hj h
    have h2 : (Mt (j + 1) \ Mt j).Nonempty :=
      Finset.card_pos.mp (by rw [hDcard j hj]; exact Finset.card_pos.mpr h)
    simp only [hout, hinn, dite_eq_left h, dite_eq_left h2]
    exact ⟨Finset.min'_mem _ _, Finset.min'_mem _ _⟩
  have hstep : ∀ j < T, thrSet x y σ θ (j + 1) = thrSet x y σ θ j ∨
      (out j ∈ thrSet x y σ θ j ∧ inn j ∉ thrSet x y σ θ j ∧
        thrSet x y σ θ (j + 1) = insert (inn j) ((thrSet x y σ θ j).erase (out j))) := by
    intro j hj
    rw [hM, hM]
    by_cases h1 : (Mt j \ Mt (j + 1)).Nonempty
    · right
      obtain ⟨ha, hb⟩ := hex j hj h1
      rw [Finset.mem_sdiff] at ha hb
      refine ⟨ha.1, hb.2, ?_⟩
      ext i
      rw [Finset.mem_insert, Finset.mem_erase]
      constructor
      · intro hi
        by_cases hij : i ∈ Mt j
        · exact Or.inr ⟨fun e => ha.2 (e ▸ hi), hij⟩
        · exact Or.inl (hD2 j hj i (Finset.mem_sdiff.mpr ⟨hi, hij⟩) (inn j)
            (Finset.mem_sdiff.mpr hb))
      · rintro (rfl | ⟨hne, hi⟩)
        · exact hb.1
        · by_contra hi'
          exact hne (hD1 j hj i (Finset.mem_sdiff.mpr ⟨hi, hi'⟩) (out j) (Finset.mem_sdiff.mpr ha))
    · left; exact hsub_of_empty j hj h1
  have hsep : ∀ j < T, thrSet x y σ θ (j + 1) ≠ thrSet x y σ θ j →
      ∀ s ∈ Set.Icc (σ j) (σ (j + 1)), ∀ i,
        (i ∈ thrSet x y σ θ j → i ∈ thrSet x y σ θ (j + 1) →
          min (s * x (out j) - y (out j)) (s * x (inn j) - y (inn j)) < s * x i - y i) ∧
        (i ∉ thrSet x y σ θ j → i ∉ thrSet x y σ θ (j + 1) →
          s * x i - y i < max (s * x (out j) - y (out j)) (s * x (inn j) - y (inn j))) := by
    intro j hj hne s hs i
    rw [hM, hM] at hne ⊢
    have h1 : (Mt j \ Mt (j + 1)).Nonempty := by
      by_contra h; exact hne (hsub_of_empty j hj h)
    obtain ⟨ha, hb⟩ := hex j hj h1
    have hsw := hswap j hj _ ha _ hb
    rw [Finset.mem_sdiff] at ha hb
    have hab : out j ≠ inn j := fun e => hb.2 (e ▸ ha.1)
    constructor
    · intro hi1 hi2
      have hib : i ≠ inn j := fun e => hb.2 (e ▸ hi1)
      have hlt : vl x y (inn j) s < vl x y i s := by
        by_contra hc
        push Not at hc
        have h0 : vl x y (inn j) (σ j) < vl x y i (σ j) := lt_of_not_top hb.2 hi1
        have hsj : σ j < s := by
          rcases eq_or_lt_of_le hs.1 with e | e
          · rw [← e] at hc; linarith
          · exact e
        obtain ⟨c1, c2⟩ := csl_mem (hx.ne hib) hsj h0 hc
        have hc3 : csl x y i (inn j) ∈ Set.Ioo (σ j) (σ (j + 1)) :=
          ⟨c1, lt_of_le_of_ne (c2.trans hs.2) (st_not_cross hS (hσmem (j + 1) (by omega)) hib)⟩
        rcases huniq j hj i (inn j) (out j) (inn j) hib hab hc3 hsw with h | h
        · exact ha.2 (h.1 ▸ hi2)
        · exact hib h.1
      have : min (vl x y (out j) s) (vl x y (inn j) s) < vl x y i s :=
        lt_of_le_of_lt (min_le_right _ _) hlt
      exact this
    · intro hi1 hi2
      have hai : out j ≠ i := fun e => hi1 (e ▸ ha.1)
      have hlt : vl x y i s < vl x y (out j) s := by
        by_contra hc
        push Not at hc
        have h0 : vl x y i (σ j) < vl x y (out j) (σ j) := lt_of_not_top hi1 ha.1
        have hsj : σ j < s := by
          rcases eq_or_lt_of_le hs.1 with e | e
          · rw [← e] at hc; linarith
          · exact e
        obtain ⟨c1, c2⟩ := csl_mem (hx.ne hai) hsj h0 hc
        have hc3 : csl x y (out j) i ∈ Set.Ioo (σ j) (σ (j + 1)) :=
          ⟨c1, lt_of_le_of_ne (c2.trans hs.2) (st_not_cross hS (hσmem (j + 1) (by omega)) hai)⟩
        rcases huniq j hj (out j) i (out j) (inn j) hai hab hc3 hsw with h | h
        · exact hi2 (h.2 ▸ hb.1)
        · exact hab h.1
      have : vl x y i s < max (vl x y (out j) s) (vl x y (inn j) s) :=
        lt_of_lt_of_le hlt (le_max_left _ _)
      exact this
  have hthr : IsThr x y σ θ 0 T :=
    { mono := fun j _ hj => hσlt j hj
      noTie := fun j _ hj i => (hθ j i).2
      rank := fun j _ hj => by rw [hM, hM, hcardM j hj, hcardM 0 (Nat.zero_le _)] }
  refine ⟨StepSys.mk x y T σ θ out inn hx hthr hstep hsep, rfl, rfl, ?_, ?_, huniq⟩
  · intro j hj
    exact ⟨hM j, hgen j hj, hσmem j hj⟩
  · intro s hs
    obtain ⟨j, hj, he⟩ := sq_surj (hSst hs)
    exact ⟨j, by change j ≤ T; omega, he⟩

end Build

end Halving.Flags
