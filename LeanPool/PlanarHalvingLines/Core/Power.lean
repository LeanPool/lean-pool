/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import Mathlib.Analysis.PSeries
public import LeanPool.PlanarHalvingLines.Core.DExp

/-! # Sweep activity under restriction and composition -/

@[expose] public section

namespace Halving

open Finset

namespace TSys

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

omit [DecidableEq ι] in
theorem act_nonneg (T : TSys ι n) (hv : T.Valid) (t₀ t₁ : Fin n) : 0 ≤ T.act t₀ t₁ :=
  Finset.sum_nonneg fun i _ => hv.hμ i

omit [Fintype ι] [DecidableEq ι] in
theorem activeOn_mono (T : TSys ι n) {t₀ t₁ u₀ u₁ : Fin n} (h₀ : t₀ ≤ u₀) (h₁ : u₁ ≤ t₁)
    {i : ι} (h : T.ActiveOn u₀ u₁ i) : T.ActiveOn t₀ t₁ i := by
  obtain ⟨t, t', h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨t, t', h₀.trans h1, h2.trans h₁, h₀.trans h3, h4.trans h₁, h5, h6⟩

/--
The st map given by `⟨t₀.val + k.val, by have := k.isLt; have := t₁.isLt; have := t₀.isLt;
omega⟩`.
-/
def stMap (t₀ t₁ : Fin n) (k : Fin (t₁.val - t₀.val + 1)) : Fin n :=
  ⟨t₀.val + k.val, by have := k.isLt; have := t₁.isLt; have := t₀.isLt; omega⟩

theorem stMap_strictMono (t₀ t₁ : Fin n) : StrictMono (stMap t₀ t₁) := by
  intro k k' h
  simp only [stMap, Fin.lt_def] at h ⊢
  omega

open Classical in
/-- The restr data in the tsys construction. -/
noncomputable def restr (T : TSys ι n) (t₀ t₁ : Fin n) : TSys ι (t₁.val - t₀.val + 1) where
  x := T.x
  y := T.y
  μ := fun i => if T.ActiveOn t₀ t₁ i then T.μ i else 0
  s := fun k => T.s (stMap t₀ t₁ k)
  a := fun k => T.a (stMap t₀ t₁ k)

omit [Fintype ι] [DecidableEq ι] in
theorem restr_Mk (T : TSys ι n) (t₀ t₁ : Fin n) (k : Fin (t₁.val - t₀.val + 1)) (i : ι) :
    (T.restr t₀ t₁).Mk k i ↔ T.Mk (stMap t₀ t₁ k) i := Iff.rfl

omit [Fintype ι] [DecidableEq ι] in
theorem restr_activeOn (T : TSys ι n) (t₀ t₁ : Fin n) (k₀ k₁ : Fin (t₁.val - t₀.val + 1))
    (i : ι) : (T.restr t₀ t₁).ActiveOn k₀ k₁ i ↔ T.ActiveOn (stMap t₀ t₁ k₀)
        (stMap t₀ t₁ k₁) i := by
  have hm := (stMap_strictMono t₀ t₁).monotone
  constructor
  · rintro ⟨t, t', h1, h2, h3, h4, h5, h6⟩
    exact ⟨_, _, hm h1, hm h2, hm h3, hm h4, h5, h6⟩
  · rintro ⟨t, t', h1, h2, h3, h4, h5, h6⟩
    have hk₁ := k₁.isLt
    simp only [stMap, Fin.le_def] at h1 h2 h3 h4
    refine ⟨⟨t.val - t₀.val, by omega⟩, ⟨t'.val - t₀.val, by omega⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Fin.le_def]; omega
    · simp only [Fin.le_def]; omega
    · simp only [Fin.le_def]; omega
    · simp only [Fin.le_def]; omega
    · rw [restr_Mk]
      have : stMap t₀ t₁ ⟨t.val - t₀.val, by omega⟩ = t := by
        ext; simp only [stMap]; omega
      rw [this]; exact h5
    · rw [restr_Mk]
      have : stMap t₀ t₁ ⟨t'.val - t₀.val, by omega⟩ = t' := by
        ext; simp only [stMap]; omega
      rw [this]; exact h6

omit [Fintype ι] [DecidableEq ι] in
theorem restr_valid (T : TSys ι n) (hv : T.Valid) (t₀ t₁ : Fin n) : (T.restr t₀ t₁).Valid where
  hx := hv.hx
  hs := hv.hs.comp (stMap_strictMono t₀ t₁)
  hμ := fun i => by
    simp only [restr]
    split_ifs
    · exact hv.hμ i
    · exact le_rfl

omit [Fintype ι] [DecidableEq ι] in
theorem restr_rat (T : TSys ι n) (hrat : T.Rat) (t₀ t₁ : Fin n) : (T.restr t₀ t₁).Rat := by
  intro i
  simp only [restr]
  split_ifs
  · exact hrat i
  · exact ⟨0, by simp⟩

omit [DecidableEq ι] in
open Classical in
theorem inactive_marked_const (T : TSys ι n) {t₀ t₁ t : Fin n} (h₀ : t₀ ≤ t) (h₁ : t ≤ t₁) :
    ∑ i ∈ T.markedSet t, (if T.ActiveOn t₀ t₁ i then 0 else T.μ i) =
      ∑ i ∈ T.markedSet t₀, (if T.ActiveOn t₀ t₁ i then 0 else T.μ i) := by
  classical
  simp only [markedSet, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases ha : T.ActiveOn t₀ t₁ i
  · simp [ha]
  · have hiff : T.Mk t i ↔ T.Mk t₀ i := by
      constructor
      · intro hm
        by_contra hn
        exact ha ⟨t, t₀, h₀, h₁, le_rfl, h₀.trans h₁, hm, hn⟩
      · intro hm
        by_contra hn
        exact ha ⟨t₀, t, le_rfl, h₀.trans h₁, h₀, h₁, hm, hn⟩
    by_cases hm : T.Mk t i
    · simp [ha, hm, hiff.1 hm]
    · simp [hm, mt hiff.2 hm]

omit [DecidableEq ι] in
open Classical in
theorem restr_mass_marked (T : TSys ι n) (t₀ t₁ : Fin n) (k : Fin (t₁.val - t₀.val + 1)) :
    (T.restr t₀ t₁).mass ((T.restr t₀ t₁).markedSet k) =
      T.mass (T.markedSet (stMap t₀ t₁ k)) -
        ∑ i ∈ T.markedSet (stMap t₀ t₁ k), (if T.ActiveOn t₀ t₁ i then 0 else T.μ i) := by
  classical
  rw [eq_sub_iff_add_eq]
  simp only [mass, markedSet, restr_Mk, ← Finset.sum_add_distrib]
  refine Finset.sum_congr ?_ fun i _ => ?_
  · rfl
  · simp only [restr]
    split_ifs <;> simp

omit [DecidableEq ι] in
theorem restr_fixedRank (T : TSys ι n) (hrank : T.FixedRank) {t₀ t₁ : Fin n} (h : t₀ ≤ t₁) :
    (T.restr t₀ t₁).FixedRank := by
  intro k k'
  have hin : ∀ k : Fin (t₁.val - t₀.val + 1), t₀ ≤ stMap t₀ t₁ k ∧ stMap t₀ t₁ k ≤ t₁ := by
    intro k
    have := k.isLt
    simp only [stMap, Fin.le_def]
    rw [Fin.le_def] at h
    omega
  rw [restr_mass_marked, restr_mass_marked, hrank (stMap t₀ t₁ k) (stMap t₀ t₁ k'),
    inactive_marked_const T (hin k).1 (hin k).2, inactive_marked_const T (hin k').1 (hin k').2]

omit [DecidableEq ι] in
theorem restr_act (T : TSys ι n) {t₀ t₁ : Fin n} (h : t₀ ≤ t₁) (k₀ k₁ : Fin (t₁.val - t₀.val + 1)) :
    (T.restr t₀ t₁).act k₀ k₁ = T.act (stMap t₀ t₁ k₀) (stMap t₀ t₁ k₁) := by
  classical
  have h₀ : t₀ ≤ stMap t₀ t₁ k₀ := by
    simp only [stMap, Fin.le_def]; omega
  have h₁ : stMap t₀ t₁ k₁ ≤ t₁ := by
    have := k₁.isLt
    simp only [stMap, Fin.le_def]
    rw [Fin.le_def] at h
    omega
  simp only [act, mass, Finset.sum_filter, restr_activeOn]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases ha : T.ActiveOn (stMap t₀ t₁ k₀) (stMap t₀ t₁ k₁) i
  · have ha' := T.activeOn_mono h₀ h₁ ha
    simp [ha, restr, ha']
  · simp [ha]

omit [DecidableEq ι] in
theorem restr_mass_univ (T : TSys ι n) (t₀ t₁ : Fin n) :
    (T.restr t₀ t₁).mass univ = T.act t₀ t₁ := by
  classical
  simp only [mass, act, Finset.sum_filter, restr]

omit [DecidableEq ι] in
theorem exists_act_le_A_act (T : TSys ι n) (hv : T.Valid) (hrat : T.Rat) (hrank : T.FixedRank)
    {l : ℕ} (hl : 1 ≤ l) (I : SIntervals n l) {t₀ t₁ : Fin n} (hin : Inside I t₀ t₁) :
    ∃ j, T.act (I.t₀ j) (I.t₁ j) ≤ A l * T.act t₀ t₁ := by
  classical
  have h01 : t₀ ≤ t₁ :=
    (hin ⟨0, hl⟩).1.trans ((I.le ⟨0, hl⟩).trans (hin ⟨0, hl⟩).2)
  have hlt : ∀ j, (I.t₁ j).val - t₀.val < t₁.val - t₀.val + 1 := by
    intro j
    have := (hin j).2
    rw [Fin.le_def] at this
    omega
  have hlt' : ∀ j, (I.t₀ j).val - t₀.val < t₁.val - t₀.val + 1 := by
    intro j
    have := (hin j).2
    have := I.le j
    rw [Fin.le_def] at *
    omega
  let I' : SIntervals (t₁.val - t₀.val + 1) l :=
    { t₀ := fun j => ⟨(I.t₀ j).val - t₀.val, hlt' j⟩
      t₁ := fun j => ⟨(I.t₁ j).val - t₀.val, hlt j⟩
      le := fun j => by
        have := I.le j
        simp only [Fin.le_def] at this ⊢
        omega
      disj := fun j j' hjj' => by
        have := I.disj j j' hjj'
        simp only [Fin.le_def] at this ⊢
        omega }
  have e₀ : ∀ j, stMap t₀ t₁ (I'.t₀ j) = I.t₀ j := by
    intro j
    have := (hin j).1
    rw [Fin.le_def] at this
    ext
    simp only [stMap, I']
    omega
  have e₁ : ∀ j, stMap t₀ t₁ (I'.t₁ j) = I.t₁ j := by
    intro j
    have := (hin j).1
    have := I.le j
    rw [Fin.le_def] at *
    ext
    simp only [stMap, I']
    omega
  obtain ⟨j, hj⟩ := (T.restr t₀ t₁).exists_act_le_A (T.restr_valid hv t₀ t₁)
    (T.restr_rat hrat t₀ t₁) (T.restr_fixedRank hrank h01) hl I'
  refine ⟨j, ?_⟩
  rw [restr_act T h01, e₀, e₁, restr_mass_univ] at hj
  exact hj

omit [DecidableEq ι] in
theorem exists_mem_act_le_A_act (T : TSys ι n) (hv : T.Valid) (hrat : T.Rat)
    (hrank : T.FixedRank) {l : ℕ} (I : SIntervals n l) {t₀ t₁ : Fin n} (hin : Inside I t₀ t₁)
    (S : Finset (Fin l)) (hS : S.Nonempty) :
    ∃ j ∈ S, T.act (I.t₀ j) (I.t₁ j) ≤ A S.card * T.act t₀ t₁ := by
  classical
  let e := S.orderEmbOfFin rfl
  let I' : SIntervals n S.card :=
    { t₀ := fun k => I.t₀ (e k)
      t₁ := fun k => I.t₁ (e k)
      le := fun k => I.le (e k)
      disj := fun k k' h => I.disj (e k) (e k') (e.strictMono h) }
  have hin' : Inside I' t₀ t₁ := fun k => hin (e k)
  obtain ⟨k, hk⟩ := T.exists_act_le_A_act hv hrat hrank (Finset.card_pos.2 hS) I' hin'
  exact ⟨e k, S.orderEmbOfFin_mem rfl k, hk⟩

end TSys

theorem sum_act_rpow_le {q : ℝ} (hq : 1 / dExp < q) :
    ∃ Cq : ℝ, 0 < Cq ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (T : TSys ι n),
      T.Valid → T.Rat → T.FixedRank → ∀ {l : ℕ} (I : SIntervals n l) {t₀ t₁ : Fin n},
      TSys.Inside I t₀ t₁ →
      ∑ j, T.act (I.t₀ j) (I.t₁ j) ^ q ≤ Cq * T.act t₀ t₁ ^ q := by
  have hd : 0 < dExp := lt_of_lt_of_le (by norm_num) half_le_dExp
  have hq1 : 1 ≤ 1 / dExp := by
    rw [le_div_iff₀ hd]; linarith [dExp_le_one]
  have hq0 : 0 < q := by linarith
  have hqd : 1 / q < dExp := by
    rw [div_lt_iff₀ hq0]
    rw [div_lt_iff₀ hd] at hq
    linarith
  set δ := (dExp - 1 / q) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  obtain ⟨C, hC, hA⟩ := A_le_rpow_of_lt_dExp hδ0
  set e := dExp - δ with he
  have heq : 1 < e * q := by
    have : 1 / q < e := by rw [he, hδ]; linarith
    rw [div_lt_iff₀ hq0] at this
    linarith
  set f : ℕ → ℝ := fun r => (r : ℝ) ^ (-e * q) with hf
  have hfs : Summable f := Real.summable_nat_rpow.2 (by linarith)
  have hf0 : ∀ r, 0 ≤ f r := fun r => Real.rpow_nonneg (Nat.cast_nonneg r) _
  refine ⟨C ^ q * (1 + ∑' r, f r), ?_, ?_⟩
  · have : 0 ≤ ∑' r, f r := tsum_nonneg hf0
    exact mul_pos (Real.rpow_pos_of_pos hC q) (by linarith)
  intro ι _ _ n T hv hrat hrank l I t₀ t₁ hin
  classical
  set s : Fin l → ℝ := fun j => T.act (I.t₀ j) (I.t₁ j) with hs
  set S : Fin l → Finset (Fin l) := fun j =>
    univ.filter (fun j' => s j < s j' ∨ (s j' = s j ∧ j' ≤ j)) with hSdef
  set r : Fin l → ℕ := fun j => (S j).card with hr
  have hmemS : ∀ j, j ∈ S j := fun j => by simp [hSdef]
  have hlt : ∀ j j', (s j' < s j ∨ (s j = s j' ∧ j < j')) → r j < r j' := by
    intro j j' hjj'
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨j', hmemS j', ?_⟩
      simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and]
      rintro (h | ⟨h1, h2⟩)
      · rcases hjj' with h' | ⟨h1', _⟩ <;> linarith
      · rcases hjj' with h' | ⟨_, h2'⟩
        · linarith
        · exact absurd h2 (not_le.2 h2')
    · intro k hk
      simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      rcases hk with h | ⟨h1, h2⟩ <;> rcases hjj' with h' | ⟨h1', h2'⟩
      · left; linarith
      · left; linarith
      · left; linarith
      · right; exact ⟨by linarith, h2.trans h2'.le⟩
  have hinj : ∀ j ∈ (univ : Finset (Fin l)), ∀ j' ∈ (univ : Finset (Fin l)),
      r j = r j' → j = j' := by
    intro j _ j' _ hrr
    by_contra hne
    rcases lt_trichotomy (s j) (s j') with h | h | h
    · exact absurd hrr (hlt j' j (Or.inl h)).ne'
    · rcases lt_or_gt_of_ne hne with h' | h'
      · exact absurd hrr (hlt j j' (Or.inr ⟨h, h'⟩)).ne
      · exact absurd hrr (hlt j' j (Or.inr ⟨h.symm, h'⟩)).ne'
    · exact absurd hrr (hlt j j' (Or.inl h)).ne
  have hs0 : ∀ j, 0 ≤ s j := fun j => T.act_nonneg hv _ _
  have hst0 : 0 ≤ T.act t₀ t₁ := T.act_nonneg hv _ _
  have hone : ∀ j, s j ^ q ≤ C ^ q * f (r j) * T.act t₀ t₁ ^ q := by
    intro j
    obtain ⟨j', hj'S, hj'⟩ :=
      T.exists_mem_act_le_A_act hv hrat hrank I hin (S j) ⟨j, hmemS j⟩
    have hsj : s j ≤ s j' := by
      simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and] at hj'S
      rcases hj'S with h | ⟨h, _⟩
      · exact h.le
      · exact h.ge
    have hr1 : 1 ≤ r j := Finset.card_pos.2 ⟨j, hmemS j⟩
    have hAr := hA (r j) hr1
    have hb : s j ≤ C * (r j : ℝ) ^ (-e) * T.act t₀ t₁ :=
      hsj.trans (hj'.trans (mul_le_mul_of_nonneg_right hAr hst0))
    have hrp : 0 ≤ (r j : ℝ) ^ (-e) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    calc s j ^ q ≤ (C * (r j : ℝ) ^ (-e) * T.act t₀ t₁) ^ q :=
          Real.rpow_le_rpow (hs0 j) hb hq0.le
      _ = C ^ q * ((r j : ℝ) ^ (-e)) ^ q * T.act t₀ t₁ ^ q := by
          rw [Real.mul_rpow (mul_nonneg hC.le hrp) hst0, Real.mul_rpow hC.le hrp]
      _ = C ^ q * f (r j) * T.act t₀ t₁ ^ q := by
          rw [hf, ← Real.rpow_mul (Nat.cast_nonneg _)]
  calc ∑ j, T.act (I.t₀ j) (I.t₁ j) ^ q = ∑ j, s j ^ q := rfl
    _ ≤ ∑ j, C ^ q * f (r j) * T.act t₀ t₁ ^ q := Finset.sum_le_sum fun j _ => hone j
    _ = C ^ q * (∑ j, f (r j)) * T.act t₀ t₁ ^ q := by
        rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ C ^ q * (1 + ∑' r, f r) * T.act t₀ t₁ ^ q := by
        have hsum : ∑ j, f (r j) ≤ ∑' r, f r := by
          rw [← Finset.sum_image hinj]
          exact hfs.sum_le_tsum _ (fun i _ => hf0 i)
        have hCq : 0 ≤ C ^ q := Real.rpow_nonneg hC.le q
        have hpow : 0 ≤ T.act t₀ t₁ ^ q := Real.rpow_nonneg hst0 q
        gcongr
        linarith

end Halving
