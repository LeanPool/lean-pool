/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Flags.Critical
public import LeanPool.PlanarHalvingLines.SlopeTree.Config
public import LeanPool.PlanarHalvingLines.Forks

/-! # Activity on nodes of the slope tree -/

@[expose] public section

namespace Halving.SlopeTreeGeom

open Finset
open Halving.Flags Halving.Forks Halving.SlopeTree

section Act

variable {N : ℕ} (F : FlagSetup N)

open Classical in
/--
The filtered set `(range (F.T + 1)).filter fun j => x ≤ F.σ j ∧ F.σ j ≤ y` used by
`SlopeTreeGeom`.
-/
noncomputable def St (x y : ℝ) : Finset ℕ :=
  (range (F.T + 1)).filter fun j => x ≤ F.σ j ∧ F.σ j ≤ y

open Classical in
/--
The filtered set `univ.filter fun i => ∃ j ∈ St F x y, ∃ j' ∈ St F x y, i ∈ F.M j ∧ i ∉ F.M
j'` used by `SlopeTreeGeom`.
-/
noncomputable def actSet (x y : ℝ) : Finset (Fin N) :=
  univ.filter fun i => ∃ j ∈ St F x y, ∃ j' ∈ St F x y, i ∈ F.M j ∧ i ∉ F.M j'
/-- The activity f given by `((actSet F x y).card : ℝ) / N`. -/
noncomputable def actF (x y : ℝ) : ℝ := ((actSet F x y).card : ℝ) / N

theorem mem_St {x y : ℝ} {j : ℕ} : j ∈ St F x y ↔ j ≤ F.T ∧ x ≤ F.σ j ∧ F.σ j ≤ y := by
  unfold St
  rw [mem_filter, mem_range, Nat.lt_succ_iff]

theorem mem_actSet {x y : ℝ} {i : Fin N} :
    i ∈ actSet F x y ↔ ∃ j ∈ St F x y, ∃ j' ∈ St F x y, i ∈ F.M j ∧ i ∉ F.M j' := by
  unfold actSet
  rw [mem_filter]
  simp only [mem_univ, true_and]

theorem σ_le_iff {a b : ℕ} (ha : a ≤ F.T) (hb : b ≤ F.T) : F.σ a ≤ F.σ b ↔ a ≤ b := by
  constructor
  · intro h
    by_contra h'
    have := F.σ_lt_σ (not_le.1 h') ha
    linarith
  · intro h
    exact F.σ_le_σ h hb

theorem σ_inj {a b : ℕ} (ha : a ≤ F.T) (hb : b ≤ F.T) (h : F.σ a = F.σ b) : a = b :=
  le_antisymm ((σ_le_iff F ha hb).1 h.le) ((σ_le_iff F hb ha).1 h.ge)

theorem St_mono {x y x' y' : ℝ} (hx : x' ≤ x) (hy : y ≤ y') : St F x y ⊆ St F x' y' := by
  intro j hj
  rw [mem_St] at hj ⊢
  exact ⟨hj.1, hx.trans hj.2.1, hj.2.2.trans hy⟩

theorem actSet_mono {x y x' y' : ℝ} (hx : x' ≤ x) (hy : y ≤ y') :
    actSet F x y ⊆ actSet F x' y' := by
  intro i hi
  rw [mem_actSet] at hi ⊢
  obtain ⟨j, hj, j', hj', h1, h2⟩ := hi
  exact ⟨j, St_mono F hx hy hj, j', St_mono F hx hy hj', h1, h2⟩

theorem St_eq_Icc {x y : ℝ} (h : (St F x y).Nonempty) :
    St F x y = Icc ((St F x y).min' h) ((St F x y).max' h) := by
  ext j
  rw [mem_Icc]
  constructor
  · intro hj
    exact ⟨(St F x y).min'_le j hj, (St F x y).le_max' j hj⟩
  · rintro ⟨h1, h2⟩
    have hmin := (mem_St F).1 ((St F x y).min'_mem h)
    have hmax := (mem_St F).1 ((St F x y).max'_mem h)
    rw [mem_St]
    refine ⟨h2.trans hmax.1, hmin.2.1.trans (F.σ_le_σ h1 (h2.trans hmax.1)),
      (F.σ_le_σ h2 hmax.1).trans hmax.2.2⟩

theorem actSet_card_eq {x y : ℝ} (h : (St F x y).Nonempty) :
    (actSet F x y).card =
      blockAct F.x F.y F.σ F.θ ((St F x y).min' h) ((St F x y).max' h) := by
  have hS := St_eq_Icc F h
  unfold blockAct
  congr 1
  ext i
  rw [mem_actSet]
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, j', hj', h1, h2⟩
    rw [hS] at hj hj'
    exact ⟨j, hj, j', hj', h1, h2⟩
  · rintro ⟨j, hj, j', hj', h1, h2⟩
    rw [← hS] at hj hj'
    exact ⟨j, hj, j', hj', h1, h2⟩

theorem isThr_sub {a b : ℕ} (hb : b ≤ F.T) : IsThr F.x F.y F.σ F.θ a b where
  mono := fun j _ hj => F.thr.mono j (Nat.zero_le _) (by omega)
  noTie := fun j _ hj i => F.thr.noTie j (Nat.zero_le _) (by omega) i
  rank := fun j ha hj => by
    rw [F.thr.rank j (Nat.zero_le _) (by omega), F.thr.rank a (Nat.zero_le _) (by omega)]

theorem actF_nonneg (x y : ℝ) : 0 ≤ actF F x y := by
  unfold actF
  positivity

theorem actF_le_one (x y : ℝ) : actF F x y ≤ 1 := by
  unfold actF
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp
  · rw [div_le_one (by exact_mod_cast hN)]
    have := (actSet F x y).card_le_univ
    rw [Fintype.card_fin] at this
    exact_mod_cast this

theorem actF_mono (x y x' y' : ℝ) (hx : x' ≤ x) (hy : y ≤ y') : actF F x y ≤ actF F x' y' := by
  unfold actF
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card (actSet_mono F hx hy)

theorem actF_eq_zero {x y : ℝ} (h : ¬ (St F x y).Nonempty) : actF F x y = 0 := by
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have : actSet F x y = ∅ := by
    ext i
    rw [mem_actSet, h]
    simp
  unfold actF
  rw [this]
  simp

theorem actF_itv {t : ℕ} (ht : t < F.m) : 2 * F.b ≤ actF F (F.σ (F.u t)) (F.σ (F.v t)) := by
  have huT := u_le_T F ht
  have hvT := F.vT t ht
  have huv := (F.uv t ht).le
  have hu : F.u t ∈ St F (F.σ (F.u t)) (F.σ (F.v t)) :=
    (mem_St F).2 ⟨huT, le_rfl, F.σ_le_σ huv hvT⟩
  have hv : F.v t ∈ St F (F.σ (F.u t)) (F.σ (F.v t)) :=
    (mem_St F).2 ⟨hvT, F.σ_le_σ huv hvT, le_rfl⟩
  have hsub : F.L t ∪ F.G t ⊆ actSet F (F.σ (F.u t)) (F.σ (F.v t)) := by
    intro i hi
    rw [mem_actSet]
    rcases mem_union.1 hi with h | h
    · unfold FlagSetup.L at h
      rw [mem_sdiff] at h
      exact ⟨F.u t, hu, F.v t, hv, h.1, h.2⟩
    · unfold FlagSetup.G at h
      rw [mem_sdiff] at h
      exact ⟨F.v t, hv, F.u t, hu, h.1, h.2⟩
  have hdisj : Disjoint (F.L t) (F.G t) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    unfold FlagSetup.L at h1
    unfold FlagSetup.G at h2
    exact (mem_sdiff.1 h2).2 (mem_sdiff.1 h1).1
  have hcard : 2 * F.c ≤ (actSet F (F.σ (F.u t)) (F.σ (F.v t))).card := by
    have := card_le_card hsub
    rw [card_union_of_disjoint hdisj, F.card_L ht, F.card_G ht] at this
    omega
  unfold actF FlagSetup.b
  rw [mul_div_assoc']
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast hcard

end Act

/--
The ca eq2 1 given by `if h : 1 / dExp < q then Classical.choose (prop_eq2_1_dExp q h) else
0`.
-/
noncomputable def CA_eq2_1 (q : ℝ) : ℝ :=
  if h : 1 / dExp < q then Classical.choose (prop_eq2_1_dExp q h) else 0

section HEq2_1

variable {N : ℕ} (F : FlagSetup N)

theorem actF_h_eq2_1 {q : ℝ} (hq : 1 / dExp < q) (κ : Type) (s : Finset κ) (J : κ → ℝ × ℝ) (x y : ℝ)
    (hin : ∀ i ∈ s, x ≤ (J i).1 ∧ (J i).1 ≤ (J i).2 ∧ (J i).2 ≤ y)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (J i).2 ≤ (J j).1 ∨ (J j).2 ≤ (J i).1) :
    ∑ i ∈ s, actF F (J i).1 (J i).2 ^ q ≤ CA_eq2_1 q * actF F x y ^ q := by
  classical
  have hd0 : 0 < dExp := lt_of_lt_of_le (by norm_num) half_le_dExp
  have hq1 : 1 ≤ 1 / dExp := by rw [le_div_iff₀ hd0]; linarith [dExp_le_one]
  have hq0 : 0 < q := by linarith
  have eCA : CA_eq2_1 q = Classical.choose (prop_eq2_1_dExp q hq) := dite_eq_left hq
  obtain ⟨hC0, hP⟩ := Classical.choose_spec (prop_eq2_1_dExp q hq)
  rw [eCA]
  set C := Classical.choose (prop_eq2_1_dExp q hq)
  have hRHS : 0 ≤ C * actF F x y ^ q :=
    mul_nonneg hC0 (Real.rpow_nonneg (actF_nonneg F x y) q)
  set s' := s.filter fun i => (St F (J i).1 (J i).2).Nonempty with hs'
  have hsum : ∑ i ∈ s, actF F (J i).1 (J i).2 ^ q = ∑ i ∈ s', actF F (J i).1 (J i).2 ^ q := by
    rw [hs', Finset.sum_filter_of_ne]
    intro i _ hne
    by_contra h
    rw [actF_eq_zero F h, Real.zero_rpow hq0.ne'] at hne
    exact hne rfl
  rw [hsum]
  rcases s'.eq_empty_or_nonempty with hse | ⟨i0, hi0⟩
  · rw [hse, Finset.sum_empty]
    exact hRHS
  have hi0' := (mem_filter.1 hi0)
  have hSt0 : (St F x y).Nonempty := by
    obtain ⟨j, hj⟩ := hi0'.2
    exact ⟨j, St_mono F (hin i0 hi0'.1).1 (hin i0 hi0'.1).2.2 hj⟩
  set a := (St F x y).min' hSt0
  set b := (St F x y).max' hSt0
  have hbT : b ≤ F.T := ((mem_St F).1 ((St F x y).max'_mem hSt0)).1
  have hne : ∀ i : s', (St F (J i).1 (J i).2).Nonempty := fun i =>
    (mem_filter.1 i.property).2
  let blk : s' → ℕ × ℕ := fun i =>
    ((St F (J i).1 (J i).2).min' (hne i), (St F (J i).1 (J i).2).max' (hne i))
  have hblk_in : ∀ i : s', a ≤ (blk i).1 ∧ (blk i).1 ≤ (blk i).2 ∧ (blk i).2 ≤ b := by
    intro i
    have hi := hin i (mem_filter.1 i.property).1
    have hsub := St_mono F hi.1 hi.2.2
    exact ⟨(St F x y).min'_le _ (hsub ((St F _ _).min'_mem (hne i))),
      (St F _ _).min'_le_max' (hne i), (St F x y).le_max' _ (hsub ((St F _ _).max'_mem (hne i)))⟩
  have hblk_d : ∀ i j : s', i ≠ j → (blk i).2 ≤ (blk j).1 ∨ (blk j).2 ≤ (blk i).1 := by
    intro i j hij
    have m1 := (mem_St F).1 ((St F _ _).max'_mem (hne i))
    have m2 := (mem_St F).1 ((St F _ _).min'_mem (hne j))
    have m3 := (mem_St F).1 ((St F _ _).max'_mem (hne j))
    have m4 := (mem_St F).1 ((St F _ _).min'_mem (hne i))
    rcases hd i (mem_filter.1 i.property).1 j (mem_filter.1 j.property).1
        (fun h => hij (Subtype.ext h)) with h1 | h1
    · left
      exact (σ_le_iff F m1.1 m2.1).1 (m1.2.2.trans (h1.trans m2.2.1))
    · right
      exact (σ_le_iff F m3.1 m4.1).1 (m3.2.2.trans (h1.trans m4.2.1))
  have hact : ∀ i : s', actF F (J i).1 (J i).2 =
      (blockAct F.x F.y F.σ F.θ (blk i).1 (blk i).2 : ℝ) / N := by
    intro i
    unfold actF
    rw [actSet_card_eq F (hne i)]
  have hpar : actF F x y = (blockAct F.x F.y F.σ F.θ a b : ℝ) / N := by
    unfold actF
    rw [actSet_card_eq F hSt0]
  set e := s'.equivFin
  let blk' : Fin s'.card → ℕ × ℕ := fun k => blk (e.symm k)
  have key := hP (Fin N) F.x F.y F.σ F.θ a b F.hx (isThr_sub F hbT) s'.card blk'
    (fun k => hblk_in (e.symm k))
    (fun k k' hkk => hblk_d _ _ (e.symm.injective.ne hkk))
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hNq : (0 : ℝ) ≤ (N : ℝ) ^ q := Real.rpow_nonneg hN0 q
  rw [← Finset.sum_coe_sort s']
  calc ∑ i : s', actF F (J i).1 (J i).2 ^ q
      = ∑ i : s', (blockAct F.x F.y F.σ F.θ (blk i).1 (blk i).2 : ℝ) ^ q / (N : ℝ) ^ q := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hact i, Real.div_rpow (Nat.cast_nonneg _) hN0]
    _ = (∑ k, (blockAct F.x F.y F.σ F.θ (blk' k).1 (blk' k).2 : ℝ) ^ q) / (N : ℝ) ^ q := by
        rw [← Finset.sum_div]
        congr 1
        exact (Equiv.sum_comp e.symm
          (fun i : s' => (blockAct F.x F.y F.σ F.θ (blk i).1 (blk i).2 : ℝ) ^ q)).symm
    _ ≤ (C * (blockAct F.x F.y F.σ F.θ a b : ℝ) ^ q) / (N : ℝ) ^ q :=
        div_le_div_of_nonneg_right key hNq
    _ = C * actF F x y ^ q := by
        rw [hpar, Real.div_rpow (Nat.cast_nonneg _) hN0, mul_div_assoc]

end HEq2_1

end Halving.SlopeTreeGeom
