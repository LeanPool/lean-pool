/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Flags.Generic
public import LeanPool.PlanarHalvingLines.Flags.Perturb
public import LeanPool.PlanarHalvingLines.Flags.Num
public import LeanPool.PlanarHalvingLines.Sweep

/-! # Intervals, rank thresholds and top sets -/

@[expose] public section

namespace Halving.Flags

open Finset

open Classical in
/-- The numerical dval used in the flags estimate. -/
def DVal (m : ℕ) (a : ℝ) : Prop :=
  0 ≤ a ∧ ∃ (N : ℕ) (C : Sweep (Fin N)) (k : ℕ) (I : Intervals C m), 0 < N ∧
    ∀ t, a * N ≤ ((C.marked k (I.u t)) \ (C.marked k (I.v t))).card

variable {N : ℕ}

theorem topSet_mono {x y : Fin N → ℝ} {k k' : ℕ} (h : k ≤ k') (s : ℝ) :
    topSet x y k s ⊆ topSet x y k' s := by
  intro i hi
  rw [mem_topSet] at hi ⊢
  omega

theorem card_topSet_min {x y : Fin N → ℝ} {s : ℝ} (hs : GenAt x y s) (k : ℕ) :
    (topSet x y k s).card = min k N := by
  classical
  rcases le_or_gt k N with hk | hk
  · rw [card_topSet hs hk, min_eq_left hk]
  · rw [min_eq_right hk.le]
    have : topSet x y k s = univ := by
      ext i
      simp only [mem_univ, iff_true]
      rw [mem_topSet]
      have := card_le_univ (univ.filter fun j => vl x y i s < vl x y j s)
      simp only [Fintype.card_fin] at this
      have hlt : (univ.filter fun j => vl x y i s < vl x y j s).card < N := by
        have hss : (univ.filter fun j => vl x y i s < vl x y j s) ⊂ univ :=
          filter_ssubset.2 ⟨i, mem_univ _, lt_irrefl _⟩
        simpa using card_lt_card hss
      omega
    rw [this, card_univ, Fintype.card_fin]

theorem card_topSet_sdiff {x y : Fin N → ℝ} {s : ℝ} (hs : GenAt x y s) {a b : ℕ}
    (ha : a ≤ N) (hb : b ≤ N) :
    ((topSet x y a s \ topSet x y b s).card : ℝ) ≤ max ((a : ℝ) - b) 0 := by
  classical
  rcases le_or_gt a b with h | h
  · rw [Finset.sdiff_eq_empty_iff_subset.mpr (topSet_mono h s)]
    simp
  · have hsub := topSet_mono (x := x) (y := y) h.le s
    rw [Finset.card_sdiff_of_subset hsub, card_topSet hs ha, card_topSet hs hb]
    rw [Nat.cast_sub h.le]
    exact le_max_left _ _

theorem vl_affine (x y : Fin N → ℝ) {lam : ℝ} (hlam : lam ≠ 0) (kap mu nu : ℝ) (i : Fin N)
    (s : ℝ) :
    vl (fun i => lam * x i + kap) (fun i => mu * y i + nu * x i) i ((mu * s + nu) / lam) =
      mu * vl x y i s + kap * ((mu * s + nu) / lam) := by
  unfold vl
  field_simp
  ring

theorem csl_affine (x y : Fin N → ℝ) {lam : ℝ} (hlam : lam ≠ 0) (kap mu nu : ℝ) {i j : Fin N}
    (hij : x i ≠ x j) :
    csl (fun i => lam * x i + kap) (fun i => mu * y i + nu * x i) i j =
      (mu * csl x y i j + nu) / lam := by
  unfold csl
  have : x j - x i ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
  have e1 : (lam * x j + kap) - (lam * x i + kap) = lam * (x j - x i) := by ring
  have e2 : (mu * y j + nu * x j) - (mu * y i + nu * x i) = mu * (y j - y i) + nu *
      (x j - x i) := by
    ring
  rw [e1, e2]
  field_simp

theorem exists_eq_of_step (g : ℕ → ℕ) {a b c : ℕ} (hab : a ≤ b) (ha : g a < c) (hb : c ≤ g b)
    (hstep : ∀ j, a ≤ j → j < b → g (j + 1) ≤ g j + 1) : ∃ j, a < j ∧ j ≤ b ∧ g j = c := by
  obtain ⟨j, h1, h2, h3, h4⟩ := StepSys.exists_switch (fun j => g j < c) hab ha (not_lt.mpr hb)
  have := hstep j h1 h2
  have h3' : g j < c := h3
  have h4' : ¬ g (j + 1) < c := h4
  exact ⟨j + 1, by omega, h2, by omega⟩

theorem card_sdiff_succ_le (S : StepSys N) {α j : ℕ} (hj : j < S.T) :
    (S.M α \ S.M (j + 1)).card ≤ (S.M α \ S.M j).card + 1 := by
  classical
  have hsub : S.M α \ S.M (j + 1) ⊆ insert (S.out j) (S.M α \ S.M j) := by
    intro i hi
    rw [Finset.mem_sdiff] at hi
    rw [Finset.mem_insert, Finset.mem_sdiff]
    by_cases hij : i ∈ S.M j
    · left; exact (S.leave_eq_out hj hij hi.2).2
    · right; exact ⟨hi.1, hij⟩
  exact (card_le_card hsub).trans (card_insert_le _ _)

theorem flagSetup_of_generic (hN : 0 < N) {x y : Fin N → ℝ} (hx : Function.Injective x)
    (hpair : ∀ a b a' b', a ≠ b → a' ≠ b' → ¬((a = a' ∧ b = b') ∨ (a = b' ∧ b = a')) →
      csl x y a b ≠ csl x y a' b')
    {S : Finset ℝ} (hSne : S.Nonempty) (hS : ∀ a b, a ≠ b → csl x y a b ∉ S)
    (hS01 : ∀ s ∈ S, 0 < s ∧ s < 1)
    (hcover : ∀ a b, a ≠ b → ∃ l ∈ S, ∃ r ∈ S, l < csl x y a b ∧ csl x y a b < r)
    (hx01 : ∀ i, 0 < x i ∧ x i < 1) {m : ℕ} (hm : 1 ≤ m)
    (us vs : Fin m → ℝ) (hus : ∀ t, us t ∈ S) (hvs : ∀ t, vs t ∈ S) (huv : ∀ t, us t < vs t)
    (hvu : ∀ t t', t < t' → vs t ≤ us t') (k : ℕ) (hk : k ≤ N) (c : ℕ) (hc : 0 < c)
    (hd : ∀ t, c ≤ (topSet x y k (us t) \ topSet x y k (vs t)).card) :
    ∃ F : FlagSetup N, F.m = m ∧ F.c = c ∧ DVal m F.b ∧ PairGeneric F.x F.y ∧
      (∀ i, 0 < F.x i ∧ F.x i < 1) ∧ (∀ j ≤ F.T, 0 < F.σ j ∧ F.σ j < 1) ∧
          F.toStepSys.FullSweep := by
  classical
  obtain ⟨St, hStx, hSty, hStM, hStS, huniq⟩ := exists_stepSys (hSne := hSne) hN hx hpair hS k hk
  choose ju hju using fun t : Fin m => hStS (us t) (hus t)
  choose jv hjv using fun t : Fin m => hStS (vs t) (hvs t)
  have σlt : ∀ a b, a ≤ St.T → b ≤ St.T → St.σ a < St.σ b → a < b := by
    intro a b ha hb h
    by_contra hc
    push Not at hc
    rcases eq_or_lt_of_le hc with e | e
    · rw [e] at h; exact lt_irrefl _ h
    · exact absurd h (not_lt.mpr (St.σ_lt_σ e ha).le)
  have σle : ∀ a b, a ≤ St.T → b ≤ St.T → St.σ a ≤ St.σ b → a ≤ b := by
    intro a b ha hb h
    by_contra hc
    push Not at hc
    exact absurd h (not_le.mpr (St.σ_lt_σ hc ha))
  have hjuv : ∀ t, ju t < jv t := fun t =>
    σlt _ _ (hju t).1 (hjv t).1 (by rw [(hju t).2, (hjv t).2]; exact huv t)
  have hjvu : ∀ t t', t < t' → jv t ≤ ju t' := fun t t' h =>
    σle _ _ (hjv t).1 (hju t').1 (by rw [(hjv t).2, (hju t').2]; exact hvu t t' h)
  have htrunc : ∀ t, ∃ j, ju t < j ∧ j ≤ jv t ∧ (St.M (ju t) \ St.M j).card = c := by
    intro t
    refine exists_eq_of_step (fun j => (St.M (ju t) \ St.M j).card) (hjuv t).le
      (by simp only [Finset.sdiff_self, Finset.card_empty]; exact hc) ?_
      (fun j _ h2 => card_sdiff_succ_le St (lt_of_lt_of_le h2 (hjv t).1))
    show c ≤ (St.M (ju t) \ St.M (jv t)).card
    rw [(hStM _ (hju t).1).1, (hStM _ (hjv t).1).1, (hju t).2, (hjv t).2]
    exact hd t
  choose jw hjw using htrunc
  let u : ℕ → ℕ := fun t => if h : t < m then ju ⟨t, h⟩ else 0
  let v : ℕ → ℕ := fun t => if h : t < m then jw ⟨t, h⟩ else 0
  have hu : ∀ t (h : t < m), u t = ju ⟨t, h⟩ := fun t h => dite_eq_left h
  have hv : ∀ t (h : t < m), v t = jw ⟨t, h⟩ := fun t h => dite_eq_left h
  have huv' : ∀ t < m, u t < v t := fun t h => by rw [hu t h, hv t h]; exact (hjw _).1
  have hvu' : ∀ t, t + 1 < m → v t ≤ u (t + 1) := fun t h => by
    rw [hu (t + 1) h, hv t (by omega)]
    exact (hjw _).2.1.trans (hjvu _ _ (show (⟨t, by omega⟩ : Fin m) < ⟨t + 1, h⟩ from
      Nat.lt_succ_self t))
  have hvT : ∀ t < m, v t ≤ St.T := fun t h => by
    rw [hv t h]; exact (hjw _).2.1.trans (hjv _).1
  have hdist : ∀ t < m, (St.M (u t) \ St.M (v t)).card = c := fun t h => by
    rw [hu t h, hv t h]; exact (hjw _).2.2
  have hexit : ∀ t P, ∃ e, t < m → P ∈ St.M (u t) \ St.M (v t) →
      u t ≤ e ∧ e < v t ∧ P ∈ St.M e ∧ P ∉ St.M (e + 1) := by
    intro t P
    by_cases h : t < m ∧ P ∈ St.M (u t) \ St.M (v t)
    · rw [Finset.mem_sdiff] at h
      obtain ⟨e, h1, h2, h3, h4⟩ := StepSys.exists_switch (fun j => P ∈ St.M j)
        (huv' t h.1).le h.2.1 h.2.2
      exact ⟨e, fun _ _ => ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose ex hex using hexit
  let F : FlagSetup N := FlagSetup.mk St m u v huv' hvu' hvT c hc hdist ex
    (fun t ht P hP => hex t P ht hP)
  refine ⟨F, rfl, rfl, ⟨show (0 : ℝ) ≤ (c : ℝ) / N by positivity, N, ⟨x, y, hx⟩, k,
    Intervals.mk (fun t => St.σ (ju t)) (fun t => St.σ (jw t))
      (fun t => (hStM _ (hju t).1).2.1) (fun t => (hStM _ ((hjw t).2.1.trans (hjv t).1)).2.1)
      (fun t => St.σ_lt_σ (hjw t).1 ((hjw t).2.1.trans (hjv t).1))
      (fun t t' h => St.σ_le_σ ((hjw t).2.1.trans (hjvu t t' h)) (hju t').1), hN, fun t => ?_⟩,
    ?_, ?_, ?_, ?_⟩
  · have e1 : (Sweep.marked ⟨x, y, hx⟩ k (St.σ (ju t))) = St.M (ju t) :=
      ((hStM _ (hju t).1).1).symm
    have e2 : (Sweep.marked ⟨x, y, hx⟩ k (St.σ (jw t))) = St.M (jw t) :=
      ((hStM _ ((hjw t).2.1.trans (hjv t).1)).1).symm
    rw [e1, e2, (hjw t).2.2]
    change (c : ℝ) / N * N ≤ c
    rw [div_mul_cancel₀ _ (by exact_mod_cast hN.ne')]
  · change PairGeneric St.x St.y
    rw [hStx, hSty]; exact hpair
  · intro i
    change 0 < St.x i ∧ St.x i < 1
    rw [hStx]; exact hx01 i
  · intro j hj
    change 0 < St.σ j ∧ St.σ j < 1
    have hb := stSet_sub (hStM j hj).2.2
    have h1 := hS01 _ (S.min'_mem hSne)
    have h2 := hS01 _ (S.max'_mem hSne)
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  · change St.FullSweep
    unfold StepSys.FullSweep
    rw [hStx, hSty]
    have hcard : ∀ j ≤ St.T, (St.M j).card = k := fun j hj => by
      rw [(hStM j hj).1, card_topSet (hStM j hj).2.1 hk]
    let t : Fin m := ⟨0, hm⟩
    obtain ⟨p, hp⟩ := card_pos.mp (show 0 < (St.M (ju t) \ St.M (jw t)).card by
      rw [(hjw t).2.2]; exact hc)
    obtain ⟨hp₁, hp₂⟩ := mem_sdiff.mp hp
    have hkpos : 0 < k := (card_pos.mpr ⟨p, hp₁⟩).trans_eq (hcard (ju t) (hju t).1)
    have hklt : k < N := by
      have hlt := card_lt_card (show St.M (jw t) ⊂ univ from
        ⟨subset_univ _, fun he => hp₂ (he (mem_univ p))⟩)
      rwa [hcard (jw t) ((hjw t).2.1.trans (hjv t).1), card_univ, Fintype.card_fin] at hlt
    refine ⟨⟨k, hkpos, hklt, fun j hj => ⟨(hStM j hj).2.1, (hStM j hj).1⟩⟩, ?_, huniq⟩
    intro a b hab
    obtain ⟨l, hl, r, hr, hlc, hcr⟩ := hcover a b hab
    obtain ⟨u, hu, rfl⟩ := hStS l hl
    obtain ⟨v, hv, rfl⟩ := hStS r hr
    obtain ⟨j, -, hj, hstart, hend⟩ := StepSys.exists_switch (fun j => St.σ j < csl x y a b)
      (σle u v hu hv (hlc.trans hcr).le) hlc (not_lt.mpr hcr.le)
    have hjv : j + 1 ≤ St.T := le_trans hj hv
    have hne := st_not_cross hS (hStM _ hjv).2.2 hab
    exact ⟨j, hjv, hstart, lt_of_le_of_ne (le_of_not_gt hend) hne⟩

end Halving.Flags
