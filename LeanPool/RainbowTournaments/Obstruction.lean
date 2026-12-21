/-
Copyright (c) 2026 Linh V. H. Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Linh V. H. Le
-/
-- Lean Pool port: adapted the cut and matching proofs from Lane4LadderDisproof.lean.
module

public import LeanPool.RainbowTournaments.Orientation
public import LeanPool.RainbowTournaments.RainbowPaths

/-! # Cut exits obstruct a rainbow Hamilton cycle -/

@[expose] public section

namespace RainbowTournaments

/-- The first vertex on the upper side of the cut numbered `r`. -/
def cutThresh (r : ℕ) : ℕ :=
  if r = 0 then 2 else r + 3

/-- The successor bridge color of cut `r`, wrapping back to color `4` at the last cut. -/
def rightCol (n r : ℕ) : ℕ :=
  if r = n - 5 then 4 else r + 5

lemma cut_exit_classify {n : ℕ} (hn : 7 ≤ n) {i u w : Fin n} {r : ℕ}
    (hr : r < n - 4)
    (hu : u.val < cutThresh r) (hw : cutThresh r ≤ w.val)
    (hrel : ladderRel i u w) :
    (r = 0 ∧ ((i.val = 4 ∧ u.val = 1 ∧ w.val = 2) ∨ (i.val = 5 ∧ u.val = 0 ∧ w.val = 3))) ∨
    (r = 1 ∧ ((i.val = 5 ∧ u.val = 3 ∧ w.val = 4) ∨ (i.val = 6 ∧ u.val = 2 ∧ w.val = 4))) ∨
    (2 ≤ r ∧ r < n - 5 ∧
      ((i.val = r + 4 ∧ u.val = r + 2 ∧ w.val = r + 3) ∨
       (i.val = r + 5 ∧ u.val = r + 2 ∧ w.val = r + 3))) ∨
    (r = n - 5 ∧
      ((i.val = n - 1 ∧ u.val = n - 3 ∧ w.val = n - 2) ∨
       (i.val = 4 ∧ u.val = n - 3 ∧ w.val = n - 1))) := by
  have hi_lt : i.val < n := i.isLt
  have hu_lt : u.val < n := u.isLt
  have hw_lt : w.val < n := w.isLt
  have hlt : u.val < w.val := Nat.lt_of_lt_of_le hu hw
  have hflip : ladderFlip n i.val u.val w.val = true := ladderFlip_of_lt hrel hlt
  clear hrel
  have hwin : (r = 0 ∧ u.val < 2 ∧ 2 ≤ w.val) ∨ (r ≠ 0 ∧ u.val < r + 3 ∧ r + 3 ≤ w.val) := by
    unfold cutThresh at hu hw
    by_cases hr0 : r = 0
    · rw [hr0] at hu hw; exact Or.inl ⟨hr0, hu, hw⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hr0 h))] at hu hw
      exact Or.inr ⟨hr0, hu, hw⟩
  clear hu hw
  unfold ladderFlip at hflip
  split_ifs at hflip with hi2 hi4 hi_eq4 hi_eq5 hi_eq6
  · exfalso
    simp only [pairFlip, Bool.or_eq_true, decide_eq_true_eq] at hflip
    rcases hflip with ((⟨hu0, hw0⟩ | ⟨hu0, hw0⟩) | (⟨hu0, hw0⟩ | ⟨hu0, hw0⟩))
      | (⟨hu0, hw0⟩ | ⟨hu0, hw0⟩) <;>
      omega
  · simp only [pairFlip, Bool.or_eq_true, decide_eq_true_eq] at hflip
    rcases hflip with (⟨hu1, hw2⟩ | ⟨hu2, hw1⟩) | (⟨hu3, hw1⟩ | ⟨hu1, hw3⟩)
    · exact Or.inl ⟨by omega, Or.inl ⟨hi_eq4, hu1, hw2⟩⟩
    · exfalso; omega
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, Or.inr ⟨hi_eq4, hu3, hw1⟩⟩))
    · exfalso; omega
  · simp only [pairFlip, Bool.or_eq_true, decide_eq_true_eq] at hflip
    rcases hflip with (⟨hu0, hw3⟩ | ⟨_, _⟩) | (⟨hu3, hw4⟩ | ⟨_, _⟩)
    · exact Or.inl ⟨by omega, Or.inr ⟨hi_eq5, hu0, hw3⟩⟩
    · exfalso; omega
    · exact Or.inr (Or.inl ⟨by omega, Or.inl ⟨hi_eq5, hu3, hw4⟩⟩)
    · exfalso; omega
  · simp only [pairFlip, Bool.or_eq_true, decide_eq_true_eq] at hflip
    rcases hflip with (⟨hu2, hw4⟩ | ⟨_, _⟩) | (⟨hu4, hw5⟩ | ⟨_, _⟩)
    · exact Or.inr (Or.inl ⟨by omega, Or.inr ⟨hi_eq6, hu2, hw4⟩⟩)
    · exfalso; omega
    · by_cases hn7 : n = 7
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, Or.inl ⟨by omega, by omega, by omega⟩⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, Or.inl ⟨by omega, by omega, by omega⟩⟩))
    · exfalso; omega
  · simp only [pairFlip, Bool.or_eq_true, decide_eq_true_eq] at hflip
    rcases hflip with (⟨hu_a, hw_b⟩ | ⟨_, _⟩) | (⟨hu_a, hw_b⟩ | ⟨_, _⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, Or.inr ⟨by omega, by omega, by omega⟩⟩))
    · exfalso; omega
    · by_cases hi_last : i.val = n - 1
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, Or.inl ⟨by omega, by omega, by omega⟩⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, Or.inl ⟨by omega, by omega, by omega⟩⟩))
    · exfalso; omega

lemma cut_exit_colors {n : ℕ} (hn : 7 ≤ n) {i u w : Fin n} {r : ℕ}
    (hr : r < n - 4)
    (hu : u.val < cutThresh r) (hw : cutThresh r ≤ w.val)
    (hrel : ladderRel i u w) :
    i.val = r + 4 ∨ i.val = rightCol n r := by
  rcases cut_exit_classify hn hr hu hw hrel with
    ⟨hr0, ⟨hi, _, _⟩ | ⟨hi, _, _⟩⟩ |
    ⟨hr1, ⟨hi, _, _⟩ | ⟨hi, _, _⟩⟩ |
    ⟨hr2, hrlt, ⟨hi, _, _⟩ | ⟨hi, _, _⟩⟩ |
    ⟨hrL, ⟨hi, _, _⟩ | ⟨hi, _, _⟩⟩ <;>
    (dsimp [rightCol]; split_ifs <;> omega)

lemma cut_exit_unique_r {n : ℕ} (hn : 7 ≤ n) {i u w : Fin n} {r₁ r₂ : ℕ}
    (hr₁ : r₁ < n - 4) (hr₂ : r₂ < n - 4)
    (hu₁ : u.val < cutThresh r₁) (hw₁ : cutThresh r₁ ≤ w.val)
    (hu₂ : u.val < cutThresh r₂) (hw₂ : cutThresh r₂ ≤ w.val)
    (hrel : ladderRel i u w) :
    r₁ = r₂ := by
  rcases cut_exit_classify hn hr₁ hu₁ hw₁ hrel with
    ⟨_, ⟨_, _, _⟩ | ⟨_, _, _⟩⟩ |
    ⟨_, ⟨_, _, _⟩ | ⟨_, _, _⟩⟩ |
    ⟨_, _, ⟨_, _, _⟩ | ⟨_, _, _⟩⟩ |
    ⟨_, ⟨_, _, _⟩ | ⟨_, _, _⟩⟩ <;>
    rcases cut_exit_classify hn hr₂ hu₂ hw₂ hrel with
      ⟨_, ⟨_, _, _⟩ | ⟨_, _, _⟩⟩ |
      ⟨_, ⟨_, _, _⟩ | ⟨_, _, _⟩⟩ |
      ⟨_, _, ⟨_, _, _⟩ | ⟨_, _, _⟩⟩ |
      ⟨_, ⟨_, _, _⟩ | ⟨_, _, _⟩⟩ <;>
    omega

lemma b_pair_color_01 {n : ℕ} (hn : 7 ≤ n) {i u w : Fin n}
    (hu : u.val = 0) (hw : w.val = 1) (hrel : ladderRel i u w) :
    i.val = 2 ∨ i.val = 3 := by
  have hflip := ladderFlip_of_lt hrel (by omega)
  clear hrel
  unfold ladderFlip at hflip
  split_ifs at hflip <;>
    simp only [pairFlip, Bool.or_eq_true, decide_eq_true_eq] at hflip <;> omega

lemma b_pair_color_23 {n : ℕ} (hn : 7 ≤ n) {i u w : Fin n}
    (hu : u.val = 2) (hw : w.val = 3) (hrel : ladderRel i u w) :
    i.val = 2 ∨ i.val = 3 := by
  have hflip := ladderFlip_of_lt hrel (by omega)
  clear hrel
  unfold ladderFlip at hflip
  split_ifs at hflip <;>
    simp only [pairFlip, Bool.or_eq_true, decide_eq_true_eq] at hflip <;> omega

lemma b_pair_color_top {n : ℕ} (hn : 7 ≤ n) {i u w : Fin n}
    (hu : u.val = n - 2) (hw : w.val = n - 1) (hrel : ladderRel i u w) :
    i.val = 2 ∨ i.val = 3 := by
  have hflip := ladderFlip_of_lt hrel (by omega)
  clear hrel
  unfold ladderFlip at hflip
  split_ifs at hflip <;>
    simp only [pairFlip, Bool.or_eq_true, decide_eq_true_eq] at hflip <;> omega

lemma a_pair_color_of_lt4 {n : ℕ} (hn : 7 ≤ n) {i u w : Fin n}
    (hilt : i.val < 4)
    (hpairs : (u.val = 1 ∧ w.val = 0) ∨ (u.val = 3 ∧ w.val = 2) ∨ (u.val = n - 1 ∧ w.val = n - 2))
    (hrel : ladderRel i u w) :
    i.val = 0 ∨ i.val = 1 := by
  by_cases hi2 : i.val < 2
  · omega
  · exfalso
    have hf : ladderFlip n i.val u.val w.val = true := by
      unfold ladderFlip
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hi2 h))]
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hilt))]
      rcases hpairs with ⟨hu, hw⟩ | ⟨hu, hw⟩ | ⟨hu, hw⟩
      · rw [hu, hw, pairFlip_self_rev 0 1]; rfl
      · rw [hu, hw, pairFlip_self_rev 2 3]; simp
      · rw [hu, hw, pairFlip_self_rev (n - 2) (n - 1)]; simp
    unfold ladderRel flipDescTournament at hrel
    rw [hf] at hrel
    dsimp at hrel
    omega

/-- Distinct colors on cut exits force one of the two cyclic matchings. -/
private lemma cut_color_matchings {n : ℕ} (hn : 7 ≤ n) {c : Fin n → Fin n}
    (exitPos : Fin (n - 4) → Fin n)
    (hd_ne : ∀ r₁ r₂ : Fin (n - 4), r₁.val ≠ r₂.val →
      (c (exitPos r₁)).val ≠ (c (exitPos r₂)).val)
    (hd_pair : ∀ r : Fin (n - 4),
      (c (exitPos r)).val = r.val + 4 ∨ (c (exitPos r)).val = rightCol n r.val) :
    (∀ r : Fin (n - 4), (c (exitPos r)).val = r.val + 4) ∨
      (∀ r : Fin (n - 4), (c (exitPos r)).val = rightCol n r.val) := by
  let r0 : Fin (n - 4) := ⟨0, by omega⟩
  have hr0_v : r0.val = 0 := rfl
  rcases hd_pair r0 with hd0_4 | hd0_5
  · have hd_all : ∀ m : ℕ, m ≤ n - 5 →
        (c (exitPos ⟨n - 5 - m, by omega⟩)).val = (n - 5 - m) + 4 := by
      intro m
      induction m with
      | zero =>
        intro _
        let rlast : Fin (n - 4) := ⟨n - 5, by omega⟩
        have hne : rlast.val ≠ r0.val := by dsimp [rlast, r0]; omega
        have hcne := hd_ne rlast r0 hne
        have hp := hd_pair rlast
        dsimp [rlast, r0, rightCol] at hcne hp hd0_4 ⊢
        split_ifs at hp <;> omega
      | succ m ih =>
        intro hm
        have prev := ih (by omega)
        let rcurr : Fin (n - 4) := ⟨n - 5 - (m + 1), by omega⟩
        let rnext : Fin (n - 4) := ⟨n - 5 - m, by omega⟩
        have hne : rcurr.val ≠ rnext.val := by dsimp [rcurr, rnext]; omega
        have hcne := hd_ne rcurr rnext hne
        have hp := hd_pair rcurr
        dsimp [rcurr, rnext, rightCol] at hcne hp prev ⊢
        split_ifs at hp <;> omega
    have hmatch1 : ∀ r : Fin (n - 4), (c (exitPos r)).val = r.val + 4 := by
      intro r
      have hr : r.val ≤ n - 5 := by have := r.isLt; omega
      have hsub : n - 5 - (n - 5 - r.val) = r.val := by omega
      have h := hd_all (n - 5 - r.val) (by omega)
      have hfin : (⟨n - 5 - (n - 5 - r.val), by omega⟩ : Fin (n - 4)) = r := Fin.ext hsub
      rw [hfin] at h
      omega
    exact Or.inl hmatch1
  · have hd_all2 : ∀ m : ℕ, (hm : m < n - 4) →
        (c (exitPos ⟨m, hm⟩)).val = rightCol n m := by
      intro m
      induction m with
      | zero =>
        intro _
        have h0 := hd0_5
        rw [hr0_v] at h0
        exact h0
      | succ m ih =>
        intro hm
        let rprev : Fin (n - 4) := ⟨m, by omega⟩
        let rcurr : Fin (n - 4) := ⟨m + 1, hm⟩
        change (c (exitPos rcurr)).val = rightCol n (m + 1)
        have prev : (c (exitPos rprev)).val = rightCol n m := ih (by omega)
        have hne : rcurr.val ≠ rprev.val := by change m + 1 ≠ m; omega
        have hcne := hd_ne rcurr rprev hne
        have hp := hd_pair rcurr
        have hr_curr_v : rcurr.val = m + 1 := rfl
        rw [hr_curr_v] at hp
        dsimp [rightCol] at prev hp ⊢
        split_ifs at prev hp ⊢ <;> omega
    have hmatch2 : ∀ r : Fin (n - 4), (c (exitPos r)).val = rightCol n r.val :=
      fun r ↦ hd_all2 r.val r.isLt
    exact Or.inr hmatch2

/-- The first matching forces three cycle edges to use two colors. -/
private lemma left_matching_impossible {n : ℕ} (hn : 7 ≤ n) {v c : Fin n → Fin n}
    (hv : Function.Bijective v) (hc : Function.Injective c)
    (hcyc : ∀ p : Fin n, ladderRel (c p) (v p) (v (cyclicNext p)))
    (exitPos : Fin (n - 4) → Fin n)
    (hexit_u : ∀ r : Fin (n - 4), (v (exitPos r)).val < cutThresh r.val)
    (hexit_w : ∀ r : Fin (n - 4), cutThresh r.val ≤ (v (cyclicNext (exitPos r))).val)
    (hv_self_ne : ∀ p : Fin n, (v (cyclicNext p)).val ≠ (v p).val)
    (hmatch1 : ∀ r : Fin (n - 4), (c (exitPos r)).val = r.val + 4) : False := by
  have hn0 : 0 < n := by omega
  have hn4 : 4 ≤ n := by omega
  let r0 : Fin (n - 4) := ⟨0, by omega⟩
  have hr0_v : r0.val = 0 := rfl
  have hpos0_cl := cut_exit_classify hn r0.isLt (hexit_u r0) (hexit_w r0) (hcyc (exitPos r0))
  have hc_pos0 : (c (exitPos r0)).val = 4 := by have h := hmatch1 r0; rw [hr0_v] at h; exact h
  have hu_pos0 : (v (exitPos r0)).val = 1 ∧ (v (cyclicNext (exitPos r0))).val = 2 := by
    rw [hr0_v] at hpos0_cl; omega
  let r1 : Fin (n - 4) := ⟨1, by omega⟩
  have hr1_v : r1.val = 1 := rfl
  have hpos1_cl := cut_exit_classify hn r1.isLt (hexit_u r1) (hexit_w r1) (hcyc (exitPos r1))
  have hc_pos1 : (c (exitPos r1)).val = 5 := by have h := hmatch1 r1; rw [hr1_v] at h; exact h
  have hu_pos1 : (v (exitPos r1)).val = 3 := by rw [hr1_v] at hpos1_cl; omega
  let r2 : Fin (n - 4) := ⟨2, by omega⟩
  have hr2_v : r2.val = 2 := rfl
  have hpos2_cl := cut_exit_classify hn r2.isLt (hexit_u r2) (hexit_w r2) (hcyc (exitPos r2))
  have hc_pos2 : (c (exitPos r2)).val = 6 := by have h := hmatch1 r2; rw [hr2_v] at h; exact h
  have hu_pos2 : (v (exitPos r2)).val = 4 := by rw [hr2_v] at hpos2_cl; omega
  -- 1st B-arc: q₀ with v q₀ = 0 -> 1
  rcases hv.surjective ⟨0, by omega⟩ with ⟨q₀, hq₀⟩
  have hq₀_val : (v q₀).val = 0 := congrArg Fin.val hq₀
  have hq₀_next : (v (cyclicNext q₀)).val = 1 := by
    by_cases hge2 : 2 ≤ (v (cyclicNext q₀)).val
    · have hcl := cut_exit_classify hn (r := 0) (by omega)
        (by dsimp [cutThresh]; omega) (by dsimp [cutThresh]; omega) (hcyc q₀)
      have hcq₀ : (c q₀).val = 5 := by omega
      have heq_pos : q₀ = exitPos r1 := hc (Fin.ext (hcq₀.trans hc_pos1.symm))
      have hv_eq : (v q₀).val = (v (exitPos r1)).val := congrArg (fun p ↦ (v p).val) heq_pos
      omega
    · have hne0 := hv_self_ne q₀
      omega
  have hcq₀_23 : (c q₀).val = 2 ∨ (c q₀).val = 3 :=
    b_pair_color_01 hn hq₀_val hq₀_next (hcyc q₀)
  -- 2nd B-arc: q₂ := cyclicNext (exitPos r0), where v q₂ = 2 -> 3
  let q₂ : Fin n := cyclicNext (exitPos r0)
  have hq₂_val : (v q₂).val = 2 := hu_pos0.2
  have hq₂_next : (v (cyclicNext q₂)).val = 3 := by
    by_cases hge4 : 4 ≤ (v (cyclicNext q₂)).val
    · have hcl := cut_exit_classify hn (r := 1) (by omega)
        (by dsimp [cutThresh]; omega) (by dsimp [cutThresh]; omega) (hcyc q₂)
      have hcq₂ : (c q₂).val = 6 := by omega
      have heq_pos : q₂ = exitPos r2 := hc (Fin.ext (hcq₂.trans hc_pos2.symm))
      have hv_eq : (v q₂).val = (v (exitPos r2)).val := congrArg (fun p ↦ (v p).val) heq_pos
      omega
    · by_cases heq1 : (v (cyclicNext q₂)).val = 1
      · have hp_eq : cyclicNext q₂ = exitPos r0 :=
          hv.injective (Fin.ext (heq1.trans hu_pos0.1.symm))
        exact False.elim (cyclicNext_two_ne hn4 (exitPos r0) hp_eq)
      · by_cases heq0 : (v (cyclicNext q₂)).val = 0
        · have hp1 : cyclicNext q₂ = q₀ :=
            hv.injective (Fin.ext (heq0.trans hq₀_val.symm))
          have hp2 : cyclicNext q₀ = exitPos r0 :=
            hv.injective (Fin.ext (hq₀_next.trans hu_pos0.1.symm))
          have hp3 : cyclicNext (cyclicNext (cyclicNext (exitPos r0))) = exitPos r0 := by
            change cyclicNext (cyclicNext q₂) = exitPos r0
            rw [hp1, hp2]
          exact False.elim (cyclicNext_three_ne hn4 (exitPos r0) hp3)
        · have hne2 := hv_self_ne q₂
          omega
  have hcq₂_23 : (c q₂).val = 2 ∨ (c q₂).val = 3 :=
    b_pair_color_23 hn hq₂_val hq₂_next (hcyc q₂)
  -- 3rd B-arc: q_top := cyclicPrev of vertex (n - 1), so (n - 2) -> (n - 1)
  rcases hv.surjective ⟨n - 1, by omega⟩ with ⟨y_top, hy_top⟩
  let q_top : Fin n := cyclicPrev hn0 y_top
  have hq_top_next : (v (cyclicNext q_top)).val = n - 1 := by
    rw [cyclicNext_prev hn0 y_top]
    exact congrArg Fin.val hy_top
  have hq_top_val : (v q_top).val = n - 2 := by
    by_cases hlt_top : (v q_top).val < n - 2
    · have hcl := cut_exit_classify hn (r := n - 5) (by omega)
        (by dsimp [cutThresh]; split_ifs <;> omega)
        (by dsimp [cutThresh]; split_ifs <;> omega)
        (hcyc q_top)
      have hcq_top : (c q_top).val = 4 := by omega
      have heq_pos : q_top = exitPos r0 := hc (Fin.ext (hcq_top.trans hc_pos0.symm))
      have hw_eq : (v (cyclicNext q_top)).val = (v (cyclicNext (exitPos r0))).val :=
        congrArg (fun p ↦ (v (cyclicNext p)).val) heq_pos
      omega
    · have hne_top := hv_self_ne q_top
      have := (v q_top).isLt
      omega
  have hcq_top_23 : (c q_top).val = 2 ∨ (c q_top).val = 3 :=
    b_pair_color_top hn hq_top_val hq_top_next (hcyc q_top)
  exact three_in_two_false hc
    (fun h ↦ by have := congrArg (fun p ↦ (v p).val) h; omega)
    (fun h ↦ by have := congrArg (fun p ↦ (v p).val) h; omega)
    (fun h ↦ by have := congrArg (fun p ↦ (v p).val) h; omega)
    hcq₀_23 hcq₂_23 hcq_top_23

/-- The second matching forces three cycle edges to use two colors. -/
private lemma right_matching_impossible {n : ℕ} (hn : 7 ≤ n) {v c : Fin n → Fin n}
    (hv : Function.Bijective v) (hc : Function.Injective c)
    (hcyc : ∀ p : Fin n, ladderRel (c p) (v p) (v (cyclicNext p)))
    (exitPos : Fin (n - 4) → Fin n)
    (hexit_u : ∀ r : Fin (n - 4), (v (exitPos r)).val < cutThresh r.val)
    (hexit_w : ∀ r : Fin (n - 4), cutThresh r.val ≤ (v (cyclicNext (exitPos r))).val)
    (hv_self_ne : ∀ p : Fin n, (v (cyclicNext p)).val ≠ (v p).val)
    (hmatch2 : ∀ r : Fin (n - 4), (c (exitPos r)).val = rightCol n r.val) : False := by
  have hn0 : 0 < n := by omega
  have hn4 : 4 ≤ n := by omega
  let r0 : Fin (n - 4) := ⟨0, by omega⟩
  have hr0_v : r0.val = 0 := rfl
  have hcol_lt4 : ∀ p : Fin n,
      (∀ r : Fin (n - 4),
        ¬ ((v p).val < cutThresh r.val ∧ cutThresh r.val ≤ (v (cyclicNext p)).val)) →
      (c p).val < 4 := by
    intro p hno_exit
    by_contra hge4
    have hge4' : 4 ≤ (c p).val := by omega
    have hcp_lt : (c p).val < n := (c p).isLt
    by_cases hc4 : (c p).val = 4
    · let rlast : Fin (n - 4) := ⟨n - 5, by omega⟩
      have hrlast_col : (c (exitPos rlast)).val = 4 := by
        have h := hmatch2 rlast
        have hrv : rlast.val = n - 5 := rfl
        rw [hrv] at h
        dsimp [rightCol] at h
        split_ifs at h <;> omega
      have hp_eq : p = exitPos rlast := hc (Fin.ext (hc4.trans hrlast_col.symm))
      rw [hp_eq] at hno_exit
      exact hno_exit rlast ⟨hexit_u rlast, hexit_w rlast⟩
    · let ridx : Fin (n - 4) := ⟨(c p).val - 5, by omega⟩
      have hr_col : (c (exitPos ridx)).val = (c p).val := by
        have h := hmatch2 ridx
        have hrv : ridx.val = (c p).val - 5 := rfl
        rw [hrv] at h
        dsimp [rightCol] at h
        split_ifs at h <;> omega
      have hp_eq : p = exitPos ridx := hc (Fin.ext hr_col.symm)
      rw [hp_eq] at hno_exit
      exact hno_exit ridx ⟨hexit_u ridx, hexit_w ridx⟩
  -- Pinpoint exitPos 0, (n - 6), (n - 5)
  have hpos0_cl := cut_exit_classify hn r0.isLt (hexit_u r0) (hexit_w r0) (hcyc (exitPos r0))
  have hc_pos0 : (c (exitPos r0)).val = 5 := by
    have h := hmatch2 r0
    rw [hr0_v] at h
    dsimp [rightCol] at h
    split_ifs at h <;> omega
  have hu_pos0 : (v (exitPos r0)).val = 0 ∧ (v (cyclicNext (exitPos r0))).val = 3 := by
    rw [hr0_v] at hpos0_cl
    omega
  let rlast : Fin (n - 4) := ⟨n - 5, by omega⟩
  have hrlast_v : rlast.val = n - 5 := rfl
  have hposL_cl := cut_exit_classify hn rlast.isLt (hexit_u rlast) (hexit_w rlast)
    (hcyc (exitPos rlast))
  have hc_posL : (c (exitPos rlast)).val = 4 := by
    have h := hmatch2 rlast
    rw [hrlast_v] at h
    dsimp [rightCol] at h
    split_ifs at h <;> omega
  have hu_posL : (v (exitPos rlast)).val = n - 3 := by
    rw [hrlast_v] at hposL_cl
    omega
  let rprevL : Fin (n - 4) := ⟨n - 6, by omega⟩
  have hrprevL_v : rprevL.val = n - 6 := rfl
  have hposP_cl := cut_exit_classify hn rprevL.isLt (hexit_u rprevL) (hexit_w rprevL)
    (hcyc (exitPos rprevL))
  have hc_posP : (c (exitPos rprevL)).val = n - 1 := by
    have h := hmatch2 rprevL
    rw [hrprevL_v] at h
    dsimp [rightCol] at h
    split_ifs at h <;> omega
  have hw_posP : (v (cyclicNext (exitPos rprevL))).val = n - 3 := by
    rw [hrprevL_v] at hposP_cl
    omega
  -- 1st A-arc: q₁ with v q₁ = 1 -> 0
  rcases hv.surjective ⟨1, by omega⟩ with ⟨q₁, hq₁⟩
  have hq₁_val : (v q₁).val = 1 := congrArg Fin.val hq₁
  have hq₁_next : (v (cyclicNext q₁)).val = 0 := by
    by_cases hge2 : 2 ≤ (v (cyclicNext q₁)).val
    · have hcl := cut_exit_classify hn (r := 0) (by omega)
        (by dsimp [cutThresh]; omega) (by dsimp [cutThresh]; omega) (hcyc q₁)
      have hcq₁ : (c q₁).val = 4 := by omega
      have heq_pos : q₁ = exitPos rlast := hc (Fin.ext (hcq₁.trans hc_posL.symm))
      have hv_eq : (v q₁).val = (v (exitPos rlast)).val := congrArg (fun p ↦ (v p).val) heq_pos
      omega
    · have hne1 := hv_self_ne q₁
      omega
  have hcq₁_lt4 : (c q₁).val < 4 := by
    apply hcol_lt4 q₁
    intro r ⟨_, hw⟩
    dsimp [cutThresh] at hw
    split_ifs at hw <;> omega
  have hcq₁_01 : (c q₁).val = 0 ∨ (c q₁).val = 1 :=
    a_pair_color_of_lt4 hn hcq₁_lt4 (Or.inl ⟨hq₁_val, hq₁_next⟩) (hcyc q₁)
  -- 2nd A-arc: q₃ := cyclicNext (exitPos r0), where v q₃ = 3 -> 2
  let q₃ : Fin n := cyclicNext (exitPos r0)
  have hq₃_val : (v q₃).val = 3 := hu_pos0.2
  have hq₃_next : (v (cyclicNext q₃)).val = 2 := by
    by_cases hge4 : 4 ≤ (v (cyclicNext q₃)).val
    · have hcl := cut_exit_classify hn (r := 1) (by omega)
        (by dsimp [cutThresh]; omega) (by dsimp [cutThresh]; omega) (hcyc q₃)
      have hcq₃ : (c q₃).val = 5 := by omega
      have heq_pos : q₃ = exitPos r0 := hc (Fin.ext (hcq₃.trans hc_pos0.symm))
      have hv_eq : (v q₃).val = (v (exitPos r0)).val := congrArg (fun p ↦ (v p).val) heq_pos
      omega
    · by_cases heq0 : (v (cyclicNext q₃)).val = 0
      · have hp_eq : cyclicNext q₃ = exitPos r0 :=
          hv.injective (Fin.ext (heq0.trans hu_pos0.1.symm))
        exact False.elim (cyclicNext_two_ne hn4 (exitPos r0) hp_eq)
      · by_cases heq1 : (v (cyclicNext q₃)).val = 1
        · have hp1 : cyclicNext q₃ = q₁ :=
            hv.injective (Fin.ext (heq1.trans hq₁_val.symm))
          have hp2 : cyclicNext q₁ = exitPos r0 :=
            hv.injective (Fin.ext (hq₁_next.trans hu_pos0.1.symm))
          have hp3 : cyclicNext (cyclicNext (cyclicNext (exitPos r0))) = exitPos r0 := by
            change cyclicNext (cyclicNext q₃) = exitPos r0
            rw [hp1, hp2]
          exact False.elim (cyclicNext_three_ne hn4 (exitPos r0) hp3)
        · have hne3 := hv_self_ne q₃
          omega
  have hcq₃_lt4 : (c q₃).val < 4 := by
    apply hcol_lt4 q₃
    intro r ⟨hu, hw⟩
    dsimp [cutThresh] at hu hw
    split_ifs at hu hw <;> omega
  have hcq₃_01 : (c q₃).val = 0 ∨ (c q₃).val = 1 :=
    a_pair_color_of_lt4 hn hcq₃_lt4 (Or.inr (Or.inl ⟨hq₃_val, hq₃_next⟩)) (hcyc q₃)
  -- 3rd A-arc: q_top2 := cyclicPrev of vertex (n - 2), so (n - 1) -> (n - 2)
  rcases hv.surjective ⟨n - 2, by omega⟩ with ⟨y_top2, hy_top2⟩
  let q_top2 : Fin n := cyclicPrev hn0 y_top2
  have hq_top2_next : (v (cyclicNext q_top2)).val = n - 2 := by
    rw [cyclicNext_prev hn0 y_top2]
    exact congrArg Fin.val hy_top2
  have hq_top2_val : (v q_top2).val = n - 1 := by
    by_cases hlt_top2 : (v q_top2).val < n - 2
    · have hcl := cut_exit_classify hn (r := n - 5) (by omega)
        (by dsimp [cutThresh]; split_ifs <;> omega)
        (by dsimp [cutThresh]; split_ifs <;> omega)
        (hcyc q_top2)
      have hcq_top2 : (c q_top2).val = n - 1 := by omega
      have heq_pos : q_top2 = exitPos rprevL := hc (Fin.ext (hcq_top2.trans hc_posP.symm))
      have hw_eq : (v (cyclicNext q_top2)).val = (v (cyclicNext (exitPos rprevL))).val :=
        congrArg (fun p ↦ (v (cyclicNext p)).val) heq_pos
      omega
    · have hne_top2 := hv_self_ne q_top2
      have := (v q_top2).isLt
      omega
  have hcq_top2_lt4 : (c q_top2).val < 4 := by
    apply hcol_lt4 q_top2
    intro r ⟨hu, _⟩
    have hr := r.isLt
    dsimp [cutThresh] at hu
    split_ifs at hu <;> omega
  have hcq_top2_01 : (c q_top2).val = 0 ∨ (c q_top2).val = 1 :=
    a_pair_color_of_lt4 hn hcq_top2_lt4 (Or.inr (Or.inr ⟨hq_top2_val, hq_top2_next⟩)) (hcyc q_top2)
  exact three_in_two_false hc
    (fun h ↦ by have := congrArg (fun p ↦ (v p).val) h; omega)
    (fun h ↦ by have := congrArg (fun p ↦ (v p).val) h; omega)
    (fun h ↦ by have := congrArg (fun p ↦ (v p).val) h; omega)
    hcq₁_01 hcq₃_01 hcq_top2_01

theorem ladderRel_not_rhc {n : ℕ} (hn : 7 ≤ n) :
    ¬ HasRainbowHamiltonCycle (ladderRel (n := n)) := by
  rintro ⟨_, v, c, hv, hc_bij, hcyc⟩
  have hc : Function.Injective c := hc_bij.injective
  have hn0 : 0 < n := by omega
  have hex_exit : ∀ r : Fin (n - 4),
      ∃ p : Fin n, (v p).val < cutThresh r.val ∧ cutThresh r.val ≤ (v (cyclicNext p)).val := by
    intro r
    have hr : r.val < n - 4 := r.isLt
    let S : Fin n → Bool := fun u ↦ decide (u.val < cutThresh r.val)
    have hx : S ⟨0, by omega⟩ = true := by
      dsimp [S, cutThresh]
      split_ifs <;> exact decide_eq_true_eq.mpr (by omega)
    have hy : S ⟨n - 1, by omega⟩ = false := by
      dsimp [S, cutThresh]
      split_ifs <;> exact decide_eq_false_iff_not.mpr (by omega)
    rcases cycle_exists_cut_exit hn0 hv S hx hy with ⟨p, hp1, hp2⟩
    dsimp [S] at hp1 hp2
    simp only [decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt] at hp1 hp2
    exact ⟨p, hp1, hp2⟩
  let exitPos : Fin (n - 4) → Fin n := fun r ↦ Classical.choose (hex_exit r)
  have hexit_u : ∀ r : Fin (n - 4), (v (exitPos r)).val < cutThresh r.val :=
    fun r ↦ (Classical.choose_spec (hex_exit r)).1
  have hexit_w : ∀ r : Fin (n - 4), cutThresh r.val ≤ (v (cyclicNext (exitPos r))).val :=
    fun r ↦ (Classical.choose_spec (hex_exit r)).2
  have hexit_inj : Function.Injective exitPos := by
    intro r₁ r₂ heq
    apply Fin.ext
    have hu₂ : (v (exitPos r₁)).val < cutThresh r₂.val := by rw [heq]; exact hexit_u r₂
    have hw₂ : cutThresh r₂.val ≤ (v (cyclicNext (exitPos r₁))).val := by rw [heq]; exact hexit_w r₂
    exact cut_exit_unique_r hn r₁.isLt r₂.isLt (hexit_u r₁) (hexit_w r₁) hu₂ hw₂ (hcyc (exitPos r₁))
  have hd_ne : ∀ r₁ r₂ : Fin (n - 4), r₁.val ≠ r₂.val →
      (c (exitPos r₁)).val ≠ (c (exitPos r₂)).val := by
    intro r₁ r₂ hne hceq
    apply hne
    exact congrArg Fin.val (hexit_inj (hc (Fin.ext hceq)))
  have hd_pair : ∀ r : Fin (n - 4),
      (c (exitPos r)).val = r.val + 4 ∨ (c (exitPos r)).val = rightCol n r.val :=
    fun r ↦ cut_exit_colors hn r.isLt (hexit_u r) (hexit_w r) (hcyc (exitPos r))
  have hv_self_ne : ∀ p : Fin n, (v (cyclicNext p)).val ≠ (v p).val := by
    intro p heq
    have hp_eq : cyclicNext p = p := hv.injective (Fin.ext heq)
    have hval := congrArg Fin.val hp_eq
    rw [cyclicNext_val] at hval
    have := p.isLt
    split_ifs at hval <;> omega
  rcases cut_color_matchings hn exitPos hd_ne hd_pair with hleft | hright
  · exact left_matching_impossible hn hv hc hcyc exitPos hexit_u hexit_w hv_self_ne hleft
  · exact right_matching_impossible hn hv hc hcyc exitPos hexit_u hexit_w hv_self_ne hright

end RainbowTournaments

end
