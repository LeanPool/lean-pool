/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.RestCompact.SharedW0

/-!
# Combinators W0

Kepler.Nli.RestCompact.CombinatorsW0 — Reusable Multi-Axis Downward-Fermat
Combinators for `CloseW0A`, `CloseW0B`, and future `W1-W3` lanes.

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/

@[expose] public section

namespace Kepler.Nli.RestCompact.CombinatorsW0

open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 vec6 tBox qrToQ cOxIdx1 cOxIdx2 cOxIdx3 deltaXY)
open Kepler.Nli.Engines.RestCompact
open Kepler.NliBanks17 (nb17_two_hminus_bounds)
open Kepler.Nli.RestCompact.SharedW0


private theorem v4_lmMask_perm (cfg : RestFormulaCfg)
    (hlm_v4 : cfg.lmMask 1 = true ∧ cfg.lmMask 2 = true ∧ cfg.lmMask 4 = true ∧ cfg.lmMask 5 = true)
    (p : Fin 6 → Fin 6) (hp : p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) (i : Fin 6) :
    cfg.lmMask (p i) = cfg.lmMask i := by
  rcases hp with rfl | rfl | rfl <;> fin_cases i <;>
    simp [cOxIdx1, cOxIdx2, cOxIdx3, vec6, hlm_v4.1, hlm_v4.2.1, hlm_v4.2.2.1, hlm_v4.2.2.2]

private theorem v4_invol {p : Fin 6 → Fin 6} (hp : p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) (i : Fin
  6) :
    p (p i) = i := by
  rcases hp with rfl | rfl | rfl <;> fin_cases i <;> rfl

private theorem v4_pin_of_not_mem {S : Finset (Fin 6)} {root : CBox6} {p : Fin 6 → Fin 6}
    (hp : p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3)
    (hpin : ∀ k ∈ S, p k ∉ S → (qrToQ (root.hi (p k)) : ℝ) ≤ 2)
    {x : Fin 6 → ℝ} (hpx : (tBox root).mem (permAct p x))
    (hnot : ¬∀ k ∈ S, p k ∈ S) : ∃ k ∈ S, x k ≤ 2 := by
  push Not at hnot
  obtain ⟨k, hkS, hpk_not⟩ := hnot
  have hpx_pk := (hpx (p k)).2
  have hval : permAct p x (p k) = x k := by unfold permAct; rw [v4_invol hp k]
  rw [hval] at hpx_pk
  exact ⟨k, hkS, le_trans hpx_pk (hpin k hkS hpk_not)⟩

private theorem v4_pin_wings {S : Finset (Fin 6)} {root : CBox6}
    (hS_sub : ∀ k ∈ S, k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5)
    (hpin : ∀ i : Fin 6, (i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5) → i ∉ S → (qrToQ (root.hi i) : ℝ) ≤ 2)
    {p : Fin 6 → Fin 6} (hp : p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) :
    ∀ k ∈ S, p k ∉ S → (qrToQ (root.hi (p k)) : ℝ) ≤ 2 := by
  intro k hkS hpk_not
  have hk_wing : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 5 := by
    rcases hS_sub k hkS with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · have : p 3 = 3 := by rcases hp with rfl | rfl | rfl <;> rfl
      rw [this] at hpk_not; exact absurd hkS hpk_not
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hpk_wing : p k = 1 ∨ p k = 2 ∨ p k = 4 ∨ p k = 5 := by
    rcases hp with rfl | rfl | rfl <;> rcases hk_wing with rfl | rfl | rfl | rfl <;>
      simp [cOxIdx1, cOxIdx2, cOxIdx3, vec6]
  exact hpin (p k) hpk_wing hpk_not

/-! ## 4. Universal 3-Axis `{a, b, c}` Downward-Fermat Cube (`cgs = [.rad2Gt2]`) -/

private theorem fermat_cube3_rad2_step (cfg : RestFormulaCfg) (ax1 ax2 ax3 : Fin 6)
    (hlm123 : cfg.lmMask ax1 = true ∧ cfg.lmMask ax2 = true ∧ cfg.lmMask ax3 = true)
    (base : Fin 6 → ℝ)
    (hdom_all : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, (if i = ax1 ∨ i = ax2 ∨ i = ax3 then 2 else base i) ≤
      x i ∧
        x i ≤ (if i = ax1 ∨ i = ax2 ∨ i = ax3 then 2 * hminus else base i)) → RestCornerDom x)
    (hlm_all : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, (if i = ax1 ∨ i = ax2 ∨ i = ax3 then 2 else base i) ≤
      x i ∧
        x i ≤ (if i = ax1 ∨ i = ax2 ∨ i = ax3 then 2 * hminus else base i)) →
      ∀ i : Fin 6, if cfg.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i) :
    let P : (Fin 6 → ℝ) → Prop := fun x =>
      0 < restGamma4F cfg x ∨ yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2
    ∀ (S : Finset (Fin 6)), (∀ k ∈ S, k = ax1 ∨ k = ax2 ∨ k = ax3) →
      (∀ k ∈ S, ∀ x, (∀ i, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
        (∀ j, (j = ax1 ∨ j = ax2 ∨ j = ax3) → 2 ≤ x j ∧ x j ≤ (if j ∈ S then 2 * hminus else 2)) → x
          k = 2 → P x) →
      (∀ x, (∀ i, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
        (∀ j, (j = ax1 ∨ j = ax2 ∨ j = ax3) → 2 ≤ x j ∧ x j ≤ (if j ∈ S then 2 * hminus else 2)) →
        (∀ k ∈ S, 2 < x k) →
        0 < restGamma4F cfg x ∨ (∃ k ∈ S, 0 < restDerivTarget k cfg x) ∨
          yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2) →
      ∀ x, (∀ i, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
        (∀ j, (j = ax1 ∨ j = ax2 ∨ j = ax3) → 2 ≤ x j ∧ x j ≤ (if j ∈ S then 2 * hminus else 2)) → P
          x := by
  intro P S hS_sub hfaces hbulk x hfix hbox
  have h2m : (2 : ℝ) ≤ 2 * hminus := by linarith [nb17_two_hminus_bounds.1]
  let lo : Fin 6 → ℝ := fun i => if i = ax1 ∨ i = ax2 ∨ i = ax3 then 2 else base i
  let hi : Fin 6 → ℝ := fun i => if i = ax1 ∨ i = ax2 ∨ i = ax3 then (if i ∈ S then 2 * hminus
    else 2) else base i
  have hsub_all : ∀ z : Fin 6 → ℝ, (∀ i, lo i ≤ z i ∧ z i ≤ hi i) →
      ∀ i, (if i = ax1 ∨ i = ax2 ∨ i = ax3 then 2 else base i) ≤ z i ∧
           z i ≤ (if i = ax1 ∨ i = ax2 ∨ i = ax3 then 2 * hminus else base i) := fun z hz i => by
    have hzi := hz i; by_cases h : i = ax1 ∨ i = ax2 ∨ i = ax3
    · simp only [lo, hi, h, ↓reduceIte] at hzi ⊢; exact ⟨hzi.1, le_trans hzi.2 (by split_ifs <;>
      linarith)⟩
    · simpa only [lo, hi, h, ↓reduceIte] using hzi
  have hfix_z : ∀ z : Fin 6 → ℝ, (∀ i, lo i ≤ z i ∧ z i ≤ hi i) → ∀ i, i ≠ ax1 → i ≠ ax2 → i ≠ ax3
    → z i = base i := fun z hz i h1 h2 h3 => by
    have hn : ¬(i = ax1 ∨ i = ax2 ∨ i = ax3) := by tauto
    have hzi := hz i; simp only [lo, hi, hn, ↓reduceIte] at hzi; exact le_antisymm hzi.2 hzi.1
  have hbox_z : ∀ z : Fin 6 → ℝ, (∀ i, lo i ≤ z i ∧ z i ≤ hi i) →
      ∀ j, (j = ax1 ∨ j = ax2 ∨ j = ax3) → 2 ≤ z j ∧ z j ≤ (if j ∈ S then 2 * hminus else 2) :=
    fun z hz j hj => by simpa only [lo, hi, hj, ↓reduceIte] using hz j
  refine pos_of_downward_fermat_left (S := S) (a := lo) (b := hi)
    (G := fun z => yOfX rad2X (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) > 2)
    (restGamma4F_continuousOn cfg (S := Set.pi Set.univ fun i => Set.Icc (lo i) (hi i))
      (fun z hz i => by linarith [((hdom_all z (hsub_all z fun j => hz j (Set.mem_univ j))).2.2.1
        i).1])
      (fun z hz => (hdom_all z (hsub_all z fun j => hz j (Set.mem_univ j))).2.2.2))
    (fun y z hzy hyb _ hGz => rad2Gt2_downward
      (hdom_all y (hsub_all y fun i => ⟨le_trans (hzy i).1 (hzy i).2, hyb i⟩))
      (hdom_all z (hsub_all z fun i => ⟨(hzy i).1, le_trans (hzy i).2 (hyb i)⟩)) (fun i => (hzy
        i).2) hGz)
    (fun k hkS z hz hzk => hfaces k hkS z (hfix_z z hz) (hbox_z z hz) (by rwa [show lo k = 2 by
      simp [lo, hS_sub k hkS]] at hzk))
    (fun z hz hgt => by
      have hgt2 : ∀ k ∈ S, 2 < z k := fun k hkS => by have := hgt k hkS; rwa [show lo k = 2 by
        simp [lo, hS_sub k hkS]] at this
      rcases hbulk z (hfix_z z hz) (hbox_z z hz) hgt2 with hF | ⟨k, hkS, hD⟩ | hR
      · exact Or.inl hF
      · have hlmk : cfg.lmMask k = true := by rcases hS_sub k hkS with rfl | rfl | rfl; exacts
        [hlm123.1, hlm123.2.1, hlm123.2.2]
        have hdz := hdom_all z (hsub_all z hz)
        exact Or.inr (Or.inr ⟨k, hkS, restDerivTarget k cfg z / Real.sqrt (deltaXY z),
          restGamma4F_hasDerivWithinAt_axis k cfg z (fun i => by linarith [(hdz.2.2.1 i).1])
            hdz.2.2.2
            (hlm_all z (hsub_all z hz)) (fun h => by rw [hlmk] at h; cases h),
          div_pos hD (Real.sqrt_pos.mpr hdz.2.2.2)⟩)
      · exact Or.inr (Or.inl hR))
    x (fun i => by
      by_cases h : i = ax1 ∨ i = ax2 ∨ i = ax3
      · simpa only [lo, hi, h, ↓reduceIte] using hbox i h
      · simp only [lo, hi, h, ↓reduceIte]; have heq := hfix i (by tauto) (by tauto) (by tauto);
        exact ⟨le_of_eq heq.symm, le_of_eq heq⟩)

theorem fermat_cube3_rad2 (cfg : RestFormulaCfg) (ax1 ax2 ax3 : Fin 6)
    (h12 : ax1 ≠ ax2) (h13 : ax1 ≠ ax3) (h23 : ax2 ≠ ax3)
    (hlm123 : cfg.lmMask ax1 = true ∧ cfg.lmMask ax2 = true ∧ cfg.lmMask ax3 = true)
    (base : Fin 6 → ℝ)
    (hdom_all : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, (if i = ax1 ∨ i = ax2 ∨ i = ax3 then 2 else base i) ≤
      x i ∧
        x i ≤ (if i = ax1 ∨ i = ax2 ∨ i = ax3 then 2 * hminus else base i)) → RestCornerDom x)
    (hlm_all : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, (if i = ax1 ∨ i = ax2 ∨ i = ax3 then 2 else base i) ≤
      x i ∧
        x i ≤ (if i = ax1 ∨ i = ax2 ∨ i = ax3 then 2 * hminus else base i)) →
      ∀ i : Fin 6, if cfg.lmMask i then x i ≤ 2 * h0 else 2 * h0 ≤ x i)
    (h000 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
      x ax1 = 2 → x ax2 = 2 → x ax3 = 2 →
      0 < restGamma4F cfg x ∨ yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2)
    (h100 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
      2 < x ax1 → x ax1 ≤ 2 * hminus → x ax2 = 2 → x ax3 = 2 →
      0 < restGamma4F cfg x ∨ 0 < restDerivTarget ax1 cfg x ∨
        yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2)
    (h010 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
      x ax1 = 2 → 2 < x ax2 → x ax2 ≤ 2 * hminus → x ax3 = 2 →
      0 < restGamma4F cfg x ∨ 0 < restDerivTarget ax2 cfg x ∨
        yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2)
    (h001 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
      x ax1 = 2 → x ax2 = 2 → 2 < x ax3 → x ax3 ≤ 2 * hminus →
      0 < restGamma4F cfg x ∨ 0 < restDerivTarget ax3 cfg x ∨
        yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2)
    (h110 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
      2 < x ax1 → x ax1 ≤ 2 * hminus → 2 < x ax2 → x ax2 ≤ 2 * hminus → x ax3 = 2 →
      0 < restGamma4F cfg x ∨ (∃ k ∈ ({ax1, ax2} : Finset (Fin 6)), 0 < restDerivTarget k cfg x) ∨
        yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2)
    (h101 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
      2 < x ax1 → x ax1 ≤ 2 * hminus → x ax2 = 2 → 2 < x ax3 → x ax3 ≤ 2 * hminus →
      0 < restGamma4F cfg x ∨ (∃ k ∈ ({ax1, ax3} : Finset (Fin 6)), 0 < restDerivTarget k cfg x) ∨
        yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2)
    (h011 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
      x ax1 = 2 → 2 < x ax2 → x ax2 ≤ 2 * hminus → 2 < x ax3 → x ax3 ≤ 2 * hminus →
      0 < restGamma4F cfg x ∨ (∃ k ∈ ({ax2, ax3} : Finset (Fin 6)), 0 < restDerivTarget k cfg x) ∨
        yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2)
    (h111 : ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
      2 < x ax1 → x ax1 ≤ 2 * hminus → 2 < x ax2 → x ax2 ≤ 2 * hminus →
      2 < x ax3 → x ax3 ≤ 2 * hminus →
      0 < restGamma4F cfg x ∨ (∃ k ∈ ({ax1, ax2, ax3} : Finset (Fin 6)), 0 < restDerivTarget k cfg
        x) ∨
        yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2) :
    ∀ x : Fin 6 → ℝ, (∀ i : Fin 6, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
      2 ≤ x ax1 → x ax1 ≤ 2 * hminus → 2 ≤ x ax2 → x ax2 ≤ 2 * hminus →
      2 ≤ x ax3 → x ax3 ≤ 2 * hminus →
      0 < restGamma4F cfg x ∨ yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2 := by
  let P : (Fin 6 → ℝ) → Prop := fun x =>
    0 < restGamma4F cfg x ∨ yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2
  have hstep := fermat_cube3_rad2_step cfg ax1 ax2 ax3 hlm123 base hdom_all hlm_all
  -- Induct on `S ⊆ {ax1, ax2, ax3}` by cardinality (covers all 8 subsets in one shot!)
  have hcube : ∀ (n : ℕ) (S : Finset (Fin 6)), S.card = n → (∀ k ∈ S, k = ax1 ∨ k = ax2 ∨ k = ax3) →
      ∀ x, (∀ i, i ≠ ax1 → i ≠ ax2 → i ≠ ax3 → x i = base i) →
        (∀ j, (j = ax1 ∨ j = ax2 ∨ j = ax3) → 2 ≤ x j ∧ x j ≤ (if j ∈ S then 2 * hminus else 2)) → P
          x := by
    intro n; induction n with
    | zero =>
      intro S hcard _ x hfix hbox
      have hSe : S = ∅ := Finset.card_eq_zero.mp hcard; subst hSe
      have hx1 := hbox ax1 (Or.inl rfl); have hx2 := hbox ax2 (Or.inr (Or.inl rfl)); have hx3 :=
        hbox ax3 (Or.inr (Or.inr rfl))
      simp only [Finset.notMem_empty, ↓reduceIte] at hx1 hx2 hx3
      exact h000 x hfix (le_antisymm hx1.2 hx1.1) (le_antisymm hx2.2 hx2.1) (le_antisymm hx3.2
        hx3.1)
    | succ m ih =>
      intro S hcard hS_sub x hfix hbox
      refine hstep S hS_sub
        (fun k hkS z hfz hbz hzk =>
          ih (S.erase k) (by rw [Finset.card_erase_of_mem hkS, hcard]; omega)
          (fun j hj => hS_sub j (Finset.mem_of_mem_erase hj)) z hfz fun j hj => by
            by_cases hjk : j = k
            · subst hjk; simp [hzk]
            · have := hbz j hj; simpa [Finset.mem_erase, hjk] using this)
        (fun z hfz hbz hgt => by
          have hb1 := hbz ax1 (Or.inl rfl); have hb2 := hbz ax2 (Or.inr (Or.inl rfl)); have hb3 :=
            hbz ax3 (Or.inr (Or.inr rfl))
          by_cases h1 : ax1 ∈ S <;> by_cases h2 : ax2 ∈ S <;> by_cases h3 : ax3 ∈ S
          · simp only [h1, h2, h3, ↓reduceIte] at hb1 hb2 hb3
            have hSeq : S = {ax1, ax2, ax3} := by
              ext j
              constructor
              · intro hj
                rcases hS_sub j hj with rfl | rfl | rfl
                · simp
                · simp
                · simp
              · intro hj
                simp only [Finset.mem_insert, Finset.mem_singleton] at hj
                rcases hj with rfl | rfl | rfl <;> assumption
            rw [hSeq]; exact h111 z hfz (hgt ax1 h1) hb1.2 (hgt ax2 h2) hb2.2 (hgt ax3 h3) hb3.2
          · simp only [h1, h2, h3, ↓reduceIte] at hb1 hb2 hb3
            have hSeq : S = {ax1, ax2} := by
              ext j
              constructor
              · intro hj
                rcases hS_sub j hj with rfl | rfl | rfl
                · simp
                · simp
                · exact absurd hj h3
              · intro hj
                simp only [Finset.mem_insert, Finset.mem_singleton] at hj
                rcases hj with rfl | rfl <;> assumption
            rw [hSeq]; exact h110 z hfz (hgt ax1 h1) hb1.2 (hgt ax2 h2) hb2.2 (le_antisymm hb3.2
              hb3.1)
          · simp only [h1, h2, h3, ↓reduceIte] at hb1 hb2 hb3
            have hSeq : S = {ax1, ax3} := by
              ext j
              constructor
              · intro hj
                rcases hS_sub j hj with rfl | rfl | rfl
                · simp
                · exact absurd hj h2
                · simp
              · intro hj
                simp only [Finset.mem_insert, Finset.mem_singleton] at hj
                rcases hj with rfl | rfl <;> assumption
            rw [hSeq]; exact h101 z hfz (hgt ax1 h1) hb1.2 (le_antisymm hb2.2 hb2.1) (hgt ax3 h3)
              hb3.2
          · simp only [h1, h2, h3, ↓reduceIte] at hb1 hb2 hb3
            rcases h100 z hfz (hgt ax1 h1) hb1.2 (le_antisymm hb2.2 hb2.1) (le_antisymm hb3.2 hb3.1)
              with hF | hD | hR
            · exact Or.inl hF
            · exact Or.inr (Or.inl ⟨ax1, h1, hD⟩)
            · exact Or.inr (Or.inr hR)
          · simp only [h1, h2, h3, ↓reduceIte] at hb1 hb2 hb3
            have hSeq : S = {ax2, ax3} := by
              ext j
              constructor
              · intro hj
                rcases hS_sub j hj with rfl | rfl | rfl
                · exact absurd hj h1
                · simp
                · simp
              · intro hj
                simp only [Finset.mem_insert, Finset.mem_singleton] at hj
                rcases hj with rfl | rfl <;> assumption
            rw [hSeq]; exact h011 z hfz (le_antisymm hb1.2 hb1.1) (hgt ax2 h2) hb2.2 (hgt ax3 h3)
              hb3.2
          · simp only [h1, h2, h3, ↓reduceIte] at hb1 hb2 hb3
            rcases h010 z hfz (le_antisymm hb1.2 hb1.1) (hgt ax2 h2) hb2.2 (le_antisymm hb3.2 hb3.1)
              with hF | hD | hR
            · exact Or.inl hF
            · exact Or.inr (Or.inl ⟨ax2, h2, hD⟩)
            · exact Or.inr (Or.inr hR)
          · simp only [h1, h2, h3, ↓reduceIte] at hb1 hb2 hb3
            rcases h001 z hfz (le_antisymm hb1.2 hb1.1) (le_antisymm hb2.2 hb2.1) (hgt ax3 h3) hb3.2
              with hF | hD | hR
            · exact Or.inl hF
            · exact Or.inr (Or.inl ⟨ax3, h3, hD⟩)
            · exact Or.inr (Or.inr hR)
          · have hSe : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj => by
              rcases hS_sub j hj with rfl | rfl | rfl <;> contradiction
            rw [hSe] at hcard; simp at hcard)
        x hfix hbox
  intro x hfix h1l h1h h2l h2h h3l h3h
  exact hcube _ {ax1, ax2, ax3} rfl (fun k hk => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    exact hk) x hfix fun j hj => by
    rcases hj with rfl | rfl | rfl <;> simp [h1l, h1h, h2l, h2h, h3l, h3h]

/-! ## 5. 5-Wing `{1, 2, 3, 4, 5}` `V4` Downward-Fermat Cascade (`cgs = []`) -/

private theorem v4_fermat_box (cfg : RestFormulaCfg) (y1 : ℝ)
    (h1l : (2.4635 : ℝ) ≤ y1) (h1h : y1 ≤ 2.6508)
    (hlm0 : if cfg.lmMask 0 then y1 ≤ 2 * h0 else 2 * h0 ≤ y1)
    (hlm_w : cfg.lmMask 1 = true ∧ cfg.lmMask 2 = true ∧ cfg.lmMask 3 = true ∧
      cfg.lmMask 4 = true ∧ cfg.lmMask 5 = true) :
    ∀ (S : Finset (Fin 6)), 0 ∉ S →
      (∀ k ∈ S, ∀ z, z 0 = y1 → (∀ i : Fin 6, i ≠ 0 → 2 ≤ z i ∧ z i ≤ (if i ∈ S then 2 * hminus else
        2)) →
        z k = 2 → 0 < restGamma4F cfg z) →
      (∀ z, z 0 = y1 → (∀ i : Fin 6, i ≠ 0 → 2 ≤ z i ∧ z i ≤ (if i ∈ S then 2 * hminus else 2)) →
        (∀ k ∈ S, 2 < z k) → 0 < restGamma4F cfg z ∨ (∃ k ∈ S, 0 < restDerivTarget k cfg z)) →
      ∀ x, x 0 = y1 → (∀ i : Fin 6, i ≠ 0 → 2 ≤ x i ∧ x i ≤ (if i ∈ S then 2 * hminus else 2)) →
        0 < restGamma4F cfg x := by
  intro S h0S hfaces hbulk x hx0 hbox
  let lo : Fin 6 → ℝ := fun i => if i = 0 then y1 else 2
  let hi : Fin 6 → ℝ := fun i => if i = 0 then y1 else if i ∈ S then 2 * hminus else 2
  have hdom_z : ∀ z : Fin 6 → ℝ, (∀ i, lo i ≤ z i ∧ z i ≤ hi i) → RestCornerDom z := fun z hz =>
    by
    have hz0 : z 0 = y1 := le_antisymm (by simpa [hi] using (hz 0).2) (by simpa [lo] using (hz
      0).1)
    refine restCornerDom_of_bounds (by linarith) (by linarith) fun i => ?_
    by_cases hi0 : i = 0
    · subst hi0; exact ⟨by linarith [hz0], by linarith [hz0, two_hplus_le_sqrt8, two_hplus_eq]⟩
    · have hzi := hz i; simp only [lo, hi, hi0, ↓reduceIte] at hzi
      exact ⟨hzi.1, le_trans hzi.2 (by split_ifs <;> linarith [two_hminus_le_sqrt8,
        nb17_two_hminus_bounds.1])⟩
  have hlm_z : ∀ z : Fin 6 → ℝ, (∀ i, lo i ≤ z i ∧ z i ≤ hi i) → ∀ i, if cfg.lmMask i then z i ≤ 2
    * h0 else 2 * h0 ≤ z i := fun z hz i => by
    have hz0 : z 0 = y1 := le_antisymm (by simpa [hi] using (hz 0).2) (by simpa [lo] using (hz
      0).1)
    have hzi := (hz i).2
    by_cases hi0 : i = 0
    · subst hi0; rwa [hz0]
    · have hi_w : cfg.lmMask i = true := by
        fin_cases i
        · exact absurd rfl hi0
        · exact hlm_w.1
        · exact hlm_w.2.1
        · exact hlm_w.2.2.1
        · exact hlm_w.2.2.2.1
        · exact hlm_w.2.2.2.2
      simp only [hi, hi0, ↓reduceIte] at hzi
      simp only [hi_w, ↓reduceIte]
      split_ifs at hzi <;> linarith [two_hminus_lt_two_h0, two_h0_eq]
  have hres := pos_of_downward_fermat_left (S := S) (a := lo) (b := hi) (G := fun _ => False)
    (restGamma4F_continuousOn cfg (S := Set.pi Set.univ fun i => Set.Icc (lo i) (hi i))
      (fun z hz i => by linarith [((hdom_z z fun j => hz j (Set.mem_univ j)).2.2.1 i).1])
      (fun z hz => (hdom_z z fun j => hz j (Set.mem_univ j)).2.2.2))
    (fun _ _ _ _ _ h => False.elim h)
    (fun k hkS z hz hzk => by
      have hk0 : k ≠ 0 := fun h => h0S (h ▸ hkS)
      have hz0 : z 0 = y1 := le_antisymm (by simpa [hi] using (hz 0).2) (by simpa [lo] using (hz
        0).1)
      exact Or.inl (hfaces k hkS z hz0 (fun i hi0 => by simpa [lo, hi, hi0] using hz i) (by simpa
        [lo, hk0] using hzk)))
    (fun z hz hgt => by
      have hz0 : z 0 = y1 := le_antisymm (by simpa [hi] using (hz 0).2) (by simpa [lo] using (hz
        0).1)
      have hgt2 : ∀ k ∈ S, 2 < z k := fun k hkS => by
        have hk0 : k ≠ 0 := fun h => h0S (h ▸ hkS); simpa [lo, hk0] using hgt k hkS
      rcases hbulk z hz0 (fun i hi0 => by simpa [lo, hi, hi0] using hz i) hgt2 with hF | ⟨k, hkS,
        hD⟩
      · exact Or.inl hF
      · have hlmk : cfg.lmMask k = true := by
          rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hkS h0S
          · exact hlm_w.1
          · exact hlm_w.2.1
          · exact hlm_w.2.2.1
          · exact hlm_w.2.2.2.1
          · exact hlm_w.2.2.2.2
        have hdz := hdom_z z hz
        exact Or.inr (Or.inr ⟨k, hkS, restDerivTarget k cfg z / Real.sqrt (deltaXY z),
          restGamma4F_hasDerivWithinAt_axis k cfg z (fun i => by linarith [(hdz.2.2.1 i).1])
            hdz.2.2.2
            (hlm_z z hz) (fun h => by rw [hlmk] at h; cases h),
          div_pos hD (Real.sqrt_pos.mpr hdz.2.2.2)⟩))
    x (fun i => by
      by_cases hi0 : i = 0
      · subst hi0
        simp [lo, hi, hx0]
      · simpa [lo, hi, hi0] using hbox i hi0)
  exact hres.resolve_right id

private theorem vec6_eta (z : Fin 6 → ℝ) :
    z = vec6 (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) := by
  funext i
  fin_cases i <;> rfl

private theorem singletonWingBounds :
    ∀ z : Fin 6 → ℝ, (∀ i, i ≠ 0 → 2 ≤ z i ∧ z i ≤ (if i ∈ ({3} : Finset (Fin 6)) then
      2 * hminus else 2)) →
      z 1 = 2 ∧ z 2 = 2 ∧ z 4 = 2 ∧ z 5 = 2 ∧ 2 ≤ z 3 ∧ z 3 ≤ 2 * hminus := by
    intro z h
    have h1 : 2 ≤ z 1 ∧ z 1 ≤ 2 := by simpa using h 1 (by decide)
    have h2 : 2 ≤ z 2 ∧ z 2 ≤ 2 := by simpa using h 2 (by decide)
    have h3 : 2 ≤ z 3 ∧ z 3 ≤ 2 * hminus := by simpa using h 3 (by decide)
    have h4 : 2 ≤ z 4 ∧ z 4 ≤ 2 := by simpa using h 4 (by decide)
    have h5 : 2 ≤ z 5 ∧ z 5 ≤ 2 := by simpa using h 5 (by decide)
    exact ⟨le_antisymm h1.2 h1.1, le_antisymm h2.2 h2.1, le_antisymm h4.2 h4.1, le_antisymm h5.2
      h5.1, h3.1, h3.2⟩

private theorem v4_fermat_cascade_two (cfg : RestFormulaCfg) (y1 : ℝ)
    (h1l : (2.4635 : ℝ) ≤ y1) (h1h : y1 ≤ 2.6508)
    (hlm0 : if cfg.lmMask 0 then y1 ≤ 2 * h0 else 2 * h0 ≤ y1)
    (hlm_w : cfg.lmMask 1 = true ∧ cfg.lmMask 2 = true ∧ cfg.lmMask 3 = true ∧
      cfg.lmMask 4 = true ∧ cfg.lmMask 5 = true)
    (hy4eq2 : ∀ y2 y3 y5 y6 : ℝ,
      2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
      2 ≤ y5 → y5 ≤ 2 * hminus → 2 ≤ y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 y2 y3 2 y5 y6))
    (hp2356 : ∀ y4, 2 < y4 → y4 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 2 y4 2 2) ∨ 0 < restDerivTarget 3 cfg (vec6 y1 2 2 y4 2 2))
    (hp235 : ∀ y4 y6, 2 < y4 → y4 ≤ 2 * hminus → 2 < y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 2 y4 2 y6) ∨
      (∃ k ∈ ({3, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 2 y4 2 y6))) :
    ∀ y4 y6, 2 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 2 y4 2 y6) := by
  have h2m : (2 : ℝ) ≤ 2 * hminus := by linarith [nb17_two_hminus_bounds.1]
  have hrun := v4_fermat_box cfg y1 h1l h1h hlm0 hlm_w
  -- Layer 1: S = {3}
  have c3 : ∀ y4, 2 ≤ y4 → y4 ≤ 2 * hminus → 0 < restGamma4F cfg (vec6 y1 2 2 y4 2 2) := fun y4 h4l
    h4h =>
    hrun {3} (by decide)
      (fun k hk z hz0 hbz hzk => by
        simp only [Finset.mem_singleton] at hk
        subst hk
        obtain ⟨e1, e2, e4, e5, _, _⟩ := singletonWingBounds z hbz
        rw [vec6_eta z, hz0, e1, e2, hzk, e4, e5]
        exact hy4eq2 2 2 2 2 le_rfl h2m le_rfl h2m le_rfl h2m le_rfl h2m)
      (fun z hz0 hbz hgt => by
        obtain ⟨e1, e2, e4, e5, _, h3h⟩ := singletonWingBounds z hbz
        rw [vec6_eta z, hz0, e1, e2, e4, e5]
        exact (hp2356 (z 3) (hgt 3 (by simp)) h3h).imp id fun hD => ⟨3, by simp, hD⟩)
      (vec6 y1 2 2 y4 2 2) rfl (fun i hi => by fin_cases i <;> simp [vec6, h4l, h4h] at hi ⊢)
  -- Layer 2: S = {3, 5} and V4 orbit
  intro y4 y6 h4l h4h h6l h6h
  exact hrun {3, 5} (by decide)
    (fun k hk z hz0 hbz hzk => by
      have h1 : 2 ≤ z 1 ∧ z 1 ≤ 2 := by simpa using hbz 1 (by decide)
      have h2 : 2 ≤ z 2 ∧ z 2 ≤ 2 := by simpa using hbz 2 (by decide)
      have h3 : 2 ≤ z 3 ∧ z 3 ≤ 2 * hminus := by simpa using hbz 3 (by decide)
      have h4 : 2 ≤ z 4 ∧ z 4 ≤ 2 := by simpa using hbz 4 (by decide)
      have h5 : 2 ≤ z 5 ∧ z 5 ≤ 2 * hminus := by simpa using hbz 5 (by decide)
      rw [vec6_eta z, hz0, le_antisymm h1.2 h1.1, le_antisymm h2.2 h2.1, le_antisymm h4.2 h4.1]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · rw [hzk]; exact hy4eq2 2 2 2 (z 5) le_rfl h2m le_rfl h2m le_rfl h2m h5.1 h5.2
      · rw [hzk]; exact c3 (z 3) h3.1 h3.2)
    (fun z hz0 hbz hgt => by
      have h1 : 2 ≤ z 1 ∧ z 1 ≤ 2 := by simpa using hbz 1 (by decide)
      have h2 : 2 ≤ z 2 ∧ z 2 ≤ 2 := by simpa using hbz 2 (by decide)
      have h3 : 2 ≤ z 3 ∧ z 3 ≤ 2 * hminus := by simpa using hbz 3 (by decide)
      have h4 : 2 ≤ z 4 ∧ z 4 ≤ 2 := by simpa using hbz 4 (by decide)
      have h5 : 2 ≤ z 5 ∧ z 5 ≤ 2 * hminus := by simpa using hbz 5 (by decide)
      rw [vec6_eta z, hz0, le_antisymm h1.2 h1.1, le_antisymm h2.2 h2.1, le_antisymm h4.2 h4.1]
      exact hp235 (z 3) (z 5) (hgt 3 (by simp)) h3.2 (hgt 5 (by simp)) h5.2)
    (vec6 y1 2 2 y4 2 y6) rfl (fun i hi => by
      fin_cases i <;> simp [vec6, h4l, h4h, h6l, h6h] at hi ⊢)

theorem v4_fermat_cascade_5 (cfg : RestFormulaCfg) (y1 : ℝ)
    (h1l : (2.4635 : ℝ) ≤ y1) (h1h : y1 ≤ 2.6508)
    (hlm0 : if cfg.lmMask 0 then y1 ≤ 2 * h0 else 2 * h0 ≤ y1)
    (hlm_w : cfg.lmMask 1 = true ∧ cfg.lmMask 2 = true ∧ cfg.lmMask 3 = true ∧
      cfg.lmMask 4 = true ∧ cfg.lmMask 5 = true)
    (hy4eq2 : ∀ y2 y3 y5 y6 : ℝ,
      2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
      2 ≤ y5 → y5 ≤ 2 * hminus → 2 ≤ y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 y2 y3 2 y5 y6))
    (hp2356 : ∀ y4, 2 < y4 → y4 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 2 y4 2 2) ∨ 0 < restDerivTarget 3 cfg (vec6 y1 2 2 y4 2 2))
    (hp235 : ∀ y4 y6, 2 < y4 → y4 ≤ 2 * hminus → 2 < y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 2 y4 2 y6) ∨
      (∃ k ∈ ({3, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 2 y4 2 y6)))
    (hp23 : ∀ y4 y5 y6, 2 < y4 → y4 ≤ 2 * hminus → 2 < y5 → y5 ≤ 2 * hminus → 2 < y6 → y6 ≤ 2 *
      hminus →
      0 < restGamma4F cfg (vec6 y1 2 2 y4 y5 y6) ∨
      (∃ k ∈ ({3, 4, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 2 y4 y5 y6)))
    (hp25 : ∀ y3 y4 y6, 2 < y3 → y3 ≤ 2 * hminus → 2 < y4 → y4 ≤ 2 * hminus → 2 < y6 → y6 ≤ 2 *
      hminus →
      0 < restGamma4F cfg (vec6 y1 2 y3 y4 2 y6) ∨
      (∃ k ∈ ({2, 3, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 y3 y4 2 y6)))
    (hp26 : ∀ y3 y4 y5, 2 < y3 → y3 ≤ 2 * hminus → 2 < y4 → y4 ≤ 2 * hminus → 2 < y5 → y5 ≤ 2 *
      hminus →
      0 < restGamma4F cfg (vec6 y1 2 y3 y4 y5 2) ∨
      (∃ k ∈ ({2, 3, 4} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 y3 y4 y5 2)))
    (hp2 : ∀ y3 y4 y5 y6, 2 < y3 → y3 ≤ 2 * hminus → 2 < y4 → y4 ≤ 2 * hminus →
      2 < y5 → y5 ≤ 2 * hminus → 2 < y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 y3 y4 y5 y6) ∨
      (∃ k ∈ ({2, 3, 4, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 y3 y4 y5 y6)))
    (hpnone : ∀ y2 y3 y4 y5 y6, 2 < y2 → y2 ≤ 2 * hminus → 2 < y3 → y3 ≤ 2 * hminus →
      2 < y4 → y4 ≤ 2 * hminus → 2 < y5 → y5 ≤ 2 * hminus → 2 < y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 y2 y3 y4 y5 y6) ∨
      (∃ k ∈ ({1, 2, 3, 4, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 y2 y3 y4 y5
        y6))) :
    ∀ y2 y3 y4 y5 y6 : ℝ,
      2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
      2 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus →
      2 ≤ y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 y2 y3 y4 y5 y6) := by
  have h2m : (2 : ℝ) ≤ 2 * hminus := by linarith [nb17_two_hminus_bounds.1]
  have hP_v4 : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) →
      ∀ x, 0 < restGamma4F cfg (permAct p x) → 0 < restGamma4F cfg x := fun p hp x h => by
    rwa [restGamma4F_perm_V4 cfg p hp x] at h
  have hrun := v4_fermat_box cfg y1 h1l h1h hlm0 hlm_w
  -- Layers 1 and 2: S = {3}, S = {3, 5} and V4 orbit
  have c35 : ∀ y4 y6, 2 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 2 y4 2 y6) :=
    v4_fermat_cascade_two cfg y1 h1l h1h hlm0 hlm_w hy4eq2 hp2356 hp235
  have c34 : ∀ y4 y5, 2 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 2 y4 y5 2) := fun y4 y5 h4l h4h h5l h5h =>
    hP_v4 cOxIdx1 (Or.inl rfl) _ (by rw [show permAct cOxIdx1 (vec6 y1 2 2 y4 y5 2) = vec6 y1 2 2 y4
      2 y5 by funext i; fin_cases i <;> rfl]; exact c35 y4 y5 h4l h4h h5l h5h)
  have c23 : ∀ y3 y4, 2 ≤ y3 → y3 ≤ 2 * hminus → 2 ≤ y4 → y4 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 y3 y4 2 2) := fun y3 y4 h3l h3h h4l h4h =>
    hP_v4 cOxIdx2 (Or.inr (Or.inl rfl)) _ (by rw [show permAct cOxIdx2 (vec6 y1 2 y3 y4 2 2) = vec6
      y1 2 2 y4 2 y3 by funext i; fin_cases i <;> rfl]; exact c35 y4 y3 h4l h4h h3l h3h)
  -- Layer 3: S = {3,4,5}, {2,3,5}, {2,3,4}
  have c345 : ∀ y4 y5 y6, 2 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus → 2 ≤ y6 → y6 ≤ 2 *
    hminus → 0 < restGamma4F cfg (vec6 y1 2 2 y4 y5 y6) := fun y4 y5 y6 h4l h4h h5l h5h h6l h6h =>
    hrun {3, 4, 5} (by decide)
      (fun k hk z hz0 hbz hzk => by
        have h1 : 2 ≤ z 1 ∧ z 1 ≤ 2 := by simpa using hbz 1 (by decide)
        have h2 : 2 ≤ z 2 ∧ z 2 ≤ 2 := by simpa using hbz 2 (by decide)
        have h3 : 2 ≤ z 3 ∧ z 3 ≤ 2 * hminus := by simpa using hbz 3 (by decide)
        have h4 : 2 ≤ z 4 ∧ z 4 ≤ 2 * hminus := by simpa using hbz 4 (by decide)
        have h5 : 2 ≤ z 5 ∧ z 5 ≤ 2 * hminus := by simpa using hbz 5 (by decide)
        rw [vec6_eta z, hz0, le_antisymm h1.2 h1.1, le_antisymm h2.2 h2.1]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl
        · rw [hzk]; exact hy4eq2 2 2 (z 4) (z 5) le_rfl h2m le_rfl h2m h4.1 h4.2 h5.1 h5.2
        · rw [hzk]; exact c35 (z 3) (z 5) h3.1 h3.2 h5.1 h5.2
        · rw [hzk]; exact c34 (z 3) (z 4) h3.1 h3.2 h4.1 h4.2)
      (fun z hz0 hbz hgt => by
        have h1 : 2 ≤ z 1 ∧ z 1 ≤ 2 := by simpa using hbz 1 (by decide)
        have h2 : 2 ≤ z 2 ∧ z 2 ≤ 2 := by simpa using hbz 2 (by decide)
        have h3 : 2 ≤ z 3 ∧ z 3 ≤ 2 * hminus := by simpa using hbz 3 (by decide)
        have h4 : 2 ≤ z 4 ∧ z 4 ≤ 2 * hminus := by simpa using hbz 4 (by decide)
        have h5 : 2 ≤ z 5 ∧ z 5 ≤ 2 * hminus := by simpa using hbz 5 (by decide)
        rw [vec6_eta z, hz0, le_antisymm h1.2 h1.1, le_antisymm h2.2 h2.1]
        exact hp23 (z 3) (z 4) (z 5) (hgt 3 (by simp)) h3.2 (hgt 4 (by simp)) h4.2 (hgt 5 (by simp))
          h5.2)
      (vec6 y1 2 2 y4 y5 y6) rfl (fun i hi => by fin_cases i <;> simp [vec6, h4l, h4h, h5l, h5h,
        h6l, h6h] at hi ⊢)
  have c235 : ∀ y3 y4 y6, 2 ≤ y3 → y3 ≤ 2 * hminus → 2 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y6 → y6 ≤ 2 *
    hminus → 0 < restGamma4F cfg (vec6 y1 2 y3 y4 2 y6) := fun y3 y4 y6 h3l h3h h4l h4h h6l h6h =>
    hrun {2, 3, 5} (by decide)
      (fun k hk z hz0 hbz hzk => by
        have h1 : 2 ≤ z 1 ∧ z 1 ≤ 2 := by simpa using hbz 1 (by decide)
        have h2 : 2 ≤ z 2 ∧ z 2 ≤ 2 * hminus := by simpa using hbz 2 (by decide)
        have h3 : 2 ≤ z 3 ∧ z 3 ≤ 2 * hminus := by simpa using hbz 3 (by decide)
        have h4 : 2 ≤ z 4 ∧ z 4 ≤ 2 := by simpa using hbz 4 (by decide)
        have h5 : 2 ≤ z 5 ∧ z 5 ≤ 2 * hminus := by simpa using hbz 5 (by decide)
        rw [vec6_eta z, hz0, le_antisymm h1.2 h1.1, le_antisymm h4.2 h4.1]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl
        · rw [hzk]; exact c35 (z 3) (z 5) h3.1 h3.2 h5.1 h5.2
        · rw [hzk]; exact hy4eq2 2 (z 2) 2 (z 5) le_rfl h2m h2.1 h2.2 le_rfl h2m h5.1 h5.2
        · rw [hzk]; exact c23 (z 2) (z 3) h2.1 h2.2 h3.1 h3.2)
      (fun z hz0 hbz hgt => by
        have h1 : 2 ≤ z 1 ∧ z 1 ≤ 2 := by simpa using hbz 1 (by decide)
        have h2 : 2 ≤ z 2 ∧ z 2 ≤ 2 * hminus := by simpa using hbz 2 (by decide)
        have h3 : 2 ≤ z 3 ∧ z 3 ≤ 2 * hminus := by simpa using hbz 3 (by decide)
        have h4 : 2 ≤ z 4 ∧ z 4 ≤ 2 := by simpa using hbz 4 (by decide)
        have h5 : 2 ≤ z 5 ∧ z 5 ≤ 2 * hminus := by simpa using hbz 5 (by decide)
        rw [vec6_eta z, hz0, le_antisymm h1.2 h1.1, le_antisymm h4.2 h4.1]
        exact hp25 (z 2) (z 3) (z 5) (hgt 2 (by simp)) h2.2 (hgt 3 (by simp)) h3.2 (hgt 5 (by simp))
          h5.2)
      (vec6 y1 2 y3 y4 2 y6) rfl (fun i hi => by fin_cases i <;> simp [vec6, h3l, h3h, h4l, h4h,
        h6l, h6h] at hi ⊢)
  have c234 : ∀ y3 y4 y5, 2 ≤ y3 → y3 ≤ 2 * hminus → 2 ≤ y4 → y4 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 *
    hminus → 0 < restGamma4F cfg (vec6 y1 2 y3 y4 y5 2) := fun y3 y4 y5 h3l h3h h4l h4h h5l h5h =>
    hrun {2, 3, 4} (by decide)
      (fun k hk z hz0 hbz hzk => by
        have h1 : 2 ≤ z 1 ∧ z 1 ≤ 2 := by simpa using hbz 1 (by decide)
        have h2 : 2 ≤ z 2 ∧ z 2 ≤ 2 * hminus := by simpa using hbz 2 (by decide)
        have h3 : 2 ≤ z 3 ∧ z 3 ≤ 2 * hminus := by simpa using hbz 3 (by decide)
        have h4 : 2 ≤ z 4 ∧ z 4 ≤ 2 * hminus := by simpa using hbz 4 (by decide)
        have h5 : 2 ≤ z 5 ∧ z 5 ≤ 2 := by simpa using hbz 5 (by decide)
        rw [vec6_eta z, hz0, le_antisymm h1.2 h1.1, le_antisymm h5.2 h5.1]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl
        · rw [hzk]; exact c34 (z 3) (z 4) h3.1 h3.2 h4.1 h4.2
        · rw [hzk]; exact hy4eq2 2 (z 2) (z 4) 2 le_rfl h2m h2.1 h2.2 h4.1 h4.2 le_rfl h2m
        · rw [hzk]; exact c23 (z 2) (z 3) h2.1 h2.2 h3.1 h3.2)
      (fun z hz0 hbz hgt => by
        have h1 : 2 ≤ z 1 ∧ z 1 ≤ 2 := by simpa using hbz 1 (by decide)
        have h2 : 2 ≤ z 2 ∧ z 2 ≤ 2 * hminus := by simpa using hbz 2 (by decide)
        have h3 : 2 ≤ z 3 ∧ z 3 ≤ 2 * hminus := by simpa using hbz 3 (by decide)
        have h4 : 2 ≤ z 4 ∧ z 4 ≤ 2 * hminus := by simpa using hbz 4 (by decide)
        have h5 : 2 ≤ z 5 ∧ z 5 ≤ 2 := by simpa using hbz 5 (by decide)
        rw [vec6_eta z, hz0, le_antisymm h1.2 h1.1, le_antisymm h5.2 h5.1]
        exact hp26 (z 2) (z 3) (z 4) (hgt 2 (by simp)) h2.2 (hgt 3 (by simp)) h3.2 (hgt 4 (by simp))
          h4.2)
      (vec6 y1 2 y3 y4 y5 2) rfl (fun i hi => by fin_cases i <;> simp [vec6, h3l, h3h, h4l, h4h,
        h5l, h5h] at hi ⊢)
  -- Layer 4: S = {2,3,4,5}
  have c2345 : ∀ y3 y4 y5 y6, 2 ≤ y3 → y3 ≤ 2 * hminus → 2 ≤ y4 → y4 ≤ 2 * hminus →
      2 ≤ y5 → y5 ≤ 2 * hminus → 2 ≤ y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 y3 y4 y5 y6) := fun y3 y4 y5 y6 h3l h3h h4l h4h h5l h5h h6l h6h
        =>
    hrun {2, 3, 4, 5} (by decide)
      (fun k hk z hz0 hbz hzk => by
        have h1 : 2 ≤ z 1 ∧ z 1 ≤ 2 := by simpa using hbz 1 (by decide)
        have h2 : 2 ≤ z 2 ∧ z 2 ≤ 2 * hminus := by simpa using hbz 2 (by decide)
        have h3 : 2 ≤ z 3 ∧ z 3 ≤ 2 * hminus := by simpa using hbz 3 (by decide)
        have h4 : 2 ≤ z 4 ∧ z 4 ≤ 2 * hminus := by simpa using hbz 4 (by decide)
        have h5 : 2 ≤ z 5 ∧ z 5 ≤ 2 * hminus := by simpa using hbz 5 (by decide)
        rw [vec6_eta z, hz0, le_antisymm h1.2 h1.1]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl | rfl
        · rw [hzk]; exact c345 (z 3) (z 4) (z 5) h3.1 h3.2 h4.1 h4.2 h5.1 h5.2
        · rw [hzk]; exact hy4eq2 2 (z 2) (z 4) (z 5) le_rfl h2m h2.1 h2.2 h4.1 h4.2 h5.1 h5.2
        · rw [hzk]; exact c235 (z 2) (z 3) (z 5) h2.1 h2.2 h3.1 h3.2 h5.1 h5.2
        · rw [hzk]; exact c234 (z 2) (z 3) (z 4) h2.1 h2.2 h3.1 h3.2 h4.1 h4.2)
      (fun z hz0 hbz hgt => by
        have h1 : 2 ≤ z 1 ∧ z 1 ≤ 2 := by simpa using hbz 1 (by decide)
        have h2 : 2 ≤ z 2 ∧ z 2 ≤ 2 * hminus := by simpa using hbz 2 (by decide)
        have h3 : 2 ≤ z 3 ∧ z 3 ≤ 2 * hminus := by simpa using hbz 3 (by decide)
        have h4 : 2 ≤ z 4 ∧ z 4 ≤ 2 * hminus := by simpa using hbz 4 (by decide)
        have h5 : 2 ≤ z 5 ∧ z 5 ≤ 2 * hminus := by simpa using hbz 5 (by decide)
        rw [vec6_eta z, hz0, le_antisymm h1.2 h1.1]
        exact hp2 (z 2) (z 3) (z 4) (z 5) (hgt 2 (by simp)) h2.2 (hgt 3 (by simp)) h3.2 (hgt 4 (by
          simp)) h4.2 (hgt 5 (by simp)) h5.2)
      (vec6 y1 2 y3 y4 y5 y6) rfl (fun i hi => by fin_cases i <;> simp [vec6, h3l, h3h, h4l, h4h,
        h5l, h5h, h6l, h6h] at hi ⊢)
  -- Layer 5: full 5-wing {1,2,3,4,5}
  intro y2 y3 y4 y5 y6 h2l h2h h3l h3h h4l h4h h5l h5h h6l h6h
  refine hrun {1, 2, 3, 4, 5} (by decide)
    (fun k hk z hz0 hbz hzk => by
      have h1 : 2 ≤ z 1 ∧ z 1 ≤ 2 * hminus := by simpa using hbz 1 (by decide)
      have h2 : 2 ≤ z 2 ∧ z 2 ≤ 2 * hminus := by simpa using hbz 2 (by decide)
      have h3 : 2 ≤ z 3 ∧ z 3 ≤ 2 * hminus := by simpa using hbz 3 (by decide)
      have h4 : 2 ≤ z 4 ∧ z 4 ≤ 2 * hminus := by simpa using hbz 4 (by decide)
      have h5 : 2 ≤ z 5 ∧ z 5 ≤ 2 * hminus := by simpa using hbz 5 (by decide)
      rw [vec6_eta z, hz0]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl
      · rw [hzk]; exact c2345 (z 2) (z 3) (z 4) (z 5) h2.1 h2.2 h3.1 h3.2 h4.1 h4.2 h5.1 h5.2
      · rw [hzk]; exact hP_v4 cOxIdx1 (Or.inl rfl) _
          (by rw [show permAct cOxIdx1 (vec6 y1 (z 1) 2 (z 3) (z 4) (z 5)) = vec6 y1 2 (z 1) (z 3)
            (z 5) (z 4) by funext i; fin_cases i <;> rfl]
              exact c2345 (z 1) (z 3) (z 5) (z 4) h1.1 h1.2 h3.1 h3.2 h5.1 h5.2 h4.1 h4.2)
      · rw [hzk]; exact hy4eq2 (z 1) (z 2) (z 4) (z 5) h1.1 h1.2 h2.1 h2.2 h4.1 h4.2 h5.1 h5.2
      · rw [hzk]; exact hP_v4 cOxIdx2 (Or.inr (Or.inl rfl)) _
          (by rw [show permAct cOxIdx2 (vec6 y1 (z 1) (z 2) (z 3) 2 (z 5)) = vec6 y1 2 (z 5) (z 3)
            (z 1) (z 2) by funext i; fin_cases i <;> rfl]
              exact c2345 (z 5) (z 3) (z 1) (z 2) h5.1 h5.2 h3.1 h3.2 h1.1 h1.2 h2.1 h2.2)
      · rw [hzk]; exact hP_v4 cOxIdx3 (Or.inr (Or.inr rfl)) _
          (by rw [show permAct cOxIdx3 (vec6 y1 (z 1) (z 2) (z 3) (z 4) 2) = vec6 y1 2 (z 4) (z 3)
            (z 2) (z 1) by funext i; fin_cases i <;> rfl]
              exact c2345 (z 4) (z 3) (z 2) (z 1) h4.1 h4.2 h3.1 h3.2 h2.1 h2.2 h1.1 h1.2))
    (fun z hz0 hbz hgt => by
      have h1 : 2 ≤ z 1 ∧ z 1 ≤ 2 * hminus := by simpa using hbz 1 (by decide)
      have h2 : 2 ≤ z 2 ∧ z 2 ≤ 2 * hminus := by simpa using hbz 2 (by decide)
      have h3 : 2 ≤ z 3 ∧ z 3 ≤ 2 * hminus := by simpa using hbz 3 (by decide)
      have h4 : 2 ≤ z 4 ∧ z 4 ≤ 2 * hminus := by simpa using hbz 4 (by decide)
      have h5 : 2 ≤ z 5 ∧ z 5 ≤ 2 * hminus := by simpa using hbz 5 (by decide)
      rw [vec6_eta z, hz0]
      exact hpnone (z 1) (z 2) (z 3) (z 4) (z 5) (hgt 1 (by simp)) h1.2 (hgt 2 (by simp)) h2.2
        (hgt 3 (by simp)) h3.2 (hgt 4 (by simp)) h4.2 (hgt 5 (by simp)) h5.2)
    (vec6 y1 y2 y3 y4 y5 y6) rfl (fun i hi => by fin_cases i <;> simp [vec6, h2l, h2h, h3l, h3h,
      h4l, h4h, h5l, h5h, h6l, h6h] at hi ⊢)

end Kepler.Nli.RestCompact.CombinatorsW0
