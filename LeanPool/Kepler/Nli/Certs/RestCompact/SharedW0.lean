/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.RestCompact.Analytic56Bridge
public import LeanPool.Kepler.Nli.Engines.RestCompact.Gamma3fAnalytic56Sound
public import LeanPool.Kepler.Nli.Certs.RestCompact.Shards.NliRestQITNPEA111
public import LeanPool.Kepler.Nli.Certs.RestCompact.Shards.SHGAMMA3F0090

/-!
# Shared W0

Kepler.Nli.RestCompact.SharedW0 — Exported W0 Shared Lemmas & Reusable
Downward-Fermat Cascade Combinators (shared by `CloseW0` AND future `W1-W3` lanes!).

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/

@[expose] public section

namespace Kepler.Nli.RestCompact.SharedW0

open OxI (QR)
open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 vec6 tBox qrToQ qrToQ_def cOxIdx1 cOxIdx2 cOxIdx3 deltaXY)
open Kepler.Nli.Engines.RestCompact
open Kepler.NliBanks17 (nb17_two_hminus_bounds)


/-! ## 0. Rational Constant Helpers -/

theorem fin6_cases (i : Fin 6) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  fin_cases i <;> simp

theorem wt0QR_toQ_toR (n : Int) (d : Nat) :
    (qrToQ { n := n, d := d } : ℝ) = (n : ℝ) / ((d + 1 : Nat) : ℝ) := by
  simp only [qrToQ_def]; push_cast; rfl

theorem tQR_toQ_eq_qrToQ (q : OxI.QR) : qrToQ q = qrToQ q := rfl

@[simp] theorem qrToQ_toR (n : Int) (d : Nat) :
    (qrToQ ⟨n, d⟩ : ℝ) = (n : ℝ) / ((d + 1 : Nat) : ℝ) := wt0QR_toQ_toR n d

@[simp] theorem tQR_toQ_toR (n : Int) (d : Nat) :
    (qrToQ ⟨n, d⟩ : ℝ) = (n : ℝ) / ((d + 1 : Nat) : ℝ) := wt0QR_toQ_toR n d

theorem permAct_cOxIdx1_vec6 (a b c d e f : ℝ) :
    permAct cOxIdx1 (vec6 a b c d e f) = vec6 a c b d f e := by funext i; fin_cases i <;> rfl

theorem permAct_cOxIdx2_vec6 (a b c d e f : ℝ) :
    permAct cOxIdx2 (vec6 a b c d e f) = vec6 a e f d b c := by funext i; fin_cases i <;> rfl

theorem permAct_cOxIdx3_vec6 (a b c d e f : ℝ) :
    permAct cOxIdx3 (vec6 a b c d e f) = vec6 a f e d c b := by funext i; fin_cases i <;> rfl

theorem two_hminus_lo_rat : (4927 / 2000 : ℝ) ≤ 2 * hminus := by linarith [nb17_two_hminus_bounds.1]
theorem two_hminus_hi_rat : 2 * hminus ≤ (15397 / 6250 : ℝ) := by linarith
  [nb17_two_hminus_bounds.2]
theorem two_h0_rat : (63 / 25 : ℝ) = 2 * h0 := by unfold h0; norm_num
theorem two_hplus_rat : (6627 / 2500 : ℝ) = 2 * hplus := by unfold hplus; norm_num

theorem sqrt8_lt_rat : Real.sqrt 8 < (22627417 / 8000000 : ℝ) := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 22627417 / 8000000)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem sqrt8_le_rat : Real.sqrt 8 ≤ (22627417 / 8000000 : ℝ) := le_of_lt sqrt8_lt_rat
theorem two_hminus_lt_two_h0 : 2 * hminus < 2 * h0 := by linarith [nb17_two_hminus_bounds.2,
  two_h0_eq]
theorem two_h0_lt_two_hplus : 2 * h0 < 2 * hplus := by linarith [two_h0_eq, two_hplus_eq]

theorem restBoxDom_of_rat {b : CBox6}
    (h0 : (2.4635 : ℝ) ≤ (qrToQ (b.lo 0) : ℝ))
    (hi : ∀ i : Fin 6, (2 : ℝ) ≤ (qrToQ (b.lo i) : ℝ)) : RestBoxDom b := ⟨h0, hi⟩

theorem tBox_pos_of_ge2 {b : CBox6} (hlo : ∀ i : Fin 6, (2 : ℝ) ≤ (qrToQ (b.lo i) : ℝ)) :
    ∀ x, (tBox b).mem x → ∀ i : Fin 6, 0 < x i := fun x hx i => by
  have h1 : (qrToQ (b.lo i) : ℝ) ≤ x i := (hx i).1; linarith [hlo i]

theorem tBox_del_of_wide8001 {b : CBox6}
    (h0l : (2.4635 : ℝ) ≤ (qrToQ (b.lo 0) : ℝ)) (h0h : (qrToQ (b.hi 0) : ℝ) ≤ 2.6508)
    (hlo : ∀ i : Fin 6, (2 : ℝ) ≤ (qrToQ (b.lo i) : ℝ))
    (hhi : ∀ i : Fin 6, (qrToQ (b.hi i) : ℝ) ≤ 22627417 / 8000000) :
    ∀ x, (tBox b).mem x → 0 < deltaXY x := fun _ hx =>
  dX_box_pos_wide8001 (le_trans h0l (hx 0).1) (le_trans (hx 0).2 h0h)
    fun i => ⟨le_trans (hlo i) (hx i).1, le_trans (hx i).2 (hhi i)⟩

/-! ## 1. Reusable 1D Pinning & `V4` Fermat Cascade Combinators -/

theorem pin_axis_down_left (k : Fin 6) (cfg : RestFormulaCfg)
    {G : (Fin 6 → ℝ) → Prop} {a b : Fin 6 → ℝ} {c_const : ℝ}
    (hpos : ∀ y : Fin 6 → ℝ, (∀ i, a i ≤ y i ∧ y i ≤ b i) → ∀ i : Fin 6, 0 < y i)
    (hdel : ∀ y : Fin 6 → ℝ, (∀ i, a i ≤ y i ∧ y i ≤ b i) → 0 < deltaXY y)
    (hlm : ∀ y : Fin 6 → ℝ, (∀ i, a i ≤ y i ∧ y i ≤ b i) → ∀ i : Fin 6,
      if cfg.lmMask i then y i ≤ 2 * h0 else 2 * h0 ≤ y i)
    (hgt : ∀ y : Fin 6 → ℝ, (∀ i, a i ≤ y i ∧ y i ≤ b i) → a k < y k → cfg.lmMask k = false → 2 * h0
      < y k)
    (hG_down : ∀ y z : Fin 6 → ℝ, (∀ i, a i ≤ z i ∧ z i ≤ y i) → (∀ i, y i ≤ b i) →
      (∀ i, i ≠ k → z i = y i) → G z → G y)
    (hface : ∀ y : Fin 6 → ℝ, (∀ i, a i ≤ y i ∧ y i ≤ b i) → y k = a k → 0 < restGamma4F cfg y +
      c_const ∨ G y)
    (hbulk : ∀ y : Fin 6 → ℝ, (∀ i, a i ≤ y i ∧ y i ≤ b i) → a k < y k →
      0 < restGamma4F cfg y + c_const ∨ G y ∨ 0 < restDerivTarget k cfg y) :
    ∀ y : Fin 6 → ℝ, (∀ i, a i ≤ y i ∧ y i ≤ b i) → 0 < restGamma4F cfg y + c_const ∨ G y := by
  refine pos_of_downward_fermat_left (S := {k})
    ((restGamma4F_continuousOn cfg (S := Set.pi Set.univ fun i => Set.Icc (a i) (b i))
      (fun y hy => hpos y fun i => hy i (Set.mem_univ i))
      (fun y hy => hdel y fun i => hy i (Set.mem_univ i))).add continuousOn_const)
    (fun y z hzy hyb hfix hGz => hG_down y z hzy hyb (fun i hi => hfix i (by simpa using hi)) hGz)
    (fun j hj y hy hyj => by
      have hjk := Finset.mem_singleton.mp hj
      subst hjk
      exact hface y hy hyj)
    (fun y hy hlt => by
      have hltk := hlt k (Finset.mem_singleton_self k)
      rcases hbulk y hy hltk with hF | hG | hD
      · exact Or.inl hF
      · exact Or.inr (Or.inl hG)
      · exact Or.inr (Or.inr ⟨k, Finset.mem_singleton_self k, restDerivTarget k cfg y / Real.sqrt
        (deltaXY y),
          (restGamma4F_hasDerivWithinAt_axis k cfg y (hpos y hy) (hdel y hy) (hlm y hy) (hgt y hy
              hltk)).add_const c_const,
          div_pos hD (Real.sqrt_pos.mpr (hdel y hy))⟩))

private theorem v4_fermat_on_face (cfg : RestFormulaCfg) (useRad2 : Bool)
    (c_extra : ℝ → ℝ → ℝ) (y1 y4 : ℝ)
    (h1l : (2.4635 : ℝ) ≤ y1) (h1h : y1 ≤ 2.6508)
    (h4l : (2 : ℝ) ≤ y4) (h4h : y4 ≤ Real.sqrt 8)
    (hlm0 : if cfg.lmMask 0 then y1 ≤ 2 * h0 else 2 * h0 ≤ y1)
    (hlm3 : if cfg.lmMask 3 then y4 ≤ 2 * h0 else 2 * h0 ≤ y4)
    (hlm_v4 :
      cfg.lmMask 1 = true ∧ cfg.lmMask 2 = true ∧ cfg.lmMask 4 = true ∧ cfg.lmMask 5 = true) :
    let P : (Fin 6 → ℝ) → Prop := fun x =>
      0 < restGamma4F cfg x + c_extra y1 y4 ∨
        (useRad2 = true ∧ yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) > 2)
    ∀ (S : Finset (Fin 6)) (_ : ∀ k ∈ S, k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 5),
      let a : Fin 6 → ℝ := fun i => if i = 0 then y1 else if i = 3 then y4 else 2
      let b : Fin 6 → ℝ := fun i => if i = 0 then y1 else if i = 3 then y4 else if i ∈ S then 2 *
        hminus else 2
      (∀ k ∈ S, ∀ z, (∀ i, a i ≤ z i ∧ z i ≤ b i) → z k = 2 → P z) →
      (∀ z, (∀ i, a i ≤ z i ∧ z i ≤ b i) → (∀ k ∈ S, 2 < z k) →
        0 < restGamma4F cfg z + c_extra y1 y4 ∨
        (∃ k ∈ S, 0 < restDerivTarget k cfg z) ∨
        (useRad2 = true ∧ yOfX rad2X (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) > 2)) →
      ∀ z, (∀ i, a i ≤ z i ∧ z i ≤ b i) → P z := by
  intro P S hS_sub a b hfaces hbulk
  have hbi_le : ∀ i : Fin 6, i ≠ 0 → i ≠ 3 → b i ≤ 2 * hminus := fun i h0 h3 => by
    dsimp only [b]; simp only [h0, h3, ↓reduceIte]; split_ifs <;> linarith
      [nb17_two_hminus_bounds.1]
  have hdom_all : ∀ z, (∀ i, a i ≤ z i ∧ z i ≤ b i) → RestCornerDom z := fun z hz => by
    have hz0 : z 0 = y1 := le_antisymm (by simpa [b] using (hz 0).2) (by simpa [a] using (hz 0).1)
    have hz3 : z 3 = y4 := le_antisymm (by simpa [b] using (hz 3).2) (by simpa [a] using (hz 3).1)
    refine restCornerDom_of_bounds (by linarith) (by linarith) fun i => ?_
    rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by linarith [hz0], by linarith [hz0, two_hplus_le_sqrt8, two_hplus_eq]⟩
    · exact ⟨by simpa [a] using (hz 1).1, le_trans (le_trans (hz 1).2 (hbi_le 1 (by decide) (by
      decide))) two_hminus_le_sqrt8⟩
    · exact ⟨by simpa [a] using (hz 2).1, le_trans (le_trans (hz 2).2 (hbi_le 2 (by decide) (by
      decide))) two_hminus_le_sqrt8⟩
    · exact ⟨by linarith [hz3], by linarith [hz3]⟩
    · exact ⟨by simpa [a] using (hz 4).1, le_trans (le_trans (hz 4).2 (hbi_le 4 (by decide) (by
      decide))) two_hminus_le_sqrt8⟩
    · exact ⟨by simpa [a] using (hz 5).1, le_trans (le_trans (hz 5).2 (hbi_le 5 (by decide) (by
      decide))) two_hminus_le_sqrt8⟩
  have hpos_all : ∀ z : Fin 6 → ℝ, (∀ i, a i ≤ z i ∧ z i ≤ b i) → ∀ i : Fin 6, 0 < z i := fun z hz
    i => by
    linarith [((hdom_all z hz).2.2.1 i).1]
  have hdel_all : ∀ z : Fin 6 → ℝ, (∀ i, a i ≤ z i ∧ z i ≤ b i) → 0 < deltaXY z := fun z hz =>
    (hdom_all z hz).2.2.2
  have hlm_all : ∀ z : Fin 6 → ℝ, (∀ i, a i ≤ z i ∧ z i ≤ b i) → ∀ i : Fin 6,
      if cfg.lmMask i then z i ≤ 2 * h0 else 2 * h0 ≤ z i := fun z hz i => by
    have hz0 : z 0 = y1 := le_antisymm (by simpa [b] using (hz 0).2) (by simpa [a] using (hz 0).1)
    have hz3 : z 3 = y4 := le_antisymm (by simpa [b] using (hz 3).2) (by simpa [a] using (hz 3).1)
    rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
    · rwa [hz0]
    · simp only [hlm_v4.1, ↓reduceIte]; linarith [(hz 1).2, hbi_le 1 (by decide) (by decide),
      two_hminus_lt_two_h0]
    · simp only [hlm_v4.2.1, ↓reduceIte]; linarith [(hz 2).2, hbi_le 2 (by decide) (by decide),
      two_hminus_lt_two_h0]
    · rwa [hz3]
    · simp only [hlm_v4.2.2.1, ↓reduceIte]; linarith [(hz 4).2, hbi_le 4 (by decide) (by decide),
      two_hminus_lt_two_h0]
    · simp only [hlm_v4.2.2.2, ↓reduceIte]; linarith [(hz 5).2, hbi_le 5 (by decide) (by decide),
      two_hminus_lt_two_h0]
  refine pos_of_downward_fermat_left (S := S)
    ((restGamma4F_continuousOn cfg (S := Set.pi Set.univ fun i => Set.Icc (a i) (b i))
      (fun z hz => hpos_all z fun i => hz i (Set.mem_univ i))
      (fun z hz => hdel_all z fun i => hz i (Set.mem_univ i))).add continuousOn_const)
    (fun y z hzy hyb _ ⟨hr, hGz⟩ => ⟨hr, rad2Gt2_downward
      (hdom_all y fun i => ⟨le_trans (hzy i).1 (hzy i).2, hyb i⟩)
      (hdom_all z fun i => ⟨(hzy i).1, le_trans (hzy i).2 (hyb i)⟩) (fun i => (hzy i).2) hGz⟩)
    (fun k hkS z hz hzk => by
      have hak : a k = 2 := by rcases hS_sub k hkS with rfl | rfl | rfl | rfl <;> rfl
      exact hfaces k hkS z hz (hak ▸ hzk))
    (fun z hz hgt => by
      have hgt2 : ∀ k ∈ S, 2 < z k := fun k hkS => by
        have hak : a k = 2 := by rcases hS_sub k hkS with rfl | rfl | rfl | rfl <;> rfl
        have := hgt k hkS; rwa [hak] at this
      rcases hbulk z hz hgt2 with hF | ⟨k, hkS, hD⟩ | hG
      · exact Or.inl hF
      · have hlmk : cfg.lmMask k = true := by
          rcases hS_sub k hkS with rfl | rfl | rfl | rfl
          exacts [hlm_v4.1, hlm_v4.2.1, hlm_v4.2.2.1, hlm_v4.2.2.2]
        exact Or.inr (Or.inr ⟨k, hkS, restDerivTarget k cfg z / Real.sqrt (deltaXY z),
          (restGamma4F_hasDerivWithinAt_axis k cfg z (hpos_all z hz) (hdel_all z hz) (hlm_all z
            hz)
            fun h => by rw [hlmk] at h; cases h).add_const (c_extra y1 y4),
          div_pos hD (Real.sqrt_pos.mpr (hdel_all z hz))⟩)
      · exact Or.inr (Or.inl hG))

theorem v4_fermat_cascade_4 (cfg : RestFormulaCfg) (useRad2 : Bool)
    (c_extra : ℝ → ℝ → ℝ) (y1 y4 : ℝ)
    (h1l : (2.4635 : ℝ) ≤ y1) (h1h : y1 ≤ 2.6508)
    (h4l : (2 : ℝ) ≤ y4) (h4h : y4 ≤ Real.sqrt 8)
    (hlm0 : if cfg.lmMask 0 then y1 ≤ 2 * h0 else 2 * h0 ≤ y1)
    (hlm3 : if cfg.lmMask 3 then y4 ≤ 2 * h0 else 2 * h0 ≤ y4)
    (hlm_v4 : cfg.lmMask 1 = true ∧ cfg.lmMask 2 = true ∧ cfg.lmMask 4 = true ∧ cfg.lmMask 5 = true)
    (hbase :
      0 < restGamma4F cfg (vec6 y1 2 2 y4 2 2) + c_extra y1 y4 ∨
      (useRad2 = true ∧ yOfX rad2X y1 2 2 y4 2 2 > 2))
    (h235 : ∀ y6, 2 < y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 2 y4 2 y6) + c_extra y1 y4 ∨
      0 < restDerivTarget 5 cfg (vec6 y1 2 2 y4 2 y6) ∨
      (useRad2 = true ∧ yOfX rad2X y1 2 2 y4 2 y6 > 2))
    (h23 : ∀ y5 y6, 2 < y5 → y5 ≤ 2 * hminus → 2 < y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 2 y4 y5 y6) + c_extra y1 y4 ∨
      (∃ k ∈ ({4, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 2 y4 y5 y6)) ∨
      (useRad2 = true ∧ yOfX rad2X y1 2 2 y4 y5 y6 > 2))
    (h25 : ∀ y3 y6, 2 < y3 → y3 ≤ 2 * hminus → 2 < y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 y3 y4 2 y6) + c_extra y1 y4 ∨
      (∃ k ∈ ({2, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 y3 y4 2 y6)) ∨
      (useRad2 = true ∧ yOfX rad2X y1 2 y3 y4 2 y6 > 2))
    (h26 : ∀ y3 y5, 2 < y3 → y3 ≤ 2 * hminus → 2 < y5 → y5 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 2 y3 y4 y5 2) + c_extra y1 y4 ∨
      (∃ k ∈ ({2, 4} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 y3 y4 y5 2)) ∨
      (useRad2 = true ∧ yOfX rad2X y1 2 y3 y4 y5 2 > 2))
    (h2 : ∀ y3 y5 y6, 2 < y3 → y3 ≤ 2 * hminus → 2 < y5 → y5 ≤ 2 * hminus → 2 < y6 → y6 ≤ 2 * hminus
      →
      0 < restGamma4F cfg (vec6 y1 2 y3 y4 y5 y6) + c_extra y1 y4 ∨
      (∃ k ∈ ({2, 4, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 2 y3 y4 y5 y6)) ∨
      (useRad2 = true ∧ yOfX rad2X y1 2 y3 y4 y5 y6 > 2))
    (hnone : ∀ y2 y3 y5 y6, 2 < y2 → y2 ≤ 2 * hminus → 2 < y3 → y3 ≤ 2 * hminus →
        2 < y5 → y5 ≤ 2 * hminus → 2 < y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 y2 y3 y4 y5 y6) + c_extra y1 y4 ∨
      (∃ k ∈ ({1, 2, 4, 5} : Finset (Fin 6)), 0 < restDerivTarget k cfg (vec6 y1 y2 y3 y4 y5 y6)) ∨
      (useRad2 = true ∧ yOfX rad2X y1 y2 y3 y4 y5 y6 > 2)) :
    ∀ y2 y3 y5 y6 : ℝ,
      2 ≤ y2 → y2 ≤ 2 * hminus → 2 ≤ y3 → y3 ≤ 2 * hminus →
      2 ≤ y5 → y5 ≤ 2 * hminus → 2 ≤ y6 → y6 ≤ 2 * hminus →
      0 < restGamma4F cfg (vec6 y1 y2 y3 y4 y5 y6) + c_extra y1 y4 ∨
      (useRad2 = true ∧ yOfX rad2X y1 y2 y3 y4 y5 y6 > 2) := by
  let P : (Fin 6 → ℝ) → Prop := fun x =>
    0 < restGamma4F cfg x + c_extra y1 y4 ∨ (useRad2 = true ∧ yOfX rad2X (x 0) (x 1) (x 2) (x 3) (x
      4) (x 5) > 2)
  have hP_v4 : ∀ p : Fin 6 → Fin 6, (p = cOxIdx1 ∨ p = cOxIdx2 ∨ p = cOxIdx3) → ∀ x, P (permAct p x)
    → P x := by
    intro p hp x hPx; rcases hPx with hF | ⟨hr, hrad⟩
    · exact Or.inl (by rwa [restGamma4F_perm_V4 cfg p hp x] at hF)
    · exact Or.inr ⟨hr, by rwa [(v4_perm_invariants p hp x).2.1] at hrad⟩
  have hrun := v4_fermat_on_face cfg useRad2 c_extra y1 y4 h1l h1h h4l h4h hlm0 hlm3 hlm_v4
  have hvec (z : Fin 6 → ℝ) : z = vec6 (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) := by
    funext i
    fin_cases i <;> rfl
  have hfix : ∀ {S : Finset (Fin 6)} {z : Fin 6 → ℝ}
      (hz : ∀ i : Fin 6, (if i = 0 then y1 else if i = 3 then y4 else 2) ≤ z i ∧
        z i ≤ (if i = 0 then y1 else if i = 3 then y4 else if i ∈ S then 2 * hminus else 2)),
      z 0 = y1 ∧ z 3 = y4 ∧ (∀ i : Fin 6, i ≠ 0 → i ≠ 3 → i ∉ S → z i = 2) := fun hz =>
    ⟨le_antisymm (by simpa using (hz 0).2) (by simpa using (hz 0).1),
     le_antisymm (by simpa using (hz 3).2) (by simpa using (hz 3).1),
     fun i h0 h3 hi => le_antisymm (by simpa [h0, h3, hi] using (hz i).2) (by simpa [h0, h3] using
       (hz i).1)⟩
  -- Step 1: 1-free {5} + V4 copies {4}, {2}, {1}
  have hf_5 : ∀ y6, 2 ≤ y6 → y6 ≤ 2 * hminus → P (vec6 y1 2 2 y4 2 y6) := fun y6 h6l h6h =>
    hrun {5} (by decide)
      (fun k hk z hz hzk => by
        obtain ⟨rfl⟩ := Finset.mem_singleton.mp hk; obtain ⟨h0, h3, hf⟩ := hfix hz
        rw [hvec z, h0, h3, hf 1 (by decide) (by decide) (by decide), hf 2 (by decide) (by decide)
          (by decide),
            hf 4 (by decide) (by decide) (by decide), hzk]; exact hbase)
      (fun z hz hgt => by
        obtain ⟨h0, h3, hf⟩ := hfix hz
        rw [hvec z, h0, h3, hf 1 (by decide) (by decide) (by decide), hf 2 (by decide) (by decide)
          (by decide),
            hf 4 (by decide) (by decide) (by decide)]
        rcases h235 (z 5) (hgt 5 (by decide)) (by simpa using (hz 5).2) with hF | hD | hR
        exacts [Or.inl hF, Or.inr (Or.inl ⟨5, by decide, hD⟩), Or.inr (Or.inr hR)])
      (vec6 y1 2 2 y4 2 y6) (fun i => by fin_cases i <;> simp [vec6, h6l, h6h])
  have hf_4 : ∀ y5, 2 ≤ y5 → y5 ≤ 2 * hminus → P (vec6 y1 2 2 y4 y5 2) := fun y5 h1 h2 =>
    hP_v4 cOxIdx1 (Or.inl rfl) _ (by rw [permAct_cOxIdx1_vec6]; exact hf_5 y5 h1 h2)
  have hf_2 : ∀ y3, 2 ≤ y3 → y3 ≤ 2 * hminus → P (vec6 y1 2 y3 y4 2 2) := fun y3 h1 h2 =>
    hP_v4 cOxIdx2 (Or.inr (Or.inl rfl)) _ (by rw [permAct_cOxIdx2_vec6]; exact hf_5 y3 h1 h2)
  -- Step 2: 2-free {4,5}, {2,5}, {2,4} + V4 copies
  have hf_45 : ∀ y5 y6, 2 ≤ y5 → y5 ≤ 2 * hminus → 2 ≤ y6 → y6 ≤ 2 * hminus → P (vec6 y1 2 2 y4 y5
    y6) :=
    fun y5 y6 h5l h5h h6l h6h => hrun {4, 5} (by decide)
      (fun k hk z hz hzk => by
        obtain ⟨h0, h3, hf⟩ := hfix hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;>
          rw [hvec z, h0, h3, hf 1 (by decide) (by decide) (by decide), hf 2 (by decide) (by decide)
            (by decide), hzk]
        · exact hf_5 (z 5) (by simpa using (hz 5).1) (by simpa using (hz 5).2)
        · exact hf_4 (z 4) (by simpa using (hz 4).1) (by simpa using (hz 4).2))
      (fun z hz hgt => by
        obtain ⟨h0, h3, hf⟩ := hfix hz
        rw [hvec z, h0, h3, hf 1 (by decide) (by decide) (by decide), hf 2 (by decide) (by decide)
          (by decide)]
        exact h23 (z 4) (z 5) (hgt 4 (by decide)) (by simpa using (hz 4).2) (hgt 5 (by decide)) (by
          simpa using (hz 5).2))
      (vec6 y1 2 2 y4 y5 y6) (fun i => by fin_cases i <;> simp [vec6, h5l, h5h, h6l, h6h])
  have hf_25 : ∀ y3 y6, 2 ≤ y3 → y3 ≤ 2 * hminus → 2 ≤ y6 → y6 ≤ 2 * hminus → P (vec6 y1 2 y3 y4 2
    y6) :=
    fun y3 y6 h3l h3h h6l h6h => hrun {2, 5} (by decide)
      (fun k hk z hz hzk => by
        obtain ⟨h0, h3, hf⟩ := hfix hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;>
          rw [hvec z, h0, h3, hf 1 (by decide) (by decide) (by decide), hf 4 (by decide) (by decide)
            (by decide), hzk]
        · exact hf_5 (z 5) (by simpa using (hz 5).1) (by simpa using (hz 5).2)
        · exact hf_2 (z 2) (by simpa using (hz 2).1) (by simpa using (hz 2).2))
      (fun z hz hgt => by
        obtain ⟨h0, h3, hf⟩ := hfix hz
        rw [hvec z, h0, h3, hf 1 (by decide) (by decide) (by decide), hf 4 (by decide) (by decide)
          (by decide)]
        exact h25 (z 2) (z 5) (hgt 2 (by decide)) (by simpa using (hz 2).2) (hgt 5 (by decide)) (by
          simpa using (hz 5).2))
      (vec6 y1 2 y3 y4 2 y6) (fun i => by fin_cases i <;> simp [vec6, h3l, h3h, h6l, h6h])
  have hf_24 : ∀ y3 y5, 2 ≤ y3 → y3 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus → P (vec6 y1 2 y3 y4 y5
    2) :=
    fun y3 y5 h3l h3h h5l h5h => hrun {2, 4} (by decide)
      (fun k hk z hz hzk => by
        obtain ⟨h0, h3, hf⟩ := hfix hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;>
          rw [hvec z, h0, h3, hf 1 (by decide) (by decide) (by decide), hf 5 (by decide) (by decide)
            (by decide), hzk]
        · exact hf_4 (z 4) (by simpa using (hz 4).1) (by simpa using (hz 4).2)
        · exact hf_2 (z 2) (by simpa using (hz 2).1) (by simpa using (hz 2).2))
      (fun z hz hgt => by
        obtain ⟨h0, h3, hf⟩ := hfix hz
        rw [hvec z, h0, h3, hf 1 (by decide) (by decide) (by decide), hf 5 (by decide) (by decide)
          (by decide)]
        exact h26 (z 2) (z 4) (hgt 2 (by decide)) (by simpa using (hz 2).2) (hgt 4 (by decide)) (by
          simpa using (hz 4).2))
      (vec6 y1 2 y3 y4 y5 2) (fun i => by fin_cases i <;> simp [vec6, h3l, h3h, h5l, h5h])
  -- Step 3: 3-free {2,4,5} + V4 copies {1,4,5}, {1,2,5}, {1,2,4}
  have hf_245 : ∀ y3 y5 y6, 2 ≤ y3 → y3 ≤ 2 * hminus → 2 ≤ y5 → y5 ≤ 2 * hminus →
      2 ≤ y6 → y6 ≤ 2 * hminus → P (vec6 y1 2 y3 y4 y5 y6) :=
    fun y3 y5 y6 h3l h3h h5l h5h h6l h6h => hrun {2, 4, 5} (by decide)
      (fun k hk z hz hzk => by
        obtain ⟨h0, h3, hf⟩ := hfix hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl <;> rw [hvec z, h0, h3, hf 1 (by decide) (by decide) (by
          decide), hzk]
        · exact hf_45 (z 4) (z 5) (by simpa using (hz 4).1) (by simpa using (hz 4).2) (by simpa
          using (hz 5).1) (by simpa using (hz 5).2)
        · exact hf_25 (z 2) (z 5) (by simpa using (hz 2).1) (by simpa using (hz 2).2) (by simpa
          using (hz 5).1) (by simpa using (hz 5).2)
        · exact hf_24 (z 2) (z 4) (by simpa using (hz 2).1) (by simpa using (hz 2).2) (by simpa
          using (hz 4).1) (by simpa using (hz 4).2))
      (fun z hz hgt => by
        obtain ⟨h0, h3, hf⟩ := hfix hz; rw [hvec z, h0, h3, hf 1 (by decide) (by decide) (by
          decide)]
        exact h2 (z 2) (z 4) (z 5) (hgt 2 (by decide)) (by simpa using (hz 2).2)
          (hgt 4 (by decide)) (by simpa using (hz 4).2) (hgt 5 (by decide)) (by simpa using (hz
            5).2))
      (vec6 y1 2 y3 y4 y5 y6) (fun i => by fin_cases i <;> simp [vec6, h3l, h3h, h5l, h5h, h6l,
        h6h])
  -- Step 4: 4-free bulk {1,2,4,5}
  intro y2 y3 y5 y6 h2l h2h h3l h3h h5l h5h h6l h6h
  refine hrun {1, 2, 4, 5} (by decide)
    (fun k hk z hz hzk => by
      obtain ⟨h0, h3, _⟩ := hfix hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl <;> rw [hvec z, h0, h3, hzk]
      · exact hf_245 (z 2) (z 4) (z 5) (by simpa using (hz 2).1) (by simpa using (hz 2).2) (by simpa
        using (hz 4).1) (by simpa using (hz 4).2) (by simpa using (hz 5).1) (by simpa using (hz
        5).2)
      · exact hP_v4 cOxIdx1 (Or.inl rfl) _ (by
          rw [permAct_cOxIdx1_vec6]
          exact hf_245 (z 1) (z 5)
            (z 4) (by simpa using (hz 1).1) (by simpa using (hz 1).2) (by simpa using (hz 5).1) (by
            simpa using (hz 5).2) (by simpa using (hz 4).1) (by simpa using (hz 4).2))
      · exact hP_v4 cOxIdx2 (Or.inr (Or.inl rfl)) _ (by
          rw [permAct_cOxIdx2_vec6]
          exact hf_245 (z 5) (z 1) (z 2) (by simpa using (hz 5).1) (by simpa using (hz 5).2)
            (by simpa using (hz 1).1)
            (by simpa using (hz 1).2) (by simpa using (hz 2).1) (by simpa using (hz 2).2))
      · exact hP_v4 cOxIdx3 (Or.inr (Or.inr rfl)) _ (by
          rw [permAct_cOxIdx3_vec6]
          exact hf_245 (z 4) (z 2) (z 1) (by simpa using (hz 4).1) (by simpa using (hz 4).2)
            (by simpa using (hz 2).1)
            (by simpa using (hz 2).2) (by simpa using (hz 1).1) (by simpa using (hz 1).2)))
    (fun z hz hgt => by
      obtain ⟨h0, h3, _⟩ := hfix hz; rw [hvec z, h0, h3]
      exact hnone (z 1) (z 2) (z 4) (z 5) (hgt 1 (by decide)) (by simpa using (hz 1).2)
        (hgt 2 (by decide)) (by simpa using (hz 2).2) (hgt 4 (by decide)) (by simpa using (hz 4).2)
        (hgt 5 (by decide)) (by simpa using (hz 5).2))
    (vec6 y1 y2 y3 y4 y5 y6) (fun i => by fin_cases i <;> simp [vec6, h2l, h2h, h3l, h3h, h5l, h5h,
      h6l, h6h])

/-! ## 2. Shared Lemma 1: `SH_D1_M0_MSSSSS` -/

noncomputable def sh_D1_M0_cfg : RestFormulaCfg :=
  ⟨⟨(1 : Int), 0⟩, vec6 false true true true true true, ⟨(0 : Int), 0⟩, ⟨(0 : Int), 0⟩, false⟩

theorem sh_D1_M0_MSSSSS_deriv (x : Fin 6 → ℝ)
    (h0l : 2 * h0 ≤ x 0) (h0h : x 0 ≤ 2 * hplus)
    (h1l : 2 ≤ x 1) (h1h : x 1 ≤ 2 * hminus)
    (h2l : 2 ≤ x 2) (h2h : x 2 ≤ 2 * hminus)
    (h3l : 2 ≤ x 3) (h3h : x 3 ≤ 2 * hminus)
    (h4l : 2 ≤ x 4) (h4h : x 4 ≤ 2 * hminus)
    (h5l : 2 ≤ x 5) (h5h : x 5 ≤ 2 * hminus) :
    0 < restDerivTarget 0 sh_D1_M0_cfg x := by
  open Kepler.Nli.RestCompact.Shards.SH_D1_M0_MSSSSS
       Kepler.Nli.RestCompact.Shards.SH_D1_M0_MSSSSS_S00 in
  have hgoal := restDeriv_tree_sound_analytic 0 sh_D1_M0_cfg [] [] .v4
    d1_m0_msssss_box d1_m0_msssss_tree d1_m0_msssss_ok (fun h => absurd rfl h)
    (tBox_pos_of_ge2 fun i => by
      fin_cases i <;> norm_num [d1_m0_msssss_box, vec6, qrToQ_toR])
    (tBox_del_of_wide8001
      (by simp [d1_m0_msssss_box, vec6, qrToQ_toR]; norm_num)
      (by simp [d1_m0_msssss_box, vec6, qrToQ_toR]; norm_num)
      (fun i => by (fin_cases i <;> simp [d1_m0_msssss_box, vec6, qrToQ_toR]); norm_num)
      (fun i => by fin_cases i <;> (simp [d1_m0_msssss_box, vec6, qrToQ_toR]; norm_num)))
    (by
      refine ⟨?_, ?_, ?_⟩ <;> (
        intro y hy; rcases hy with ⟨F, hFm, hFp⟩ | ⟨_, hc, _⟩ | ⟨_, ho, _⟩
        · simp only [List.mem_singleton] at hFm; subst hFm
          exact Or.inl ⟨_, List.mem_singleton.mpr rfl, by
            rwa [restDerivTarget_perm_V4 0 (Or.inl rfl) sh_D1_M0_cfg ⟨rfl, rfl, rfl⟩ _ (by simp) y]
              at hFp⟩
        · cases hc
        · cases ho))
    x (fun i => by fin_cases i <;> simp [d1_m0_msssss_box, tBox, vec6] <;>
        constructor <;> linarith [two_h0_rat, two_hplus_rat, two_hminus_hi_rat])
    (fun h => absurd rfl h)
  rcases hgoal with ⟨F, hFm, hFp⟩ | ⟨_, hc, _⟩ | ⟨_, ho, _⟩
  · simp only [List.mem_singleton] at hFm; subst hFm; exact hFp
  · cases hc
  · cases ho

theorem sh_D1_M0_MSSSSS (y1 y2 y3 y4 y5 y6 : ℝ)
    (h1l : 2 * h0 ≤ y1) (h1h : y1 ≤ 2 * hplus)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus)
    (h3l : 2 ≤ y3) (h3h : y3 ≤ 2 * hminus)
    (h4l : 2 ≤ y4) (h4h : y4 ≤ 2 * hminus)
    (h5l : 2 ≤ y5) (h5h : y5 ≤ 2 * hminus)
    (h6l : 2 ≤ y6) (h6h : y6 ≤ 2 * hminus) :
    gamma4fgcy (2 * h0) y2 y3 y4 y5 y6 lmfun ≤ gamma4fgcy y1 y2 y3 y4 y5 y6 lmfun := by
  have hF_eq : ∀ t, restGamma4F sh_D1_M0_cfg (vec6 t y2 y3 y4 y5 y6) = gamma4fgcy t y2 y3 y4 y5 y6
    lmfun := fun _ => by
    unfold restGamma4F sh_D1_M0_cfg; simp [vec6, qrToQ_toR]
  have h2hm : 2 * hminus ≤ (2.46352 : ℝ) := by linarith [two_hminus_hi_rat]
  have h2h0_l : (2.4635 : ℝ) ≤ 2 * h0 := by linarith [two_h0_eq]
  have h2hp_h : 2 * hplus ≤ (2.6508 : ℝ) := by linarith [two_hplus_eq]
  have h2hm_8 : 2 * hminus ≤ (22627417 / 8000000 : ℝ) := by linarith [h2hm]
  have h2hp_8 : 2 * hplus ≤ (22627417 / 8000000 : ℝ) := by linarith [h2hp_h]
  have h2h0_p : (0 : ℝ) < 2 * h0 := by linarith [h2h0_l]
  have h2hm_lt : 2 * hminus < 2 * h0 := two_hminus_lt_two_h0
  have hpin_fix : ∀ y : Fin 6 → ℝ, (∀ i, vec6 (2 * h0) y2 y3 y4 y5 y6 i ≤ y i ∧ y i ≤ vec6 (2 *
    hplus) y2 y3 y4 y5 y6 i) →
      2 * h0 ≤ y 0 ∧ y 0 ≤ 2 * hplus ∧ y 1 = y2 ∧ y 2 = y3 ∧ y 3 = y4 ∧ y 4 = y5 ∧ y 5 = y6 := fun y
        hy =>
    ⟨(hy 0).1, (hy 0).2,
     le_antisymm (hy 1).2 (hy 1).1, le_antisymm (hy 2).2 (hy 2).1,
     le_antisymm (hy 3).2 (hy 3).1, le_antisymm (hy 4).2 (hy 4).1,
     le_antisymm (hy 5).2 (hy 5).1⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hpin := pin_axis_down_left 0 sh_D1_M0_cfg (G := fun _ => False)
    (a := vec6 (2 * h0) y2 y3 y4 y5 y6) (b := vec6 (2 * hplus) y2 y3 y4 y5 y6)
    (c_const := -gamma4fgcy (2 * h0) y2 y3 y4 y5 y6 lmfun + ε)
    (fun y hy i => by
      obtain ⟨b0l, _, e1, e2, e3, e4, e5⟩ := hpin_fix y hy
      rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
      · exact lt_of_lt_of_le h2h0_p b0l
      · rw [e1]; linarith
      · rw [e2]; linarith
      · rw [e3]; linarith
      · rw [e4]; linarith
      · rw [e5]; linarith)
    (fun y hy => by
      obtain ⟨b0l, b0h, e1, e2, e3, e4, e5⟩ := hpin_fix y hy
      exact dX_box_pos_wide8001 (le_trans h2h0_l b0l) (le_trans b0h h2hp_h) fun i => by
        rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨by linarith, le_trans b0h h2hp_8⟩
        · rw [e1]; exact ⟨h2l, le_trans h2h h2hm_8⟩
        · rw [e2]; exact ⟨h3l, le_trans h3h h2hm_8⟩
        · rw [e3]; exact ⟨h4l, le_trans h4h h2hm_8⟩
        · rw [e4]; exact ⟨h5l, le_trans h5h h2hm_8⟩
        · rw [e5]; exact ⟨h6l, le_trans h6h h2hm_8⟩)
    (fun y hy i => by
      obtain ⟨b0l, _, e1, e2, e3, e4, e5⟩ := hpin_fix y hy
      rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl
      · exact b0l
      · rw [e1]; exact le_trans h2h h2hm_lt.le
      · rw [e2]; exact le_trans h3h h2hm_lt.le
      · rw [e3]; exact le_trans h4h h2hm_lt.le
      · rw [e4]; exact le_trans h5h h2hm_lt.le
      · rw [e5]; exact le_trans h6h h2hm_lt.le)
    (fun _ _ hlt _ => hlt)
    (fun _ _ _ _ _ h => h)
    (fun y hy hy0 => Or.inl (by
      obtain ⟨_, _, e1, e2, e3, e4, e5⟩ := hpin_fix y hy
      have heq : y = vec6 (2 * h0) y2 y3 y4 y5 y6 := funext fun i => by
        rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      rw [heq, hF_eq]; linarith))
    (fun y hy _ => Or.inr (Or.inr (by
      obtain ⟨b0l, b0h, e1, e2, e3, e4, e5⟩ := hpin_fix y hy
      exact sh_D1_M0_MSSSSS_deriv y b0l b0h (e1 ▸ h2l) (e1 ▸ h2h) (e2 ▸ h3l) (e2 ▸ h3h)
        (e3 ▸ h4l) (e3 ▸ h4h) (e4 ▸ h5l) (e4 ▸ h5h) (e5 ▸ h6l) (e5 ▸ h6h))))
    (vec6 y1 y2 y3 y4 y5 y6)
    (fun i => by rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [vec6] <;>
      first | exact ⟨h1l, h1h⟩ | exact ⟨le_rfl, le_rfl⟩)
  rcases hpin with hpos | hF
  · rw [hF_eq] at hpos; linarith
  · exact False.elim hF

/-! ## 3. Shared Lemma 2: `SH_GAMMA3F_0090` -/

private theorem gamma3fTarget_perm_z2_15_24 (lmY1 : Bool) (cC : ℝ) (x : Fin 6 → ℝ) :
    gamma3fTarget lmY1 0 cC (permAct cOxIdx3 x) = gamma3fTarget lmY1 0 cC x := by
  have hd_eq : ∀ {a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℝ}, a1 * a1 = b1 * b1 →
      deltaX (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6) =
        deltaX (b1 * b1) (b2 * b2) (b3 * b3) (b4 * b4) (b5 * b5) (b6 * b6) →
      deltaX4 (a1 * a1) (a2 * a2) (a3 * a3) (a4 * a4) (a5 * a5) (a6 * a6) =
        deltaX4 (b1 * b1) (b2 * b2) (b3 * b3) (b4 * b4) (b5 * b5) (b6 * b6) →
      dihY a1 a2 a3 a4 a5 a6 = dihY b1 b2 b3 b4 b5 b6 := fun h1 hd hd4 => by unfold dihY dihXf; rw
        [hd, hd4, h1]
  unfold gamma3fTarget permAct cOxIdx3 vec6; dsimp only
  rw [show deltaX 2 2 2 (x 0 * x 0) (x 5 * x 5) (x 1 * x 1) = deltaX 2 2 2 (x 0 * x 0) (x 1 * x 1)
    (x 5 * x 5) by unfold deltaX; ring,
      hd_eq (b1 := Real.sqrt 2) (b2 := Real.sqrt 2) (b3 := Real.sqrt 2) (b4 := x 0) (b5 := x 1) (b6
        := x 5) rfl (by unfold deltaX; ring) (by unfold deltaX4; ring),
      hd_eq (a1 := Real.sqrt 2) (a2 := Real.sqrt 2) (a3 := Real.sqrt 2) (a4 := x 5) (a5 := x 1) (a6
        := x 0)
            (b1 := Real.sqrt 2) (b2 := Real.sqrt 2) (b3 := Real.sqrt 2) (b4 := x 5) (b5 := x 0) (b6
              := x 1) rfl (by unfold deltaX; ring) (by unfold deltaX4; ring),
      hd_eq (a1 := Real.sqrt 2) (a2 := Real.sqrt 2) (a3 := Real.sqrt 2) (a4 := x 1) (a5 := x 0) (a6
        := x 5)
            (b1 := Real.sqrt 2) (b2 := Real.sqrt 2) (b3 := Real.sqrt 2) (b4 := x 1) (b5 := x 5) (b6
              := x 0) rfl (by unfold deltaX; ring) (by unfold deltaX4; ring),
      hd_eq (b1 := x 0) (b2 := Real.sqrt 2) (b3 := x 1) (b4 := Real.sqrt 2) (b5 := x 5) (b6 :=
        Real.sqrt 2) rfl (by unfold deltaX; ring) (by unfold deltaX4; ring)]
  cases lmY1 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> ring

private theorem eta_y_swap23 (a b c : ℝ) : eta_y a c b = eta_y a b c := by
  unfold eta_y etaY etaX upsX; ring_nf

theorem sh_GAMMA3F_0090 (y1 y2 y6 : ℝ)
    (h1l : 2 * hminus ≤ y1) (h1h : y1 ≤ 2 * hplus)
    (h2l : 2 ≤ y2) (h2h : y2 ≤ 2 * hminus)
    (h6l : 2 ≤ y6) (h6h : y6 ≤ 2 * hminus) :
    gamma3f y1 y2 y6 (Real.sqrt 2) lmfun > 0.009 ∨ eta_y y1 y2 y6 ^ 2 > 1.34 ^ 2 := by
  open Kepler.Nli.RestCompact.Shards.SH_GAMMA3F_0090 in
  let x : Fin 6 → ℝ := vec6 y1 y2 2 2 2 y6
  have hdom : RestCornerDom x := restCornerDom_of_hminus h1l h1h fun i => by
    fin_cases i <;> simp only [x, vec6]
    · exact ⟨by linarith [nb17_two_hminus_bounds.1], le_trans h1h two_hplus_le_sqrt8⟩
    · exact ⟨h2l, le_trans h2h two_hminus_le_sqrt8⟩
    · exact ⟨le_rfl, by linarith [Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1]⟩
    · exact ⟨le_rfl, by linarith [Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1]⟩
    · exact ⟨le_rfl, by linarith [Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1]⟩
    · exact ⟨h6l, le_trans h6h two_hminus_le_sqrt8⟩
  have hband : ∀ (lmY1 : Bool) (box : CBox6) (tree : RestTree),
      checkGamma3fTree lmY1 ⟨0, 0⟩ ⟨-9, 999⟩ [.eta126Gt] [] .z2_15_24 box tree = true →
      (if lmY1 then y1 ≤ 2 * h0 else 2 * h0 ≤ y1) →
      (tBox box).mem x →
      RestBoxDom box →
      (∀ z, (tBox box).mem z → (2 ≤ z 0 ∧ z 0 ≤ 2.6508) ∧ (2 ≤ z 1 ∧ z 1 ≤ 2.46352) ∧ (2 ≤ z 5 ∧ z 5
        ≤ 2.46352)) →
      gamma3f y1 y2 y6 (Real.sqrt 2) lmfun > 0.009 ∨ eta_y y1 y2 y6 ^ 2 > 1.34 ^ 2 := by
    intro lmY1 box tree hok hlm hmem hbd hzb
    have hsym : SymInvariant .z2_15_24
        (RestTreeGoal [gamma3fTarget lmY1 (qrToQ ⟨0, 0⟩ : ℝ) (qrToQ ⟨-9, 999⟩ : ℝ)] [.eta126Gt] [])
          := by
      intro z hz; rcases hz with ⟨F, hFm, hFp⟩ | ⟨cg, hcg, hcgp⟩ | ⟨_, ho, _⟩
      · simp only [List.mem_singleton] at hFm; subst hFm
        have h0 : (qrToQ ⟨0, 0⟩ : ℝ) = 0 := by rw [qrToQ_toR]; norm_num
        rw [h0] at hFp ⊢
        exact Or.inl ⟨_, List.mem_singleton.mpr rfl, by rwa [gamma3fTarget_perm_z2_15_24 lmY1 _ z]
          at hFp⟩
      · simp only [List.mem_singleton] at hcg; subst hcg
        exact Or.inr (Or.inl ⟨.eta126Gt, List.mem_singleton.mpr rfl, by
          change eta_y (z 0) (z 1) (z 5) ^ 2 > 1.34 ^ 2
          change eta_y (z 0) (z 5) (z 1) ^ 2 > 1.34 ^ 2 at hcgp
          rwa [eta_y_swap23] at hcgp⟩)
      · cases ho
    have hg := gamma3f_tree_sound_g3analytic lmY1 ⟨0, 0⟩ ⟨-9, 999⟩ [.eta126Gt] [] .z2_15_24 box tree
      hok
      (fun _ => hbd)
      (fun z hz => by obtain ⟨⟨h0, _⟩, ⟨h1, _⟩, ⟨h5, _⟩⟩ := hzb z hz; exact ⟨by linarith, by
        linarith, by linarith⟩)
      (fun z hz hact => by
        obtain ⟨h0, h1, h5⟩ := hzb z hz
        have hle : eta_y (z 0) (z 1) (z 5) ^ 2 ≤ (1.34 : ℝ) ^ 2 :=
          le_of_not_gt (hact.1 .eta126Gt (List.mem_singleton.mpr rfl))
        have hs8 : (2.6508 : ℝ) ≤ Real.sqrt 8 := by linarith
          [Kepler.Nli.Engines.RestCompact.sqrt8_bounds.1]
        rw [eta_y_sq_eq h0.1 (by linarith) h1.1 (by linarith) h5.1 (by linarith)] at hle
        have hu : 0 < upsX (z 0 * z 0) (z 1 * z 1) (z 5 * z 5) :=
          upsX_pos_4_8 (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
            (by nlinarith)
        have hmul : (z 0 * z 0) * (z 1 * z 1) * (z 5 * z 5) ≤ (134 / 100 : ℝ) ^ 2 * upsX (z 0 * z 0)
          (z 1 * z 1) (z 5 * z 5) := by
          have := (div_le_iff₀ hu).mp hle; norm_num at this ⊢; linarith
        exact gamma3f_delta3_pos_of_eta2_le h0.1 (by linarith) h1.1 (by linarith) h5.1 (by linarith)
          hmul)
      hsym x hmem (fun _ => hdom)
    rcases hg with ⟨F, hFm, hFp⟩ | ⟨cg, hcg, hcgp⟩ | ⟨_, ho, _⟩
    · simp only [List.mem_singleton] at hFm; subst hFm; left
      have h0 : (qrToQ ⟨0, 0⟩ : ℝ) = 0 := by rw [qrToQ_toR]; norm_num
      have hc : (qrToQ ⟨-9, 999⟩ : ℝ) = -9 / 1000 := by rw [qrToQ_toR]; norm_num
      rw [h0, hc, ← gamma3fExpr_eq_gamma3fTarget lmY1 0 (-9 / 1000) x hlm
        (le_trans h2h two_hminus_lt_two_h0.le) (le_trans h6h two_hminus_lt_two_h0.le)] at hFp
      change gamma3fExpr y1 y2 y6 lmfun > 0.009
      simp only [x, vec6, zero_mul, sub_zero] at hFp; linarith
    · simp only [List.mem_singleton] at hcg; subst hcg; exact Or.inr hcgp
    · cases ho
  by_cases hy1 : y1 ≤ 2 * h0
  · exact hband true gamma3f_0090_m1_box gamma3f_0090_m1_tree gamma3f_0090_m1_ok_any (by simpa using
    hy1)
      (fun i => by fin_cases i <;> norm_num [gamma3f_0090_m1_box, tBox, x, vec6, qrToQ_toR]
        <;>
        first | exact ⟨by linarith [two_hminus_lo_rat], by linarith [two_h0_rat]⟩
              | exact ⟨by linarith, by linarith [two_hminus_hi_rat]⟩)
      (restBoxDom_of_rat (by simp [gamma3f_0090_m1_box, vec6, qrToQ_toR]; norm_num)
        fun i => by (fin_cases i <;> simp [gamma3f_0090_m1_box, vec6, qrToQ_toR]); norm_num)
      (fun z hz => by
        have h0 := hz 0; have h1 := hz 1; have h5 := hz 5
        simp only [gamma3f_0090_m1_box, tBox, vec6, qrToQ_toR] at h0 h1 h5
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
            ⟨by linarith, by linarith⟩⟩)
  · exact
      hband false gamma3f_0090_m0_box gamma3f_0090_m0_tree gamma3f_0090_m0_ok_any
        (by simpa using le_of_not_ge hy1)
        (fun i => by fin_cases i <;> norm_num [gamma3f_0090_m0_box, tBox, x, vec6, qrToQ_toR]
          <;>
          first | exact ⟨by linarith [two_h0_rat], by linarith [two_hplus_rat]⟩
                | exact ⟨by linarith, by linarith [two_hminus_hi_rat]⟩)
        (restBoxDom_of_rat (by simp [gamma3f_0090_m0_box, vec6, qrToQ_toR]; norm_num)
          fun i => by (fin_cases i <;> simp [gamma3f_0090_m0_box, vec6, qrToQ_toR]); norm_num)
        (fun z hz => by
          have h0 := hz 0; have h1 := hz 1; have h5 := hz 5
          simp only [gamma3f_0090_m0_box, tBox, vec6, qrToQ_toR] at h0 h1 h5
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
            ⟨by linarith, by linarith⟩⟩)

end Kepler.Nli.RestCompact.SharedW0
