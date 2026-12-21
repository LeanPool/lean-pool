/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.FermatPoly.Core
public import LeanPool.Kepler.Nli.Engines.FermatPoly.SoundBound
public import LeanPool.Kepler.Nli.Engines.LpCompact.CoreSound
public import LeanPool.Kepler.Nli.Engines.LpCompact.Bridges
public import LeanPool.Kepler.Nli.Engines.LpCompact.BridgesL2PlusMath
public import LeanPool.Kepler.Nli.Engines.LpCompact.BridgesL2PlusBlocks
public import LeanPool.Kepler.Nli.Engines.LpCompact.BridgesL2PlusUnim

/-!
# Sound

Kepler.Nli.Engines.FermatPoly.Sound — Complete Soundness of `FermatPoly.Core` (v2).

Proves `checkFermatTree_sound` and `checkFermatTreeADih_sound`:
if the pure-kernel `2^48` `SN` cover-tree verifier returns `true`, then for every
symmetry-ordered point `x ∈ tBox root` with `0 < deltaY x`, `0 < uy2Target` (resp.
`0 < uy2TargetADih`).

Trust: True Standard Three `[propext, Classical.choice, Quot.sound]`,
zero `sorry` / `admit` / `axiom` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Nli.Engines.FermatPoly

open OxI
open Kepler.Text
open Kepler.Nli.Kc (rho_eq)
open Kepler.Nli.Engines.OxCompact (CBox6 tBox qrToQ qrVal_le qrVal_lt vec6 boxSplitLeft
  boxSplitRight)
open Kepler.Nli.Engines.LpCompact (uy2Core uy2Target mPolyCore mpPolyCore
  mem_qConst1 qrToQ_eq_real)


/-! ## 1. `2^32` Coarse Interval Soundness (`iqMem`) -/

def iqMem (I : IQ) (r : ℝ) : Prop :=
  (I.lo : ℝ) / (pS32 : ℝ) ≤ r ∧ r ≤ (I.hi : ℝ) / (pS32 : ℝ)

private theorem pFl32_le (n : Int) : (pFl32 n : ℝ) / (pS32 : ℝ) ≤ (n : ℝ) / ((pS32 : ℝ) * (pS32 :
  ℝ)) := by
  have h := iFlDiv_le n pS32 (by decide)
  have h1 := div_le_div_of_nonneg_right h (le_of_lt pS32_pos)
  rwa [div_div] at h1

private theorem le_pCl32 (n : Int) : (n : ℝ) / ((pS32 : ℝ) * (pS32 : ℝ)) ≤ (pCl32 n : ℝ) / (pS32 :
  ℝ) := by
  have h := le_iClDiv n pS32 (by decide)
  have h1 := div_le_div_of_nonneg_right h (le_of_lt pS32_pos)
  rwa [div_div] at h1

private theorem iqMem_zero : iqMem iq0 0 := by unfold iqMem iq0; simp

private theorem iqMem_rat (num den : Int) (hden : (0 : Int) < den) :
    iqMem (iqRat num den) ((num : ℝ) / (den : ℝ)) := by
  unfold iqMem iqRat
  have hp := pS32_pos
  have hfl := iFlDiv_le (num * pS32) den hden
  have hcl := le_iClDiv (num * pS32) den hden
  push_cast at hfl hcl
  exact ⟨by rw [div_le_iff₀ hp]; calc (iFlDiv (num * pS32) den : ℝ) ≤ (num : ℝ) * (pS32 : ℝ) / (den
    : ℝ) := hfl
                _ = (num : ℝ) / (den : ℝ) * (pS32 : ℝ) := by ring,
         by rw [le_div_iff₀ hp]; calc (num : ℝ) / (den : ℝ) * (pS32 : ℝ) = (num : ℝ) * (pS32 : ℝ) /
           (den : ℝ) := by ring
                _ ≤ (iClDiv (num * pS32) den : ℝ) := hcl⟩

private theorem iqMem_qr (q : QR) : iqMem (iqQR q) (qrToQ q : ℝ) := by
  rw [qrToQ_eq_real]
  simpa [iqQR] using iqMem_rat q.n ((q.d : Int) + 1) (by omega)

private theorem iqRhoSlope_mem : iqMem iqRhoSlope ((25 / 13 : ℝ) * const1) := by
  have hm1 : (((35095931 : ℚ) / ((199999999 : ℕ) + 1) : ℚ) : ℝ) ≤ const1 := mem_qConst1.1
  have hm2 : const1 ≤ (((175479657 : ℚ) / ((999999999 : ℕ) + 1) : ℚ) : ℝ) := mem_qConst1.2
  push_cast at hm1 hm2
  exact ⟨by norm_num [iqRhoSlope, pS32]; linarith, by norm_num [iqRhoSlope, pS32]; linarith⟩

private theorem iqR0_mem : iqMem iqR0 (1 - 2 * ((25 / 13 : ℝ) * const1)) := by
  have hrs := iqRhoSlope_mem
  unfold iqMem at hrs ⊢; unfold iqR0
  have hp := pS32_pos; push_cast
  constructor <;> (rw [sub_div, mul_div_assoc, div_self (ne_of_gt hp)]; linarith)

private theorem iqAdd_mem {a b : IQ} {x y : ℝ} (ha : iqMem a x) (hb : iqMem b y) :
    iqMem (iqAdd a b) (x + y) := by
  unfold iqAdd
  split_ifs with h1 h2
  · simp only [Bool.and_eq_true, beq_iff_eq] at h1
    have hx : x = 0 := by unfold iqMem at ha; rw [h1.1, h1.2] at ha; simp at ha; linarith
    simpa [hx] using hb
  · simp only [Bool.and_eq_true, beq_iff_eq] at h2
    have hy : y = 0 := by unfold iqMem at hb; rw [h2.1, h2.2] at hb; simp at hb; linarith
    simpa [hy] using ha
  · unfold iqMem at ha hb ⊢; push_cast; constructor <;> (rw [add_div]; linarith)

private theorem iqSub_mem {a b : IQ} {x y : ℝ} (ha : iqMem a x) (hb : iqMem b y) :
    iqMem (iqSub a b) (x - y) := by
  unfold iqMem at ha hb ⊢; unfold iqSub; push_cast; constructor <;> (rw [sub_div]; linarith)

private theorem iqMulInt_mem (k : Int) {s : IQ} {y : ℝ} (hs : iqMem s y) :
    iqMem (iqMulInt k s) ((k : ℝ) * y) := by
  unfold iqMulInt
  split_ifs with h0 hk
  · simp only [beq_iff_eq] at h0; subst h0; simpa using iqMem_zero
  · have hkr : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    unfold iqMem at hs ⊢; push_cast
    exact ⟨by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hs.1 hkr,
           by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hs.2 hkr⟩
  · have hkr : (k : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hk)
    unfold iqMem at hs ⊢; push_cast
    exact ⟨by rw [mul_div_assoc]; exact mul_le_mul_of_nonpos_left hs.2 hkr,
           by rw [mul_div_assoc]; exact mul_le_mul_of_nonpos_left hs.1 hkr⟩

private theorem iqMul_core {a b : IQ} {x y : ℝ} (ha : iqMem a x) (hb : iqMem b y) :
    min (min ((a.lo : ℝ) * (b.lo : ℝ)) ((a.lo : ℝ) * (b.hi : ℝ)))
        (min ((a.hi : ℝ) * (b.lo : ℝ)) ((a.hi : ℝ) * (b.hi : ℝ))) ≤ (x * y) * ((pS32 : ℝ) * (pS32 :
          ℝ)) ∧
    (x * y) * ((pS32 : ℝ) * (pS32 : ℝ)) ≤
    max (max ((a.lo : ℝ) * (b.lo : ℝ)) ((a.lo : ℝ) * (b.hi : ℝ)))
        (max ((a.hi : ℝ) * (b.lo : ℝ)) ((a.hi : ℝ) * (b.hi : ℝ))) := by
  have hp := pS32_pos
  have ha' : (a.lo : ℝ) ≤ x * (pS32 : ℝ) ∧ x * (pS32 : ℝ) ≤ (a.hi : ℝ) := by
    unfold iqMem at ha; exact ⟨(div_le_iff₀ hp).mp ha.1, (le_div_iff₀ hp).mp ha.2⟩
  have hb' : (b.lo : ℝ) ≤ y * (pS32 : ℝ) ∧ y * (pS32 : ℝ) ≤ (b.hi : ℝ) := by
    unfold iqMem at hb; exact ⟨(div_le_iff₀ hp).mp hb.1, (le_div_iff₀ hp).mp hb.2⟩
  set X := x * (pS32 : ℝ); set Y := y * (pS32 : ℝ)
  have hXY : (x * y) * ((pS32 : ℝ) * (pS32 : ℝ)) = X * Y := by dsimp [X, Y]; ring
  rw [hXY]; constructor
  · by_cases hY : 0 ≤ Y
    · have h1 : (a.lo : ℝ) * Y ≤ X * Y := mul_le_mul_of_nonneg_right ha'.1 hY
      by_cases ha0 : 0 ≤ (a.lo : ℝ)
      · exact le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (le_trans
        (mul_le_mul_of_nonneg_left hb'.1 ha0) h1)
      · exact le_trans (le_trans (min_le_left _ _) (min_le_right _ _)) (le_trans
        (mul_le_mul_of_nonpos_left hb'.2 (le_of_not_ge ha0)) h1)
    · have h1 : (a.hi : ℝ) * Y ≤ X * Y := mul_le_mul_of_nonpos_right ha'.2 (le_of_not_ge hY)
      by_cases ha0 : 0 ≤ (a.hi : ℝ)
      · exact le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (le_trans
        (mul_le_mul_of_nonneg_left hb'.1 ha0) h1)
      · exact le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) (le_trans
        (mul_le_mul_of_nonpos_left hb'.2 (le_of_not_ge ha0)) h1)
  · by_cases hY : 0 ≤ Y
    · have h1 : X * Y ≤ (a.hi : ℝ) * Y := mul_le_mul_of_nonneg_right ha'.2 hY
      by_cases ha0 : 0 ≤ (a.hi : ℝ)
      · exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left hb'.2 ha0) (le_trans (le_max_right _
        _) (le_max_right _ _)))
      · exact le_trans h1 (le_trans (mul_le_mul_of_nonpos_left hb'.1 (le_of_not_ge ha0)) (le_trans
        (le_max_left _ _) (le_max_right _ _)))
    · have h1 : X * Y ≤ (a.lo : ℝ) * Y := mul_le_mul_of_nonpos_right ha'.1 (le_of_not_ge hY)
      by_cases ha0 : 0 ≤ (a.lo : ℝ)
      · exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left hb'.2 ha0) (le_trans (le_max_right _
        _) (le_max_left _ _)))
      · exact le_trans h1 (le_trans (mul_le_mul_of_nonpos_left hb'.1 (le_of_not_ge ha0)) (le_trans
        (le_max_left _ _) (le_max_left _ _)))

private theorem iqMul_mem {a b : IQ} {x y : ℝ} (ha : iqMem a x) (hb : iqMem b y) :
    iqMem (iqMul a b) (x * y) := by
  have hp := pS32_pos; have hp2 : (0 : ℝ) < (pS32 : ℝ) * (pS32 : ℝ) := mul_pos hp hp
  have ha' : (a.lo : ℝ) ≤ x * (pS32 : ℝ) ∧ x * (pS32 : ℝ) ≤ (a.hi : ℝ) := by
    unfold iqMem at ha; exact ⟨(div_le_iff₀ hp).mp ha.1, (le_div_iff₀ hp).mp ha.2⟩
  have hb' : (b.lo : ℝ) ≤ y * (pS32 : ℝ) ∧ y * (pS32 : ℝ) ≤ (b.hi : ℝ) := by
    unfold iqMem at hb; exact ⟨(div_le_iff₀ hp).mp hb.1, (le_div_iff₀ hp).mp hb.2⟩
  have hXY : x * y = ((x * (pS32 : ℝ)) * (y * (pS32 : ℝ))) / ((pS32 : ℝ) * (pS32 : ℝ)) := by
    field_simp
  unfold iqMul
  split_ifs with h0 hb0 ha0 ha1 hb1 ha2 ha3 ha4 ha5
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h0
    rcases h0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : x = 0 := by
        rw [h1, h2] at ha'; push_cast at ha'
        exact (mul_eq_zero.mp (le_antisymm ha'.2 ha'.1)).resolve_right (ne_of_gt hp)
      simpa [this] using iqMem_zero
    · have : y = 0 := by
        rw [h1, h2] at hb'; push_cast at hb'
        exact (mul_eq_zero.mp (le_antisymm hb'.2 hb'.1)).resolve_right (ne_of_gt hp)
      simpa [this] using iqMem_zero
  · have hb0' : (0 : ℝ) ≤ (b.lo : ℝ) := by exact_mod_cast hb0
    have ha0' : (0 : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast ha0
    exact ⟨le_trans (pFl32_le _) (by rw [hXY]; push_cast; exact div_le_div_of_nonneg_right
      (mul_le_mul ha'.1 hb'.1 hb0' (by linarith [ha'.1])) (le_of_lt hp2)),
           le_trans (by rw [hXY]; push_cast; exact div_le_div_of_nonneg_right (mul_le_mul ha'.2
             hb'.2 (by linarith [hb'.1]) (by linarith [ha'.1])) (le_of_lt hp2)) (le_pCl32 _)⟩
  · have hb0' : (0 : ℝ) ≤ (b.lo : ℝ) := by exact_mod_cast hb0
    have ha1' : (a.hi : ℝ) ≤ 0 := by exact_mod_cast ha1
    exact ⟨le_trans (pFl32_le _) (by rw [hXY]; push_cast; exact div_le_div_of_nonneg_right (le_trans
      (mul_le_mul_of_nonpos_left hb'.2 (by linarith [ha'.2])) (mul_le_mul_of_nonneg_right ha'.1 (by
      linarith [hb'.1]))) (le_of_lt hp2)),
           le_trans (by rw [hXY]; push_cast; exact div_le_div_of_nonneg_right (le_trans
             (mul_le_mul_of_nonneg_right ha'.2 (by linarith [hb'.1])) (mul_le_mul_of_nonpos_left
             hb'.1 ha1')) (le_of_lt hp2)) (le_pCl32 _)⟩
  · have hb0' : (0 : ℝ) ≤ (b.lo : ℝ) := by exact_mod_cast hb0
    have ha0' : (a.lo : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge ha0)
    have ha1' : (0 : ℝ) ≤ (a.hi : ℝ) := by exact_mod_cast (le_of_not_ge ha1)
    exact ⟨le_trans (pFl32_le _) (by rw [hXY]; push_cast; exact div_le_div_of_nonneg_right (le_trans
      (mul_le_mul_of_nonpos_left hb'.2 ha0') (mul_le_mul_of_nonneg_right ha'.1 (by linarith
      [hb'.1]))) (le_of_lt hp2)),
           le_trans (by rw [hXY]; push_cast; exact div_le_div_of_nonneg_right (le_trans
             (mul_le_mul_of_nonneg_right ha'.2 (by linarith [hb'.1])) (mul_le_mul_of_nonneg_left
             hb'.2 ha1')) (le_of_lt hp2)) (le_pCl32 _)⟩
  · have hb1' : (b.hi : ℝ) ≤ 0 := by exact_mod_cast hb1
    have ha2' : (0 : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast ha2
    exact ⟨le_trans (pFl32_le _) (by rw [hXY]; push_cast; exact div_le_div_of_nonneg_right (le_trans
      (mul_le_mul_of_nonneg_left hb'.1 (by linarith [ha'.1])) (mul_le_mul_of_nonpos_right ha'.2 (by
      linarith [hb'.2]))) (le_of_lt hp2)),
           le_trans (by rw [hXY]; push_cast; exact div_le_div_of_nonneg_right (le_trans
             (mul_le_mul_of_nonpos_right ha'.1 (by linarith [hb'.2])) (mul_le_mul_of_nonneg_left
             hb'.2 ha2')) (le_of_lt hp2)) (le_pCl32 _)⟩
  · have hb1' : (b.hi : ℝ) ≤ 0 := by exact_mod_cast hb1
    have ha3' : (a.hi : ℝ) ≤ 0 := by exact_mod_cast ha3
    exact ⟨le_trans (pFl32_le _) (by rw [hXY]; push_cast; exact div_le_div_of_nonneg_right (le_trans
      (mul_le_mul_of_nonpos_left hb'.2 ha3') (mul_le_mul_of_nonpos_right ha'.2 (by linarith
      [hb'.2]))) (le_of_lt hp2)),
           le_trans (by rw [hXY]; push_cast; exact div_le_div_of_nonneg_right (le_trans
             (mul_le_mul_of_nonpos_right ha'.1 (by linarith [hb'.2])) (mul_le_mul_of_nonpos_left
             hb'.1 (by linarith [ha'.2]))) (le_of_lt hp2)) (le_pCl32 _)⟩
  · have hb1' : (b.hi : ℝ) ≤ 0 := by exact_mod_cast hb1
    have ha2' : (a.lo : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge ha2)
    have ha3' : (0 : ℝ) ≤ (a.hi : ℝ) := by exact_mod_cast (le_of_not_ge ha3)
    exact ⟨le_trans (pFl32_le _) (by rw [hXY]; push_cast; exact div_le_div_of_nonneg_right (le_trans
      (mul_le_mul_of_nonneg_left hb'.1 ha3') (mul_le_mul_of_nonpos_right ha'.2 (by linarith
      [hb'.2]))) (le_of_lt hp2)),
           le_trans (by rw [hXY]; push_cast; exact div_le_div_of_nonneg_right (le_trans
             (mul_le_mul_of_nonpos_right ha'.1 (by linarith [hb'.2])) (mul_le_mul_of_nonpos_left
             hb'.1 ha2')) (le_of_lt hp2)) (le_pCl32 _)⟩
  · have hb0' : (b.lo : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hb0)
    have hb1' : (0 : ℝ) ≤ (b.hi : ℝ) := by exact_mod_cast (le_of_not_ge hb1)
    have ha4' : (0 : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast ha4
    exact ⟨le_trans (pFl32_le _) (by rw [hXY]; push_cast; exact div_le_div_of_nonneg_right (le_trans
      (mul_le_mul_of_nonpos_right ha'.2 hb0') (mul_le_mul_of_nonneg_left hb'.1 (by linarith
      [ha'.1]))) (le_of_lt hp2)),
           le_trans (by rw [hXY]; push_cast; exact div_le_div_of_nonneg_right (le_trans
             (mul_le_mul_of_nonneg_left hb'.2 (by linarith [ha'.1])) (mul_le_mul_of_nonneg_right
             ha'.2 hb1')) (le_of_lt hp2)) (le_pCl32 _)⟩
  · have hb0' : (b.lo : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hb0)
    have hb1' : (0 : ℝ) ≤ (b.hi : ℝ) := by exact_mod_cast (le_of_not_ge hb1)
    have ha5' : (a.hi : ℝ) ≤ 0 := by exact_mod_cast ha5
    exact ⟨le_trans (pFl32_le _) (by rw [hXY]; push_cast; exact div_le_div_of_nonneg_right (le_trans
      (mul_le_mul_of_nonneg_right ha'.1 hb1') (mul_le_mul_of_nonpos_left hb'.2 (by linarith
      [ha'.2]))) (le_of_lt hp2)),
           le_trans (by rw [hXY]; push_cast; exact div_le_div_of_nonneg_right (le_trans
             (mul_le_mul_of_nonpos_left hb'.1 (by linarith [ha'.2])) (mul_le_mul_of_nonpos_right
             ha'.1 hb0')) (le_of_lt hp2)) (le_pCl32 _)⟩
  · have hcore := iqMul_core ha hb
    have hbl : (b.lo : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hb0)
    have hbh : (0 : ℝ) ≤ (b.hi : ℝ) := by exact_mod_cast (le_of_not_ge hb1)
    have hal : (a.lo : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge ha4)
    have hah : (0 : ℝ) ≤ (a.hi : ℝ) := by exact_mod_cast (le_of_not_ge ha5)
    constructor
    · refine le_trans (pFl32_le _) ?_
      rw [div_le_iff₀ hp2]; push_cast
      refine le_trans ?_ hcore.1; simp only [le_min_iff]
      exact ⟨⟨le_trans (min_le_left _ _) (le_trans (mul_nonpos_of_nonpos_of_nonneg hal hbh)
        (mul_nonneg_of_nonpos_of_nonpos hal hbl)), min_le_left _ _⟩,
             ⟨min_le_right _ _, le_trans (min_le_right _ _) (le_trans
               (mul_nonpos_of_nonneg_of_nonpos hah hbl) (mul_nonneg hah hbh))⟩⟩
    · refine le_trans ?_ (le_pCl32 _)
      rw [le_div_iff₀ hp2]; push_cast
      refine le_trans hcore.2 ?_; simp only [max_le_iff]
      exact ⟨⟨le_max_left _ _, le_trans (le_trans (mul_nonpos_of_nonpos_of_nonneg hal hbh)
        (mul_nonneg_of_nonpos_of_nonpos hal hbl)) (le_max_left _ _)⟩,
             ⟨le_trans (le_trans (mul_nonpos_of_nonneg_of_nonpos hah hbl) (mul_nonneg hah hbh))
               (le_max_right _ _), le_max_right _ _⟩⟩

private theorem iqMulNN_mem {a s : IQ} {x y : ℝ} (ha : iqMem a x) (hs : iqMem s y) (hsnn : 0 ≤ s.lo)
  :
    iqMem (iqMulNN a s) (x * y) := by
  have heq : iqMulNN a s = iqMul a s := by unfold iqMulNN iqMul; split_ifs <;> simp_all
  rw [heq]; exact iqMul_mem ha hs

private theorem iqAbs_mem {a : IQ} {x : ℝ} (ha : iqMem a x) :
    |x| ≤ (iqAbs a : ℝ) / (pS32 : ℝ) := by
  have hp := pS32_pos; unfold iqMem at ha; rw [abs_le]
  have h1 : -(iqAbs a : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast (show -(iqAbs a) ≤ a.lo by unfold
    iqAbs; split_ifs <;> omega)
  have h2 : (a.hi : ℝ) ≤ (iqAbs a : ℝ) := by exact_mod_cast (show a.hi ≤ iqAbs a by unfold iqAbs;
    split_ifs <;> omega)
  exact ⟨by calc -((iqAbs a : ℝ) / (pS32 : ℝ)) = (-(iqAbs a : ℝ)) / (pS32 : ℝ) := by ring
              _ ≤ (a.lo : ℝ) / (pS32 : ℝ) := div_le_div_of_nonneg_right h1 (le_of_lt hp)
              _ ≤ x := ha.1,
         le_trans ha.2 (div_le_div_of_nonneg_right h2 (le_of_lt hp))⟩

private theorem iqMid_rad_mem {a : IQ} {x : ℝ} (ha : iqMem a x) :
    |x - (iqMid a : ℝ) / (pS32 : ℝ)| ≤ (iqRad a : ℝ) / (pS32 : ℝ) := by
  have hp := pS32_pos; unfold iqMem at ha
  have hlo : (iqMid a : ℝ) - (iqRad a : ℝ) ≤ (a.lo : ℝ) := by
    unfold iqRad; push_cast; linarith [le_max_left ((iqMid a : ℝ) - (a.lo : ℝ)) ((a.hi : ℝ) - (iqMid
      a : ℝ))]
  have hhi : (a.hi : ℝ) ≤ (iqMid a : ℝ) + (iqRad a : ℝ) := by
    unfold iqRad; push_cast; linarith [le_max_right ((iqMid a : ℝ) - (a.lo : ℝ)) ((a.hi : ℝ) -
      (iqMid a : ℝ))]
  rw [abs_le]
  exact ⟨by have h1 := div_le_div_of_nonneg_right hlo (le_of_lt hp); rw [sub_div] at h1; linarith,
         by have h2 := div_le_div_of_nonneg_right hhi (le_of_lt hp); rw [add_div] at h2; linarith⟩


/-! ## 2. Box Helpers, Algebraic Bridge & Unified `checkUy2Core_sound` -/

private theorem qrDen_pos (q : QR) : (0 : Int) < qrDen q := by unfold qrDen; omega
private theorem qrToQ_eq_div (q : QR) : (qrToQ q : ℝ) = (q.n : ℝ) / (qrDen q : ℝ) := by rw
  [qrToQ_eq_real]; unfold qrDen; push_cast; rfl

private theorem qrPosIccB_sound {a b : QR} (h : qrPosIccB a b = true) :
    (0 : Int) < a.n ∧ (0 : ℝ) < (qrToQ a : ℝ) ∧ (qrToQ a : ℝ) ≤ (qrToQ b : ℝ) := by
  unfold qrPosIccB at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, by rw [qrToQ_eq_div]; exact div_pos (Int.cast_pos.mpr h.1) (Int.cast_pos.mpr
    (qrDen_pos a)),
         by exact_mod_cast (Kepler.Nli.Engines.OxCompact.qrVal_le _ _).mp h.2⟩

private theorem qr_lt_real {a b : QR} (h : a.lt b = true) : (qrToQ a : ℝ) < (qrToQ b : ℝ) := by
  exact_mod_cast (Kepler.Nli.Engines.OxCompact.qrVal_lt _ _).mp h

private theorem diffSqNonnegB_sound {a2 b2 a3 b3 a4 : QR} (h : diffSqNonnegB a2 b2 a3 b3 a4 = true)
    {y2 y3 y4 : ℝ} (hy2l : (qrToQ a2 : ℝ) ≤ y2) (hy2h : y2 ≤ (qrToQ b2 : ℝ))
    (hy3l : (qrToQ a3 : ℝ) ≤ y3) (hy3h : y3 ≤ (qrToQ b3 : ℝ)) (hy4l : (qrToQ a4 : ℝ) ≤ y4)
    (ha2 : 0 < (qrToQ a2 : ℝ)) (ha3 : 0 < (qrToQ a3 : ℝ)) (ha4 : 0 < (qrToQ a4 : ℝ)) :
    0 ≤ (y4 * y4) * (y4 * y4) - (y2 * y2 - y3 * y3) * (y2 * y2 - y3 * y3) := by
  unfold diffSqNonnegB at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hd2 : (0 : ℝ) < (qrDen b2 : ℝ) := Int.cast_pos.mpr (qrDen_pos b2)
  have hd3 : (0 : ℝ) < (qrDen a3 : ℝ) := Int.cast_pos.mpr (qrDen_pos a3)
  have hd4 : (0 : ℝ) < (qrDen a4 : ℝ) := Int.cast_pos.mpr (qrDen_pos a4)
  have hd2' : (0 : ℝ) < (qrDen a2 : ℝ) := Int.cast_pos.mpr (qrDen_pos a2)
  have hd3' : (0 : ℝ) < (qrDen b3 : ℝ) := Int.cast_pos.mpr (qrDen_pos b3)
  have h1r : ((b2.n : ℝ) * (b2.n : ℝ)) * ((qrDen a4 : ℝ) * (qrDen a4 : ℝ) * (qrDen a3 : ℝ) * (qrDen
    a3 : ℝ)) ≤
      ((a4.n : ℝ) * (a4.n : ℝ) * (qrDen a3 : ℝ) * (qrDen a3 : ℝ) +
       (a3.n : ℝ) * (a3.n : ℝ) * (qrDen a4 : ℝ) * (qrDen a4 : ℝ)) * ((qrDen b2 : ℝ) * (qrDen b2 :
         ℝ)) := by exact_mod_cast h.1
  have h2r : ((b3.n : ℝ) * (b3.n : ℝ)) * ((qrDen a4 : ℝ) * (qrDen a4 : ℝ) * (qrDen a2 : ℝ) * (qrDen
    a2 : ℝ)) ≤
      ((a4.n : ℝ) * (a4.n : ℝ) * (qrDen a2 : ℝ) * (qrDen a2 : ℝ) +
       (a2.n : ℝ) * (a2.n : ℝ) * (qrDen a4 : ℝ) * (qrDen a4 : ℝ)) * ((qrDen b3 : ℝ) * (qrDen b3 :
         ℝ)) := by exact_mod_cast h.2
  have hc1 : (qrToQ b2 : ℝ) * (qrToQ b2 : ℝ) ≤ (qrToQ a4 : ℝ) * (qrToQ a4 : ℝ) + (qrToQ a3 : ℝ) *
    (qrToQ a3 : ℝ) := by
    rw [qrToQ_eq_div, qrToQ_eq_div, qrToQ_eq_div]
    have hpos : (0 : ℝ) < ((qrDen b2 : ℝ) * (qrDen b2 : ℝ)) * ((qrDen a4 : ℝ) * (qrDen a4 : ℝ) *
      (qrDen a3 : ℝ) * (qrDen a3 : ℝ)) := by positivity
    have hdiv := div_le_div_of_nonneg_right h1r (le_of_lt hpos)
    have hl : ((b2.n : ℝ) * (b2.n : ℝ)) * ((qrDen a4 : ℝ) * (qrDen a4 : ℝ) * (qrDen a3 : ℝ) * (qrDen
      a3 : ℝ)) /
        (((qrDen b2 : ℝ) * (qrDen b2 : ℝ)) * ((qrDen a4 : ℝ) * (qrDen a4 : ℝ) * (qrDen a3 : ℝ) *
          (qrDen a3 : ℝ))) =
        (b2.n : ℝ) / (qrDen b2 : ℝ) * ((b2.n : ℝ) / (qrDen b2 : ℝ)) := by field_simp
    have hr : ((a4.n : ℝ) * (a4.n : ℝ) * (qrDen a3 : ℝ) * (qrDen a3 : ℝ) +
         (a3.n : ℝ) * (a3.n : ℝ) * (qrDen a4 : ℝ) * (qrDen a4 : ℝ)) * ((qrDen b2 : ℝ) * (qrDen b2 :
           ℝ)) /
        (((qrDen b2 : ℝ) * (qrDen b2 : ℝ)) * ((qrDen a4 : ℝ) * (qrDen a4 : ℝ) * (qrDen a3 : ℝ) *
          (qrDen a3 : ℝ))) =
        (a4.n : ℝ) / (qrDen a4 : ℝ) * ((a4.n : ℝ) / (qrDen a4 : ℝ)) +
        (a3.n : ℝ) / (qrDen a3 : ℝ) * ((a3.n : ℝ) / (qrDen a3 : ℝ)) := by field_simp
    linarith
  have hc2 : (qrToQ b3 : ℝ) * (qrToQ b3 : ℝ) ≤ (qrToQ a4 : ℝ) * (qrToQ a4 : ℝ) + (qrToQ a2 : ℝ) *
    (qrToQ a2 : ℝ) := by
    rw [qrToQ_eq_div, qrToQ_eq_div, qrToQ_eq_div]
    have hpos : (0 : ℝ) < ((qrDen b3 : ℝ) * (qrDen b3 : ℝ)) * ((qrDen a4 : ℝ) * (qrDen a4 : ℝ) *
      (qrDen a2 : ℝ) * (qrDen a2 : ℝ)) := by positivity
    have hdiv := div_le_div_of_nonneg_right h2r (le_of_lt hpos)
    have hl : ((b3.n : ℝ) * (b3.n : ℝ)) * ((qrDen a4 : ℝ) * (qrDen a4 : ℝ) * (qrDen a2 : ℝ) * (qrDen
      a2 : ℝ)) /
        (((qrDen b3 : ℝ) * (qrDen b3 : ℝ)) * ((qrDen a4 : ℝ) * (qrDen a4 : ℝ) * (qrDen a2 : ℝ) *
          (qrDen a2 : ℝ))) =
        (b3.n : ℝ) / (qrDen b3 : ℝ) * ((b3.n : ℝ) / (qrDen b3 : ℝ)) := by field_simp
    have hr : ((a4.n : ℝ) * (a4.n : ℝ) * (qrDen a2 : ℝ) * (qrDen a2 : ℝ) +
         (a2.n : ℝ) * (a2.n : ℝ) * (qrDen a4 : ℝ) * (qrDen a4 : ℝ)) * ((qrDen b3 : ℝ) * (qrDen b3 :
           ℝ)) /
        (((qrDen b3 : ℝ) * (qrDen b3 : ℝ)) * ((qrDen a4 : ℝ) * (qrDen a4 : ℝ) * (qrDen a2 : ℝ) *
          (qrDen a2 : ℝ))) =
        (a4.n : ℝ) / (qrDen a4 : ℝ) * ((a4.n : ℝ) / (qrDen a4 : ℝ)) +
        (a2.n : ℝ) / (qrDen a2 : ℝ) * ((a2.n : ℝ) / (qrDen a2 : ℝ)) := by field_simp
    linarith
  have h2_nn : 0 ≤ y2 := le_trans (le_of_lt ha2) hy2l
  have h3_nn : 0 ≤ y3 := le_trans (le_of_lt ha3) hy3l
  have h4_nn : 0 ≤ y4 := le_trans (le_of_lt ha4) hy4l
  have h22 : y2 * y2 ≤ y4 * y4 + y3 * y3 := by
    have a := mul_le_mul hy2h hy2h h2_nn (le_trans h2_nn hy2h)
    have b := mul_le_mul hy4l hy4l (le_of_lt ha4) h4_nn
    have c := mul_le_mul hy3l hy3l (le_of_lt ha3) h3_nn
    linarith only [a, b, c, hc1]
  have h33 : y3 * y3 ≤ y4 * y4 + y2 * y2 := by
    have a := mul_le_mul hy3h hy3h h3_nn (le_trans h3_nn hy3h)
    have b := mul_le_mul hy4l hy4l (le_of_lt ha4) h4_nn
    have c := mul_le_mul hy2l hy2l (le_of_lt ha2) h2_nn
    linarith only [a, b, c, hc2]
  have hfac : (y4 * y4) * (y4 * y4) - (y2 * y2 - y3 * y3) * (y2 * y2 - y3 * y3) =
      (y4 * y4 + y3 * y3 - y2 * y2) * (y4 * y4 + y2 * y2 - y3 * y3) := by ring
  rw [hfac]; exact mul_nonneg (sub_nonneg.mpr h22) (sub_nonneg.mpr h33)

private theorem boxXIQ_sound {a b : QR} (hab : qrPosIccB a b = true) {y : ℝ}
    (hyl : (qrToQ a : ℝ) ≤ y) (hyh : y ≤ (qrToQ b : ℝ)) :
    iqMem (boxXIQ a b) (y * y) ∧ 0 ≤ (boxXIQ a b).hi := by
  obtain ⟨_, ha_pos, _⟩ := qrPosIccB_sound hab
  have hfl := iFlDiv_le (a.n * a.n * pS32) (qrDen a * qrDen a) (mul_pos (qrDen_pos a) (qrDen_pos a))
  have hcl := le_iClDiv (b.n * b.n * pS32) (qrDen b * qrDen b) (mul_pos (qrDen_pos b) (qrDen_pos b))
  have hp := pS32_pos
  have hy_nn : 0 ≤ y := le_trans (le_of_lt ha_pos) hyl
  have ha_sq : (qrToQ a : ℝ) * (qrToQ a : ℝ) ≤ y * y := mul_le_mul hyl hyl (le_of_lt ha_pos) hy_nn
  have hb_sq : y * y ≤ (qrToQ b : ℝ) * (qrToQ b : ℝ) := mul_le_mul hyh hyh hy_nn (le_trans hy_nn
    hyh)
  have hmem : iqMem (boxXIQ a b) (y * y) := by
    unfold iqMem boxXIQ; constructor
    · refine le_trans ?_ ha_sq; rw [qrToQ_eq_div, div_le_iff₀ hp]; push_cast at hfl
      calc (iFlDiv (a.n * a.n * pS32) (qrDen a * qrDen a) : ℝ) ≤ (a.n : ℝ) * (a.n : ℝ) * (pS32 : ℝ)
        / ((qrDen a : ℝ) * (qrDen a : ℝ)) := hfl
        _ = (a.n : ℝ) / (qrDen a : ℝ) * ((a.n : ℝ) / (qrDen a : ℝ)) * (pS32 : ℝ) := by ring
    · refine le_trans hb_sq ?_; rw [qrToQ_eq_div, le_div_iff₀ hp]; push_cast at hcl
      calc (b.n : ℝ) / (qrDen b : ℝ) * ((b.n : ℝ) / (qrDen b : ℝ)) * (pS32 : ℝ) = (b.n : ℝ) * (b.n :
        ℝ) * (pS32 : ℝ) / ((qrDen b : ℝ) * (qrDen b : ℝ)) := by ring
        _ ≤ (iClDiv (b.n * b.n * pS32) (qrDen b * qrDen b) : ℝ) := hcl
  have hhi_nn : 0 ≤ (boxXIQ a b).hi := by
    have h1 : (0 : ℝ) ≤ ((boxXIQ a b).hi : ℝ) / (pS32 : ℝ) := le_trans (mul_self_nonneg y) hmem.2
    exact_mod_cast ((div_nonneg_iff.mp h1).elim (fun h => h.1) (fun h => by linarith))
  exact ⟨hmem, hhi_nn⟩

private theorem boxCW48_sound {a b : QR} (hab : qrPosIccB a b = true) {y : ℝ}
    (hyl : (qrToQ a : ℝ) ≤ y) (hyh : y ≤ (qrToQ b : ℝ)) :
    let cw := boxCW48 a b
    let u := y * y - (cw.1 : ℝ) / (pS48N : ℝ)
    y * y = (cw.1 : ℝ) / (pS48N : ℝ) + u ∧
    |u| ≤ (cw.2 : ℝ) / (pS48N : ℝ) ∧
    |y * y| ≤ ((Nat.add cw.1 cw.2 : Nat) : ℝ) / (pS48N : ℝ) ∧
    ((Nat.add cw.1 cw.2 : Nat) : ℝ) / (pS48N : ℝ) ≤ (xBound48 cw.1 cw.2 : ℝ) := by
  obtain ⟨_, ha_pos, hab_le⟩ := qrPosIccB_sound hab
  have hda := qrDen_pos a; have hdb := qrDen_pos b
  set xlo := iFlDiv (a.n * a.n * pS48I) (qrDen a * qrDen a)
  set xhi := iClDiv (b.n * b.n * pS48I) (qrDen b * qrDen b)
  have hfl := iFlDiv_le (a.n * a.n * pS48I) (qrDen a * qrDen a) (mul_pos hda hda)
  have hcl := le_iClDiv (b.n * b.n * pS48I) (qrDen b * qrDen b) (mul_pos hdb hdb)
  have hp := pS48_pos
  have hy_nn : 0 ≤ y := le_trans (le_of_lt ha_pos) hyl
  have ha_sq : (qrToQ a : ℝ) * (qrToQ a : ℝ) ≤ y * y := mul_le_mul hyl hyl (le_of_lt ha_pos) hy_nn
  have hb_sq : y * y ≤ (qrToQ b : ℝ) * (qrToQ b : ℝ) := mul_le_mul hyh hyh hy_nn (le_trans hy_nn
    hyh)
  have hxlo_le : (xlo : ℝ) / (pS48N : ℝ) ≤ y * y := by
    refine le_trans ?_ ha_sq; rw [qrToQ_eq_div, div_le_iff₀ hp]; push_cast at hfl; rw [pS48I_eq] at
      hfl
    calc (xlo : ℝ) ≤ (a.n : ℝ) * (a.n : ℝ) * (pS48N : ℝ) / ((qrDen a : ℝ) * (qrDen a : ℝ)) := hfl
      _ = (a.n : ℝ) / (qrDen a : ℝ) * ((a.n : ℝ) / (qrDen a : ℝ)) * (pS48N : ℝ) := by ring
  have hle_xhi : y * y ≤ (xhi : ℝ) / (pS48N : ℝ) := by
    refine le_trans hb_sq ?_; rw [qrToQ_eq_div, le_div_iff₀ hp]; push_cast at hcl; rw [pS48I_eq] at
      hcl
    calc (b.n : ℝ) / (qrDen b : ℝ) * ((b.n : ℝ) / (qrDen b : ℝ)) * (pS48N : ℝ) = (b.n : ℝ) * (b.n :
      ℝ) * (pS48N : ℝ) / ((qrDen b : ℝ) * (qrDen b : ℝ)) := by ring
      _ ≤ (xhi : ℝ) := hcl
  have hxlo_nn : 0 ≤ xlo := Int.ediv_nonneg (mul_nonneg (mul_self_nonneg _) (by decide)) (le_of_lt
    (mul_pos hda hda))
  have hxlo_le_xhi : xlo ≤ xhi := by
    have h1 : (xlo : ℝ) / (pS48N : ℝ) ≤ (xhi : ℝ) / (pS48N : ℝ) := le_trans hxlo_le hle_xhi
    exact_mod_cast (div_le_div_iff_of_pos_right hp).mp h1
  have hc_nn : 0 ≤ Int.ediv (xlo + xhi) 2 := Int.ediv_nonneg (by omega) (by decide)
  have hw_nn : 0 ≤ Int.ediv (xhi - xlo + 1) 2 := Int.ediv_nonneg (by omega) (by decide)
  have hc_eq : ((Int.ediv (xlo + xhi) 2).toNat : Int) = Int.ediv (xlo + xhi) 2 :=
    Int.toNat_of_nonneg hc_nn
  have hw_eq : ((Int.ediv (xhi - xlo + 1) 2).toNat : Int) = Int.ediv (xhi - xlo + 1) 2 :=
    Int.toNat_of_nonneg hw_nn
  have hdiv2 : ∀ k : Int, Int.ediv k 2 = k / 2 := fun _ => rfl
  have hcmw : ((boxCW48 a b).1 : Int) - ((boxCW48 a b).2 : Int) ≤ xlo := by
    have h1 : (boxCW48 a b).1 = (Int.ediv (xlo + xhi) 2).toNat := rfl
    have h2 : (boxCW48 a b).2 = (Int.ediv (xhi - xlo + 1) 2).toNat := rfl
    rw [h1, h2, hc_eq, hw_eq, hdiv2, hdiv2]; omega
  have hcpw : xhi ≤ ((boxCW48 a b).1 : Int) + ((boxCW48 a b).2 : Int) := by
    have h1 : (boxCW48 a b).1 = (Int.ediv (xlo + xhi) 2).toNat := rfl
    have h2 : (boxCW48 a b).2 = (Int.ediv (xhi - xlo + 1) 2).toNat := rfl
    rw [h1, h2, hc_eq, hw_eq, hdiv2, hdiv2]; omega
  have hcmw_r : (((boxCW48 a b).1 : ℝ) - ((boxCW48 a b).2 : ℝ)) / (pS48N : ℝ) ≤ y * y :=
    le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hcmw) (le_of_lt hp)) hxlo_le
  have hcpw_r : y * y ≤ (((boxCW48 a b).1 : ℝ) + ((boxCW48 a b).2 : ℝ)) / (pS48N : ℝ) :=
    le_trans hle_xhi (div_le_div_of_nonneg_right (by exact_mod_cast hcpw) (le_of_lt hp))
  have hxb : ((Nat.add (boxCW48 a b).1 (boxCW48 a b).2 : Nat) : ℝ) / (pS48N : ℝ) ≤ (xBound48
    (boxCW48 a b).1 (boxCW48 a b).2 : ℝ) := by
    rw [div_le_iff₀ hp]; unfold xBound48
    simp only [nat_add_eq, nat_div_eq]
    have hnat : (boxCW48 a b).1 + (boxCW48 a b).2 ≤ ((pS48M1 + ((boxCW48 a b).1 + (boxCW48 a b).2))
      / pS48N) * pS48N := by
      have hlt := Nat.lt_div_mul_add (a := pS48M1 + ((boxCW48 a b).1 + (boxCW48 a b).2)) (b :=
        pS48N) (by decide)
      have hm1 : pS48M1 + 1 = pS48N := by decide
      omega
    exact_mod_cast hnat
  refine ⟨by ring, ?_, ?_, hxb⟩
  · rw [abs_le]; rw [sub_div] at hcmw_r; rw [add_div] at hcpw_r; exact ⟨by linarith, by linarith⟩
  · rw [abs_of_nonneg (mul_self_nonneg y)]; simpa [nat_add_eq, Nat.cast_add] using hcpw_r

private theorem boxL4_48_sound {a b : QR} (hab : qrPosIccB a b = true)
    (hposB : (Nat.blt 0 (boxL4_48 a b).1 || Nat.blt 0 (boxL4_48 a b).2) = true) :
    let l4 := boxL4_48 a b
    ∀ y : ℝ, (qrToQ a : ℝ) ≤ y → y ≤ (qrToQ b : ℝ) →
      0 < (l4.1 : ℝ) / (pS48N : ℝ) + ((l4.2 : ℝ) / (pS48N : ℝ)) * (y * y) ∧
      (l4.1 : ℝ) / (pS48N : ℝ) + ((l4.2 : ℝ) / (pS48N : ℝ)) * (y * y) ≤ y := by
  obtain ⟨han, ha_pos, hab_le⟩ := qrPosIccB_sound hab
  have hda := qrDen_pos a; have hdb := qrDen_pos b
  have hb_pos : (0 : ℝ) < (qrToQ b : ℝ) := lt_of_lt_of_le ha_pos hab_le
  have hbn : (0 : Int) < b.n := by
    have hdb_r : (0 : ℝ) < (qrDen b : ℝ) := Int.cast_pos.mpr hdb
    have h1 : (0 : ℝ) < (b.n : ℝ) / (qrDen b : ℝ) := by rwa [← qrToQ_eq_div]
    exact_mod_cast ((div_pos_iff.mp h1).elim (fun h => h.1) (fun h => by linarith))
  set sumN := a.n * qrDen b + b.n * qrDen a
  have hsum_pos : (0 : Int) < sumN := add_pos (mul_pos han hdb) (mul_pos hbn hda)
  have hsum_r : (0 : ℝ) < (qrToQ a : ℝ) + (qrToQ b : ℝ) := add_pos ha_pos hb_pos
  have hflA := iFlDiv_le (a.n * b.n * pS48I) sumN hsum_pos
  have hflB := iFlDiv_le (qrDen a * qrDen b * pS48I) sumN hsum_pos
  have hAnn : 0 ≤ iFlDiv (a.n * b.n * pS48I) sumN := Int.ediv_nonneg (mul_nonneg (mul_nonneg
    (le_of_lt han) (le_of_lt hbn)) (by decide)) (le_of_lt hsum_pos)
  have hBnn : 0 ≤ iFlDiv (qrDen a * qrDen b * pS48I) sumN := Int.ediv_nonneg (mul_nonneg (mul_nonneg
    (le_of_lt hda) (le_of_lt hdb)) (by decide)) (le_of_lt hsum_pos)
  have hAeq : (((boxL4_48 a b).1 : Nat) : ℝ) = (iFlDiv (a.n * b.n * pS48I) sumN : ℝ) := by
    unfold boxL4_48; exact_mod_cast Int.toNat_of_nonneg hAnn
  have hBeq : (((boxL4_48 a b).2 : Nat) : ℝ) = (iFlDiv (qrDen a * qrDen b * pS48I) sumN : ℝ) := by
    unfold boxL4_48; exact_mod_cast Int.toNat_of_nonneg hBnn
  have hp := pS48_pos
  have hAle : ((boxL4_48 a b).1 : ℝ) / (pS48N : ℝ) ≤ (qrToQ a : ℝ) * (qrToQ b : ℝ) / ((qrToQ a : ℝ)
    + (qrToQ b : ℝ)) := by
    rw [hAeq, div_le_iff₀ hp, qrToQ_eq_div, qrToQ_eq_div]; push_cast at hflA; rw [pS48I_eq] at hflA
    calc (iFlDiv (a.n * b.n * pS48I) sumN : ℝ) ≤ (a.n : ℝ) * (b.n : ℝ) * (pS48N : ℝ) / (sumN : ℝ) :=
      hflA
      _ = (a.n : ℝ) / (qrDen a : ℝ) * ((b.n : ℝ) / (qrDen b : ℝ)) / ((a.n : ℝ) / (qrDen a : ℝ) +
        (b.n : ℝ) / (qrDen b : ℝ)) * (pS48N : ℝ) := by
        dsimp [sumN]; push_cast; field_simp
  have hBle : ((boxL4_48 a b).2 : ℝ) / (pS48N : ℝ) ≤ 1 / ((qrToQ a : ℝ) + (qrToQ b : ℝ)) := by
    rw [hBeq, div_le_iff₀ hp, qrToQ_eq_div, qrToQ_eq_div]; push_cast at hflB; rw [pS48I_eq] at hflB
    calc (iFlDiv (qrDen a * qrDen b * pS48I) sumN : ℝ) ≤ (qrDen a : ℝ) * (qrDen b : ℝ) * (pS48N : ℝ)
      / (sumN : ℝ) := hflB
      _ = 1 / ((a.n : ℝ) / (qrDen a : ℝ) + (b.n : ℝ) / (qrDen b : ℝ)) * (pS48N : ℝ) := by
        dsimp [sumN]; push_cast; field_simp
  dsimp only; intro y hyl hyh
  have hy_pos : 0 < y := lt_of_lt_of_le ha_pos hyl
  constructor
  · simp only [Bool.or_eq_true, Nat.blt_eq] at hposB
    rcases hposB with hA | hB
    · have : 0 < ((boxL4_48 a b).1 : ℝ) / (pS48N : ℝ) := div_pos (Nat.cast_pos.mpr hA) hp
      have : 0 ≤ ((boxL4_48 a b).2 : ℝ) / (pS48N : ℝ) * (y * y) := mul_nonneg (div_nonneg
        (Nat.cast_nonneg _) (le_of_lt hp)) (mul_self_nonneg y)
      linarith
    · have : 0 ≤ ((boxL4_48 a b).1 : ℝ) / (pS48N : ℝ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt
      hp)
      have : 0 < ((boxL4_48 a b).2 : ℝ) / (pS48N : ℝ) * (y * y) := mul_pos (div_pos
        (Nat.cast_pos.mpr hB) hp) (mul_pos hy_pos hy_pos)
      linarith
  · have hsec : (qrToQ a : ℝ) * (qrToQ b : ℝ) / ((qrToQ a : ℝ) + (qrToQ b : ℝ)) + 1 / ((qrToQ a : ℝ)
    + (qrToQ b : ℝ)) * (y * y) ≤ y := by
      have hdiff : y - ((qrToQ a : ℝ) * (qrToQ b : ℝ) / ((qrToQ a : ℝ) + (qrToQ b : ℝ)) + 1 /
        ((qrToQ a : ℝ) + (qrToQ b : ℝ)) * (y * y)) =
          ((qrToQ b : ℝ) - y) * (y - (qrToQ a : ℝ)) / ((qrToQ a : ℝ) + (qrToQ b : ℝ)) := by
            field_simp [ne_of_gt hsum_r]; ring
      have hnn : 0 ≤ ((qrToQ b : ℝ) - y) * (y - (qrToQ a : ℝ)) / ((qrToQ a : ℝ) + (qrToQ b : ℝ)) :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr hyh) (sub_nonneg.mpr hyl)) (le_of_lt hsum_r)
      linarith only [hdiff, hnn]
    have h1' := mul_le_mul_of_nonneg_right hBle (mul_self_nonneg y)
    linarith only [hAle, h1', hsec]

private theorem boxEYAdd_sound {aAdd a b : QR} (hab : qrPosIccB a b = true) {y : ℝ}
    (hyl : (qrToQ a : ℝ) ≤ y) (hyh : y ≤ (qrToQ b : ℝ)) :
    let ey := boxEYAdd aAdd a b
    let mA := (iqMid ey.1 : ℝ) / (pS32 : ℝ)
    let mB := (iqMid ey.2 : ℝ) / (pS32 : ℝ)
    let d := iqRad ey.1 + pCl32 (iqRad ey.2 * (boxXIQ a b).hi)
    |(rho y + (qrToQ aAdd : ℝ)) * y - (mA + mB * (y * y))| ≤ (d : ℝ) / (pS32 : ℝ) := by
  obtain ⟨han, ha_pos, hab_le⟩ := qrPosIccB_sound hab
  have hda := qrDen_pos a; have hdb := qrDen_pos b
  have hb_pos : (0 : ℝ) < (qrToQ b : ℝ) := lt_of_lt_of_le ha_pos hab_le
  have hbn : (0 : Int) < b.n := by
    have hdb_r : (0 : ℝ) < (qrDen b : ℝ) := Int.cast_pos.mpr hdb
    have h1 : (0 : ℝ) < (b.n : ℝ) / (qrDen b : ℝ) := by rwa [← qrToQ_eq_div]
    exact_mod_cast ((div_pos_iff.mp h1).elim (fun h => h.1) (fun h => by linarith))
  set sumN := a.n * qrDen b + b.n * qrDen a
  have hsum_pos : (0 : Int) < sumN := add_pos (mul_pos han hdb) (mul_pos hbn hda)
  have hsum_r : (0 : ℝ) < (qrToQ a : ℝ) + (qrToQ b : ℝ) := add_pos ha_pos hb_pos
  have hp := pS32_pos
  set cy : ℝ := y - (y * y) / ((qrToQ a : ℝ) + (qrToQ b : ℝ))
  have hcy_lo : (qrToQ a : ℝ) * (qrToQ b : ℝ) / ((qrToQ a : ℝ) + (qrToQ b : ℝ)) ≤ cy := by
    have hdiff : cy - (qrToQ a : ℝ) * (qrToQ b : ℝ) / ((qrToQ a : ℝ) + (qrToQ b : ℝ)) =
        ((qrToQ b : ℝ) - y) * (y - (qrToQ a : ℝ)) / ((qrToQ a : ℝ) + (qrToQ b : ℝ)) := by dsimp
          [cy]; field_simp [ne_of_gt hsum_r]; ring
    linarith only [hdiff, div_nonneg (mul_nonneg (sub_nonneg.mpr hyh) (sub_nonneg.mpr hyl))
      (le_of_lt hsum_r)]
  have hcy_hi : cy ≤ ((qrToQ a : ℝ) + (qrToQ b : ℝ)) / 4 := by
    have hdiff : ((qrToQ a : ℝ) + (qrToQ b : ℝ)) / 4 - cy =
        (2 * y - ((qrToQ a : ℝ) + (qrToQ b : ℝ))) ^ 2 / (4 * ((qrToQ a : ℝ) + (qrToQ b : ℝ))) := by
          dsimp [cy]; field_simp [ne_of_gt hsum_r]; ring
    linarith only [hdiff, div_nonneg (sq_nonneg (2 * y - ((qrToQ a : ℝ) + (qrToQ b : ℝ)))) (show 0 ≤
      4 * ((qrToQ a : ℝ) + (qrToQ b : ℝ)) by linarith only [hsum_r])]
  let abIv : IQ := ⟨iFlDiv (a.n * b.n * pS32) sumN, iClDiv (sumN * pS32) (4 * qrDen a * qrDen b)⟩
  let invSum : IQ := iqRat (qrDen a * qrDen b) sumN
  have habIv_mem : iqMem abIv cy := by
    unfold iqMem; dsimp only [abIv]
    have hfl := iFlDiv_le (a.n * b.n * pS32) sumN hsum_pos
    have hcl := le_iClDiv (sumN * pS32) (4 * qrDen a * qrDen b) (by positivity)
    push_cast at hfl hcl; constructor
    · refine le_trans ?_ hcy_lo; rw [div_le_iff₀ hp, qrToQ_eq_div, qrToQ_eq_div]
      calc (iFlDiv (a.n * b.n * pS32) sumN : ℝ) ≤ (a.n : ℝ) * (b.n : ℝ) * (pS32 : ℝ) / (sumN : ℝ) :=
        hfl
        _ = (a.n : ℝ) / (qrDen a : ℝ) * ((b.n : ℝ) / (qrDen b : ℝ)) / ((a.n : ℝ) / (qrDen a : ℝ) +
          (b.n : ℝ) / (qrDen b : ℝ)) * (pS32 : ℝ) := by dsimp [sumN]; push_cast; field_simp
    · refine le_trans hcy_hi ?_; rw [le_div_iff₀ hp, qrToQ_eq_div, qrToQ_eq_div]
      calc ((a.n : ℝ) / (qrDen a : ℝ) + (b.n : ℝ) / (qrDen b : ℝ)) / 4 * (pS32 : ℝ) = (sumN : ℝ) *
        (pS32 : ℝ) / (4 * (qrDen a : ℝ) * (qrDen b : ℝ)) := by dsimp [sumN]; push_cast; field_simp
        _ ≤ (iClDiv (sumN * pS32) (4 * qrDen a * qrDen b) : ℝ) := hcl
  have hinv_mem : iqMem invSum (1 / ((qrToQ a : ℝ) + (qrToQ b : ℝ))) := by
    have h := iqMem_rat (qrDen a * qrDen b) sumN hsum_pos
    have heq : ((qrDen a * qrDen b : Int) : ℝ) / (sumN : ℝ) = 1 / ((qrToQ a : ℝ) + (qrToQ b : ℝ)) :=
      by
      rw [qrToQ_eq_div, qrToQ_eq_div]; dsimp [sumN]; push_cast; field_simp
    rwa [heq] at h
  have habIv_nn : 0 ≤ abIv.lo := Int.ediv_nonneg (mul_nonneg (mul_nonneg (le_of_lt han) (le_of_lt
    hbn)) (by decide)) (le_of_lt hsum_pos)
  have hinv_nn : 0 ≤ invSum.lo := Int.ediv_nonneg (mul_nonneg (mul_nonneg (le_of_lt hda) (le_of_lt
    hdb)) (by decide)) (le_of_lt hsum_pos)
  set rs : ℝ := (25 / 13 : ℝ) * const1
  have hr0Add_mem : iqMem (iqAdd iqR0 (iqQR aAdd)) ((1 - 2 * rs) + (qrToQ aAdd : ℝ)) := iqAdd_mem
    iqR0_mem (iqMem_qr aAdd)
  have heyA_mem : iqMem (boxEYAdd aAdd a b).1 (((1 - 2 * rs) + (qrToQ aAdd : ℝ)) * cy) := by
    simpa [boxEYAdd, abIv] using iqMulNN_mem hr0Add_mem habIv_mem habIv_nn
  have heyB_mem : iqMem (boxEYAdd aAdd a b).2 (((1 - 2 * rs) + (qrToQ aAdd : ℝ)) * (1 / ((qrToQ a :
    ℝ) + (qrToQ b : ℝ))) + rs) := by
    simpa [boxEYAdd, invSum] using iqAdd_mem (iqMulNN_mem hr0Add_mem hinv_mem hinv_nn)
      iqRhoSlope_mem
  have hrho_eq : (rho y + (qrToQ aAdd : ℝ)) * y =
      (((1 - 2 * rs) + (qrToQ aAdd : ℝ)) * cy) +
      (((1 - 2 * rs) + (qrToQ aAdd : ℝ)) * (1 / ((qrToQ a : ℝ) + (qrToQ b : ℝ))) + rs) * (y * y) :=
        by
    rw [rho_eq]; dsimp [cy, rs]; field_simp [ne_of_gt hsum_r]; ring
  have hradA := iqMid_rad_mem heyA_mem
  have hradB := iqMid_rad_mem heyB_mem
  obtain ⟨hx_mem, _⟩ := boxXIQ_sound hab hyl hyh
  have hclB := le_pCl32 (iqRad (boxEYAdd aAdd a b).2 * (boxXIQ a b).hi); push_cast at hclB
  have hxy_bound : |((((1 - 2 * rs) + (qrToQ aAdd : ℝ)) * (1 / ((qrToQ a : ℝ) + (qrToQ b : ℝ))) +
    rs) -
        (iqMid (boxEYAdd aAdd a b).2 : ℝ) / (pS32 : ℝ)) * (y * y)| ≤
      (pCl32 (iqRad (boxEYAdd aAdd a b).2 * (boxXIQ a b).hi) : ℝ) / (pS32 : ℝ) := by
    rw [abs_mul, abs_of_nonneg (mul_self_nonneg y)]
    have h1 := mul_le_mul hradB hx_mem.2 (mul_self_nonneg y) (le_trans (abs_nonneg _) hradB)
    have h2 : (iqRad (boxEYAdd aAdd a b).2 : ℝ) / (pS32 : ℝ) * (((boxXIQ a b).hi : ℝ) / (pS32 : ℝ))
      =
        (iqRad (boxEYAdd aAdd a b).2 : ℝ) * ((boxXIQ a b).hi : ℝ) / ((pS32 : ℝ) * (pS32 : ℝ)) := by
          ring
    linarith
  have hdiff_eq : (rho y + (qrToQ aAdd : ℝ)) * y - ((iqMid (boxEYAdd aAdd a b).1 : ℝ) / (pS32 : ℝ) +
        (iqMid (boxEYAdd aAdd a b).2 : ℝ) / (pS32 : ℝ) * (y * y)) =
      ((((1 - 2 * rs) + (qrToQ aAdd : ℝ)) * cy) - (iqMid (boxEYAdd aAdd a b).1 : ℝ) / (pS32 : ℝ)) +
      ((((1 - 2 * rs) + (qrToQ aAdd : ℝ)) * (1 / ((qrToQ a : ℝ) + (qrToQ b : ℝ))) + rs) -
        (iqMid (boxEYAdd aAdd a b).2 : ℝ) / (pS32 : ℝ)) * (y * y) := by rw [hrho_eq]; ring
  dsimp only; rw [hdiff_eq]
  have htri := abs_add_le
    ((((1 - 2 * rs) + (qrToQ aAdd : ℝ)) * cy) - (iqMid (boxEYAdd aAdd a b).1 : ℝ) / (pS32 : ℝ))
    (((((1 - 2 * rs) + (qrToQ aAdd : ℝ)) * (1 / ((qrToQ a : ℝ) + (qrToQ b : ℝ))) + rs) -
      (iqMid (boxEYAdd aAdd a b).2 : ℝ) / (pS32 : ℝ)) * (y * y))
  rw [Int.cast_add, add_div]; linarith

private noncomputable def rC1 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  let a1 := x2 + x3 - x4; let S := x1 + x2 + x3 + x4 + x5 + x6
  let Dp := (x5 - x3) * (x2 - x6) + x1 * (S - 2 * x1 - 3 * x4)
  let u := 4 * (x2 * x3) - a1 * a1
  let D := deltaX x1 x2 x3 x4 x5 x6
  u * (D + x4 * Dp) - 4 * (x4 * D) * a1

private noncomputable def rC2 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  let a2 := x1 + x3 - x5; let S := x1 + x2 + x3 + x4 + x5 + x6
  let Dp := (x5 - x3) * (x2 - x6) + x1 * (S - 2 * x1 - 3 * x4)
  let D := deltaX x1 x2 x3 x4 x5 x6
  let K2 := x3 * (2 * x3 + 3 * x6 - S) + (x2 - x4) * (x1 - x5)
  K2 * (D + x4 * Dp) + 2 * (x4 * D) * a2

private noncomputable def rC3 (x1 x2 x3 x4 x5 x6 : ℝ) : ℝ :=
  let a3 := x1 + x2 - x6; let S := x1 + x2 + x3 + x4 + x5 + x6
  let Dp := (x5 - x3) * (x2 - x6) + x1 * (S - 2 * x1 - 3 * x4)
  let D := deltaX x1 x2 x3 x4 x5 x6
  let K3 := x2 * (2 * x2 + 3 * x5 - S) + (x3 - x4) * (x1 - x6)
  K3 * (D + x4 * Dp) + 2 * (x4 * D) * a3

private theorem coarseAbsC123_sound {i1 i2 i3 i4 i5 i6 : IQ} {x1 x2 x3 x4 x5 x6 : ℝ}
    (h1 : iqMem i1 x1) (h2 : iqMem i2 x2) (h3 : iqMem i3 x3)
    (h4 : iqMem i4 x4) (h5 : iqMem i5 x5) (h6 : iqMem i6 x6) :
    let ac := coarseAbsC123 i1 i2 i3 i4 i5 i6
    |rC1 x1 x2 x3 x4 x5 x6| ≤ (ac.1 : ℝ) / (pS32 : ℝ) ∧
    |rC2 x1 x2 x3 x4 x5 x6| ≤ (ac.2.1 : ℝ) / (pS32 : ℝ) ∧
    |rC3 x1 x2 x3 x4 x5 x6| ≤ (ac.2.2 : ℝ) / (pS32 : ℝ) := by
  have ha1 := iqSub_mem (iqAdd_mem h2 h3) h4
  have ha2 := iqSub_mem (iqAdd_mem h1 h3) h5
  have ha3 := iqSub_mem (iqAdd_mem h1 h2) h6
  have hS := iqAdd_mem (iqAdd_mem (iqAdd_mem h1 h2) h3) (iqAdd_mem (iqAdd_mem h4 h5) h6)
  have hDp := iqAdd_mem (iqMul_mem (iqSub_mem h5 h3) (iqSub_mem h2 h6))
    (iqMul_mem h1 (iqSub_mem (iqSub_mem hS (iqMulInt_mem 2 h1)) (iqMulInt_mem 3 h4)))
  have hx23 := iqMul_mem h2 h3; have ha1s := iqMul_mem ha1 ha1
  have hu := iqSub_mem (iqMulInt_mem 4 hx23) ha1s
  have hD := iqAdd_mem (iqSub_mem (iqSub_mem (iqSub_mem (iqMulInt_mem 4 (iqMul_mem h1 hx23))
    (iqMul_mem h1 ha1s)) (iqMul_mem h2 (iqMul_mem ha2 ha2))) (iqMul_mem h3 (iqMul_mem ha3 ha3)))
    (iqMul_mem (iqMul_mem ha1 ha2) ha3)
  have hK2 := iqAdd_mem (iqMul_mem h3 (iqSub_mem (iqAdd_mem (iqMulInt_mem 2 h3) (iqMulInt_mem 3 h6))
    hS))
    (iqMul_mem (iqSub_mem h2 h4) (iqSub_mem h1 h5))
  have hK3 := iqAdd_mem (iqMul_mem h2 (iqSub_mem (iqAdd_mem (iqMulInt_mem 2 h2) (iqMulInt_mem 3 h5))
    hS))
    (iqMul_mem (iqSub_mem h3 h4) (iqSub_mem h1 h6))
  have hDpx := iqAdd_mem hD (iqMul_mem h4 hDp); have hx4D := iqMul_mem h4 hD
  have hC1 := iqSub_mem (iqMul_mem hu hDpx) (iqMul_mem (iqMulInt_mem 4 hx4D) ha1)
  have hC2 := iqAdd_mem (iqMul_mem hK2 hDpx) (iqMul_mem (iqMulInt_mem 2 hx4D) ha2)
  have hC3 := iqAdd_mem (iqMul_mem hK3 hDpx) (iqMul_mem (iqMulInt_mem 2 hx4D) ha3)
  exact ⟨le_trans (le_of_eq (by congr 1; unfold rC1 deltaX; push_cast; ring)) (iqAbs_mem hC1),
         le_trans (le_of_eq (by congr 1; unfold rC2 deltaX; push_cast; ring)) (iqAbs_mem hC2),
         le_trans (le_of_eq (by congr 1; unfold rC3 deltaX; push_cast; ring)) (iqAbs_mem hC3)⟩

/-- General weighted `u/y4^2` derivative target with arbitrary vertex weights `(e1, e2, e3)`. -/
noncomputable def uy2CoreE (e1 e2 e3 cLin y1 y2 y3 y4 y5 y6 : ℝ) : ℝ :=
  let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3
  let x4 := y4 * y4; let x5 := y5 * y5; let x6 := y6 * y6
  let D := deltaY y1 y2 y3 y4 y5 y6
  let Dp := deltaX4 x1 x2 x3 x4 x5 x6
  let M := mPolyCore e1 e2 e3 y1 y2 y3 y4 y5 y6
  let Mp := mpPolyCore e1 e2 e3 y1 y2 y3 y4 y5 y6
  let base := M * (1 + x4 * (Dp * D⁻¹)) - (2 * x4) * Mp
  if cLin = 0 then base
  else base + (2 * cLin) * ((y2 * y3 * ((x4 * x4 - (x2 - x3) * (x2 - x3)) * y4⁻¹)) * Real.sqrt D)

/-- Slot-dispatched `uy2CoreE` target for `taum + aDih * dih1` along cyclic slot `slot`. -/
noncomputable def uy2TargetADih (slot : Fin 3) (aDih cLin : ℝ) (x : Fin 6 → ℝ) : ℝ :=
  match slot.val with
  | 0 => uy2CoreE (rho (x 0) + aDih) (rho (x 1)) (rho (x 2)) cLin (x 0) (x 1) (x 2) (x 3) (x 4) (x
    5)
  | 1 => uy2CoreE (rho (x 1)) (rho (x 2)) (rho (x 0) + aDih) cLin (x 1) (x 2) (x 0) (x 4) (x 5) (x
    3)
  | _ => uy2CoreE (rho (x 2)) (rho (x 0) + aDih) (rho (x 1)) cLin (x 2) (x 0) (x 1) (x 5) (x 3) (x
    4)

private theorem uy2CoreE_algebra (e1 e2 e3 cLin y1 y2 y3 y4 y5 y6 : ℝ)
    (hy4 : y4 ≠ 0) (hd : deltaY y1 y2 y3 y4 y5 y6 ≠ 0) :
    let x1 := y1 * y1; let x2 := y2 * y2; let x3 := y3 * y3
    let x4 := y4 * y4; let x5 := y5 * y5; let x6 := y6 * y6
    y4 * deltaY y1 y2 y3 y4 y5 y6 * uy2CoreE e1 e2 e3 cLin y1 y2 y3 y4 y5 y6 =
      2 * y2 * y3 *
        (y4 * (e1 * y1 * rC1 x1 x2 x3 x4 x5 x6 +
               e2 * y2 * rC2 x1 x2 x3 x4 x5 x6 +
               e3 * y3 * rC3 x1 x2 x3 x4 x5 x6) +
         cLin * (x4 * x4 - (x2 - x3) * (x2 - x3)) * deltaY y1 y2 y3 y4 y5 y6 *
           Real.sqrt (deltaY y1 y2 y3 y4 y5 y6)) := by
  dsimp only
  have hD_eq : deltaY y1 y2 y3 y4 y5 y6 = deltaX (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5)
    (y6 * y6) := rfl
  have hM : mPolyCore e1 e2 e3 y1 y2 y3 y4 y5 y6 *
        (deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) +
         (y4*y4) * deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)) -
      2 * (y4*y4) * deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) *
        mpPolyCore e1 e2 e3 y1 y2 y3 y4 y5 y6 =
      2 * y2 * y3 *
        (e1 * y1 * rC1 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) +
         e2 * y2 * rC2 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6) +
         e3 * y3 * rC3 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)) := by
    unfold mPolyCore mpPolyCore rC1 rC2 rC3 deltaX deltaX4; ring
  unfold uy2CoreE
  by_cases hc : cLin = 0
  · subst hc; simp only [↓reduceIte, zero_mul, add_zero, hD_eq] at hd ⊢
    set DX := deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)
    set DP := deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)
    set MM := mPolyCore e1 e2 e3 y1 y2 y3 y4 y5 y6; set MP := mpPolyCore e1 e2 e3 y1 y2 y3 y4 y5 y6
    calc y4 * DX * (MM * (1 + y4 * y4 * (DP * DX⁻¹)) - 2 * (y4 * y4) * MP)
        = y4 * (MM * (DX + y4 * y4 * DP) - 2 * (y4 * y4) * DX * MP) := by field_simp [hd]
      _ = _ := by rw [hM]; ring
  · simp only [hc, ↓reduceIte, hD_eq] at hd ⊢
    set DX := deltaX (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)
    set DP := deltaX4 (y1*y1) (y2*y2) (y3*y3) (y4*y4) (y5*y5) (y6*y6)
    set MM := mPolyCore e1 e2 e3 y1 y2 y3 y4 y5 y6; set MP := mpPolyCore e1 e2 e3 y1 y2 y3 y4 y5 y6
    calc y4 * DX * (MM * (1 + y4 * y4 * (DP * DX⁻¹)) - 2 * (y4 * y4) * MP +
          2 * cLin * (y2 * y3 * ((y4 * y4 * (y4 * y4) - (y2 * y2 - y3 * y3) * (y2 * y2 - y3 * y3)) *
            y4⁻¹) *
            Real.sqrt DX))
        = y4 * (MM * (DX + y4 * y4 * DP) - 2 * (y4 * y4) * DX * MP) +
          2 * y2 * y3 * (cLin * (y4 * y4 * (y4 * y4) - (y2 * y2 - y3 * y3) * (y2 * y2 - y3 * y3)) *
            DX * Real.sqrt DX) := by field_simp [hy4, hd]
      _ = _ := by rw [hM]; ring

private theorem deltaY_perm_eq (slot : Fin 3) (x : Fin 6 → ℝ) :
    deltaY (x (fCycPerm slot).1) (x (fCycPerm slot).2.1) (x (fCycPerm slot).2.2.1)
      (x (fCycPerm slot).2.2.2.1) (x (fCycPerm slot).2.2.2.2.1) (x (fCycPerm slot).2.2.2.2.2) =
      deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  fin_cases slot
  · simp [fCycPerm, deltaY, deltaX]
  · simp [fCycPerm, deltaY, deltaX]; ring
  · simp [fCycPerm, deltaY, deltaX]; ring

private theorem sqrt_le_amgm {D s0 : ℝ} (hD : 0 < D) (hs0 : 0 < s0) : Real.sqrt D ≤ (s0 + D / s0) /
  2 := by
  have hsq : 0 ≤ (Real.sqrt D - s0) ^ 2 := sq_nonneg _
  have hs : Real.sqrt D ^ 2 = D := Real.sq_sqrt (le_of_lt hD)
  have h2s : 2 * s0 * Real.sqrt D ≤ s0 * s0 + D := by nlinarith
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  have hmul := (le_div_iff₀ hs0).mpr (show (2 * Real.sqrt D - s0) * s0 ≤ D by linarith)
  linarith

private theorem pos_of_L4_and_amgm {L4 y4 Ptrue Qamgm Qtrue : ℝ}
    (hL4_pos : 0 < L4) (hL4_le_y4 : L4 ≤ y4) (hL4P_pos : 0 < L4 * Ptrue + Qamgm)
    (hQamgm_le_Qtrue : Qamgm ≤ Qtrue) (hQamgm_nonpos : Qamgm ≤ 0) :
    0 < y4 * Ptrue + Qtrue := by
  have hL4P_pos : 0 < L4 * Ptrue := by linarith
  have hPtrue_pos : 0 < Ptrue := (mul_pos_iff_of_pos_left hL4_pos).mp hL4P_pos
  have hle : L4 * Ptrue ≤ y4 * Ptrue := mul_le_mul_of_nonneg_right hL4_le_y4 (le_of_lt hPtrue_pos)
  linarith

/-- Factored helper to keep `checkUy2Core_sound` free of giant transparent `set` bindings during
unification. -/
private theorem htot_pos_of_chk_aux
    (useQuad : Bool) (cw1 cw2 cw3 cw4 cw5 cw6 : Nat × Nat)
    (X eps48 : Nat) (x1 x2 x3 x4 x5 x6 u1 u2 u3 u4 u5 u6 : ℝ)
    (hx1_eq : x1 = (cw1.1 : ℝ) / (pS48N : ℝ) + u1) (hx2_eq : x2 = (cw2.1 : ℝ) / (pS48N : ℝ) + u2)
    (hx3_eq : x3 = (cw3.1 : ℝ) / (pS48N : ℝ) + u3) (hx4_eq : x4 = (cw4.1 : ℝ) / (pS48N : ℝ) + u4)
    (hx5_eq : x5 = (cw5.1 : ℝ) / (pS48N : ℝ) + u5) (hx6_eq : x6 = (cw6.1 : ℝ) / (pS48N : ℝ) + u6)
    (hx1_hi : |x1| ≤ ((Nat.add cw1.1 cw1.2 : Nat) : ℝ) / (pS48N : ℝ))
    (hx2_hi : |x2| ≤ ((Nat.add cw2.1 cw2.2 : Nat) : ℝ) / (pS48N : ℝ))
    (hx3_hi : |x3| ≤ ((Nat.add cw3.1 cw3.2 : Nat) : ℝ) / (pS48N : ℝ))
    (hx4_hi : |x4| ≤ ((Nat.add cw4.1 cw4.2 : Nat) : ℝ) / (pS48N : ℝ))
    (hx5_hi : |x5| ≤ ((Nat.add cw5.1 cw5.2 : Nat) : ℝ) / (pS48N : ℝ))
    (hu1_w : |u1| ≤ (cw1.2 : ℝ) / (pS48N : ℝ)) (hu2_w : |u2| ≤ (cw2.2 : ℝ) / (pS48N : ℝ))
    (hu3_w : |u3| ≤ (cw3.2 : ℝ) / (pS48N : ℝ)) (hu4_w : |u4| ≤ (cw4.2 : ℝ) / (pS48N : ℝ))
    (hu5_w : |u5| ≤ (cw5.2 : ℝ) / (pS48N : ℝ)) (hu6_w : |u6| ≤ (cw6.2 : ℝ) / (pS48N : ℝ))
    (hx1X : |x1| ≤ X) (hx2X : |x2| ≤ X) (hx3X : |x3| ≤ X) (hx4X : |x4| ≤ X) (hx5X : |x5| ≤ X) (hx6X
      : |x6| ≤ X)
    (hu1X : |u1| ≤ X) (hu2X : |u2| ≤ X) (hu3X : |u3| ≤ X) (hu4X : |u4| ≤ X) (hu5X : |u5| ≤ X) (hu6X
      : |u6| ≤ X)
    (tot : S6) (maxDeg : Nat) (htot_deg : hasDegS6 maxDeg tot = true)
    (hbranch :
      (let baseErr := Nat.add eps48 (totalRoundErr X maxDeg)
       let tot1 := mapSh1_6 cw6.1 cw6.2 tot
       let testSh := fun (err w6Eff : Nat) (sh : S6) => if useQuad then checkQuadS6 err cw1.2 cw2.2
         cw3.2 cw4.2 cw5.2 w6Eff sh else checkBound0S6 err cw1.2 cw2.2 cw3.2 cw4.2 cw5.2 w6Eff sh
       (if Nat.blt 0 cw6.2 && Nat.blt (Nat.mul cw6.2 1024) pS48N then
          let (head6, tailErr) := splitHT6 (Nat.add cw1.1 cw1.2) (Nat.add cw2.1 cw2.2) (Nat.add
            cw3.1 cw3.2) (Nat.add cw4.1 cw4.2) (Nat.add cw5.1 cw5.2) cw6.2 tot1 pS48N
          let shFast := shift5Only cw1.1 cw2.1 cw3.1 cw4.1 cw5.1 cw5.2 head6
          if testSh (Nat.add baseErr tailErr) 0 shFast then true else testSh baseErr cw6.2
            (shift5Only cw1.1 cw2.1 cw3.1 cw4.1 cw5.1 cw5.2 tot1)
        else testSh baseErr cw6.2 (shift5Only cw1.1 cw2.1 cw3.1 cw4.1 cw5.1 cw5.2 tot1)) = true)) :
    ((eps48 : ℝ) + (((1 + X) * degErr6 X 6 : Nat) : ℝ)) / (pS48N : ℝ) < evalS6 x1 x2 x3 x4 x5 x6 tot
      := by
  have htest_sound : ∀ (err w6Eff : Nat) (sh : S6) (u6Eff : ℝ), |u6Eff| ≤ (w6Eff : ℝ) / (pS48N : ℝ)
    →
      (if useQuad then checkQuadS6 err cw1.2 cw2.2 cw3.2 cw4.2 cw5.2 w6Eff sh else checkBound0S6 err
        cw1.2 cw2.2 cw3.2 cw4.2 cw5.2 w6Eff sh) = true →
      (err : ℝ) / (pS48N : ℝ) < evalS6 u1 u2 u3 u4 u5 u6Eff sh := fun err w6Eff sh u6Eff hu6Eff hts
        => by
    cases useQuad with
    | false => simp only [Bool.false_eq_true, ↓reduceIte] at hts; exact checkBound0S6_sound hts
      hu1_w hu2_w hu3_w hu4_w hu5_w hu6Eff
    | true => simp only [↓reduceIte] at hts; exact checkQuadS6_sound hts hu1_w hu2_w hu3_w hu4_w
      hu5_w hu6Eff
  have htot1_deg := hasDegS6_mapSh1_6 cw6.1 cw6.2 maxDeg tot htot_deg
  have hax5 := evalS6_mapSh1_6_err cw6.1 cw6.2 X maxDeg hx1X hx2X hx3X hx4X hx5X hu6_w hu6X (by rwa
    [← hx6_eq]) tot htot_deg
  rw [← hx6_eq] at hax5
  have hfull_case : (if useQuad then checkQuadS6 (Nat.add eps48 (totalRoundErr X maxDeg)) cw1.2
    cw2.2 cw3.2 cw4.2 cw5.2 cw6.2 (shift5Only cw1.1 cw2.1 cw3.1 cw4.1 cw5.1 cw5.2 (mapSh1_6 cw6.1
    cw6.2 tot))
      else checkBound0S6 (Nat.add eps48 (totalRoundErr X maxDeg)) cw1.2 cw2.2 cw3.2 cw4.2 cw5.2
        cw6.2 (shift5Only cw1.1 cw2.1 cw3.1 cw4.1 cw5.1 cw5.2 (mapSh1_6 cw6.1 cw6.2 tot))) = true →
      ((eps48 : ℝ) + (((1 + X) * degErr6 X 6 : Nat) : ℝ)) / (pS48N : ℝ) < evalS6 x1 x2 x3 x4 x5 x6
        tot := by
    intro hfc
    have hgt := htest_sound _ cw6.2 _ u6 hu6_w hfc
    have hsh5 := evalS6_shift5Only_err cw1.1 cw2.1 cw3.1 cw4.1 cw5.1 cw5.2 X maxDeg
      hu1X (by rwa [← hx1_eq]) hu2X (by rwa [← hx2_eq]) hu3X (by rwa [← hx3_eq])
      hu4X (by rwa [← hx4_eq]) hu5_w hu5X (by rwa [← hx5_eq]) hu6X (mapSh1_6 cw6.1 cw6.2 tot)
        htot1_deg
    rw [← hx1_eq, ← hx2_eq, ← hx3_eq, ← hx4_eq, ← hx5_eq] at hsh5
    have hsum_eq := sh5_add_ax5_eq X maxDeg
    have htot_r : ((Nat.add eps48 (totalRoundErr X maxDeg) : Nat) : ℝ) / (pS48N : ℝ) =
        ((eps48 : ℝ) + (((1 + X) * degErr6 X 6 : Nat) : ℝ)) / (pS48N : ℝ) +
        (sh5Err6 X maxDeg : ℝ) / (pS48N : ℝ) + (ax5Err6 X maxDeg : ℝ) / (pS48N : ℝ) := by
      unfold totalRoundErr; simp only [nat_add_eq]; rw [← hsum_eq]; push_cast; ring
    rw [htot_r] at hgt
    linarith only [hgt, (abs_le.mp hsh5).2, (abs_le.mp hax5).2]
  dsimp only at hbranch
  by_cases htiny : (Nat.blt 0 cw6.2 && Nat.blt (Nat.mul cw6.2 1024) pS48N) = true
  · simp only [htiny, ↓reduceIte] at hbranch
    set ht := splitHT6 (Nat.add cw1.1 cw1.2) (Nat.add cw2.1 cw2.2) (Nat.add cw3.1 cw3.2) (Nat.add
      cw4.1 cw4.2) (Nat.add cw5.1 cw5.2) cw6.2 (mapSh1_6 cw6.1 cw6.2 tot) pS48N
    by_cases hfast : (if useQuad then checkQuadS6 (Nat.add (Nat.add eps48 (totalRoundErr X maxDeg))
      ht.2) cw1.2 cw2.2 cw3.2 cw4.2 cw5.2 0 (shift5Only cw1.1 cw2.1 cw3.1 cw4.1 cw5.1 cw5.2 ht.1)
        else checkBound0S6 (Nat.add (Nat.add eps48 (totalRoundErr X maxDeg)) ht.2) cw1.2 cw2.2 cw3.2
          cw4.2 cw5.2 0 (shift5Only cw1.1 cw2.1 cw3.1 cw4.1 cw5.1 cw5.2 ht.1)) = true
    · have hgt := htest_sound (Nat.add (Nat.add eps48 (totalRoundErr X maxDeg)) ht.2) 0
        (shift5Only cw1.1 cw2.1 cw3.1 cw4.1 cw5.1 cw5.2 ht.1) 0 (by simp) hfast
      have hhead_deg := hasDegS6_splitHT6 (Nat.add cw1.1 cw1.2) (Nat.add cw2.1 cw2.2) (Nat.add cw3.1
        cw3.2) (Nat.add cw4.1 cw4.2) (Nat.add cw5.1 cw5.2) cw6.2 (mapSh1_6 cw6.1 cw6.2 tot) pS48N
        maxDeg htot1_deg
      have h0X : |(0 : ℝ)| ≤ (X : ℝ) := by simp
      have hsh5 := evalS6_shift5Only_err cw1.1 cw2.1 cw3.1 cw4.1 cw5.1 cw5.2 X maxDeg
        hu1X (by rwa [← hx1_eq]) hu2X (by rwa [← hx2_eq]) hu3X (by rwa [← hx3_eq])
        hu4X (by rwa [← hx4_eq]) hu5_w hu5X (by rwa [← hx5_eq]) h0X ht.1 hhead_deg
      rw [← hx1_eq, ← hx2_eq, ← hx3_eq, ← hx4_eq, ← hx5_eq] at hsh5
      have hht := evalS6_splitHT6_bound (Nat.add cw1.1 cw1.2) (Nat.add cw2.1 cw2.2) (Nat.add cw3.1
        cw3.2) (Nat.add cw4.1 cw4.2) (Nat.add cw5.1 cw5.2) cw6.2
        hx1_hi hx2_hi hx3_hi hx4_hi hx5_hi hu6_w (mapSh1_6 cw6.1 cw6.2 tot)
      have hsum_eq := sh5_add_ax5_eq X maxDeg
      have htot_r : ((Nat.add (Nat.add eps48 (totalRoundErr X maxDeg)) ht.2 : Nat) : ℝ) / (pS48N :
        ℝ) =
          ((eps48 : ℝ) + (((1 + X) * degErr6 X 6 : Nat) : ℝ)) / (pS48N : ℝ) +
          (sh5Err6 X maxDeg : ℝ) / (pS48N : ℝ) + (ax5Err6 X maxDeg : ℝ) / (pS48N : ℝ) + (ht.2 : ℝ) /
            (pS48N : ℝ) := by
        unfold totalRoundErr; simp only [nat_add_eq]; rw [← hsum_eq]; push_cast; ring
      rw [htot_r] at hgt
      linarith only [hgt, (abs_le.mp hsh5).2, (abs_le.mp hht).1, (abs_le.mp hax5).2]
    · simp only [ht, hfast] at hbranch
      exact hfull_case hbranch
  · simp only [htiny, Bool.false_eq_true, ↓reduceIte] at hbranch
    exact hfull_case hbranch

private theorem checkUy2Core_finish
    {cLin s0 : QR} {useQuad : Bool} {a2 b2 a3 b3 a4 : QR}
    {cw1 cw2 cw3 cw4 cw5 cw6 : Nat × Nat} {X eps48 : Nat}
    {x1 x2 x3 x4 x5 x6 u1 u2 u3 u4 u5 u6 L4 y2 y3 y4 Ptrue Pmid D : ℝ}
    {p : S6} {eps32 : Int}
    (hc_r : (qrToQ cLin : ℝ) ≤ 0) (hs0_r : 0 < (qrToQ s0 : ℝ)) (hs0_pos : 0 < s0.n)
    (hy4_pos : 0 < y4) (hL4_pos : 0 < L4) (hL4_le_y4 : L4 ≤ y4) (hD_pos : 0 < D)
    (hD_eq : D = deltaX x1 x2 x3 x4 x5 x6) (hx4_eq_y : x4 = y4 * y4)
    (hdsqOr0 : (decide (cLin.n == 0) || diffSqNonnegB a2 b2 a3 b3 a4) = true)
    (ha2_pos : 0 < (qrToQ a2 : ℝ)) (ha3_pos : 0 < (qrToQ a3 : ℝ)) (ha4_pos : 0 < (qrToQ a4 : ℝ))
    (hy2l : (qrToQ a2 : ℝ) ≤ y2) (hy2h : y2 ≤ (qrToQ b2 : ℝ))
    (hy3l : (qrToQ a3 : ℝ) ≤ y3) (hy3h : y3 ≤ (qrToQ b3 : ℝ))
    (hy4l : (qrToQ a4 : ℝ) ≤ y4) (hx2_eq_y : x2 = y2 * y2) (hx3_eq_y : x3 = y3 * y3)
    (heps48 : eps48 = Nat.mul eps32.toNat pSh16N)
    (hp_deg : hasDegS6 7 p = true)
    (hp_err : |evalS6 x1 x2 x3 x4 x5 x6 p - L4 * Pmid| ≤ (((1 + X) * degErr6 X 6 : Nat) : ℝ) /
      (pS48N : ℝ))
    (hLPdiff : |L4 * (Ptrue - Pmid)| ≤ (eps48 : ℝ) / (pS48N : ℝ))
    (hx1_eq : x1 = (cw1.1 : ℝ) / (pS48N : ℝ) + u1) (hx2_eq : x2 = (cw2.1 : ℝ) / (pS48N : ℝ) + u2)
    (hx3_eq : x3 = (cw3.1 : ℝ) / (pS48N : ℝ) + u3) (hx4_eq : x4 = (cw4.1 : ℝ) / (pS48N : ℝ) + u4)
    (hx5_eq : x5 = (cw5.1 : ℝ) / (pS48N : ℝ) + u5) (hx6_eq : x6 = (cw6.1 : ℝ) / (pS48N : ℝ) + u6)
    (hx1_hi : |x1| ≤ ((Nat.add cw1.1 cw1.2 : Nat) : ℝ) / (pS48N : ℝ))
    (hx2_hi : |x2| ≤ ((Nat.add cw2.1 cw2.2 : Nat) : ℝ) / (pS48N : ℝ))
    (hx3_hi : |x3| ≤ ((Nat.add cw3.1 cw3.2 : Nat) : ℝ) / (pS48N : ℝ))
    (hx4_hi : |x4| ≤ ((Nat.add cw4.1 cw4.2 : Nat) : ℝ) / (pS48N : ℝ))
    (hx5_hi : |x5| ≤ ((Nat.add cw5.1 cw5.2 : Nat) : ℝ) / (pS48N : ℝ))
    (hu1_w : |u1| ≤ (cw1.2 : ℝ) / (pS48N : ℝ)) (hu2_w : |u2| ≤ (cw2.2 : ℝ) / (pS48N : ℝ))
    (hu3_w : |u3| ≤ (cw3.2 : ℝ) / (pS48N : ℝ)) (hu4_w : |u4| ≤ (cw4.2 : ℝ) / (pS48N : ℝ))
    (hu5_w : |u5| ≤ (cw5.2 : ℝ) / (pS48N : ℝ)) (hu6_w : |u6| ≤ (cw6.2 : ℝ) / (pS48N : ℝ))
    (hx1X : |x1| ≤ X) (hx2X : |x2| ≤ X) (hx3X : |x3| ≤ X) (hx4X : |x4| ≤ X) (hx5X : |x5| ≤ X) (hx6X
      : |x6| ≤ X)
    (hu1X : |u1| ≤ X) (hu2X : |u2| ≤ X) (hu3X : |u3| ≤ X) (hu4X : |u4| ≤ X) (hu5X : |u5| ≤ X) (hu6X
      : |u6| ≤ X)
    (hbranch :
      let q0s := snOfInt (iFlDiv (cLin.n * s0.n * pS48I) (2 * qrDen cLin * qrDen s0))
      let q1s := snOfInt (iFlDiv (cLin.n * qrDen s0 * pS48I) (2 * qrDen cLin * s0.n))
      let tot0 := if (cLin.n == 0) = true then p else addS6 p (addS6 (scZS6 q0s zQ0) (scZS6 q1s
        zQ1))
      let maxDeg0 := if (cLin.n == 0) = true then 7 else 8
      (let baseErr := Nat.add eps48 (totalRoundErr X maxDeg0)
       let tot1 := mapSh1_6 cw6.1 cw6.2 tot0
       let testSh := fun (err w6Eff : Nat) (sh : S6) => if useQuad then checkQuadS6 err cw1.2 cw2.2
         cw3.2 cw4.2 cw5.2 w6Eff sh else checkBound0S6 err cw1.2 cw2.2 cw3.2 cw4.2 cw5.2 w6Eff sh
       (if Nat.blt 0 cw6.2 && Nat.blt (Nat.mul cw6.2 1024) pS48N then
          let (head6, tailErr) := splitHT6 (Nat.add cw1.1 cw1.2) (Nat.add cw2.1 cw2.2) (Nat.add
            cw3.1 cw3.2) (Nat.add cw4.1 cw4.2) (Nat.add cw5.1 cw5.2) cw6.2 tot1 pS48N
          let shFast := shift5Only cw1.1 cw2.1 cw3.1 cw4.1 cw5.1 cw5.2 head6
          if testSh (Nat.add baseErr tailErr) 0 shFast then true else testSh baseErr cw6.2
            (shift5Only cw1.1 cw2.1 cw3.1 cw4.1 cw5.1 cw5.2 tot1)
        else testSh baseErr cw6.2 (shift5Only cw1.1 cw2.1 cw3.1 cw4.1 cw5.1 cw5.2 tot1)) = true)) :
    0 < y4 * Ptrue + (qrToQ cLin : ℝ) * (x4 * x4 - (x2 - x3) * (x2 - x3)) * D * Real.sqrt D := by
  dsimp only at hbranch
  subst heps48 hx2_eq_y hx3_eq_y hx4_eq_y hD_eq
  set q0s := snOfInt (iFlDiv (cLin.n * s0.n * pS48I) (2 * qrDen cLin * qrDen s0))
  set q1s := snOfInt (iFlDiv (cLin.n * qrDen s0 * pS48I) (2 * qrDen cLin * s0.n))
  set tot0 := if (cLin.n == 0) = true then p else addS6 p (addS6 (scZS6 q0s zQ0) (scZS6 q1s zQ1))
  set maxDeg0 := if (cLin.n == 0) = true then 7 else 8
  have htot0_deg : hasDegS6 maxDeg0 tot0 = true := by
    dsimp only [tot0, maxDeg0]
    by_cases hc0 : (cLin.n == 0) = true
    · simp only [hc0, ↓reduceIte]; exact hp_deg
    · simp only [hc0, Bool.false_eq_true, ↓reduceIte]
      exact hasDegS6_add 8 p _ (hasDegS6_mono 7 8 p (by omega) hp_deg)
        (hasDegS6_add 8 _ _ (hasDegS6_mono 5 8 _ (by omega) (hasDegS6_scZS q0s 5 zQ0 zQ0_deg))
          (hasDegS6_scZS q1s 8 zQ1 zQ1_deg))
  have hgt0 : (((Nat.mul eps32.toNat pSh16N : Nat) : ℝ) + (((1 + X) * degErr6 X 6 : Nat) : ℝ)) /
    (pS48N : ℝ) <
      evalS6 x1 (y2 * y2) (y3 * y3) (y4 * y4) x5 x6 tot0 :=
    htot_pos_of_chk_aux useQuad cw1 cw2 cw3 cw4 cw5 cw6 X (Nat.mul eps32.toNat pSh16N)
      x1 (y2 * y2) (y3 * y3) (y4 * y4) x5 x6 u1 u2 u3 u4 u5 u6
      hx1_eq hx2_eq hx3_eq hx4_eq hx5_eq hx6_eq hx1_hi hx2_hi hx3_hi hx4_hi hx5_hi
      hu1_w hu2_w hu3_w hu4_w hu5_w hu6_w hx1X hx2X hx3X hx4X hx5X hx6X
      hu1X hu2X hu3X hu4X hu5X hu6X tot0 maxDeg0 htot0_deg hbranch
  by_cases hc0 : (cLin.n == 0) = true
  · have hgt : (((Nat.mul eps32.toNat pSh16N : Nat) : ℝ) + (((1 + X) * degErr6 X 6 : Nat) : ℝ)) /
    (pS48N : ℝ) <
        evalS6 x1 (y2 * y2) (y3 * y3) (y4 * y4) x5 x6 p := by simpa only [tot0, hc0, ↓reduceIte]
          using hgt0
    have hcr0 : (qrToQ cLin : ℝ) = 0 := by rw [qrToQ_eq_div, beq_iff_eq.mp hc0]; simp
    rw [add_div] at hgt
    have h_lpd : L4 * (Ptrue - Pmid) = L4 * Ptrue - L4 * Pmid := by ring
    have hL4P_pos : 0 < L4 * Ptrue := by linarith only [hgt, h_lpd, (abs_le.mp hp_err).2, (abs_le.mp
      hLPdiff).1]
    have hPtrue_pos : 0 < Ptrue := (mul_pos_iff_of_pos_left hL4_pos).mp hL4P_pos
    rw [hcr0]; simp only [zero_mul, add_zero]; exact mul_pos hy4_pos hPtrue_pos
  · have hgt : (((Nat.mul eps32.toNat pSh16N : Nat) : ℝ) + (((1 + X) * degErr6 X 6 : Nat) : ℝ)) /
    (pS48N : ℝ) <
        evalS6 x1 (y2 * y2) (y3 * y3) (y4 * y4) x5 x6 (addS6 p (addS6 (scZS6 q0s zQ0) (scZS6 q1s
          zQ1))) := by
      simpa only [tot0, hc0, Bool.false_eq_true, ↓reduceIte] using hgt0
    have hdsq : diffSqNonnegB a2 b2 a3 b3 a4 = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hdsqOr0
      exact hdsqOr0.resolve_left hc0
    have hdiff_nn := diffSqNonnegB_sound hdsq hy2l hy2h hy3l hy3h hy4l ha2_pos ha3_pos ha4_pos
    have hq0_le : snVal q0s ≤ (qrToQ cLin : ℝ) * (qrToQ s0 : ℝ) / 2 := by
      rw [snVal_ofInt, div_le_iff₀ pS48_pos]
      have hfl := iFlDiv_le (cLin.n * s0.n * pS48I) (2 * qrDen cLin * qrDen s0) (by have :=
        qrDen_pos cLin; have := qrDen_pos s0; positivity)
      push_cast at hfl; rw [pS48I_eq] at hfl; rw [qrToQ_eq_div, qrToQ_eq_div]
      exact le_trans hfl (le_of_eq (by ring))
    have hq1_le : snVal q1s ≤ (qrToQ cLin : ℝ) / (2 * (qrToQ s0 : ℝ)) := by
      rw [snVal_ofInt, div_le_iff₀ pS48_pos]
      have hfl := iFlDiv_le (cLin.n * qrDen s0 * pS48I) (2 * qrDen cLin * s0.n) (by have :=
        qrDen_pos cLin; positivity)
      push_cast at hfl; rw [pS48I_eq] at hfl; rw [qrToQ_eq_div, qrToQ_eq_div]
      have hds_ne : (qrDen s0 : ℝ) ≠ 0 := ne_of_gt (Int.cast_pos.mpr (qrDen_pos s0))
      have hs0n_ne : (s0.n : ℝ) ≠ 0 := ne_of_gt (Int.cast_pos.mpr hs0_pos)
      exact le_trans hfl (le_of_eq (by field_simp [hds_ne, hs0n_ne]))
    set Dv := deltaX x1 (y2 * y2) (y3 * y3) (y4 * y4) x5 x6
    have hQ0_nn : 0 ≤ (y4 * y4 * (y4 * y4) - (y2 * y2 - y3 * y3) * (y2 * y2 - y3 * y3)) * Dv :=
      mul_nonneg hdiff_nn (le_of_lt hD_pos)
    have hQ1_nn : 0 ≤ (y4 * y4 * (y4 * y4) - (y2 * y2 - y3 * y3) * (y2 * y2 - y3 * y3)) * Dv * Dv :=
      mul_nonneg hQ0_nn (le_of_lt hD_pos)
    set Qamgm : ℝ := ((qrToQ cLin : ℝ) * (qrToQ s0 : ℝ) / 2) * ((y4 * y4 * (y4 * y4) - (y2 * y2 - y3
      * y3) * (y2 * y2 - y3 * y3)) * Dv) +
                     ((qrToQ cLin : ℝ) / (2 * (qrToQ s0 : ℝ))) * ((y4 * y4 * (y4 * y4) - (y2 * y2 -
                       y3 * y3) * (y2 * y2 - y3 * y3)) * Dv * Dv)
    have htot_ev : evalS6 x1 (y2 * y2) (y3 * y3) (y4 * y4) x5 x6 (addS6 p (addS6 (scZS6 q0s zQ0)
      (scZS6 q1s zQ1))) ≤
        evalS6 x1 (y2 * y2) (y3 * y3) (y4 * y4) x5 x6 p + Qamgm := by
      simp only [evalS6_add, evalS6_scZS, evalZ6_zQ0, evalZ6_zQ1]
      have hD_exp : 4 * (x1 * (y2 * y2 * (y3 * y3))) - x1 * ((y2 * y2 + y3 * y3 - y4 * y4) * (y2 *
        y2 + y3 * y3 - y4 * y4)) -
          y2 * y2 * ((x1 + y3 * y3 - x5) * (x1 + y3 * y3 - x5)) - y3 * y3 * ((x1 + y2 * y2 - x6) *
            (x1 + y2 * y2 - x6)) +
          (y2 * y2 + y3 * y3 - y4 * y4) * (x1 + y3 * y3 - x5) * (x1 + y2 * y2 - x6) = Dv := by dsimp
            [Dv]; unfold deltaX; ring
      rw [hD_exp]
      have h1 := mul_le_mul_of_nonneg_right hq0_le hQ0_nn
      have h2 := mul_le_mul_of_nonneg_right hq1_le hQ1_nn
      dsimp [Qamgm]; linarith only [h1, h2]
    rw [add_div] at hgt
    have h_lpd : L4 * (Ptrue - Pmid) = L4 * Ptrue - L4 * Pmid := by ring
    have hL4P_pos : 0 < L4 * Ptrue + Qamgm := by linarith only [hgt, h_lpd, (abs_le.mp hp_err).2,
      (abs_le.mp hLPdiff).1, htot_ev]
    have hamgm : Real.sqrt Dv ≤ ((qrToQ s0 : ℝ) + Dv / (qrToQ s0 : ℝ)) / 2 := sqrt_le_amgm hD_pos
      hs0_r
    have hQfac : Qamgm = (qrToQ cLin : ℝ) * (y4 * y4 * (y4 * y4) - (y2 * y2 - y3 * y3) * (y2 * y2 -
      y3 * y3)) * Dv * (((qrToQ s0 : ℝ) + Dv / (qrToQ s0 : ℝ)) / 2) := by
      dsimp only [Qamgm]; field_simp [ne_of_gt hs0_r]
    have hcoef : (qrToQ cLin : ℝ) * (y4 * y4 * (y4 * y4) - (y2 * y2 - y3 * y3) * (y2 * y2 - y3 *
      y3)) * Dv ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc_r hdiff_nn) (le_of_lt
        hD_pos)
    have hQamgm_le_Qtrue : Qamgm ≤ (qrToQ cLin : ℝ) * (y4 * y4 * (y4 * y4) - (y2 * y2 - y3 * y3) *
      (y2 * y2 - y3 * y3)) * Dv * Real.sqrt Dv := by
      rw [hQfac]; exact mul_le_mul_of_nonpos_left hamgm hcoef
    have hQamgm_nonpos : Qamgm ≤ 0 := by
      rw [hQfac]; exact mul_nonpos_of_nonpos_of_nonneg hcoef (div_nonneg (add_nonneg (le_of_lt
        hs0_r) (div_nonneg (le_of_lt hD_pos) (le_of_lt hs0_r))) (by norm_num))
    exact pos_of_L4_and_amgm hL4_pos hL4_le_y4 hL4P_pos hQamgm_le_Qtrue hQamgm_nonpos

/-- Unified leaf soundness for `checkUy2Core`, backing both `checkUy2Leaf_sound` and
`checkUy2LeafADih_sound`. -/
private theorem checkUy2Core_sound
    {add1 add2 add3 cLin s0 : QR} {useQuad : Bool}
    {a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : QR}
    (hc_le0 : cLin.n ≤ 0) (hs0_pos : 0 < s0.n)
    (h1p : qrPosIccB a1 b1 = true) (h2p : qrPosIccB a2 b2 = true) (h3p : qrPosIccB a3 b3 = true)
    (h4p : qrPosIccB a4 b4 = true) (h5p : qrPosIccB a5 b5 = true) (h6p : qrPosIccB a6 b6 = true)
    (hdsqOr0 : (decide (cLin.n == 0) || diffSqNonnegB a2 b2 a3 b3 a4) = true)
    (hchk : checkUy2Core add1 add2 add3 cLin s0 useQuad a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 = true)
    {y1 y2 y3 y4 y5 y6 : ℝ}
    (hy1 : (qrToQ a1 : ℝ) ≤ y1 ∧ y1 ≤ (qrToQ b1 : ℝ))
    (hy2 : (qrToQ a2 : ℝ) ≤ y2 ∧ y2 ≤ (qrToQ b2 : ℝ))
    (hy3 : (qrToQ a3 : ℝ) ≤ y3 ∧ y3 ≤ (qrToQ b3 : ℝ))
    (hy4 : (qrToQ a4 : ℝ) ≤ y4 ∧ y4 ≤ (qrToQ b4 : ℝ))
    (hy5 : (qrToQ a5 : ℝ) ≤ y5 ∧ y5 ≤ (qrToQ b5 : ℝ))
    (hy6 : (qrToQ a6 : ℝ) ≤ y6 ∧ y6 ≤ (qrToQ b6 : ℝ))
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6) :
    0 < uy2CoreE (rho y1 + (qrToQ add1 : ℝ)) (rho y2 + (qrToQ add2 : ℝ)) (rho y3 + (qrToQ add3 : ℝ))
          (qrToQ cLin : ℝ) y1 y2 y3 y4 y5 y6 := by
  obtain ⟨_, ha1_pos, _⟩ := qrPosIccB_sound h1p
  obtain ⟨_, ha2_pos, _⟩ := qrPosIccB_sound h2p
  obtain ⟨_, ha3_pos, _⟩ := qrPosIccB_sound h3p
  obtain ⟨_, ha4_pos, _⟩ := qrPosIccB_sound h4p
  have hy2_pos : 0 < y2 := lt_of_lt_of_le ha2_pos hy2.1
  have hy3_pos : 0 < y3 := lt_of_lt_of_le ha3_pos hy3.1
  have hy4_pos : 0 < y4 := lt_of_lt_of_le ha4_pos hy4.1
  have hc_r : (qrToQ cLin : ℝ) ≤ 0 := by
    rw [qrToQ_eq_div]; exact div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hc_le0) (le_of_lt
      (Int.cast_pos.mpr (qrDen_pos cLin)))
  have hs0_r : 0 < (qrToQ s0 : ℝ) := by
    rw [qrToQ_eq_div]; exact div_pos (Int.cast_pos.mpr hs0_pos) (Int.cast_pos.mpr (qrDen_pos s0))
  unfold checkUy2Core at hchk
  dsimp only at hchk
  set l4 := boxL4_48 a4 b4
  have hl4_posB : (Nat.blt 0 l4.1 || Nat.blt 0 l4.2) = true := by
    by_contra hf; simp only [Bool.not_eq_true] at hf; simp only [hf, Bool.not_false, ↓reduceIte,
      Bool.false_eq_true] at hchk
  simp only [hl4_posB, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  set x1 := y1 * y1; set x2 := y2 * y2; set x3 := y3 * y3
  set x4 := y4 * y4; set x5 := y5 * y5; set x6 := y6 * y6
  set D : ℝ := deltaX x1 x2 x3 x4 x5 x6
  set L4 : ℝ := (l4.1 : ℝ) / (pS48N : ℝ) + ((l4.2 : ℝ) / (pS48N : ℝ)) * x4
  obtain ⟨hL4_pos, hL4_le_y4⟩ := boxL4_48_sound h4p hl4_posB y4 hy4.1 hy4.2
  set ey1 := boxEYAdd add1 a1 b1; set ey2 := boxEYAdd add2 a2 b2; set ey3 := boxEYAdd add3 a3 b3
  set m1A := snOfInt (iqMid ey1.1 * pSh16I); set m1B := snOfInt (iqMid ey1.2 * pSh16I)
  set m2A := snOfInt (iqMid ey2.1 * pSh16I); set m2B := snOfInt (iqMid ey2.2 * pSh16I)
  set m3A := snOfInt (iqMid ey3.1 * pSh16I); set m3B := snOfInt (iqMid ey3.2 * pSh16I)
  have hm_eq : ∀ k : Int, snVal (snOfInt (k * pSh16I)) = (k : ℝ) / (pS32 : ℝ) := fun k => by
    rw [snVal_ofInt, pS48_eq_mul]; push_cast
    have h16 : (pSh16I : ℝ) ≠ 0 := by norm_num [pSh16I]
    field_simp [h16]
  set pin := addS6 (addS6 (mulLinZS0 m1A m1B zC1) (mulLinZS1 m2A m2B zC2)) (mulLinZS2 m3A m3B zC3)
  set p := mulLinS3 l4.1 l4.2 pin
  have hpin_deg : hasDegS6 6 pin = true :=
    hasDegS6_add 6 _ _ (hasDegS6_add 6 _ _ (hasDegS6_mulLinZS0 m1A m1B 5 zC1 zC1_deg)
      (hasDegS6_mulLinZS1 m2A m2B 5 zC2 zC2_deg))
      (hasDegS6_mulLinZS2 m3A m3B 5 zC3 zC3_deg)
  have hp_deg : hasDegS6 7 p = true := hasDegS6_mulLinS3 l4.1 l4.2 6 pin hpin_deg
  set Pmid : ℝ := ((iqMid ey1.1 : ℝ) / (pS32 : ℝ) + (iqMid ey1.2 : ℝ) / (pS32 : ℝ) * x1) * rC1 x1 x2
    x3 x4 x5 x6 +
                  ((iqMid ey2.1 : ℝ) / (pS32 : ℝ) + (iqMid ey2.2 : ℝ) / (pS32 : ℝ) * x2) * rC2 x1 x2
                    x3 x4 x5 x6 +
                  ((iqMid ey3.1 : ℝ) / (pS32 : ℝ) + (iqMid ey3.2 : ℝ) / (pS32 : ℝ) * x3) * rC3 x1 x2
                    x3 x4 x5 x6
  have hpin_ev : evalS6 x1 x2 x3 x4 x5 x6 pin = Pmid := by
    simp only [pin, evalS6_add, evalS6_mulLinZS0, evalS6_mulLinZS1, evalS6_mulLinZS2,
      evalZ6_zC1, evalZ6_zC2, evalZ6_zC3, m1A, m1B, m2A, m2B, m3A, m3B, hm_eq]
    dsimp only [Pmid, rC1, rC2, rC3, deltaX]; ring
  -- Box coordinates & bounds
  set cw1 := boxCW48 a1 b1; set cw2 := boxCW48 a2 b2; set cw3 := boxCW48 a3 b3
  set cw4 := boxCW48 a4 b4; set cw5 := boxCW48 a5 b5; set cw6 := boxCW48 a6 b6
  obtain ⟨hx1_eq, hu1_w, hx1_hi, hxb1⟩ := boxCW48_sound h1p hy1.1 hy1.2
  obtain ⟨hx2_eq, hu2_w, hx2_hi, hxb2⟩ := boxCW48_sound h2p hy2.1 hy2.2
  obtain ⟨hx3_eq, hu3_w, hx3_hi, hxb3⟩ := boxCW48_sound h3p hy3.1 hy3.2
  obtain ⟨hx4_eq, hu4_w, hx4_hi, hxb4⟩ := boxCW48_sound h4p hy4.1 hy4.2
  obtain ⟨hx5_eq, hu5_w, hx5_hi, hxb5⟩ := boxCW48_sound h5p hy5.1 hy5.2
  obtain ⟨hx6_eq, hu6_w, hx6_hi, hxb6⟩ := boxCW48_sound h6p hy6.1 hy6.2
  set u1 := x1 - (cw1.1 : ℝ) / (pS48N : ℝ); set u2 := x2 - (cw2.1 : ℝ) / (pS48N : ℝ)
  set u3 := x3 - (cw3.1 : ℝ) / (pS48N : ℝ); set u4 := x4 - (cw4.1 : ℝ) / (pS48N : ℝ)
  set u5 := x5 - (cw5.1 : ℝ) / (pS48N : ℝ); set u6 := x6 - (cw6.1 : ℝ) / (pS48N : ℝ)
  set X := max 1 (max (xBound48 cw1.1 cw1.2) (max (xBound48 cw2.1 cw2.2) (max (xBound48 cw3.1 cw3.2)
             (max (xBound48 cw4.1 cw4.2) (max (xBound48 cw5.1 cw5.2) (xBound48 cw6.1 cw6.2))))))
  have hX1 : (xBound48 cw1.1 cw1.2 : ℝ) ≤ X := by exact_mod_cast le_trans (le_max_left _ _)
    (le_max_right 1 _)
  have hX2 : (xBound48 cw2.1 cw2.2 : ℝ) ≤ X := by exact_mod_cast le_trans (le_trans (le_max_left _
    _) (le_max_right _ _)) (le_max_right 1 _)
  have hX3 : (xBound48 cw3.1 cw3.2 : ℝ) ≤ X := by exact_mod_cast le_trans (le_trans (le_trans
    (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right 1 _)
  have hX4 : (xBound48 cw4.1 cw4.2 : ℝ) ≤ X := by exact_mod_cast le_trans (le_trans (le_trans
    (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _))
    (le_max_right 1 _)
  have hX5 : (xBound48 cw5.1 cw5.2 : ℝ) ≤ X := by exact_mod_cast le_trans (le_trans (le_trans
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _
    _)) (le_max_right _ _)) (le_max_right 1 _)
  have hX6 : (xBound48 cw6.1 cw6.2 : ℝ) ≤ X := by exact_mod_cast le_trans (le_trans (le_trans
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _
    _)) (le_max_right _ _)) (le_max_right 1 _)
  have hx1X : |x1| ≤ X := le_trans hx1_hi (le_trans hxb1 hX1)
  have hx2X : |x2| ≤ X := le_trans hx2_hi (le_trans hxb2 hX2)
  have hx3X : |x3| ≤ X := le_trans hx3_hi (le_trans hxb3 hX3)
  have hx4X : |x4| ≤ X := le_trans hx4_hi (le_trans hxb4 hX4)
  have hx5X : |x5| ≤ X := le_trans hx5_hi (le_trans hxb5 hX5)
  have hx6X : |x6| ≤ X := le_trans hx6_hi (le_trans hxb6 hX6)
  have hw_le_cw : ∀ c w : Nat, (w : ℝ) / (pS48N : ℝ) ≤ ((Nat.add c w : Nat) : ℝ) / (pS48N : ℝ) :=
    fun c w =>
    div_le_div_of_nonneg_right (by rw [nat_add_eq]; exact_mod_cast Nat.le_add_left w c) (le_of_lt
      pS48_pos)
  have hu1X : |u1| ≤ X := le_trans hu1_w (le_trans (hw_le_cw cw1.1 cw1.2) (le_trans hxb1 hX1))
  have hu2X : |u2| ≤ X := le_trans hu2_w (le_trans (hw_le_cw cw2.1 cw2.2) (le_trans hxb2 hX2))
  have hu3X : |u3| ≤ X := le_trans hu3_w (le_trans (hw_le_cw cw3.1 cw3.2) (le_trans hxb3 hX3))
  have hu4X : |u4| ≤ X := le_trans hu4_w (le_trans (hw_le_cw cw4.1 cw4.2) (le_trans hxb4 hX4))
  have hu5X : |u5| ≤ X := le_trans hu5_w (le_trans (hw_le_cw cw5.1 cw5.2) (le_trans hxb5 hX5))
  have hu6X : |u6| ≤ X := le_trans hu6_w (le_trans (hw_le_cw cw6.1 cw6.2) (le_trans hxb6 hX6))
  have hp_err : |evalS6 x1 x2 x3 x4 x5 x6 p - L4 * Pmid| ≤ (((1 + X) * degErr6 X 6 : Nat) : ℝ) /
    (pS48N : ℝ) := by
    rw [← hpin_ev]; exact evalS6_mulLinS3_err l4.1 l4.2 X 6 hx1X hx2X hx3X hx4X hx5X hx6X pin
      hpin_deg
  -- Coarse linearization residual `|L4 * (Ptrue - Pmid)| ≤ eps32 / 2^32`
  set xi1 := boxXIQ a1 b1; set xi2 := boxXIQ a2 b2; set xi3 := boxXIQ a3 b3
  set xi4 := boxXIQ a4 b4; set xi5 := boxXIQ a5 b5; set xi6 := boxXIQ a6 b6
  set ac := coarseAbsC123 xi1 xi2 xi3 xi4 xi5 xi6
  set d1 := iqRad ey1.1 + pCl32 (iqRad ey1.2 * xi1.hi)
  set d2 := iqRad ey2.1 + pCl32 (iqRad ey2.2 * xi2.hi)
  set d3 := iqRad ey3.1 + pCl32 (iqRad ey3.2 * xi3.hi)
  set l4Hi := (iqQR b4).hi
  set eps32 := pCl32 (l4Hi * (pCl32 (d1 * ac.1) + pCl32 (d2 * ac.2.1) + pCl32 (d3 * ac.2.2)))
  set Ptrue : ℝ := (rho y1 + (qrToQ add1 : ℝ)) * y1 * rC1 x1 x2 x3 x4 x5 x6 +
                   (rho y2 + (qrToQ add2 : ℝ)) * y2 * rC2 x1 x2 x3 x4 x5 x6 +
                   (rho y3 + (qrToQ add3 : ℝ)) * y3 * rC3 x1 x2 x3 x4 x5 x6
  have hL4_hi : L4 ≤ (l4Hi : ℝ) / (pS32 : ℝ) := le_trans hL4_le_y4 (le_trans hy4.2 (iqMem_qr b4).2)
  have hl4Hi_nn : (0 : ℝ) ≤ (l4Hi : ℝ) / (pS32 : ℝ) := le_trans (le_of_lt hL4_pos) hL4_hi
  obtain ⟨hx1m, _⟩ := boxXIQ_sound h1p hy1.1 hy1.2; obtain ⟨hx2m, _⟩ := boxXIQ_sound h2p hy2.1 hy2.2
  obtain ⟨hx3m, _⟩ := boxXIQ_sound h3p hy3.1 hy3.2; obtain ⟨hx4m, _⟩ := boxXIQ_sound h4p hy4.1 hy4.2
  obtain ⟨hx5m, _⟩ := boxXIQ_sound h5p hy5.1 hy5.2; obtain ⟨hx6m, _⟩ := boxXIQ_sound h6p hy6.1 hy6.2
  obtain ⟨hac1, hac2, hac3⟩ := coarseAbsC123_sound hx1m hx2m hx3m hx4m hx5m hx6m
  have hterm_err : ∀ (err c : ℝ) (dI acI : Int), |err| ≤ (dI : ℝ) / (pS32 : ℝ) → |c| ≤ (acI : ℝ) /
    (pS32 : ℝ) →
      |err * c| ≤ (pCl32 (dI * acI) : ℝ) / (pS32 : ℝ) := fun err c dI acI hdI hacI => by
    have h1 := mul_le_mul hdI hacI (abs_nonneg c) (le_trans (abs_nonneg err) hdI)
    have h2 := le_pCl32 (dI * acI); push_cast at h2; rw [abs_mul]
    have h3 : (dI : ℝ) / (pS32 : ℝ) * ((acI : ℝ) / (pS32 : ℝ)) = (dI : ℝ) * (acI : ℝ) / ((pS32 : ℝ)
      * (pS32 : ℝ)) := by ring
    linarith
  have he1 := hterm_err _ _ d1 ac.1 (boxEYAdd_sound h1p hy1.1 hy1.2) hac1
  have he2 := hterm_err _ _ d2 ac.2.1 (boxEYAdd_sound h2p hy2.1 hy2.2) hac2
  have he3 := hterm_err _ _ d3 ac.2.2 (boxEYAdd_sound h3p hy3.1 hy3.2) hac3
  have hPdiff : |Ptrue - Pmid| ≤ ((pCl32 (d1 * ac.1) : ℝ) + (pCl32 (d2 * ac.2.1) : ℝ) + (pCl32 (d3 *
    ac.2.2) : ℝ)) / (pS32 : ℝ) := by
    have hsub : Ptrue - Pmid =
        ((rho y1 + (qrToQ add1 : ℝ)) * y1 - ((iqMid ey1.1 : ℝ) / (pS32 : ℝ) + (iqMid ey1.2 : ℝ) /
          (pS32 : ℝ) * x1)) * rC1 x1 x2 x3 x4 x5 x6 +
        ((rho y2 + (qrToQ add2 : ℝ)) * y2 - ((iqMid ey2.1 : ℝ) / (pS32 : ℝ) + (iqMid ey2.2 : ℝ) /
          (pS32 : ℝ) * x2)) * rC2 x1 x2 x3 x4 x5 x6 +
        ((rho y3 + (qrToQ add3 : ℝ)) * y3 - ((iqMid ey3.1 : ℝ) / (pS32 : ℝ) + (iqMid ey3.2 : ℝ) /
          (pS32 : ℝ) * x3)) * rC3 x1 x2 x3 x4 x5 x6 := by
      dsimp [Ptrue, Pmid]; ring
    rw [hsub]
    have htri1 := abs_add_le
      (((rho y1 + (qrToQ add1 : ℝ)) * y1 - ((iqMid ey1.1 : ℝ) / (pS32 : ℝ) + (iqMid ey1.2 : ℝ) /
        (pS32 : ℝ) * x1)) * rC1 x1 x2 x3 x4 x5 x6 +
       ((rho y2 + (qrToQ add2 : ℝ)) * y2 - ((iqMid ey2.1 : ℝ) / (pS32 : ℝ) + (iqMid ey2.2 : ℝ) /
         (pS32 : ℝ) * x2)) * rC2 x1 x2 x3 x4 x5 x6)
      (((rho y3 + (qrToQ add3 : ℝ)) * y3 - ((iqMid ey3.1 : ℝ) / (pS32 : ℝ) + (iqMid ey3.2 : ℝ) /
        (pS32 : ℝ) * x3)) * rC3 x1 x2 x3 x4 x5 x6)
    have htri2 := abs_add_le
      (((rho y1 + (qrToQ add1 : ℝ)) * y1 - ((iqMid ey1.1 : ℝ) / (pS32 : ℝ) + (iqMid ey1.2 : ℝ) /
        (pS32 : ℝ) * x1)) * rC1 x1 x2 x3 x4 x5 x6)
      (((rho y2 + (qrToQ add2 : ℝ)) * y2 - ((iqMid ey2.1 : ℝ) / (pS32 : ℝ) + (iqMid ey2.2 : ℝ) /
        (pS32 : ℝ) * x2)) * rC2 x1 x2 x3 x4 x5 x6)
    have hadd_div : ((pCl32 (d1 * ac.1) : ℝ) + (pCl32 (d2 * ac.2.1) : ℝ) + (pCl32 (d3 * ac.2.2) :
      ℝ)) / (pS32 : ℝ) =
        (pCl32 (d1 * ac.1) : ℝ) / (pS32 : ℝ) + (pCl32 (d2 * ac.2.1) : ℝ) / (pS32 : ℝ) + (pCl32 (d3 *
          ac.2.2) : ℝ) / (pS32 : ℝ) := by ring
    linarith
  have hLPdiff : |L4 * (Ptrue - Pmid)| ≤ ((Nat.mul eps32.toNat pSh16N : Nat) : ℝ) / (pS48N : ℝ) :=
    by
    have h32 : |L4 * (Ptrue - Pmid)| ≤ (eps32 : ℝ) / (pS32 : ℝ) := by
      rw [abs_mul, abs_of_pos hL4_pos]
      have hmul := mul_le_mul hL4_hi hPdiff (abs_nonneg _) hl4Hi_nn
      have hcl_e := le_pCl32 (l4Hi * (pCl32 (d1 * ac.1) + pCl32 (d2 * ac.2.1) + pCl32 (d3 *
        ac.2.2))); push_cast at hcl_e
      have hrew : (l4Hi : ℝ) / (pS32 : ℝ) * (((pCl32 (d1 * ac.1) : ℝ) + (pCl32 (d2 * ac.2.1) : ℝ) +
        (pCl32 (d3 * ac.2.2) : ℝ)) / (pS32 : ℝ)) =
          (l4Hi : ℝ) * ((pCl32 (d1 * ac.1) : ℝ) + (pCl32 (d2 * ac.2.1) : ℝ) + (pCl32 (d3 * ac.2.2) :
            ℝ)) / ((pS32 : ℝ) * (pS32 : ℝ)) := by ring
      dsimp only [eps32]; linarith
    have heps_nn : 0 ≤ eps32 := by
      have hp32 := pS32_pos
      have h1 : (0 : ℝ) ≤ (eps32 : ℝ) / (pS32 : ℝ) := le_trans (abs_nonneg _) h32
      exact_mod_cast ((div_nonneg_iff.mp h1).elim (fun h => h.1) (fun h => by linarith))
    have heq48 : ((Nat.mul eps32.toNat pSh16N : Nat) : ℝ) / (pS48N : ℝ) = (eps32 : ℝ) / (pS32 : ℝ)
      := by
      rw [nat_mul_eq, Nat.cast_mul, pSh16_eq, pS48_eq_mul]
      have htn : (eps32.toNat : ℝ) = (eps32 : ℝ) := by exact_mod_cast Int.toNat_of_nonneg heps_nn
      rw [htn]
      have h16 : (pSh16I : ℝ) ≠ 0 := by norm_num [pSh16I]
      field_simp [h16]
    rwa [heq48]
  -- Finish the 2 cases: `cLin.n == 0` vs `cLin.n < 0` (via opaque helper)
  have hnum_pos : 0 < y4 * Ptrue + (qrToQ cLin : ℝ) * (x4 * x4 - (x2 - x3) * (x2 - x3)) * D *
    Real.sqrt D :=
    checkUy2Core_finish hc_r hs0_r hs0_pos hy4_pos hL4_pos hL4_le_y4 hd rfl rfl hdsqOr0
      ha2_pos ha3_pos ha4_pos hy2.1 hy2.2 hy3.1 hy3.2 hy4.1 rfl rfl rfl hp_deg hp_err hLPdiff
      hx1_eq hx2_eq hx3_eq hx4_eq hx5_eq hx6_eq hx1_hi hx2_hi hx3_hi hx4_hi hx5_hi
      hu1_w hu2_w hu3_w hu4_w hu5_w hu6_w hx1X hx2X hx3X hx4X hx5X hx6X
      hu1X hu2X hu3X hu4X hu5X hu6X hchk
  have halg := uy2CoreE_algebra (rho y1 + (qrToQ add1 : ℝ)) (rho y2 + (qrToQ add2 : ℝ))
    (rho y3 + (qrToQ add3 : ℝ)) (qrToQ cLin : ℝ) y1 y2 y3 y4 y5 y6 (ne_of_gt hy4_pos) (ne_of_gt hd)
  have hprod_pos : 0 < y4 * deltaY y1 y2 y3 y4 y5 y6 *
      uy2CoreE (rho y1 + (qrToQ add1 : ℝ)) (rho y2 + (qrToQ add2 : ℝ)) (rho y3 + (qrToQ add3 : ℝ))
        (qrToQ cLin : ℝ) y1 y2 y3 y4 y5 y6 := by
    rw [halg]; exact mul_pos (mul_pos (mul_pos (by norm_num) hy2_pos) hy3_pos) hnum_pos
  exact (mul_pos_iff_of_pos_left (mul_pos hy4_pos hd)).mp hprod_pos

private theorem qrToQ_zero_eq : (qrToQ (⟨0, 0⟩ : QR) : ℝ) = 0 := by rw [qrToQ_eq_div]; simp [qrDen]

private theorem uy2Target_eq_permE (slot : Fin 3) (cLin : ℝ) (x : Fin 6 → ℝ) :
    let p := fCycPerm slot
    uy2Target slot cLin x =
      uy2CoreE (rho (x p.1) + (qrToQ (⟨0, 0⟩ : QR) : ℝ))
        (rho (x p.2.1) + (qrToQ (⟨0, 0⟩ : QR) : ℝ))
        (rho (x p.2.2.1) + (qrToQ (⟨0, 0⟩ : QR) : ℝ)) cLin
        (x p.1) (x p.2.1) (x p.2.2.1) (x p.2.2.2.1) (x p.2.2.2.2.1) (x p.2.2.2.2.2) := by
  fin_cases slot <;> simp [uy2Target, uy2Core, uy2CoreE, fCycPerm, qrToQ_zero_eq]

private theorem uy2TargetADih_eq_perm (slot : Fin 3) (aDih cLin : QR) (x : Fin 6 → ℝ) :
    let p := fCycPerm slot; let z0 : QR := ⟨0, 0⟩
    let aT := match slot.val with | 0 => (aDih, z0, z0) | 1 => (z0, z0, aDih) | _ => (z0, aDih, z0)
    uy2TargetADih slot (qrToQ aDih : ℝ) (qrToQ cLin : ℝ) x =
      uy2CoreE (rho (x p.1) + (qrToQ aT.1 : ℝ)) (rho (x p.2.1) + (qrToQ aT.2.1 : ℝ))
        (rho (x p.2.2.1) + (qrToQ aT.2.2 : ℝ)) (qrToQ cLin : ℝ)
        (x p.1) (x p.2.1) (x p.2.2.1) (x p.2.2.2.1) (x p.2.2.2.2.1) (x p.2.2.2.2.2) := by
  fin_cases slot <;> simp [uy2TargetADih, fCycPerm, qrToQ_zero_eq]

private theorem shift48_eq_div (m : Nat) : Nat.shiftRight m 48 = Nat.div m pS48N :=
  Nat.shiftRight_eq_div_pow m 48

private theorem snAddK_eq : snAddK = snAdd := by
  funext x y
  cases x <;> cases y <;> simp only [snAddK, snAdd]
  · cases Nat.ble _ _ <;> rfl
  · cases Nat.ble _ _ <;> rfl

private theorem snMulCK_eq (c : Nat) : snMulCK c = snMulC c := by
  funext s
  cases s with
  | pos m => change SN.pos (Nat.shiftRight (Nat.mul m c) 48) = SN.pos (Nat.div (Nat.mul m c) pS48N);
    rw [shift48_eq_div]
  | neg m => change SN.neg (Nat.shiftRight (Nat.mul m c) 48) = SN.neg (Nat.div (Nat.mul m c) pS48N);
    rw [shift48_eq_div]

private theorem snMulIntK_eq : snMulIntK = snMulInt := by
  funext k s
  cases k with
  | ofNat m => cases m <;> cases s <;> rfl
  | negSucc m => cases s <;> rfl

private theorem snAbsK_eq : snAbsK = snAbs := by
  funext s; cases s <;> rfl

private theorem mulCeil48K_eq (a b : Nat) : mulCeil48K a b = mulCeil48 a b :=
  shift48_eq_div (Nat.add pS48M1 (Nat.mul a b))

private theorem mulFl48K_eq (a b : Nat) : mulFl48K a b = mulFl48 a b :=
  shift48_eq_div (Nat.mul a b)

private theorem xBound48K_eq (c w : Nat) : xBound48K c w = xBound48 c w :=
  shift48_eq_div (Nat.add pS48M1 (Nat.add c w))

private theorem natMaxK_eq (a b : Nat) : natMaxK a b = max a b := by
  unfold natMaxK
  cases h : Nat.ble a b
  · have hlt : b < a := by
      have : ¬ (a ≤ b) := fun hle => absurd (Nat.ble_eq.mpr hle) (by rw [h]; decide)
      omega
    change a = max a b; exact (Nat.max_eq_left (Nat.le_of_lt hlt)).symm
  · have hle : a ≤ b := Nat.ble_eq.mp h
    change b = max a b; exact (Nat.max_eq_right hle).symm

private theorem addS1K_eq : addS1K = addS1 := by
  funext xs ys; induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih => cases ys with
    | nil => rfl
    | cons y ys => change snAddK x y :: addS1K xs ys = snAdd x y :: addS1 xs ys; rw [snAddK_eq, ih]

private theorem addS2K_eq : addS2K = addS2 := by
  funext xs ys; induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih => cases ys with
    | nil => rfl
    | cons y ys => change addS1K x y :: addS2K xs ys = addS1 x y :: addS2 xs ys; rw [addS1K_eq, ih]

private theorem addS3K_eq : addS3K = addS3 := by
  funext xs ys; induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih => cases ys with
    | nil => rfl
    | cons y ys => change addS2K x y :: addS3K xs ys = addS2 x y :: addS3 xs ys; rw [addS2K_eq, ih]

private theorem addS4K_eq : addS4K = addS4 := by
  funext xs ys; induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih => cases ys with
    | nil => rfl
    | cons y ys => change addS3K x y :: addS4K xs ys = addS3 x y :: addS4 xs ys; rw [addS3K_eq, ih]

private theorem addS5K_eq : addS5K = addS5 := by
  funext xs ys; induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih => cases ys with
    | nil => rfl
    | cons y ys => change addS4K x y :: addS5K xs ys = addS4 x y :: addS5 xs ys; rw [addS4K_eq, ih]

private theorem addS6K_eq : addS6K = addS6 := by
  funext xs ys; induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih => cases ys with
    | nil => rfl
    | cons y ys => change addS5K x y :: addS6K xs ys = addS5 x y :: addS6 xs ys; rw [addS5K_eq, ih]

private theorem scZS1K_eq (s : SN) : scZS1K s = scZS1 s := by
  funext p; induction p with | nil => rfl | cons k ks ih =>
    change snMulIntK k s :: scZS1K s ks = snMulInt k s :: scZS1 s ks; rw [snMulIntK_eq, ih]
private theorem scZS2K_eq (s : SN) : scZS2K s = scZS2 s := by
  funext p; induction p with | nil => rfl | cons x xs ih =>
    change scZS1K s x :: scZS2K s xs = scZS1 s x :: scZS2 s xs; rw [scZS1K_eq, ih]
private theorem scZS3K_eq (s : SN) : scZS3K s = scZS3 s := by
  funext p; induction p with | nil => rfl | cons x xs ih =>
    change scZS2K s x :: scZS3K s xs = scZS2 s x :: scZS3 s xs; rw [scZS2K_eq, ih]
private theorem scZS4K_eq (s : SN) : scZS4K s = scZS4 s := by
  funext p; induction p with | nil => rfl | cons x xs ih =>
    change scZS3K s x :: scZS4K s xs = scZS3 s x :: scZS4 s xs; rw [scZS3K_eq, ih]
private theorem scZS5K_eq (s : SN) : scZS5K s = scZS5 s := by
  funext p; induction p with | nil => rfl | cons x xs ih =>
    change scZS4K s x :: scZS5K s xs = scZS4 s x :: scZS5 s xs; rw [scZS4K_eq, ih]
private theorem scZS6K_eq (s : SN) : scZS6K s = scZS6 s := by
  funext p; induction p with | nil => rfl | cons x xs ih =>
    change scZS5K s x :: scZS6K s xs = scZS5 s x :: scZS6 s xs; rw [scZS5K_eq, ih]

private theorem addSh1K_eq : addSh1K = addSh1 := by
  funext xs ys; induction xs generalizing ys with
  | nil =>
    induction ys with
    | nil => rfl
    | cons p5 ps ih =>
      change ([] :: p5) :: addSh1K [] ps = ([] :: p5) :: List.map (fun p5 => [] :: p5) ps
      rw [ih]; rfl
  | cons x xs ih => cases ys with
    | nil => rfl
    | cons y ys => change addS5K x ([] :: y) :: addSh1K xs ys = addS5 x ([] :: y) :: addSh1 xs ys;
      rw [addS5K_eq, ih]

private theorem addSh2AuxK_eq : addSh2AuxK = addSh2Aux := by
  funext xs ys; induction xs generalizing ys with
  | nil =>
    induction ys with
    | nil => rfl
    | cons p4 ps ih =>
      change ([] :: p4) :: addSh2AuxK [] ps = ([] :: p4) :: List.map (fun p4 => [] :: p4) ps
      rw [ih]; rfl
  | cons x xs ih => cases ys with
    | nil => rfl
    | cons y ys => change addS4K x ([] :: y) :: addSh2AuxK xs ys = addS4 x ([] :: y) :: addSh2Aux xs
      ys; rw [addS4K_eq, ih]

private theorem addSh2K_eq : addSh2K = addSh2 := by
  funext xs ys; induction xs generalizing ys with
  | nil =>
    induction ys with
    | nil => rfl
    | cons p5 ps ih =>
      have hp5 : (List.rec [] (fun p4 _ ih4 => ([] :: p4) :: ih4) p5 : S5) = p5.map (fun p4 => [] ::
        p4) := by
        induction p5 with | nil => rfl | cons p4 _ ih4 => change ([] :: p4) :: _ = ([] :: p4) :: _;
          rw [ih4]
      change (List.rec [] (fun p4 _ ih4 => ([] :: p4) :: ih4) p5) :: addSh2K [] ps =
        p5.map (fun p4 => [] :: p4) :: List.map (fun p5 => p5.map (fun p4 => [] :: p4)) ps
      rw [hp5, ih]; rfl
  | cons x xs ih => cases ys with
    | nil => rfl
    | cons y ys => change addSh2AuxK x y :: addSh2K xs ys = addSh2Aux x y :: addSh2 xs ys; rw
      [addSh2AuxK_eq, ih]

private theorem mulLinZS0K_eq : mulLinZS0K = mulLinZS0 := by
  funext a b p; simp only [mulLinZS0K, mulLinZS0, addS6K_eq, scZS6K_eq]
private theorem mulLinZS1K_eq : mulLinZS1K = mulLinZS1 := by
  funext a b p; simp only [mulLinZS1K, mulLinZS1, addSh1K_eq, scZS6K_eq]
private theorem mulLinZS2K_eq : mulLinZS2K = mulLinZS2 := by
  funext a b p; simp only [mulLinZS2K, mulLinZS2, addSh2K_eq, scZS6K_eq]

private theorem mapSc1K_eq (c : Nat) : mapSc1K c = mapSc1 c := by
  funext xs; induction xs with | nil => rfl | cons y ys ih =>
    change snMulCK c y :: mapSc1K c ys = snMulC c y :: mapSc1 c ys; rw [snMulCK_eq, ih]
private theorem mapSc2K_eq (c : Nat) : mapSc2K c = mapSc2 c := by
  funext xs; induction xs with | nil => rfl | cons y ys ih =>
    change mapSc1K c y :: mapSc2K c ys = mapSc1 c y :: mapSc2 c ys; rw [mapSc1K_eq, ih]
private theorem mapSc3K_eq (c : Nat) : mapSc3K c = mapSc3 c := by
  funext xs; induction xs with | nil => rfl | cons y ys ih =>
    change mapSc2K c y :: mapSc3K c ys = mapSc2 c y :: mapSc3 c ys; rw [mapSc2K_eq, ih]
private theorem mapSc4K_eq (c : Nat) : mapSc4K c = mapSc4 c := by
  funext xs; induction xs with | nil => rfl | cons y ys ih =>
    change mapSc3K c y :: mapSc4K c ys = mapSc3 c y :: mapSc4 c ys; rw [mapSc3K_eq, ih]
private theorem mapSc5K_eq (c : Nat) : mapSc5K c = mapSc5 c := by
  funext xs; induction xs with | nil => rfl | cons y ys ih =>
    change mapSc4K c y :: mapSc5K c ys = mapSc4 c y :: mapSc5 c ys; rw [mapSc4K_eq, ih]

private theorem addSc1K_eq (c : Nat) : addSc1K c = addSc1 c := by
  funext xs ys; induction xs generalizing ys with
  | nil => exact congrFun (mapSc1K_eq c) ys
  | cons x xs ih => cases ys with
    | nil => rfl
    | cons y ys => change snAddK x (snMulCK c y) :: addSc1K c xs ys = snAdd x (snMulC c y) :: addSc1
      c xs ys; rw [snAddK_eq, snMulCK_eq, ih]
private theorem addSc2K_eq (c : Nat) : addSc2K c = addSc2 c := by
  funext xs ys; induction xs generalizing ys with
  | nil => exact congrFun (mapSc2K_eq c) ys
  | cons x xs ih => cases ys with
    | nil => rfl
    | cons y ys => change addSc1K c x y :: addSc2K c xs ys = addSc1 c x y :: addSc2 c xs ys; rw
      [addSc1K_eq, ih]
private theorem addSc3K_eq (c : Nat) : addSc3K c = addSc3 c := by
  funext xs ys; induction xs generalizing ys with
  | nil => exact congrFun (mapSc3K_eq c) ys
  | cons x xs ih => cases ys with
    | nil => rfl
    | cons y ys => change addSc2K c x y :: addSc3K c xs ys = addSc2 c x y :: addSc3 c xs ys; rw
      [addSc2K_eq, ih]
private theorem addSc4K_eq (c : Nat) : addSc4K c = addSc4 c := by
  funext xs ys; induction xs generalizing ys with
  | nil => exact congrFun (mapSc4K_eq c) ys
  | cons x xs ih => cases ys with
    | nil => rfl
    | cons y ys => change addSc3K c x y :: addSc4K c xs ys = addSc3 c x y :: addSc4 c xs ys; rw
      [addSc3K_eq, ih]
private theorem addSc5K_eq (c : Nat) : addSc5K c = addSc5 c := by
  funext xs ys; induction xs generalizing ys with
  | nil => exact congrFun (mapSc5K_eq c) ys
  | cons x xs ih => cases ys with
    | nil => rfl
    | cons y ys => change addSc4K c x y :: addSc5K c xs ys = addSc4 c x y :: addSc5 c xs ys; rw
      [addSc4K_eq, ih]

private theorem mulLinS3StepK_eq (a b : Nat) (prev : S2) (xs : S3) :
    mulLinS3StepK a b prev xs = mulLinS3Step a b prev xs := by
  induction xs generalizing prev with
  | nil => change [mapSc2K b prev] = [mapSc2 b prev]; rw [mapSc2K_eq]
  | cons r rs ih =>
    change addSc2K b (mapSc2K a r) prev :: mulLinS3StepK a b r rs = addSc2 b (mapSc2 a r) prev ::
      mulLinS3Step a b r rs
    rw [addSc2K_eq, mapSc2K_eq, ih]

private theorem mulLinS3AuxK_eq (a b : Nat) : mulLinS3AuxK a b = mulLinS3Aux a b := by
  funext xs; cases xs with | nil => rfl | cons r rs =>
    change mapSc2K a r :: mulLinS3StepK a b r rs = mapSc2 a r :: mulLinS3Step a b r rs; rw
      [mapSc2K_eq, mulLinS3StepK_eq]
private theorem mulLinS3_4K_eq (a b : Nat) : mulLinS3_4K a b = mulLinS3_4 a b := by
  funext xs; induction xs with | nil => rfl | cons p ps ih =>
    change mulLinS3AuxK a b p :: mulLinS3_4K a b ps = mulLinS3Aux a b p :: mulLinS3_4 a b ps; rw
      [mulLinS3AuxK_eq, ih]
private theorem mulLinS3_5K_eq (a b : Nat) : mulLinS3_5K a b = mulLinS3_5 a b := by
  funext xs; induction xs with | nil => rfl | cons p ps ih =>
    change mulLinS3_4K a b p :: mulLinS3_5K a b ps = mulLinS3_4 a b p :: mulLinS3_5 a b ps; rw
      [mulLinS3_4K_eq, ih]
private theorem mulLinS3K_eq (a b : Nat) : mulLinS3K a b = mulLinS3 a b := by
  funext xs; induction xs with | nil => rfl | cons p ps ih =>
    change mulLinS3_5K a b p :: mulLinS3K a b ps = mulLinS3_5 a b p :: mulLinS3 a b ps; rw
      [mulLinS3_5K_eq, ih]

private theorem eval1TK_eq (c : Nat) : eval1TK c = eval1T c := by
  funext xs; induction xs with | nil => rfl | cons a qs ih => cases qs with
    | nil => rfl | cons b qs2 =>
      change snAddK a (snMulCK c (eval1TK c (b :: qs2))) = snAdd a (snMulC c (eval1T c (b :: qs2)))
      rw [snAddK_eq, snMulCK_eq, ih]
private theorem eval2TK_eq (c : Nat) : eval2TK c = eval2T c := by
  funext xs; induction xs with | nil => rfl | cons a qs ih => cases qs with
    | nil => rfl | cons b qs2 =>
      change addSc1K c a (eval2TK c (b :: qs2)) = addSc1 c a (eval2T c (b :: qs2))
      rw [addSc1K_eq, ih]

private theorem sh1StepK_eq (c : Nat) (prev : SN) (xs : S1) : sh1StepK c prev xs = sh1Step c prev xs
  := by
  induction xs generalizing prev with | nil => rfl | cons r rs ih =>
    change snAddK prev (snMulCK c r) :: sh1StepK c r rs = snAdd prev (snMulC c r) :: sh1Step c r rs
    rw [snAddK_eq, snMulCK_eq, ih]
private theorem sh1TK_eq (c : Nat) : sh1TK c = sh1T c := by
  funext xs; induction xs with | nil => rfl | cons a qs ih => cases qs with
    | nil => rfl | cons b qs2 =>
      change sh1StepK c a (sh1TK c (b :: qs2)) = _; rw [sh1StepK_eq, ih]; cases qs2 <;> rfl

private theorem sh2StepK_eq (c : Nat) (prev : S1) (xs : S2) : sh2StepK c prev xs = sh2Step c prev xs
  := by
  induction xs generalizing prev with | nil => rfl | cons r rs ih =>
    change addSc1K c prev r :: sh2StepK c r rs = addSc1 c prev r :: sh2Step c r rs; rw [addSc1K_eq,
      ih]
private theorem sh2TK_eq (c : Nat) : sh2TK c = sh2T c := by
  funext xs; induction xs with | nil => rfl | cons a qs ih => cases qs with
    | nil => rfl | cons b qs2 =>
      change sh2StepK c a (sh2TK c (b :: qs2)) = _; rw [sh2StepK_eq, ih]; cases qs2 <;> rfl

private theorem sh3StepK_eq (c : Nat) (prev : S2) (xs : S3) : sh3StepK c prev xs = sh3Step c prev xs
  := by
  induction xs generalizing prev with | nil => rfl | cons r rs ih =>
    change addSc2K c prev r :: sh3StepK c r rs = addSc2 c prev r :: sh3Step c r rs; rw [addSc2K_eq,
      ih]
private theorem sh3TK_eq (c : Nat) : sh3TK c = sh3T c := by
  funext xs; induction xs with | nil => rfl | cons a qs ih => cases qs with
    | nil => rfl | cons b qs2 =>
      change sh3StepK c a (sh3TK c (b :: qs2)) = _; rw [sh3StepK_eq, ih]; cases qs2 <;> rfl

private theorem sh4StepK_eq (c : Nat) (prev : S3) (xs : S4) : sh4StepK c prev xs = sh4Step c prev xs
  := by
  induction xs generalizing prev with | nil => rfl | cons r rs ih =>
    change addSc3K c prev r :: sh4StepK c r rs = addSc3 c prev r :: sh4Step c r rs; rw [addSc3K_eq,
      ih]
private theorem sh4TK_eq (c : Nat) : sh4TK c = sh4T c := by
  funext xs; induction xs with | nil => rfl | cons a qs ih => cases qs with
    | nil => rfl | cons b qs2 =>
      change sh4StepK c a (sh4TK c (b :: qs2)) = _; rw [sh4StepK_eq, ih]; cases qs2 <;> rfl

private theorem sh5StepK_eq (c : Nat) (prev : S4) (xs : S5) : sh5StepK c prev xs = sh5Step c prev xs
  := by
  induction xs generalizing prev with | nil => rfl | cons r rs ih =>
    change addSc4K c prev r :: sh5StepK c r rs = addSc4 c prev r :: sh5Step c r rs; rw [addSc4K_eq,
      ih]
private theorem sh5TK_eq (c : Nat) : sh5TK c = sh5T c := by
  funext xs; induction xs with | nil => rfl | cons a qs ih => cases qs with
    | nil => rfl | cons b qs2 =>
      change sh5StepK c a (sh5TK c (b :: qs2)) = _; rw [sh5StepK_eq, ih]; cases qs2 <;> rfl

private theorem sh6StepK_eq (c : Nat) (prev : S5) (xs : S6) : sh6StepK c prev xs = sh6Step c prev xs
  := by
  induction xs generalizing prev with | nil => rfl | cons r rs ih =>
    change addSc5K c prev r :: sh6StepK c r rs = addSc5 c prev r :: sh6Step c r rs; rw [addSc5K_eq,
      ih]
private theorem sh6TK_eq (c : Nat) : sh6TK c = sh6T c := by
  funext xs; induction xs with | nil => rfl | cons a qs ih => cases qs with
    | nil => rfl | cons b qs2 =>
      change sh6StepK c a (sh6TK c (b :: qs2)) = _; rw [sh6StepK_eq, ih]; cases qs2 <;> rfl

private theorem mapEval1_2K_eq (c5 : Nat) : mapEval1_2K c5 = mapSh1_2 c5 0 := by
  funext xs; induction xs with | nil => rfl | cons p ps ih =>
    change List.casesOn p [] (fun _ _ => [eval1TK c5 p]) :: mapEval1_2K c5 ps = sh1Axis c5 0 p ::
      mapSh1_2 c5 0 ps
    rw [ih]; cases p <;> simp [sh1Axis, eval1TK_eq]
private theorem mapEval1_3K_eq (c5 : Nat) : mapEval1_3K c5 = mapSh1_3 c5 0 := by
  funext xs; induction xs with | nil => rfl | cons p ps ih =>
    change mapEval1_2K c5 p :: mapEval1_3K c5 ps = mapSh1_2 c5 0 p :: mapSh1_3 c5 0 ps; rw
      [mapEval1_2K_eq, ih]
private theorem mapEval1_4K_eq (c5 : Nat) : mapEval1_4K c5 = mapSh1_4 c5 0 := by
  funext xs; induction xs with | nil => rfl | cons p ps ih =>
    change mapEval1_3K c5 p :: mapEval1_4K c5 ps = mapSh1_3 c5 0 p :: mapSh1_4 c5 0 ps; rw
      [mapEval1_3K_eq, ih]
private theorem mapEval1_5K_eq (c5 : Nat) : mapEval1_5K c5 = mapSh1_5 c5 0 := by
  funext xs; induction xs with | nil => rfl | cons p ps ih =>
    change mapEval1_4K c5 p :: mapEval1_5K c5 ps = mapSh1_4 c5 0 p :: mapSh1_5 c5 0 ps; rw
      [mapEval1_4K_eq, ih]
private theorem mapEval1_6K_eq (c5 : Nat) : mapEval1_6K c5 = mapSh1_6 c5 0 := by
  funext xs; induction xs with | nil => rfl | cons p ps ih =>
    change mapEval1_5K c5 p :: mapEval1_6K c5 ps = mapSh1_5 c5 0 p :: mapSh1_6 c5 0 ps; rw
      [mapEval1_5K_eq, ih]

private theorem mapSh1Only_2K_eq (c5 w5 : Nat) (hw : Nat.beq w5 0 = false) : mapSh1Only_2K c5 =
  mapSh1_2 c5 w5 := by
  funext xs; induction xs with | nil => rfl | cons p ps ih =>
    change sh1TK c5 p :: mapSh1Only_2K c5 ps = sh1Axis c5 w5 p :: mapSh1_2 c5 w5 ps
    rw [ih, sh1TK_eq]; simp [sh1Axis, hw]
private theorem mapSh1Only_3K_eq (c5 w5 : Nat) (hw : Nat.beq w5 0 = false) : mapSh1Only_3K c5 =
  mapSh1_3 c5 w5 := by
  funext xs; induction xs with | nil => rfl | cons p ps ih =>
    change mapSh1Only_2K c5 p :: mapSh1Only_3K c5 ps = mapSh1_2 c5 w5 p :: mapSh1_3 c5 w5 ps
    rw [mapSh1Only_2K_eq c5 w5 hw, ih]
private theorem mapSh1Only_4K_eq (c5 w5 : Nat) (hw : Nat.beq w5 0 = false) : mapSh1Only_4K c5 =
  mapSh1_4 c5 w5 := by
  funext xs; induction xs with | nil => rfl | cons p ps ih =>
    change mapSh1Only_3K c5 p :: mapSh1Only_4K c5 ps = mapSh1_3 c5 w5 p :: mapSh1_4 c5 w5 ps
    rw [mapSh1Only_3K_eq c5 w5 hw, ih]
private theorem mapSh1Only_5K_eq (c5 w5 : Nat) (hw : Nat.beq w5 0 = false) : mapSh1Only_5K c5 =
  mapSh1_5 c5 w5 := by
  funext xs; induction xs with | nil => rfl | cons p ps ih =>
    change mapSh1Only_4K c5 p :: mapSh1Only_5K c5 ps = mapSh1_4 c5 w5 p :: mapSh1_5 c5 w5 ps
    rw [mapSh1Only_4K_eq c5 w5 hw, ih]
private theorem mapSh1Only_6K_eq (c5 w5 : Nat) (hw : Nat.beq w5 0 = false) : mapSh1Only_6K c5 =
  mapSh1_6 c5 w5 := by
  funext xs; induction xs with | nil => rfl | cons p ps ih =>
    change mapSh1Only_5K c5 p :: mapSh1Only_6K c5 ps = mapSh1_5 c5 w5 p :: mapSh1_6 c5 w5 ps
    rw [mapSh1Only_5K_eq c5 w5 hw, ih]

private theorem mapSh1_6K_eq (c5 w5 : Nat) (p : S6) : mapSh1_6K c5 w5 p = mapSh1_6 c5 w5 p := by
  unfold mapSh1_6K
  cases hw : Nat.beq w5 0
  · exact congrFun (mapSh1Only_6K_eq c5 w5 hw) p
  · have hw0 : w5 = 0 := Nat.eq_of_beq_eq_true hw
    subst hw0; exact congrFun (mapEval1_6K_eq c5) p

private theorem mapEval2_3K_eq (c4 : Nat) : mapEval2_3K c4 = mapSh2_3 c4 0 := by
  funext xs; induction xs with | nil => rfl | cons p ps ih =>
    change List.casesOn p [] (fun _ _ => [eval2TK c4 p]) :: mapEval2_3K c4 ps = sh2Axis c4 0 p ::
      mapSh2_3 c4 0 ps
    rw [ih]; cases p <;> simp [sh2Axis, eval2TK_eq]
private theorem mapEval2_4K_eq (c3 c4 : Nat) : mapEval2_4K c3 c4 = mapSh3_4 c3 c4 0 := by
  funext xs; induction xs with | nil => rfl | cons p ps ih =>
    change sh3TK c3 (mapEval2_3K c4 p) :: mapEval2_4K c3 c4 ps = sh3T c3 (mapSh2_3 c4 0 p) ::
      mapSh3_4 c3 c4 0 ps
    rw [sh3TK_eq, mapEval2_3K_eq, ih]
private theorem mapEval2_5K_eq (c2 c3 c4 : Nat) : mapEval2_5K c2 c3 c4 = mapSh4_5 c2 c3 c4 0 := by
  funext xs; induction xs with | nil => rfl | cons p ps ih =>
    change sh4TK c2 (mapEval2_4K c3 c4 p) :: mapEval2_5K c2 c3 c4 ps = sh4T c2 (mapSh3_4 c3 c4 0 p)
      :: mapSh4_5 c2 c3 c4 0 ps
    rw [sh4TK_eq, mapEval2_4K_eq, ih]
private theorem mapEval2_6K_eq (c1 c2 c3 c4 : Nat) : mapEval2_6K c1 c2 c3 c4 = mapSh5_6 c1 c2 c3 c4
  0 := by
  funext xs; induction xs with | nil => rfl | cons p ps ih =>
    change sh5TK c1 (mapEval2_5K c2 c3 c4 p) :: mapEval2_6K c1 c2 c3 c4 ps = sh5T c1 (mapSh4_5 c2 c3
      c4 0 p) :: mapSh5_6 c1 c2 c3 c4 0 ps
    rw [sh5TK_eq, mapEval2_5K_eq, ih]

private theorem mapSh2Only_3K_eq (c4 w4 : Nat) (hw : Nat.beq w4 0 = false) : mapSh2Only_3K c4 =
  mapSh2_3 c4 w4 := by
  funext xs; induction xs with | nil => rfl | cons p ps ih =>
    change sh2TK c4 p :: mapSh2Only_3K c4 ps = sh2Axis c4 w4 p :: mapSh2_3 c4 w4 ps
    rw [ih, sh2TK_eq]; simp [sh2Axis, hw]
private theorem mapSh2Only_4K_eq (c3 c4 w4 : Nat) (hw : Nat.beq w4 0 = false) : mapSh2Only_4K c3 c4
  = mapSh3_4 c3 c4 w4 := by
  funext xs; induction xs with | nil => rfl | cons p ps ih =>
    change sh3TK c3 (mapSh2Only_3K c4 p) :: mapSh2Only_4K c3 c4 ps = sh3T c3 (mapSh2_3 c4 w4 p) ::
      mapSh3_4 c3 c4 w4 ps
    rw [sh3TK_eq, mapSh2Only_3K_eq c4 w4 hw, ih]
private theorem mapSh2Only_5K_eq (c2 c3 c4 w4 : Nat) (hw : Nat.beq w4 0 = false) : mapSh2Only_5K c2
  c3 c4 = mapSh4_5 c2 c3 c4 w4 := by
  funext xs; induction xs with | nil => rfl | cons p ps ih =>
    change sh4TK c2 (mapSh2Only_4K c3 c4 p) :: mapSh2Only_5K c2 c3 c4 ps = sh4T c2 (mapSh3_4 c3 c4
      w4 p) :: mapSh4_5 c2 c3 c4 w4 ps
    rw [sh4TK_eq, mapSh2Only_4K_eq c3 c4 w4 hw, ih]
private theorem mapSh2Only_6K_eq (c1 c2 c3 c4 w4 : Nat) (hw : Nat.beq w4 0 = false) : mapSh2Only_6K
  c1 c2 c3 c4 = mapSh5_6 c1 c2 c3 c4 w4 := by
  funext xs; induction xs with | nil => rfl | cons p ps ih =>
    change sh5TK c1 (mapSh2Only_5K c2 c3 c4 p) :: mapSh2Only_6K c1 c2 c3 c4 ps = sh5T c1 (mapSh4_5
      c2 c3 c4 w4 p) :: mapSh5_6 c1 c2 c3 c4 w4 ps
    rw [sh5TK_eq, mapSh2Only_5K_eq c2 c3 c4 w4 hw, ih]

private theorem shift5OnlyK_eq (c0 c1 c2 c3 c4 w4 : Nat) (ps : S6) :
    shift5OnlyK c0 c1 c2 c3 c4 w4 ps = shift5Only c0 c1 c2 c3 c4 w4 ps := by
  unfold shift5OnlyK shift5Only
  rw [sh6TK_eq]
  cases hw : Nat.beq w4 0
  · rw [mapSh2Only_6K_eq c1 c2 c3 c4 w4 hw]
  · have hw0 : w4 = 0 := Nat.eq_of_beq_eq_true hw
    subst hw0; rw [mapEval2_6K_eq]

private theorem sumTail1K_eq (w5 : Nat) (xs : S1) (curW acc : Nat) :
    sumTail1K w5 xs curW acc = sumTail1 w5 xs curW acc := by
  induction xs generalizing curW acc with
  | nil => rfl
  | cons v vs ih =>
    cases vs with
    | nil =>
      change Nat.add acc (mulCeil48K (snAbsK v) curW) = Nat.add acc (mulCeil48 (snAbs v) curW)
      rw [snAbsK_eq, mulCeil48K_eq]
    | cons u us =>
      change sumTail1K w5 (u :: us) (mulCeil48K curW w5) (Nat.add acc (mulCeil48K (snAbsK v) curW))
        =
        sumTail1 w5 (u :: us) (mulCeil48 curW w5) (Nat.add acc (mulCeil48 (snAbs v) curW))
      rw [snAbsK_eq, mulCeil48K_eq, mulCeil48K_eq, ih]

private theorem splitHT1K_eq (w5 : Nat) (xs : S1) (xProd : Nat) :
    splitHT1K w5 xs xProd = splitHT1 w5 xs xProd := by
  cases xs with
  | nil => rfl
  | cons b0 bs =>
    change ([b0], sumTail1K w5 bs (mulCeil48K xProd w5) 0) = _
    rw [mulCeil48K_eq, sumTail1K_eq]; rfl

private theorem splitHT2K_eq (x4 w5 : Nat) (xs : S2) (xProd : Nat) :
    splitHT2K x4 w5 xs xProd = splitHT2 x4 w5 xs xProd := by
  induction xs generalizing xProd with
  | nil => rfl
  | cons p ps ih =>
    cases ps with
    | nil => change ([(splitHT1K w5 p xProd).1], (splitHT1K w5 p xProd).2) = _; rw [splitHT1K_eq];
      rfl
    | cons q qs =>
      change ((splitHT1K w5 p xProd).1 :: (splitHT2K x4 w5 (q :: qs) (mulCeil48K xProd x4)).1,
              Nat.add (splitHT1K w5 p xProd).2 (splitHT2K x4 w5 (q :: qs) (mulCeil48K xProd x4)).2)
                = _
      rw [splitHT1K_eq, mulCeil48K_eq, ih]; rfl

private theorem splitHT3K_eq (x3 x4 w5 : Nat) (xs : S3) (xProd : Nat) :
    splitHT3K x3 x4 w5 xs xProd = splitHT3 x3 x4 w5 xs xProd := by
  induction xs generalizing xProd with
  | nil => rfl
  | cons p ps ih =>
    cases ps with
    | nil => change ([(splitHT2K x4 w5 p xProd).1], (splitHT2K x4 w5 p xProd).2) = _; rw
      [splitHT2K_eq]; rfl
    | cons q qs =>
      change ((splitHT2K x4 w5 p xProd).1 :: (splitHT3K x3 x4 w5 (q :: qs) (mulCeil48K xProd x3)).1,
              Nat.add (splitHT2K x4 w5 p xProd).2 (splitHT3K x3 x4 w5 (q :: qs) (mulCeil48K xProd
                x3)).2) = _
      rw [splitHT2K_eq, mulCeil48K_eq, ih]; rfl

private theorem splitHT4K_eq (x2 x3 x4 w5 : Nat) (xs : S4) (xProd : Nat) :
    splitHT4K x2 x3 x4 w5 xs xProd = splitHT4 x2 x3 x4 w5 xs xProd := by
  induction xs generalizing xProd with
  | nil => rfl
  | cons p ps ih =>
    cases ps with
    | nil => change ([(splitHT3K x3 x4 w5 p xProd).1], (splitHT3K x3 x4 w5 p xProd).2) = _; rw
      [splitHT3K_eq]; rfl
    | cons q qs =>
      change ((splitHT3K x3 x4 w5 p xProd).1 :: (splitHT4K x2 x3 x4 w5 (q :: qs) (mulCeil48K xProd
        x2)).1,
              Nat.add (splitHT3K x3 x4 w5 p xProd).2 (splitHT4K x2 x3 x4 w5 (q :: qs) (mulCeil48K
                xProd x2)).2) = _
      rw [splitHT3K_eq, mulCeil48K_eq, ih]; rfl

private theorem splitHT5K_eq (x1 x2 x3 x4 w5 : Nat) (xs : S5) (xProd : Nat) :
    splitHT5K x1 x2 x3 x4 w5 xs xProd = splitHT5 x1 x2 x3 x4 w5 xs xProd := by
  induction xs generalizing xProd with
  | nil => rfl
  | cons p ps ih =>
    cases ps with
    | nil => change ([(splitHT4K x2 x3 x4 w5 p xProd).1], (splitHT4K x2 x3 x4 w5 p xProd).2) = _; rw
      [splitHT4K_eq]; rfl
    | cons q qs =>
      change ((splitHT4K x2 x3 x4 w5 p xProd).1 :: (splitHT5K x1 x2 x3 x4 w5 (q :: qs) (mulCeil48K
        xProd x1)).1,
              Nat.add (splitHT4K x2 x3 x4 w5 p xProd).2 (splitHT5K x1 x2 x3 x4 w5 (q :: qs)
                (mulCeil48K xProd x1)).2) = _
      rw [splitHT4K_eq, mulCeil48K_eq, ih]; rfl

private theorem splitHT6K_eq (x0 x1 x2 x3 x4 w5 : Nat) (xs : S6) (xProd : Nat) :
    splitHT6K x0 x1 x2 x3 x4 w5 xs xProd = splitHT6 x0 x1 x2 x3 x4 w5 xs xProd := by
  induction xs generalizing xProd with
  | nil => rfl
  | cons p ps ih =>
    cases ps with
    | nil => change ([(splitHT5K x1 x2 x3 x4 w5 p xProd).1], (splitHT5K x1 x2 x3 x4 w5 p xProd).2) =
      _; rw [splitHT5K_eq]; rfl
    | cons q qs =>
      change ((splitHT5K x1 x2 x3 x4 w5 p xProd).1 :: (splitHT6K x0 x1 x2 x3 x4 w5 (q :: qs)
        (mulCeil48K xProd x0)).1,
              Nat.add (splitHT5K x1 x2 x3 x4 w5 p xProd).2 (splitHT6K x0 x1 x2 x3 x4 w5 (q :: qs)
                (mulCeil48K xProd x0)).2) = _
      rw [splitHT5K_eq, mulCeil48K_eq, ih]; rfl

private theorem sumW1K_eq (minDeg w5 : Nat) (xs : S1) (deg : Nat) (ev curEv : Bool) (wp acc : Nat) :
    sumW1K minDeg w5 xs deg ev curEv wp acc = sumW1 minDeg w5 xs deg ev curEv wp acc := by
  induction xs generalizing deg curEv wp acc with
  | nil => rfl
  | cons v vs ih =>
    have hacc :
        Bool.casesOn (Nat.blt deg minDeg)
          (Bool.casesOn (Bool.casesOn ev false curEv)
            (Nat.add acc (mulCeil48K (snAbsK v) wp))
            (SN.casesOn v (fun _ => acc) (fun m => Nat.add acc (mulCeil48K m wp))))
          acc =
        if Nat.blt deg minDeg then acc
        else if ev && curEv then match v with | .pos _ => acc | .neg m => Nat.add acc (mulCeil48 m
          wp)
        else Nat.add acc (mulCeil48 (snAbs v) wp) := by
      rw [snAbsK_eq]
      cases Nat.blt deg minDeg <;> cases ev <;> cases curEv <;> cases v <;> simp [mulCeil48K_eq]
    cases vs with
    | nil => exact hacc
    | cons u us =>
      change sumW1K minDeg w5 (u :: us) (Nat.add deg 1) ev (Bool.casesOn curEv true false)
        (mulCeil48K wp w5) _ = _
      have hnot : Bool.casesOn curEv true false = !curEv := by cases curEv <;> rfl
      rw [hacc, hnot, mulCeil48K_eq, ih]; rfl

private theorem sumW2K_eq (minDeg w4 w5 : Nat) (xs : S2) (deg : Nat) (ev curEv : Bool) (wp acc :
  Nat) :
    sumW2K minDeg w4 w5 xs deg ev curEv wp acc = sumW2 minDeg w4 w5 xs deg ev curEv wp acc := by
  induction xs generalizing deg curEv wp acc with
  | nil => rfl
  | cons p ps ih =>
    have hev : Bool.casesOn ev false curEv = (ev && curEv) := by cases ev <;> rfl
    have hnot : Bool.casesOn curEv true false = !curEv := by cases curEv <;> rfl
    cases ps with
    | nil =>
      change sumW1K minDeg w5 p deg (Bool.casesOn ev false curEv) true wp acc =
        sumW1 minDeg w5 p deg (ev && curEv) true wp acc
      rw [hev, sumW1K_eq]
    | cons q qs =>
      change sumW2K minDeg w4 w5 (q :: qs) (Nat.add deg 1) ev (Bool.casesOn curEv true false)
        (mulCeil48K wp w4) (sumW1K minDeg w5 p deg (Bool.casesOn ev false curEv) true wp acc) = _
      rw [hev, hnot, sumW1K_eq, mulCeil48K_eq, ih]; rfl

private theorem sumW3K_eq (minDeg w3 w4 w5 : Nat) (xs : S3) (deg : Nat) (ev curEv : Bool) (wp acc :
  Nat) :
    sumW3K minDeg w3 w4 w5 xs deg ev curEv wp acc = sumW3 minDeg w3 w4 w5 xs deg ev curEv wp acc :=
      by
  induction xs generalizing deg curEv wp acc with
  | nil => rfl
  | cons p ps ih =>
    have hev : Bool.casesOn ev false curEv = (ev && curEv) := by cases ev <;> rfl
    have hnot : Bool.casesOn curEv true false = !curEv := by cases curEv <;> rfl
    cases ps with
    | nil =>
      change sumW2K minDeg w4 w5 p deg (Bool.casesOn ev false curEv) true wp acc =
        sumW2 minDeg w4 w5 p deg (ev && curEv) true wp acc
      rw [hev, sumW2K_eq]
    | cons q qs =>
      change sumW3K minDeg w3 w4 w5 (q :: qs) (Nat.add deg 1) ev (Bool.casesOn curEv true false)
        (mulCeil48K wp w3) (sumW2K minDeg w4 w5 p deg (Bool.casesOn ev false curEv) true wp acc) = _
      rw [hev, hnot, sumW2K_eq, mulCeil48K_eq, ih]; rfl

private theorem sumW4K_eq (minDeg w2 w3 w4 w5 : Nat) (xs : S4) (deg : Nat) (ev curEv : Bool) (wp acc
  : Nat) :
    sumW4K minDeg w2 w3 w4 w5 xs deg ev curEv wp acc = sumW4 minDeg w2 w3 w4 w5 xs deg ev curEv wp
      acc := by
  induction xs generalizing deg curEv wp acc with
  | nil => rfl
  | cons p ps ih =>
    have hev : Bool.casesOn ev false curEv = (ev && curEv) := by cases ev <;> rfl
    have hnot : Bool.casesOn curEv true false = !curEv := by cases curEv <;> rfl
    cases ps with
    | nil =>
      change sumW3K minDeg w3 w4 w5 p deg (Bool.casesOn ev false curEv) true wp acc =
        sumW3 minDeg w3 w4 w5 p deg (ev && curEv) true wp acc
      rw [hev, sumW3K_eq]
    | cons q qs =>
      change sumW4K minDeg w2 w3 w4 w5 (q :: qs) (Nat.add deg 1) ev (Bool.casesOn curEv true false)
        (mulCeil48K wp w2) (sumW3K minDeg w3 w4 w5 p deg (Bool.casesOn ev false curEv) true wp acc)
          = _
      rw [hev, hnot, sumW3K_eq, mulCeil48K_eq, ih]; rfl

private theorem sumW5K_eq (minDeg w1 w2 w3 w4 w5 : Nat) (xs : S5) (deg : Nat) (ev curEv : Bool) (wp
  acc : Nat) :
    sumW5K minDeg w1 w2 w3 w4 w5 xs deg ev curEv wp acc = sumW5 minDeg w1 w2 w3 w4 w5 xs deg ev
      curEv wp acc := by
  induction xs generalizing deg curEv wp acc with
  | nil => rfl
  | cons p ps ih =>
    have hev : Bool.casesOn ev false curEv = (ev && curEv) := by cases ev <;> rfl
    have hnot : Bool.casesOn curEv true false = !curEv := by cases curEv <;> rfl
    cases ps with
    | nil =>
      change sumW4K minDeg w2 w3 w4 w5 p deg (Bool.casesOn ev false curEv) true wp acc =
        sumW4 minDeg w2 w3 w4 w5 p deg (ev && curEv) true wp acc
      rw [hev, sumW4K_eq]
    | cons q qs =>
      change sumW5K minDeg w1 w2 w3 w4 w5 (q :: qs) (Nat.add deg 1) ev (Bool.casesOn curEv true
        false)
        (mulCeil48K wp w1) (sumW4K minDeg w2 w3 w4 w5 p deg (Bool.casesOn ev false curEv) true wp
          acc) = _
      rw [hev, hnot, sumW4K_eq, mulCeil48K_eq, ih]; rfl

private theorem sumW6K_eq (minDeg w0 w1 w2 w3 w4 w5 : Nat) (xs : S6) (deg : Nat) (ev curEv : Bool)
  (wp acc : Nat) :
    sumW6K minDeg w0 w1 w2 w3 w4 w5 xs deg ev curEv wp acc = sumW6 minDeg w0 w1 w2 w3 w4 w5 xs deg
      ev curEv wp acc := by
  induction xs generalizing deg curEv wp acc with
  | nil => rfl
  | cons p ps ih =>
    have hev : Bool.casesOn ev false curEv = (ev && curEv) := by cases ev <;> rfl
    have hnot : Bool.casesOn curEv true false = !curEv := by cases curEv <;> rfl
    cases ps with
    | nil =>
      change sumW5K minDeg w1 w2 w3 w4 w5 p deg (Bool.casesOn ev false curEv) true wp acc =
        sumW5 minDeg w1 w2 w3 w4 w5 p deg (ev && curEv) true wp acc
      rw [hev, sumW5K_eq]
    | cons q qs =>
      change sumW6K minDeg w0 w1 w2 w3 w4 w5 (q :: qs) (Nat.add deg 1) ev (Bool.casesOn curEv true
        false)
        (mulCeil48K wp w0) (sumW5K minDeg w1 w2 w3 w4 w5 p deg (Bool.casesOn ev false curEv) true wp
          acc) = _
      rw [hev, hnot, sumW5K_eq, mulCeil48K_eq, ih]; rfl

private theorem getSLK_eq {α} (z : α) (n : Nat) (xs : List α) : getSLK z n xs = getSL z n xs := by
  induction n generalizing xs with
  | zero => cases xs <;> rfl
  | succ n ih => cases xs with | nil => rfl | cons _ xs => exact ih xs

private theorem getCoefS6K_eq (p : S6) (i0 i1 i2 i3 i4 i5 : Nat) :
    getCoefS6K p i0 i1 i2 i3 i4 i5 = getCoefS6 p i0 i1 i2 i3 i4 i5 := by
  simp only [getCoefS6K, getCoefS6, getSLK_eq]

private theorem checkBound0S6K_eq (epsErr w0 w1 w2 w3 w4 w5 : Nat) (p : S6) :
    checkBound0S6K epsErr w0 w1 w2 w3 w4 w5 p = checkBound0S6 epsErr w0 w1 w2 w3 w4 w5 p := by
  unfold checkBound0S6K checkBound0S6
  rw [getCoefS6K_eq]
  cases getCoefS6 p 0 0 0 0 0 0 with
  | pos a0 => dsimp only; rw [sumW6K_eq]
  | neg _ => rfl

private theorem quadCostCoordS6K_eq (w0 w1 w2 w3 w4 w5 : Nat) (p : S6) (i : Fin 6) :
    quadCostCoordS6K w0 w1 w2 w3 w4 w5 p i = quadCostCoordS6 w0 w1 w2 w3 w4 w5 p i := by
  unfold quadCostCoordS6K quadCostCoordS6
  simp only [snAbsK_eq, mulCeil48K_eq, mulFl48K_eq]
  have hoff :
      (List.finRange 6).foldl (fun acc j =>
        Bool.casesOn (j == i)
          (let wj := getW6 w0 w1 w2 w3 w4 w5 j
           Nat.add acc (mulCeil48 (snAbs (getHOffS6 p i j)) (mulCeil48 (getW6 w0 w1 w2 w3 w4 w5 i)
             wj)))
          acc) 0 =
      (List.finRange 6).foldl (fun acc j =>
        if j == i then acc
        else
          let wj := getW6 w0 w1 w2 w3 w4 w5 j
          Nat.add acc (mulCeil48 (snAbs (getHOffS6 p i j)) (mulCeil48 (getW6 w0 w1 w2 w3 w4 w5 i)
            wj))) 0 := by
    congr 1; funext acc j; cases j == i <;> rfl
  rw [hoff]
  have hqlo :
      SN.rec (fun m => (mulFl48 m (mulFl48 (getW6 w0 w1 w2 w3 w4 w5 i) (getW6 w0 w1 w2 w3 w4 w5 i))
        : Int))
        (fun m => -(mulCeil48 m (mulCeil48 (getW6 w0 w1 w2 w3 w4 w5 i) (getW6 w0 w1 w2 w3 w4 w5 i))
          : Int))
        (getQDiagS6 p i) =
      match getQDiagS6 p i with
      | .pos m => (mulFl48 m (mulFl48 (getW6 w0 w1 w2 w3 w4 w5 i) (getW6 w0 w1 w2 w3 w4 w5 i)) :
        Int)
      | .neg m => -(mulCeil48 m (mulCeil48 (getW6 w0 w1 w2 w3 w4 w5 i) (getW6 w0 w1 w2 w3 w4 w5 i))
        : Int) := by
    cases getQDiagS6 p i <;> rfl
  have hdec : ∀ {α : Type} (c : Bool) (f t : α), Bool.rec f t c = if c = true then t else f :=
    fun c _ _ => by cases c <;> rfl
  dsimp only
  rw [hqlo]
  exact hdec _ _ _

private theorem checkQuadS6K_eq (epsErr w0 w1 w2 w3 w4 w5 : Nat) (p : S6) :
    checkQuadS6K epsErr w0 w1 w2 w3 w4 w5 p = checkQuadS6 epsErr w0 w1 w2 w3 w4 w5 p := by
  unfold checkQuadS6K checkQuadS6
  rw [getCoefS6K_eq]
  cases getCoefS6 p 0 0 0 0 0 0 with
  | pos a0 =>
    dsimp only; rw [sumW6K_eq]; simp only [quadCostCoordS6K_eq]
    have hfold :
        (List.finRange 6).foldl (fun acc i => acc + quadCostCoordS6 w0 w1 w2 w3 w4 w5 p i) 0 =
        quadCostCoordS6 w0 w1 w2 w3 w4 w5 p 0 + quadCostCoordS6 w0 w1 w2 w3 w4 w5 p 1 +
        quadCostCoordS6 w0 w1 w2 w3 w4 w5 p 2 + quadCostCoordS6 w0 w1 w2 w3 w4 w5 p 3 +
        quadCostCoordS6 w0 w1 w2 w3 w4 w5 p 4 + quadCostCoordS6 w0 w1 w2 w3 w4 w5 p 5 := by
      have hr : List.finRange 6 = [0, 1, 2, 3, 4, 5] := by decide
      rw [hr]; simp [List.foldl]
    rw [hfold]
  | neg _ => rfl

private theorem or_and_eq_if_not_or (a b t : Bool) :
    ((if a = true then true else b) && t) =
      (if (!(a || b)) = true then false else t) := by
  cases a <;> cases b <;> cases t <;> rfl

private theorem if_and_eq (a b : Bool) :
    (if a = true then b else false) = (a && b) := by
  cases a <;> rfl

private theorem checkUy2CoreK_eq (add1 add2 add3 cLin s0 : QR) (useQuad : Bool)
    (a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 : QR) :
    checkUy2CoreK add1 add2 add3 cLin s0 useQuad a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 =
      checkUy2Core add1 add2 add3 cLin s0 useQuad a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 := by
  unfold checkUy2CoreK checkUy2Core
  have h1 : ∀ {α : Type} (c : Bool) (f t : α), Bool.casesOn c f t = if c = true then t else f :=
    fun c _ _ => by cases c <;> rfl
  simp only [addS6K_eq, mulLinZS0K_eq, mulLinZS1K_eq, mulLinZS2K_eq, mulLinS3K_eq, scZS6K_eq,
    xBound48K_eq, natMaxK_eq, mapSh1_6K_eq, shift5OnlyK_eq, splitHT6K_eq,
    checkBound0S6K_eq, checkQuadS6K_eq, h1, if_and_eq, or_and_eq_if_not_or]

/-- **Main leaf soundness**: `checkUy2Leaf = true` implies `0 < uy2Target` on `tBox b` whenever `0 <
deltaY`. -/
theorem checkUy2Leaf_sound (slot : Fin 3) (cLin s0 : QR) (useQuad : Bool) (b : CBox6)
    (hchk : checkUy2Leaf slot cLin s0 useQuad b = true)
    (x : Fin 6 → ℝ) (hx : (tBox b).mem x)
    (hd : 0 < deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) :
    0 < uy2Target slot (qrToQ cLin : ℝ) x := by
  rw [uy2Target_eq_permE]
  have hd_perm : 0 < deltaY (x (fCycPerm slot).1) (x (fCycPerm slot).2.1) (x (fCycPerm slot).2.2.1)
      (x (fCycPerm slot).2.2.2.1) (x (fCycPerm slot).2.2.2.2.1) (x (fCycPerm slot).2.2.2.2.2) := by
        rwa [deltaY_perm_eq slot x]
  unfold checkUy2Leaf at hchk
  have hcs : (decide (cLin.n ≤ 0) && decide (0 < s0.n)) = true := by
    by_contra hc; simp only [Bool.not_eq_true] at hc; simp [hc] at hchk
  simp only [hcs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  set p := fCycPerm slot
  have hbox : (qrPosIccB (b.lo p.1) (b.hi p.1) && qrPosIccB (b.lo p.2.1) (b.hi p.2.1) && qrPosIccB
    (b.lo p.2.2.1) (b.hi p.2.2.1) &&
      qrPosIccB (b.lo p.2.2.2.1) (b.hi p.2.2.2.1) && qrPosIccB (b.lo p.2.2.2.2.1) (b.hi p.2.2.2.2.1)
        &&
      qrPosIccB (b.lo p.2.2.2.2.2) (b.hi p.2.2.2.2.2) &&
      diffSqNonnegB (b.lo p.2.1) (b.hi p.2.1) (b.lo p.2.2.1) (b.hi p.2.2.1) (b.lo p.2.2.2.1)) = true
        := by
    by_contra hb; simp only [Bool.not_eq_true] at hb; simp only [hb, Bool.not_false, ↓reduceIte,
      Bool.false_eq_true] at hchk
  simp only [hbox, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcs
  simp only [Bool.and_eq_true] at hbox
  obtain ⟨⟨⟨⟨⟨⟨h1p, h2p⟩, h3p⟩, h4p⟩, h5p⟩, h6p⟩, hdsq⟩ := hbox
  rw [checkUy2CoreK_eq] at hchk
  exact checkUy2Core_sound hcs.1 hcs.2 h1p h2p h3p h4p h5p h6p (by simp [hdsq]) hchk
    (hx p.1) (hx p.2.1) (hx p.2.2.1) (hx p.2.2.2.1) (hx p.2.2.2.2.1) (hx p.2.2.2.2.2) hd_perm

/-- **Full recursive tree soundness**: `checkFermatTree slot cLin symPairs root tree = true`
implies `0 < uy2Target slot (qrToQ cLin : ℝ) x` on `tBox root`! -/
theorem checkFermatTree_sound (slot : Fin 3) (cLin : QR) (symPairs : List (Fin 6 × Fin 6))
    (root : CBox6) (tree : FermatTree)
    (hchk : checkFermatTree slot cLin symPairs root tree = true) :
    ∀ x : Fin 6 → ℝ, (tBox root).mem x →
      (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) →
      0 < uy2Target slot (qrToQ cLin : ℝ) x := by
  induction tree generalizing root with
  | leaf s0 useQuad => intro x hx _ hd; exact checkUy2Leaf_sound slot cLin s0 useQuad root hchk x hx
    hd
  | bisect dim cut l r ihl ihr =>
      intro x hx hsym hd
      simp only [checkFermatTree, Bool.and_eq_true] at hchk
      obtain ⟨⟨⟨_, _⟩, hL⟩, hR⟩ := hchk
      by_cases hle : x dim ≤ (qrToQ cut : ℝ)
      · refine ihl (boxSplitLeft root dim cut) hL x (fun i => ?_) hsym hd
        unfold tBox boxSplitLeft; by_cases hi : i = dim
        · subst hi; simp only [↓reduceIte]; exact ⟨(hx i).1, hle⟩
        · simp only [ite_eq_right hi]; exact hx i
      · refine ihr (boxSplitRight root dim cut) hR x (fun i => ?_) hsym hd
        unfold tBox boxSplitRight; by_cases hi : i = dim
        · subst hi; simp only [↓reduceIte]; exact ⟨le_of_not_ge hle, (hx i).2⟩
        · simp only [ite_eq_right hi]; exact hx i
  | symPrune a b =>
      intro x hx hsym _
      simp only [checkFermatTree, Bool.and_eq_true] at hchk
      have hmem : (a, b) ∈ symPairs := by
        unfold memSymPair at hchk; obtain ⟨p, hp, heq⟩ := List.any_eq_true.mp hchk.1
        simp only [Bool.and_eq_true, beq_iff_eq] at heq
        rcases p with ⟨p1, p2⟩; dsimp only at heq; obtain ⟨he1, he2⟩ := heq; subst he1; subst he2;
          exact hp
      have hle : x a ≤ x b := hsym (a, b) hmem
      have hlt : (qrToQ (root.hi b) : ℝ) < (qrToQ (root.lo a) : ℝ) := qr_lt_real hchk.2
      have hxa : (qrToQ (root.lo a) : ℝ) ≤ x a := (hx a).1
      have hxb : x b ≤ (qrToQ (root.hi b) : ℝ) := (hx b).2
      linarith

/-- Simultaneous `(y2, y5) ↔ (y3, y6)` symmetry of `uy2Core`. -/
theorem uy2Core_swap2356 (cLin y1 y2 y3 y4 y5 y6 : ℝ) :
    uy2Core cLin y1 y3 y2 y4 y6 y5 = uy2Core cLin y1 y2 y3 y4 y5 y6 := by
  have hd : deltaY y1 y3 y2 y4 y6 y5 = deltaY y1 y2 y3 y4 y5 y6 := by unfold deltaY deltaX; ring
  have hdp : deltaX4 (y1*y1) (y3*y3) (y2*y2) (y4*y4) (y6*y6) (y5*y5) = deltaX4 (y1*y1) (y2*y2)
    (y3*y3) (y4*y4) (y5*y5) (y6*y6) := by unfold deltaX4; ring
  have hm : mPolyCore (rho y1) (rho y3) (rho y2) y1 y3 y2 y4 y6 y5 = mPolyCore (rho y1) (rho y2)
    (rho y3) y1 y2 y3 y4 y5 y6 := by unfold mPolyCore deltaX4; ring
  have hmp : mpPolyCore (rho y1) (rho y3) (rho y2) y1 y3 y2 y4 y6 y5 = mpPolyCore (rho y1) (rho y2)
    (rho y3) y1 y2 y3 y4 y5 y6 := by unfold mpPolyCore deltaX4; ring
  unfold uy2Core; dsimp only; rw [hd, hdp, hm, hmp]; split_ifs <;> ring

/-- **1-Parameter `aDih` leaf soundness**: `checkUy2LeafADih = true` implies `0 < uy2TargetADih` on
`tBox b`. -/
theorem checkUy2LeafADih_sound (slot : Fin 3) (aDih cLin s0 : QR) (useQuad : Bool) (b : CBox6)
    (hchk : checkUy2LeafADih slot aDih cLin s0 useQuad b = true)
    (x : Fin 6 → ℝ) (hx : (tBox b).mem x)
    (hd : 0 < deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) :
    0 < uy2TargetADih slot (qrToQ aDih : ℝ) (qrToQ cLin : ℝ) x := by
  rw [uy2TargetADih_eq_perm]
  have hd_perm : 0 < deltaY (x (fCycPerm slot).1) (x (fCycPerm slot).2.1) (x (fCycPerm slot).2.2.1)
      (x (fCycPerm slot).2.2.2.1) (x (fCycPerm slot).2.2.2.2.1) (x (fCycPerm slot).2.2.2.2.2) := by
        rwa [deltaY_perm_eq slot x]
  unfold checkUy2LeafADih at hchk
  have hcs : (decide (0 ≤ aDih.n) && decide (cLin.n ≤ 0) && decide (0 < s0.n)) = true := by
    by_contra hc; simp only [Bool.not_eq_true] at hc; simp [hc] at hchk
  simp only [hcs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  set p := fCycPerm slot
  have hbox : (qrPosIccB (b.lo p.1) (b.hi p.1) && qrPosIccB (b.lo p.2.1) (b.hi p.2.1) && qrPosIccB
    (b.lo p.2.2.1) (b.hi p.2.2.1) &&
      qrPosIccB (b.lo p.2.2.2.1) (b.hi p.2.2.2.1) && qrPosIccB (b.lo p.2.2.2.2.1) (b.hi p.2.2.2.2.1)
        &&
      qrPosIccB (b.lo p.2.2.2.2.2) (b.hi p.2.2.2.2.2) &&
      (decide (cLin.n == 0) || diffSqNonnegB (b.lo p.2.1) (b.hi p.2.1) (b.lo p.2.2.1) (b.hi p.2.2.1)
        (b.lo p.2.2.2.1))) = true := by
    by_contra hb; simp only [Bool.not_eq_true] at hb; simp only [hb, Bool.not_false, ↓reduceIte,
      Bool.false_eq_true] at hchk
  simp only [hbox, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcs
  simp only [Bool.and_eq_true] at hbox
  obtain ⟨⟨⟨⟨⟨⟨h1p, h2p⟩, h3p⟩, h4p⟩, h5p⟩, h6p⟩, hdsqOr0⟩ := hbox
  rw [checkUy2CoreK_eq] at hchk
  exact checkUy2Core_sound hcs.1.2 hcs.2 h1p h2p h3p h4p h5p h6p hdsqOr0 hchk
    (hx p.1) (hx p.2.1) (hx p.2.2.1) (hx p.2.2.2.1) (hx p.2.2.2.2.1) (hx p.2.2.2.2.2) hd_perm

/-- **Full recursive tree soundness for `checkFermatTreeADih`**. -/
theorem checkFermatTreeADih_sound (slot : Fin 3) (aDih cLin : QR) (symPairs : List (Fin 6 × Fin 6))
    (root : CBox6) (tree : FermatTree)
    (hchk : checkFermatTreeADih slot aDih cLin symPairs root tree = true) :
    ∀ x : Fin 6 → ℝ, (tBox root).mem x →
      (∀ p ∈ symPairs, x p.1 ≤ x p.2) →
      0 < deltaY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) →
      0 < uy2TargetADih slot (qrToQ aDih : ℝ) (qrToQ cLin : ℝ) x := by
  induction tree generalizing root with
  | leaf s0 useQuad => intro x hx _ hd; exact checkUy2LeafADih_sound slot aDih cLin s0 useQuad root
    hchk x hx hd
  | bisect dim cut l r ihl ihr =>
      intro x hx hsym hd
      simp only [checkFermatTreeADih, Bool.and_eq_true] at hchk
      obtain ⟨⟨⟨_, _⟩, hL⟩, hR⟩ := hchk
      by_cases hle : x dim ≤ (qrToQ cut : ℝ)
      · refine ihl (boxSplitLeft root dim cut) hL x (fun i => ?_) hsym hd
        unfold tBox boxSplitLeft; by_cases hi : i = dim
        · subst hi; simp only [↓reduceIte]; exact ⟨(hx i).1, hle⟩
        · simp only [ite_eq_right hi]; exact hx i
      · refine ihr (boxSplitRight root dim cut) hR x (fun i => ?_) hsym hd
        unfold tBox boxSplitRight; by_cases hi : i = dim
        · subst hi; simp only [↓reduceIte]; exact ⟨le_of_not_ge hle, (hx i).2⟩
        · simp only [ite_eq_right hi]; exact hx i
  | symPrune a b =>
      intro x hx hsym _
      simp only [checkFermatTreeADih, Bool.and_eq_true] at hchk
      have hmem : (a, b) ∈ symPairs := by
        unfold memSymPair at hchk; obtain ⟨p, hp, heq⟩ := List.any_eq_true.mp hchk.1
        simp only [Bool.and_eq_true, beq_iff_eq] at heq
        rcases p with ⟨p1, p2⟩; dsimp only at heq; obtain ⟨he1, he2⟩ := heq; subst he1; subst he2;
          exact hp
      have hle : x a ≤ x b := hsym (a, b) hmem
      have hlt : (qrToQ (root.hi b) : ℝ) < (qrToQ (root.lo a) : ℝ) := qr_lt_real hchk.2
      have hxa : (qrToQ (root.lo a) : ℝ) ≤ x a := (hx a).1
      have hxb : x b ≤ (qrToQ (root.hi b) : ℝ) := (hx b).2
      linarith

/-- General weighted `u/y4^2` derivative identity for arbitrary constant weights `(e1, e2, e3)`. -/
theorem weighted_deriv_uy2E {e1 e2 e3 cLin y1 y2 y3 y4 y5 y6 : ℝ}
    (_hy1 : 0 < y1) (hy2 : 0 < y2) (hy3 : 0 < y3) (hy4 : 0 < y4)
    (hd : 0 < deltaY y1 y2 y3 y4 y5 y6)
    (hu4 : 0 < upsX (y2 * y2) (y3 * y3) (y4 * y4)) :
    let g' : ℝ → ℝ := fun q => q * mPolyCore e1 e2 e3 y1 y2 y3 q y5 y6 /
        (y2 * y3 * upsX (y2 * y2) (y3 * y3) (q * q) * Real.sqrt (deltaY y1 y2 y3 q y5 y6)) + cLin
    let W : ℝ → ℝ := fun q => y2 * y3 * upsX (y2 * y2) (y3 * y3) (q * q) / (q * q)
    HasDerivAt (fun q => W q * g' q)
      (-(1 / (y4 * y4 * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))) * uy2CoreE e1 e2 e3 cLin y1 y2 y3 y4
        y5 y6) y4 := by
  intro g' W
  have hev : (fun s => W s * g' s) =ᶠ[nhds y4]
      (fun s => mPolyCore e1 e2 e3 y1 y2 y3 s y5 y6 / (s * Real.sqrt (deltaY y1 y2 y3 s y5 y6)) +
        cLin * (y2 * y3 * upsX (y2 * y2) (y3 * y3) (s * s) / (s * s))) := by
    have h1 : ∀ᶠ s in nhds y4, (0 : ℝ) < s := continuousAt_id.eventually (Ioi_mem_nhds hy4)
    have h2 : ∀ᶠ s in nhds y4, (0 : ℝ) < upsX (y2 * y2) (y3 * y3) (s * s) :=
      (Kepler.Nli.Engines.LpCompact.hasDerivAt_upsX_y4 y2 y3 y4).continuousAt.eventually
        (Ioi_mem_nhds hu4)
    have h3 : ∀ᶠ s in nhds y4, (0 : ℝ) < deltaY y1 y2 y3 s y5 y6 :=
      (Kepler.Nli.Engines.LpCompact.hasDerivAt_deltaY_y4 y1 y2 y3 y4 y5 y6).continuousAt.eventually
        (Ioi_mem_nhds hd)
    filter_upwards [h1, h2, h3] with s hs1 hs2 hs3
    dsimp only [W, g']
    have hsd : Real.sqrt (deltaY y1 y2 y3 s y5 y6) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs3)
    have hs2' : upsX (y2 ^ 2) (y3 ^ 2) (s ^ 2) ≠ 0 := by simpa [sq] using ne_of_gt hs2
    simp only [← sq]
    field_simp [ne_of_gt hs1, ne_of_gt hy2, ne_of_gt hy3, hs2', hsd]
  have hM := Kepler.Nli.Engines.LpCompact.hasDerivAt_mPolyCore_y4 e1 e2 e3 y1 y2 y3 y4 y5 y6
  have hU := Kepler.Nli.Engines.LpCompact.hasDerivAt_upsX_y4 y2 y3 y4
  have hD := Kepler.Nli.Engines.LpCompact.hasDerivAt_deltaY_y4 y1 y2 y3 y4 y5 y6
  have hsD : HasDerivAt (fun s => Real.sqrt (deltaY y1 y2 y3 s y5 y6))
      (2 * y4 * deltaX4 (y1 * y1) (y2 * y2) (y3 * y3) (y4 * y4) (y5 * y5) (y6 * y6) /
        (2 * Real.sqrt (deltaY y1 y2 y3 y4 y5 y6))) y4 := hD.sqrt (ne_of_gt hd)
  have hsd_ne : Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hd)
  have h1 := hM.div ((hasDerivAt_id y4).mul hsD) (mul_ne_zero (ne_of_gt hy4) hsd_ne)
  have hq2 : HasDerivAt (fun s : ℝ => s * s) (2 * y4) y4 :=
    ((hasDerivAt_id y4).mul (hasDerivAt_id y4)).congr_deriv (by dsimp only [id_eq]; ring)
  have h2 := ((hU.const_mul (y2 * y3)).div hq2 (mul_ne_zero (ne_of_gt hy4) (ne_of_gt
    hy4))).const_mul cLin
  refine ((h1.add h2).congr_of_eventuallyEq hev).congr_deriv ?_
  have hsd_sq : Real.sqrt (deltaY y1 y2 y3 y4 y5 y6) ^ 2 = deltaY y1 y2 y3 y4 y5 y6 := Real.sq_sqrt
    (le_of_lt hd)
  dsimp only [Pi.mul_apply, Pi.div_apply, id_eq]
  by_cases hc : cLin = 0
  · subst hc; simp only [↓reduceIte, uy2CoreE]
    set SD := Real.sqrt (deltaY y1 y2 y3 y4 y5 y6)
    rw [show deltaY y1 y2 y3 y4 y5 y6 = SD ^ 2 from hsd_sq.symm]; field_simp [ne_of_gt hy4, hsd_ne];
      ring
  · simp only [hc, ↓reduceIte, uy2CoreE]
    set SD := Real.sqrt (deltaY y1 y2 y3 y4 y5 y6)
    rw [show deltaY y1 y2 y3 y4 y5 y6 = SD ^ 2 from hsd_sq.symm]; unfold upsX; field_simp [ne_of_gt
      hy4, hsd_ne]; ring

end Kepler.Nli.Engines.FermatPoly
