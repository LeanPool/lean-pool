/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.OxCompact.Masters.WingDerivAA1Core
public import LeanPool.Kepler.Nli.Certs.OxCompact.Masters.WingAA1Sound
public import LeanPool.Kepler.Nli.Engines.AnalyticBase56.GeomSound

/-!
# Wing Deriv AA1Sound

Kepler.Nli.Certs.OxCompact.Masters.WingDerivAA1Sound — Complete Soundness Bridge for
Pure-`Nat` `WingDerivAA1Core` (`oxD4Full_pos_of_aa1_tree` & `oxD2Deriv_pos_of_aa1_tree`).

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/

@[expose] public section

namespace Kepler.Nli.OxCompact.Masters

open OxI
open Kepler.Text
open Kepler.Nli.Engines.OxCompact
open Kepler.Nli.Engines.OxCompact.Partial2
open Kepler.Nli.Engines.LpCompact (SI pSNat56 siAddK siAtanValue56K)
open Kepler.Nli.Engines.LpCompact.V2Sound (siMem siMem_atanValue56)
open Kepler.Nli.Engines.AnalyticBase56 (siPi2 siPi2_mem siMem_addK siAtanValue56K_eq)


/-! ## 1. Soundness of `aaSqrtConst`, `aaSqrtPos`, and `aaDihHiConst` -/

private theorem aaPSSqNat_R : (aaPSSqNat : ℝ) = (aaPS56 : ℝ) * (aaPS56 : ℝ) := by
  norm_num [aaPSSqNat, aaPS56]

private theorem aaPS56_eq_pSNat56 : aaPS56 = pSNat56 := rfl

private theorem aaSVal_sMul_local (x y : AASN) : aaSVal (aaSMul x y) = aaSVal x * aaSVal y := by
  cases x with
  | pos a => cases y with
    | pos b => exact Nat.cast_mul a b
    | neg b => change -(((a * b : Nat) : ℝ)) = (a : ℝ) * -(b : ℝ); rw [Nat.cast_mul, mul_neg]
  | neg a => cases y with
    | pos b => change -(((a * b : Nat) : ℝ)) = -(a : ℝ) * (b : ℝ); rw [Nat.cast_mul, neg_mul]
    | neg b => change (((a * b : Nat) : ℝ)) = -(a : ℝ) * -(b : ℝ); rw [Nat.cast_mul, neg_mul_neg]

private theorem aaMulPosNatTrunc56_eq (k : Nat) (x : AASN) :
    aaMulPosNatTrunc56 k x = aaTrunc56 (aaSMul (.pos k) x) := by
  cases x <;> rfl

private theorem aaMulPosNatTrunc56_err (k : Nat) (x : AASN) :
    |((k : ℝ) * aaSVal x) / (aaPS56 : ℝ) - aaSVal (aaMulPosNatTrunc56 k x)| ≤ 1 := by
  rw [aaMulPosNatTrunc56_eq, show (k : ℝ) = aaSVal (.pos k) from rfl, ← aaSVal_sMul_local]
  exact aaTrunc56_err _

private theorem aaCeilDivPSSq_ge (a : Nat) :
    (a : ℝ) / ((aaPS56 : ℝ) * (aaPS56 : ℝ)) ≤ (aaCeilDivPSSq a : ℝ) := by
  have h := aaCeilDiv_ge a aaPSSqNat (by norm_num [aaPSSqNat])
  rw [aaPSSqNat_R] at h
  exact h

private def aaCenter (X : AA6) : AASN :=
  match X with
  | .const c _ => c
  | .aff c _ _ _ _ _ _ _ => c

private theorem aaMem_lohi {u : Fin 6 → ℝ} (hu : ∀ i : Fin 6, |u i| ≤ 1)
    {X : AA6} {v : ℝ} (hv : aaMem u X v) :
    aaSVal (aaCenter X) - (aaRad X : ℝ) ≤ v * (aaPS56 : ℝ) ∧
    v * (aaPS56 : ℝ) ≤ aaSVal (aaCenter X) + (aaRad X : ℝ) := by
  cases X with
  | const c e =>
      dsimp only [aaCenter, aaRad]; rw [aaMem, abs_le] at hv; constructor <;> linarith
  | aff c a0 a1 a2 a3 a4 a5 e =>
      exact aaMem_interval hu hv

private theorem aaSqrt_bounds {l h sLo sHi : Nat} {v : ℝ}
    (hlo : (l : ℝ) ≤ v * (aaPS56 : ℝ)) (hhi : v * (aaPS56 : ℝ) ≤ (h : ℝ))
    (h1 : sLo * sLo ≤ l.shiftLeft 56)
    (h2 : h.shiftLeft 56 ≤ sHi * sHi)
    (h3 : 1 ≤ sLo) :
    0 < v ∧ (sLo : ℝ) ≤ Real.sqrt v * (aaPS56 : ℝ) ∧ Real.sqrt v * (aaPS56 : ℝ) ≤ (sHi : ℝ) := by
  have hP : (0 : ℝ) < (aaPS56 : ℝ) := aaPS56_pos_R
  have hP2 : (72057594037927936 : ℝ) = (aaPS56 : ℝ) := by norm_num [aaPS56]
  have hs1R : (sLo : ℝ) ^ 2 ≤ (l : ℝ) * (aaPS56 : ℝ) := by
    have hs : ((sLo * sLo : Nat) : ℝ) ≤ ((l * 2 ^ 56 : Nat) : ℝ) :=
      Nat.cast_le.mpr (by simpa [Nat.shiftLeft_eq] using h1)
    push_cast at hs; rw [hP2] at hs; rwa [sq]
  have hs2R : (h : ℝ) * (aaPS56 : ℝ) ≤ (sHi : ℝ) ^ 2 := by
    have hs : ((h * 2 ^ 56 : Nat) : ℝ) ≤ ((sHi * sHi : Nat) : ℝ) :=
      Nat.cast_le.mpr (by simpa [Nat.shiftLeft_eq] using h2)
    push_cast at hs; rw [hP2] at hs; rwa [sq]
  have hsLo_pos : (0 : ℝ) < (sLo : ℝ) := by exact_mod_cast h3
  have hv_pos : 0 < v := by
    have : 0 < (l : ℝ) * (aaPS56 : ℝ) := lt_of_lt_of_le (sq_pos_of_pos hsLo_pos) hs1R
    have : 0 < (l : ℝ) := (mul_pos_iff_of_pos_right hP).mp this
    exact (mul_pos_iff_of_pos_right hP).mp (lt_of_lt_of_le this hlo)
  refine ⟨hv_pos, ?_, ?_⟩
  · have hsq : ((sLo : ℝ) / (aaPS56 : ℝ)) ^ 2 ≤ v := by
      rw [div_pow, div_le_iff₀ (pow_pos hP 2)]
      calc (sLo : ℝ) ^ 2 ≤ (l : ℝ) * (aaPS56 : ℝ) := hs1R
        _ ≤ (v * (aaPS56 : ℝ)) * (aaPS56 : ℝ) := mul_le_mul_of_nonneg_right hlo hP.le
        _ = v * (aaPS56 : ℝ) ^ 2 := by ring
    exact (div_le_iff₀ hP).mp ((Real.le_sqrt (by positivity) hv_pos.le).mpr hsq)
  · have hsq : v ≤ ((sHi : ℝ) / (aaPS56 : ℝ)) ^ 2 := by
      rw [div_pow, le_div_iff₀ (pow_pos hP 2)]
      calc v * (aaPS56 : ℝ) ^ 2 = (v * (aaPS56 : ℝ)) * (aaPS56 : ℝ) := by ring
        _ ≤ (h : ℝ) * (aaPS56 : ℝ) := mul_le_mul_of_nonneg_right hhi hP.le
        _ ≤ (sHi : ℝ) ^ 2 := hs2R
    exact (le_div_iff₀ hP).mp (Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩)

private theorem aaSqrtConst_body {u : Fin 6 → ℝ} {S : AA6} {v : ℝ}
    (c : AASN) (r l sLo sHi : Nat)
    (hsub : aaSubPosOpt c r = some l)
    (hlo' : aaSVal c - (r : ℝ) ≤ v * (aaPS56 : ℝ))
    (hhi' : v * (aaPS56 : ℝ) ≤ aaSVal c + (r : ℝ))
    (hok : (if Nat.ble (Nat.mul sLo sLo) (Nat.shiftLeft l 56) &&
        Nat.ble (Nat.shiftLeft (Nat.add l (Nat.add r r)) 56) (Nat.mul sHi sHi) &&
        Nat.ble 1 sLo then
      some (.const (.pos (Nat.shiftRight (Nat.add sLo sHi) 1))
        (Nat.sub sHi (Nat.shiftRight (Nat.add sLo sHi) 1)))
    else none) = some S) :
    0 < v ∧ aaMem u S (Real.sqrt v) := by
  by_cases hc : (Nat.ble (Nat.mul sLo sLo) (Nat.shiftLeft l 56) &&
      Nat.ble (Nat.shiftLeft (Nat.add l (Nat.add r r)) 56) (Nat.mul sHi sHi) &&
      Nat.ble 1 sLo) = true
  · simp only [hc, ↓reduceIte] at hok
    injection hok with hS; subst hS
    simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hc_eq⟩ := aaSubPosOpt_spec hsub
    have hlo : (l : ℝ) ≤ v * (aaPS56 : ℝ) := by
      have : (l : ℝ) = aaSVal c - (r : ℝ) := by rw [hc_eq]; push_cast; ring
      linarith
    have hhi : v * (aaPS56 : ℝ) ≤ ((Nat.add l (Nat.add r r) : Nat) : ℝ) := by
      have : ((Nat.add l (Nat.add r r) : Nat) : ℝ) = aaSVal c + (r : ℝ) := by
        change ((l + (r + r) : Nat) : ℝ) = _; rw [hc_eq]; push_cast; ring
      linarith
    obtain ⟨hv_pos, hs1, hs2⟩ := aaSqrt_bounds hlo hhi
      (Nat.le_of_ble_eq_true hc.1.1) (Nat.le_of_ble_eq_true hc.1.2) (Nat.le_of_ble_eq_true hc.2)
    have hmid_eq : Nat.shiftRight (Nat.add sLo sHi) 1 = (sLo + sHi) / 2 :=
      Nat.shiftRight_eq_div_pow (sLo + sHi) 1
    have hmid_le : Nat.shiftRight (Nat.add sLo sHi) 1 ≤ sHi := by
      have hsle : sLo ≤ sHi := Nat.cast_le (α := ℝ).mp (le_trans hs1 hs2)
      rw [hmid_eq]; omega
    have hmid_sub : (Nat.shiftRight (Nat.add sLo sHi) 1 : ℝ) - (sLo : ℝ) ≤
        (sHi : ℝ) - (Nat.shiftRight (Nat.add sLo sHi) 1 : ℝ) := by
      have : 2 * (Nat.shiftRight (Nat.add sLo sHi) 1 : ℝ) ≤ (sLo : ℝ) + (sHi : ℝ) := by
        exact_mod_cast (show 2 * Nat.shiftRight (Nat.add sLo sHi) 1 ≤ sLo + sHi by rw [hmid_eq];
          omega)
      linarith
    refine ⟨hv_pos, ?_⟩
    change |Real.sqrt v * (aaPS56 : ℝ) - (Nat.shiftRight (Nat.add sLo sHi) 1 : ℝ)| ≤
      ((sHi - Nat.shiftRight (Nat.add sLo sHi) 1 : Nat) : ℝ)
    rw [Nat.cast_sub hmid_le, abs_le]; constructor <;> linarith
  · simp only [hc] at hok; cases hok

theorem aaMem_sqrtConst {u : Fin 6 → ℝ} (hu : ∀ i : Fin 6, |u i| ≤ 1)
    {X S : AA6} {v : ℝ} (hok : aaSqrtConst X = some S) (hv : aaMem u X v) :
    0 < v ∧ aaMem u S (Real.sqrt v) := by
  have ⟨hlo', hhi'⟩ := aaMem_lohi hu hv
  have haux : ∀ (c : AASN) (r : Nat),
      (Option.casesOn (aaSubPosOpt c r) none fun l =>
        let h := Nat.add l (Nat.add r r)
        let nLo := Nat.shiftLeft l 56
        let nHi := Nat.shiftLeft h 56
        let sLo := wdNatIsqrt nLo
        let sHi := Nat.add (wdNatIsqrt nHi) 1
        if Nat.ble (Nat.mul sLo sLo) nLo && Nat.ble nHi (Nat.mul sHi sHi) && Nat.ble 1 sLo then
          let mid := Nat.shiftRight (Nat.add sLo sHi) 1
          some (.const (.pos mid) (Nat.sub sHi mid))
        else none) = some S →
      aaSVal c - (r : ℝ) ≤ v * (aaPS56 : ℝ) →
      v * (aaPS56 : ℝ) ≤ aaSVal c + (r : ℝ) →
      0 < v ∧ aaMem u S (Real.sqrt v) := fun c r hok' hlo hhi => by
    cases hsub : aaSubPosOpt c r with
    | none => rw [hsub] at hok'; cases hok'
    | some l =>
        rw [hsub] at hok'
        exact aaSqrtConst_body c r l
          (wdNatIsqrt (Nat.shiftLeft l 56))
          (Nat.add (wdNatIsqrt (Nat.shiftLeft (Nat.add l (Nat.add r r)) 56)) 1)
          hsub hlo hhi hok'
  cases X with
  | const c e => exact haux c e hok hlo' hhi'
  | aff c a0 a1 a2 a3 a4 a5 e => exact haux c (aaRad (.aff c a0 a1 a2 a3 a4 a5 e)) hok hlo' hhi'

private theorem aaSqrtPos_inner {u : Fin 6 → ℝ} (hu : ∀ i : Fin 6, |u i| ≤ 1)
    {S : AA6} {v : ℝ} (c a0 a1 a2 a3 a4 a5 : AASN) (e l sLo sHi k cLo cHi gLo gHi mid : Nat)
    (hsub : aaSubPosOpt c (Nat.add e (aaLinAbs a0 a1 a2 a3 a4 a5)) = some l)
    (hv : aaMem u (.aff c a0 a1 a2 a3 a4 a5 e) v)
    (hs1b : Nat.mul sLo sLo ≤ Nat.shiftLeft l 56)
    (hs2b : Nat.shiftLeft (Nat.add l (Nat.add (Nat.add e (aaLinAbs a0 a1 a2 a3 a4 a5))
      (Nat.add e (aaLinAbs a0 a1 a2 a3 a4 a5)))) 56 ≤ Nat.mul sHi sHi)
    (hs3b : 1 ≤ sLo)
    (hcLo_eq : cLo = aaCeilDivPSSq (Nat.mul k (Nat.mul sLo sLo)))
    (hcHi_eq : cHi = aaCeilDivPSSq (Nat.mul k (Nat.mul sHi sHi)))
    (hk1 : 1 ≤ k) (hk2 : cLo ≤ sLo) (hk3 : cHi ≤ sHi)
    (hgLo_eq : gLo = Bool.casesOn (Nat.ble (Nat.sub sLo cLo) (Nat.sub sHi cHi))
      (Nat.sub sHi cHi) (Nat.sub sLo cLo))
    (hgHi_eq : gHi = aaCeilDiv aaPSSqNat (Nat.shiftLeft k 2))
    (hg_le : gLo ≤ gHi)
    (hmid_eq' : mid = Nat.shiftRight (Nat.add gLo gHi) 1)
    (hS : S = .aff (aaSAdd (.pos mid) (aaMulPosNatTrunc56 k c))
      (aaMulPosNatTrunc56 k a0) (aaMulPosNatTrunc56 k a1) (aaMulPosNatTrunc56 k a2)
      (aaMulPosNatTrunc56 k a3) (aaMulPosNatTrunc56 k a4) (aaMulPosNatTrunc56 k a5)
      (Nat.add (Nat.add (Nat.sub gHi mid) 7) (aaCeilShift56 (Nat.mul k e)))) :
    0 < v ∧ aaMem u S (Real.sqrt v) := by
  subst hS
  set P : ℝ := (aaPS56 : ℝ); have hP : 0 < P := aaPS56_pos_R; have hPne : P ≠ 0 := aaPS56_ne_R
  set r : Nat := Nat.add e (aaLinAbs a0 a1 a2 a3 a4 a5)
  obtain ⟨_, hc_eq⟩ := aaSubPosOpt_spec hsub
  have ⟨hlo', hhi'⟩ := aaMem_interval hu hv
  have hlo : (l : ℝ) ≤ v * P := by
    have : (l : ℝ) = aaSVal c - (r : ℝ) := by rw [hc_eq]; push_cast; ring
    linarith
  have hhi : v * P ≤ ((Nat.add l (Nat.add r r) : Nat) : ℝ) := by
    have : ((Nat.add l (Nat.add r r) : Nat) : ℝ) = aaSVal c + (r : ℝ) := by
      change ((l + (r + r) : Nat) : ℝ) = _; rw [hc_eq]; push_cast; ring
    linarith
  obtain ⟨hv_pos, hs1, hs2⟩ := aaSqrt_bounds hlo hhi hs1b hs2b hs3b
  set z : ℝ := Real.sqrt v * P
  set g : ℝ → ℝ := fun w => w - (k : ℝ) / (P * P) * (w * w)
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hg_at : ∀ (s cs : Nat), cs = aaCeilDivPSSq (Nat.mul k (Nat.mul s s)) →
      cs ≤ s → ((Nat.sub s cs : Nat) : ℝ) ≤ g (s : ℝ) := fun s cs hcs hle => by
    have hc1 := aaCeilDivPSSq_ge (Nat.mul k (Nat.mul s s))
    rw [← hcs] at hc1
    change ((s - cs : Nat) : ℝ) ≤ (s : ℝ) - (k : ℝ) / (P * P) * ((s : ℝ) * (s : ℝ))
    rw [Nat.cast_sub hle]
    have heq : ((Nat.mul k (Nat.mul s s) : Nat) : ℝ) / (P * P) =
        (k : ℝ) / (P * P) * ((s : ℝ) * (s : ℝ)) := by
      change ((k * (s * s) : Nat) : ℝ) / (P * P) = (k : ℝ) / (P * P) * ((s : ℝ) * (s : ℝ))
      push_cast; ring
    linarith
  have hgl_le : (Nat.sub sLo cLo : ℝ) ≤ g (sLo : ℝ) := hg_at sLo cLo hcLo_eq hk2
  have hgh_le : (Nat.sub sHi cHi : ℝ) ≤ g (sHi : ℝ) := hg_at sHi cHi hcHi_eq hk3
  have hg_conc : min (g (sLo : ℝ)) (g (sHi : ℝ)) ≤ g z := by
    rcases eq_or_lt_of_le (le_trans hs1 hs2) with heq | hlt
    · have hz_eq : z = (sLo : ℝ) := le_antisymm (by linarith) hs1
      rw [hz_eq]; exact min_le_left _ _
    · have hid : ((sHi : ℝ) - sLo) * g z -
          (((sHi : ℝ) - z) * g (sLo : ℝ) + (z - sLo) * g (sHi : ℝ)) =
          (k : ℝ) / (P * P) * ((sHi : ℝ) - z) * (z - sLo) * ((sHi : ℝ) - sLo) := by
        dsimp only [g]; ring
      have hnn : 0 ≤ (k : ℝ) / (P * P) * ((sHi : ℝ) - z) * (z - sLo) * ((sHi : ℝ) - sLo) := by
        have : 0 ≤ (sHi : ℝ) - z := by linarith
        have : 0 ≤ z - sLo := by linarith
        have : 0 ≤ (sHi : ℝ) - sLo := by linarith
        positivity
      have hlin : ((sHi : ℝ) - sLo) * min (g (sLo : ℝ)) (g (sHi : ℝ)) ≤
          ((sHi : ℝ) - z) * g (sLo : ℝ) + (z - sLo) * g (sHi : ℝ) := by
        have hsp : ((sHi : ℝ) - sLo) * min (g (sLo : ℝ)) (g (sHi : ℝ)) =
            ((sHi : ℝ) - z) * min (g (sLo : ℝ)) (g (sHi : ℝ)) +
            (z - sLo) * min (g (sLo : ℝ)) (g (sHi : ℝ)) := by ring
        linarith [hsp,
                  mul_le_mul_of_nonneg_left (min_le_left (g (sLo : ℝ)) (g (sHi : ℝ))) (show 0 ≤ (sHi
                    : ℝ) - z by linarith),
                  mul_le_mul_of_nonneg_left (min_le_right (g (sLo : ℝ)) (g (sHi : ℝ))) (show 0 ≤ z -
                    sLo by linarith)]
      have hpos_d : (0 : ℝ) < (sHi : ℝ) - sLo := by linarith
      exact le_of_mul_le_mul_left (by linarith [hid, hnn, hlin]) hpos_d
  have hgLo_le : (gLo : ℝ) ≤ g z := by
    have hmin : (gLo : ℝ) ≤ min (g (sLo : ℝ)) (g (sHi : ℝ)) := by
      rw [hgLo_eq]
      cases hble : Nat.ble (Nat.sub sLo cLo) (Nat.sub sHi cHi)
      · have hle : Nat.sub sHi cHi ≤ Nat.sub sLo cLo := by
          have : ¬ Nat.sub sLo cLo ≤ Nat.sub sHi cHi := fun h0 => by
            rw [Nat.ble_eq.mpr h0] at hble; cases hble
          omega
        exact le_min (le_trans (by exact_mod_cast hle) hgl_le) hgh_le
      · exact le_min hgl_le (le_trans (by exact_mod_cast Nat.ble_eq.mp hble) hgh_le)
    exact le_trans hmin hg_conc
  have hgHi_ge : g z ≤ (gHi : ℝ) := by
    have h4k_eq : Nat.shiftLeft k 2 = k * 4 := by
      have := Nat.shiftLeft_eq k 2; simpa using this
    have h4k_pos : 0 < Nat.shiftLeft k 2 := by rw [h4k_eq]; omega
    have hceil := aaCeilDiv_ge aaPSSqNat (Nat.shiftLeft k 2) h4k_pos
    rw [aaPSSqNat_R, show (Nat.shiftLeft k 2 : ℝ) = 4 * (k : ℝ) by
      rw [h4k_eq]; push_cast; ring, ← hgHi_eq] at hceil
    have hquad : g z ≤ (P * P) / (4 * (k : ℝ)) := by
      have hsq : 0 ≤ (2 * (k : ℝ) * z - P * P) ^ 2 / (4 * (k : ℝ) * (P * P)) := by positivity
      have hid : (P * P) / (4 * (k : ℝ)) - g z =
          (2 * (k : ℝ) * z - P * P) ^ 2 / (4 * (k : ℝ) * (P * P)) := by
        dsimp only [g]; field_simp [ne_of_gt hkR, hPne]; ring
      linarith
    exact le_trans hquad hceil
  have hmid_eq : mid = (gLo + gHi) / 2 := by rw [hmid_eq']; exact Nat.shiftRight_eq_div_pow (gLo +
    gHi) 1
  have hmid_le : mid ≤ gHi := by rw [hmid_eq]; omega
  have hmid_sub : (mid : ℝ) - (gLo : ℝ) ≤ (gHi : ℝ) - (mid : ℝ) := by
    have : 2 * (mid : ℝ) ≤ (gLo : ℝ) + (gHi : ℝ) := by
      exact_mod_cast (show 2 * mid ≤ gLo + gHi by rw [hmid_eq]; omega)
    linarith
  have hg_mid : |g z - (mid : ℝ)| ≤ ((Nat.sub gHi mid : Nat) : ℝ) := by
    change |g z - (mid : ℝ)| ≤ ((gHi - mid : Nat) : ℝ)
    rw [Nat.cast_sub hmid_le, abs_le]; constructor <;> linarith
  rw [aaMem] at hv
  have hv' : |v * P - (aaSVal c + aaLin u a0 a1 a2 a3 a4 a5)| ≤ (e : ℝ) := by
    dsimp only [aaLin]; convert hv using 2; ring
  set eps := v * P - (aaSVal c + aaLin u a0 a1 a2 a3 a4 a5)
  have hsqrt_eq : z = g z + (k : ℝ) / P * (aaSVal c + aaLin u a0 a1 a2 a3 a4 a5 + eps) := by
    have heps : aaSVal c + aaLin u a0 a1 a2 a3 a4 a5 + eps = v * P := by dsimp [eps]; ring
    rw [heps]
    dsimp only [g, z]
    have hz2 : (Real.sqrt v * P) * (Real.sqrt v * P) = v * (P * P) := by
      calc (Real.sqrt v * P) * (Real.sqrt v * P)
          = (Real.sqrt v * Real.sqrt v) * (P * P) := by ring
        _ = v * (P * P) := by rw [Real.mul_self_sqrt hv_pos.le]
    rw [hz2]; field_simp [hPne]; ring
  have herr_a : ∀ (a : AASN) (i : Fin 6),
      |((k : ℝ) * aaSVal a) / P * u i - aaSVal (aaMulPosNatTrunc56 k a) * u i| ≤ 1 := fun a i => by
    rw [show ((k : ℝ) * aaSVal a) / P * u i - aaSVal (aaMulPosNatTrunc56 k a) * u i =
        (((k : ℝ) * aaSVal a) / P - aaSVal (aaMulPosNatTrunc56 k a)) * u i by ring, abs_mul]
    exact le_trans (mul_le_mul_of_nonneg_right (aaMulPosNatTrunc56_err k a) (abs_nonneg _)) (by
      linarith [hu i])
  have hfc := aaMulPosNatTrunc56_err k c
  have hf0 := herr_a a0 0; have hf1 := herr_a a1 1; have hf2 := herr_a a2 2
  have hf3 := herr_a a3 3; have hf4 := herr_a a4 4; have hf5 := herr_a a5 5
  have heps_err : |(k : ℝ) / P * eps| ≤ (aaCeilShift56 (Nat.mul k e) : ℝ) := by
    rw [show (k : ℝ) / P * eps = ((k : ℝ) * eps) / P by ring,
        abs_div, abs_mul, abs_of_pos hP, abs_of_nonneg (Nat.cast_nonneg k)]
    have h1 : (k : ℝ) * |eps| ≤ ((Nat.mul k e : Nat) : ℝ) := by
      change (k : ℝ) * |eps| ≤ ((k * e : Nat) : ℝ); push_cast
      exact mul_le_mul_of_nonneg_left hv' (Nat.cast_nonneg k)
    exact le_trans (div_le_div_of_nonneg_right h1 hP.le) (aaCeilShift56_ge _)
  refine ⟨hv_pos, ?_⟩
  rw [aaMem]
  have hres : |z - (aaSVal (aaSAdd (.pos mid) (aaMulPosNatTrunc56 k c)) +
      aaSVal (aaMulPosNatTrunc56 k a0) * u 0 + aaSVal (aaMulPosNatTrunc56 k a1) * u 1 +
      aaSVal (aaMulPosNatTrunc56 k a2) * u 2 + aaSVal (aaMulPosNatTrunc56 k a3) * u 3 +
      aaSVal (aaMulPosNatTrunc56 k a4) * u 4 + aaSVal (aaMulPosNatTrunc56 k a5) * u 5)| ≤
      ((Nat.sub gHi mid : Nat) : ℝ) + 7 + (aaCeilShift56 (Nat.mul k e) : ℝ) := by
    have hdiff : z - (aaSVal (aaSAdd (.pos mid) (aaMulPosNatTrunc56 k c)) +
      aaSVal (aaMulPosNatTrunc56 k a0) * u 0 + aaSVal (aaMulPosNatTrunc56 k a1) * u 1 +
      aaSVal (aaMulPosNatTrunc56 k a2) * u 2 + aaSVal (aaMulPosNatTrunc56 k a3) * u 3 +
      aaSVal (aaMulPosNatTrunc56 k a4) * u 4 + aaSVal (aaMulPosNatTrunc56 k a5) * u 5) =
      (g z - (mid : ℝ)) +
      (((k : ℝ) * aaSVal c) / P - aaSVal (aaMulPosNatTrunc56 k c)) +
      (((k : ℝ) * aaSVal a0) / P * u 0 - aaSVal (aaMulPosNatTrunc56 k a0) * u 0) +
      (((k : ℝ) * aaSVal a1) / P * u 1 - aaSVal (aaMulPosNatTrunc56 k a1) * u 1) +
      (((k : ℝ) * aaSVal a2) / P * u 2 - aaSVal (aaMulPosNatTrunc56 k a2) * u 2) +
      (((k : ℝ) * aaSVal a3) / P * u 3 - aaSVal (aaMulPosNatTrunc56 k a3) * u 3) +
      (((k : ℝ) * aaSVal a4) / P * u 4 - aaSVal (aaMulPosNatTrunc56 k a4) * u 4) +
      (((k : ℝ) * aaSVal a5) / P * u 5 - aaSVal (aaMulPosNatTrunc56 k a5) * u 5) +
      (k : ℝ) / P * eps := by
      nth_rw 1 [hsqrt_eq]
      rw [aaSVal_sAdd, show aaSVal (.pos mid) = (mid : ℝ) from rfl]
      dsimp only [aaLin]; field_simp [hPne]; ring
    rw [hdiff]
    rw [abs_le] at hg_mid hfc hf0 hf1 hf2 hf3 hf4 hf5 heps_err ⊢
    constructor <;> linarith
  refine le_trans hres (le_of_eq ?_)
  change ((Nat.sub gHi mid : Nat) : ℝ) + 7 + (aaCeilShift56 (Nat.mul k e) : ℝ) =
    (((Nat.sub gHi mid + 7) + aaCeilShift56 (Nat.mul k e) : Nat) : ℝ)
  push_cast; rfl

private theorem ite_some_eq {α : Type} {b : Bool} {x y : α}
    (h : (if b = true then some x else none) = some y) :
    b = true ∧ x = y := by
  cases b with
  | false => cases h
  | true => exact ⟨rfl, Option.some.inj h⟩

private theorem ite_eq_some {α : Type} {b : Bool} {x : Option α} {y : α}
    (h : (if b = true then x else none) = some y) :
    b = true ∧ x = some y := by
  cases b with
  | false => cases h
  | true => exact ⟨rfl, h⟩

private theorem bool_and_mp {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true :=
  (Bool.and_eq_true a b).mp h

private theorem aaSqrtPosFin_sound {u : Fin 6 → ℝ} (hu : ∀ i : Fin 6, |u i| ≤ 1)
    {S : AA6} {v : ℝ} (c a0 a1 a2 a3 a4 a5 : AASN) (e l sLo sHi k cLo cHi gLo gHi : Nat)
    (hsub : aaSubPosOpt c (Nat.add e (aaLinAbs a0 a1 a2 a3 a4 a5)) = some l)
    (hv : aaMem u (.aff c a0 a1 a2 a3 a4 a5 e) v)
    (h1 : Nat.mul sLo sLo ≤ Nat.shiftLeft l 56)
    (h2 : Nat.shiftLeft (Nat.add l (Nat.add (Nat.add e (aaLinAbs a0 a1 a2 a3 a4 a5))
      (Nat.add e (aaLinAbs a0 a1 a2 a3 a4 a5)))) 56 ≤ Nat.mul sHi sHi)
    (h3 : 1 ≤ sLo)
    (hcLo_eq : cLo = aaCeilDivPSSq (Nat.mul k (Nat.mul sLo sLo)))
    (hcHi_eq : cHi = aaCeilDivPSSq (Nat.mul k (Nat.mul sHi sHi)))
    (hk1 : 1 ≤ k) (hk2 : cLo ≤ sLo) (hk3 : cHi ≤ sHi)
    (hgLo_eq : gLo = Bool.casesOn (Nat.ble (Nat.sub sLo cLo) (Nat.sub sHi cHi))
      (Nat.sub sHi cHi) (Nat.sub sLo cLo))
    (hgHi_eq : gHi = aaCeilDiv aaPSSqNat (Nat.shiftLeft k 2))
    (hok : aaSqrtPosFin c a0 a1 a2 a3 a4 a5 e k gLo gHi = some S) :
    0 < v ∧ aaMem u S (Real.sqrt v) := by
  obtain ⟨hg, hS⟩ := ite_some_eq hok
  exact aaSqrtPos_inner hu c a0 a1 a2 a3 a4 a5 e l sLo sHi k cLo cHi gLo gHi
    (Nat.shiftRight (Nat.add gLo gHi) 1) hsub hv
    h1 h2 h3 hcLo_eq hcHi_eq hk1 hk2 hk3 hgLo_eq hgHi_eq (Nat.ble_eq.mp hg) rfl hS.symm

private theorem aaSqrtPosK_sound {u : Fin 6 → ℝ} (hu : ∀ i : Fin 6, |u i| ≤ 1)
    {S : AA6} {v : ℝ} (c a0 a1 a2 a3 a4 a5 : AASN) (e l sLo sHi k : Nat)
    (hsub : aaSubPosOpt c (Nat.add e (aaLinAbs a0 a1 a2 a3 a4 a5)) = some l)
    (hv : aaMem u (.aff c a0 a1 a2 a3 a4 a5 e) v)
    (h1 : Nat.mul sLo sLo ≤ Nat.shiftLeft l 56)
    (h2 : Nat.shiftLeft (Nat.add l (Nat.add (Nat.add e (aaLinAbs a0 a1 a2 a3 a4 a5))
      (Nat.add e (aaLinAbs a0 a1 a2 a3 a4 a5)))) 56 ≤ Nat.mul sHi sHi)
    (h3 : 1 ≤ sLo)
    (hok : aaSqrtPosK c a0 a1 a2 a3 a4 a5 e sLo sHi k = some S) :
    0 < v ∧ aaMem u S (Real.sqrt v) := by
  obtain ⟨hk, hfin⟩ := ite_eq_some hok
  have ⟨hk12, hk3⟩ := bool_and_mp hk
  have ⟨hk1, hk2⟩ := bool_and_mp hk12
  exact aaSqrtPosFin_sound hu c a0 a1 a2 a3 a4 a5 e l sLo sHi k
    (aaCeilDivPSSq (Nat.mul k (Nat.mul sLo sLo)))
    (aaCeilDivPSSq (Nat.mul k (Nat.mul sHi sHi))) _ _
    hsub hv h1 h2 h3 rfl rfl (Nat.le_of_ble_eq_true hk1) (Nat.le_of_ble_eq_true hk2)
    (Nat.le_of_ble_eq_true hk3) rfl rfl hfin

private theorem aaSqrtPos_body {u : Fin 6 → ℝ} (hu : ∀ i : Fin 6, |u i| ≤ 1)
    {S : AA6} {v : ℝ} (c a0 a1 a2 a3 a4 a5 : AASN) (e l r sLo sHi : Nat)
    (hr : r = Nat.add e (aaLinAbs a0 a1 a2 a3 a4 a5))
    (hsub : aaSubPosOpt c (Nat.add e (aaLinAbs a0 a1 a2 a3 a4 a5)) = some l)
    (hv : aaMem u (.aff c a0 a1 a2 a3 a4 a5 e) v)
    (hok : aaSqrtPosS c a0 a1 a2 a3 a4 a5 e l r sLo sHi = some S) :
    0 < v ∧ aaMem u S (Real.sqrt v) := by
  obtain ⟨hc, hk⟩ := ite_eq_some hok
  have ⟨hc12, hc3⟩ := bool_and_mp hc
  have ⟨hc1, hc2⟩ := bool_and_mp hc12
  have h2 : Nat.shiftLeft (Nat.add l (Nat.add (Nat.add e (aaLinAbs a0 a1 a2 a3 a4 a5))
      (Nat.add e (aaLinAbs a0 a1 a2 a3 a4 a5)))) 56 ≤ Nat.mul sHi sHi := by
    have := Nat.le_of_ble_eq_true hc2; rwa [hr] at this
  exact aaSqrtPosK_sound hu c a0 a1 a2 a3 a4 a5 e l sLo sHi _ hsub hv
    (Nat.le_of_ble_eq_true hc1) h2 (Nat.le_of_ble_eq_true hc3) hk

theorem aaMem_sqrtPos {u : Fin 6 → ℝ} (hu : ∀ i : Fin 6, |u i| ≤ 1)
    {X S : AA6} {v : ℝ} (hok : aaSqrtPos X = some S) (hv : aaMem u X v) :
    0 < v ∧ aaMem u S (Real.sqrt v) := by
  cases X with
  | const c e => exact aaMem_sqrtConst hu hok hv
  | aff c a0 a1 a2 a3 a4 a5 e =>
      have haux : ∀ (r : Nat),
          r = Nat.add e (aaLinAbs a0 a1 a2 a3 a4 a5) →
          Option.casesOn (aaSubPosOpt c r) none
            (fun l => aaSqrtPosS c a0 a1 a2 a3 a4 a5 e l r
              (wdNatIsqrt (Nat.shiftLeft l 56))
              (Nat.add (wdNatIsqrt (Nat.shiftLeft (Nat.add l (Nat.add r r)) 56)) 1)) = some S →
          0 < v ∧ aaMem u S (Real.sqrt v) := fun r hr hok' => by
        subst hr
        cases hsub : aaSubPosOpt c (Nat.add e (aaLinAbs a0 a1 a2 a3 a4 a5)) with
        | none => rw [hsub] at hok'; cases hok'
        | some l =>
            rw [hsub] at hok'
            exact aaSqrtPos_body hu c a0 a1 a2 a3 a4 a5 e l _ _ _ rfl hsub hv hok'
      exact haux _ rfl hok

private def aasnToSI : AASN → SI
  | .pos n => Bool.casesOn (Nat.beq n 0) (.pos n n) .zero
  | .neg n => Bool.casesOn (Nat.beq n 0) (.neg n n) .zero

private theorem aaDihHiConst_ge {u : Fin 6 → ℝ} (hu : ∀ i : Fin 6, |u i| ≤ 1)
    {T : AA6} {t : ℝ} (ht : aaMem u T t) :
    Real.pi / 2 + Real.arctan t ≤ aaSVal (siHiAASN (siAddK aaPi2SI (siAtanValue56K (aaHiToSI T)))) /
      (aaPS56 : ℝ) := by
  have hP : (0 : ℝ) < (aaPS56 : ℝ) := aaPS56_pos_R
  have ⟨_, hhi'⟩ := aaMem_lohi hu ht
  set hiS := aaSAdd (aaCenter T) (.pos (aaRad T))
  have ht_le : t ≤ aaSVal hiS / (aaPS56 : ℝ) := by
    rw [le_div_iff₀ hP, show aaSVal hiS = aaSVal (aaCenter T) + (aaRad T : ℝ) by
      dsimp [hiS]; rw [aaSVal_sAdd]; rfl]
    exact hhi'
  have hmem_hi : siMem (aaHiToSI T) (aaSVal hiS / (aaPS56 : ℝ)) := by
    have heq : aaHiToSI T = aasnToSI hiS := by cases T <;> rfl
    rw [heq]
    cases hiS with
    | pos n =>
        cases h0 : Nat.beq n 0
        · simp only [aasnToSI, h0, siMem, aaSVal]; exact ⟨le_rfl, le_rfl⟩
        · have hn : n = 0 := Nat.eq_of_beq_eq_true h0; subst hn; simp [aasnToSI, siMem, aaSVal]
    | neg n =>
        cases h0 : Nat.beq n 0
        · simp only [aasnToSI, h0, siMem, aaSVal]; exact ⟨le_rfl, le_rfl⟩
        · have hn : n = 0 := Nat.eq_of_beq_eq_true h0; subst hn; simp [aasnToSI, siMem, aaSVal]
  have hpi : siMem aaPi2SI (Real.pi / 2) := siPi2_mem
  have hat : siMem (siAtanValue56K (aaHiToSI T)) (Real.arctan (aaSVal hiS / (aaPS56 : ℝ))) :=
    siAtanValue56K_eq _ ▸ siMem_atanValue56 hmem_hi
  have hsum : siMem (siAddK aaPi2SI (siAtanValue56K (aaHiToSI T)))
      (Real.pi / 2 + Real.arctan (aaSVal hiS / (aaPS56 : ℝ))) := siMem_addK hpi hat
  have hhi_si : ∀ (I : SI) (v : ℝ), siMem I v → v ≤ aaSVal (siHiAASN I) / (aaPS56 : ℝ) := fun I v hv
    => by
    cases I with
    | zero => simp [siMem] at hv; simp [siHiAASN, aaSVal, hv]
    | pos _ hi => exact hv.2
    | neg _ hi => exact hv.2
    | mix _ hi => exact hv.2
  exact le_trans (add_le_add_right (Real.arctan_mono ht_le) _) (hhi_si _ _ hsum)

private theorem aaMem_dihHi {u : Fin 6 → ℝ} (hu : ∀ i : Fin 6, |u i| ≤ 1)
    {T : AA6} {t : ℝ} (ht : aaMem u T t) :
    ∃ d : ℝ, Real.pi / 2 + Real.arctan t ≤ d ∧ aaMem u (aaDihHiConst T) d :=
  ⟨aaSVal (siHiAASN (siAddK aaPi2SI (siAtanValue56K (aaHiToSI T)))) / (aaPS56 : ℝ),
   aaDihHiConst_ge hu ht,
   by unfold aaDihHiConst; rw [aaMem, div_mul_cancel₀ _ aaPS56_ne_R, sub_self, abs_zero]; norm_num⟩

/-! ## 2. Soundness of `evalD4FullAA1Flat` & `evalD2DerivAA1Flat` -/

private theorem packWingDerivAA1Cfg_sound (u : Fin 6 → ℝ) (cfg : OxDebtCfg)
    (hu : ∀ i : Fin 6, |u i| ≤ 1) :
    let p := packWingDerivAA1Cfg cfg
    let gR : ℝ := if cfg.gHalf then (1 : ℝ) / 2 else 1
    let negG : ℝ := -gR
    p.lm0 = cfg.lmMask 0 ∧ p.lm1 = cfg.lmMask 1 ∧ p.lm2 = cfg.lmMask 2 ∧
    p.lm3 = cfg.lmMask 3 ∧ p.lm4 = cfg.lmMask 4 ∧ p.lm5 = cfg.lmMask 5 ∧
    p.hasBump = cfg.hasBump ∧
    aaMem u p.ng0 (gchi0R * negG) ∧
    aaMem u p.dc1 (gchi1R * negG) ∧
    aaMem u p.cm ((4 * mm1 / Real.pi) * negG) ∧
    aaMem u p.cB (qrVal cfg.cB : ℝ) ∧
    aaMem u p.cBb (qrVal cfg.cBb : ℝ) ∧
    aaMem u p.cVol (gR / 12) ∧
    aaMem u p.bSlope (62500 / 106929 : ℝ) ∧
    aaMem u p.bInter (-157500 / 106929 : ℝ) := by
  dsimp only [packWingDerivAA1Cfg]
  have hnegG : aaMem u (Bool.casesOn cfg.gHalf aaNegOne aaNegHalf) (-(if cfg.gHalf then (1:ℝ)/2 else
    1)) := by
    cases cfg.gHalf
    · simp only [Bool.false_eq_true, ↓reduceIte, aaNegOne, aaMem, aaSVal, aaPS56_R]
      norm_num
    · simp only [↓reduceIte, aaNegHalf, aaMem, aaSVal, aaPS56_R]
      rw [show Nat.shiftLeft 1 55 = 1 * 2 ^ 55 from Nat.shiftLeft_eq 1 55]; norm_num
  have hng0 := aaMem_mul hu (aaMem_Gchi0 u) hnegG
  have hdc1 := aaMem_mul hu (aaMem_Gchi1 u) hnegG
  have hcm := aaMem_mul hu (aaMem_4Mm1Pi u) hnegG
  have hcVol : aaMem u (aaPackQR (Bool.casesOn cfg.gHalf ⟨1, 11⟩ ⟨1, 23⟩))
      ((if cfg.gHalf then (1:ℝ)/2 else 1) / 12) := by
    cases cfg.gHalf
    · convert aaMem_packQR u ⟨1, 11⟩ using 1; norm_num [qrVal]
    · convert aaMem_packQR u ⟨1, 23⟩ using 1; norm_num [qrVal]
  have hbS : aaMem u (aaPackQR ⟨62500, 106928⟩) (62500 / 106929 : ℝ) := by
    convert aaMem_packQR u ⟨62500, 106928⟩ using 1; norm_num [qrVal]
  have hbI : aaMem u (aaPackQR ⟨-157500, 106928⟩) (-157500 / 106929 : ℝ) := by
    convert aaMem_packQR u ⟨-157500, 106928⟩ using 1; norm_num [qrVal]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hng0, hdc1, hcm,
    aaMem_packQR u cfg.cB, aaMem_packQR u cfg.cBb, hcVol, hbS, hbI⟩

private theorem evalD4FullAA1Flat_sound (cfg : OxDebtCfg)
    (l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5 : QR) (r : AA6)
    (heval : evalD4FullAA1Flat (packWingDerivAA1Cfg cfg) l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5 = some
      r)
    {x : Fin 6 → ℝ} (hx : (tBox ⟨vec6 l0 l1 l2 l3 l4 l5, vec6 h0 h1 h2 h3 h4 h5⟩).mem x) :
    aaMem (boxU ⟨vec6 l0 l1 l2 l3 l4 l5, vec6 h0 h1 h2 h3 h4 h5⟩ x) r (oxDerivTarget .d4Full cfg x)
      := by
  set b : CBox6 := ⟨vec6 l0 l1 l2 l3 l4 l5, vec6 h0 h1 h2 h3 h4 h5⟩
  set u := boxU b x
  have hu : ∀ i : Fin 6, |u i| ≤ 1 := fun i => (boxU_spec hx i).1
  obtain ⟨hlm0, hlm1, hlm2, hlm3, hlm4, hlm5, hbp, hng0, hdc1, hcm, hcB, _, hcVol, hbS, hbI⟩ :=
    packWingDerivAA1Cfg_sound u cfg hu
  have hy := aaMem_var hx; have hsq := aaMem_sqrVar hx
  have hy0 := hy 0; have hy1 := hy 1; have hy2 := hy 2; have hy3 := hy 3; have hy4 := hy 4; have hy5
    := hy 5
  have hx0 := hsq 0; have hx1 := hsq 1; have hx2 := hsq 2; have hx3 := hsq 3; have hx4 := hsq 4;
    have hx5 := hsq 5
  have ht18 := aaMem_sub (aaMem_add hx1 hx2) hx3
  have ht22 := aaMem_sub (aaMem_add hx0 hx2) hx4
  have ht25 := aaMem_add hx0 hx1
  have ht26 := aaMem_sub ht25 hx5
  have hd31 := aaMem_mul hu (aaMem_scale4 hx0) (aaMem_mul hu hx1 hx2)
  have hD := aaMem_add (aaMem_sub (aaMem_sub (aaMem_sub hd31 (aaMem_mul hu hx0 (aaMem_sqr hu ht18)))
    (aaMem_mul hu hx1 (aaMem_sqr hu ht22))) (aaMem_mul hu hx2 (aaMem_sqr hu ht26)))
    (aaMem_mul hu (aaMem_mul hu ht18 ht22) ht26)
  rw [show 4 * (x 0 * x 0) * (x 1 * x 1 * (x 2 * x 2)) -
      x 0 * x 0 * ((x 1 * x 1 + x 2 * x 2 - x 3 * x 3) * (x 1 * x 1 + x 2 * x 2 - x 3 * x 3)) -
      x 1 * x 1 * ((x 0 * x 0 + x 2 * x 2 - x 4 * x 4) * (x 0 * x 0 + x 2 * x 2 - x 4 * x 4)) -
      x 2 * x 2 * ((x 0 * x 0 + x 1 * x 1 - x 5 * x 5) * (x 0 * x 0 + x 1 * x 1 - x 5 * x 5)) +
      (x 1 * x 1 + x 2 * x 2 - x 3 * x 3) * (x 0 * x 0 + x 2 * x 2 - x 4 * x 4) * (x 0 * x 0 + x 1 *
        x 1 - x 5 * x 5) =
      deltaXY x by unfold deltaXY deltaX; ring] at hD
  have hS := aaMem_add (aaMem_add ht25 hx2) (aaMem_add (aaMem_add hx3 hx4) hx5)
  have hdX1 := aaMem_add (aaMem_mul hu (aaMem_sub hx3 hx5) (aaMem_sub hx0 hx2))
    (aaMem_mul hu hx4 (aaMem_sub (aaMem_sub hS (aaMem_scale2 hx4)) (aaMem_scale3 hx1)))
  rw [show (x 3 * x 3 - x 5 * x 5) * (x 0 * x 0 - x 2 * x 2) +
      x 4 * x 4 * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + (x 3 * x 3 + x 4 * x 4 + x 5 * x 5) -
        2 * (x 4 * x 4) - 3 * (x 1 * x 1)) = dXPartY 1 x by
      simp only [dXPartY]; unfold g4dDX2; ring] at hdX1
  have hdX2 := aaMem_add (aaMem_mul hu (aaMem_sub hx3 hx4) (aaMem_sub hx0 hx1))
    (aaMem_mul hu hx5 (aaMem_sub (aaMem_sub hS (aaMem_scale2 hx5)) (aaMem_scale3 hx2)))
  rw [show (x 3 * x 3 - x 4 * x 4) * (x 0 * x 0 - x 1 * x 1) +
      x 5 * x 5 * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + (x 3 * x 3 + x 4 * x 4 + x 5 * x 5) -
        2 * (x 5 * x 5) - 3 * (x 2 * x 2)) = dXPartY 2 x by
      simp only [dXPartY]; unfold g4dDX3; ring] at hdX2
  have hdX3 := aaMem_add (aaMem_mul hu (aaMem_sub hx4 hx2) (aaMem_sub hx1 hx5))
    (aaMem_mul hu hx0 (aaMem_sub (aaMem_sub hS (aaMem_scale2 hx0)) (aaMem_scale3 hx3)))
  rw [show (x 4 * x 4 - x 2 * x 2) * (x 1 * x 1 - x 5 * x 5) +
      x 0 * x 0 * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + (x 3 * x 3 + x 4 * x 4 + x 5 * x 5) -
        2 * (x 0 * x 0) - 3 * (x 3 * x 3)) = dXPartY 3 x by
      simp only [dXPartY]; unfold deltaX4; ring] at hdX3
  have hdX4 := aaMem_add (aaMem_mul hu (aaMem_sub hx5 hx0) (aaMem_sub hx2 hx3))
    (aaMem_mul hu hx1 (aaMem_sub (aaMem_sub hS (aaMem_scale2 hx1)) (aaMem_scale3 hx4)))
  rw [show (x 5 * x 5 - x 0 * x 0) * (x 2 * x 2 - x 3 * x 3) +
      x 1 * x 1 * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + (x 3 * x 3 + x 4 * x 4 + x 5 * x 5) -
        2 * (x 1 * x 1) - 3 * (x 4 * x 4)) = dXPartY 4 x by
      simp only [dXPartY]; unfold deltaX5; ring] at hdX4
  have hdX5 := aaMem_add (aaMem_mul hu (aaMem_sub hx3 hx1) (aaMem_sub hx0 hx4))
    (aaMem_mul hu hx2 (aaMem_sub (aaMem_sub hS (aaMem_scale2 hx2)) (aaMem_scale3 hx5)))
  rw [show (x 3 * x 3 - x 1 * x 1) * (x 0 * x 0 - x 4 * x 4) +
      x 2 * x 2 * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + (x 3 * x 3 + x 4 * x 4 + x 5 * x 5) -
        2 * (x 2 * x 2) - 3 * (x 5 * x 5)) = dXPartY 5 x by
      simp only [dXPartY]; unfold g4dDX6; ring] at hdX5
  have habA := aaMem_add hy3 hy1; have hacA := aaMem_add hy3 hy2; have hbcA := aaMem_add hy1 hy2
  have hUa := aaMem_mul hu (aaMem_mul hu (aaMem_add habA hy2) (aaMem_sub habA hy2))
    (aaMem_mul hu (aaMem_sub hacA hy1) (aaMem_sub hbcA hy3))
  rw [show (x 3 + x 1 + x 2) * (x 3 + x 1 - x 2) * ((x 3 + x 2 - x 1) * (x 1 + x 2 - x 3)) =
      upsX (x 3 * x 3) (x 1 * x 1) (x 2 * x 2) by rw [upsX_sq_heron]] at hUa
  have habB := aaMem_add hy3 hy4; have hacB := aaMem_add hy3 hy5; have hbcB := aaMem_add hy4 hy5
  have hUb := aaMem_mul hu (aaMem_mul hu (aaMem_add habB hy5) (aaMem_sub habB hy5))
    (aaMem_mul hu (aaMem_sub hacB hy4) (aaMem_sub hbcB hy3))
  rw [show (x 3 + x 4 + x 5) * (x 3 + x 4 - x 5) * ((x 3 + x 5 - x 4) * (x 4 + x 5 - x 3)) =
      upsX (x 3 * x 3) (x 4 * x 4) (x 5 * x 5) by rw [upsX_sq_heron]] at hUb
  unfold evalD4FullAA1Flat at heval; simp only [aaVarAndSqr_eq] at heval
  split at heval
  next invUa invUb sD hiUa hiUb hsD =>
    have hinvUa := (aaMem_invPos hu hiUa hUa).2
    have hinvUb := (aaMem_invPos hu hiUb hUb).2
    have hsDm := (aaMem_sqrtConst hu hsD hD).2
    have hmkC : ∀ (k : Fin 6) (yk : AA6), aaMem u yk (x k) →
        aaMem u (Bool.casesOn (cfg.lmMask k) _ (aaAdd _ (aaMul yk _)))
          (if cfg.lmMask k then (gchi0R + x k * gchi1R) * -(if cfg.gHalf then (1:ℝ)/2 else 1)
           else (4 * mm1 / Real.pi) * -(if cfg.gHalf then (1:ℝ)/2 else 1)) := fun k yk hyk => by
      cases cfg.lmMask k
      · exact hcm
      · simp only [↓reduceIte]
        have h := aaMem_add hng0 (aaMem_mul hu hyk hdc1)
        rwa [show gchi0R * -(if cfg.gHalf then (1:ℝ)/2 else 1) +
            x k * (gchi1R * -(if cfg.gHalf then (1:ℝ)/2 else 1)) =
            (gchi0R + x k * gchi1R) * -(if cfg.gHalf then (1:ℝ)/2 else 1) by ring] at h
    have hc0 := aaMem_add (hmkC 0 _ hy0) hcB
    rw [show (if cfg.lmMask 0 then (gchi0R + x 0 * gchi1R) * -(if cfg.gHalf then (1:ℝ)/2 else 1)
        else (4 * mm1 / Real.pi) * -(if cfg.gHalf then (1:ℝ)/2 else 1)) + (qrVal cfg.cB : ℝ) =
        oxDerivCoef cfg 0 x by unfold oxDerivCoef; simp] at hc0
    rw [← hlm0] at hc0
    have hc1 := hmkC 1 _ hy1
    rw [show (if cfg.lmMask 1 then (gchi0R + x 1 * gchi1R) * -(if cfg.gHalf then (1:ℝ)/2 else 1)
        else (4 * mm1 / Real.pi) * -(if cfg.gHalf then (1:ℝ)/2 else 1)) =
        oxDerivCoef cfg 1 x by unfold oxDerivCoef; simp] at hc1
    rw [← hlm1] at hc1
    have hc2 := hmkC 2 _ hy2
    rw [show (if cfg.lmMask 2 then (gchi0R + x 2 * gchi1R) * -(if cfg.gHalf then (1:ℝ)/2 else 1)
        else (4 * mm1 / Real.pi) * -(if cfg.gHalf then (1:ℝ)/2 else 1)) =
        oxDerivCoef cfg 2 x by unfold oxDerivCoef; simp] at hc2
    rw [← hlm2] at hc2
    have hc3 := hmkC 3 _ hy3
    rw [show (if cfg.lmMask 3 then (gchi0R + x 3 * gchi1R) * -(if cfg.gHalf then (1:ℝ)/2 else 1)
        else (4 * mm1 / Real.pi) * -(if cfg.gHalf then (1:ℝ)/2 else 1)) =
        oxDerivCoef cfg 3 x by unfold oxDerivCoef; simp] at hc3
    rw [← hlm3] at hc3
    have hc4 := hmkC 4 _ hy4
    rw [show (if cfg.lmMask 4 then (gchi0R + x 4 * gchi1R) * -(if cfg.gHalf then (1:ℝ)/2 else 1)
        else (4 * mm1 / Real.pi) * -(if cfg.gHalf then (1:ℝ)/2 else 1)) =
        oxDerivCoef cfg 4 x by unfold oxDerivCoef; simp] at hc4
    rw [← hlm4] at hc4
    have hc5 := hmkC 5 _ hy5
    rw [show (if cfg.lmMask 5 then (gchi0R + x 5 * gchi1R) * -(if cfg.gHalf then (1:ℝ)/2 else 1)
        else (4 * mm1 / Real.pi) * -(if cfg.gHalf then (1:ℝ)/2 else 1)) =
        oxDerivCoef cfg 5 x by unfold oxDerivCoef; simp] at hc5
    rw [← hlm5] at hc5
    have hopp := aaMem_mul hu (aaMem_sub (aaMem_mul hu hc0 hy3) (aaMem_mul hu hc3 hy0)) hy0
    have hnA := aaMem_add
      (aaMem_mul hu (aaMem_mul hu (aaMem_sub (aaMem_mul hu hc1 hy3) (aaMem_mul hu hc3 hy1)) hy1)
        hdX5)
      (aaMem_mul hu (aaMem_mul hu (aaMem_sub (aaMem_mul hu hc2 hy3) (aaMem_mul hu hc3 hy2)) hy2)
        hdX4)
    have hnB := aaMem_add
      (aaMem_mul hu (aaMem_mul hu (aaMem_sub (aaMem_mul hu hc4 hy3) (aaMem_mul hu hc3 hy4)) hy4)
        hdX2)
      (aaMem_mul hu (aaMem_mul hu (aaMem_sub (aaMem_mul hu hc5 hy3) (aaMem_mul hu hc3 hy5)) hy5)
        hdX1)
    have halg4 := aaMem_add (aaMem_mul hu (aaMem_mul hu hy3 hdX3) hcVol)
      (aaMem_scale2 (aaMem_sub (aaMem_sub hopp (aaMem_mul hu hnA hinvUa)) (aaMem_mul hu hnB
        hinvUb)))
    rw [show x 3 * dXPartY 3 x * ((if cfg.gHalf then (1:ℝ)/2 else 1) / 12) +
        2 * ((oxDerivCoef cfg 0 x * x 3 - oxDerivCoef cfg 3 x * x 0) * x 0 -
          ((oxDerivCoef cfg 1 x * x 3 - oxDerivCoef cfg 3 x * x 1) * x 1 * dXPartY 5 x +
           (oxDerivCoef cfg 2 x * x 3 - oxDerivCoef cfg 3 x * x 2) * x 2 * dXPartY 4 x) *
            (upsX (x 3 * x 3) (x 1 * x 1) (x 2 * x 2))⁻¹ -
          ((oxDerivCoef cfg 4 x * x 3 - oxDerivCoef cfg 3 x * x 4) * x 4 * dXPartY 2 x +
           (oxDerivCoef cfg 5 x * x 3 - oxDerivCoef cfg 3 x * x 5) * x 5 * dXPartY 1 x) *
            (upsX (x 3 * x 3) (x 4 * x 4) (x 5 * x 5))⁻¹) =
        oxDerivAlg4 cfg x by unfold oxDerivAlg4; ring] at halg4
    rw [hbp] at heval; unfold oxDerivTarget
    dsimp only [b, vec6] at halg4 hy3
    cases hbc : cfg.hasBump
    · rw [hbc] at heval; injection heval with hr; subst hr
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact halg4
    · rw [hbc] at heval; injection heval with hr; subst hr
      simp only [↓reduceIte]
      have h := aaMem_add halg4 (aaMem_mul hu (aaMem_add (aaMem_mul hu hy3 hbS) hbI) hsDm)
      rwa [show oxDerivAlg4 cfg x + (x 3 * (62500 / 106929) + -157500 / 106929) * Real.sqrt (deltaXY
        x) =
          oxDerivAlg4 cfg x + (x 3 * (1 / 2) - 63 / 50) * (125000 / 106929) * Real.sqrt (deltaXY x)
            by ring] at h
  next => cases heval

private theorem evalD2DerivAA1Flat_sound (cfg : OxDebtCfg)
    (l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5 : QR) (r : AA6)
    (heval : evalD2DerivAA1Flat (packWingDerivAA1Cfg cfg) l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5 = some
      r)
    {x : Fin 6 → ℝ} (hx : (tBox ⟨vec6 l0 l1 l2 l3 l4 l5, vec6 h0 h1 h2 h3 h4 h5⟩).mem x) :
    ∃ v : ℝ, v ≤ oxDerivTarget .d2 cfg x ∧
      aaMem (boxU ⟨vec6 l0 l1 l2 l3 l4 l5, vec6 h0 h1 h2 h3 h4 h5⟩ x) r v := by
  set b : CBox6 := ⟨vec6 l0 l1 l2 l3 l4 l5, vec6 h0 h1 h2 h3 h4 h5⟩
  set u := boxU b x
  have hu : ∀ i : Fin 6, |u i| ≤ 1 := fun i => (boxU_spec hx i).1
  obtain ⟨hlm0, hlm1, hlm2, hlm3, hlm4, hlm5, _, hng0, hdc1, hcm, hcB, hcBb, hcVol, _, _⟩ :=
    packWingDerivAA1Cfg_sound u cfg hu
  have hy := aaMem_var hx; have hsq := aaMem_sqrVar hx
  have hy0 := hy 0; have hy1 := hy 1; have hy2 := hy 2; have hy3 := hy 3; have hy4 := hy 4; have hy5
    := hy 5
  have hx0 := hsq 0; have hx1 := hsq 1; have hx2 := hsq 2; have hx3 := hsq 3; have hx4 := hsq 4;
    have hx5 := hsq 5
  have ht18 := aaMem_sub (aaMem_add hx1 hx2) hx3
  have ht22 := aaMem_sub (aaMem_add hx0 hx2) hx4
  have ht25 := aaMem_add hx0 hx1
  have ht26 := aaMem_sub ht25 hx5
  have hd31 := aaMem_mul hu (aaMem_scale4 hx0) (aaMem_mul hu hx1 hx2)
  have hD := aaMem_add (aaMem_sub (aaMem_sub (aaMem_sub hd31 (aaMem_mul hu hx0 (aaMem_sqr hu ht18)))
    (aaMem_mul hu hx1 (aaMem_sqr hu ht22))) (aaMem_mul hu hx2 (aaMem_sqr hu ht26)))
    (aaMem_mul hu (aaMem_mul hu ht18 ht22) ht26)
  rw [show 4 * (x 0 * x 0) * (x 1 * x 1 * (x 2 * x 2)) -
      x 0 * x 0 * ((x 1 * x 1 + x 2 * x 2 - x 3 * x 3) * (x 1 * x 1 + x 2 * x 2 - x 3 * x 3)) -
      x 1 * x 1 * ((x 0 * x 0 + x 2 * x 2 - x 4 * x 4) * (x 0 * x 0 + x 2 * x 2 - x 4 * x 4)) -
      x 2 * x 2 * ((x 0 * x 0 + x 1 * x 1 - x 5 * x 5) * (x 0 * x 0 + x 1 * x 1 - x 5 * x 5)) +
      (x 1 * x 1 + x 2 * x 2 - x 3 * x 3) * (x 0 * x 0 + x 2 * x 2 - x 4 * x 4) * (x 0 * x 0 + x 1 *
        x 1 - x 5 * x 5) =
      deltaXY x by unfold deltaXY deltaX; ring] at hD
  have hS := aaMem_add (aaMem_add ht25 hx2) (aaMem_add (aaMem_add hx3 hx4) hx5)
  have hdX0 := aaMem_add (aaMem_mul hu (aaMem_sub hx5 hx4) (aaMem_sub hx2 hx1))
    (aaMem_mul hu hx3 (aaMem_sub (aaMem_sub hS (aaMem_scale2 hx3)) (aaMem_scale3 hx0)))
  rw [show (x 5 * x 5 - x 4 * x 4) * (x 2 * x 2 - x 1 * x 1) +
      x 3 * x 3 * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + (x 3 * x 3 + x 4 * x 4 + x 5 * x 5) -
        2 * (x 3 * x 3) - 3 * (x 0 * x 0)) = dXPartY 0 x by
      simp only [dXPartY]; unfold g4dDX1; ring] at hdX0
  have hdX1 := aaMem_add (aaMem_mul hu (aaMem_sub hx3 hx5) (aaMem_sub hx0 hx2))
    (aaMem_mul hu hx4 (aaMem_sub (aaMem_sub hS (aaMem_scale2 hx4)) (aaMem_scale3 hx1)))
  rw [show (x 3 * x 3 - x 5 * x 5) * (x 0 * x 0 - x 2 * x 2) +
      x 4 * x 4 * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + (x 3 * x 3 + x 4 * x 4 + x 5 * x 5) -
        2 * (x 4 * x 4) - 3 * (x 1 * x 1)) = dXPartY 1 x by
      simp only [dXPartY]; unfold g4dDX2; ring] at hdX1
  have hdX2 := aaMem_add (aaMem_mul hu (aaMem_sub hx3 hx4) (aaMem_sub hx0 hx1))
    (aaMem_mul hu hx5 (aaMem_sub (aaMem_sub hS (aaMem_scale2 hx5)) (aaMem_scale3 hx2)))
  rw [show (x 3 * x 3 - x 4 * x 4) * (x 0 * x 0 - x 1 * x 1) +
      x 5 * x 5 * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + (x 3 * x 3 + x 4 * x 4 + x 5 * x 5) -
        2 * (x 5 * x 5) - 3 * (x 2 * x 2)) = dXPartY 2 x by
      simp only [dXPartY]; unfold g4dDX3; ring] at hdX2
  have hdX3 := aaMem_add (aaMem_mul hu (aaMem_sub hx4 hx2) (aaMem_sub hx1 hx5))
    (aaMem_mul hu hx0 (aaMem_sub (aaMem_sub hS (aaMem_scale2 hx0)) (aaMem_scale3 hx3)))
  rw [show (x 4 * x 4 - x 2 * x 2) * (x 1 * x 1 - x 5 * x 5) +
      x 0 * x 0 * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + (x 3 * x 3 + x 4 * x 4 + x 5 * x 5) -
        2 * (x 0 * x 0) - 3 * (x 3 * x 3)) = dXPartY 3 x by
      simp only [dXPartY]; unfold deltaX4; ring] at hdX3
  have hdX4 := aaMem_add (aaMem_mul hu (aaMem_sub hx5 hx0) (aaMem_sub hx2 hx3))
    (aaMem_mul hu hx1 (aaMem_sub (aaMem_sub hS (aaMem_scale2 hx1)) (aaMem_scale3 hx4)))
  rw [show (x 5 * x 5 - x 0 * x 0) * (x 2 * x 2 - x 3 * x 3) +
      x 1 * x 1 * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + (x 3 * x 3 + x 4 * x 4 + x 5 * x 5) -
        2 * (x 1 * x 1) - 3 * (x 4 * x 4)) = deltaX4 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4)
          (x 5 * x 5) (x 3 * x 3) by
      unfold deltaX4; ring] at hdX4
  have hdX5 := aaMem_add (aaMem_mul hu (aaMem_sub hx3 hx1) (aaMem_sub hx0 hx4))
    (aaMem_mul hu hx2 (aaMem_sub (aaMem_sub hS (aaMem_scale2 hx2)) (aaMem_scale3 hx5)))
  rw [show (x 3 * x 3 - x 1 * x 1) * (x 0 * x 0 - x 4 * x 4) +
      x 2 * x 2 * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + (x 3 * x 3 + x 4 * x 4 + x 5 * x 5) -
        2 * (x 2 * x 2) - 3 * (x 5 * x 5)) = dXPartY 5 x by
      simp only [dXPartY]; unfold g4dDX6; ring] at hdX5
  have habA := aaMem_add hy1 hy0; have hacA := aaMem_add hy1 hy5; have hbcA := aaMem_add hy0 hy5
  have hUa := aaMem_mul hu (aaMem_mul hu (aaMem_add habA hy5) (aaMem_sub habA hy5))
    (aaMem_mul hu (aaMem_sub hacA hy0) (aaMem_sub hbcA hy1))
  rw [show (x 1 + x 0 + x 5) * (x 1 + x 0 - x 5) * ((x 1 + x 5 - x 0) * (x 0 + x 5 - x 1)) =
      upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5) by rw [upsX_sq_heron]] at hUa
  have habB := aaMem_add hy1 hy2; have hacB := aaMem_add hy1 hy3; have hbcB := aaMem_add hy2 hy3
  have hUb := aaMem_mul hu (aaMem_mul hu (aaMem_add habB hy3) (aaMem_sub habB hy3))
    (aaMem_mul hu (aaMem_sub hacB hy2) (aaMem_sub hbcB hy1))
  rw [show (x 1 + x 2 + x 3) * (x 1 + x 2 - x 3) * ((x 1 + x 3 - x 2) * (x 2 + x 3 - x 1)) =
      upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3) by rw [upsX_sq_heron]] at hUb
  unfold evalD2DerivAA1Flat at heval; simp only [aaVarAndSqr_eq] at heval
  split at heval
  next invUa invUb sD hiUa hiUb hsD =>
    split at heval
    next invsD invy1 hisD hiy1 =>
      injection heval with hr; subst hr
      have hinvUa := (aaMem_invPos hu hiUa hUa).2
      have hinvUb := (aaMem_invPos hu hiUb hUb).2
      obtain ⟨hD_pos, hsDm⟩ := aaMem_sqrtPos hu hsD hD
      have hinvsD := (aaMem_invPos hu hisD hsDm).2
      obtain ⟨hy1_pos, hinvy1⟩ := aaMem_invPos hu hiy1 hy1
      have h0m : aaMem u (.const (.pos 0) 0) (0 : ℝ) := by simp [aaMem, aaSVal]
      have hhalf : aaMem u (.const (.pos (Nat.shiftLeft 1 55)) 0) ((1 : ℝ) / 2) := by
        simp only [aaMem, aaSVal, abs_le, Nat.cast_zero]
        rw [show Nat.shiftLeft 1 55 = 1 * 2 ^ 55 from Nat.shiftLeft_eq 1 55, aaPS56_R]
        norm_num
      set tVal : ℝ := -deltaX4 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x
        3) *
        ((1 / 2 : ℝ) * ((Real.sqrt (deltaXY x))⁻¹ * (x 1)⁻¹))
      have ht_mem := aaMem_mul hu (aaMem_sub h0m hdX4) (aaMem_mul hu hhalf (aaMem_mul hu hinvsD
        hinvy1))
      rw [show (0 - deltaX4 (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3))
        *
          ((1 / 2 : ℝ) * ((Real.sqrt (deltaXY x))⁻¹ * (x 1)⁻¹)) = tVal by dsimp [tVal]; ring] at
            ht_mem
      obtain ⟨dihHiR, hdih_ge, hdih_mem⟩ := aaMem_dihHi hu ht_mem
      have hdih_eq : Real.pi / 2 + Real.arctan tVal = dihYPerm 1 x := by
        have hD1 : deltaX (x 1 * x 1) (x 2 * x 2) (x 0 * x 0) (x 4 * x 4) (x 5 * x 5) (x 3 * x 3) =
          deltaXY x := by
          unfold deltaXY deltaX; ring
        have hsq_pos : 0 < Real.sqrt (4 * (x 1 * x 1) * deltaXY x) :=
          Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) (mul_pos hy1_pos hy1_pos)) hD_pos)
        have hsq_eq : Real.sqrt (4 * (x 1 * x 1) * deltaXY x) = 2 * x 1 * Real.sqrt (deltaXY x) :=
          by
          rw [show 4 * (x 1 * x 1) * deltaXY x = (2 * x 1) ^ 2 * deltaXY x by ring,
              Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
        have hatn : ∀ {a b : ℝ}, 0 < a → atn2 a b = Real.arctan (b / a) := fun {a b} ha => by
          rw [atn2]; split_ifs with h1 h2 h3
          · rfl
          · rw [show a / b = (b / a)⁻¹ by field_simp, Real.arctan_inv_of_pos (div_pos h2 ha)]; ring
          · have hz : 0 < -(b / a) := by rw [neg_pos]; exact div_neg_of_neg_of_pos h3 ha
            rw [show a / b = -(-(b / a))⁻¹ by field_simp, Real.arctan_neg, Real.arctan_inv_of_pos
              hz,
                show b / a = -(-(b / a)) by ring, Real.arctan_neg]; ring
          · exfalso; have hb0 : b = 0 := by linarith
            simp [hb0] at h1; linarith
        unfold dihYPerm dihY dihXf; rw [hD1, hatn hsq_pos, hsq_eq]
        congr 2; dsimp [tVal]; field_simp [ne_of_gt hy1_pos, ne_of_gt (Real.sqrt_pos.mpr hD_pos)]
      rw [hdih_eq] at hdih_ge
      have hmkC : ∀ (k : Fin 6) (yk : AA6), aaMem u yk (x k) →
          aaMem u (Bool.casesOn (cfg.lmMask k) (packWingDerivAA1Cfg cfg).cm
              (aaAdd (packWingDerivAA1Cfg cfg).ng0 (aaMul yk (packWingDerivAA1Cfg cfg).dc1)))
            (if cfg.lmMask k then (gchi0R + x k * gchi1R) * -(if cfg.gHalf then (1:ℝ)/2 else 1)
             else (4 * mm1 / Real.pi) * -(if cfg.gHalf then (1:ℝ)/2 else 1)) := fun k yk hyk => by
        cases cfg.lmMask k
        · exact hcm
        · simp only [↓reduceIte]
          have h := aaMem_add hng0 (aaMem_mul hu hyk hdc1)
          rwa [show gchi0R * -(if cfg.gHalf then (1:ℝ)/2 else 1) +
              x k * (gchi1R * -(if cfg.gHalf then (1:ℝ)/2 else 1)) =
              (gchi0R + x k * gchi1R) * -(if cfg.gHalf then (1:ℝ)/2 else 1) by ring] at h
      have hc0B := aaMem_add (hmkC 0 _ hy0) hcB
      rw [show (if cfg.lmMask 0 then (gchi0R + x 0 * gchi1R) * -(if cfg.gHalf then (1:ℝ)/2 else 1)
          else (4 * mm1 / Real.pi) * -(if cfg.gHalf then (1:ℝ)/2 else 1)) + (qrVal cfg.cB : ℝ) =
          oxDerivCoef cfg 0 x by unfold oxDerivCoef; simp] at hc0B
      rw [← hlm0] at hc0B
      have hc1 := hmkC 1 _ hy1
      rw [show (if cfg.lmMask 1 then (gchi0R + x 1 * gchi1R) * -(if cfg.gHalf then (1:ℝ)/2 else 1)
          else (4 * mm1 / Real.pi) * -(if cfg.gHalf then (1:ℝ)/2 else 1)) =
          oxDerivCoef cfg 1 x by unfold oxDerivCoef; simp] at hc1
      rw [← hlm1] at hc1
      have hmkCd : ∀ (k : Fin 6) (yk : AA6), k ≠ 0 → aaMem u yk (x k) →
          aaMem u (Bool.casesOn (cfg.lmMask 1 && cfg.lmMask k)
            (aaSub (aaMul (Bool.casesOn (cfg.lmMask k) (packWingDerivAA1Cfg cfg).cm
                (aaAdd (packWingDerivAA1Cfg cfg).ng0 (aaMul yk (packWingDerivAA1Cfg cfg).dc1)))
                (aaVar 1 l1 h1))
              (aaMul (Bool.casesOn (cfg.lmMask 1) (packWingDerivAA1Cfg cfg).cm
                (aaAdd (packWingDerivAA1Cfg cfg).ng0 (aaMul (aaVar 1 l1 h1) (packWingDerivAA1Cfg
                  cfg).dc1)))
                yk))
            (aaMul (packWingDerivAA1Cfg cfg).ng0 (aaSub (aaVar 1 l1 h1) yk)))
            (oxDerivCoef cfg k x * x 1 - oxDerivCoef cfg 1 x * x k) := fun k yk hk hyk => by
        cases hl1 : cfg.lmMask 1 <;> cases hlk : cfg.lmMask k
        · have hck := hmkC k yk hyk; rw [hlk] at hck
          have h := aaMem_sub (aaMem_mul hu hck hy1) (aaMem_mul hu hc1 hyk)
          rw [hlm1, hl1] at h; dsimp only [b, vec6] at h
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h ⊢
          rwa [show ((4 * mm1 / Real.pi) * -(if cfg.gHalf then (1:ℝ)/2 else 1)) * x 1 - oxDerivCoef
            cfg 1 x * x k =
              oxDerivCoef cfg k x * x 1 - oxDerivCoef cfg 1 x * x k by unfold oxDerivCoef; simp [hk,
                hlk, hl1]] at h
        · have hck := hmkC k yk hyk; rw [hlk] at hck
          have h := aaMem_sub (aaMem_mul hu hck hy1) (aaMem_mul hu hc1 hyk)
          rw [hlm1, hl1] at h; dsimp only [b, vec6] at h
          simp only [Bool.false_and, ↓reduceIte] at h ⊢
          rwa [show ((gchi0R + x k * gchi1R) * -(if cfg.gHalf then (1:ℝ)/2 else 1)) * x 1 -
            oxDerivCoef cfg 1 x * x k =
              oxDerivCoef cfg k x * x 1 - oxDerivCoef cfg 1 x * x k by unfold oxDerivCoef; simp [hk,
                hlk, hl1]] at h
        · have hck := hmkC k yk hyk; rw [hlk] at hck
          have h := aaMem_sub (aaMem_mul hu hck hy1) (aaMem_mul hu hc1 hyk)
          rw [hlm1, hl1] at h; dsimp only [b, vec6] at h
          simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h ⊢
          rwa [show ((4 * mm1 / Real.pi) * -(if cfg.gHalf then (1:ℝ)/2 else 1)) * x 1 - oxDerivCoef
            cfg 1 x * x k =
              oxDerivCoef cfg k x * x 1 - oxDerivCoef cfg 1 x * x k by unfold oxDerivCoef; simp [hk,
                hlk, hl1]] at h
        · have h := aaMem_mul hu hng0 (aaMem_sub hy1 hyk)
          dsimp only [b, vec6] at h
          simp only [Bool.and_self]
          rwa [show gchi0R * -(if cfg.gHalf then (1:ℝ)/2 else 1) * (x 1 - x k) =
              oxDerivCoef cfg k x * x 1 - oxDerivCoef cfg 1 x * x k by
              unfold oxDerivCoef; simp [hk, hlk, hl1]; cases cfg.gHalf <;> simp <;> ring] at h
      have hcd0 := aaMem_sub (aaMem_mul hu hc0B hy1) (aaMem_mul hu hc1 hy0)
      have hcd2 := hmkCd 2 _ (by decide) hy2
      have hcd3 := hmkCd 3 _ (by decide) hy3
      have hcd4 := hmkCd 4 _ (by decide) hy4
      have hcd5 := hmkCd 5 _ (by decide) hy5
      rw [← hlm1, ← hlm2] at hcd2; rw [← hlm1, ← hlm3] at hcd3
      rw [← hlm1, ← hlm4] at hcd4; rw [← hlm1, ← hlm5] at hcd5
      have hopp := aaMem_mul hu hcd4 hy4
      have hnA := aaMem_add (aaMem_mul hu (aaMem_mul hu hcd0 hy0) hdX2)
        (aaMem_mul hu (aaMem_mul hu hcd5 hy5) hdX3)
      have hnB := aaMem_add (aaMem_mul hu (aaMem_mul hu hcd2 hy2) hdX0)
        (aaMem_mul hu (aaMem_mul hu hcd3 hy3) hdX5)
      have halg2 := aaMem_add (aaMem_mul hu (aaMem_mul hu hy1 hdX1) hcVol)
        (aaMem_scale2 (aaMem_sub (aaMem_sub hopp (aaMem_mul hu hnA hinvUa)) (aaMem_mul hu hnB
          hinvUb)))
      rw [show x 1 * dXPartY 1 x * ((if cfg.gHalf then (1:ℝ)/2 else 1) / 12) +
          2 * ((oxDerivCoef cfg 4 x * x 1 - oxDerivCoef cfg 1 x * x 4) * x 4 -
            ((oxDerivCoef cfg 0 x * x 1 - oxDerivCoef cfg 1 x * x 0) * x 0 * dXPartY 2 x +
             (oxDerivCoef cfg 5 x * x 1 - oxDerivCoef cfg 1 x * x 5) * x 5 * dXPartY 3 x) *
              (upsX (x 1 * x 1) (x 0 * x 0) (x 5 * x 5))⁻¹ -
            ((oxDerivCoef cfg 2 x * x 1 - oxDerivCoef cfg 1 x * x 2) * x 2 * dXPartY 0 x +
             (oxDerivCoef cfg 3 x * x 1 - oxDerivCoef cfg 1 x * x 3) * x 3 * dXPartY 5 x) *
              (upsX (x 1 * x 1) (x 2 * x 2) (x 3 * x 3))⁻¹) =
          oxDerivAlg2 cfg x by unfold oxDerivAlg2; ring] at halg2
      have htail := aaMem_add hcBb (aaMem_mul hu hdih_mem hdc1)
      refine ⟨oxDerivAlg2 cfg x + ((qrVal cfg.cBb : ℝ) + dihHiR * (gchi1R * -(if cfg.gHalf then
        (1:ℝ)/2 else 1))) * Real.sqrt (deltaXY x), ?_, ?_⟩
      · unfold oxDerivTarget
        have hgc1 : 0 < gchi1R * (if cfg.gHalf then (1 : ℝ) / 2 else 1) := by
          have hg0 : 0 < (if cfg.gHalf then (1 : ℝ) / 2 else 1) := by cases cfg.gHalf <;> norm_num
          have h1 : (0 : ℝ) < gchi1R := by
            have hmg := aaMem_Gchi1 u; simp only [aaGchi1, aaMem, abs_le] at hmg
            have hpos_c : ((942291615 : Nat) : ℝ) < aaSVal (.pos 8968053966779887) := by norm_num
              [aaSVal]
            exact (mul_pos_iff_of_pos_right aaPS56_pos_R).mp (by linarith [hmg.1, hpos_c])
          exact mul_pos h1 hg0
        have hs_nn : 0 ≤ Real.sqrt (deltaXY x) := Real.sqrt_nonneg _
        have hcmp : (qrVal cfg.cBb : ℝ) + dihHiR * (gchi1R * -(if cfg.gHalf then (1:ℝ)/2 else 1)) ≤
            (qrVal cfg.cBb : ℝ) - dihYPerm 1 x * (gchi1R * (if cfg.gHalf then (1:ℝ)/2 else 1)) := by
              nlinarith
        nlinarith
      · exact aaMem_add halg2 (aaMem_mul hu htail hsDm)
    next => cases heval
  next => cases heval

/-! ## 3. `WingSplitTree` Soundness Theorems -/

private theorem wing_mem_split_left {l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5 mid : QR}
    {y : Fin 6 → ℝ} (hy : (tBox ⟨vec6 l0 l1 l2 l3 l4 l5, vec6 h0 h1 h2 h3 h4 h5⟩).mem y) :
    (y 0 ≤ (qrVal mid : ℝ) → (tBox ⟨vec6 l0 l1 l2 l3 l4 l5, vec6 mid h1 h2 h3 h4 h5⟩).mem y) ∧
    (y 1 ≤ (qrVal mid : ℝ) → (tBox ⟨vec6 l0 l1 l2 l3 l4 l5, vec6 h0 mid h2 h3 h4 h5⟩).mem y) ∧
    (y 2 ≤ (qrVal mid : ℝ) → (tBox ⟨vec6 l0 l1 l2 l3 l4 l5, vec6 h0 h1 mid h3 h4 h5⟩).mem y) ∧
    (y 3 ≤ (qrVal mid : ℝ) → (tBox ⟨vec6 l0 l1 l2 l3 l4 l5, vec6 h0 h1 h2 mid h4 h5⟩).mem y) ∧
    (y 4 ≤ (qrVal mid : ℝ) → (tBox ⟨vec6 l0 l1 l2 l3 l4 l5, vec6 h0 h1 h2 h3 mid h5⟩).mem y) ∧
    (y 5 ≤ (qrVal mid : ℝ) → (tBox ⟨vec6 l0 l1 l2 l3 l4 l5, vec6 h0 h1 h2 h3 h4 mid⟩).mem y) :=
  ⟨fun h j => by have hj := hy j; fin_cases j <;> first | exact hj | exact ⟨hj.1, h⟩,
   fun h j => by have hj := hy j; fin_cases j <;> first | exact hj | exact ⟨hj.1, h⟩,
   fun h j => by have hj := hy j; fin_cases j <;> first | exact hj | exact ⟨hj.1, h⟩,
   fun h j => by have hj := hy j; fin_cases j <;> first | exact hj | exact ⟨hj.1, h⟩,
   fun h j => by have hj := hy j; fin_cases j <;> first | exact hj | exact ⟨hj.1, h⟩,
   fun h j => by have hj := hy j; fin_cases j <;> first | exact hj | exact ⟨hj.1, h⟩⟩

private theorem wing_mem_split_right {l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5 mid : QR}
    {y : Fin 6 → ℝ} (hy : (tBox ⟨vec6 l0 l1 l2 l3 l4 l5, vec6 h0 h1 h2 h3 h4 h5⟩).mem y) :
    ((qrVal mid : ℝ) ≤ y 0 → (tBox ⟨vec6 mid l1 l2 l3 l4 l5, vec6 h0 h1 h2 h3 h4 h5⟩).mem y) ∧
    ((qrVal mid : ℝ) ≤ y 1 → (tBox ⟨vec6 l0 mid l2 l3 l4 l5, vec6 h0 h1 h2 h3 h4 h5⟩).mem y) ∧
    ((qrVal mid : ℝ) ≤ y 2 → (tBox ⟨vec6 l0 l1 mid l3 l4 l5, vec6 h0 h1 h2 h3 h4 h5⟩).mem y) ∧
    ((qrVal mid : ℝ) ≤ y 3 → (tBox ⟨vec6 l0 l1 l2 mid l4 l5, vec6 h0 h1 h2 h3 h4 h5⟩).mem y) ∧
    ((qrVal mid : ℝ) ≤ y 4 → (tBox ⟨vec6 l0 l1 l2 l3 mid l5, vec6 h0 h1 h2 h3 h4 h5⟩).mem y) ∧
    ((qrVal mid : ℝ) ≤ y 5 → (tBox ⟨vec6 l0 l1 l2 l3 l4 mid, vec6 h0 h1 h2 h3 h4 h5⟩).mem y) :=
  ⟨fun h j => by have hj := hy j; fin_cases j <;> first | exact hj | exact ⟨h, hj.2⟩,
   fun h j => by have hj := hy j; fin_cases j <;> first | exact hj | exact ⟨h, hj.2⟩,
   fun h j => by have hj := hy j; fin_cases j <;> first | exact hj | exact ⟨h, hj.2⟩,
   fun h j => by have hj := hy j; fin_cases j <;> first | exact hj | exact ⟨h, hj.2⟩,
   fun h j => by have hj := hy j; fin_cases j <;> first | exact hj | exact ⟨h, hj.2⟩,
   fun h j => by have hj := hy j; fin_cases j <;> first | exact hj | exact ⟨h, hj.2⟩⟩

private theorem checkD4FullTreeAux_sound (cfg : OxDebtCfg) (t : WingSplitTree) :
    ∀ (l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5 : QR),
      checkD4FullTreeAux (packWingDerivAA1Cfg cfg) t l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5 = true →
      ∀ x, (tBox ⟨vec6 l0 l1 l2 l3 l4 l5, vec6 h0 h1 h2 h3 h4 h5⟩).mem x →
        0 < oxDerivTarget .d4Full cfg x := by
  induction t with
  | leaf =>
      intro l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5 hchk x hx
      unfold checkD4FullTreeAux at hchk
      cases hr : evalD4FullAA1Flat (packWingDerivAA1Cfg cfg) l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
        with
      | none => rw [hr] at hchk; cases hchk
      | some r =>
          rw [hr] at hchk
          exact aaPosB_pos (fun i => (boxU_spec hx i).1)
            (evalD4FullAA1Flat_sound cfg l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5 r hr hx) hchk
  | node dim mid tl tr ihl ihr =>
      intro l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5 hchk x hx
      unfold checkD4FullTreeAux at hchk
      match dim with
      | 0 => simp only [Bool.and_eq_true] at hchk; exact (le_total (x 0) (qrVal mid : ℝ)).elim (fun
        h => ihl _ _ _ _ _ _ _ _ _ _ _ _ hchk.1 x ((wing_mem_split_left hx).1 h)) (fun h => ihr _ _
        _ _ _ _ _ _ _ _ _ _ hchk.2 x ((wing_mem_split_right hx).1 h))
      | 1 => simp only [Bool.and_eq_true] at hchk; exact (le_total (x 1) (qrVal mid : ℝ)).elim (fun
        h => ihl _ _ _ _ _ _ _ _ _ _ _ _ hchk.1 x ((wing_mem_split_left hx).2.1 h)) (fun h => ihr _
        _ _ _ _ _ _ _ _ _ _ _ hchk.2 x ((wing_mem_split_right hx).2.1 h))
      | 2 => simp only [Bool.and_eq_true] at hchk; exact (le_total (x 2) (qrVal mid : ℝ)).elim (fun
        h => ihl _ _ _ _ _ _ _ _ _ _ _ _ hchk.1 x ((wing_mem_split_left hx).2.2.1 h)) (fun h => ihr
        _ _ _ _ _ _ _ _ _ _ _ _ hchk.2 x ((wing_mem_split_right hx).2.2.1 h))
      | 3 => simp only [Bool.and_eq_true] at hchk; exact (le_total (x 3) (qrVal mid : ℝ)).elim (fun
        h => ihl _ _ _ _ _ _ _ _ _ _ _ _ hchk.1 x ((wing_mem_split_left hx).2.2.2.1 h)) (fun h =>
        ihr _ _ _ _ _ _ _ _ _ _ _ _ hchk.2 x ((wing_mem_split_right hx).2.2.2.1 h))
      | 4 => simp only [Bool.and_eq_true] at hchk; exact (le_total (x 4) (qrVal mid : ℝ)).elim (fun
        h => ihl _ _ _ _ _ _ _ _ _ _ _ _ hchk.1 x ((wing_mem_split_left hx).2.2.2.2.1 h)) (fun h =>
        ihr _ _ _ _ _ _ _ _ _ _ _ _ hchk.2 x ((wing_mem_split_right hx).2.2.2.2.1 h))
      | _ + 5 => simp only [Bool.and_eq_true] at hchk; exact (le_total (x 5) (qrVal mid : ℝ)).elim
        (fun h => ihl _ _ _ _ _ _ _ _ _ _ _ _ hchk.1 x ((wing_mem_split_left hx).2.2.2.2.2 h)) (fun
        h => ihr _ _ _ _ _ _ _ _ _ _ _ _ hchk.2 x ((wing_mem_split_right hx).2.2.2.2.2 h))

private theorem checkD2DerivTreeAux_sound (cfg : OxDebtCfg) (t : WingSplitTree) :
    ∀ (l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5 : QR),
      checkD2DerivTreeAux (packWingDerivAA1Cfg cfg) t l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5 = true →
      ∀ x, (tBox ⟨vec6 l0 l1 l2 l3 l4 l5, vec6 h0 h1 h2 h3 h4 h5⟩).mem x →
        0 < oxDerivTarget .d2 cfg x := by
  induction t with
  | leaf =>
      intro l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5 hchk x hx
      unfold checkD2DerivTreeAux at hchk
      cases hr : evalD2DerivAA1Flat (packWingDerivAA1Cfg cfg) l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
        with
      | none => rw [hr] at hchk; cases hchk
      | some r =>
          rw [hr] at hchk
          obtain ⟨v, hle, hmem⟩ := evalD2DerivAA1Flat_sound cfg l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5
            r hr hx
          exact lt_of_lt_of_le (aaPosB_pos (fun i => (boxU_spec hx i).1) hmem hchk) hle
  | node dim mid tl tr ihl ihr =>
      intro l0 l1 l2 l3 l4 l5 h0 h1 h2 h3 h4 h5 hchk x hx
      unfold checkD2DerivTreeAux at hchk
      match dim with
      | 0 => simp only [Bool.and_eq_true] at hchk; exact (le_total (x 0) (qrVal mid : ℝ)).elim (fun
        h => ihl _ _ _ _ _ _ _ _ _ _ _ _ hchk.1 x ((wing_mem_split_left hx).1 h)) (fun h => ihr _ _
        _ _ _ _ _ _ _ _ _ _ hchk.2 x ((wing_mem_split_right hx).1 h))
      | 1 => simp only [Bool.and_eq_true] at hchk; exact (le_total (x 1) (qrVal mid : ℝ)).elim (fun
        h => ihl _ _ _ _ _ _ _ _ _ _ _ _ hchk.1 x ((wing_mem_split_left hx).2.1 h)) (fun h => ihr _
        _ _ _ _ _ _ _ _ _ _ _ hchk.2 x ((wing_mem_split_right hx).2.1 h))
      | 2 => simp only [Bool.and_eq_true] at hchk; exact (le_total (x 2) (qrVal mid : ℝ)).elim (fun
        h => ihl _ _ _ _ _ _ _ _ _ _ _ _ hchk.1 x ((wing_mem_split_left hx).2.2.1 h)) (fun h => ihr
        _ _ _ _ _ _ _ _ _ _ _ _ hchk.2 x ((wing_mem_split_right hx).2.2.1 h))
      | 3 => simp only [Bool.and_eq_true] at hchk; exact (le_total (x 3) (qrVal mid : ℝ)).elim (fun
        h => ihl _ _ _ _ _ _ _ _ _ _ _ _ hchk.1 x ((wing_mem_split_left hx).2.2.2.1 h)) (fun h =>
        ihr _ _ _ _ _ _ _ _ _ _ _ _ hchk.2 x ((wing_mem_split_right hx).2.2.2.1 h))
      | 4 => simp only [Bool.and_eq_true] at hchk; exact (le_total (x 4) (qrVal mid : ℝ)).elim (fun
        h => ihl _ _ _ _ _ _ _ _ _ _ _ _ hchk.1 x ((wing_mem_split_left hx).2.2.2.2.1 h)) (fun h =>
        ihr _ _ _ _ _ _ _ _ _ _ _ _ hchk.2 x ((wing_mem_split_right hx).2.2.2.2.1 h))
      | _ + 5 => simp only [Bool.and_eq_true] at hchk; exact (le_total (x 5) (qrVal mid : ℝ)).elim
        (fun h => ihl _ _ _ _ _ _ _ _ _ _ _ _ hchk.1 x ((wing_mem_split_left hx).2.2.2.2.2 h)) (fun
        h => ihr _ _ _ _ _ _ _ _ _ _ _ _ hchk.2 x ((wing_mem_split_right hx).2.2.2.2.2 h))

theorem oxD4Full_pos_of_aa1_tree (cfg : OxDebtCfg) (root : CBox6) (t : WingSplitTree)
    (htree : checkD4FullTree cfg t root = true) :
    ∀ x, (tBox root).mem x → 0 < oxDerivTarget .d4Full cfg x := by
  have hb_eq : (⟨vec6 (root.lo 0) (root.lo 1) (root.lo 2) (root.lo 3) (root.lo 4) (root.lo 5),
                 vec6 (root.hi 0) (root.hi 1) (root.hi 2) (root.hi 3) (root.hi 4) (root.hi 5)⟩ :
                   CBox6) = root := by
    cases root; congr 1 <;> (funext i; fin_cases i <;> rfl)
  intro x hx; rw [← hb_eq] at hx
  exact checkD4FullTreeAux_sound cfg t _ _ _ _ _ _ _ _ _ _ _ _ htree x hx

theorem oxD2Deriv_pos_of_aa1_tree (cfg : OxDebtCfg) (root : CBox6) (t : WingSplitTree)
    (htree : checkD2DerivTree cfg t root = true) :
    ∀ x, (tBox root).mem x → 0 < oxDerivTarget .d2 cfg x := by
  have hb_eq : (⟨vec6 (root.lo 0) (root.lo 1) (root.lo 2) (root.lo 3) (root.lo 4) (root.lo 5),
                 vec6 (root.hi 0) (root.hi 1) (root.hi 2) (root.hi 3) (root.hi 4) (root.hi 5)⟩ :
                   CBox6) = root := by
    cases root; congr 1 <;> (funext i; fin_cases i <;> rfl)
  intro x hx; rw [← hb_eq] at hx
  exact checkD2DerivTreeAux_sound cfg t _ _ _ _ _ _ _ _ _ _ _ _ htree x hx

end Kepler.Nli.OxCompact.Masters
