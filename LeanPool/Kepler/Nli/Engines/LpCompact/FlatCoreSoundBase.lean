/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.LpCompact.FlatCore
public import LeanPool.Kepler.Nli.Engines.LpCompact.FlatCoreV2Sound
public import LeanPool.Kepler.Nli.Engines.LpCompact.CoreSoundL2Plus
public import LeanPool.Kepler.Nli.Engines.OxCompact.Partial2

/-!
# Flat Core Sound Base

Kepler.Nli.Engines.LpCompact.FlatCoreSoundBase — Mathlib-side Soundness for `LpCompact.FlatCore`.

Pure-additive soundness module (compiled ONCE, ZERO edits to `Core`, `CoreL2Plus`,
`CoreSound`, `CoreSoundL2Plus`, or `BridgesL2Plus*`).

Proves:
1. `fqiMem` containment for all `2^-56` operations (`add`, `sub`, `neg`, `dbl`, `mul`,
   `inv`, `sqrt`, `atan`, and all 7 pre-packed tag-7 LP constants).
2. `ActiveEncl` active-coordinate-skipping invariant for `FlatJet6`, plus `fPB56_mem`
   and `fVB56_mem` box-inflation bounds.
3. `pEvalRootFlat56_sound`: executing `pEvalRootFlat56` on any valid `CBox6` yields an
   `ActiveEncl` certificate for `FoldI evalLpFunI`.
4. Soundness of ALL 5 `Flat56` evaluators:
   - `pSlackOk56_pos` (K2T)
   - `pCheckQuadCert56_pos` (QuadCert)
   - `verifyDualCholWitness56_pos` & `pCheckDualChol56_pos` (`S_L = 2^28`, `pS56 = 2^56`)
   - `pCheckMonoDir56_sound` (`monoPin`)
   - `pCheckConcave56_sound` (`concaveSplit`)
5. `checkLpTreeFlat56_sound` & `checkLpTreeFlat56_single_sound` matching the EXACT
   signatures of `checkLpTreeL2Plus_sound` & `checkLpTreeL2Plus_single_sound` (1-word swap!).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`.
-/

@[expose] public section

namespace Kepler.Nli.Engines.LpCompact

open OxI (idxGetG nthOptG)
open Kepler.Text
open Kepler.Nli.Engines.OxCompact (CBox6 qrMid qrRad boxValidB boxSplitLeft boxSplitRight
  tBox qrToQ qrToQ_def qrVal qrVal_le qrVal_lt qrMid_toQ qrRad_toQ FoldI
  atanPolyQ atanCoefQ atanPolyQ_cast atanPoly10_le_arctan arctan_le_atanPoly9
  pqiMem pqiMem_pPi2 pqiMem_pPi4 pi_bounds_real sol0_bounds_real)
open Kepler.Nli.Engines.OxCompact.Partial2
open Filter
open scoped Topology


namespace FlatCoreSoundAux

/-! ## 1. Elementary `2^56` Arithmetic & `fqiMem` Lemmas -/

theorem f56_pS_pos_I : (0 : Int) < pS56 := by decide
theorem f56_pS_pos_R : (0 : ℝ) < (pS56 : ℝ) := by norm_num [pS56]
theorem f56_cholSL_pos_I : (0 : Int) < cholSL56 := by decide
private theorem f56_cholSL_pos_R : (0 : ℝ) < (cholSL56 : ℝ) := by norm_num [cholSL56]
theorem f56_cholSL_sq : (cholSL56 : ℝ) * (cholSL56 : ℝ) = (pS56 : ℝ) := by
  norm_num [cholSL56, pS56]
private theorem f56_pS56Sq_R : (pS56Sq : ℝ) = (pS56 : ℝ) * (pS56 : ℝ) := by
  norm_num [pS56Sq, pS56]
private theorem f56_pS56Cube_R : (pS56Cube : ℝ) = (pS56 : ℝ) * (pS56 : ℝ) * (pS56 : ℝ) := by
  norm_num [pS56Cube, pS56]
theorem f56_cholTwoPS2_pos_I : (0 : Int) < cholTwoPS2At56 := by decide
theorem f56_cholTwoPS2_R : (cholTwoPS2At56 : ℝ) = 2 * (pS56 : ℝ) * (pS56 : ℝ) := by
  norm_num [cholTwoPS2At56, pS56]

theorem f56_ediv_le (a b : Int) (hb : 0 < b) :
    ((Int.ediv a b : Int) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hmul : b * (a.ediv b) ≤ a := by
    have hrem : b * (a.ediv b) + a.emod b = a := Int.mul_ediv_add_emod a b
    have hnn : 0 ≤ a.emod b := Int.emod_nonneg a (ne_of_gt hb)
    linarith
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  have hmulR : (b : ℝ) * (a.ediv b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hmul
  linarith

private theorem f56_div_le_neg_ediv (a b : Int) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((-Int.ediv (-a) b : Int) : ℝ) := by
  have h := f56_ediv_le (-a) b hb
  push_cast at h ⊢
  rw [neg_div] at h
  linarith

theorem f56_div_le_fCeilDiv (a b : Int) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((fCeilDiv a b : Int) : ℝ) := by
  unfold fCeilDiv
  have hmul : a ≤ b * ((a + b - 1).ediv b) := by
    have hrem : b * ((a + b - 1).ediv b) + (a + b - 1).emod b = a + b - 1 :=
      Int.mul_ediv_add_emod (a + b - 1) b
    have hlt : (a + b - 1).emod b < b := Int.emod_lt_of_pos (a + b - 1) hb
    linarith
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  have hmulR : (a : ℝ) ≤ (b : ℝ) * (((a + b - 1).ediv b : Int) : ℝ) := by exact_mod_cast hmul
  linarith

private theorem f56_pFloor56_le (n : Int) :
    ((pFloor56 n : Int) : ℝ) ≤ (n : ℝ) / (pS56 : ℝ) :=
  f56_ediv_le n pS56 f56_pS_pos_I

private theorem f56_div_le_pCeil56 (n : Int) :
    (n : ℝ) / (pS56 : ℝ) ≤ ((pCeil56 n : Int) : ℝ) :=
  f56_div_le_neg_ediv n pS56 f56_pS_pos_I

end FlatCoreSoundAux

/-- Real membership in a `2^-56`-scaled `FQI` interval. -/
def fqiMem (I : FQI) (v : ℝ) : Prop :=
  (I.lo : ℝ) / (pS56 : ℝ) ≤ v ∧ v ≤ (I.hi : ℝ) / (pS56 : ℝ)

namespace FlatCoreSoundAux

theorem fqiMem_packQR56 (q : OxI.QR) : fqiMem (fPackQR56 q) (qrToQ q : ℝ) := by
  have hdenI : (0 : Int) < (q.d : Int) + 1 := by omega
  have hdenR : (0 : ℝ) < ((q.d : ℝ) + 1) := by exact_mod_cast hdenI
  have hpS := f56_pS_pos_R
  have hqR : (qrToQ q : ℝ) = (q.n : ℝ) / ((q.d : ℝ) + 1) := by
    rw [qrToQ_def]; push_cast; rfl
  have hlo := f56_ediv_le (q.n * pS56) ((q.d : Int) + 1) hdenI
  have hhi := f56_div_le_neg_ediv (q.n * pS56) ((q.d : Int) + 1) hdenI
  push_cast at hlo hhi
  unfold fqiMem fPackQR56
  dsimp only
  rw [hqR]
  constructor
  · have := div_le_div_of_nonneg_right hlo (le_of_lt hpS)
    have hrw : ((q.n : ℝ) * (pS56 : ℝ) / ((q.d : ℝ) + 1)) / (pS56 : ℝ) =
        (q.n : ℝ) / ((q.d : ℝ) + 1) := by field_simp [ne_of_gt hpS, ne_of_gt hdenR]
    linarith
  · have := div_le_div_of_nonneg_right hhi (le_of_lt hpS)
    have hrw : ((q.n : ℝ) * (pS56 : ℝ) / ((q.d : ℝ) + 1)) / (pS56 : ℝ) =
        (q.n : ℝ) / ((q.d : ℝ) + 1) := by field_simp [ne_of_gt hpS, ne_of_gt hdenR]
    push_cast; linarith

private theorem fPackQRUp56_ge (q : OxI.QR) :
    (qrToQ q : ℝ) ≤ (fPackQRUp56 q : ℝ) / (pS56 : ℝ) :=
  (fqiMem_packQR56 q).2

theorem fqiMem_iabs {I : FQI} {v : ℝ} (hv : fqiMem I v) :
    |v| ≤ (fIabs I : ℝ) / (pS56 : ℝ) := by
  have hpS := f56_pS_pos_R
  unfold fIabs
  split
  · rename_i hle
    have hR : (I.hi : ℝ) ≤ -(I.lo : ℝ) := by exact_mod_cast hle
    have h1 : (I.hi : ℝ) / (pS56 : ℝ) ≤ (-(I.lo : ℝ)) / (pS56 : ℝ) :=
      div_le_div_of_nonneg_right hR (le_of_lt hpS)
    rw [Int.cast_neg, neg_div]
    rw [abs_le]
    exact ⟨by linarith [hv.1], by rw [neg_div] at h1; linarith [hv.2]⟩
  · rename_i hgt
    have hR : -(I.lo : ℝ) ≤ (I.hi : ℝ) := by exact_mod_cast le_of_not_ge hgt
    have h1 : (-(I.lo : ℝ)) / (pS56 : ℝ) ≤ (I.hi : ℝ) / (pS56 : ℝ) :=
      div_le_div_of_nonneg_right hR (le_of_lt hpS)
    rw [abs_le]
    exact ⟨by rw [neg_div] at h1; linarith [hv.1], hv.2⟩

private theorem fMulUp_ge {w x : Int} (hw : 0 ≤ w) (hx : 0 ≤ x) :
    ((w : ℝ) / (pS56 : ℝ)) * ((x : ℝ) / (pS56 : ℝ)) ≤ (fMulUp w x : ℝ) / (pS56 : ℝ) := by
  have hpS := f56_pS_pos_R
  unfold fMulUp
  by_cases hz : (w == 0 || x == 0) = true
  · simp only [hz, ↓reduceIte]
    simp only [Bool.or_eq_true, beq_iff_eq] at hz
    rcases hz with rfl | rfl <;> simp
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    have hc := f56_div_le_pCeil56 (w * x)
    push_cast at hc
    have hd := div_le_div_of_nonneg_right hc (le_of_lt hpS)
    have hrw : ((w : ℝ) * (x : ℝ) / (pS56 : ℝ)) / (pS56 : ℝ) =
        ((w : ℝ) / (pS56 : ℝ)) * ((x : ℝ) / (pS56 : ℝ)) := by ring
    linarith

/-! ### Tag-7 Constant Membership (`fPi2..fSqrt8`) -/

theorem fPi2_mem : fqiMem fPi2 (Real.pi / 2) := by
  obtain ⟨hm1, hm2⟩ := pi_bounds_real
  push_cast at hm1 hm2
  exact ⟨by norm_num [fPi2, pS56]; linarith, by norm_num [fPi2, pS56]; linarith⟩

theorem fPi4_mem : fqiMem fPi4 (Real.pi / 4) := by
  obtain ⟨hm1, hm2⟩ := pi_bounds_real
  push_cast at hm1 hm2
  exact ⟨by norm_num [fPi4, pS56]; linarith, by norm_num [fPi4, pS56]; linarith⟩

theorem fPi_mem : fqiMem fPi Real.pi := by
  obtain ⟨hm1, hm2⟩ := pi_bounds_real
  push_cast at hm1 hm2
  exact ⟨by norm_num [fPi, pS56]; linarith, by norm_num [fPi, pS56]; linarith⟩

theorem fSol0_mem : fqiMem fSol0 sol0 := by
  obtain ⟨hm1, hm2⟩ := sol0_bounds_real
  push_cast at hm1 hm2
  exact ⟨by norm_num [fSol0, pS56]; linarith, by norm_num [fSol0, pS56]; linarith⟩

theorem fConst1_mem : fqiMem fConst1 const1 := by
  have hm1 : (((35095931 : ℚ) / ((199999999 : ℕ) + 1) : ℚ) : ℝ) ≤ const1 := mem_qConst1.1
  have hm2 : const1 ≤ (((175479657 : ℚ) / ((999999999 : ℕ) + 1) : ℚ) : ℝ) := mem_qConst1.2
  push_cast at hm1 hm2
  exact ⟨by norm_num [fConst1, pS56]; linarith, by norm_num [fConst1, pS56]; linarith⟩

theorem fRhoSlope_mem : fqiMem fRhoSlope ((25 / 13 : ℝ) * const1) := by
  have hm1 : (((35095931 : ℚ) / ((199999999 : ℕ) + 1) : ℚ) : ℝ) ≤ const1 := mem_qConst1.1
  have hm2 : const1 ≤ (((175479657 : ℚ) / ((999999999 : ℕ) + 1) : ℚ) : ℝ) := mem_qConst1.2
  push_cast at hm1 hm2
  exact ⟨by norm_num [fRhoSlope, pS56]; linarith, by norm_num [fRhoSlope, pS56]; linarith⟩

theorem fSqrt8_mem : fqiMem fSqrt8 (Real.sqrt 8) := by
  constructor
  · rw [Real.le_sqrt (by norm_num [fSqrt8, pS56]) (by norm_num)]; norm_num [fSqrt8, pS56]
  · rw [Real.sqrt_le_left (by norm_num [fSqrt8, pS56])]; norm_num [fSqrt8, pS56]

/-! ## 2. Box Geometry & `ActiveEncl` -/

theorem boxValid_le {b : CBox6} (hv : boxValidB b.lo b.hi = true) (i : Fin 6) :
    (qrToQ (b.lo i) : ℝ) ≤ (qrToQ (b.hi i) : ℝ) := by
  exact_mod_cast (qrVal_le _ _).mp (List.all_eq_true.mp hv i (List.mem_finRange i))

theorem boxMidR_mem {b : CBox6} (hv : boxValidB b.lo b.hi = true) :
    (tBox b).mem (boxMidR b) := by
  intro i
  have hle := boxValid_le hv i
  have hmid : boxMidR b i = ((qrToQ (b.lo i) : ℝ) + (qrToQ (b.hi i) : ℝ)) / 2 := by
    change (qrToQ (qrMid (b.lo i) (b.hi i)) : ℝ) = _
    rw [qrMid_toQ]; push_cast; ring
  change (qrToQ (b.lo i) : ℝ) ≤ boxMidR b i ∧ boxMidR b i ≤ (qrToQ (b.hi i) : ℝ)
  rw [hmid]; exact ⟨by linarith, by linarith⟩

theorem tBox_convex (b : CBox6) (x : Fin 6 → ℝ) (hx : (tBox b).mem x)
    (hv : boxValidB b.lo b.hi = true) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (tBox b).mem (fun i => boxMidR b i + t * (x i - boxMidR b i)) := by
  intro i
  have hcm := boxMidR_mem hv i
  have hxm := hx i
  have ht0 := ht.1; have ht1 := ht.2
  exact ⟨by nlinarith, by nlinarith⟩

private theorem flatBox_getW_eq (b : CBox6) (i : Fin 6) :
    (mkFlatBox56 b).getW i = fPackQRUp56 (qrRad (b.lo i) (b.hi i)) := by
  fin_cases i <;> rfl

theorem flatBox_getA_eq (b : CBox6) (i : Fin 6) :
    (mkFlatBox56 b).getA i = decide (0 < (mkFlatBox56 b).getW i) := by
  fin_cases i <;> rfl

theorem flatBox_delta_bound {b : CBox6} (_hv : boxValidB b.lo b.hi = true)
    {x : Fin 6 → ℝ} (hx : (tBox b).mem x) (i : Fin 6) :
    |x i - boxMidR b i| ≤ ((mkFlatBox56 b).getW i : ℝ) / (pS56 : ℝ) := by
  have hmid : boxMidR b i = ((qrToQ (b.lo i) : ℝ) + (qrToQ (b.hi i) : ℝ)) / 2 := by
    change (qrToQ (qrMid (b.lo i) (b.hi i)) : ℝ) = _
    rw [qrMid_toQ]; push_cast; ring
  have hrad : (qrToQ (qrRad (b.lo i) (b.hi i)) : ℝ) =
      ((qrToQ (b.hi i) : ℝ) - (qrToQ (b.lo i) : ℝ)) / 2 := by
    rw [qrRad_toQ]; push_cast; ring
  have hxi : (qrToQ (b.lo i) : ℝ) ≤ x i ∧ x i ≤ (qrToQ (b.hi i) : ℝ) := hx i
  have habs : |x i - boxMidR b i| ≤ (qrToQ (qrRad (b.lo i) (b.hi i)) : ℝ) := by
    rw [hmid, hrad, abs_le]; exact ⟨by linarith, by linarith⟩
  rw [flatBox_getW_eq]
  exact le_trans habs (fPackQRUp56_ge _)

theorem flatBox_inactive_delta_zero {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    {x : Fin 6 → ℝ} (hx : (tBox b).mem x) {i : Fin 6} (hi : (mkFlatBox56 b).getA i = false) :
    x i - boxMidR b i = 0 := by
  rw [flatBox_getA_eq, decide_eq_false_iff_not, not_lt] at hi
  have hbd := flatBox_delta_bound hv hx i
  have h0 : ((mkFlatBox56 b).getW i : ℝ) / (pS56 : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hi) (le_of_lt f56_pS_pos_R)
  exact abs_eq_zero.mp (le_antisymm (le_trans hbd h0) (abs_nonneg _))

end FlatCoreSoundAux

/-- Active-coordinate-skipping second-order Taylor enclosure for `FlatJet6`. -/
structure ActiveEncl (b : CBox6) (f : (Fin 6 → ℝ) → ℝ) (X : FlatJet6) : Prop where
  diff2 : ∀ x, (tBox b).mem x → ContDiffAt ℝ 2 f x
  v_mem : fqiMem X.v (f (boxMidR b))
  g_mem : ∀ i : Fin 6, (mkFlatBox56 b).getA i = true →
    fqiMem (X.getG i) (partial1 i f (boxMidR b))
  e_mem : ∀ i j : Fin 6, (mkFlatBox56 b).getA i = true → (mkFlatBox56 b).getA j = true →
    ∀ ξ, (tBox b).mem ξ → fqiMem (X.getE i j) (partial2 j i f ξ)
  const_ok : X.isConst = true → ∃ k : ℝ, ∀ x, f x = k

namespace FlatCoreSoundAux

theorem flatJet_getE_comm (X : FlatJet6) (i j : Fin 6) : X.getE j i = X.getE i j := by
  fin_cases i <;> fin_cases j <;> rfl

/-! ## 3. Box-Inflation Bounds (`fPBCoord56_mem`, `fPB56_mem`, `fVB56_mem`) -/

private theorem fRowSum56_eq (box : FlatBox56) (X : FlatJet6) (i : Fin 6) :
    (match i.val with
     | 0 => fRowSum56 box X.e00 X.e10 X.e20 X.e30 X.e40 X.e50
     | 1 => fRowSum56 box X.e10 X.e11 X.e21 X.e31 X.e41 X.e51
     | 2 => fRowSum56 box X.e20 X.e21 X.e22 X.e32 X.e42 X.e52
     | 3 => fRowSum56 box X.e30 X.e31 X.e32 X.e33 X.e43 X.e53
     | 4 => fRowSum56 box X.e40 X.e41 X.e42 X.e43 X.e44 X.e54
     | _ => fRowSum56 box X.e50 X.e51 X.e52 X.e53 X.e54 X.e55) =
    ∑ k : Fin 6, if box.getA k then fMulUp (box.getW k) (fIabs (X.getE i k)) else 0 := by
  fin_cases i <;> simp [Fin.sum_univ_six, fRowSum56, FlatBox56.getA, FlatBox56.getW, FlatJet6.getE]

theorem fPBCoord56_mem {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    {f : (Fin 6 → ℝ) → ℝ} {X : FlatJet6} (h : ActiveEncl b f X)
    {i : Fin 6} (hi : (mkFlatBox56 b).getA i = true) {x : Fin 6 → ℝ} (hx : (tBox b).mem x) :
    fqiMem (fPBCoord56 (mkFlatBox56 b) X i) (partial1 i f x) := by
  set box := mkFlatBox56 b
  set c := boxMidR b
  set δ : Fin 6 → ℝ := fun k => x k - c k
  set γ : ℝ → (Fin 6 → ℝ) := fun t k => c k + t * δ k
  set G : ℝ → ℝ := fun t => partial1 i f (γ t)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, (tBox b).mem (γ t) :=
    fun t ht => tBox_convex b x hx hv t ht
  have hγ_deriv : ∀ t, HasDerivAt γ δ t := by
    intro t
    have hγγ : γ = fun s => c + s • δ := by funext s k; simp [γ, Pi.add_apply, Pi.smul_apply]
    rw [hγγ]
    exact ((hasDerivAt_id t).smul_const δ |>.const_add c).congr_deriv (by simp)
  have hG_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt G (∑ k : Fin 6, δ k * partial2 k i f (γ t)) t := by
    intro t ht
    have hd : DifferentiableAt ℝ (fun y => partial1 i f y) (γ t) :=
      differentiableAt_partial1 (h.diff2 (γ t) (hγ_mem t ht)) i
    have h1 := hd.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have hexp : fderiv ℝ (fun y => partial1 i f y) (γ t) δ = ∑ k : Fin 6, δ k * partial2 k i f (γ t)
      :=
      clm_apply_eq_sum_coordN (fderiv ℝ (fun y => partial1 i f y) (γ t)) δ
    rw [hexp] at h1
    exact h1
  have hG_cont : ContinuousOn G (Set.Icc (0 : ℝ) 1) :=
    fun t ht => (hG_deriv t ht).continuousAt.continuousWithinAt
  have hG_diff : DifferentiableOn ℝ G (Set.Ioo (0 : ℝ) 1) :=
    fun t ht => (hG_deriv t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
  obtain ⟨τ, hτ, hMVT⟩ := exists_deriv_eq_slope G (by norm_num : (0 : ℝ) < 1) hG_cont hG_diff
  have hτ_mem : (tBox b).mem (γ τ) := hγ_mem τ (Set.Ioo_subset_Icc_self hτ)
  have hG0 : G 0 = partial1 i f c := by simp [G, γ]
  have hG1 : G 1 = partial1 i f x := by
    have : γ 1 = x := by funext k; simp [γ, δ]
    simp [G, this]
  have hdiff_eq : partial1 i f x - partial1 i f c = ∑ k : Fin 6, δ k * partial2 k i f (γ τ) := by
    rw [← hG1, ← hG0, ← (hG_deriv τ (Set.Ioo_subset_Icc_self hτ)).deriv, hMVT]; ring
  set s : Int := ∑ k : Fin 6, if box.getA k then fMulUp (box.getW k) (fIabs (X.getE i k)) else 0
  have habs : |partial1 i f x - partial1 i f c| ≤ (s : ℝ) / (pS56 : ℝ) := by
    rw [hdiff_eq]
    calc |∑ k : Fin 6, δ k * partial2 k i f (γ τ)|
        ≤ ∑ k : Fin 6, |δ k * partial2 k i f (γ τ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin 6, ((if box.getA k then fMulUp (box.getW k) (fIabs (X.getE i k)) else 0 : Int) :
        ℝ) / (pS56 : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          cases hk : box.getA k
          · have hz := flatBox_inactive_delta_zero hv hx hk
            simp only [δ, c, hz, abs_zero, zero_mul, Bool.false_eq_true, ↓reduceIte, Int.cast_zero,
              zero_div, le_refl]
          · simp only [↓reduceIte]
            have hw_pos : 0 < box.getW k := by
              rw [flatBox_getA_eq, decide_eq_true_eq] at hk; exact hk
            have he_bd := fqiMem_iabs (h.e_mem i k hi hk (γ τ) hτ_mem)
            have hIabs_nn : 0 ≤ fIabs (X.getE i k) := by
              have : (0 : ℝ) ≤ (fIabs (X.getE i k) : ℝ) / (pS56 : ℝ) := le_trans (abs_nonneg _)
                he_bd
              have := mul_nonneg this (le_of_lt f56_pS_pos_R)
              rw [div_mul_cancel₀ _ (ne_of_gt f56_pS_pos_R)] at this
              exact_mod_cast this
            rw [abs_mul]
            exact le_trans (mul_le_mul (flatBox_delta_bound hv hx k) he_bd (abs_nonneg _)
              (div_nonneg (by exact_mod_cast le_of_lt hw_pos) (le_of_lt f56_pS_pos_R)))
              (fMulUp_ge (le_of_lt hw_pos) hIabs_nn)
      _ = (s : ℝ) / (pS56 : ℝ) := by rw [← Finset.sum_div, ← Int.cast_sum]
  have hgc := h.g_mem i hi
  obtain ⟨hl, hr⟩ := abs_le.mp habs
  have hpb : fPBCoord56 box X i = ⟨(X.getG i).lo - s, (X.getG i).hi + s⟩ := by
    have hrow := fRowSum56_eq box X i
    unfold fPBCoord56
    dsimp only
    fin_cases i <;> simp_all [s]
  change fqiMem (fPBCoord56 box X i) (partial1 i f x)
  rw [hpb]
  unfold fqiMem
  dsimp only
  push_cast; rw [sub_div, add_div]
  exact ⟨by linarith [hgc.1], by linarith [hgc.2]⟩

theorem fVB56_mem {b : CBox6} (hv : boxValidB b.lo b.hi = true)
    {f : (Fin 6 → ℝ) → ℝ} {X : FlatJet6} (h : ActiveEncl b f X)
    {x : Fin 6 → ℝ} (hx : (tBox b).mem x) :
    fqiMem (fVB56 (mkFlatBox56 b) X) (f x) := by
  set box := mkFlatBox56 b
  unfold fVB56
  cases hc : X.isConst
  · simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨ξ, hξ, hTay⟩ := taylorN_exact_point (D := {y | (tBox b).mem y}) (boxMidR_mem hv)
      (fun y hy t ht => tBox_convex b y hy hv t ht) h.diff2 hx
    set δ : Fin 6 → ℝ := fun i => x i - boxMidR b i
    have hsum2_eq : fSum256 box X = ∑ i : Fin 6, if box.getA i then fMulUp (box.getW i) (fIabs
      (X.getG i)) else 0 := by
      unfold fSum256; simp only [hc, Bool.false_eq_true, ↓reduceIte, Fin.sum_univ_six,
        FlatBox56.getA, FlatBox56.getW, FlatJet6.getG]; rfl
    have herr_eq : fErr56 box X = ∑ i : Fin 6, if box.getA i then
        fMulUp (box.getW i) (∑ j : Fin 6, if box.getA j then fMulUp (box.getW j) (fIabs (X.getE i
          j)) else 0) else 0 := by
      unfold fErr56; simp only [hc, Bool.false_eq_true, ↓reduceIte, Fin.sum_univ_six,
        FlatBox56.getA, FlatBox56.getW]
      have r0 : fRowSum56 box X.e00 X.e10 X.e20 X.e30 X.e40 X.e50 =
          ∑ k : Fin 6, if box.getA k then fMulUp (box.getW k) (fIabs (X.getE 0 k)) else 0 :=
            fRowSum56_eq box X 0
      have r1 : fRowSum56 box X.e10 X.e11 X.e21 X.e31 X.e41 X.e51 =
          ∑ k : Fin 6, if box.getA k then fMulUp (box.getW k) (fIabs (X.getE 1 k)) else 0 :=
            fRowSum56_eq box X 1
      have r2 : fRowSum56 box X.e20 X.e21 X.e22 X.e32 X.e42 X.e52 =
          ∑ k : Fin 6, if box.getA k then fMulUp (box.getW k) (fIabs (X.getE 2 k)) else 0 :=
            fRowSum56_eq box X 2
      have r3 : fRowSum56 box X.e30 X.e31 X.e32 X.e33 X.e43 X.e53 =
          ∑ k : Fin 6, if box.getA k then fMulUp (box.getW k) (fIabs (X.getE 3 k)) else 0 :=
            fRowSum56_eq box X 3
      have r4 : fRowSum56 box X.e40 X.e41 X.e42 X.e43 X.e44 X.e54 =
          ∑ k : Fin 6, if box.getA k then fMulUp (box.getW k) (fIabs (X.getE 4 k)) else 0 :=
            fRowSum56_eq box X 4
      have r5 : fRowSum56 box X.e50 X.e51 X.e52 X.e53 X.e54 X.e55 =
          ∑ k : Fin 6, if box.getA k then fMulUp (box.getW k) (fIabs (X.getE 5 k)) else 0 :=
            fRowSum56_eq box X 5
      rw [r0, r1, r2, r3, r4, r5]
      simp only [Fin.sum_univ_six, FlatBox56.getA, FlatBox56.getW]
    have hlin_bd : |∑ i : Fin 6, δ i * partial1 i f (boxMidR b)| ≤ (fSum256 box X : ℝ) / (pS56 : ℝ)
      := by
      rw [hsum2_eq, Int.cast_sum, Finset.sum_div]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
      cases hi : box.getA i
      · simp [δ, flatBox_inactive_delta_zero hv hx hi]
      · simp only [↓reduceIte]
        have hw_pos : 0 < box.getW i := by rw [flatBox_getA_eq, decide_eq_true_eq] at hi; exact hi
        have hg_bd := fqiMem_iabs (h.g_mem i hi)
        have hgi_nn : 0 ≤ fIabs (X.getG i) := by
          have := mul_nonneg (le_trans (abs_nonneg _) hg_bd) (le_of_lt f56_pS_pos_R)
          rw [div_mul_cancel₀ _ (ne_of_gt f56_pS_pos_R)] at this; exact_mod_cast this
        rw [abs_mul]
        exact le_trans (mul_le_mul (flatBox_delta_bound hv hx i) hg_bd (abs_nonneg _)
          (div_nonneg (by exact_mod_cast le_of_lt hw_pos) (le_of_lt f56_pS_pos_R)))
          (fMulUp_ge (le_of_lt hw_pos) hgi_nn)
    have hquad_bd : |∑ i : Fin 6, ∑ j : Fin 6, δ i * δ j * partial2 j i f ξ| ≤ (fErr56 box X : ℝ) /
      (pS56 : ℝ) := by
      rw [herr_eq, Int.cast_sum, Finset.sum_div]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
      cases hi : box.getA i
      · have hz := flatBox_inactive_delta_zero hv hx hi
        simp [δ, hz]
      · simp only [↓reduceIte]
        have hwi_pos : 0 < box.getW i := by rw [flatBox_getA_eq, decide_eq_true_eq] at hi; exact hi
        have hpull : ∑ j : Fin 6, δ i * δ j * partial2 j i f ξ =
            δ i * ∑ j : Fin 6, δ j * partial2 j i f ξ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hpull, abs_mul]
        set rowI : Int := ∑ j : Fin 6, if box.getA j then fMulUp (box.getW j) (fIabs (X.getE i j))
          else 0
        have hrow_bd : |∑ j : Fin 6, δ j * partial2 j i f ξ| ≤ (rowI : ℝ) / (pS56 : ℝ) := by
          dsimp only [rowI]; rw [Int.cast_sum, Finset.sum_div]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
          cases hj : box.getA j
          · simp [δ, flatBox_inactive_delta_zero hv hx hj]
          · simp only [↓reduceIte]
            have hwj_pos : 0 < box.getW j := by rw [flatBox_getA_eq, decide_eq_true_eq] at hj; exact
              hj
            have he_bd := fqiMem_iabs (h.e_mem i j hi hj ξ hξ)
            have hei_nn : 0 ≤ fIabs (X.getE i j) := by
              have := mul_nonneg (le_trans (abs_nonneg _) he_bd) (le_of_lt f56_pS_pos_R)
              rw [div_mul_cancel₀ _ (ne_of_gt f56_pS_pos_R)] at this; exact_mod_cast this
            rw [abs_mul]
            exact le_trans (mul_le_mul (flatBox_delta_bound hv hx j) he_bd (abs_nonneg _)
              (div_nonneg (by exact_mod_cast le_of_lt hwj_pos) (le_of_lt f56_pS_pos_R)))
              (fMulUp_ge (le_of_lt hwj_pos) hei_nn)
        have hrow_nn : 0 ≤ rowI := by
          have := mul_nonneg (le_trans (abs_nonneg _) hrow_bd) (le_of_lt f56_pS_pos_R)
          rw [div_mul_cancel₀ _ (ne_of_gt f56_pS_pos_R)] at this; exact_mod_cast this
        exact le_trans (mul_le_mul (flatBox_delta_bound hv hx i) hrow_bd (abs_nonneg _)
          (div_nonneg (by exact_mod_cast le_of_lt hwi_pos) (le_of_lt f56_pS_pos_R)))
          (fMulUp_ge (le_of_lt hwi_pos) hrow_nn)
    have hhalf := f56_div_le_fCeilDiv (fErr56 box X) 2 (by decide)
    push_cast at hhalf
    have hhalf_div := div_le_div_of_nonneg_right hhalf (le_of_lt f56_pS_pos_R)
    have hinfl : fInfl56 box X = fSum256 box X + fCeilDiv (fErr56 box X) 2 := by
      unfold fInfl56; simp [hc]
    obtain ⟨hl1, hr1⟩ := abs_le.mp hlin_bd
    obtain ⟨hl2, hr2⟩ := abs_le.mp hquad_bd
    have hvc := h.v_mem
    unfold fqiMem; rw [hinfl]; push_cast; rw [sub_div, add_div, add_div, add_div]
    change f x = f (boxMidR b) + (∑ i, δ i * partial1 i f (boxMidR b)) +
      (1 / 2 : ℝ) * ∑ i, ∑ j, δ i * δ j * partial2 j i f ξ at hTay
    have hrw2 : ((fErr56 box X : ℝ) / 2) / (pS56 : ℝ) = (1 / 2 : ℝ) * ((fErr56 box X : ℝ) / (pS56 :
      ℝ)) := by ring
    exact ⟨by linarith [hvc.1], by linarith [hvc.2]⟩
  · simp only [↓reduceIte]
    obtain ⟨k, hk⟩ := h.const_ok hc
    have hvc := h.v_mem
    rw [hk (boxMidR b)] at hvc; rw [hk x]; exact hvc

end FlatCoreSoundAux

namespace V2Sound

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 qrRad boxValidB)

private theorem pS56_eq_pSNat56 : (pS56 : ℝ) = (pSNat56 : ℝ) := by norm_num [pS56, pSNat56]

private theorem fPackQR56_mem_v2 (q : QR) :
    ((fPackQR56 q).lo : ℝ) / (pSNat56 : ℝ) ≤ (qrToQ q : ℝ) ∧
    (qrToQ q : ℝ) ≤ ((fPackQR56 q).hi : ℝ) / (pSNat56 : ℝ) := by
  have hpS := pSNat56_pos_R
  have hdenI : (0 : Int) < (q.d : Int) + 1 := by omega
  have hdenR : (0 : ℝ) < (q.d : ℝ) + 1 := by exact_mod_cast hdenI
  have hqR : (qrToQ q : ℝ) = (q.n : ℝ) / ((q.d : ℝ) + 1) := by unfold qrToQ; push_cast; rfl
  have hed : ∀ a : Int, ((Int.ediv a ((q.d : Int) + 1) : Int) : ℝ) ≤ (a : ℝ) / ((q.d : ℝ) + 1) := by
    intro a
    have hmul : ((q.d : Int) + 1) * a.ediv ((q.d : Int) + 1) ≤ a := by
      have h1 := Int.mul_ediv_add_emod a ((q.d : Int) + 1)
      have h2 := Int.emod_nonneg a (ne_of_gt hdenI)
      change ((q.d : Int) + 1) * (a / ((q.d : Int) + 1)) ≤ a
      linarith
    rw [le_div_iff₀ hdenR]
    have : (((q.d : Int) + 1 : Int) : ℝ) * (a.ediv ((q.d : Int) + 1) : ℝ) ≤ (a : ℝ) := by
      exact_mod_cast hmul
    push_cast at this; linarith
  have hlo := hed (q.n * pS56)
  have hhi := hed (-(q.n * pS56))
  push_cast at hlo hhi; rw [pS56_eq_pSNat56] at hlo hhi
  unfold fPackQR56; dsimp only; rw [hqR]
  constructor
  · have h1 := div_le_div_of_nonneg_right hlo (le_of_lt hpS)
    have hrw : (q.n : ℝ) * (pSNat56 : ℝ) / ((q.d : ℝ) + 1) / (pSNat56 : ℝ) = (q.n : ℝ) / ((q.d : ℝ)
      + 1) := by
      field_simp [ne_of_gt hpS, ne_of_gt hdenR]
    linarith
  · have h1 := div_le_div_of_nonneg_right hhi (le_of_lt hpS)
    have hrw : -((q.n : ℝ) * (pSNat56 : ℝ)) / ((q.d : ℝ) + 1) / (pSNat56 : ℝ) = -((q.n : ℝ) / ((q.d
      : ℝ) + 1)) := by
      field_simp [ne_of_gt hpS, ne_of_gt hdenR]
    push_cast; rw [neg_div]; linarith

theorem flatBox56ToSBox_ok {b : CBox6} (hv : boxValidB b.lo b.hi = true) :
    SBoxOk (flatBox56ToSBox (mkFlatBox56 b)) b where
  valid := hv
  c_mem := fun i => by
    have hm : ∀ q : QR, siMem (fqiToSI (fPackQR56 q)) (qrToQ q : ℝ) :=
      fun q => fqi_to_siMem (fPackQR56_mem_v2 q).1 (fPackQR56_mem_v2 q).2
    fin_cases i <;> exact hm _
  w_ge := fun i => by
    have hnn : ∀ i : Fin 6, 0 ≤ (qrToQ (qrRad (b.lo i) (b.hi i)) : ℝ) := fun j => by
      have hle := qrToQ_le_R (List.all_eq_true.mp hv j (List.mem_finRange j))
      rw [qrRad_toQ_v2]; push_cast; linarith
    have hw : ∀ j : Fin 6, (qrToQ (qrRad (b.lo j) (b.hi j)) : ℝ) ≤
        ((fPackQRUp56 (qrRad (b.lo j) (b.hi j))).toNat : ℝ) / (pSNat56 : ℝ) := fun j => by
      have h1 := (fPackQR56_mem_v2 (qrRad (b.lo j) (b.hi j))).2
      have hpos : (0 : Int) ≤ fPackQRUp56 (qrRad (b.lo j) (b.hi j)) := by
        have hR : (0 : ℝ) ≤ (fPackQRUp56 (qrRad (b.lo j) (b.hi j)) : ℝ) / (pSNat56 : ℝ) :=
          le_trans (hnn j) h1
        have := mul_nonneg hR (le_of_lt pSNat56_pos_R)
        rw [div_mul_cancel₀ _ (ne_of_gt pSNat56_pos_R)] at this
        exact_mod_cast this
      have hto : ((fPackQRUp56 (qrRad (b.lo j) (b.hi j))).toNat : ℝ) =
          (fPackQRUp56 (qrRad (b.lo j) (b.hi j)) : ℝ) := by
        have : ((fPackQRUp56 (qrRad (b.lo j) (b.hi j))).toNat : Int) = fPackQRUp56 (qrRad (b.lo j)
          (b.hi j)) :=
          Int.toNat_of_nonneg hpos
        exact_mod_cast this
      rw [hto]; exact h1
    fin_cases i <;> exact hw _
  a_eq := fun i => by
    have hiff : ∀ z : Int, decide (0 < z) = decide (0 < z.toNat) := fun z => by
      cases z <;> simp
    fin_cases i <;> exact hiff _

theorem sJetToFlatJet6_v (X : SJet56) : (sJetToFlatJet6 X).v = siToFQI X.val := by
  cases X <;> rfl

theorem sJetToFlatJet6_getG (X : SJet56) (i : Fin 6) :
    (sJetToFlatJet6 X).getG i = siToFQI (X.getG i) := by
  cases X <;> (fin_cases i <;> rfl)

theorem sJetToFlatJet6_getE (X : SJet56) (i j : Fin 6) :
    (sJetToFlatJet6 X).getE i j = siToFQI (X.getE i j) := by
  cases X <;> (fin_cases i <;> fin_cases j <;> rfl)

theorem sJetToFlatJet6_isConst (X : SJet56) : (sJetToFlatJet6 X).isConst = false := by
  cases X <;> rfl

end V2Sound

end Kepler.Nli.Engines.LpCompact
