/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.AnalyticBase56.Core
public import LeanPool.Kepler.Nli.Engines.LpCompact.FlatCoreV2Sound
public import Mathlib.Tactic.Ring

/-! # Interval enclosures for values and gradients -/

@[expose] public section

namespace Kepler.Nli.Engines.AnalyticBase56

open OxI
open Kepler.Nli.Engines.OxCompact (CBox6 qrMid qrRad boxValidB)
open Kepler.Nli.Engines.OxCompact.Partial2
open Kepler.Nli.Engines.LpCompact
open Kepler.Nli.Engines.LpCompact.V2Sound
open Filter
open scoped Topology BigOperators

/-! ## 1. Common Helpers & `AEncl` / `J3Encl` Invariants -/

theorem opt_some {α β : Type} {o : Option α} {f : α → Option β} {y : β}
    (h : Option.casesOn o none f = some y) : ∃ x, o = some x ∧ f x = some y := by
  cases o with | none => cases h | some x => exact ⟨x, rfl, h⟩

theorem fin6_cases (i : Fin 6) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by
  fin_cases i <;> simp

theorem bool_casesOn_eq_ite {α : Type} (c : Bool) (f t : α) :
    Bool.casesOn c f t = if c then t else f := by
  cases c <;> rfl

theorem option_casesOn_eq_match {α β : Type} (o : Option α) (n : β) (s : α → β) :
    Option.casesOn o n s = match o with | none => n | some a => s a := by
  cases o <;> rfl

theorem qrToQ_real (q : QR) : (V2Sound.qrToQ q : ℝ) = (q.n : ℝ) / ((q.d + 1 : Nat) : ℝ) := by
  unfold V2Sound.qrToQ; push_cast; rfl

structure AEncl (b : CBox6) (f : (Fin 6 → ℝ) → ℝ) (A : AJ) : Prop where
  valid : boxValidB b.lo b.hi = true
  diff2 : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 f x
  v_mem : siMem A.v (f (boxMidV2 b))
  g_mem : ∀ i : Fin 6, siMem (fgGet A.g i) (partial1 i f (boxMidV2 b))
  e_mem : ∀ i j : Fin 6, ∀ ξ, boxMemV2 b ξ → siMem (fhGet A.h i j) (partial2 j i f ξ)

structure J3Encl (b : CBox6) (i0 i1 i2 : Fin 6) (f : (Fin 6 → ℝ) → ℝ) (J : J3) : Prop where
  valid : boxValidB b.lo b.hi = true
  diff2 : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 f x
  dep1 : ∀ x, boxMemV2 b x → ∀ k, k ≠ i0 → k ≠ i1 → k ≠ i2 → partial1 k f x = 0
  dep2 : ∀ x, boxMemV2 b x → ∀ i j, (i ≠ i0 ∧ i ≠ i1 ∧ i ≠ i2) ∨ (j ≠ i0 ∧ j ≠ i1 ∧ j ≠ i2) →
    partial2 j i f x = 0
  v_mem : siMem J.v (f (boxMidV2 b))
  ga_mem : siMem J.ga (partial1 i0 f (boxMidV2 b))
  gb_mem : siMem J.gb (partial1 i1 f (boxMidV2 b))
  gc_mem : siMem J.gc (partial1 i2 f (boxMidV2 b))
  haa_mem : ∀ ξ, boxMemV2 b ξ → siMem J.haa (partial2 i0 i0 f ξ)
  hba_mem : ∀ ξ, boxMemV2 b ξ → siMem J.hba (partial2 i0 i1 f ξ)
  hbb_mem : ∀ ξ, boxMemV2 b ξ → siMem J.hbb (partial2 i1 i1 f ξ)
  hca_mem : ∀ ξ, boxMemV2 b ξ → siMem J.hca (partial2 i0 i2 f ξ)
  hcb_mem : ∀ ξ, boxMemV2 b ξ → siMem J.hcb (partial2 i1 i2 f ξ)
  hcc_mem : ∀ ξ, boxMemV2 b ξ → siMem J.hcc (partial2 i2 i2 f ξ)

theorem fhGet_comm (h : FH) (i j : Fin 6) : fhGet h j i = fhGet h i j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem AEncl.mid_mem {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ} (h : AEncl b f A) :
    boxMemV2 b (boxMidV2 b) :=
  sBoxOk_mid_mem (mkSBox56_ok h.valid)

theorem AEncl.toSActiveEncl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ} (h : AEncl b f A) :
    SActiveEncl (mkSBox56 b) b f (ajToSJet (mkSBox56 b) A) where
  diff2 := h.diff2
  v_mem := h.v_mem
  g_mem := fun i _ => by
    have hg := h.g_mem i
    fin_cases i <;> simpa [ajToSJet, SJet56.getG, SVec6.get, fgGet] using hg
  e_mem := fun i j hi hj ξ hξ => by
    have he := h.e_mem i j ξ hξ
    fin_cases i <;> fin_cases j <;>
      (simp only [SBoxA.get] at hi hj
       simp only [ajToSJet, SJet56.getE, SHess6.get, fhGet,
         hi, hj, ↓reduceIte, Option.getD_some] at he ⊢; exact he)
  const_ok := fun _ hc => by cases hc
  lin_ok := fun _ _ hc => by cases hc
  hess_rows := fun _ _ _ hc => by
    injection hc with _ _ he; subst he
    exact ⟨fun ha3 => by simp [ha3], fun ha4 => by simp [ha4], fun ha5 => by simp [ha5]⟩

/-! ## 2. Exact `SI` Kernel Bridges & Algebraic Lemmas -/

theorem siOne_mem : siMem siOne 1 := by
  simpa [siOne, siOne56, pSNat56] using siMem_one

theorem siTwo_mem : siMem siTwo 2 := by
  simp only [siTwo, siMem]; constructor <;> norm_num [pSNat56]

theorem siMem_addK {I J : SI} {x y : ℝ} (hx : siMem I x) (hy : siMem J y) :
    siMem (siAddK I J) (x + y) := by rw [siAddK_eq]; exact siMem_add hx hy

theorem siMem_subK {I J : SI} {x y : ℝ} (hx : siMem I x) (hy : siMem J y) :
    siMem (siSubK I J) (x - y) := by rw [siSubK_eq]; exact siMem_sub hx hy

theorem siMem_negK {I : SI} {x : ℝ} (hx : siMem I x) :
    siMem (siNegK I) (-x) := by rw [siNegK_eq]; exact siMem_neg hx

theorem siMem_dblK {I : SI} {x : ℝ} (hx : siMem I x) :
    siMem (siDblK I) (x + x) := by rw [siDblK_eq]; exact siMem_dbl hx

theorem siMem_mul56K {I J : SI} {x y : ℝ} (hx : siMem I x) (hy : siMem J y) :
    siMem (siMul56K I J) (x * y) := by rw [siMul56K_eq]; exact siMem_mul56 hx hy

theorem siMem_packQR56K (q : QR) : siMem (siPackQR56K q) (V2Sound.qrToQ q : ℝ) := by
  rw [siPackQR56K_eq]; exact siMem_packQR56 q

theorem siMem_dbl' {I : SI} {v : ℝ} (h : siMem I v) : siMem (siDbl I) (2 * v) := by
  have h1 := siMem_dbl h; rwa [show v + v = 2 * v by ring] at h1

theorem siMem_quad' {I : SI} {v : ℝ} (h : siMem I v) : siMem (siDbl (siDbl I)) (4 * v) := by
  have h1 := siMem_dbl' (siMem_dbl' h); rwa [show 2 * (2 * v) = 4 * v by ring] at h1

theorem siMem_oct' {I : SI} {v : ℝ} (h : siMem I v) : siMem (siDbl (siDbl (siDbl I))) (8 * v) := by
  have h1 := siMem_dbl' (siMem_quad' h); rwa [show 2 * (4 * v) = 8 * v by ring] at h1

theorem siAdd_zero_l (I : SI) : siAdd .zero I = I := rfl
theorem siAdd_zero_r (I : SI) : siAdd I .zero = I := by cases I <;> rfl
theorem siMul56_zero_l (I : SI) : siMul56 .zero I = .zero := rfl
theorem siMul56_zero_r (I : SI) : siMul56 I .zero = .zero := by cases I <;> rfl

theorem siAdd_comm (a b : SI) : siAdd a b = siAdd b a := by
  cases a <;> cases b <;> simp [siAdd, siAddP, siAddN, siAddM, Nat.add_comm]

theorem siMul56_comm (a b : SI) : siMul56 a b = siMul56 b a := by
  cases a <;> cases b <;> simp [siMul56, siMulP56, siMulN56, siMulM56, Nat.mul_comm]
  split_ifs <;> congr 1 <;> omega

def siLoI : SI → Int
  | .zero => 0 | .pos a _ => a | .neg a _ => -(a : Int) | .mix a _ => -(a : Int)
def siHiI : SI → Int
  | .zero => 0 | .pos _ b => b | .neg _ b => -(b : Int) | .mix _ b => b
def siValidI (I : SI) : Prop := siLoI I ≤ siHiI I

theorem siMem_iff_loHi (I : SI) (v : ℝ) :
    siMem I v ↔ ((siLoI I : ℝ) / (pSNat56 : ℝ) ≤ v ∧ v ≤ (siHiI I : ℝ) / (pSNat56 : ℝ)) := by
  cases I with
  | zero =>
    have hp : (0 : ℝ) < (pSNat56 : ℝ) := pSNat56_pos_R
    simp only [siMem, siLoI, siHiI, Int.cast_zero, zero_div]
    constructor
    · intro hv; subst hv; exact ⟨le_rfl, le_rfl⟩
    · intro ⟨h1, h2⟩; linarith
  | pos _ _ | neg _ _ | mix _ _ => simp [siMem, siLoI, siHiI]

theorem siValid_of_siMem {I : SI} {v : ℝ} (h : siMem I v) : siValidI I := by
  rw [siMem_iff_loHi] at h
  have hle : (siLoI I : ℝ) ≤ (siHiI I : ℝ) := by
    have := le_trans h.1 h.2; rw [div_le_div_iff_of_pos_right pSNat56_pos_R] at this; exact this
  exact_mod_cast hle

theorem siLoHi_add (I J : SI) (hI : siValidI I) (hJ : siValidI J) :
    siValidI (siAdd I J) ∧ siLoI (siAdd I J) = siLoI I + siLoI J ∧ siHiI (siAdd I J) = siHiI I +
      siHiI J := by
  cases I <;> cases J <;> simp only [siAdd, siAddP, siAddN, siAddM] at * <;>
    (try split_ifs) <;> simp only [siValidI, siLoI, siHiI] at hI hJ ⊢ <;> omega

theorem siLoHi_dbl (I : SI) :
    siLoI (siDbl I) = siLoI I + siLoI I ∧ siHiI (siDbl I) = siHiI I + siHiI I := by
  cases I <;> simp only [siDbl, siLoI, siHiI] <;> omega

theorem siMem_reassoc_dbl {X Y : SI} (hX : siValidI X) (hY : siValidI Y) {v : ℝ}
    (h : siMem (siAdd X (siAdd Y X)) v) : siMem (siAdd Y (siDbl X)) v := by
  obtain ⟨hYX, hloYX, hhiYX⟩ := siLoHi_add Y X hY hX
  obtain ⟨_, hloL, hhiL⟩ := siLoHi_add X (siAdd Y X) hX hYX
  obtain ⟨hloD, hhiD⟩ := siLoHi_dbl X
  have hDX : siValidI (siDbl X) := by unfold siValidI at hX ⊢; omega
  obtain ⟨_, hloR, hhiR⟩ := siLoHi_add Y (siDbl X) hY hDX
  rw [siMem_iff_loHi] at h ⊢
  rw [hloR, hhiR, hloD, hhiD]; rw [hloL, hhiL, hloYX, hhiYX] at h
  have h1 : siLoI Y + (siLoI X + siLoI X) = siLoI X + (siLoI Y + siLoI X) := by omega
  have h2 : siHiI Y + (siHiI X + siHiI X) = siHiI X + (siHiI Y + siHiI X) := by omega
  rw [h1, h2]; exact h

theorem natCeilShift57K_eq (n : Nat) : natCeilShift57K n = natCeilShift57 n := by
  cases n <;> rfl

theorem packQRUpNat56K_eq (q : QR) : packQRUpNat56K q = packQRUpNat56 q := by
  rcases q with ⟨qn, qd⟩
  cases qn with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ _ =>
      cases qd <;> (unfold packQRUpNat56K packQRUpNat56; rfl)
  | negSucc _ => rfl

theorem siAtanValue56K_eq (I : SI) : siAtanValue56K I = siAtanValue56 I := by
  have h := sAtanJet56K_eq (mkSBox56 ⟨fun _ => ⟨0, 0⟩, fun _ => ⟨0, 0⟩⟩) (.const I)
  exact congrArg (fun o => (o.getD (.const .zero)).val) h

theorem siAtanFirst56K_eq (V : SI) : siAtanFirst56K V = siAtanFirst56 V := by
  cases V <;> simp only [siAtanFirst56K, siAtanFirst56, siAbsK_eq] <;> rfl

theorem siCapTight56K_eq (VB : SI) : siCapTight56K VB = siCapTight56 VB := by
  unfold siCapTight56K siCapTight56
  have hmin : ∀ a b : Nat, natMinK a b = min a b := fun a b => by
    unfold natMinK; rw [bool_casesOn_ble]
    by_cases h : a ≤ b
    · simp [h]
    · simp [h, Nat.min_eq_right (Nat.le_of_not_le h)]
  have hadd : ∀ a b : Nat, Nat.add a b = a + b := fun _ _ => rfl
  have hmul : ∀ a b : Nat, Nat.mul a b = a * b := fun _ _ => rfl
  have h2R : siAbs VB + siAbs VB = 2 * siAbs VB := by omega
  cases VB <;>
    simp only [siAbsK_eq, nat_shiftLeft_eq_mul_pow, bool_casesOn_ble,
      hmin, hadd, hmul, h2R] <;> rfl

theorem ziAbs_eq (a : SI) : ziAbs a = siAbs a := by
  cases a with
  | zero | pos _ _ | neg _ _ => rfl
  | mix a b => exact bool_casesOn_ble a b a b

theorem ziInf_eq (v : SI) (r : Nat) : ziInf v r = siInflate v r := by
  unfold ziInf; rw [bool_casesOn_beq]
  by_cases hr : r = 0
  · subst hr; cases v <;> simp [siInflate]
  · simp only [hr, ↓reduceIte]
    cases r with
    | zero => contradiction
    | succ r' =>
      cases v with
      | zero | mix _ _ => rfl
      | pos a b => exact bool_casesOn_ble (r' + 1) a _ _
      | neg a b => exact bool_casesOn_ble (r' + 1) b _ _

theorem siMem_ziInf {I : SI} {c v : ℝ} {r : Nat}
    (hc : siMem I c) (hbd : |v - c| ≤ (r : ℝ) / (pSNat56 : ℝ)) :
    siMem (ziInf I r) v := by
  rw [ziInf_eq]; exact siMem_inflate hc hbd

theorem ztMul_ge (a w : Nat) :
    (a : ℝ) * (w : ℝ) / (pSNat56 : ℝ) ≤ (ztMul a w : ℝ) := by
  unfold ztMul; rw [bool_casesOn_beq]
  by_cases ha : a = 0
  · subst ha; simp
  · simp only [ha, ↓reduceIte]
    have h := nat_div_le_shiftRight56_add_one (a * w)
    rw [Nat.cast_mul] at h; exact h

theorem shiftRight1_add1_ge (q : Nat) : (q : ℝ) / 2 ≤ ((Nat.shiftRight (Nat.add q 1) 1 : Nat) : ℝ)
  := by
  rw [nat_shiftRight_eq_div_pow]
  have hnat : q ≤ 2 * ((q + 1) / 2) := by omega
  have hR : (q : ℝ) ≤ 2 * (((q + 1) / 2 : Nat) : ℝ) := by exact_mod_cast hnat
  linarith

theorem ztSum6_bound (w : Fin 6 → Nat) (a : Fin 6 → Nat) (y : Fin 6 → ℝ) (v : Fin 6 → ℝ)
    (hy : ∀ k, |y k| ≤ (w k : ℝ) / (pSNat56 : ℝ))
    (hv : ∀ k, |v k| ≤ (a k : ℝ) / (pSNat56 : ℝ)) :
    |∑ k : Fin 6, y k * v k| ≤
      ((((ztMul (a 0) (w 0) + ztMul (a 1) (w 1)) + (ztMul (a 2) (w 2) + ztMul (a 3) (w 3))) +
        (ztMul (a 4) (w 4) + ztMul (a 5) (w 5)) : Nat) : ℝ) / (pSNat56 : ℝ) := by
  have hpS := pSNat56_pos_R
  have h1 : |∑ k : Fin 6, y k * v k| ≤ ∑ k : Fin 6, (ztMul (a k) (w k) : ℝ) / (pSNat56 : ℝ) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    have hm := mul_le_mul (hy k) (hv k) (abs_nonneg _) (by positivity)
    have h3 := div_le_div_of_nonneg_right (ztMul_ge (a k) (w k)) hpS.le
    have hrw : (w k : ℝ) / (pSNat56 : ℝ) * ((a k : ℝ) / (pSNat56 : ℝ)) =
        (a k : ℝ) * (w k : ℝ) / (pSNat56 : ℝ) / (pSNat56 : ℝ) := by ring
    linarith
  rw [← Finset.sum_div] at h1
  have hr : (∑ i : Fin 6, (ztMul (a i) (w i) : ℝ)) =
      ((((ztMul (a 0) (w 0) + ztMul (a 1) (w 1)) + (ztMul (a 2) (w 2) + ztMul (a 3) (w 3))) +
        (ztMul (a 4) (w 4) + ztMul (a 5) (w 5)) : Nat) : ℝ) := by
    rw [Fin.sum_univ_six]; simp only [Nat.cast_add]; ring
  rwa [hr] at h1

private def aHessianRowBound (box : SBox56) (A : AJ) (i : Fin 6) : Nat :=
  Nat.add (Nat.add (Nat.add (ztMul (ziAbs (fhGet A.h i 0)) (box.w.get 0))
                            (ztMul (ziAbs (fhGet A.h i 1)) (box.w.get 1)))
                   (Nat.add (ztMul (ziAbs (fhGet A.h i 2)) (box.w.get 2))
                            (ztMul (ziAbs (fhGet A.h i 3)) (box.w.get 3))))
          (Nat.add (ztMul (ziAbs (fhGet A.h i 4)) (box.w.get 4))
                   (ztMul (ziAbs (fhGet A.h i 5)) (box.w.get 5)))

private theorem aCalcVBPB_gradient (box : SBox56) (A : AJ) (i : Fin 6) :
    fgGet (aCalcVBPB box A).2 i = ziInf (fgGet A.g i) (aHessianRowBound box A i) := by
  fin_cases i <;> rfl

theorem aCalcVBPB_mem {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ} (hA : AEncl b f A)
    {x : Fin 6 → ℝ} (hx : boxMemV2 b x) :
    siMem (aCalcVBPB (mkSBox56 b) A).1 (f x) ∧
    (∀ i : Fin 6, siMem (fgGet (aCalcVBPB (mkSBox56 b) A).2 i) (partial1 i f x)) := by
  set box := mkSBox56 b
  have hb : SBoxOk box b := mkSBox56_ok hA.valid
  have hpS := pSNat56_pos_R
  have hδ : ∀ k : Fin 6, |x k - boxMidV2 b k| ≤ (box.w.get k : ℝ) / (pSNat56 : ℝ) :=
    sBoxOk_delta_bound hb hx
  let r := aHessianRowBound box A
  have hrow_of : ∀ (ξ : Fin 6 → ℝ), boxMemV2 b ξ → ∀ (i : Fin 6),
      |∑ k : Fin 6, (x k - boxMidV2 b k) * partial2 k i f ξ| ≤ (r i : ℝ) / (pSNat56 : ℝ) := fun ξ hξ
        i =>
    ztSum6_bound (fun k => box.w.get k) (fun k => ziAbs (fhGet A.h i k))
      (fun k => x k - boxMidV2 b k) (fun k => partial2 k i f ξ) hδ
      (fun k => by rw [ziAbs_eq]; exact siMem_abs (hA.e_mem i k ξ hξ))
  constructor
  · obtain ⟨ξ, hξ, hT⟩ := taylorN_exact_point (D := {y | boxMemV2 b y})
      hA.mid_mem (fun y hy t ht => sBoxOk_convex hb hy t ht) hA.diff2 hx
    have hgl := ztSum6_bound (fun k => box.w.get k) (fun k => ziAbs (fgGet A.g k))
      (fun k => x k - boxMidV2 b k) (fun k => partial1 k f (boxMidV2 b)) hδ
      (fun k => by rw [ziAbs_eq]; exact siMem_abs (hA.g_mem k))
    have hinner : ∀ i : Fin 6, |∑ j : Fin 6, (x i - boxMidV2 b i) * (x j - boxMidV2 b j) * partial2
      j i f ξ| ≤
        ((box.w.get i : ℝ) / (pSNat56 : ℝ)) * ((r i : ℝ) / (pSNat56 : ℝ)) := fun i => by
      rw [show ∑ j : Fin 6, (x i - boxMidV2 b i) * (x j - boxMidV2 b j) * partial2 j i f ξ =
          (x i - boxMidV2 b i) * ∑ j : Fin 6, (x j - boxMidV2 b j) * partial2 j i f ξ by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring]
      rw [abs_mul]; exact mul_le_mul (hδ i) (hrow_of ξ hξ i) (abs_nonneg _) (by positivity)
    have hsum_le : |∑ i : Fin 6, ∑ j : Fin 6, (x i - boxMidV2 b i) * (x j - boxMidV2 b j) * partial2
      j i f ξ| ≤
        (∑ i : Fin 6, (ztMul (r i) (box.w.get i) : ℝ)) / (pSNat56 : ℝ) := by
      rw [Finset.sum_div]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
      have h3 := div_le_div_of_nonneg_right (ztMul_ge (r i) (box.w.get i)) hpS.le
      have hrw : (box.w.get i : ℝ) / (pSNat56 : ℝ) * ((r i : ℝ) / (pSNat56 : ℝ)) =
          (r i : ℝ) * (box.w.get i : ℝ) / (pSNat56 : ℝ) / (pSNat56 : ℝ) := by ring
      exact le_trans (hinner i) (by linarith)
    set glN := Nat.add (Nat.add (Nat.add (ztMul (ziAbs A.g.g0) box.w.w0) (ztMul (ziAbs A.g.g1)
      box.w.w1))
      (Nat.add (ztMul (ziAbs A.g.g2) box.w.w2) (ztMul (ziAbs A.g.g3) box.w.w3)))
      (Nat.add (ztMul (ziAbs A.g.g4) box.w.w4) (ztMul (ziAbs A.g.g5) box.w.w5))
    set qN := Nat.add (Nat.add (Nat.add (ztMul (r 0) box.w.w0) (ztMul (r 1) box.w.w1))
      (Nat.add (ztMul (r 2) box.w.w2) (ztMul (r 3) box.w.w3)))
      (Nat.add (ztMul (r 4) box.w.w4) (ztMul (r 5) box.w.w5))
    have hq_bd : |(1 / 2 : ℝ) * ∑ i : Fin 6, ∑ j : Fin 6, (x i - boxMidV2 b i) * (x j - boxMidV2 b
      j) * partial2 j i f ξ| ≤
        ((Nat.shiftRight (Nat.add qN 1) 1 : Nat) : ℝ) / (pSNat56 : ℝ) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hhalf := mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have hqsr := div_le_div_of_nonneg_right (shiftRight1_add1_ge qN) hpS.le
      have hsum_eq : (∑ i : Fin 6, (ztMul (r i) (box.w.get i) : ℝ)) = (qN : ℝ) := by
        rw [Fin.sum_univ_six]; simp only [qN, SBoxW.get, Nat.add_eq, Nat.cast_add]; ring
      rw [hsum_eq] at hhalf
      have hsr : ((qN.add 1).shiftRight 1 : Nat) = Nat.shiftRight (Nat.add qN 1) 1 := rfl
      rw [hsr]
      have heq_h : (1 / 2 : ℝ) * ((qN : ℝ) / (pSNat56 : ℝ)) = ((qN : ℝ) / 2) / (pSNat56 : ℝ) := by
        ring
      linarith
    have hgl' : |∑ k : Fin 6, (x k - boxMidV2 b k) * partial1 k f (boxMidV2 b)| ≤ (glN : ℝ) /
      (pSNat56 : ℝ) := by
      simpa [glN, fgGet, SBoxW.get] using hgl
    have hdiff : f x - f (boxMidV2 b) =
        (∑ k : Fin 6, (x k - boxMidV2 b k) * partial1 k f (boxMidV2 b)) +
        (1 / 2 : ℝ) * ∑ i : Fin 6, ∑ j : Fin 6, (x i - boxMidV2 b i) * (x j - boxMidV2 b j) *
          partial2 j i f ξ := by linarith
    have htri := abs_add_le
      (∑ k : Fin 6, (x k - boxMidV2 b k) * partial1 k f (boxMidV2 b))
      ((1 / 2 : ℝ) * ∑ i : Fin 6, ∑ j : Fin 6, (x i - boxMidV2 b i) * (x j - boxMidV2 b j) *
        partial2 j i f ξ)
    have htot : |f x - f (boxMidV2 b)| ≤ ((Nat.add glN (Nat.shiftRight (Nat.add qN 1) 1) : Nat) : ℝ)
      / (pSNat56 : ℝ) := by
      rw [hdiff, show Nat.add glN (Nat.shiftRight (Nat.add qN 1) 1) = glN + Nat.shiftRight (Nat.add
        qN 1) 1 from rfl, Nat.cast_add, add_div]; linarith
    have heq : (aCalcVBPB box A).1 = ziInf A.v (Nat.add glN (Nat.shiftRight (Nat.add qN 1) 1)) :=
      rfl
    rw [heq]; exact siMem_ziInf hA.v_mem htot
  · intro i
    set c := boxMidV2 b; set δ : Fin 6 → ℝ := fun k => x k - c k; set γ : ℝ → (Fin 6 → ℝ) := fun t k
      => c k + t * δ k
    have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, boxMemV2 b (γ t) := fun t ht => sBoxOk_convex hb hx t ht
    have hγ_deriv : ∀ t, HasDerivAt γ δ t := fun t => by
      rw [show γ = fun s => c + s • δ by funext s k; simp [γ, Pi.add_apply, Pi.smul_apply]]
      exact ((hasDerivAt_id t).smul_const δ |>.const_add c).congr_deriv (by simp)
    have hG_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun s => partial1 i f (γ s)) (∑ k : Fin 6, δ k * partial2 k i f (γ t)) t := fun
          t ht => by
      have h1 := (differentiableAt_partial1 (hA.diff2 (γ t) (hγ_mem t ht))
        i).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
      rwa [clm_apply_eq_sum_coordN] at h1
    obtain ⟨τ, hτ, hMVT⟩ := exists_deriv_eq_slope (fun s => partial1 i f (γ s)) (by norm_num : (0 :
      ℝ) < 1)
      (fun t ht => (hG_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hG_deriv t (Set.Ioo_subset_Icc_self
        ht)).differentiableAt.differentiableWithinAt)
    have hG0 : partial1 i f (γ 0) = partial1 i f c := by simp [γ]
    have hG1 : partial1 i f (γ 1) = partial1 i f x := by rw [show γ 1 = x by funext k; simp [γ, δ]]
    have hdiff : partial1 i f x - partial1 i f c = ∑ k : Fin 6, δ k * partial2 k i f (γ τ) := by
      rw [← hG1, ← hG0, ← (hG_deriv τ (Set.Ioo_subset_Icc_self hτ)).deriv, hMVT]; ring
    have hr := hrow_of (γ τ) (hγ_mem τ (Set.Ioo_subset_Icc_self hτ)) i
    rw [← hdiff] at hr
    rw [aCalcVBPB_gradient]
    exact siMem_ziInf (hA.g_mem i) hr

end Kepler.Nli.Engines.AnalyticBase56
