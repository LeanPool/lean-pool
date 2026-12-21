/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.AnalyticBase56.Core
public import LeanPool.Kepler.Nli.Engines.LpCompact.FlatCoreV2Sound
public import Mathlib.Tactic.Ring

/-!
# Sound Base

Kepler.Nli.Engines.AnalyticBase56.SoundBase — Shared Zero-`Kepler.Text` Soundness Base.

Imports ONLY `AnalyticBase56.Core`, `FlatCoreV2Sound`, and `Mathlib.Tactic.Ring`
(zero `Kepler.Text.*` or `Taylor*` imports, so `AnalyticTetra56Sound` can reuse it directly).

Trust: True Standard Three (`[propext, Classical.choice, Quot.sound]`), 0 `sorryAx`.
-/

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
      cases qd <;> (unfold packQRUpNat56K packQRUpNat56; simp only [Nat.shiftLeft_eq]; rfl)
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

theorem aCalcVBPB_mem {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ} (hA : AEncl b f A)
    {x : Fin 6 → ℝ} (hx : boxMemV2 b x) :
    siMem (aCalcVBPB (mkSBox56 b) A).1 (f x) ∧
    (∀ i : Fin 6, siMem (fgGet (aCalcVBPB (mkSBox56 b) A).2 i) (partial1 i f x)) := by
  set box := mkSBox56 b
  have hb : SBoxOk box b := mkSBox56_ok hA.valid
  have hpS := pSNat56_pos_R
  have hδ : ∀ k : Fin 6, |x k - boxMidV2 b k| ≤ (box.w.get k : ℝ) / (pSNat56 : ℝ) :=
    sBoxOk_delta_bound hb hx
  let r : Fin 6 → Nat := fun i =>
    Nat.add (Nat.add (Nat.add (ztMul (ziAbs (fhGet A.h i 0)) (box.w.get 0))
                              (ztMul (ziAbs (fhGet A.h i 1)) (box.w.get 1)))
                     (Nat.add (ztMul (ziAbs (fhGet A.h i 2)) (box.w.get 2))
                              (ztMul (ziAbs (fhGet A.h i 3)) (box.w.get 3))))
            (Nat.add (ztMul (ziAbs (fhGet A.h i 4)) (box.w.get 4))
                     (ztMul (ziAbs (fhGet A.h i 5)) (box.w.get 5)))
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
    have heq : (aCalcVBPB box A).1 = ziInf A.v (Nat.add glN (Nat.shiftRight (Nat.add qN 1) 1)) := by
      simp [aCalcVBPB, glN, qN, r, fhGet, SBoxW.get]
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
    unfold aCalcVBPB; dsimp only
    have hgi := hA.g_mem i
    fin_cases i <;> exact siMem_ziInf hgi (by simpa [r, fgGet, fhGet, SBoxW.get] using hr)

/-! ## 3. Calculus Helpers & Core `AJ` Combinator Soundness -/

theorem hasFDerivAt_coord6 (k : Fin 6) (x : Fin 6 → ℝ) :
    HasFDerivAt (fun y : Fin 6 → ℝ => y k) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 =>
      ℝ) k) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) k).hasFDerivAt

theorem hasFDerivAt_sq6 (k : Fin 6) (x : Fin 6 → ℝ) :
    HasFDerivAt (fun y : Fin 6 → ℝ => y k * y k)
      ((2 * x k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) k) x :=
  ((hasFDerivAt_coord6 k x).mul (hasFDerivAt_coord6 k x)).congr_fderiv (by ext v; simp; ring)

theorem contDiff_coord6 (k : Fin 6) : ContDiff ℝ 2 (fun y : Fin 6 → ℝ => y k) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) k).contDiff

theorem contDiff_sq6 (k : Fin 6) : ContDiff ℝ 2 (fun y : Fin 6 → ℝ => y k * y k) :=
  (contDiff_coord6 k).mul (contDiff_coord6 k)

theorem partial1_coord6 (i k : Fin 6) (x : Fin 6 → ℝ) :
    partial1 i (fun y : Fin 6 → ℝ => y k) x = if i = k then 1 else 0 := by
  unfold partial1; rw [(hasFDerivAt_coord6 k x).fderiv]
  by_cases hik : i = k <;> simp [coord, hik]

theorem partial2_coord6 (j i k : Fin 6) (x : Fin 6 → ℝ) :
    partial2 j i (fun y : Fin 6 → ℝ => y k) x = 0 := by
  unfold partial2
  rw [show (fun y => partial1 i (fun z : Fin 6 → ℝ => z k) y) = fun _ => if i = k then 1 else 0
      from funext (partial1_coord6 i k)]
  simp

theorem partial1_const6 (c : ℝ) (i : Fin 6) (x : Fin 6 → ℝ) :
    partial1 i (fun _ : Fin 6 → ℝ => c) x = 0 := by
  unfold partial1; simp

theorem partial2_const6 (c : ℝ) (j i : Fin 6) (x : Fin 6 → ℝ) :
    partial2 j i (fun _ : Fin 6 → ℝ => c) x = 0 := by
  unfold partial2; simp [partial1_const6]

theorem partial1_sq_coord6 (i k : Fin 6) (x : Fin 6 → ℝ) :
    partial1 i (fun y : Fin 6 → ℝ => y k * y k) x = if i = k then x k + x k else 0 := by
  have hd : ContDiffAt ℝ 1 (fun y : Fin 6 → ℝ => y k) x := (contDiff_coord6 k).contDiffAt.of_le (by
    norm_num)
  rw [partial1_mul hd hd i, partial1_coord6]
  by_cases hik : i = k <;> simp [hik]

theorem partial2_sq_coord6 (j i k : Fin 6) (x : Fin 6 → ℝ) :
    partial2 j i (fun y : Fin 6 → ℝ => y k * y k) x = if i = k ∧ j = k then 2 else 0 := by
  have hd : ContDiffAt ℝ 2 (fun y : Fin 6 → ℝ => y k) x := (contDiff_coord6 k).contDiffAt
  rw [partial2_mul hd hd j i, partial1_coord6, partial1_coord6, partial2_coord6]
  by_cases hik : i = k <;> by_cases hjk : j = k <;> simp [hik, hjk]; norm_num

theorem partial1_eq_of_hd {f : (Fin 6 → ℝ) → ℝ} {x : Fin 6 → ℝ}
    (hf : ContDiffAt ℝ 1 f x) (i : Fin 6) {v : ℝ}
    (hd : HasDerivAt (fun t => f (Function.update x i t)) v (x i)) :
    partial1 i f x = v := by
  have h1 : HasDerivAt (fun s => Function.update x i s) (coord i) (x i) := by
    have hupd : (fun s => Function.update x i s) = (fun s => x + (s - x i) • coord i) := by
      funext s k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coord]
      by_cases h : k = i <;> simp [Function.update, Pi.single, h]
    rw [hupd]
    exact (((hasDerivAt_id (x i)).sub_const (x i)).smul_const (coord i) |>.const_add x).congr_deriv
      (by simp)
  have hfd : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
    rw [Function.update_eq_self]; exact (hf.differentiableAt one_ne_zero).hasFDerivAt
  exact (hfd.comp_hasDerivAt (x i) h1).unique hd

theorem hd_upd_sq (x : Fin 6 → ℝ) (i k : Fin 6) :
    HasDerivAt (fun t => Function.update x i t k * Function.update x i t k)
      (if k = i then 2 * x i else 0) (x i) := by
  by_cases h : k = i
  · subst h; simp only [Function.update_self, ↓reduceIte]
    exact ((hasDerivAt_id (x k)).mul (hasDerivAt_id (x k))).congr_deriv (by simp; ring)
  · simp only [Function.update_of_ne h, h, ↓reduceIte]
    exact hasDerivAt_const (x i) (x k * x k)

theorem hd_upd_y (x : Fin 6 → ℝ) (i k : Fin 6) :
    HasDerivAt (fun t => Function.update x i t k) (if k = i then 1 else 0) (x i) := by
  by_cases h : k = i
  · subst h; simp only [Function.update_self, ↓reduceIte]; exact hasDerivAt_id (x k)
  · simp only [Function.update_of_ne h, h, ↓reduceIte]; exact hasDerivAt_const (x i) (x k)

theorem aEncl_of_ev {b : CBox6} {f g : (Fin 6 → ℝ) → ℝ} {A : AJ}
    (hf : AEncl b f A) (hev : ∀ x, boxMemV2 b x → f =ᶠ[𝓝 x] g) : AEncl b g A where
  valid := hf.valid
  diff2 := fun x hx => (hf.diff2 x hx).congr_of_eventuallyEq (hev x hx).symm
  v_mem := by rw [← (hev _ hf.mid_mem).eq_of_nhds]; exact hf.v_mem
  g_mem := fun i => by
    have h : partial1 i g (boxMidV2 b) = partial1 i f (boxMidV2 b) := by
      unfold partial1; rw [(hev _ hf.mid_mem).symm.fderiv_eq]
    rw [h]; exact hf.g_mem i
  e_mem := fun i j ξ hξ => by
    have hp1 : (fun y => partial1 i g y) =ᶠ[𝓝 ξ] (fun y => partial1 i f y) := by
      filter_upwards [(hev ξ hξ).eventually_nhds] with y hy
      unfold partial1; rw [Filter.EventuallyEq.fderiv_eq (Filter.EventuallyEq.symm hy)]
    have h : partial2 j i g ξ = partial2 j i f ξ := by unfold partial2; rw [hp1.fderiv_eq]
    rw [h]; exact hf.e_mem i j ξ hξ

theorem aEncl_of_lower {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ}
    (hv : boxValidB b.lo b.hi = true)
    (hd : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 f x)
    (hv_m : siMem A.v (f (boxMidV2 b)))
    (hg0 : siMem A.g.g0 (partial1 0 f (boxMidV2 b)))
    (hg1 : siMem A.g.g1 (partial1 1 f (boxMidV2 b)))
    (hg2 : siMem A.g.g2 (partial1 2 f (boxMidV2 b)))
    (hg3 : siMem A.g.g3 (partial1 3 f (boxMidV2 b)))
    (hg4 : siMem A.g.g4 (partial1 4 f (boxMidV2 b)))
    (hg5 : siMem A.g.g5 (partial1 5 f (boxMidV2 b)))
    (he00 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h00 (partial2 0 0 f ξ))
    (he10 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h10 (partial2 0 1 f ξ))
    (he11 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h11 (partial2 1 1 f ξ))
    (he20 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h20 (partial2 0 2 f ξ))
    (he21 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h21 (partial2 1 2 f ξ))
    (he22 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h22 (partial2 2 2 f ξ))
    (he30 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h30 (partial2 0 3 f ξ))
    (he31 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h31 (partial2 1 3 f ξ))
    (he32 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h32 (partial2 2 3 f ξ))
    (he33 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h33 (partial2 3 3 f ξ))
    (he40 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h40 (partial2 0 4 f ξ))
    (he41 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h41 (partial2 1 4 f ξ))
    (he42 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h42 (partial2 2 4 f ξ))
    (he43 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h43 (partial2 3 4 f ξ))
    (he44 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h44 (partial2 4 4 f ξ))
    (he50 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h50 (partial2 0 5 f ξ))
    (he51 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h51 (partial2 1 5 f ξ))
    (he52 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h52 (partial2 2 5 f ξ))
    (he53 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h53 (partial2 3 5 f ξ))
    (he54 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h54 (partial2 4 5 f ξ))
    (he55 : ∀ ξ, boxMemV2 b ξ → siMem A.h.h55 (partial2 5 5 f ξ)) :
    AEncl b f A where
  valid := hv
  diff2 := hd
  v_mem := hv_m
  g_mem := fun i => by fin_cases i <;> assumption
  e_mem := fun i j ξ hξ => by
    rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases fin6_cases j with rfl | rfl | rfl | rfl | rfl | rfl
    · exact he00 ξ hξ
    · rw [partial2_comm (hd ξ hξ) 1 0]; exact he10 ξ hξ
    · rw [partial2_comm (hd ξ hξ) 2 0]; exact he20 ξ hξ
    · rw [partial2_comm (hd ξ hξ) 3 0]; exact he30 ξ hξ
    · rw [partial2_comm (hd ξ hξ) 4 0]; exact he40 ξ hξ
    · rw [partial2_comm (hd ξ hξ) 5 0]; exact he50 ξ hξ
    · exact he10 ξ hξ
    · exact he11 ξ hξ
    · rw [partial2_comm (hd ξ hξ) 2 1]; exact he21 ξ hξ
    · rw [partial2_comm (hd ξ hξ) 3 1]; exact he31 ξ hξ
    · rw [partial2_comm (hd ξ hξ) 4 1]; exact he41 ξ hξ
    · rw [partial2_comm (hd ξ hξ) 5 1]; exact he51 ξ hξ
    · exact he20 ξ hξ
    · exact he21 ξ hξ
    · exact he22 ξ hξ
    · rw [partial2_comm (hd ξ hξ) 3 2]; exact he32 ξ hξ
    · rw [partial2_comm (hd ξ hξ) 4 2]; exact he42 ξ hξ
    · rw [partial2_comm (hd ξ hξ) 5 2]; exact he52 ξ hξ
    · exact he30 ξ hξ
    · exact he31 ξ hξ
    · exact he32 ξ hξ
    · exact he33 ξ hξ
    · rw [partial2_comm (hd ξ hξ) 4 3]; exact he43 ξ hξ
    · rw [partial2_comm (hd ξ hξ) 5 3]; exact he53 ξ hξ
    · exact he40 ξ hξ
    · exact he41 ξ hξ
    · exact he42 ξ hξ
    · exact he43 ξ hξ
    · exact he44 ξ hξ
    · rw [partial2_comm (hd ξ hξ) 5 4]; exact he54 ξ hξ
    · exact he50 ξ hξ
    · exact he51 ξ hξ
    · exact he52 ξ hξ
    · exact he53 ξ hξ
    · exact he54 ξ hξ
    · exact he55 ξ hξ

theorem aEncl_const_add {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ}
    (hA : AEncl b f A) {cI : SI} {cR : ℝ} (hc : siMem cI cR) :
    AEncl b (fun x => cR + f x) ⟨siAddK cI A.v, A.g, A.h⟩ where
  valid := hA.valid
  diff2 := fun x hx => contDiffAt_const.add (hA.diff2 x hx)
  v_mem := siMem_addK hc hA.v_mem
  g_mem := fun i => by
    rw [partial1_add contDiffAt_const ((hA.diff2 _ hA.mid_mem).of_le (by norm_num)) i,
        partial1_const6, zero_add]; exact hA.g_mem i
  e_mem := fun i j ξ hξ => by
    rw [partial2_add contDiffAt_const (hA.diff2 ξ hξ) j i,
        partial2_const6, zero_add]; exact hA.e_mem i j ξ hξ

theorem aNeg_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ} (hA : AEncl b f A) :
    AEncl b (fun x => -f x) (aNeg A) where
  valid := hA.valid
  diff2 := fun x hx => (hA.diff2 x hx).neg
  v_mem := siMem_negK hA.v_mem
  g_mem := fun i => by
    have hp : partial1 i (fun x => -f x) (boxMidV2 b) = -partial1 i f (boxMidV2 b) := by
      unfold partial1; change (fderiv ℝ (-f) (boxMidV2 b)) _ = _; rw [fderiv_neg]; rfl
    have hgi := hA.g_mem i
    rw [hp]; fin_cases i <;> exact siMem_negK hgi
  e_mem := fun i j ξ hξ => by
    have hp1 : (fun y => partial1 i (fun x => -f x) y) = fun y => -partial1 i f y := by
      funext y; unfold partial1; change (fderiv ℝ (-f) y) _ = _; rw [fderiv_neg]; rfl
    have hp2 : partial2 j i (fun x => -f x) ξ = -partial2 j i f ξ := by
      unfold partial2; rw [hp1]; change (fderiv ℝ (-fun y => partial1 i f y) ξ) _ = _; rw
        [fderiv_neg]; rfl
    have heij := hA.e_mem i j ξ hξ
    rw [hp2]; fin_cases i <;> fin_cases j <;> exact siMem_negK heij

theorem aAdd_encl {b : CBox6} {f g : (Fin 6 → ℝ) → ℝ} {A B : AJ}
    (hA : AEncl b f A) (hB : AEncl b g B) :
    AEncl b (fun x => f x + g x) (aAdd A B) where
  valid := hA.valid
  diff2 := fun x hx => (hA.diff2 x hx).add (hB.diff2 x hx)
  v_mem := siMem_addK hA.v_mem hB.v_mem
  g_mem := fun i => by
    rw [partial1_add ((hA.diff2 _ hA.mid_mem).of_le (by norm_num)) ((hB.diff2 _ hA.mid_mem).of_le
      (by norm_num)) i]
    have hga := hA.g_mem i; have hgb := hB.g_mem i
    fin_cases i <;> exact siMem_addK hga hgb
  e_mem := fun i j ξ hξ => by
    rw [partial2_add (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) j i]
    have hea := hA.e_mem i j ξ hξ; have heb := hB.e_mem i j ξ hξ
    fin_cases i <;> fin_cases j <;> exact siMem_addK hea heb

theorem aSub_encl {b : CBox6} {f g : (Fin 6 → ℝ) → ℝ} {A B : AJ}
    (hA : AEncl b f A) (hB : AEncl b g B) :
    AEncl b (fun x => f x - g x) (aSub A B) where
  valid := hA.valid
  diff2 := fun x hx => (hA.diff2 x hx).sub (hB.diff2 x hx)
  v_mem := siMem_subK hA.v_mem hB.v_mem
  g_mem := fun i => by
    rw [partial1_sub ((hA.diff2 _ hA.mid_mem).of_le (by norm_num)) ((hB.diff2 _ hA.mid_mem).of_le
      (by norm_num)) i]
    have hga := hA.g_mem i; have hgb := hB.g_mem i
    fin_cases i <;> exact siMem_subK hga hgb
  e_mem := fun i j ξ hξ => by
    rw [partial2_sub (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) j i]
    have hea := hA.e_mem i j ξ hξ; have heb := hB.e_mem i j ξ hξ
    fin_cases i <;> fin_cases j <;> exact siMem_subK hea heb

theorem aMulK_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ}
    (hA : AEncl b f A) {kI : SI} {kR : ℝ} (hk : siMem kI kR) :
    AEncl b (fun x => f x * kR) (aMulK A kI) where
  valid := hA.valid
  diff2 := fun x hx => (hA.diff2 x hx).mul contDiffAt_const
  v_mem := siMem_mul56K hA.v_mem hk
  g_mem := fun i => by
    rw [partial1_mul ((hA.diff2 _ hA.mid_mem).of_le (by norm_num)) contDiffAt_const i,
        partial1_const6, mul_zero, zero_add, mul_comm]
    have hga := hA.g_mem i
    fin_cases i <;> exact siMem_mul56K hga hk
  e_mem := fun i j ξ hξ => by
    rw [partial2_mul (hA.diff2 ξ hξ) contDiffAt_const j i,
        partial1_const6, partial1_const6, partial2_const6,
        mul_zero, zero_mul, mul_zero, zero_add, add_zero, zero_add, mul_comm]
    have hea := hA.e_mem i j ξ hξ
    fin_cases i <;> fin_cases j <;> exact siMem_mul56K hea hk

theorem aDbl_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ} (hA : AEncl b f A) :
    AEncl b (fun x => f x + f x) (aDbl A) where
  valid := hA.valid
  diff2 := fun x hx => (hA.diff2 x hx).add (hA.diff2 x hx)
  v_mem := siMem_dblK hA.v_mem
  g_mem := fun i => by
    rw [partial1_add ((hA.diff2 _ hA.mid_mem).of_le (by norm_num)) ((hA.diff2 _ hA.mid_mem).of_le
      (by norm_num)) i]
    have hga := hA.g_mem i
    fin_cases i <;> exact siMem_dblK hga
  e_mem := fun i j ξ hξ => by
    rw [partial2_add (hA.diff2 ξ hξ) (hA.diff2 ξ hξ) j i]
    have hea := hA.e_mem i j ξ hξ
    fin_cases i <;> fin_cases j <;> exact siMem_dblK hea

theorem aMulWith_encl {b : CBox6} {f g : (Fin 6 → ℝ) → ℝ} {A B : AJ}
    {VA VB : SI} {PA PB : FG}
    (hA : AEncl b f A) (hB : AEncl b g B)
    (hVA : ∀ x, boxMemV2 b x → siMem VA (f x))
    (hPA : ∀ i x, boxMemV2 b x → siMem (fgGet PA i) (partial1 i f x))
    (hVB : ∀ x, boxMemV2 b x → siMem VB (g x))
    (hPB : ∀ i x, boxMemV2 b x → siMem (fgGet PB i) (partial1 i g x)) :
    AEncl b (fun x => f x * g x) (aMulWith A B VA PA VB PB) where
  valid := hA.valid
  diff2 := fun x hx => (hA.diff2 x hx).mul (hB.diff2 x hx)
  v_mem := siMem_mul56K hA.v_mem hB.v_mem
  g_mem := fun i => by
    rw [partial1_mul ((hA.diff2 _ hA.mid_mem).of_le (by norm_num)) ((hB.diff2 _ hA.mid_mem).of_le
      (by norm_num)) i]
    have hga := hA.g_mem i; have hgb := hB.g_mem i
    have h := siMem_addK (siMem_mul56K hgb hA.v_mem) (siMem_mul56K hga hB.v_mem)
    rw [show partial1 i g (boxMidV2 b) * f (boxMidV2 b) + partial1 i f (boxMidV2 b) * g (boxMidV2 b)
      =
        f (boxMidV2 b) * partial1 i g (boxMidV2 b) + g (boxMidV2 b) * partial1 i f (boxMidV2 b) by
          ring] at h
    fin_cases i <;> simpa [aMulWith, fgGet] using h
  e_mem := fun i j ξ hξ => by
    rw [partial2_mul (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) j i]
    have ht : ∀ (a b' : Fin 6),
        siMem (meF VA VB (fhGet A.h a b') (fhGet B.h a b') (fgGet PA a) (fgGet PA b') (fgGet PB a)
          (fgGet PB b'))
          (f ξ * partial2 b' a g ξ + partial1 a g ξ * partial1 b' f ξ +
           (g ξ * partial2 b' a f ξ + partial1 a f ξ * partial1 b' g ξ)) := fun a b' => by
      have h := siMem_addK (siMem_addK (siMem_mul56K (hB.e_mem a b' ξ hξ) (hVA ξ hξ))
                                       (siMem_mul56K (hPB a ξ hξ) (hPA b' ξ hξ)))
                           (siMem_addK (siMem_mul56K (hA.e_mem a b' ξ hξ) (hVB ξ hξ))
                                       (siMem_mul56K (hPA a ξ hξ) (hPB b' ξ hξ)))
      rw [show partial2 b' a g ξ * f ξ + partial1 a g ξ * partial1 b' f ξ +
          (partial2 b' a f ξ * g ξ + partial1 a f ξ * partial1 b' g ξ) =
          f ξ * partial2 b' a g ξ + partial1 a g ξ * partial1 b' f ξ +
          (g ξ * partial2 b' a f ξ + partial1 a f ξ * partial1 b' g ξ) by ring] at h
      exact h
    by_cases hji : j.val ≤ i.val
    · have heq : fhGet (aMulWith A B VA PA VB PB).h i j =
          meF VA VB (fhGet A.h i j) (fhGet B.h i j) (fgGet PA i) (fgGet PA j) (fgGet PB i) (fgGet PB
            j) := by
        fin_cases i <;> fin_cases j <;> (dsimp only at hji ⊢; first | (exfalso; omega) | rfl)
      rw [heq]; exact ht i j
    · have heq : fhGet (aMulWith A B VA PA VB PB).h i j =
          meF VA VB (fhGet A.h j i) (fhGet B.h j i) (fgGet PA j) (fgGet PA i) (fgGet PB j) (fgGet PB
            i) := by
        fin_cases i <;> fin_cases j <;> (dsimp only at hji ⊢; first | (exfalso; omega) | rfl)
      rw [heq]
      have h' := ht j i
      rw [partial2_comm (hB.diff2 ξ hξ) i j, partial2_comm (hA.diff2 ξ hξ) i j,
          show f ξ * partial2 j i g ξ + partial1 j g ξ * partial1 i f ξ +
               (g ξ * partial2 j i f ξ + partial1 j f ξ * partial1 i g ξ) =
               f ξ * partial2 j i g ξ + partial1 i g ξ * partial1 j f ξ +
               (g ξ * partial2 j i f ξ + partial1 i f ξ * partial1 j g ξ) by ring] at h'
      exact h'

theorem aMulWithNo3_encl {b : CBox6} {f g : (Fin 6 → ℝ) → ℝ} {A B : AJ}
    {VA VB : SI} {PA PB : FG}
    (hA : AEncl b f A) (hB : AEncl b g B)
    (hVA : ∀ x, boxMemV2 b x → siMem VA (f x))
    (hPA : ∀ i x, boxMemV2 b x → siMem (fgGet PA i) (partial1 i f x))
    (hVB : ∀ x, boxMemV2 b x → siMem VB (g x))
    (hPB : ∀ i x, boxMemV2 b x → siMem (fgGet PB i) (partial1 i g x))
    (hg3 : ∀ x, boxMemV2 b x → partial1 3 g x = 0)
    (hh3 : ∀ i, ∀ x, boxMemV2 b x → partial2 i 3 g x = 0) :
    AEncl b (fun x => f x * g x) (aMulWithNo3 A B VA PA VB PB) where
  valid := hA.valid
  diff2 := fun x hx => (hA.diff2 x hx).mul (hB.diff2 x hx)
  v_mem := siMem_mul56K hA.v_mem hB.v_mem
  g_mem := fun i => by
    rw [partial1_mul ((hA.diff2 _ hA.mid_mem).of_le (by norm_num)) ((hB.diff2 _ hA.mid_mem).of_le
      (by norm_num)) i]
    have hga := hA.g_mem i; have hgb := hB.g_mem i
    fin_cases i
    · simpa [aMulWithNo3, fgGet, mul_comm, add_comm] using siMem_addK (siMem_mul56K hgb hA.v_mem)
      (siMem_mul56K hga hB.v_mem)
    · simpa [aMulWithNo3, fgGet, mul_comm, add_comm] using siMem_addK (siMem_mul56K hgb hA.v_mem)
      (siMem_mul56K hga hB.v_mem)
    · simpa [aMulWithNo3, fgGet, mul_comm, add_comm] using siMem_addK (siMem_mul56K hgb hA.v_mem)
      (siMem_mul56K hga hB.v_mem)
    · change siMem (siMul56K A.g.g3 B.v) (f (boxMidV2 b) * partial1 3 g (boxMidV2 b) + g (boxMidV2
      b) * partial1 3 f (boxMidV2 b))
      rw [hg3 _ hA.mid_mem, mul_zero, zero_add, mul_comm]; exact siMem_mul56K hga hB.v_mem
    · simpa [aMulWithNo3, fgGet, mul_comm, add_comm] using siMem_addK (siMem_mul56K hgb hA.v_mem)
      (siMem_mul56K hga hB.v_mem)
    · simpa [aMulWithNo3, fgGet, mul_comm, add_comm] using siMem_addK (siMem_mul56K hgb hA.v_mem)
      (siMem_mul56K hga hB.v_mem)
  e_mem := fun i j ξ hξ => by
    rw [partial2_mul (hA.diff2 ξ hξ) (hB.diff2 ξ hξ) j i]
    have ht : ∀ (a b' : Fin 6),
        siMem (meF VA VB (fhGet A.h a b') (fhGet B.h a b') (fgGet PA a) (fgGet PA b') (fgGet PB a)
          (fgGet PB b'))
          (f ξ * partial2 b' a g ξ + partial1 a g ξ * partial1 b' f ξ +
           (g ξ * partial2 b' a f ξ + partial1 a f ξ * partial1 b' g ξ)) := fun a b' => by
      have h := siMem_addK (siMem_addK (siMem_mul56K (hB.e_mem a b' ξ hξ) (hVA ξ hξ))
                                       (siMem_mul56K (hPB a ξ hξ) (hPA b' ξ hξ)))
                           (siMem_addK (siMem_mul56K (hA.e_mem a b' ξ hξ) (hVB ξ hξ))
                                       (siMem_mul56K (hPA a ξ hξ) (hPB b' ξ hξ)))
      rw [show partial2 b' a g ξ * f ξ + partial1 a g ξ * partial1 b' f ξ +
          (partial2 b' a f ξ * g ξ + partial1 a f ξ * partial1 b' g ξ) =
          f ξ * partial2 b' a g ξ + partial1 a g ξ * partial1 b' f ξ +
          (g ξ * partial2 b' a f ξ + partial1 a f ξ * partial1 b' g ξ) by ring] at h
      exact h
    have hno3_ij : ∀ (a : Fin 6),
        siMem (siAddK (siMul56K (fhGet A.h 3 a) VB) (siMul56K (fgGet PA 3) (fgGet PB a)))
          (f ξ * partial2 a 3 g ξ + partial1 3 g ξ * partial1 a f ξ +
           (g ξ * partial2 a 3 f ξ + partial1 3 f ξ * partial1 a g ξ)) := fun a => by
      rw [hh3 a ξ hξ, hg3 ξ hξ]
      have h := siMem_addK (siMem_mul56K (hA.e_mem 3 a ξ hξ) (hVB ξ hξ)) (siMem_mul56K (hPA 3 ξ hξ)
        (hPB a ξ hξ))
      rw [show partial2 a 3 f ξ * g ξ + partial1 3 f ξ * partial1 a g ξ =
          f ξ * 0 + 0 * partial1 a f ξ + (g ξ * partial2 a 3 f ξ + partial1 3 f ξ * partial1 a g ξ)
            by ring] at h
      exact h
    have hno3_ji : ∀ (a : Fin 6),
        siMem (siAddK (siMul56K (fhGet A.h 3 a) VB) (siMul56K (fgGet PA 3) (fgGet PB a)))
          (f ξ * partial2 3 a g ξ + partial1 a g ξ * partial1 3 f ξ +
           (g ξ * partial2 3 a f ξ + partial1 a f ξ * partial1 3 g ξ)) := fun a => by
      rw [partial2_comm (hB.diff2 ξ hξ) 3 a, partial2_comm (hA.diff2 ξ hξ) 3 a,
          show f ξ * partial2 a 3 g ξ + partial1 a g ξ * partial1 3 f ξ +
               (g ξ * partial2 a 3 f ξ + partial1 a f ξ * partial1 3 g ξ) =
               f ξ * partial2 a 3 g ξ + partial1 3 g ξ * partial1 a f ξ +
               (g ξ * partial2 a 3 f ξ + partial1 3 f ξ * partial1 a g ξ) by ring]
      exact hno3_ij a
    have hno3_33 :
        siMem (siMul56K A.h.h33 VB)
          (f ξ * partial2 3 3 g ξ + partial1 3 g ξ * partial1 3 f ξ +
           (g ξ * partial2 3 3 f ξ + partial1 3 f ξ * partial1 3 g ξ)) := by
      rw [hh3 3 ξ hξ, hg3 ξ hξ]
      have h := siMem_mul56K (hA.e_mem 3 3 ξ hξ) (hVB ξ hξ)
      rw [show partial2 3 3 f ξ * g ξ =
          f ξ * 0 + 0 * partial1 3 f ξ + (g ξ * partial2 3 3 f ξ + partial1 3 f ξ * 0) by ring] at h
      exact h
    have hswap : ∀ (a b' : Fin 6),
        siMem (meF VA VB (fhGet A.h a b') (fhGet B.h a b') (fgGet PA a) (fgGet PA b') (fgGet PB a)
          (fgGet PB b'))
          (f ξ * partial2 a b' g ξ + partial1 b' g ξ * partial1 a f ξ +
           (g ξ * partial2 a b' f ξ + partial1 b' f ξ * partial1 a g ξ)) := fun a b' => by
      rw [partial2_comm (hB.diff2 ξ hξ) a b', partial2_comm (hA.diff2 ξ hξ) a b',
          show f ξ * partial2 b' a g ξ + partial1 b' g ξ * partial1 a f ξ +
               (g ξ * partial2 b' a f ξ + partial1 b' f ξ * partial1 a g ξ) =
               f ξ * partial2 b' a g ξ + partial1 a g ξ * partial1 b' f ξ +
               (g ξ * partial2 b' a f ξ + partial1 a f ξ * partial1 b' g ξ) by ring]
      exact ht a b'
    by_cases h3i : i = 3
    · subst h3i
      by_cases h3j : j = 3
      · subst h3j; exact hno3_33
      · have heq : fhGet (aMulWithNo3 A B VA PA VB PB).h 3 j =
            siAddK (siMul56K (fhGet A.h 3 j) VB) (siMul56K (fgGet PA 3) (fgGet PB j)) := by
          fin_cases j <;> first | exact absurd rfl h3j | rfl
        rw [heq]; exact hno3_ij j
    · by_cases h3j : j = 3
      · subst h3j
        have heq : fhGet (aMulWithNo3 A B VA PA VB PB).h i 3 =
            siAddK (siMul56K (fhGet A.h 3 i) VB) (siMul56K (fgGet PA 3) (fgGet PB i)) := by
          fin_cases i <;> first | exact absurd rfl h3i | rfl
        rw [heq]; exact hno3_ji i
      · by_cases hji : j.val ≤ i.val
        · have heq : fhGet (aMulWithNo3 A B VA PA VB PB).h i j =
              meF VA VB (fhGet A.h i j) (fhGet B.h i j) (fgGet PA i) (fgGet PA j) (fgGet PB i)
                (fgGet PB j) := by
            fin_cases i <;> fin_cases j <;>
              first | rfl | exact absurd rfl h3i | exact absurd rfl h3j | (exfalso; simp at hji)
          rw [heq]; exact ht i j
        · have heq : fhGet (aMulWithNo3 A B VA PA VB PB).h i j =
              meF VA VB (fhGet A.h j i) (fhGet B.h j i) (fgGet PA j) (fgGet PA i) (fgGet PB j)
                (fgGet PB i) := by
            fin_cases i <;> fin_cases j <;>
              first | rfl | exact absurd rfl h3i | exact absurd rfl h3j | (exfalso; simp at hji)
          rw [heq]; exact hswap j i

theorem aUnary_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {u : ℝ → ℝ} {A : AJ}
    {PA : FG} {uV uFv uFb uSb : SI}
    (hA : AEncl b f A)
    (hPA : ∀ i x, boxMemV2 b x → siMem (fgGet PA i) (partial1 i f x))
    (hu : ∀ x, boxMemV2 b x → ContDiffAt ℝ 2 u (f x))
    (huV : siMem uV (u (f (boxMidV2 b))))
    (huFv : siMem uFv (deriv u (f (boxMidV2 b))))
    (huFb : ∀ x, boxMemV2 b x → siMem uFb (deriv u (f x)))
    (huSb : ∀ x, boxMemV2 b x → siMem uSb (deriv (deriv u) (f x))) :
    AEncl b (fun x => u (f x)) (aUnary A PA uV uFv uFb uSb) where
  valid := hA.valid
  diff2 := fun x hx => (hu x hx).comp x (hA.diff2 x hx)
  v_mem := huV
  g_mem := fun i => by
    have hm := hA.mid_mem
    change siMem _ (partial1 i (u ∘ f) (boxMidV2 b))
    rw [partial1_comp ((hu _ hm).of_le (by norm_num)) ((hA.diff2 _ hm).of_le (by norm_num)) i,
      mul_comm]
    have hga := hA.g_mem i
    fin_cases i <;> exact siMem_mul56K hga huFv
  e_mem := fun i j ξ hξ => by
    change siMem _ (partial2 j i (u ∘ f) ξ)
    rw [partial2_comp (hu ξ hξ) (hA.diff2 ξ hξ) j i]
    have ht : ∀ (a b' : Fin 6),
        siMem (siAddK (siMul56K (siMul56K (fgGet PA a) uSb) (fgGet PA b')) (siMul56K (fhGet A.h a
          b') uFb))
          (deriv (deriv u) (f ξ) * partial1 b' f ξ * partial1 a f ξ + deriv u (f ξ) * partial2 b' a
            f ξ) := fun a b' => by
      have h := siMem_addK (siMem_mul56K (siMem_mul56K (hPA a ξ hξ) (huSb ξ hξ)) (hPA b' ξ hξ))
                           (siMem_mul56K (hA.e_mem a b' ξ hξ) (huFb ξ hξ))
      rw [show partial1 a f ξ * deriv (deriv u) (f ξ) * partial1 b' f ξ + partial2 b' a f ξ * deriv
        u (f ξ) =
          deriv (deriv u) (f ξ) * partial1 b' f ξ * partial1 a f ξ + deriv u (f ξ) * partial2 b' a f
            ξ by ring] at h
      exact h
    by_cases hji : j.val ≤ i.val
    · have heq : fhGet (aUnary A PA uV uFv uFb uSb).h i j =
          siAddK (siMul56K (siMul56K (fgGet PA j) uSb) (fgGet PA i)) (siMul56K (fhGet A.h j i) uFb)
            := by
        fin_cases i <;> fin_cases j <;> (dsimp only at hji ⊢; first | (exfalso; omega) | rfl)
      have h' := ht j i
      rw [partial2_comm (hA.diff2 ξ hξ) i j,
          show deriv (deriv u) (f ξ) * partial1 i f ξ * partial1 j f ξ + deriv u (f ξ) * partial2 j
            i f ξ =
               deriv (deriv u) (f ξ) * partial1 j f ξ * partial1 i f ξ + deriv u (f ξ) * partial2 j
                 i f ξ by ring] at h'
      rw [heq]; exact h'
    · have heq : fhGet (aUnary A PA uV uFv uFb uSb).h i j =
          siAddK (siMul56K (siMul56K (fgGet PA i) uSb) (fgGet PA j)) (siMul56K (fhGet A.h i j) uFb)
            := by
        fin_cases i <;> fin_cases j <;> (dsimp only at hji ⊢; first | (exfalso; omega) | rfl)
      rw [heq]; exact ht i j

theorem aInvPos_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A R : AJ}
    (hA : AEncl b f A) (hok : aInvPos (mkSBox56 b) A = some R) :
    (∀ x, boxMemV2 b x → 0 < f x) ∧ AEncl b (fun x => (f x)⁻¹) R := by
  unfold aInvPos at hok; dsimp only at hok
  set VB := (aCalcVBPB (mkSBox56 b) A).1
  set PA := (aCalcVBPB (mkSBox56 b) A).2
  cases hiv : siInvPos56K A.v with
  | none => rw [hiv] at hok; cases hok
  | some iv =>
    rw [hiv] at hok
    cases hib : siInvPos56K VB with
    | none => rw [hib] at hok; cases hok
    | some ib =>
      rw [hib] at hok; injection hok with hR; subst hR
      rw [siInvPos56K_eq] at hiv hib
      have hpos : ∀ x, boxMemV2 b x → 0 < f x := fun x hx =>
        (siMem_invPos56 hib (aCalcVBPB_mem hA hx).1).1
      refine ⟨hpos, ?_⟩
      have hd1 : ∀ y : ℝ, y ≠ 0 → deriv Inv.inv y = -(y⁻¹ * y⁻¹) := fun y hy => by
        rw [(hasDerivAt_inv hy).deriv]; ring
      have hd2 : ∀ y : ℝ, y ≠ 0 → deriv (deriv Inv.inv) y = (y⁻¹ * y⁻¹) * y⁻¹ + (y⁻¹ * y⁻¹) * y⁻¹ :=
        fun y hy => by
        have hev : deriv Inv.inv =ᶠ[𝓝 y] fun z => -(z ^ 2)⁻¹ := by
          filter_upwards [isOpen_ne.mem_nhds hy] with z hz
          rw [hd1 z hz]; field_simp [hz]
        rw [hev.deriv_eq]
        have h := ((hasDerivAt_pow 2 y).inv (pow_ne_zero 2 hy)).neg
        have heq_fn : (fun z : ℝ => -(z ^ 2)⁻¹) = -((fun z : ℝ => z ^ 2)⁻¹) := rfl
        rw [heq_fn, h.deriv]; field_simp [hy]; ring
      have hm := hA.mid_mem
      have hmpos : f (boxMidV2 b) ≠ 0 := ne_of_gt (hpos _ hm)
      refine aUnary_encl hA (fun i x hx => (aCalcVBPB_mem hA hx).2 i)
        (fun x hx => contDiffAt_inv ℝ (ne_of_gt (hpos x hx)))
        (siMem_invPos56 hiv hA.v_mem).2
        (by rw [hd1 _ hmpos]; exact siMem_negK (siMem_mul56K (siMem_invPos56 hiv hA.v_mem).2
          (siMem_invPos56 hiv hA.v_mem).2))
        (fun x hx => by
          have hb := (siMem_invPos56 hib (aCalcVBPB_mem hA hx).1).2
          rw [hd1 _ (ne_of_gt (hpos x hx))]; exact siMem_negK (siMem_mul56K hb hb))
        (fun x hx => by
          have hb := (siMem_invPos56 hib (aCalcVBPB_mem hA hx).1).2
          rw [hd2 _ (ne_of_gt (hpos x hx))]
          exact siMem_dblK (siMem_mul56K (siMem_mul56K hb hb) hb))

theorem aSqrt_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {p0 p1 p2 p3 : QR} {A R : AJ}
    (hA : AEncl b f A) (hok : aSqrt (mkSBox56 b) p0 p1 p2 p3 A = some R) :
    (∀ x, boxMemV2 b x → 0 < f x) ∧ AEncl b (fun x => Real.sqrt (f x)) R := by
  unfold aSqrt at hok; dsimp only at hok
  set VB := (aCalcVBPB (mkSBox56 b) A).1
  set PA := (aCalcVBPB (mkSBox56 b) A).2
  cases huV : siSqrtBr56K A.v p0 p1 with
  | none => simp only [huV] at hok; cases hok
  | some uV =>
    simp only [huV] at hok
    cases huB : siSqrtBr56K VB p2 p3 with
    | none => simp only [huB] at hok; cases hok
    | some uB =>
      simp only [huB] at hok
      cases hfv : siInvPos56K (siDblK uV) with
      | none => simp only [hfv] at hok; cases hok
      | some fv =>
        simp only [hfv] at hok
        cases hfb : siInvPos56K (siDblK uB) with
        | none => simp only [hfb] at hok; cases hok
        | some fb =>
          simp only [hfb] at hok
          cases hi2 : siInvPos56K (siDblK VB) with
          | none => simp only [hi2] at hok; cases hok
          | some i2 =>
            simp only [hi2] at hok; injection hok with hR; subst hR
            rw [siSqrtBr56K_eq] at huV huB
            rw [siInvPos56K_eq] at hfv hfb hi2
            have hpos : ∀ x, boxMemV2 b x → 0 < f x := fun x hx => by
              have h2 := (siMem_invPos56 hi2 (siMem_dblK (aCalcVBPB_mem hA hx).1)).1
              linarith
            refine ⟨hpos, ?_⟩
            have hsd1 : ∀ y : ℝ, 0 < y → deriv Real.sqrt y = (Real.sqrt y + Real.sqrt y)⁻¹ := fun y
              hy => by
              rw [(Real.hasDerivAt_sqrt (ne_of_gt hy)).deriv]; ring
            have hsd2 : ∀ y : ℝ, 0 < y → deriv (deriv Real.sqrt) y = -((Real.sqrt y + Real.sqrt y)⁻¹
              * (y + y)⁻¹) := fun y hy => by
              have hev : deriv Real.sqrt =ᶠ[𝓝 y] fun z => (Real.sqrt z + Real.sqrt z)⁻¹ := by
                filter_upwards [Ioi_mem_nhds hy] with z hz; exact hsd1 z hz
              rw [hev.deriv_eq]
              have hs := Real.hasDerivAt_sqrt (ne_of_gt hy)
              have hne : Real.sqrt y + Real.sqrt y ≠ 0 := by linarith [Real.sqrt_pos.mpr hy]
              have h := (hs.add hs).inv hne
              have heq_fn : (fun z : ℝ => (Real.sqrt z + Real.sqrt z)⁻¹) = (Real.sqrt + Real.sqrt)⁻¹
                := rfl
              rw [heq_fn, h.deriv]
              have hsq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt (le_of_lt hy)
              dsimp only [Pi.add_apply]
              field_simp [hne, ne_of_gt hy, ne_of_gt (Real.sqrt_pos.mpr hy)]
              nlinarith
            have hm := hA.mid_mem
            have hsV := (siMem_sqrtBr56 huV hA.v_mem).2
            refine aUnary_encl hA (fun i x hx => (aCalcVBPB_mem hA hx).2 i)
              (fun x hx => Real.contDiffAt_sqrt (ne_of_gt (hpos x hx)))
              hsV
              (by rw [hsd1 _ (hpos _ hm)]; exact (siMem_invPos56 hfv (siMem_dblK hsV)).2)
              (fun x hx => by
                have hsB := (siMem_sqrtBr56 huB (aCalcVBPB_mem hA hx).1).2
                rw [hsd1 _ (hpos x hx)]; exact (siMem_invPos56 hfb (siMem_dblK hsB)).2)
              (fun x hx => by
                have hsB := (siMem_sqrtBr56 huB (aCalcVBPB_mem hA hx).1).2
                rw [hsd2 _ (hpos x hx)]
                exact siMem_negK (siMem_mul56K (siMem_invPos56 hfb (siMem_dblK hsB)).2
                  (siMem_invPos56 hi2 (siMem_dblK (aCalcVBPB_mem hA hx).1)).2))

theorem aAtan_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ} (hA : AEncl b f A) :
    AEncl b (fun x => Real.arctan (f x)) (aAtan (mkSBox56 b) A) := by
  unfold aAtan; dsimp only
  have h1 : ∀ y : ℝ, deriv Real.arctan y = (1 + y ^ 2)⁻¹ := fun y => by
    rw [(Real.hasDerivAt_arctan y).deriv, one_div]
  have h2 : ∀ y : ℝ, deriv (deriv Real.arctan) y = -(2 * y) / (1 + y ^ 2) ^ 2 := fun y => by
    rw [show deriv Real.arctan = fun z => (1 + z ^ 2)⁻¹ from funext h1]
    have hpos : 1 + y ^ 2 ≠ 0 := by positivity
    have hd := ((hasDerivAt_pow 2 y).const_add 1).inv hpos
    have heq_fn : (fun z : ℝ => (1 + z ^ 2)⁻¹) = (fun z : ℝ => 1 + z ^ 2)⁻¹ := rfl
    rw [heq_fn, hd.deriv]; ring
  have hcap : ∀ {VB : SI} {v : ℝ}, siMem VB v → siMem (siCapTight56 VB) (-(2 * v) / (1 + v ^ 2) ^ 2)
    := by
    intro VB v hv; convert siMem_capTight56 hv using 1; ring
  refine aUnary_encl hA (fun i x hx => (aCalcVBPB_mem hA hx).2 i)
    (fun _ _ => (Real.contDiff_arctan (n := (2 : WithTop ℕ∞))).contDiffAt)
    (by rw [siAtanValue56K_eq]; exact siMem_atanValue56 hA.v_mem)
    (by rw [siAtanFirst56K_eq, h1]; exact siMem_atanFirst56 hA.v_mem)
    (fun x hx => by rw [siAtanFirst56K_eq, h1]; exact siMem_atanFirst56 (aCalcVBPB_mem hA hx).1)
    (fun x hx => by rw [siCapTight56K_eq, h2]; exact hcap (aCalcVBPB_mem hA hx).1)

private theorem fhGet_aMulByLin1 (A : AJ) (VA : SI) (PA : FG) (k i j : Fin 6) (bv bg bVB : SI) :
    fhGet (aMulByLin1 A VA PA k.val bv bg bVB).h i j =
      let t := siMul56K (fhGet A.h i j) bVB
      if i = k ∧ j = k then siAddK t (siDblK (siMul56K bg (fgGet PA k)))
      else if i = k then siAddK t (siMul56K bg (fgGet PA j))
      else if j = k then siAddK t (siMul56K bg (fgGet PA i))
      else t := by
  have hpk : (match k.val with
      | 0 => PA.g0 | 1 => PA.g1 | 2 => PA.g2 | 3 => PA.g3 | 4 => PA.g4 | _ => PA.g5) = fgGet PA k :=
        by
    fin_cases k <;> rfl
  have hmod : ∀ m : Fin 6, (⟨m.val % 6, Nat.mod_lt m.val (by decide)⟩ : Fin 6) = m :=
    fun m => Fin.ext (Nat.mod_eq_of_lt m.isLt)
  have hcore : ∀ (a b : Fin 6),
      (let pAk := match k.val with | 0 => PA.g0 | 1 => PA.g1 | 2 => PA.g2 | 3 => PA.g3 | 4 => PA.g4
        | _ => PA.g5
       let t := siMul56K (fhGet A.h a b) bVB
       if (a.val == k.val && b.val == k.val) = true then siAddK t (siDblK (siMul56K bg pAk))
       else if (a.val == k.val) = true then siAddK t (siMul56K bg (fgGet PA ⟨b.val % 6, Nat.mod_lt
         b.val (by decide)⟩))
       else if (b.val == k.val) = true then siAddK t (siMul56K bg (fgGet PA ⟨a.val % 6, Nat.mod_lt
         a.val (by decide)⟩))
       else t) =
      (let t := siMul56K (fhGet A.h a b) bVB
       if a = k ∧ b = k then siAddK t (siDblK (siMul56K bg (fgGet PA k)))
       else if a = k then siAddK t (siMul56K bg (fgGet PA b))
       else if b = k then siAddK t (siMul56K bg (fgGet PA a))
       else t) := by
    intro a b; dsimp only; rw [hpk, hmod a, hmod b]
    by_cases ha : a = k <;> by_cases hb : b = k <;> simp [ha, hb, Fin.val_ne_of_ne]
  have hsym : ∀ (a b : Fin 6),
      (let t := siMul56K (fhGet A.h b a) bVB
       if b = k ∧ a = k then siAddK t (siDblK (siMul56K bg (fgGet PA k)))
       else if b = k then siAddK t (siMul56K bg (fgGet PA a))
       else if a = k then siAddK t (siMul56K bg (fgGet PA b))
       else t) =
      (let t := siMul56K (fhGet A.h a b) bVB
       if a = k ∧ b = k then siAddK t (siDblK (siMul56K bg (fgGet PA k)))
       else if a = k then siAddK t (siMul56K bg (fgGet PA b))
       else if b = k then siAddK t (siMul56K bg (fgGet PA a))
       else t) := by
    intro a b; dsimp only; rw [fhGet_comm A.h b a]
    by_cases ha : a = k <;> by_cases hb : b = k <;> simp [ha, hb]
  have hle_eq : ∀ a b : Fin 6, b.val ≤ a.val →
      fhGet (aMulByLin1 A VA PA k.val bv bg bVB).h a b =
        (let pAk := match k.val with | 0 => PA.g0 | 1 => PA.g1 | 2 => PA.g2 | 3 => PA.g3 | 4 =>
          PA.g4 | _ => PA.g5
         let t := siMul56K (fhGet A.h a b) bVB
         if (a.val == k.val && b.val == k.val) = true then siAddK t (siDblK (siMul56K bg pAk))
         else if (a.val == k.val) = true then siAddK t (siMul56K bg (fgGet PA ⟨b.val % 6, Nat.mod_lt
           b.val (by decide)⟩))
         else if (b.val == k.val) = true then siAddK t (siMul56K bg (fgGet PA ⟨a.val % 6, Nat.mod_lt
           a.val (by decide)⟩))
         else t) := by
    intro a b hle
    fin_cases a <;> fin_cases b <;> (dsimp only at hle ⊢; first | (exfalso; omega) | rfl)
  by_cases hji : j.val ≤ i.val
  · rw [hle_eq i j hji]; exact hcore i j
  · have hij : i.val ≤ j.val := Nat.le_of_not_le hji
    rw [fhGet_comm _ j i, hle_eq j i hij]; exact (hcore j i).trans (hsym i j)

theorem aMulByLin1_encl {b : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A : AJ}
    {VA : SI} {PA : FG} (k : Fin 6) {c0 c1 : ℝ} {bv bg bVB : SI}
    (hA : AEncl b f A)
    (hPA : ∀ i x, boxMemV2 b x → siMem (fgGet PA i) (partial1 i f x))
    (hbv : siMem bv (c0 + c1 * boxMidV2 b k))
    (hbg : siMem bg c1)
    (hbVB : ∀ x, boxMemV2 b x → siMem bVB (c0 + c1 * x k)) :
    AEncl b (fun x => f x * (c0 + c1 * x k)) (aMulByLin1 A VA PA k.val bv bg bVB) where
  valid := hA.valid
  diff2 := fun x hx => (hA.diff2 x hx).mul (contDiffAt_const.add (contDiffAt_const.mul
    (contDiff_coord6 k).contDiffAt))
  v_mem := siMem_mul56K hA.v_mem hbv
  g_mem := fun i => by
    have hm := hA.mid_mem
    have hlin : ContDiffAt ℝ 2 (fun x : Fin 6 → ℝ => c0 + c1 * x k) (boxMidV2 b) :=
      contDiffAt_const.add (contDiffAt_const.mul (contDiff_coord6 k).contDiffAt)
    rw [partial1_mul ((hA.diff2 _ hm).of_le (by norm_num)) (hlin.of_le (by norm_num)) i]
    have hpl : partial1 i (fun x : Fin 6 → ℝ => c0 + c1 * x k) (boxMidV2 b) = if i = k then c1 else
      0 := by
      have hf : HasFDerivAt (fun x : Fin 6 → ℝ => c0 + c1 * x k) (c1 • ContinuousLinearMap.proj k)
        (boxMidV2 b) :=
        ((hasFDerivAt_const c0 _).add ((hasFDerivAt_coord6 k _).const_mul c1)).congr_fderiv (by ext
          v; simp)
      unfold partial1; rw [hf.fderiv]; by_cases hik : i = k <;> simp [coord, hik]
    rw [hpl]
    by_cases hik : i = k
    · subst hik; have hga := hA.g_mem i
      have h := siMem_addK (siMem_mul56K hbg hA.v_mem) (siMem_mul56K hga hbv)
      have heq : f (boxMidV2 b) * c1 + (c0 + c1 * boxMidV2 b i) * partial1 i f (boxMidV2 b) =
          c1 * f (boxMidV2 b) + partial1 i f (boxMidV2 b) * (c0 + c1 * boxMidV2 b i) := by ring
      rw [ite_eq_left rfl, heq]
      fin_cases i <;> simpa [aMulByLin1, fgGet] using h
    · have hga := hA.g_mem i
      have h := siMem_mul56K hga hbv
      rw [ite_eq_right hik, mul_zero, zero_add, mul_comm]
      have hgf : fgGet (aMulByLin1 A VA PA k.val bv bg bVB).g i = siMul56K (fgGet A.g i) bv := by
        have hne : (i.val == k.val) = false := by simp [Fin.val_ne_of_ne hik]
        fin_cases i <;> simp [aMulByLin1, fgGet, hne]
      rw [hgf]; exact h
  e_mem := fun i j ξ hξ => by
    have hlin : ContDiffAt ℝ 2 (fun x : Fin 6 → ℝ => c0 + c1 * x k) ξ :=
      contDiffAt_const.add (contDiffAt_const.mul (contDiff_coord6 k).contDiffAt)
    rw [partial2_mul (hA.diff2 ξ hξ) hlin j i]
    have hpl : ∀ m y, partial1 m (fun x : Fin 6 → ℝ => c0 + c1 * x k) y = if m = k then c1 else 0 :=
      fun m y => by
      have hf : HasFDerivAt (fun x : Fin 6 → ℝ => c0 + c1 * x k) (c1 • ContinuousLinearMap.proj k) y
        :=
        ((hasFDerivAt_const c0 _).add ((hasFDerivAt_coord6 k _).const_mul c1)).congr_fderiv (by ext
          v; simp)
      unfold partial1; rw [hf.fderiv]; by_cases hmk : m = k <;> simp [coord, hmk]
    have hpl2 : partial2 j i (fun x : Fin 6 → ℝ => c0 + c1 * x k) ξ = 0 := by
      unfold partial2; rw [show (fun y => partial1 i (fun x : Fin 6 → ℝ => c0 + c1 * x k) y) =
        fun _ => if i = k then c1 else 0 from funext (hpl i)]; simp
    rw [hpl, hpl, hpl2, mul_zero, zero_add]
    have hbt := hbVB ξ hξ
    have he := hA.e_mem i j ξ hξ
    rw [fhGet_aMulByLin1 A VA PA k i j bv bg bVB]; dsimp only
    by_cases hi : i = k <;> by_cases hj : j = k
    · subst hi; subst hj; simp only [and_self, ↓reduceIte]
      convert siMem_addK (siMem_mul56K he hbt) (siMem_dblK (siMem_mul56K hbg (hPA j ξ hξ))) using 1;
        ring
    · subst hi; simp only [hj, and_false, ↓reduceIte, mul_zero]
      convert siMem_addK (siMem_mul56K he hbt) (siMem_mul56K hbg (hPA j ξ hξ)) using 1; ring
    · subst hj; simp only [hi, false_and, ↓reduceIte, zero_mul, zero_add]
      convert siMem_addK (siMem_mul56K he hbt) (siMem_mul56K hbg (hPA i ξ hξ)) using 1; ring
    · simp only [hi, hj, and_false, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add]
      convert siMem_mul56K he hbt using 1; ring

private theorem partial1_comp_equiv (p : Fin 6 ≃ Fin 6) {f : (Fin 6 → ℝ) → ℝ} {x : Fin 6 → ℝ}
    (hf : DifferentiableAt ℝ f (fun k => x (p k))) (i : Fin 6) :
    partial1 i (fun y => f (fun k => y (p k))) x = partial1 (p.symm i) f (fun k => x (p k)) := by
  let L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) := ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj
    (p k)
  unfold partial1
  change (fderiv ℝ (f ∘ L) x) _ = _
  rw [(hf.hasFDerivAt.comp x L.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
  congr 1; funext k; simp only [L, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply,
    coord, Pi.single_apply, Equiv.eq_symm_apply]

private theorem partial2_comp_equiv (p : Fin 6 ≃ Fin 6) {f : (Fin 6 → ℝ) → ℝ} {x : Fin 6 → ℝ}
    (hf : ContDiffAt ℝ 2 f (fun k => x (p k))) (i j : Fin 6) :
    partial2 j i (fun y => f (fun k => y (p k))) x =
      partial2 (p.symm j) (p.symm i) f (fun k => x (p k)) := by
  let L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) := ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj
    (p k)
  have hcdL : ContDiffAt ℝ 2 (fun y : Fin 6 → ℝ => fun k => y (p k)) x := L.contDiff.contDiffAt
  have hev : (fun y => partial1 i (fun z => f (fun k => z (p k))) y) =ᶠ[𝓝 x]
      (fun y => partial1 (p.symm i) f (fun k => y (p k))) := by
    have hd : ∀ᶠ z in 𝓝 (fun k => x (p k)), DifferentiableAt ℝ f z :=
      (hf.eventually (by norm_num)).mono fun z hz => hz.differentiableAt (by norm_num)
    filter_upwards [hcdL.continuousAt.eventually hd] with y hy
    exact partial1_comp_equiv p hy i
  unfold partial2; rw [hev.fderiv_eq]
  exact partial1_comp_equiv p (differentiableAt_partial1 hf (p.symm i)) j

theorem aEncl_comp_equiv (p : Fin 6 ≃ Fin 6) {b bp : CBox6} {f : (Fin 6 → ℝ) → ℝ} {A Ap : AJ}
    (hvalid : boxValidB b.lo b.hi = true)
    (hbp_lo : ∀ k, bp.lo k = b.lo (p k)) (hbp_hi : ∀ k, bp.hi k = b.hi (p k))
    (hA : AEncl bp f A)
    (hv : Ap.v = A.v)
    (hg : ∀ i, fgGet Ap.g i = fgGet A.g (p.symm i))
    (hh : ∀ i j, fhGet Ap.h i j = fhGet A.h (p.symm i) (p.symm j)) :
    AEncl b (fun x => f (fun k => x (p k))) Ap := by
  let L : (Fin 6 → ℝ) →L[ℝ] (Fin 6 → ℝ) := ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj
    (p k)
  have hmem_p : ∀ x, boxMemV2 b x → boxMemV2 bp (fun k => x (p k)) := fun x hx k => by
    simp only [boxMemV2, hbp_lo, hbp_hi] at hx ⊢; exact hx (p k)
  have hmid_p : (fun k => boxMidV2 b (p k)) = boxMidV2 bp := by
    funext k; simp only [boxMidV2, qrMid, hbp_lo, hbp_hi]
  refine ⟨hvalid, fun x hx => (hA.diff2 _ (hmem_p x hx)).comp x L.contDiff.contDiffAt, ?_, ?_, ?_⟩
  · rw [hv, hmid_p]; exact hA.v_mem
  · intro i
    rw [hg i, partial1_comp_equiv p (by rw [hmid_p]; exact (hA.diff2 _ hA.mid_mem).differentiableAt
      (by norm_num)) i, hmid_p]
    exact hA.g_mem (p.symm i)
  · intro i j ξ hξ
    rw [hh i j, partial2_comp_equiv p (hA.diff2 _ (hmem_p ξ hξ)) i j]
    exact hA.e_mem (p.symm i) (p.symm j) _ (hmem_p ξ hξ)

/-! ## 4. Shared `arctan` Möbius Identities & Generic `evalDihMobiusFromDen` Soundness -/

theorem arctan_eq_pi4_sub {t : ℝ} (ht : -1 < t) :
    Real.arctan t = Real.pi / 4 - Real.arctan ((1 - t) / (1 + t)) := by
  have h1 : 0 < 1 + t := by linarith
  set u : ℝ := (1 - t) / (1 + t)
  have hu_gt_neg1 : -1 < u := by
    have : u + 1 = 2 / (1 + t) := by dsimp [u]; field_simp [h1.ne']; ring
    linarith [show 0 < u + 1 by rw [this]; positivity]
  have hu_lt : Real.arctan u < Real.pi / 2 := Real.arctan_lt_pi_div_two u
  have hu_gt : -(Real.pi / 4) < Real.arctan u := by
    have := Real.arctan_strictMono hu_gt_neg1
    rwa [Real.arctan_neg, Real.arctan_one] at this
  have h2 : -(Real.pi / 2) < Real.pi / 4 - Real.arctan u := by linarith
  have h3 : Real.pi / 4 - Real.arctan u < Real.pi / 2 := by linarith
  rw [← Real.arctan_tan h2 h3]; congr 1
  rw [Real.tan_eq_sin_div_cos, Real.sin_sub, Real.cos_sub, Real.sin_pi_div_four,
    Real.cos_pi_div_four,
      Real.sin_arctan, Real.cos_arctan]
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  have hsq : Real.sqrt (1 + u ^ 2) ≠ 0 := by positivity
  field_simp [hs2, hsq, h1.ne']; dsimp [u]; field_simp [h1.ne']; ring

theorem arctan_eq_pi4_add {t : ℝ} (ht : -1 < t) :
    Real.arctan t = Real.pi / 4 + Real.arctan ((t - 1) / (t + 1)) := by
  have h := arctan_eq_pi4_sub ht
  have heq : (t - 1) / (t + 1) = -((1 - t) / (1 + t)) := by ring
  rw [heq, Real.arctan_neg]; linarith

theorem arctan_shift_lo {t : ℝ} (ht : t < 1) :
    Real.pi / 4 + Real.arctan ((t + 1) * (1 - t)⁻¹) = Real.pi / 2 + Real.arctan t := by
  have h := Real.arctan_add (x := t) (y := 1) (by linarith)
  rw [Real.arctan_one] at h
  have hdiv : (t + 1) / (1 - t * 1) = (t + 1) * (1 - t)⁻¹ := by rw [mul_one, div_eq_mul_inv]
  rw [hdiv] at h; linarith

theorem arctan_shift_hi {t : ℝ} (ht : -1 < t) :
    3 * (Real.pi / 4) + Real.arctan ((t - 1) * (t + 1)⁻¹) = Real.pi / 2 + Real.arctan t := by
  have h := Real.arctan_add (x := t) (y := -1) (by linarith)
  rw [Real.arctan_neg, Real.arctan_one] at h
  have hdiv : (t + -1) / (1 - t * -1) = (t - 1) * (t + 1)⁻¹ := by
    rw [show t + -1 = t - 1 by ring, show 1 - t * -1 = t + 1 by ring, div_eq_mul_inv]
  rw [hdiv] at h; linarith

theorem evalDihMobiusFromDen_encl {b : CBox6}
    (hpi2 : siMem siPi2 (Real.pi / 2)) (hpi4 : siMem siPi4 (Real.pi / 4))
    {fDih den0F d4F : (Fin 6 → ℝ) → ℝ} {den0 dxOpp : AJ} {sm : Nat} {R : AJ}
    (hden0 : AEncl b den0F den0) (hdx : AEncl b d4F dxOpp)
    (hden0_pos : ∀ x, boxMemV2 b x → 0 < den0F x)
    (hden0_cont : Continuous den0F)
    (hopen_eq : ∀ x, boxMemV2 b x → ∀ᶠ y in 𝓝 x, 0 < den0F y ∧ fDih y = Real.pi / 2 + Real.arctan
      (-(d4F y) * (den0F y)⁻¹))
    (hres : evalDihMobiusFromDen (mkSBox56 b) den0 dxOpp sm = some R) :
    AEncl b fDih R := by
  set box := mkSBox56 b
  unfold evalDihMobiusFromDen at hres; dsimp only at hres
  match hm : sm % 4 with
  | 0 =>
    simp only [hm] at hres
    obtain ⟨iD, hiD, hres⟩ := opt_some hres
    injection hres with hR; subst hR
    obtain ⟨_, hiDA⟩ := aInvPos_encl hden0 hiD
    have hmul := aMulWith_encl (aNeg_encl hdx) hiDA
      (VA := siNegK (aCalcVBPB box dxOpp).1) (PA := fgNeg (aCalcVBPB box dxOpp).2)
      (VB := (aCalcVBPB box iD).1) (PB := (aCalcVBPB box iD).2)
      (fun x hx => siMem_negK (aCalcVBPB_mem hdx hx).1)
      (fun i x hx => by
        have hp : partial1 i (fun y => -d4F y) x = -partial1 i d4F x := by
          unfold partial1; change (fderiv ℝ (-d4F) x) _ = _; rw [fderiv_neg]; rfl
        have hfg : fgGet (fgNeg (aCalcVBPB box dxOpp).2) i = siNegK (fgGet (aCalcVBPB box dxOpp).2
          i) := by
          fin_cases i <;> rfl
        rw [hfg, hp]; exact siMem_negK ((aCalcVBPB_mem hdx hx).2 i))
      (fun x hx => (aCalcVBPB_mem hiDA hx).1)
      (fun i x hx => (aCalcVBPB_mem hiDA hx).2 i)
    refine aEncl_of_ev (aEncl_const_add (aAtan_encl hmul) hpi2) fun x hx => ?_
    filter_upwards [hopen_eq x hx] with y ⟨_, heq⟩
    exact heq.symm
  | 1 =>
    simp only [hm] at hres
    obtain ⟨iD, hiD, hres⟩ := opt_some hres
    injection hres with hR; subst hR
    have hnum := aSub_encl hden0 hdx
    have hden := aAdd_encl hden0 hdx
    obtain ⟨hden_pos, hiDA⟩ := aInvPos_encl hden hiD
    have hmul := aMulWith_encl hnum hiDA
      (fun x hx => (aCalcVBPB_mem hnum hx).1) (fun i x hx => (aCalcVBPB_mem hnum hx).2 i)
      (fun x hx => (aCalcVBPB_mem hiDA hx).1) (fun i x hx => (aCalcVBPB_mem hiDA hx).2 i)
    refine aEncl_of_ev (aEncl_const_add (aAtan_encl hmul) hpi4) fun x hx => ?_
    have ho := (hopen_eq x hx).and ((hden.diff2 x hx).continuousAt.eventually (isOpen_Ioi.mem_nhds
      (hden_pos x hx)))
    filter_upwards [ho] with y ⟨⟨hd0, heq⟩, hyden⟩
    set t : ℝ := -d4F y * (den0F y)⁻¹
    have hnt : -1 < -t := by
      have : 1 - t = (den0F y + d4F y) / den0F y := by dsimp [t]; field_simp [hd0.ne']; ring
      linarith [show 0 < 1 - t by rw [this]; exact div_pos hyden hd0]
    have hid := arctan_eq_pi4_sub hnt; rw [Real.arctan_neg] at hid
    have hfrac : (1 - -t) / (1 + -t) = (den0F y - d4F y) * (den0F y + d4F y)⁻¹ := by
      dsimp [t]; field_simp [hd0.ne', hyden.ne']
    rw [hfrac] at hid; rw [heq]; dsimp [t] at hid; linarith
  | _ + 2 =>
    simp only [hm] at hres
    obtain ⟨iD, hiD, hres⟩ := opt_some hres
    injection hres with hR; subst hR
    have hnum := aSub_encl (aNeg_encl hdx) hden0
    have hden := aSub_encl hden0 hdx
    obtain ⟨hden_pos, hiDA⟩ := aInvPos_encl hden hiD
    have hmul := aMulWith_encl hnum hiDA
      (fun x hx => (aCalcVBPB_mem hnum hx).1) (fun i x hx => (aCalcVBPB_mem hnum hx).2 i)
      (fun x hx => (aCalcVBPB_mem hiDA hx).1) (fun i x hx => (aCalcVBPB_mem hiDA hx).2 i)
    refine aEncl_of_ev (aEncl_const_add (aAtan_encl hmul) (siMem_addK hpi2 hpi4)) fun x hx => ?_
    have ho := (hopen_eq x hx).and ((hden.diff2 x hx).continuousAt.eventually (isOpen_Ioi.mem_nhds
      (hden_pos x hx)))
    filter_upwards [ho] with y ⟨⟨hd0, heq⟩, hyden⟩
    set t : ℝ := -d4F y * (den0F y)⁻¹
    have ht : -1 < t := by
      have : t + 1 = (den0F y - d4F y) / den0F y := by dsimp [t]; field_simp [hd0.ne']; ring
      linarith [show 0 < t + 1 by rw [this]; exact div_pos hyden hd0]
    have hid := arctan_eq_pi4_add ht
    have hfrac : (t - 1) / (t + 1) = (-d4F y - den0F y) * (den0F y - d4F y)⁻¹ := by
      have hne2 : -d4F y + den0F y ≠ 0 := by linarith
      dsimp [t]; field_simp [hd0.ne', hyden.ne', hne2]; ring
    rw [hfrac] at hid; rw [heq]; dsimp [t] at hid; linarith

end Kepler.Nli.Engines.AnalyticBase56
