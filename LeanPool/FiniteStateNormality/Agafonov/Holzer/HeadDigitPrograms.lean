/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.HeadDigitSweep

/-!
# Concrete radix-register programs

Holzer (2002), Theorem 6, reverse inclusion. A carry scans the
least significant digit first; a maximal digit is swept to the
opposite marker before carrying into the remaining digits.
Borrow is the same operation on reflected digits.
-/

@[expose] public section



namespace Agafonov.Holzer

open Logspace

/-- Drop the least significant physical digit (Holzer, Theorem 6). -/
def headRegTail {k d : ℕ} (R : HeadReg k (d + 1)) : HeadReg k d where
  toFun j := R j.succ
  inj' i j h := by
    have he := R.injective h
    apply Fin.ext
    have hv := congrArg Fin.val he
    change i.val+1=j.val+1 at hv
    omega

private theorem tail_mem {k d : ℕ} (R : HeadReg k (d + 1)) {i : Fin k}
    (h : i ∈ headRegHeads (headRegTail R)) : i ∈ headRegHeads R := by
  obtain ⟨j,hj⟩ := h
  exact ⟨j.succ,hj⟩

private theorem low_mem {k d : ℕ} (R : HeadReg k (d + 1)) :
    R 0 ∈ headRegHeads R := ⟨0,rfl⟩

private theorem low_not_tail {k d : ℕ} (R : HeadReg k (d + 1)) :
    R 0 ∉ headRegHeads (headRegTail R) := by
  rintro ⟨j,hj⟩
  have he : j.succ=(0 : Fin (d+1)) := R.injective hj
  have hv := congrArg Fin.val he
  change j.val+1=0 at hv
  omega

private theorem tail_not_low {k d : ℕ} (R : HeadReg k (d + 1)) (j : Fin d) :
    headRegTail R j ∉ ({R 0} : Set (Fin k)) := by
  intro h
  have he : headRegTail R j=R 0 := Set.mem_singleton_iff.mp h
  exact low_not_tail R ⟨j,he⟩

private theorem frame_low {k d n : ℕ} (R : HeadReg k (d + 1))
    {p q : HeadPos k n} (h : HeadFrame {R 0} p q) :
    HeadFrame (headRegHeads R) p q := by
  intro j hj
  apply h
  intro he
  have hji : j=R 0 := Set.mem_singleton_iff.mp he
  subst j
  exact hj (low_mem R)

private theorem frame_tail {k d n : ℕ} (R : HeadReg k (d + 1))
    {p q : HeadPos k n} (h : HeadFrame (headRegHeads (headRegTail R)) p q) :
    HeadFrame (headRegHeads R) p q :=
  fun j hj => h j (fun he => hj (tail_mem R he))

private theorem frame_trans {k n : ℕ} {S : Set (Fin k)}
    {p q v : HeadPos k n} (hp : HeadFrame S p q) (hq : HeadFrame S q v) :
    HeadFrame S p v :=
  fun j hj => (hq j hj).trans (hp j hj)

/-- The oriented register value is the ordinary value for increment
and its digitwise reflection for decrement (Holzer, Theorem 6). -/
def headOrientedValue {k d n : ℕ} (up : Bool) (R : HeadReg k d)
    (p : HeadPos k n) : ℕ :=
  headRadixValue (n+2) (fun j => headRadixOrient up (p (R j)))

private theorem oriented_cons {k d n : ℕ} (up : Bool)
    (R : HeadReg k (d + 1)) (p : HeadPos k n) :
    headOrientedValue up R p =
      (headRadixOrient up (p (R 0))).val +
        (n+2)*headOrientedValue up (headRegTail R) p :=
  headRadixValue_cons (n+2) _

private theorem oriented_tail_frame {k d n : ℕ} (up : Bool)
    (R : HeadReg k (d + 1)) {p q : HeadPos k n}
    (h : HeadFrame {R 0} p q) :
    headOrientedValue up (headRegTail R) q =
      headOrientedValue up (headRegTail R) p := by
  unfold headOrientedValue
  apply congrArg (headRadixValue (n+2) (d := d))
  funext j
  rw [h _ (tail_not_low R j)]

private theorem cap_succ (n d : ℕ) :
    headCap n (d+1)=(n+2)*headCap n d := by
  unfold headCap
  rw [pow_succ']

private theorem opposite_endpoint (up : Bool) {b : ℕ} (a : Fin b)
    (h : (headRadixOrient (!up) a).val + 1 = b) :
    (headRadixOrient up a).val=0 := by
  have ha := a.isLt
  cases up with
  | true =>
      change b-1-a.val+1=b at h
      change a.val=0
      omega
  | false =>
      change a.val+1=b at h
      change b-1-a.val=0
      omega

/-- A carry in the chosen orientation; true means carry past the
most significant digit (Holzer, Theorem 6). -/
def headCarry {k : ℕ} (up : Bool) : (d : ℕ) → HeadReg k d → HeadProg k Bool
  | 0,_ => .ret true
  | d+1,R => headBind (.read (R 0)) (fun a =>
      if a=headDigitEnd up then
        headSeq (headDigitSeek (!up) (R 0)) (headCarry up d (headRegTail R))
      else headSeq (headInputMove (R 0) (headDigitToward up)) (.ret false))

/-- The oriented carry has no nondeterministic selection
(Holzer, Theorem 6). -/
theorem headCarry_det {k : ℕ} (up : Bool) (d : ℕ) (R : HeadReg k d) :
    HeadDet (headCarry up d R) := by
  induction d with
  | zero => exact HeadDet.ret true
  | succ d ih =>
      rw [headCarry]
      apply HeadDet.bind (HeadDet.read (R 0))
      intro a
      split
      · exact headSeq_det (headDigitSeek_det (!up) (R 0)) (ih (headRegTail R))
      · exact headSeq_det (headInputMove_holds k (R 0) (headDigitToward up)).1
          (HeadDet.ret false)

private theorem carry_return {k d : ℕ} (up : Bool) (R : HeadReg k (d + 1))
    (w : List Bool) (p q v : HeadPos k w.length) (f : Bool)
    (h : headMarkInput (HolzerRead w (p (R 0))) = headDigitEnd up)
    (hs : HeadExec w (headDigitSeek (!up) (R 0)) p () q)
    (hr : HeadExec w (headCarry up d (headRegTail R)) q f v) :
    HeadExec w (headCarry up (d+1) R) p f v := by
  rw [headCarry,headExec_bind_iff]
  refine ⟨_,p,HeadExec.read (R 0) p,?_⟩
  rw [ite_eq_left h,headExec_seq_iff]
  exact ⟨q,hs,hr⟩

private theorem carry_stop {k d : ℕ} (up : Bool) (R : HeadReg k (d + 1))
    (w : List Bool) (p q : HeadPos k w.length)
    (h : headMarkInput (HolzerRead w (p (R 0))) ≠ headDigitEnd up)
    (hs : HeadExec w (headInputMove (R 0) (headDigitToward up)) p () q) :
    HeadExec w (headCarry up (d+1) R) p false q := by
  rw [headCarry,headExec_bind_iff]
  refine ⟨_,p,HeadExec.read (R 0) p,?_⟩
  rw [ite_eq_right h,headExec_seq_iff]
  exact ⟨q,hs,HeadExec.ret false q⟩

private theorem carry_balance_lift (b U x y a : ℕ) (f : Bool)
    (ha : a + 1 = b) (h : y + (if f then U else 0) = x + 1) :
    b*y+(if f then b*U else 0)=a+b*x+1 := by
  have he := congrArg (fun z : ℕ => b*z) h
  simp only [Nat.mul_add,Nat.mul_one] at he
  cases f with
  | false =>
      change b*y+b*0=b*x+b at he
      rw [Nat.mul_zero] at he
      change b*y+0=a+b*x+1
      omega
  | true =>
      change b*y+b*U=b*x+b at he
      change b*y+b*U=a+b*x+1
      omega

/-- Total execution of the carry routine and its exact balance
equation, including the carry out of an empty register
(Holzer, Theorem 6). -/
theorem headCarry_exists {k : ℕ} (up : Bool) (d : ℕ) (R : HeadReg k d)
    (w : List Bool) (p : HeadPos k w.length) :
    ∃ f q, HeadExec w (headCarry up d R) p f q ∧
      HeadFrame (headRegHeads R) p q ∧
      headOrientedValue up R q+(if f then headCap w.length d else 0) =
        headOrientedValue up R p+1 := by
  induction d generalizing p with
  | zero =>
      refine ⟨true,p,HeadExec.ret true p,fun _ _ => rfl,?_⟩
      simp [headOrientedValue,headRadixValue_nil,headCap]
  | succ d ih =>
      by_cases h : headMarkInput (HolzerRead w (p (R 0)))=headDigitEnd up
      · have hmax := (headDigitEnd_iff up w (p (R 0))).mp h
        have hs := (headDigitSeek_spec (!up) (R 0)).2 w p trivial
        obtain ⟨r,q,hq⟩ := hs.1
        cases r
        obtain ⟨hf,he⟩ := (hs.2 () q).mp hq
        have hz := opposite_endpoint up (q (R 0)) he
        obtain ⟨f,v,hv,hfr,hbal⟩ := ih (headRegTail R) q
        have hlow : v (R 0)=q (R 0) := hfr _ (low_not_tail R)
        have htail := oriented_tail_frame up R hf
        rw [htail] at hbal
        refine ⟨f,v,carry_return up R w p q v f h hq hv,
          frame_trans (frame_low R hf) (frame_tail R hfr),?_⟩
        rw [oriented_cons up R v,oriented_cons up R p,hlow,hz,Nat.zero_add,cap_succ]
        exact carry_balance_lift _ _ _ _ _ f hmax hbal
      · have hne : (headRadixOrient up (p (R 0))).val+1 ≠ w.length+2 :=
          fun he => h ((headDigitEnd_iff up w (p (R 0))).mpr he)
        have hb := (headRadixOrient up (p (R 0))).isLt
        have hlt : (headRadixOrient up (p (R 0))).val+1<w.length+2 := by omega
        have hs := (headInputMove_holds k (R 0) (headDigitToward up)).2 w p trivial
        obtain ⟨r,q,hq⟩ := hs.1
        cases r
        obtain ⟨hf,he⟩ := (hs.2 () q).mp hq
        have hd := headDigitToward_value up w (p (R 0)) (q (R 0)) hlt he
        have htail := oriented_tail_frame up R hf
        refine ⟨false,q,carry_stop up R w p q h hq,frame_low R hf,?_⟩
        rw [oriented_cons up R q,oriented_cons up R p,hd,htail]
        change (headRadixOrient up (p (R 0))).val+1+
          (w.length+2)*headOrientedValue up (headRegTail R) p+0 =
          (headRadixOrient up (p (R 0))).val+
          (w.length+2)*headOrientedValue up (headRegTail R) p+1
        omega

private theorem numeric_post_unique {k d n : ℕ} (R : HeadReg k d)
    (p q v : HeadPos k n) (f g a : Bool) (x : ℕ)
    (hq : HeadFrame (headRegHeads R) p q ∧ f = a ∧ headRegValue R q = x)
    (hv : HeadFrame (headRegHeads R) p v ∧ g = a ∧ headRegValue R v = x) :
    f=g ∧ q=v :=
  ⟨hq.2.1.trans hv.2.1.symm,
    headRegValue_frame_unique R p q v hq.1 hv.1 (hq.2.2.trans hv.2.2.symm)⟩

/-- The actual increment program satisfies the frozen modular
increment specification (Holzer, Theorem 6). -/
theorem headCarry_incSpec {k d : ℕ} (R : HeadReg k d) :
    HeadIncSpec R (headCarry true d R) := by
  unfold HeadIncSpec
  apply headContract_total _ _ (headCarry_det true d R)
  · intro w p
    obtain ⟨f,q,hq,hf,hbal⟩ := headCarry_exists true d R w p
    change headRegValue R q+(if f then headCap w.length d else 0)=
      headRegValue R p+1 at hbal
    exact ⟨f,q,hq,hf,headRadix_inc_balance
      (headRegValue_bound R p) (headRegValue_bound R q) hbal⟩
  · intro _w p f g q v hq hv
    exact numeric_post_unique R p q v f g _ _ hq hv

/-- Reflected carry is exactly the frozen modular decrement,
including its borrow flag (Holzer, Theorem 6). -/
theorem headCarry_decSpec {k d : ℕ} (R : HeadReg k d) :
    HeadDecSpec R (headCarry false d R) := by
  unfold HeadDecSpec
  apply headContract_total _ _ (headCarry_det false d R)
  · intro w p
    obtain ⟨f,q,hq,hf,hbal⟩ := headCarry_exists false d R w p
    have hp : headOrientedValue false R p+headRegValue R p+1=headCap w.length d :=
      headRadixValue_reflect (Nat.succ_pos (w.length+1)) (fun j => p (R j))
    have hr : headOrientedValue false R q+headRegValue R q+1=headCap w.length d :=
      headRadixValue_reflect (Nat.succ_pos (w.length+1)) (fun j => q (R j))
    have he : headRegValue R q+1=headRegValue R p+
        (if f then headCap w.length d else 0) := by omega
    exact ⟨f,q,hq,hf,headRadix_dec_balance
      (headRegValue_bound R p) (headRegValue_bound R q) he⟩
  · intro _w p f g q v hq hv
    exact numeric_post_unique R p q v f g _ _ hq hv

/-- Test whether all digits are at the indicated endpoint. An empty
register passes both endpoint tests (Holzer, Theorem 6). -/
def headDigitTest {k : ℕ} (up : Bool) :
    (d : ℕ) → HeadReg k d → HeadProg k Bool
  | 0,_ => .ret true
  | d+1,R => headBind (.read (R 0)) (fun a =>
      if a=headDigitEnd up then headDigitTest up d (headRegTail R)
      else .ret false)

/-- The endpoint test is globally deterministic (Holzer, Theorem 6). -/
theorem headDigitTest_det {k : ℕ} (up : Bool) (d : ℕ) (R : HeadReg k d) :
    HeadDet (headDigitTest up d R) := by
  induction d with
  | zero => exact HeadDet.ret true
  | succ d ih =>
      rw [headDigitTest]
      apply HeadDet.bind (HeadDet.read (R 0))
      intro a
      split
      · exact ih (headRegTail R)
      · exact HeadDet.ret false

private theorem test_exists {k : ℕ} (up : Bool) (d : ℕ) (R : HeadReg k d)
    (w : List Bool) (p : HeadPos k w.length) :
    ∃ f, HeadExec w (headDigitTest up d R) p f p ∧
      (f=true ↔ ∀ j, headMarkInput (HolzerRead w (p (R j)))=headDigitEnd up) := by
  induction d with
  | zero =>
      refine ⟨true,HeadExec.ret true p,?_⟩
      exact ⟨fun _ j => Fin.elim0 j,fun _ => rfl⟩
  | succ d ih =>
      by_cases h : headMarkInput (HolzerRead w (p (R 0)))=headDigitEnd up
      · obtain ⟨f,hf,he⟩ := ih (headRegTail R)
        refine ⟨f,?_,?_⟩
        · rw [headDigitTest,headExec_bind_iff]
          refine ⟨_,p,HeadExec.read (R 0) p,?_⟩
          rw [ite_eq_left h]
          exact hf
        · rw [he]
          constructor
          · intro ht j
            refine Fin.cases h (fun u => ht u) j
          · intro ht j
            exact ht j.succ
      · refine ⟨false,?_,?_⟩
        · rw [headDigitTest,headExec_bind_iff]
          refine ⟨_,p,HeadExec.read (R 0) p,?_⟩
          rw [ite_eq_right h]
          exact HeadExec.ret false p
        · constructor
          · intro hf
            cases hf
          · intro hf
            exact (h (hf 0)).elim

private theorem test_false_iff {k d : ℕ} (R : HeadReg k d)
    (w : List Bool) (p : HeadPos k w.length) :
    (∀ j, headMarkInput (HolzerRead w (p (R j)))=headDigitEnd false) ↔
      headRegValue R p=0 := by
  rw [headRegValue_zero_iff]
  exact ⟨fun h j => (headMark_left_iff w (p (R j))).mp (h j),
    fun h j => (headMark_left_iff w (p (R j))).mpr (h j)⟩

private theorem test_true_iff {k d : ℕ} (R : HeadReg k d)
    (w : List Bool) (p : HeadPos k w.length) :
    (∀ j, headMarkInput (HolzerRead w (p (R j)))=headDigitEnd true) ↔
      headRegValue R p+1=headCap w.length d := by
  rw [headRegValue_full_iff]
  exact ⟨fun h j => (headDigitEnd_iff true w (p (R j))).mp (h j),
    fun h j => (headDigitEnd_iff true w (p (R j))).mpr (h j)⟩

private theorem bool_of_test (f : Bool) (P : Prop) [Decidable P]
    (h : f = true ↔ P) : f=decide P := by
  by_cases hp : P
  · rw [decide_eq_true hp]
    exact h.mpr hp
  · cases f with
    | false => exact (decide_eq_false hp).symm
    | true => exact (hp (h.mp rfl)).elim

/-- The all-Left test is the frozen zero test (Holzer, Theorem 6). -/
theorem headDigitTest_zeroSpec {k d : ℕ} (R : HeadReg k d) :
    HeadZeroSpec R (headDigitTest false d R) := by
  unfold HeadZeroSpec
  apply headContract_total _ _ (headDigitTest_det false d R)
  · intro w p
    obtain ⟨f,hf,he⟩ := test_exists false d R w p
    exact ⟨f,p,hf,rfl,bool_of_test f _ (he.trans (test_false_iff R w p))⟩
  · intro _w _p _f _g _q _v hq hv
    exact ⟨hq.2.trans hv.2.symm,hq.1.trans hv.1.symm⟩

/-- The all-Right test is the frozen full test (Holzer, Theorem 6). -/
theorem headDigitTest_fullSpec {k d : ℕ} (R : HeadReg k d) :
    HeadFullSpec R (headDigitTest true d R) := by
  unfold HeadFullSpec
  apply headContract_total _ _ (headDigitTest_det true d R)
  · intro w p
    obtain ⟨f,hf,he⟩ := test_exists true d R w p
    exact ⟨f,p,hf,rfl,bool_of_test f _ (he.trans (test_true_iff R w p))⟩
  · intro _w _p _f _g _q _v hq hv
    exact ⟨hq.2.trans hv.2.symm,hq.1.trans hv.1.symm⟩

/-- Clear every digit by a marker sweep (Holzer, Theorem 6). -/
def headClearDigits {k : ℕ} : (d : ℕ) → HeadReg k d → HeadProg k Unit
  | 0,_ => .ret ()
  | d+1,R => headSeq (headDigitSeek false (R 0))
      (headClearDigits d (headRegTail R))

/-- Clearing has globally deterministic syntax (Holzer, Theorem 6). -/
theorem headClearDigits_det {k : ℕ} (d : ℕ) (R : HeadReg k d) :
    HeadDet (headClearDigits d R) := by
  induction d with
  | zero => exact HeadDet.ret ()
  | succ d ih =>
      rw [headClearDigits]
      exact headSeq_det (headDigitSeek_det false (R 0)) (ih (headRegTail R))

private theorem clear_exists {k : ℕ} (d : ℕ) (R : HeadReg k d)
    (w : List Bool) (p : HeadPos k w.length) :
    ∃ q, HeadExec w (headClearDigits d R) p () q ∧
      HeadFrame (headRegHeads R) p q ∧ ∀ j, (q (R j)).val=0 := by
  induction d generalizing p with
  | zero => exact ⟨p,HeadExec.ret () p,fun _ _ => rfl,fun j => Fin.elim0 j⟩
  | succ d ih =>
      have hs := (headDigitSeek_spec false (R 0)).2 w p trivial
      obtain ⟨r,q,hq⟩ := hs.1
      cases r
      obtain ⟨hf,he⟩ := (hs.2 () q).mp hq
      have hzero := opposite_endpoint true (q (R 0)) he
      obtain ⟨v,hv,hfr,hz⟩ := ih (headRegTail R) q
      refine ⟨v,?_,frame_trans (frame_low R hf) (frame_tail R hfr),?_⟩
      · rw [headClearDigits,headExec_seq_iff]
        exact ⟨q,hq,hv⟩
      · intro j
        refine Fin.cases ?_ (fun u => hz u) j
        rw [hfr _ (low_not_tail R)]
        exact hzero

/-- Clearing is total with an exact outside frame (Holzer, Theorem 6). -/
theorem headClearDigits_spec {k d : ℕ} (R : HeadReg k d) :
    HeadClearSpec R (headClearDigits d R) := by
  unfold HeadClearSpec
  apply headContract_total _ _ (headClearDigits_det d R)
  · intro w p
    obtain ⟨q,hq,hf,hz⟩ := clear_exists d R w p
    exact ⟨(),q,hq,hf,(headRegValue_zero_iff R q).mpr hz⟩
  · intro _w p _r _s q v hq hv
    exact ⟨Subsingleton.elim _ _,headRegValue_frame_unique R p q v
      hq.1 hv.1 (hq.2.trans hv.2.symm)⟩

/-- All five frozen register operations, for every digit count and
every head embedding (Holzer, Theorem 6). -/
theorem headDigitOps_holds : HeadDigitOpsStatement := by
  intro k d R
  exact ⟨headCarry true d R,headCarry false d R,headDigitTest false d R,
    headDigitTest true d R,headClearDigits d R,headCarry_incSpec R,
    headCarry_decSpec R,headDigitTest_zeroSpec R,headDigitTest_fullSpec R,
    headClearDigits_spec R⟩

end Agafonov.Holzer
