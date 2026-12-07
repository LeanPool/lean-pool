/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.HeadDigitPrograms
public import LeanPool.FiniteStateNormality.Agafonov.Holzer.HeadRegisterTransfer

/-! # Guarded bounded-register arithmetic
Holzer (2002), Lemma 7 and Theorem 8, numerical-program infrastructure.
All program parameters are fixed embeddings; no run-time natural is stored in control. -/

@[expose] public section

namespace Agafonov.Holzer
local notation "V" => headRegValue
local notation "H" => headRegHeads
/-- Fixed pairwise-disjoint arrays of common radix width (Holzer, Lemma 7). -/
structure UniformRegLayout (k d m : ℕ) where
  /-- Assignment of a head register to each arithmetic register index. -/
  reg : Fin m → HeadReg k d
  apart : ∀ i j, i ≠ j → HeadRegApart (reg i) (reg j)
/-- Three mutually disjoint registers, for the arithmetic macros (Lemma 7). -/
structure UniformRegTriple (k d : ℕ) where
  /-- First operand register. -/
  x : HeadReg k d
  /-- Second operand register. -/
  y : HeadReg k d
  /-- Scratch register used during arithmetic. -/
  z : HeadReg k d
  xy : HeadRegApart x y
  xz : HeadRegApart x z
  yz : HeadRegApart y z
/-- Extract three distinct registers from a fixed layout (Lemma 7). -/
def UniformRegLayout.triple {k d m : ℕ} (L : UniformRegLayout k d m)
    (i j l : Fin m) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) : UniformRegTriple k d :=
      ⟨L.reg i,L.reg j,L.reg l,L.apart i j hij,L.apart i l hil,L.apart j l hjl⟩
/-- Set of input heads used by the three registers. -/
def UniformRegTriple.heads {k d : ℕ} (L : UniformRegTriple k d) : Set (Fin k) :=
  H L.x ∪ (H L.y ∪ H L.z)
/-- Exchange the first two registers while retaining the scratch register. -/
def UniformRegTriple.swap {k d : ℕ} (L : UniformRegTriple k d) : UniformRegTriple k d :=
  ⟨L.y,L.x,L.z,transfer_apart_symm L.xy,L.yz,L.xz⟩
/-- Cyclically rotate the three registers. -/
def UniformRegTriple.rotate {k d : ℕ} (L : UniformRegTriple k d) : UniformRegTriple k d :=
  ⟨L.z,L.x,L.y,transfer_apart_symm L.xz,transfer_apart_symm L.yz,L.xy⟩
private theorem swap_heads {k d : ℕ} (L : UniformRegTriple k d) : L.swap.heads=L.heads := by
  apply Set.ext; intro i; change (i ∈ H L.y ∨ i ∈ H L.x ∨ i ∈ H L.z) ↔ (i ∈ H L.x ∨ i ∈ H L.y ∨
    i ∈ H L.z)
  constructor <;> intro h <;> exact h.elim (fun a => Or.inr (Or.inl a)) (fun h =>
    h.elim Or.inl (fun c => Or.inr (Or.inr c)))
private theorem rotate_heads {k d : ℕ} (L : UniformRegTriple k d) : L.rotate.heads=L.heads := by
  apply Set.ext; intro i; change (i ∈ H L.z ∨ i ∈ H L.x ∨ i ∈ H L.y) ↔ (i ∈ H L.x ∨ i ∈ H L.y ∨
    i ∈ H L.z); exact ⟨fun h => h.elim (fun c => Or.inr (Or.inr c)) (fun h =>
      h.elim Or.inl (fun b => Or.inr (Or.inl b))),
    fun h => h.elim (fun a => Or.inr (Or.inl a)) (fun h => h.elim (fun b =>
      Or.inr (Or.inr b)) Or.inl)⟩
private theorem frame_symm {k n : ℕ} {S : Set (Fin k)} {p q : HeadPos k n}
    (h : HeadFrame S p q) : HeadFrame S q p := fun i hi => (h i hi).symm
private theorem frame_x {k d n : ℕ} (L : UniformRegTriple k d) {p q : HeadPos k n}
    (h : HeadFrame (H L.x) p q) : HeadFrame L.heads p q := transfer_frame_left h
private theorem frame_y {k d n : ℕ} (L : UniformRegTriple k d) {p q : HeadPos k n}
    (h : HeadFrame (H L.y) p q) : HeadFrame L.heads p q :=
      transfer_frame_right (transfer_frame_left h)
private theorem frame_z {k d n : ℕ} (L : UniformRegTriple k d) {p q : HeadPos k n}
    (h : HeadFrame (H L.z) p q) : HeadFrame L.heads p q :=
      transfer_frame_right (transfer_frame_right h)
/-- Three radix values and the outside frame determine the endpoint (Lemma 7). -/
theorem uniformTriple_unique {k d n : ℕ} (L : UniformRegTriple k d) {p u v : HeadPos k n}
    (hu : HeadFrame L.heads p u) (hv : HeadFrame L.heads p v)
    (hx : V L.x u = V L.x v) (hy : V L.y u = V L.y v) (hz : V L.z u = V L.z v) : u=v := by
  classical
  funext i
  by_cases hi : i ∈ L.heads
  · change i ∈ H L.x ∨ i ∈ H L.y ∨ i ∈ H L.z at hi
    rcases hi with h | h | h
    · obtain ⟨j,rfl⟩ := h; exact transfer_value_digits L.x hx j
    · obtain ⟨j,rfl⟩ := h; exact transfer_value_digits L.y hy j
    · obtain ⟨j,rfl⟩ := h; exact transfer_value_digits L.z hz j
  · exact (hu i hi).trans (hv i hi).symm
/-- Every requested in-range value has a physical endpoint with the specified frame.
This is a mathematical witness, not a jump instruction (Holzer, Lemma 7). -/
theorem uniformRegValue_exists {k d n : ℕ} (R : HeadReg k d) (p : HeadPos k n)
    (a : ℕ) (ha : a < headCap n d) :
    ∃ q, HeadFrame (H R) p q ∧ V R q=a := by
  classical
  obtain ⟨f,hf⟩ := headRadixValue_exists (b := n+2) (by omega) d a ha
  let q : HeadPos k n := fun i => if h : ∃ j, R j=i then f (Classical.choose h) else p i
  refine ⟨q,?_,?_⟩
  · intro i hi
    change (if h : ∃ j, R j=i then f (Classical.choose h) else p i)=p i;
      exact dite_eq_right (show ¬ (∃ j, R j=i) from hi)
  · have hd (j : Fin d) : q (R j)=f j := by
      have hj : ∃ l, R l=R j := ⟨j,rfl⟩
      change (if h : ∃ l, R l=R j then f (Classical.choose h) else p (R j))=f j;
        rw [dite_eq_left hj,R.injective (Classical.choose_spec hj)]
    have he : (fun j => q (R j))=f := funext hd
    change headRadixValue (n+2) (fun j => q (R j))=a; rw [he,hf]
/-- Three in-capacity values have a common framed endpoint (Lemma 7). -/
theorem uniformTriple_exists {k d n : ℕ} (L : UniformRegTriple k d) (p : HeadPos k n)
    (a b c : ℕ) (ha : a < headCap n d) (hb : b < headCap n d) (hc : c < headCap n d) :
    ∃ q, HeadFrame L.heads p q ∧ V L.x q=a ∧ V L.y q=b ∧ V L.z q=c := by
  obtain ⟨u,hu,hux⟩ := uniformRegValue_exists L.x p a ha
  obtain ⟨v,hv,hvy⟩ := uniformRegValue_exists L.y u b hb
  obtain ⟨q,hq,hqz⟩ := uniformRegValue_exists L.z v c hc
  refine ⟨q,transfer_frame_trans (transfer_frame_trans (frame_x L hu) (frame_y L hv)) (frame_z L
    hq),?_,?_,hqz⟩
  · rw [transfer_other_value (transfer_apart_symm L.xz) hq,
    transfer_other_value (transfer_apart_symm L.xy) hv,hux]
  · rw [transfer_other_value (transfer_apart_symm L.yz) hq,hvy]
/-- Sequence exact relations and compose outside frames; disjointness is not
needed for this stronger frame lemma (Holzer, Lemma 7). -/
theorem uniformSeq_frame_iff {k : ℕ} {ρ : Type} (w : List Bool)
    (P : HeadProg k Unit) (Q : HeadProg k ρ) (A B : Set (Fin k))
    (hP : ∀ p q, HeadExec w P p () q → HeadFrame A p q)
    (hQ : ∀ p r q, HeadExec w Q p r q → HeadFrame B p q)
    (p q : HeadPos k w.length) (r : ρ) :
    HeadExec w (headSeq P Q) p r q ↔ ∃ u, HeadExec w P p () u ∧ HeadExec w Q u r q ∧
      HeadFrame (A∪B) p q := by
  rw [headExec_seq_iff]; constructor
  · rintro ⟨u,hp,hq⟩
    exact ⟨u,hp,hq,transfer_frame_trans (transfer_frame_left (hP _ _ hp)) (transfer_frame_right
      (hQ _ _ _ hq))⟩
  · rintro ⟨u,hp,hq,_hf⟩; exact ⟨u,hp,hq⟩
/-- Clear and zero-test use the proved digit programs (Holzer, Lemma 7). -/
def uniformClear {k d : ℕ} (X : HeadReg k d) : HeadProg k Unit := headClearDigits d X
/-- Test whether all digits of a head register are zero. -/
def uniformZero {k d : ℕ} (X : HeadReg k d) : HeadProg k Bool := headDigitTest false d X
/-- Clear is deterministic (Lemma 7). -/
theorem uniformClear_det {k d : ℕ} (X : HeadReg k d) : HeadDet (uniformClear X) :=
  (headClearDigits_spec X).1
/-- Zero-test is deterministic (Lemma 7). -/
theorem uniformZero_det {k d : ℕ} (X : HeadReg k d) : HeadDet (uniformZero X) :=
  (headDigitTest_zeroSpec X).1
/-- Clear changes only X and sets its value to zero (Lemma 7). -/
theorem uniformClear_iff {k d : ℕ} (X : HeadReg k d) (w : List Bool) (p q : HeadPos k w.length) :
    HeadExec w (uniformClear X) p () q ↔ HeadFrame (H X) p q ∧ V X q=0 :=
  ((headClearDigits_spec X).2 w p trivial).2 () q
/-- Test zero returns the exact Boolean, preserving all heads (Lemma 7). -/
theorem uniformZero_iff {k d : ℕ} (X : HeadReg k d) (w : List Bool) (p q : HeadPos k w.length) (r
  : Bool) :
    HeadExec w (uniformZero X) p r q ↔ q=p ∧ r=decide (V X p=0) :=
  ((headDigitTest_zeroSpec X).2 w p trivial).2 r q
private theorem zero_bind_iff {k d : ℕ} {ρ : Type} (X : HeadReg k d) (w : List Bool)
    (f : Bool → HeadProg k ρ) (p q : HeadPos k w.length) (r : ρ) :
    HeadExec w (headBind (uniformZero X) f) p r q ↔ HeadExec w (f (decide (V X p=0))) p r q := by
  rw [headExec_bind_iff]; constructor
  · rintro ⟨b,u,h,hf⟩
    obtain ⟨rfl,rfl⟩ := (uniformZero_iff X w p u b).mp h
    exact hf
  · intro h
    exact ⟨_,p,(uniformZero_iff X w p p _).mpr ⟨rfl,rfl⟩,h⟩
private theorem fail_inv {k : ℕ} {ρ : Type} {w : List Bool} {p q : HeadPos k w.length}
    {r : ρ} (h : HeadExec w (.fail : HeadProg k ρ) p r q) : False := by cases h
/-- Execute a flagged program and continue only on its false result. -/
def requireNoFlag {k : ℕ} (P : HeadProg k Bool) : HeadProg k Unit := headBind P (fun f =>
  if f then .fail else .ret ())
private theorem noFlag_iff {k : ℕ} (P : HeadProg k Bool) (w : List Bool) (p q : HeadPos k
  w.length) :
    HeadExec w (requireNoFlag P) p () q ↔ HeadExec w P p false q := by
  unfold requireNoFlag; rw [headExec_bind_iff]; constructor
  · rintro ⟨f,u,h,h'⟩
    cases f with
    | false =>
        have hq := ((headExec_ret_iff w () () u q).mp h').2
        subst q; exact h
    | true => exact (fail_inv h').elim
  · intro h
    exact ⟨false,q,h,HeadExec.ret () q⟩
/-- Signed change of n ordinary units (Holzer, Lemma 7). -/
def uniformDelta (up : Bool) (n : ℕ) : ℤ := if up then (n:ℤ) else -(n:ℤ)
private theorem delta_zero (up : Bool) : uniformDelta up 0=0 := by cases up <;> rfl
private theorem delta_succ (up : Bool) (n : ℕ) :
    uniformDelta up (n+1)=uniformDelta up n+uniformDelta up 1 := by
  cases up
  · simp [uniformDelta]
    omega
  · simp [uniformDelta]
/-- One guarded unit change: reject carry or borrow instead of wrapping (Lemma 7). -/
def uniformShift {k d : ℕ} (up : Bool) (X : HeadReg k d) : HeadProg k Unit :=
  requireNoFlag (headCarry up d X)
/-- Both flag continuations are deterministic (Lemma 7). -/
theorem uniformShift_det {k d : ℕ} (up : Bool) (X : HeadReg k d) : HeadDet (uniformShift up X) := by
  unfold uniformShift requireNoFlag; apply HeadDet.bind (headCarry_det up d X); intro b; cases b
  · exact HeadDet.ret ()
  · exact HeadDet.fail
/-- Exact signed update on all entries: overflow and underflow have no execution (Lemma 7). -/
theorem uniformShift_iff {k d : ℕ} (up : Bool) (X : HeadReg k d) (w : List Bool)
    (p q : HeadPos k w.length) :
    HeadExec w (uniformShift up X) p () q ↔ HeadFrame (H X) p q ∧
      (V X q:ℤ)=(V X p:ℤ)+uniformDelta up 1 := by
  rw [uniformShift,noFlag_iff]
  have hp := headRegValue_bound X p
  have hq := headRegValue_bound X q
  cases up with
  | false =>
      rw [((headCarry_decSpec X).2 w p trivial).2 false q]; change (HeadFrame (H X) p q ∧
        false=decide (V X p=0) ∧ V X q=(V X p+(headCap w.length d-1))%headCap w.length d) ↔
          HeadFrame (H X) p q ∧ (V X q:ℤ)=(V X p:ℤ)+(-1); constructor
      · rintro ⟨hf,hb,hv⟩
        have hn : V X p≠0 := by intro h; simp [h] at hb
        have he : V X p+(headCap w.length d-1)=(V X p-1)+headCap w.length d := by omega
        rw [he,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : V X p-1<headCap w.length d)] at hv;
          exact ⟨hf,by omega⟩
      · rintro ⟨hf,hv⟩
        have hn : V X p≠0 := by omega
        have he : V X p+(headCap w.length d-1)=(V X p-1)+headCap w.length d := by omega
        refine ⟨hf,(decide_eq_false hn).symm,?_⟩
        rw [he,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : V X p-1<headCap w.length d)]; omega
  | true =>
      rw [((headCarry_incSpec X).2 w p trivial).2 false q]; change (HeadFrame (H X) p q ∧
        false=decide (V X p+1=headCap w.length d) ∧ V X q=(V X p+1)%headCap w.length d) ↔
          HeadFrame (H X) p q ∧ (V X q:ℤ)=(V X p:ℤ)+1; constructor
      · rintro ⟨hf,hb,hv⟩
        have hn : V X p+1≠headCap w.length d := by intro h; simp [h] at hb
        rw [Nat.mod_eq_of_lt (by omega : V X p+1<headCap w.length d)] at hv; exact ⟨hf,by omega⟩
      · rintro ⟨hf,hv⟩
        have hlt : V X p+1<headCap w.length d := by omega
        exact ⟨hf,(decide_eq_false (Nat.ne_of_lt hlt)).symm,by rw [Nat.mod_eq_of_lt hlt]; omega⟩
private theorem shift_exists {k d : ℕ} (up : Bool) (X : HeadReg k d) (w : List Bool)
    (p : HeadPos k w.length) (hl : 0 ≤ (V X p : ℤ) + uniformDelta up 1)
    (hh : (V X p : ℤ) + uniformDelta up 1 < (headCap w.length d : ℤ)) :
    ∃ q, HeadExec w (uniformShift up X) p () q := by
  let a := ((V X p:ℤ)+uniformDelta up 1).toNat
  have ha : (a:ℤ)=(V X p:ℤ)+uniformDelta up 1 := Int.toNat_of_nonneg hl
  obtain ⟨q,hf,hv⟩ := uniformRegValue_exists X p a (by omega)
  exact ⟨q,(uniformShift_iff up X w p q).mpr ⟨hf,by rw [hv]; exact ha⟩⟩
private theorem loop_iff {k : ℕ} {σ ρ : Type} (F : Fintype σ) (body : σ → HeadProg k (σ ⊕ ρ))
    (s : σ) (w : List Bool) (p q : HeadPos k w.length) (r : ρ) :
    HeadExec w (.loop F body s) p r q ↔ HeadExec w (body s) p (.inr r) q ∨ ∃ t u,
      HeadExec w (body s) p (.inl t) u ∧ HeadExec w (.loop F body t) u r q := by
  constructor
  · intro h; cases h with
    | loopDone hb => exact Or.inl hb
    | loopAgain hb hr => exact Or.inr ⟨_,_,hb,hr⟩
  · rintro (h | ⟨t,u,hb,hr⟩)
    · exact HeadExec.loopDone h
    · exact HeadExec.loopAgain hb hr
private theorem seq_ret_iff {k : ℕ} {ρ : Type} (P : HeadProg k Unit) (w : List Bool)
    (p q : HeadPos k w.length) (a r : ρ) :
    HeadExec w (headSeq P (.ret a)) p r q ↔ r=a ∧ HeadExec w P p () q := by
  rw [headExec_seq_iff]; constructor
  · rintro ⟨u,hu,hr⟩
    obtain ⟨he,rfl⟩ := (headExec_ret_iff w a r u q).mp hr
    exact ⟨he,hu⟩
  · rintro ⟨ha,h⟩
    subst a
    exact ⟨q,h,HeadExec.ret r q⟩
/-- Run one loop iteration with the head register as a countdown. -/
def repeatBody {k d : ℕ} (X : HeadReg k d) (P : HeadProg k Unit) (_ : Unit) :
    HeadProg k (Unit⊕Unit) := headBind (uniformZero X) fun b =>
    if b then .ret (.inr ()) else headSeq (headSeq (uniformShift false X) P) (.ret (.inl ()))
/-- While X is nonzero, decrement X, then execute P (Holzer, Lemma 7). -/
def uniformRepeat {k d : ℕ} (X : HeadReg k d) (P : HeadProg k Unit) : HeadProg k Unit :=
  .loop (inferInstance : Fintype Unit) (repeatBody X P) ()
/-- Determinism of a counted loop with deterministic body (Lemma 7). -/
theorem uniformRepeat_det {k d : ℕ} (X : HeadReg k d) {P : HeadProg k Unit} (hP : HeadDet P) :
    HeadDet (uniformRepeat X P) := by
  unfold uniformRepeat; apply HeadDet.loop; intro _; unfold repeatBody;
    apply HeadDet.bind (uniformZero_det X); intro b; cases b
  · exact headSeq_det (headSeq_det (uniformShift_det false X) hP) (HeadDet.ret _)
  · exact HeadDet.ret _
private theorem repeatBody_iff {k d : ℕ} (X : HeadReg k d) (P : HeadProg k Unit)
    (w : List Bool) (p q : HeadPos k w.length) (s : Unit) (r : Unit ⊕ Unit) :
    HeadExec w (repeatBody X P s) p r q ↔ if V X p=0 then r=.inr () ∧ q=p else r=.inl () ∧
      HeadExec w (headSeq (uniformShift false X) P) p () q := by
  unfold repeatBody; rw [zero_bind_iff]
  by_cases hz : V X p=0
  · rw [ite_eq_left hz,ite_eq_left (decide_eq_true hz),headExec_ret_iff]
  · have hn : ¬ decide (V X p=0)=true := by simp [hz]
    rw [ite_eq_right hz,ite_eq_right hn,seq_ret_iff]
/-- One exact unrolling of the counted loop, including failure of its body (Lemma 7). -/
theorem uniformRepeat_unroll {k d : ℕ} (X : HeadReg k d) (P : HeadProg k Unit)
    (w : List Bool) (p q : HeadPos k w.length) :
    HeadExec w (uniformRepeat X P) p () q ↔ if V X p=0 then q=p else ∃ u,
      HeadExec w (headSeq (uniformShift false X) P) p () u ∧
        HeadExec w (uniformRepeat X P) u () q := by
  unfold uniformRepeat; rw [loop_iff]
  by_cases hz : V X p=0
  · rw [ite_eq_left hz]
    constructor
    · rintro (h | ⟨s,u,h,_hr⟩)
      · have he := (repeatBody_iff X P w p q () _).mp h; rw [ite_eq_left hz] at he; exact he.2
      · have he := (repeatBody_iff X P w p u () (.inl s)).mp h; rw [ite_eq_left hz] at he
        cases he.1
    · intro h; apply Or.inl; apply (repeatBody_iff X P w p q () _).mpr
      rw [ite_eq_left hz]; exact ⟨rfl,h⟩
  · rw [ite_eq_right hz]
    constructor
    · rintro (h | ⟨s,u,h,hr⟩)
      · have he := (repeatBody_iff X P w p q () (.inr ())).mp h; rw [ite_eq_right hz] at he
        cases he.1
      · cases s
        have he := (repeatBody_iff X P w p u () _).mp h; rw [ite_eq_right hz] at he
        exact ⟨u,he.2,hr⟩
    · rintro ⟨u,h,hr⟩
      refine Or.inr ⟨(),u,?_,hr⟩
      apply (repeatBody_iff X P w p u () _).mpr; rw [ite_eq_right hz]; exact ⟨rfl,h⟩
/-- Exact relational powers of the decrement-then-body step (Lemma 7). -/
def UniformCountedSteps {k : ℕ} (w : List Bool) (P : HeadProg k Unit) :
    ℕ → HeadPos k w.length → HeadPos k w.length → Prop
  | 0,p,q => q=p
  | n+1,p,q => ∃ u, HeadExec w P p () u ∧ UniformCountedSteps w P n u q
/-- If P preserves the counter, precisely its initial value many iterations occur.
No totality assumption on P is needed (Holzer, Lemma 7). -/
theorem uniformRepeat_iff {k d : ℕ} (X : HeadReg k d) (P : HeadProg k Unit) (w : List Bool)
    (hP : ∀ u v, HeadExec w P u () v → V X v = V X u) (p q : HeadPos k w.length) :
    HeadExec w (uniformRepeat X P) p () q ↔
      UniformCountedSteps w (headSeq (uniformShift false X) P) (V X p) p q := by
  have aux : ∀ n (u v : HeadPos k w.length), V X u=n → (HeadExec w (uniformRepeat X P) u () v ↔
    UniformCountedSteps w (headSeq (uniformShift false X) P) n u v) := by
    intro n; induction n with
    | zero => intro u v hu; rw [uniformRepeat_unroll,ite_eq_left hu,UniformCountedSteps]
    | succ n ih =>
        intro u v hu; rw [uniformRepeat_unroll,ite_eq_right (by omega : V X
          u≠0),UniformCountedSteps]
        have hcount : ∀ t, HeadExec w (headSeq (uniformShift false X) P) u () t → V X t=n := by
          intro t ht
          obtain ⟨s,hs,hb⟩ := (headExec_seq_iff w _ _ u t ()).mp ht
          have he := ((uniformShift_iff false X w u s).mp hs).2
          change (V X s:ℤ)=(V X u:ℤ)+(-1) at he
          have hv := hP s t hb
          omega
        constructor
        · rintro ⟨t,ht,hr⟩; exact ⟨t,ht,(ih t v (hcount t ht)).mp hr⟩
        · rintro ⟨t,ht,hr⟩; exact ⟨t,ht,(ih t v (hcount t ht)).mpr hr⟩
  exact aux _ p q rfl
/-- A successful counted loop clears its counter and preserves the union frame (Lemma 7). -/
theorem uniformRepeat_frame_zero {k d : ℕ} (X : HeadReg k d) (P : HeadProg k Unit) (w : List Bool)
    (B : Set (Fin k)) (hval : ∀ u v, HeadExec w P u () v → V X v = V X u)
    (hframe : ∀ u v, HeadExec w P u () v → HeadFrame B u v)
    (p q : HeadPos k w.length) (h : HeadExec w (uniformRepeat X P) p () q) :
    HeadFrame (H X∪B) p q ∧ V X q=0 := by
  have aux : ∀ n (u v : HeadPos k w.length), V X u=n →
    UniformCountedSteps w (headSeq (uniformShift false X) P) n u v →
      HeadFrame (H X∪B) u v ∧ V X v=0 := by
    intro n; induction n with
    | zero =>
        intro u v hn he; change v=u at he; subst v; exact ⟨transfer_frame_refl _ _,hn⟩
    | succ n ih =>
        intro u v hn he
        obtain ⟨t,ht,hr⟩ := he
        obtain ⟨s,hs,hb⟩ := (headExec_seq_iff w _ _ u t ()).mp ht
        obtain ⟨hf,hx⟩ := (uniformShift_iff false X w u s).mp hs
        change (V X s:ℤ)=(V X u:ℤ)+(-1) at hx
        have he' := hval s t hb
        obtain ⟨hv,hz⟩ := ih t v (by omega) hr
        exact ⟨transfer_frame_trans (transfer_frame_trans (transfer_frame_left hf)
          (transfer_frame_right (hframe s t hb))) hv,hz⟩
  exact aux _ p q rfl ((uniformRepeat_iff X P w hval p q).mp h)
/-- Advance the paired-register arithmetic by one increment or decrement. -/
def tripleStep {k d : ℕ} (L : UniformRegTriple k d) (up : Bool) : HeadProg k Unit :=
  headSeq (uniformShift false L.x) (headSeq (uniformShift up L.y) (uniformShift true L.z))
private theorem tripleStep_det {k d : ℕ} (L : UniformRegTriple k d) (up : Bool) :
    HeadDet (tripleStep L up) :=
      headSeq_det (uniformShift_det false L.x) (headSeq_det (uniformShift_det up L.y)
        (uniformShift_det true L.z))
private theorem tripleStep_sound {k d : ℕ} (L : UniformRegTriple k d) (up : Bool)
    (w : List Bool) (p q : HeadPos k w.length) (h : HeadExec w (tripleStep L up) p () q) :
    HeadFrame L.heads p q ∧ V L.x q+1=V L.x p ∧ (V L.y q:ℤ)=(V L.y p:ℤ)+uniformDelta up 1 ∧
      V L.z q=V L.z p+1 := by
  unfold tripleStep at h
  obtain ⟨u,hu,hr⟩ := (headExec_seq_iff w _ _ p q ()).mp h
  obtain ⟨v,hv,hq⟩ := (headExec_seq_iff w _ _ u q ()).mp hr
  obtain ⟨fu,ex⟩ := (uniformShift_iff false L.x w p u).mp hu
  obtain ⟨fv,ey⟩ := (uniformShift_iff up L.y w u v).mp hv
  obtain ⟨fq,ez⟩ := (uniformShift_iff true L.z w v q).mp hq
  change (V L.x u:ℤ)=(V L.x p:ℤ)+(-1) at ex; change (V L.z q:ℤ)=(V L.z v:ℤ)+1 at ez;
    refine ⟨transfer_frame_trans (transfer_frame_trans (frame_x L fu) (frame_y L fv)) (frame_z L
      fq),?_,?_,?_⟩
  · rw [transfer_other_value (transfer_apart_symm L.xz) fq,transfer_other_value
    (transfer_apart_symm L.xy) fv]; omega
  · rw [transfer_other_value (transfer_apart_symm L.yz) fq,ey,transfer_other_value L.xy fu]
  · rw [transfer_other_value L.yz fv,transfer_other_value L.xz fu] at ez; omega
private theorem tripleStep_exists {k d : ℕ} (L : UniformRegTriple k d) (up : Bool)
    (w : List Bool) (p : HeadPos k w.length) (hx : 0 < V L.x p)
    (hy : 0 ≤ (V L.y p : ℤ) + uniformDelta up 1)
    (hycap : (V L.y p : ℤ) + uniformDelta up 1 < (headCap w.length d : ℤ))
    (hz : V L.z p + 1 < headCap w.length d) : ∃ q, HeadExec w (tripleStep L up) p () q := by
  have hp := headRegValue_bound L.x p
  obtain ⟨u,hu⟩ := shift_exists false L.x w p (by change 0≤(V L.x p:ℤ)+(-1); omega)
    (by change (V L.x p:ℤ)+(-1)<(headCap w.length d:ℤ); omega)
  have fu := ((uniformShift_iff false L.x w p u).mp hu).1
  have yu := transfer_other_value L.xy fu
  obtain ⟨v,hv⟩ := shift_exists up L.y w u (by rw [yu]; exact hy) (by rw [yu]; exact hycap)
  have fv := ((uniformShift_iff up L.y w u v).mp hv).1
  have zv := (transfer_other_value L.yz fv).trans (transfer_other_value L.xz fu)
  obtain ⟨q,hq⟩ := shift_exists true L.z w v (by change 0≤(V L.z v:ℤ)+1; omega)
    (by change (V L.z v:ℤ)+1<(headCap w.length d:ℤ); omega)
  exact ⟨q,HeadExec.bind hu (HeadExec.bind hv hq)⟩
/-- Consume X, change Y by signed units, and increment Z for every unit (Lemma 7). -/
def uniformConsume {k d : ℕ} (L : UniformRegTriple k d) (up : Bool) : HeadProg k Unit :=
  uniformRepeat L.x (headSeq (uniformShift up L.y) (uniformShift true L.z))
/-- The shared consuming loop is deterministic (Lemma 7). -/
theorem uniformConsume_det {k d : ℕ} (L : UniformRegTriple k d) (up : Bool) : HeadDet
  (uniformConsume L up) :=
    uniformRepeat_det L.x (headSeq_det (uniformShift_det up L.y) (uniformShift_det true L.z))
/-- Exact consuming-loop balance, on all entries; impossible signed values or
overflow have no execution (Holzer, Lemma 7). -/
theorem uniformConsume_iff {k d : ℕ} (L : UniformRegTriple k d) (up : Bool) (w : List Bool)
    (p q : HeadPos k w.length) :
    HeadExec w (uniformConsume L up) p () q ↔ HeadFrame L.heads p q ∧ V L.x q=0 ∧
      (V L.y q:ℤ)=(V L.y p:ℤ)+uniformDelta up (V L.x p) ∧ V L.z q=V L.z p+V L.x p := by
  have aux : ∀ n (p q : HeadPos k w.length), V L.x p=n →
    (HeadExec w (uniformConsume L up) p () q ↔ HeadFrame L.heads p q ∧ V L.x q=0 ∧
      (V L.y q:ℤ)=(V L.y p:ℤ)+uniformDelta up n ∧ V L.z q=V L.z p+n) := by
    intro n; induction n with
    | zero =>
        intro p q hn; rw [uniformConsume,uniformRepeat_unroll,ite_eq_left hn,delta_zero];
          constructor
        · intro h; subst q; exact ⟨transfer_frame_refl _ _,hn,by omega,by omega⟩
        · rintro ⟨hf,hx,hy,hz⟩
          exact uniformTriple_unique L hf (transfer_frame_refl _ _) (by omega) (by omega) (by omega)
    | succ n ih =>
        intro p q hn; rw [uniformConsume,uniformRepeat_unroll,ite_eq_right (by omega : V L.x p≠0)]
        have hd := delta_succ up n
        constructor
        · rintro ⟨u,hu,hr⟩
          have ⟨hf,hx,hy,hz⟩ := tripleStep_sound L up w p u hu
          obtain ⟨hf',hx',hy',hz'⟩ := (ih u q (by omega)).mp hr
          exact ⟨transfer_frame_trans hf hf',hx',by omega,by omega⟩
        · rintro ⟨hf,hx,hy,hz⟩
          have hyq := headRegValue_bound L.y q
          have hyp := headRegValue_bound L.y p
          have hzq := headRegValue_bound L.z q
          have hlow : 0≤(V L.y p:ℤ)+uniformDelta up 1 := by
            cases up <;> simp [uniformDelta] at hy ⊢ <;> omega
          have hhigh : (V L.y p:ℤ)+uniformDelta up 1 < (headCap w.length d:ℤ) := by
            cases up <;> simp [uniformDelta] at hy ⊢ <;> omega
          obtain ⟨u,hu⟩ := tripleStep_exists L up w p (by omega) hlow hhigh (by omega)
          obtain ⟨hf',hx',hy',hz'⟩ := tripleStep_sound L up w p u hu
          exact ⟨u,hu,(ih u q (by omega)).mpr
            ⟨transfer_frame_trans (frame_symm hf') hf,hx,by omega,by omega⟩⟩
  exact aux _ p q rfl
-- The restoration transfer is invoked only where its capacity guard is proved.
/-- Restore the registers after the comparison pass. -/
def restore {k d : ℕ} (L : UniformRegTriple k d) : HeadProg k Unit :=
  transferScaled (uniformZero L.z) (headCarry false d L.z) (headCarry true d L.x) 1
private theorem restore_det {k d : ℕ} (L : UniformRegTriple k d) : HeadDet (restore L) :=
  transfer_scaled_det _ _ _ (uniformZero_det L.z) (headCarry_det false d L.z) (headCarry_det true
    d L.x) 1
private theorem restore_iff {k d : ℕ} (L : UniformRegTriple k d) (w : List Bool)
    (p q : HeadPos k w.length) (hc : V L.z p + V L.x p < headCap w.length d) :
    HeadExec w (restore L) p () q ↔ HeadFrame (H L.z∪H L.x) p q ∧ V L.z q=0 ∧
      V L.x q=V L.z p+V L.x p := by
  have hs := transfer_scaled_returns (transfer_apart_symm L.xz) (headDigitTest_zeroSpec L.z)
    (headCarry_decSpec L.z) (headCarry_incSpec L.x) 1 w p (by omega : 1*V L.z p+V L.x p<headCap
      w.length d)
  simp only [Nat.one_mul] at hs
  exact (transfer_returns_exact hs (fun a u b v hu hv => ⟨Subsingleton.elim a b,
    transfer_pair_unique L.z L.x hu.1 hv.1 (hu.2.1.trans hv.2.1.symm) (hu.2.2.trans
      hv.2.2.symm)⟩)).2 () q
private theorem restore_frame {k d n : ℕ} (L : UniformRegTriple k d) {p q : HeadPos k n}
    (h : HeadFrame (H L.z ∪ H L.x) p q) : HeadFrame L.heads p q := by
  intro i hi; apply h i
  rintro (hz | hx)
  · exact hi (Or.inr (Or.inr hz))
  · exact hi (Or.inl hx)
private theorem restore_y {k d n : ℕ} (L : UniformRegTriple k d) {p q : HeadPos k n}
    (h : HeadFrame (H L.z ∪ H L.x) p q) : V L.y q=V L.y p := by
  unfold headRegValue; apply Finset.sum_congr rfl; intro j _
  have hn : L.y j ∉ H L.z∪H L.x := by
    rintro (⟨i,hi⟩ | ⟨i,hi⟩)
    · exact L.yz j i hi.symm
    · exact L.xy i j hi
  rw [h _ hn]
/-- Accumulate signed copies of X into Y, restoring X and zero scratch Z (Lemma 7). -/
def uniformAccumulate {k d : ℕ} (L : UniformRegTriple k d) (up : Bool) : HeadProg k Unit :=
  headSeq (uniformConsume L up) (restore L)
/-- Accumulation is deterministic (Lemma 7). -/
theorem uniformAccumulate_det {k d : ℕ} (L : UniformRegTriple k d) (up : Bool) :
    HeadDet (uniformAccumulate L up) := headSeq_det (uniformConsume_det L up) (restore_det L)
/-- Exact signed arithmetic on a zero-scratch entry, including guard failure (Lemma 7). -/
theorem uniformAccumulate_iff {k d : ℕ} (L : UniformRegTriple k d) (up : Bool) (w : List Bool)
    (p q : HeadPos k w.length) (hzero : V L.z p = 0) :
    HeadExec w (uniformAccumulate L up) p () q ↔ HeadFrame L.heads p q ∧ V L.x q=V L.x p ∧
      (V L.y q:ℤ)=(V L.y p:ℤ)+uniformDelta up (V L.x p) ∧ V L.z q=0 := by
  rw [uniformAccumulate,headExec_seq_iff]
  have hp := headRegValue_bound L.x p
  constructor
  · rintro ⟨u,hu,hq⟩
    obtain ⟨hf,hx,hy,hz⟩ := (uniformConsume_iff L up w p u).mp hu
    obtain ⟨hr,hz',hx'⟩ := (restore_iff L w u q (by omega)).mp hq
    exact ⟨transfer_frame_trans hf (restore_frame L hr),by omega,by rw [restore_y L hr,hy],hz'⟩
  · rintro ⟨hf,hx,hy,hz⟩
    obtain ⟨u,hu,hux,huy,huz⟩ :=
      uniformTriple_exists L p 0 (V L.y q) (V L.x p) (by omega) (headRegValue_bound L.y q) hp
    have he := (uniformConsume_iff L up w p u).mpr ⟨hu,hux,by rw [huy,hy],by omega⟩
    have hr : HeadFrame (H L.z∪H L.x) u q := by
      intro i hi
      by_cases hyi : i ∈ H L.y
      · obtain ⟨j,rfl⟩ := hyi
        exact transfer_value_digits L.y huy.symm j
      · have hn : i ∉ L.heads := by
          rintro (h | h | h)
          · exact hi (Or.inr h)
          · exact hyi h
          · exact hi (Or.inl h)
        exact (hf i hn).trans (hu i hn).symm
    exact ⟨u,he,(restore_iff L w u q (by omega)).mpr ⟨hr,hz,by omega⟩⟩
/-- Copy X to Y, clearing Y first and restoring scratch Z (Lemma 7). -/
def uniformCopy {k d : ℕ} (L : UniformRegTriple k d) : HeadProg k Unit :=
  headSeq (uniformClear L.y) (uniformAccumulate L true)
/-- Copy is deterministic (Lemma 7). -/
theorem uniformCopy_det {k d : ℕ} (L : UniformRegTriple k d) : HeadDet (uniformCopy L) :=
  headSeq_det (uniformClear_det L.y) (uniformAccumulate_det L true)
/-- Exact overwrite, preserving X and outside heads, with zero scratch restored (Lemma 7). -/
theorem uniformCopy_iff {k d : ℕ} (L : UniformRegTriple k d) (w : List Bool)
    (p q : HeadPos k w.length) (hzero : V L.z p = 0) :
    HeadExec w (uniformCopy L) p () q ↔ HeadFrame L.heads p q ∧ V L.x q=V L.x p ∧
      V L.y q=V L.x p ∧ V L.z q=0 := by
  rw [uniformCopy,headExec_seq_iff]; constructor
  · rintro ⟨u,hu,hq⟩
    obtain ⟨hf,hy⟩ := (uniformClear_iff L.y w p u).mp hu
    have hx := transfer_other_value (transfer_apart_symm L.xy) hf
    have hz := transfer_other_value L.yz hf
    obtain ⟨hqf,hqx,hqy,hqz⟩ := (uniformAccumulate_iff L true w u q (by omega)).mp hq
    change (V L.y q:ℤ)=(V L.y u:ℤ)+(V L.x u:ℤ) at hqy;
      exact ⟨transfer_frame_trans (frame_y L hf) hqf,by omega,by omega,hqz⟩
  · rintro ⟨hf,hx,hy,hz⟩
    have hcap := headRegValue_bound L.y p
    obtain ⟨u,hu,huy⟩ := uniformRegValue_exists L.y p 0 (by omega)
    have hux := transfer_other_value (transfer_apart_symm L.xy) hu
    have huz := transfer_other_value L.yz hu
    refine ⟨u,(uniformClear_iff L.y w p u).mpr ⟨hu,huy⟩,(uniformAccumulate_iff L true w u q (by
      omega)).mpr ?_⟩
    refine ⟨transfer_frame_trans (frame_symm (frame_y L hu)) hf,by omega,?_,hz⟩
    change (V L.y q:ℤ)=(V L.y u:ℤ)+(V L.x u:ℤ); omega
/-- Add Y into X with zero scratch Z (Lemma 7). -/
def uniformAdd {k d : ℕ} (L : UniformRegTriple k d) : HeadProg k Unit :=
  uniformAccumulate L.swap true
/-- Subtract Y from X with zero scratch Z (Lemma 7). -/
def uniformSub {k d : ℕ} (L : UniformRegTriple k d) : HeadProg k Unit :=
  uniformAccumulate L.swap false
/-- Addition is deterministic (Lemma 7). -/
theorem uniformAdd_det {k d : ℕ} (L : UniformRegTriple k d) : HeadDet (uniformAdd L) :=
  uniformAccumulate_det L.swap true
/-- Subtraction is deterministic (Lemma 7). -/
theorem uniformSub_det {k d : ℕ} (L : UniformRegTriple k d) : HeadDet (uniformSub L) :=
  uniformAccumulate_det L.swap false
/-- Exact addition, with strict capacity guard; otherwise no execution (Lemma 7). -/
theorem uniformAdd_iff {k d : ℕ} (L : UniformRegTriple k d) (w : List Bool)
    (p q : HeadPos k w.length) (hzero : V L.z p = 0) :
    HeadExec w (uniformAdd L) p () q ↔ V L.x p+V L.y p<headCap w.length d ∧
      HeadFrame L.heads p q ∧ V L.x q=V L.x p+V L.y p ∧ V L.y q=V L.y p ∧ V L.z q=0 := by
  rw [uniformAdd,uniformAccumulate_iff L.swap true w p q hzero,swap_heads];
    change (HeadFrame L.heads p q ∧ V L.y q=V L.y p ∧ (V L.x q:ℤ)=(V L.x p:ℤ)+(V L.y p:ℤ) ∧
      V L.z q=0) ↔ _
  have hb := headRegValue_bound L.x q
  constructor
  · rintro ⟨hf,hy,hx,hz⟩; exact ⟨by omega,hf,by omega,hy,hz⟩
  · rintro ⟨_hc,hf,hx,hy,hz⟩; exact ⟨hf,hy,by omega,hz⟩
/-- Exact subtraction, with non-underflow guard; otherwise no execution (Lemma 7). -/
theorem uniformSub_iff {k d : ℕ} (L : UniformRegTriple k d) (w : List Bool)
    (p q : HeadPos k w.length) (hzero : V L.z p = 0) :
    HeadExec w (uniformSub L) p () q ↔ V L.y p≤V L.x p ∧ HeadFrame L.heads p q ∧
      V L.x q=V L.x p-V L.y p ∧ V L.y q=V L.y p ∧ V L.z q=0 := by
  rw [uniformSub,uniformAccumulate_iff L.swap false w p q hzero,swap_heads];
    change (HeadFrame L.heads p q ∧ V L.y q=V L.y p ∧ (V L.x q:ℤ)=(V L.x p:ℤ)+(-(V L.y p:ℤ)) ∧
      V L.z q=0) ↔ _; constructor
  · rintro ⟨hf,hy,hx,hz⟩; exact ⟨by omega,hf,by omega,hy,hz⟩
  · rintro ⟨hc,hf,hx,hy,hz⟩; exact ⟨hf,hy,by omega,hz⟩
/-- A finite comparison result, independent of register capacity (Lemma 7). -/
inductive UniformRegOrder where | less | equal | greater
  deriving DecidableEq

/-- The comparison result has exactly three values. -/
instance : Fintype UniformRegOrder where
  elems := {.less, .equal, .greater}
  complete := by
    intro x
    cases x <;> simp

/-- Comparison of two naturals as a register-order value. -/
def uniformOrder (x y : ℕ) : UniformRegOrder :=
  if x<y then .less else if x=y then .equal else .greater
/-- One iteration of the register comparison. -/
def compareBody {k d : ℕ} (L : UniformRegTriple k d) (_ : Unit) : HeadProg k
  (Unit⊕UniformRegOrder) := headBind (uniformZero L.x) fun a => headBind (uniformZero L.y) fun b =>
    if a then .ret (.inr (if b then .equal else .less))
    else if b then .ret (.inr .greater) else headSeq (tripleStep L false) (.ret (.inl ()))
/-- Compare the first two registers using the scratch register. -/
def compareRaw {k d : ℕ} (L : UniformRegTriple k d) : HeadProg k UniformRegOrder :=
  .loop (inferInstance : Fintype Unit) (compareBody L) ()
private theorem compareRaw_det {k d : ℕ} (L : UniformRegTriple k d) : HeadDet (compareRaw L) := by
  unfold compareRaw; apply HeadDet.loop; intro _; unfold compareBody;
    apply HeadDet.bind (uniformZero_det L.x); intro a; apply HeadDet.bind (uniformZero_det L.y);
      intro b
  cases a <;> cases b <;>
    first | exact HeadDet.ret _ | exact headSeq_det (tripleStep_det L false) (HeadDet.ret _)
private def CompareInv {k d n : ℕ} (L : UniformRegTriple k d) (p q : HeadPos k n) : Prop :=
  HeadFrame L.heads p q ∧ V L.x q+V L.z q=V L.x p ∧ V L.y q+V L.z q=V L.y p
private theorem compareRaw_returns {k d : ℕ} (L : UniformRegTriple k d) (w : List Bool)
    (p : HeadPos k w.length) (hzero : V L.z p = 0) :
    TransferReturns w (compareRaw L) p (fun r q => CompareInv L p q ∧
      r=uniformOrder (V L.x p) (V L.y p)) := by
  unfold compareRaw; apply transfer_returns_loop (compareBody L) (fun _ u =>
    CompareInv L p u) (fun _ u => V L.x u)
  · intro _s u hI
    obtain ⟨hf,hx,hy⟩ := hI
    have hord : uniformOrder (V L.x u) (V L.y u)=uniformOrder (V L.x p) (V L.y p) := by
      unfold uniformOrder
      have hlt : (V L.x u<V L.y u) ↔ V L.x p<V L.y p := by omega
      have heq : (V L.x u=V L.y u) ↔ V L.x p=V L.y p := by omega
      by_cases hp : V L.x p < V L.y p
      · have hu : V L.x u < V L.y u := hlt.mpr hp
        simp [hp, hu]
      · have hu : ¬ V L.x u < V L.y u := fun h => hp (hlt.mp h)
        by_cases ep : V L.x p = V L.y p
        · have eu : V L.x u = V L.y u := heq.mpr ep
          simp [ep, eu]
        · have eu : V L.x u ≠ V L.y u := fun h => ep (heq.mp h)
          simp [hp, hu, ep, eu]
    unfold compareBody;
      refine transfer_returns_bind (transfer_returns_contract (headDigitTest_zeroSpec L.x) w u
        trivial) ?_
    intro a v ha
    obtain ⟨hvu,ha⟩ := ha
    subst v
    refine transfer_returns_bind (transfer_returns_contract (headDigitTest_zeroSpec L.y) w u
      trivial) ?_
    intro b v hb
    obtain ⟨hvu,hb⟩ := hb
    subst v
    by_cases hxu : V L.x u=0 <;> by_cases hyu : V L.y u=0
    · rw [ha,hb,ite_eq_left (decide_eq_true hxu),ite_eq_left (decide_eq_true hyu)]
      apply transfer_returns_ret; exact ⟨⟨hf,hx,hy⟩,by rw [← hord]; simp [uniformOrder,hxu,hyu]⟩
    · rw [ha,hb,ite_eq_left (decide_eq_true hxu),ite_eq_right (by simp [hyu])]
      apply transfer_returns_ret
      have hlt : V L.x u<V L.y u := by omega
      exact ⟨⟨hf,hx,hy⟩,by rw [← hord]; simp [uniformOrder,hlt]⟩
    · rw [ha,hb,ite_eq_right (by simp [hxu]),ite_eq_left (decide_eq_true hyu)]
      apply transfer_returns_ret
      have hn : ¬ V L.x u<V L.y u := by omega
      have he : V L.x u≠V L.y u := by omega
      exact ⟨⟨hf,hx,hy⟩,by rw [← hord]; simp [uniformOrder,hn,he]⟩
    · rw [ha,hb,ite_eq_right (by simp [hxu]),ite_eq_right (by simp [hyu])]
      have hp := headRegValue_bound L.x p
      have hq := headRegValue_bound L.y u
      have hs : TransferReturns w (tripleStep L false) u (fun _ v =>
          HeadFrame L.heads u v ∧ V L.x v+1=V L.x u ∧
            (V L.y v:ℤ)=(V L.y u:ℤ)+uniformDelta false 1 ∧ V L.z v=V L.z u+1) := by
        obtain ⟨v,hv⟩ := tripleStep_exists L false w u (by omega)
          (by change 0≤(V L.y u:ℤ)+(-1); omega)
          (by change (V L.y u:ℤ)+(-1)<(headCap w.length d:ℤ); omega) (by omega)
        exact ⟨⟨(),v,hv⟩,fun _ v h => tripleStep_sound L false w u v h⟩
      unfold headSeq; refine transfer_returns_bind hs ?_
      intro _ v hv
      obtain ⟨fv,ex,ey,ez⟩ := hv
      change (V L.y v:ℤ)=(V L.y u:ℤ)+(-1) at ey; apply transfer_returns_ret;
        exact ⟨⟨transfer_frame_trans hf fv,by omega,by omega⟩,by omega⟩
  · exact ⟨transfer_frame_refl _ _,by omega,by omega⟩
/-- Compare by cancelling matched units and restoring both inputs from Z (Lemma 7). -/
def uniformCompare {k d : ℕ} (L : UniformRegTriple k d) : HeadProg k UniformRegOrder :=
  headBind (compareRaw L) fun r => headSeq (uniformConsume L.rotate true) (.ret r)
/-- Comparison is deterministic on every branch (Lemma 7). -/
theorem uniformCompare_det {k d : ℕ} (L : UniformRegTriple k d) : HeadDet (uniformCompare L) :=
  HeadDet.bind (compareRaw_det L) (fun r =>
    headSeq_det (uniformConsume_det L.rotate true) (HeadDet.ret r))
/-- Comparison returns the exact order and restores every physical coordinate,
including zero scratch (Holzer, Lemma 7). -/
theorem uniformCompare_iff {k d : ℕ} (L : UniformRegTriple k d) (w : List Bool)
    (p q : HeadPos k w.length) (r : UniformRegOrder) (hzero : V L.z p = 0) :
    HeadExec w (uniformCompare L) p r q ↔ r=uniformOrder (V L.x p) (V L.y p) ∧ q=p := by
  have hs := compareRaw_returns L w p hzero
  obtain ⟨s,u,hu⟩ := hs.1
  obtain ⟨⟨hf,hx,hy⟩,he⟩ := hs.2 s u hu
  have hb : HeadExec w (uniformConsume L.rotate true) u () p := by
    apply (uniformConsume_iff L.rotate true w u p).mpr; rw [rotate_heads];
      change HeadFrame L.heads u p ∧ V L.z p=0 ∧ (V L.x p:ℤ)=(V L.x u:ℤ)+(V L.z u:ℤ) ∧
        V L.y p=V L.y u+V L.z u; exact ⟨frame_symm hf,hzero,by omega,by omega⟩
  have h : HeadExec w (uniformCompare L) p s p :=
    HeadExec.bind hu (HeadExec.bind hb (HeadExec.ret s p))
  constructor
  · intro hq
    obtain ⟨hr,hpos⟩ := headExec_det_unique hq (uniformCompare_det L) s p h
    exact ⟨hr.trans he,hpos⟩
  · rintro ⟨hr,rfl⟩
    rw [← he] at hr; subst r; exact h
/-- A comparison dispatch changes no position before the selected continuation (Lemma 7). -/
def uniformCompareBranch {k d : ℕ} {ρ : Type} (L : UniformRegTriple k d)
    (f : UniformRegOrder → HeadProg k ρ) : HeadProg k ρ := headBind (uniformCompare L) f
/-- Deterministic dispatch if every comparison continuation is deterministic (Lemma 7). -/
theorem uniformCompareBranch_det {k d : ℕ} {ρ : Type} (L : UniformRegTriple k d)
    (f : UniformRegOrder → HeadProg k ρ) (hf : ∀ r,
      HeadDet (f r)) : HeadDet (uniformCompareBranch L f) := HeadDet.bind (uniformCompare_det L) hf
/-- Exact guarded branch, with the original input positions passed to the chosen program (Lemma
  7). -/
theorem uniformCompareBranch_iff {k d : ℕ} {ρ : Type} (L : UniformRegTriple k d)
    (f : UniformRegOrder →
      HeadProg k ρ) (w : List Bool) (p q : HeadPos k w.length) (r : ρ) (hz : V L.z p = 0) :
    HeadExec w (uniformCompareBranch L f) p r q ↔
      HeadExec w (f (uniformOrder (V L.x p) (V L.y p))) p r q := by
  rw [uniformCompareBranch,headExec_bind_iff]; constructor
  · rintro ⟨a,u,ha,hf⟩
    obtain ⟨rfl,rfl⟩ := (uniformCompare_iff L w p u a hz).mp ha; exact hf
  · intro h; exact ⟨_,p,(uniformCompare_iff L w p p _ hz).mpr ⟨rfl,rfl⟩,h⟩
end Agafonov.Holzer
