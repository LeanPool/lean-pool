/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.UniformRegProduct

/-!
# A guarded register language over head registers

A small structured language on a finite file of numerical registers
(Holzer, Lemma 7). Its big-step semantics is pure arithmetic with a
capacity guard; the compiler targets the exact head programs of the
register library. Two further registers of the layout are reserved:
a zero scratch register and a dispatch temporary.
-/

@[expose] public section



namespace Agafonov.Holzer

local notation "V" => headRegValue
local notation "H" => headRegHeads

/-- Conditions of the register language (Holzer, Lemma 7). -/
inductive RCond (m : ℕ) where
  | zero : Fin m → RCond m
  | lt : Fin m → Fin m → RCond m
  | eq : Fin m → Fin m → RCond m

/-- Truth of a condition in a numerical state. -/
def RCond.holds {m : ℕ} : RCond m → (Fin m → ℕ) → Prop
  | .zero i, a => a i = 0
  | .lt i j, a => a i < a j
  | .eq i j, a => a i = a j

/-- Commands of the register language (Holzer, Lemma 7). -/
inductive RCmd (m : ℕ) where
  | skip : RCmd m
  | seq : RCmd m → RCmd m → RCmd m
  | clear : Fin m → RCmd m
  | inc : Fin m → RCmd m
  | dec : Fin m → RCmd m
  | copy : Fin m → Fin m → RCmd m
  | add : Fin m → Fin m → RCmd m
  | sub : Fin m → Fin m → RCmd m
  | ite : RCond m → RCmd m → RCmd m → RCmd m
  | repeatWhile : RCond m → RCmd m → RCmd m
  | cases : Fin m → (n : ℕ) → (Fin n → RCmd m) → RCmd m

/-- Big-step semantics with capacity bound `C`: a missing derivation is a
guard failure or divergence. `copy i j` overwrites `i` with `j`. -/
inductive RRun {m : ℕ} (C : ℕ) :
    RCmd m → (Fin m → ℕ) → (Fin m → ℕ) → Prop where
  | skip (a : Fin m → ℕ) : RRun C .skip a a
  | seq {c d : RCmd m} {a b e : Fin m → ℕ} :
      RRun C c a b → RRun C d b e → RRun C (.seq c d) a e
  | clear (i : Fin m) (a : Fin m → ℕ) :
      RRun C (.clear i) a (uniformRegWrite a i 0)
  | inc (i : Fin m) (a : Fin m → ℕ) : a i + 1 < C →
      RRun C (.inc i) a (uniformRegWrite a i (a i + 1))
  | dec (i : Fin m) (a : Fin m → ℕ) : 0 < a i →
      RRun C (.dec i) a (uniformRegWrite a i (a i - 1))
  | copy (i j : Fin m) (a : Fin m → ℕ) : i ≠ j →
      RRun C (.copy i j) a (uniformRegWrite a i (a j))
  | add (i j : Fin m) (a : Fin m → ℕ) : i ≠ j → a i + a j < C →
      RRun C (.add i j) a (uniformRegWrite a i (a i + a j))
  | sub (i j : Fin m) (a : Fin m → ℕ) : i ≠ j → a j ≤ a i →
      RRun C (.sub i j) a (uniformRegWrite a i (a i - a j))
  | iteT {b : RCond m} {c d : RCmd m} {a e : Fin m → ℕ} :
      b.holds a → RRun C c a e → RRun C (.ite b c d) a e
  | iteF {b : RCond m} {c d : RCmd m} {a e : Fin m → ℕ} :
      ¬ b.holds a → RRun C d a e → RRun C (.ite b c d) a e
  | loopDone {b : RCond m} {c : RCmd m} {a : Fin m → ℕ} :
      ¬ b.holds a → RRun C (.repeatWhile b c) a a
  | loopStep {b : RCond m} {c : RCmd m} {a a' e : Fin m → ℕ} :
      b.holds a → RRun C c a a' → RRun C (.repeatWhile b c) a' e →
      RRun C (.repeatWhile b c) a e
  | cases {i : Fin m} {n : ℕ} {f : Fin n → RCmd m} {a e : Fin m → ℕ}
      (h : a i < n) : RRun C (f ⟨a i, h⟩) a e → RRun C (.cases i n f) a e

section Compile

variable {k d m : ℕ}

/-- Position of a user register in the layout. -/
def rI (i : Fin m) : Fin (m + 2) := Fin.castAdd 2 i
/-- The zero scratch register of the layout. -/
def rZ (m : ℕ) : Fin (m + 2) := Fin.natAdd m 0
/-- The dispatch temporary of the layout. -/
def rT (m : ℕ) : Fin (m + 2) := Fin.natAdd m 1

theorem rI_ne {i j : Fin m} (h : i ≠ j) : rI i ≠ rI j := by
  intro e
  apply h
  apply Fin.ext
  have := congrArg Fin.val e
  simpa [rI] using this

theorem rI_ne_rZ (i : Fin m) : rI i ≠ rZ m := by
  intro e
  have := congrArg Fin.val e
  have hi := i.isLt
  simp [rI, rZ] at this
  omega

theorem rI_ne_rT (i : Fin m) : rI i ≠ rT m := by
  intro e
  have := congrArg Fin.val e
  have hi := i.isLt
  simp [rI, rT] at this
  omega

theorem rT_ne_rZ (m : ℕ) : rT m ≠ rZ m := by
  intro e
  have := congrArg Fin.val e
  simp [rT, rZ] at this

/-- The arithmetic triple on user registers `i`, `j` and the zero scratch. -/
def rTri (L : UniformRegLayout k d (m + 2)) (i j : Fin m) (h : i ≠ j) :
    UniformRegTriple k d :=
  L.triple (rI i) (rI j) (rZ m) (rI_ne h) (rI_ne_rZ i) (rI_ne_rZ j)

/-- The triple copying a user register into the dispatch temporary. -/
def rTriT (L : UniformRegLayout k d (m + 2)) (i : Fin m) :
    UniformRegTriple k d :=
  L.triple (rI i) (rT m) (rZ m) (rI_ne_rT i) (rI_ne_rZ i) (rT_ne_rZ m)

/-- Compilation of conditions. -/
def RCond.compile (L : UniformRegLayout k d (m + 2)) :
    RCond m → HeadProg k Bool
  | .zero i => uniformZero (L.reg (rI i))
  | .lt i j =>
      if h : i = j then .ret false
      else headBind (uniformCompare (rTri L i j h)) fun o =>
        .ret (match o with | .less => true | _ => false)
  | .eq i j =>
      if h : i = j then .ret true
      else headBind (uniformCompare (rTri L i j h)) fun o =>
        .ret (match o with | .equal => true | _ => false)

/-- Dispatch on the value of the temporary: the branch `c` runs after the
temporary has been decremented `c` times and cleared. -/
def rChain (L : UniformRegLayout k d (m + 2)) :
    (n : ℕ) → (Fin n → HeadProg k Unit) → HeadProg k Unit
  | 0, _ => .fail
  | n + 1, f =>
      headBind (uniformZero (L.reg (rT m))) fun z =>
        if z then headSeq (uniformClear (L.reg (rT m))) (f ⟨0, Nat.succ_pos n⟩)
        else headSeq (uniformShift false (L.reg (rT m)))
          (rChain L n fun c => f c.succ)

/-- Compilation of commands to head programs. -/
def RCmd.compile (L : UniformRegLayout k d (m + 2)) : RCmd m → HeadProg k Unit
  | .skip => .ret ()
  | .seq c e => headSeq (c.compile L) (e.compile L)
  | .clear i => uniformClear (L.reg (rI i))
  | .inc i => uniformShift true (L.reg (rI i))
  | .dec i => uniformShift false (L.reg (rI i))
  | .copy i j => if h : j = i then .fail else uniformCopy (rTri L j i h)
  | .add i j => if h : i = j then .fail else uniformAdd (rTri L i j h)
  | .sub i j => if h : i = j then .fail else uniformSub (rTri L i j h)
  | .ite b c e =>
      headBind (b.compile L) fun v => if v then c.compile L else e.compile L
  | .repeatWhile b c =>
      .loop (inferInstance : Fintype Unit)
        (fun _ => headBind (b.compile L) fun v =>
          if v then headSeq (c.compile L) (.ret (Sum.inl ()))
          else .ret (Sum.inr ())) ()
  | .cases i _ f =>
      headSeq (uniformCopy (rTriT L i)) (rChain L _ fun c => (f c).compile L)

theorem RCond.compile_det (L : UniformRegLayout k d (m + 2)) (b : RCond m) :
    HeadDet (b.compile L) := by
  cases b with
  | zero i => exact uniformZero_det _
  | lt i j =>
      simp only [RCond.compile]
      by_cases h : i = j
      · rw [dite_eq_left h]; exact HeadDet.ret _
      · rw [dite_eq_right h]
        exact HeadDet.bind (uniformCompare_det _) fun _ => HeadDet.ret _
  | eq i j =>
      simp only [RCond.compile]
      by_cases h : i = j
      · rw [dite_eq_left h]; exact HeadDet.ret _
      · rw [dite_eq_right h]
        exact HeadDet.bind (uniformCompare_det _) fun _ => HeadDet.ret _

theorem rChain_det (L : UniformRegLayout k d (m + 2)) :
    ∀ (n : ℕ) (f : Fin n → HeadProg k Unit), (∀ c, HeadDet (f c)) →
      HeadDet (rChain L n f)
  | 0, _, _ => HeadDet.fail
  | n + 1, f, hf => by
      unfold rChain
      refine HeadDet.bind (uniformZero_det _) fun z => ?_
      by_cases hz : z = true
      · rw [ite_eq_left hz]
        exact headSeq_det (uniformClear_det _) (hf _)
      · rw [ite_eq_right hz]
        exact headSeq_det (uniformShift_det _ _)
          (rChain_det L n _ fun c => hf c.succ)

theorem RCmd.compile_det (L : UniformRegLayout k d (m + 2)) (c : RCmd m) :
    HeadDet (c.compile L) := by
  induction c with
  | skip => exact HeadDet.ret ()
  | seq c e ihc ihe => exact headSeq_det ihc ihe
  | clear i => exact uniformClear_det _
  | inc i => exact uniformShift_det _ _
  | dec i => exact uniformShift_det _ _
  | copy i j =>
      unfold RCmd.compile
      by_cases h : j = i
      · rw [dite_eq_left h]; exact HeadDet.fail
      · rw [dite_eq_right h]; exact uniformCopy_det _
  | add i j =>
      unfold RCmd.compile
      by_cases h : i = j
      · rw [dite_eq_left h]; exact HeadDet.fail
      · rw [dite_eq_right h]; exact uniformAdd_det _
  | sub i j =>
      unfold RCmd.compile
      by_cases h : i = j
      · rw [dite_eq_left h]; exact HeadDet.fail
      · rw [dite_eq_right h]; exact uniformSub_det _
  | ite b c e ihc ihe =>
      refine HeadDet.bind (b.compile_det L) fun v => ?_
      by_cases hv : v = true
      · rw [ite_eq_left hv]; exact ihc
      · rw [ite_eq_right hv]; exact ihe
  | repeatWhile b c ih =>
      refine HeadDet.loop () fun _ => HeadDet.bind (b.compile_det L) fun v => ?_
      by_cases hv : v = true
      · rw [ite_eq_left hv]; exact headSeq_det ih (HeadDet.ret _)
      · rw [ite_eq_right hv]; exact HeadDet.ret _
  | cases i n f ih =>
      exact headSeq_det (uniformCopy_det _) (rChain_det L _ _ ih)

end Compile

end Agafonov.Holzer
