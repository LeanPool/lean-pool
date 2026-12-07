/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.HeadRadix
public import LeanPool.FiniteStateNormality.Agafonov.Holzer.HeadExecShape
public import LeanPool.FiniteStateNormality.Agafonov.Holzer.LemmaTwelveRouting

/-!
# Single-head motions and marker sweeps

Holzer (2002), Theorem 6, reverse inclusion. These lemmas use only the
frozen structured evaluation relation, not its compilation theorem.
-/

@[expose] public section



namespace Agafonov.Holzer

open Logspace

/-- The return instruction changes no position (Holzer, Theorem 6). -/
theorem headExec_ret_iff {k : ℕ} {ρ : Type} (w : List Bool)
    (a r : ρ) (p q : HeadPos k w.length) :
    HeadExec w (.ret a) p r q ↔ r=a ∧ q=p := by
  constructor
  · intro h
    cases h
    exact ⟨rfl,rfl⟩
  · rintro ⟨h1,h2⟩
    rw [h1,h2]
    exact HeadExec.ret a p

/-- A symbol read preserves all head positions (Holzer, Theorem 6). -/
theorem headExec_read_iff {k : ℕ} (w : List Bool) (i : Fin k)
    (p q : HeadPos k w.length) (a : InputSymbol) :
    HeadExec w (.read i) p a q ↔
      a=headMarkInput (HolzerRead w (p i)) ∧ q=p := by
  constructor
  · intro h
    exact headExec_read_inv h
  · rintro ⟨rfl,h2⟩
    rw [h2]
    exact HeadExec.read i p

/-- Evaluation of a finite-result continuation is composition
(Holzer, Theorem 6). -/
theorem headExec_bind_iff {k : ℕ} {σ ρ : Type} [Fintype σ]
    (w : List Bool) (P : HeadProg k σ) (F : σ → HeadProg k ρ)
    (p q : HeadPos k w.length) (r : ρ) :
    HeadExec w (headBind P F) p r q ↔
      ∃ a u, HeadExec w P p a u ∧ HeadExec w (F a) u r q := by
  constructor
  · intro h
    change HeadExec w (.bind inferInstance P F) p r q at h
    cases h with
    | bind hP hF => exact ⟨_,_,hP,hF⟩
  · rintro ⟨a,u,hP,hF⟩
    exact HeadExec.bind hP hF

/-- Sequential composition for a Unit-returning prefix
(Holzer, Theorem 6). -/
theorem headExec_seq_iff {k : ℕ} {ρ : Type}
    (w : List Bool) (P : HeadProg k Unit) (Q : HeadProg k ρ)
    (p q : HeadPos k w.length) (r : ρ) :
    HeadExec w (headSeq P Q) p r q ↔
      ∃ u, HeadExec w P p () u ∧ HeadExec w Q u r q := by
  rw [headSeq,headExec_bind_iff]
  constructor
  · rintro ⟨a,u,hP,hQ⟩
    cases a
    exact ⟨u,hP,hQ⟩
  · rintro ⟨u,hP,hQ⟩
    exact ⟨(),u,hP,hQ⟩

/-- Sequential composition preserves syntactic determinism
(Holzer, Theorem 6). -/
theorem headSeq_det {k : ℕ} {ρ : Type}
    {P : HeadProg k Unit} {Q : HeadProg k ρ}
    (hp : HeadDet P) (hq : HeadDet Q) : HeadDet (headSeq P Q) :=
  HeadDet.bind hp (fun _ => hq)

/-- A read identifies Left precisely at coordinate zero
(Holzer, Theorem 6). -/
theorem headMark_left_iff (w : List Bool) (a : Fin (w.length + 2)) :
    headMarkInput (HolzerRead w a)=.leftEnd ↔ a.val=0 := by
  rw [← bp_read_left w a]
  cases HolzerRead w a <;> simp [headMarkInput]

/-- A read identifies Right precisely at the maximal coordinate
(Holzer, Theorem 6). -/
theorem headMark_right_iff (w : List Bool) (a : Fin (w.length + 2)) :
    headMarkInput (HolzerRead w a)=.rightEnd ↔ a.val=w.length+1 := by
  rw [← bp_read_right w a]
  cases HolzerRead w a <;> simp [headMarkInput]

/-- Update just one bounded physical coordinate (Holzer, Theorem 6). -/
def headSetPos {k n : ℕ} (p : HeadPos k n) (i : Fin k)
    (a : Fin (n + 2)) : HeadPos k n :=
  fun j => if j=i then a else p j

/-- The designated coordinate of the update (Holzer, Theorem 6). -/
theorem headSetPos_self {k n : ℕ} (p : HeadPos k n) (i : Fin k)
    (a : Fin (n + 2)) : headSetPos p i a i=a := by
  simp [headSetPos]

/-- The update preserves every other coordinate (Holzer, Theorem 6). -/
theorem headSetPos_other {k n : ℕ} (p : HeadPos k n) (i j : Fin k)
    (a : Fin (n + 2)) (h : j ≠ i) : headSetPos p i a j=p j := by
  simp [headSetPos,h]

/-- A bounded target with the given signed displacement is an exact
single-head execution, in both directions (Holzer, Theorem 6). -/
theorem headExec_moveAt_iff {k : ℕ} (w : List Bool) (i : Fin k)
    (m : HolzerDir) (p q : HeadPos k w.length) :
    HeadExec w (.act (headMoveAt i m)) p () q ↔
      HeadFrame {i} p q ∧
        ((q i).val : ℤ)=((p i).val : ℤ)+HolzerOffset m := by
  constructor
  · intro h
    have hm := headExec_act_inv h
    refine ⟨?_,?_⟩
    · intro j hj
      have hne : j ≠ i := by simpa only [Set.mem_singleton_iff] using hj
      have hd := hm.2 j
      simp only [headMoveAt,ite_eq_right hne,HolzerOffset,Int.ofNat_eq_natCast] at hd
      apply Fin.ext
      omega
    · have hd := hm.2 i
      simpa [headMoveAt] using hd
  · rintro ⟨hf,hm⟩
    have hd (j : Fin k) : ((q j).val : ℤ) =
        ((p j).val : ℤ)+HolzerOffset (headMoveAt i m j) := by
      by_cases he : j=i
      · subst j
        simpa [headMoveAt] using hm
      · have hp := hf j (by simpa only [Set.mem_singleton_iff] using he)
        rw [hp]
        simp [headMoveAt,he,HolzerOffset]
    exact HeadExec.act ⟨bp_motion_legal w p q _ hd,fun j => hd j⟩

/-- The frozen clipped input motion is a legal signed displacement
(Holzer, Theorem 6). -/
theorem headClippedDir_value (w : List Bool) (a : Fin (w.length + 2))
    (m : Move) :
    ((min (m.apply a.val) (w.length+1) : ℕ) : ℤ) =
      (a.val : ℤ)+HolzerOffset (headClippedDir m (headMarkInput (HolzerRead w a))) := by
  have ha := a.isLt
  cases m with
  | stay =>
      have hm : min a.val (w.length+1)=a.val := Nat.min_eq_left (by omega)
      cases headMarkInput (HolzerRead w a) <;>
        simp only [Move.apply,hm,headClippedDir,HolzerOffset,Int.add_zero]
  | left =>
      by_cases hz : a.val=0
      · have he := (headMark_left_iff w a).mpr hz
        simp [Move.apply,hz,he,headClippedDir,HolzerOffset]
      · have he : headMarkInput (HolzerRead w a) ≠ .leftEnd :=
          fun h => hz ((headMark_left_iff w a).mp h)
        have hm : min (a.val-1) (w.length+1)=a.val-1 := Nat.min_eq_left (by omega)
        cases h : headMarkInput (HolzerRead w a) with
        | leftEnd => exact (he h).elim
        | bit _x =>
            simp only [Move.apply,hm,headClippedDir,HolzerOffset]
            omega
        | rightEnd =>
            simp only [Move.apply,hm,headClippedDir,HolzerOffset]
            omega
  | right =>
      by_cases hz : a.val=w.length+1
      · have he := (headMark_right_iff w a).mpr hz
        have hm : min (a.val+1) (w.length+1)=a.val := by omega
        simp [Move.apply,hm,he,headClippedDir,HolzerOffset]
      · have he : headMarkInput (HolzerRead w a) ≠ .rightEnd :=
          fun h => hz ((headMark_right_iff w a).mp h)
        have hm : min (a.val+1) (w.length+1)=a.val+1 := Nat.min_eq_left (by omega)
        cases h : headMarkInput (HolzerRead w a) with
        | rightEnd => exact (he h).elim
        | leftEnd =>
            simp only [Move.apply,hm,headClippedDir,HolzerOffset]
            omega
        | bit _x =>
            simp only [Move.apply,hm,headClippedDir,HolzerOffset]
            omega

/-- The actual TM input movement is total, clipped, deterministic,
and leaves all other heads unchanged (Holzer, Theorem 6). -/
theorem headInputMove_holds : ∀ k (i : Fin k) m,
    HeadInputMoveSpec i m (headInputMove i m) := by
  intro k i m
  refine ⟨HeadDet.bind (HeadDet.read i) (fun a => HeadDet.act _),?_⟩
  intro w p _
  have he (q : HeadPos k w.length) :
      HeadExec w (headInputMove i m) p () q ↔
        HeadFrame {i} p q ∧ (q i).val=min (m.apply (p i).val) (w.length+1) := by
    rw [headInputMove,headExec_bind_iff]
    constructor
    · rintro ⟨a,u,hr,hm⟩
      obtain ⟨h1,h2⟩ := (headExec_read_iff w i p u a).mp hr
      subst h1
      rw [h2] at hm
      obtain ⟨hf,hd⟩ := (headExec_moveAt_iff w i _ p q).mp hm
      have hv := headClippedDir_value w (p i) m
      exact ⟨hf,by omega⟩
    · rintro ⟨hf,hd⟩
      refine ⟨_,p,HeadExec.read i p,(headExec_moveAt_iff w i _ p q).mpr ⟨hf,?_⟩⟩
      rw [hd]
      exact headClippedDir_value w (p i) m
  let a : Fin (w.length+2) := ⟨min (m.apply (p i).val) (w.length+1),
    Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  let q := headSetPos p i a
  have hf : HeadFrame {i} p q := by
    intro j hj
    exact headSetPos_other p i j a (by simpa only [Set.mem_singleton_iff] using hj)
  have hv : (q i).val=min (m.apply (p i).val) (w.length+1) := by
    change (headSetPos p i a i).val=_
    rw [headSetPos_self]
  refine ⟨⟨(),q,(he q).mpr ⟨hf,hv⟩⟩,?_⟩
  intro r q'
  cases r
  exact he q'

end Agafonov.Holzer
