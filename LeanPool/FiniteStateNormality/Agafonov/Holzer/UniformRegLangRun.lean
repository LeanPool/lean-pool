/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.UniformRegLangSound

/-!
# Compound soundness of the register-language compiler

Conditions, finite dispatch, branching and loops (Holzer, Lemma 7).
-/

@[expose] public section



namespace Agafonov.Holzer

local notation "V" => headRegValue
local notation "H" => headRegHeads

section Run

variable {k d m : ℕ}

theorem rCond_exec (L : UniformRegLayout k d (m + 2)) (w : List Bool)
    (b : RCond m) {a : Fin m → ℕ} {p : HeadPos k w.length}
    (hp : RInv L p a) :
    ∃ v, HeadExec w (b.compile L) p v p ∧ (v = true ↔ b.holds a) := by
  cases b with
  | zero i =>
      refine ⟨decide (V (L.reg (rI i)) p = 0), ?_, ?_⟩
      · exact (uniformZero_iff _ w p p _).mpr ⟨rfl, rfl⟩
      · simp [RCond.holds, hp.1 i]
  | lt i j =>
      simp only [RCond.compile]
      by_cases h : i = j
      · rw [dite_eq_left h]
        refine ⟨false, HeadExec.ret false p, ?_⟩
        subst h
        simp [RCond.holds]
      · rw [dite_eq_right h]
        have hc : HeadExec w (uniformCompare (rTri L i j h)) p
            (uniformOrder (a i) (a j)) p :=
          (uniformCompare_iff _ w p p _ hp.2).mpr ⟨by
            change _ = uniformOrder (V (L.reg (rI i)) p) (V (L.reg (rI j)) p)
            rw [hp.1 i, hp.1 j], rfl⟩
        refine ⟨match uniformOrder (a i) (a j) with
          | .less => true | _ => false, HeadExec.bind hc (HeadExec.ret _ p), ?_⟩
        unfold uniformOrder RCond.holds
        by_cases h1 : a i < a j
        · simp [h1]
        · by_cases h2 : a i = a j <;> simp [h1, h2]
  | eq i j =>
      simp only [RCond.compile]
      by_cases h : i = j
      · rw [dite_eq_left h]
        refine ⟨true, HeadExec.ret true p, ?_⟩
        subst h
        simp [RCond.holds]
      · rw [dite_eq_right h]
        have hc : HeadExec w (uniformCompare (rTri L i j h)) p
            (uniformOrder (a i) (a j)) p :=
          (uniformCompare_iff _ w p p _ hp.2).mpr ⟨by
            change _ = uniformOrder (V (L.reg (rI i)) p) (V (L.reg (rI j)) p)
            rw [hp.1 i, hp.1 j], rfl⟩
        refine ⟨match uniformOrder (a i) (a j) with
          | .equal => true | _ => false, HeadExec.bind hc (HeadExec.ret _ p), ?_⟩
        unfold uniformOrder RCond.holds
        by_cases h1 : a i < a j
        · simp [h1, Nat.ne_of_lt h1]
        · by_cases h2 : a i = a j <;> simp [h1, h2]

theorem rChain_sound (L : UniformRegLayout k d (m + 2)) (w : List Bool) :
    ∀ (n : ℕ) (f : Fin n → HeadProg k Unit) (v : ℕ) (hv : v < n)
      (p : HeadPos k w.length) (Q : HeadPos k w.length → Prop),
      V (L.reg (rT m)) p = v →
      (∀ u, HeadFrame (H (L.reg (rT m))) p u → V (L.reg (rT m)) u = 0 →
        ∃ q, HeadExec w (f ⟨v, hv⟩) u () q ∧ Q q) →
      ∃ q, HeadExec w (rChain L n f) p () q ∧ Q q := by
  intro n
  induction n with
  | zero => intro f v hv; exact absurd hv (Nat.not_lt_zero _)
  | succ n ih =>
      intro f v hv p Q hT hcont
      by_cases h0 : v = 0
      · subst h0
        obtain ⟨q, he, hq⟩ := hcont p (transfer_frame_refl _ p) hT
        refine ⟨q, ?_, hq⟩
        unfold rChain
        refine HeadExec.bind (s := true)
          ((uniformZero_iff _ w p p true).mpr ⟨rfl, by simp [hT]⟩) ?_
        change HeadExec w (headSeq (uniformClear (L.reg (rT m)))
          (f ⟨0, Nat.succ_pos n⟩)) p () q
        exact (headExec_seq_iff w _ _ p q ()).mpr
          ⟨p, (uniformClear_iff _ w p p).mpr ⟨transfer_frame_refl _ p, hT⟩, he⟩
      · obtain ⟨v', rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
        have hb := headRegValue_bound (L.reg (rT m)) p
        obtain ⟨p1, hf1, hv1⟩ :=
          uniformRegValue_exists (L.reg (rT m)) p v' (by omega)
        have hdec : HeadExec w (uniformShift false (L.reg (rT m))) p () p1 :=
          (uniformShift_iff false _ w p p1).mpr ⟨hf1, by
            simp [uniformDelta]
            omega⟩
        obtain ⟨q, he, hq⟩ := ih (fun c => f c.succ) v' (by omega) p1 Q hv1
          (fun u hu hz => hcont u (transfer_frame_trans hf1 hu) hz)
        refine ⟨q, ?_, hq⟩
        unfold rChain
        refine HeadExec.bind (s := false)
          ((uniformZero_iff _ w p p false).mpr ⟨rfl, by simp [hT]⟩) ?_
        change HeadExec w (headSeq (uniformShift false (L.reg (rT m)))
          (rChain L n fun c => f c.succ)) p () q
        exact (headExec_seq_iff w _ _ p q ()).mpr ⟨p1, hdec, he⟩

theorem RRun.sound (L : UniformRegLayout k d (m + 2)) (w : List Bool)
    {c : RCmd m} {a b : Fin m → ℕ}
    (h : RRun (headCap w.length d) c a b) :
    RSound L w (c.compile L) a b := by
  induction h with
  | skip a =>
      intro p hp
      exact ⟨p, HeadExec.ret () p, transfer_frame_refl _ p, hp⟩
  | @seq c e a b g h1 h2 ih1 ih2 =>
      intro p hp
      obtain ⟨u, e1, f1, i1⟩ := ih1 p hp
      obtain ⟨q, e2, f2, i2⟩ := ih2 u i1
      exact ⟨q, (headExec_seq_iff w _ _ p q ()).mpr ⟨u, e1, e2⟩,
        transfer_frame_trans f1 f2, i2⟩
  | clear i a => exact sound_clear L w i a
  | inc i a h => exact sound_inc L w i a h
  | dec i a h => exact sound_dec L w i a h
  | copy i j a hij =>
      unfold RCmd.compile
      rw [dite_eq_right (fun e => hij e.symm)]
      exact sound_copy L w hij a
  | add i j a hij hlt =>
      unfold RCmd.compile
      rw [dite_eq_right hij]
      exact sound_add L w hij a hlt
  | sub i j a hij hle =>
      unfold RCmd.compile
      rw [dite_eq_right hij]
      exact sound_sub L w hij a hle
  | @iteT b c e a g hb hrun ih =>
      intro p hp
      obtain ⟨v, hv, hiff⟩ := rCond_exec L w b hp
      have hvt : v = true := hiff.mpr hb
      subst hvt
      obtain ⟨q, he, hf, hi⟩ := ih p hp
      exact ⟨q, HeadExec.bind hv he, hf, hi⟩
  | @iteF b c e a g hb hrun ih =>
      intro p hp
      obtain ⟨v, hv, hiff⟩ := rCond_exec L w b hp
      have hvf : v = false := by
        cases v
        · rfl
        · exact absurd (hiff.mp rfl) hb
      subst hvf
      obtain ⟨q, he, hf, hi⟩ := ih p hp
      exact ⟨q, HeadExec.bind hv he, hf, hi⟩
  | @loopDone b c a hb =>
      intro p hp
      obtain ⟨v, hv, hiff⟩ := rCond_exec L w b hp
      have hvf : v = false := by
        cases v
        · rfl
        · exact absurd (hiff.mp rfl) hb
      subst hvf
      refine ⟨p, ?_, transfer_frame_refl _ p, hp⟩
      exact HeadExec.loopDone (HeadExec.bind hv (HeadExec.ret _ p))
  | @loopStep b c a a' g hb h1 h2 ih1 ih2 =>
      intro p hp
      obtain ⟨v, hv, hiff⟩ := rCond_exec L w b hp
      have hvt : v = true := hiff.mpr hb
      subst hvt
      obtain ⟨u, e1, f1, i1⟩ := ih1 p hp
      obtain ⟨q, e2, f2, i2⟩ := ih2 u i1
      refine ⟨q, ?_, transfer_frame_trans f1 f2, i2⟩
      have hbody : HeadExec w (headBind (b.compile L) fun v =>
          if v = true then headSeq (c.compile L) (.ret (Sum.inl ()))
          else .ret (Sum.inr ())) p (Sum.inl ()) u :=
        HeadExec.bind hv
          ((headExec_seq_iff w _ _ p u _).mpr ⟨u, e1, HeadExec.ret _ u⟩)
      exact HeadExec.loopAgain hbody e2
  | @cases i n f a e hlt hrun ih =>
      intro p hp
      have hai := headRegValue_bound (L.reg (rI i)) p
      have hx := hp.1 i
      obtain ⟨q1, hf1, hqx, hqy, hqz⟩ :=
        uniformTriple_exists (rTriT L i) p (a i) (a i) 0 (by omega)
          (by omega) (headCap_pos _ _)
      have hcopy : HeadExec w (uniformCopy (rTriT L i)) p () q1 :=
        (uniformCopy_iff _ w p q1 hp.2).mpr
          ⟨hf1, hqx.trans hx.symm, hqy.trans hx.symm, hqz⟩
      have hinv1 : RInv L q1 a := by
        refine ⟨fun g => ?_, hqz⟩
        by_cases hg : g = i
        · subst hg
          exact hqx
        · rw [triT_other L hf1 hg]
          exact hp.1 g
      have hfp1 : HeadFrame L.heads p q1 :=
        frame_mono (triple_heads_sub L _ _ _) hf1
      obtain ⟨q, hex, hq⟩ := rChain_sound L w n
        (fun c => (f c).compile L) (a i) hlt q1
        (fun q => HeadFrame L.heads p q ∧ RInv L q e) hqy (by
          intro u hu hzu
          have hinv : RInv L u a :=
            rInv_frame_reg L hinv1 (fun g => rI_ne_rT g) (rT_ne_rZ m).symm hu
          obtain ⟨q, he, hf, hi⟩ := ih u hinv
          exact ⟨q, he, transfer_frame_trans hfp1
            (transfer_frame_trans (frame_mono (reg_heads_sub L _) hu) hf), hi⟩)
      refine ⟨q, ?_, hq⟩
      unfold RCmd.compile
      exact (headExec_seq_iff w _ _ p q ()).mpr ⟨q1, hcopy, hex⟩

end Run

end Agafonov.Holzer
