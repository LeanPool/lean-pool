/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.HeadDigitMotion
public import LeanPool.FiniteStateNormality.Agafonov.Holzer.HeadExecShape

/-!
# Deterministic evaluation and marker sweeps

Holzer (2002), Theorem 6, reverse inclusion. The proof of uniqueness
uses the actual finite evaluation derivation, including each loop
iteration. Termination of a sweep is proved independently by its
remaining distance to the requested marker.
-/

@[expose] public section



namespace Agafonov.Holzer

open Logspace

/-- A deterministic structured program has at most one successful
returned value and position vector (Holzer, Theorem 6). -/
theorem headExec_det_unique {k : ℕ} {w : List Bool} {ρ : Type}
    {P : HeadProg k ρ} {p q : HeadPos k w.length} {r : ρ}
    (h : HeadExec w P p r q) :
    HeadDet P → ∀ (s : ρ) (v : HeadPos k w.length),
      HeadExec w P p s v → r=s ∧ q=v := by
  induction h with
  | ret =>
      intro _ s v hv
      cases hv
      exact ⟨rfl,rfl⟩
  | act hm =>
      intro _ s v hv
      have hm' := headExec_act_inv hv
      refine ⟨rfl,?_⟩
      funext j
      apply Fin.ext
      have ha := hm.2 j
      have hb := hm'.2 j
      simp only [Int.ofNat_eq_natCast] at ha hb
      omega
  | read =>
      intro _ s v hv
      obtain ⟨h1,h2⟩ := headExec_read_inv hv
      exact ⟨h1.symm,h2.symm⟩
  | pick =>
      rename_i ha
      intro hd s v hv
      cases hd with
      | pick =>
          rename_i huniq
          cases hv with
          | pick =>
              rename_i hb
              exact ⟨huniq _ ha _ hb,rfl⟩
  | bind _hP _hF ihP ihF =>
      intro hd s v hv
      cases hd with
      | bind hdP hdF =>
          cases hv with
          | bind hP' hF' =>
              obtain ⟨he,hq⟩ := ihP hdP _ _ hP'
              cases he
              cases hq
              exact ihF (hdF _) _ _ hF'
  | loopDone _hb ih =>
      intro hd s v hv
      cases hd with
      | loop =>
          rename_i hbody
          cases hv with
          | loopDone hb' =>
              obtain ⟨he,hq⟩ := ih (hbody _) _ _ hb'
              exact ⟨Sum.inr.inj he,hq⟩
          | loopAgain hb' _ =>
              obtain ⟨he,_⟩ := ih (hbody _) _ _ hb'
              cases he
  | loopAgain _hb _ht ihB ihT =>
      intro hd s v hv
      cases hd with
      | loop =>
          rename_i hbody
          cases hv with
          | loopDone hb' =>
              obtain ⟨he,_⟩ := ihB (hbody _) _ _ hb'
              cases he
          | loopAgain hb' ht' =>
              obtain ⟨he,hq⟩ := ihB (hbody _) _ _ hb'
              have hs := Sum.inl.inj he
              cases hs
              cases hq
              exact ihT (HeadDet.loop _ hbody) _ _ ht'

/-- A total deterministic evaluation satisfying a unique postcondition
gives the exact frozen contract, in both directions (Holzer, Theorem 6). -/
theorem headContract_total {k : ℕ} {ρ : Type} (P : HeadProg k ρ)
    (post : (w : List Bool) → HeadPos k w.length → ρ → HeadPos k w.length → Prop)
    (hd : HeadDet P)
    (hex : ∀ (w : List Bool) (p : HeadPos k w.length),
      ∃ r q, HeadExec w P p r q ∧ post w p r q)
    (hu : ∀ (w : List Bool) (p : HeadPos k w.length) (r s : ρ)
      (q v : HeadPos k w.length), post w p r q → post w p s v → r = s ∧ q = v) :
    HeadContract P (fun _ _ => True) post := by
  refine ⟨hd,?_⟩
  intro w p _
  obtain ⟨s,v,hv,hpost⟩ := hex w p
  refine ⟨⟨s,v,hv⟩,?_⟩
  intro r q
  constructor
  · intro h
    obtain ⟨he,hq⟩ := headExec_det_unique h hd s v hv
    subst r
    subst q
    exact hpost
  · intro h
    obtain ⟨he,hq⟩ := hu w p r s q v h hpost
    subst r
    subst q
    exact hv

/-- The marker at the high end of an oriented digit (Holzer, Theorem 6). -/
def headDigitEnd (up : Bool) : InputSymbol :=
  if up then .rightEnd else .leftEnd

/-- A move in the increasing direction of an oriented digit
(Holzer, Theorem 6). -/
def headDigitToward (up : Bool) : Move :=
  if up then .right else .left

/-- The observed endpoint is precisely the maximal oriented digit
(Holzer, Theorem 6). -/
theorem headDigitEnd_iff (up : Bool) (w : List Bool)
    (a : Fin (w.length + 2)) :
    headMarkInput (HolzerRead w a)=headDigitEnd up ↔
      (headRadixOrient up a).val+1=w.length+2 := by
  have ha := a.isLt
  cases up with
  | true =>
      change headMarkInput (HolzerRead w a)=.rightEnd ↔ a.val+1=w.length+2
      rw [headMark_right_iff]
      omega
  | false =>
      change headMarkInput (HolzerRead w a)=.leftEnd ↔
        w.length+2-1-a.val+1=w.length+2
      rw [headMark_left_iff]
      omega

/-- A clipped move before the oriented endpoint increases that digit
by one (Holzer, Theorem 6). -/
theorem headDigitToward_value (up : Bool) (w : List Bool)
    (a b : Fin (w.length + 2))
    (h : (headRadixOrient up a).val + 1 < w.length + 2)
    (hv : b.val = min ((headDigitToward up).apply a.val) (w.length + 1)) :
    (headRadixOrient up b).val=(headRadixOrient up a).val+1 := by
  have ha := a.isLt
  have hb := b.isLt
  cases up with
  | true =>
      change a.val+1<w.length+2 at h
      change b.val=min (a.val+1) (w.length+1) at hv
      rw [Nat.min_eq_left (by omega)] at hv
      exact hv
  | false =>
      change w.length+2-1-a.val+1<w.length+2 at h
      change b.val=min (a.val-1) (w.length+1) at hv
      rw [Nat.min_eq_left (by omega)] at hv
      change w.length+2-1-b.val=w.length+2-1-a.val+1
      omega

/-- Sweep one head to an endmarker by the frozen while combinator
(Holzer, Theorem 6). The body is the verified clipped movement;
the guard excludes the clipped stay case. -/
def headDigitSeek {k : ℕ} (up : Bool) (i : Fin k) : HeadProg k Unit :=
  headWhile i (fun a => decide (a ≠ headDigitEnd up))
    (headInputMove i (headDigitToward up))

/-- The sweep is syntactically deterministic on all branches
(Holzer, Theorem 6). -/
theorem headDigitSeek_det {k : ℕ} (up : Bool) (i : Fin k) :
    HeadDet (headDigitSeek up i) := by
  unfold headDigitSeek headWhile
  apply HeadDet.loop
  intro _
  apply HeadDet.bind (HeadDet.read i)
  intro a
  split
  · exact headSeq_det (headInputMove_holds k i (headDigitToward up)).1
      (HeadDet.ret (Sum.inl ()))
  · exact HeadDet.ret (Sum.inr ())

private theorem seek_stop {k : ℕ} (up : Bool) (i : Fin k)
    (w : List Bool) (p : HeadPos k w.length)
    (he : headMarkInput (HolzerRead w (p i)) = headDigitEnd up) :
    HeadExec w (headDigitSeek up i) p () p := by
  unfold headDigitSeek headWhile
  apply HeadExec.loopDone
  rw [headExec_bind_iff]
  refine ⟨_,p,HeadExec.read i p,?_⟩
  have hn : ¬ (decide (headMarkInput (HolzerRead w (p i)) ≠
      headDigitEnd up) = true) := by simp [he]
  rw [ite_eq_right hn]
  exact HeadExec.ret (Sum.inr ()) p

private theorem seek_continue {k : ℕ} (up : Bool) (i : Fin k)
    (w : List Bool) (p q v : HeadPos k w.length)
    (he : headMarkInput (HolzerRead w (p i)) ≠ headDigitEnd up)
    (hm : HeadExec w (headInputMove i (headDigitToward up)) p () q)
    (hr : HeadExec w (headDigitSeek up i) q () v) :
    HeadExec w (headDigitSeek up i) p () v := by
  unfold headDigitSeek headWhile at hr ⊢
  refine HeadExec.loopAgain (t := ()) ?_ hr
  apply (headExec_bind_iff w _ _ _ _ _).mpr
  refine ⟨headMarkInput (HolzerRead w (p i)), p, HeadExec.read i p, ?_⟩
  have ht : decide (headMarkInput (HolzerRead w (p i)) ≠ headDigitEnd up) = true :=
    decide_eq_true he
  rw [ite_eq_left ht, headExec_seq_iff]
  exact ⟨q, hm, HeadExec.ret (Sum.inl ()) q⟩

private theorem seek_exists {k : ℕ} (up : Bool) (i : Fin k)
    (w : List Bool) (N : ℕ) :
    ∀ p : HeadPos k w.length,
      w.length+1-(headRadixOrient up (p i)).val=N →
      ∃ q, HeadExec w (headDigitSeek up i) p () q ∧
        HeadFrame {i} p q ∧ (headRadixOrient up (q i)).val+1=w.length+2 := by
  induction N with
  | zero =>
      intro p hp
      have hb := (headRadixOrient up (p i)).isLt
      have he : (headRadixOrient up (p i)).val+1=w.length+2 := by omega
      exact ⟨p,seek_stop up i w p ((headDigitEnd_iff up w (p i)).mpr he),
        fun _ _ => rfl,he⟩
  | succ N ih =>
      intro p hp
      have hb := (headRadixOrient up (p i)).isLt
      have hlt : (headRadixOrient up (p i)).val+1<w.length+2 := by omega
      have hn : headMarkInput (HolzerRead w (p i)) ≠ headDigitEnd up :=
        fun h => (Nat.ne_of_lt hlt) ((headDigitEnd_iff up w (p i)).mp h)
      have hs := (headInputMove_holds k i (headDigitToward up)).2 w p trivial
      obtain ⟨r,q,hq⟩ := hs.1
      cases r
      obtain ⟨hf,hv⟩ := (hs.2 () q).mp hq
      have hd := headDigitToward_value up w (p i) (q i) hlt hv
      have hdist : w.length+1-(headRadixOrient up (q i)).val=N := by omega
      obtain ⟨v,he,hfr,hend⟩ := ih q hdist
      exact ⟨v,seek_continue up i w p q v hn hq he,
        fun j hj => (hfr j hj).trans (hf j hj),hend⟩

/-- A marker sweep always returns at that marker and changes no
other head (Holzer, Theorem 6). -/
theorem headDigitSeek_spec {k : ℕ} (up : Bool) (i : Fin k) :
    HeadContract (headDigitSeek up i) (fun _ _ => True)
      (fun w p _ q => HeadFrame {i} p q ∧
        (headRadixOrient up (q i)).val+1=w.length+2) := by
  apply headContract_total _ _ (headDigitSeek_det up i)
  · intro w p
    obtain ⟨q,hq,hf,he⟩ := seek_exists up i w _ p rfl
    exact ⟨(),q,hq,hf,he⟩
  · intro w p r s q v hq hv
    refine ⟨Subsingleton.elim _ _,?_⟩
    funext j
    by_cases hj : j=i
    · subst j
      have he : headRadixOrient up (q i)=headRadixOrient up (v i) := by
        apply Fin.ext
        have hq' := hq.2
        have hv' := hv.2
        omega
      exact (headRadixOrient_involutive up (q i)).symm.trans
        ((congrArg (headRadixOrient up) he).trans (headRadixOrient_involutive up (v i)))
    · have hn : j ∉ ({i} : Set (Fin k)) := by
        simpa only [Set.mem_singleton_iff] using hj
      exact (hq.1 j hn).trans (hv.1 j hn).symm

end Agafonov.Holzer
