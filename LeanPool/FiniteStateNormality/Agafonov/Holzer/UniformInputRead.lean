/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.UniformRegDivision
public import LeanPool.FiniteStateNormality.Agafonov.Holzer.HeadDigitSweep

/-!
# Actual-input access by a reserved head

The input head is never a digit head. Length counting and addressed reading
use guarded register updates and clipped physical head moves
(Holzer, Lemma 7 and Theorem 8).
-/

@[expose] public section



namespace Agafonov.Holzer

open Logspace

/-- A fixed register layout with one physical head reserved for input access
(Holzer, Lemma 7). -/
structure UniformInputLayout (k d m : ℕ) where
  /-- Registers allocated to the input program. -/
  registers : UniformRegLayout k d m
  /-- Input-reading head outside the register layout. -/
  readHead : Fin k
  readFresh : readHead ∉ registers.heads

/-- All heads that an input-access program is permitted to change
(Holzer, Theorem 8). -/
def uniformInputHeads {k d m : ℕ} (L : UniformInputLayout k d m) : Set (Fin k) :=
  L.registers.heads ∪ {L.readHead}

/-- A frame on a smaller allowed set is also a frame on a larger one. -/
theorem uniformFrame_mono {k n : ℕ} {A B : Set (Fin k)}
    {p q : HeadPos k n} (hab : A ⊆ B) (h : HeadFrame A p q) :
    HeadFrame B p q := by
  intro i hi
  exact h i (fun ha => hi (hab ha))

/-- A register value is unchanged when its digit heads are outside the
allowed-to-change set. -/
theorem uniformRegValue_frame {k d n : ℕ} (R : HeadReg k d)
    {A : Set (Fin k)} {p q : HeadPos k n}
    (hfresh : ∀ j, R j ∉ A) (hframe : HeadFrame A p q) :
    headRegValue R p = headRegValue R q := by
  unfold headRegValue
  apply Finset.sum_congr rfl
  intro j _
  rw [hframe (R j) (hfresh j)]

/-- The reserved input head is outside each register in the layout. -/
theorem uniformInput_read_fresh {k d m : ℕ}
    (L : UniformInputLayout k d m) (j : Fin m) :
    L.readHead ∉ headRegHeads (L.registers.reg j) := by
  intro h
  exact L.readFresh ⟨j, h⟩

/-- A clipped input move preserves every disjoint register. -/
private theorem uniformInputMove_preserves {k d : ℕ} (R : HeadReg k d)
    (i : Fin k) (hi : i ∉ headRegHeads R) (m : Move)
    (w : List Bool) (p q : HeadPos k w.length)
    (h : HeadExec w (headInputMove i m) p () q) :
    headRegValue R q = headRegValue R p := by
  have hs := (headInputMove_holds k i m).2 w p trivial
  obtain ⟨hf, _⟩ := (hs.2 () q).mp h
  symm
  apply uniformRegValue_frame R (A := {i})
  · intro j hj
    exact hi ⟨j, hj⟩
  · exact hf

/-- The exact contract for one clipped move of the reserved input head. -/
private theorem uniformInputMove_returns {k : ℕ} (i : Fin k) (m : Move)
    (w : List Bool) (p : HeadPos k w.length) :
    TransferReturns w (headInputMove i m) p
      (fun _ q => HeadFrame {i} p q ∧
        (q i).val = min (m.apply (p i).val) (w.length+1)) :=
  transfer_returns_contract (headInputMove_holds k i m) w p trivial

/-- Return the reserved head to the Left marker (Holzer, Theorem 6). -/
def uniformInputRewind {k : ℕ} (i : Fin k) : HeadProg k Unit :=
  headDigitSeek false i

/-- Rewinding is deterministic (Holzer, Theorem 6). -/
theorem uniformInputRewind_det {k : ℕ} (i : Fin k) :
    HeadDet (uniformInputRewind i) :=
  headDigitSeek_det false i

/-- Rewinding changes only the reserved head and ends at physical position
zero (Holzer, Theorem 6). -/
theorem uniformInputRewind_iff {k : ℕ} (i : Fin k) (w : List Bool)
    (p q : HeadPos k w.length) :
    HeadExec w (uniformInputRewind i) p () q ↔
      HeadFrame {i} p q ∧ (q i).val = 0 := by
  have hs := (headDigitSeek_spec false i).2 w p trivial
  have hend :
      (headRadixOrient false (q i)).val+1=w.length+2 ↔ (q i).val=0 :=
    (headDigitEnd_iff false w (q i)).symm.trans (headMark_left_iff w (q i))
  simpa only [uniformInputRewind, hend] using hs.2 () q

/-- The counting sweep stops at the Right marker, incrementing once per
ordinary input cell (Holzer, Theorem 8). -/
def uniformLengthSweepBody {k d : ℕ} (R : HeadReg k d)
    (i : Fin k) (_ : Unit) : HeadProg k (Unit ⊕ Unit) :=
  headBind (.read i) fun a =>
    if a = .rightEnd then
      .ret (.inr ())
    else
      headSeq (uniformShift true R)
        (headSeq (headInputMove i .right) (.ret (.inl ())))

/-- Count all ordinary cells from the first data cell to the Right marker
(Holzer, Theorem 8). -/
def uniformLengthSweep {k d : ℕ} (R : HeadReg k d) (i : Fin k) :
    HeadProg k Unit :=
  .loop inferInstance (uniformLengthSweepBody R i) ()

/-- The counting sweep is deterministic (Holzer, Theorem 8). -/
theorem uniformLengthSweep_det {k d : ℕ} (R : HeadReg k d) (i : Fin k) :
    HeadDet (uniformLengthSweep R i) := by
  unfold uniformLengthSweep
  apply HeadDet.loop
  intro _
  unfold uniformLengthSweepBody
  apply HeadDet.bind (HeadDet.read i)
  intro a
  split
  · exact HeadDet.ret _
  · exact headSeq_det (uniformShift_det true R)
      (headSeq_det (headInputMove_holds k i .right).1 (HeadDet.ret _))

/-- A successful counting sweep exists whenever the register can hold the
entire input length. The induction parameter is the number of ordinary
cells still to be crossed (Holzer, Theorem 8). -/
private theorem uniformLengthSweep_exists {k d : ℕ}
    (R : HeadReg k d) (i : Fin k) (hi : i ∉ headRegHeads R)
    (w : List Bool) (hcap : w.length < headCap w.length d) :
    ∀ m (p : HeadPos k w.length),
      1 ≤ (p i).val →
      (p i).val + m = w.length+1 →
      headRegValue R p + m = w.length →
      ∃ q, HeadExec w (uniformLengthSweep R i) p () q ∧
        HeadFrame (headRegHeads R ∪ {i}) p q ∧
        headRegValue R q = w.length ∧ (q i).val = w.length+1 := by
  intro m
  induction m with
  | zero =>
      intro p hp hpos hval
      have hrightPos : (p i).val = w.length+1 := by omega
      have hright :
          headMarkInput (HolzerRead w (p i)) = .rightEnd :=
        (headMark_right_iff w (p i)).mpr hrightPos
      have hread : HeadExec w (.read i) p .rightEnd p := by
        rw [← hright]
        exact HeadExec.read i p
      have hbody : HeadExec w (uniformLengthSweepBody R i ()) p
          (.inr ()) p := by
        unfold uniformLengthSweepBody
        rw [headExec_bind_iff]
        refine ⟨.rightEnd, p, hread, ?_⟩
        rw [ite_eq_left rfl]
        exact HeadExec.ret (Sum.inr ()) p
      refine ⟨p, HeadExec.loopDone hbody, ?_, ?_, hrightPos⟩
      · exact transfer_frame_refl _ _
      · omega
  | succ m ih =>
      intro p hp hpos hval
      have hbefore : (p i).val < w.length+1 := by omega
      have hnotLeft :
          headMarkInput (HolzerRead w (p i)) ≠ .leftEnd := by
        intro h
        have hz := (headMark_left_iff w (p i)).mp h
        omega
      have hnotRight :
          headMarkInput (HolzerRead w (p i)) ≠ .rightEnd := by
        intro h
        have hz := (headMark_right_iff w (p i)).mp h
        omega
      obtain ⟨b, hbit⟩ :
          ∃ b, headMarkInput (HolzerRead w (p i)) = .bit b := by
        cases hsym : HolzerRead w (p i) with
        | left =>
            exact False.elim (hnotLeft (by simp [headMarkInput, hsym]))
        | right =>
            exact False.elim (hnotRight (by simp [headMarkInput, hsym]))
        | letter b =>
            exact ⟨b, by simp [headMarkInput]⟩
      have hfit : headRegValue R p + 1 < headCap w.length d := by
        omega
      obtain ⟨u, huFrame, huValue⟩ :=
        uniformRegValue_exists R p (headRegValue R p+1) hfit
      have hshift : HeadExec w (uniformShift true R) p () u :=
        (uniformShift_iff true R w p u).mpr
          ⟨huFrame, by
            have h1 : uniformDelta true 1 = 1 := by simp [uniformDelta]
            omega⟩
      have hreadSame : u i = p i := huFrame i hi
      obtain ⟨⟨⟩, v, hmove⟩ :=
        (uniformInputMove_returns i .right w u).1
      have hmovePost :=
        (uniformInputMove_returns i .right w u).2 () v hmove
      have hposV : (v i).val = (p i).val+1 := by
        have hmoveEq : (v i).val = min (Move.right.apply (u i).val) (w.length+1) :=
          hmovePost.2
        rw [hreadSame] at hmoveEq
        have hbound : (p i).val+1 ≤ w.length+1 := by omega
        simpa [Move.apply, Nat.min_eq_left hbound] using hmoveEq
      have hvalueV :
          headRegValue R v = headRegValue R p+1 := by
        have hpv := uniformInputMove_preserves R i hi .right w u v hmove
        omega
      have hframeStep : HeadFrame (headRegHeads R ∪ {i}) p v :=
        transfer_frame_trans (transfer_frame_left huFrame)
          (transfer_frame_right hmovePost.1)
      have hbody : HeadExec w (uniformLengthSweepBody R i ()) p
          (.inl ()) v := by
        have hread : HeadExec w (.read i) p (.bit b) p := by
          rw [← hbit]
          exact HeadExec.read i p
        unfold uniformLengthSweepBody
        rw [headExec_bind_iff]
        refine ⟨.bit b, p, hread, ?_⟩
        rw [ite_eq_right (by simp)]
        rw [headExec_seq_iff]
        refine ⟨u, hshift, ?_⟩
        rw [headExec_seq_iff]
        exact ⟨v, hmove, HeadExec.ret (Sum.inl ()) v⟩
      obtain ⟨q, hrec, hframeRec, hvalueRec, hposRec⟩ :=
        ih v (by omega) (by omega) (by omega)
      exact ⟨q, HeadExec.loopAgain hbody hrec,
        transfer_frame_trans hframeStep hframeRec,
        hvalueRec, hposRec⟩

/-- A counting sweep has a unique endpoint with the prescribed register
value and Right-marker position. -/
private theorem uniformLengthSweep_endpoint_unique {k d n : ℕ}
    (R : HeadReg k d) (i : Fin k) (_hi : i ∉ headRegHeads R)
    {p q v : HeadPos k n}
    (hq : HeadFrame (headRegHeads R ∪ {i}) p q)
    (hv : HeadFrame (headRegHeads R ∪ {i}) p v)
    (hvalue : headRegValue R q = headRegValue R v)
    (hpos : (q i).val = (v i).val) : q = v := by
  funext j
  by_cases hj : j ∈ headRegHeads R
  · obtain ⟨t, rfl⟩ := hj
    exact transfer_value_digits R hvalue t
  · by_cases hri : j=i
    · subst j
      exact Fin.ext hpos
    · have hout : j ∉ headRegHeads R ∪ {i} := by simp [hj, hri]
      exact (hq j hout).trans (hv j hout).symm

/-- Exact contract for the counting sweep from the first data cell
(Holzer, Theorem 8). -/
theorem uniformLengthSweep_iff {k d : ℕ} (R : HeadReg k d) (i : Fin k)
    (hi : i ∉ headRegHeads R) (w : List Bool) (p q : HeadPos k w.length)
    (hcap : w.length < headCap w.length d)
    (hpos : (p i).val = 1) (hzero : headRegValue R p = 0) :
    HeadExec w (uniformLengthSweep R i) p () q ↔
      HeadFrame (headRegHeads R ∪ {i}) p q ∧
      headRegValue R q=w.length ∧ (q i).val=w.length+1 := by
  obtain ⟨v, hv, hframe, hvalue, hright⟩ :=
    uniformLengthSweep_exists R i hi w hcap w.length p
      (by omega) (by omega) (by omega)
  constructor
  · intro h
    obtain ⟨_, rfl⟩ :=
      headExec_det_unique hv (uniformLengthSweep_det R i) () q h
    exact ⟨hframe, hvalue, hright⟩
  · rintro ⟨hq, hvalueQ, hrightQ⟩
    have heq := uniformLengthSweep_endpoint_unique R i hi hq hframe
      (hvalueQ.trans hvalue.symm) (by omega)
    cases heq
    exact hv

/-- The length register is cleared, the input head is rewound, and the
counting sweep is followed by a final rewind (Holzer, Theorem 8). -/
def uniformLength {k d : ℕ} (L : UniformInputLayout k d 1) : HeadProg k Unit :=
  let R := L.registers.reg (0 : Fin 1)
  headSeq (uniformClear R)
    (headSeq (uniformInputRewind L.readHead)
      (headSeq (headInputMove L.readHead .right)
        (headSeq (uniformLengthSweep R L.readHead)
          (uniformInputRewind L.readHead))))

/-- Length counting is deterministic (Holzer, Theorem 8). -/
theorem uniformLength_det {k d : ℕ} (L : UniformInputLayout k d 1) :
    HeadDet (uniformLength L) := by
  unfold uniformLength
  exact headSeq_det (uniformClear_det _)
    (headSeq_det (uniformInputRewind_det _)
      (headSeq_det (headInputMove_holds k L.readHead .right).1
        (headSeq_det (uniformLengthSweep_det _ _)
          (uniformInputRewind_det _))))

/-- A successful length program has the exact input length, provided the
register capacity is strictly larger than the input length. -/
theorem uniformLength_exists {k d : ℕ}
    (L : UniformInputLayout k d 1) (w : List Bool)
    (p : HeadPos k w.length)
    (hcap : w.length < headCap w.length d) :
    ∃ q, HeadExec w (uniformLength L) p () q ∧
      HeadFrame (headRegHeads (L.registers.reg (0 : Fin 1)) ∪
        {L.readHead}) p q ∧
      headRegValue (L.registers.reg (0 : Fin 1)) q=w.length ∧
      (q L.readHead).val=0 := by
  let R := L.registers.reg (0 : Fin 1)
  obtain ⟨u, hclearFrame, hclearValue⟩ :=
    uniformRegValue_exists R p 0 (by
      have hp := headRegValue_bound R p
      exact Nat.zero_lt_of_lt hp)
  have hclear : HeadExec w (uniformClear R) p () u :=
    (uniformClear_iff R w p u).mpr ⟨hclearFrame, hclearValue⟩
  obtain ⟨⟨⟩, v, hrewind⟩ :=
    ((headDigitSeek_spec false L.readHead).2 w u trivial).1
  have hrewindPost :=
    (((headDigitSeek_spec false L.readHead).2 w u trivial).2 () v).mp hrewind
  have hleft :
      (headRadixOrient false (v L.readHead)).val+1=w.length+2 :=
    hrewindPost.2
  have hleftMarker :=
    (headDigitEnd_iff false w (v L.readHead)).mpr hleft
  have hleftPos : (v L.readHead).val=0 :=
    (headMark_left_iff w (v L.readHead)).mp hleftMarker
  have hreadFresh := uniformInput_read_fresh L (0 : Fin 1)
  have hR_v : headRegValue R v=0 := by
    have hval := uniformRegValue_frame R
      (fun j hj => by exact hreadFresh ⟨j, hj⟩) hrewindPost.1
    rw [← hval]
    exact hclearValue
  obtain ⟨_, z, hmove⟩ :=
    (uniformInputMove_returns L.readHead .right w v).1
  have hmovePost :=
    (uniformInputMove_returns L.readHead .right w v).2 () z hmove
  have hposOne : (z L.readHead).val=1 := by
    have hmoveEq : (z L.readHead).val =
        min (Move.right.apply (v L.readHead).val) (w.length+1) := hmovePost.2
    rw [hleftPos] at hmoveEq
    simpa [Move.apply, Nat.min_eq_left (by omega : 1 ≤ w.length+1)] using
      hmoveEq
  have hR_z : headRegValue R z=0 := by
    have hval := uniformInputMove_preserves R L.readHead hreadFresh
      .right w v z hmove
    rw [hval, hR_v]
  obtain ⟨t, hsweep, hframeSweep, hvalueSweep, hright⟩ :=
    uniformLengthSweep_exists R L.readHead hreadFresh w hcap w.length z
      (by omega) (by omega) (by omega)
  obtain ⟨⟨⟩, q, hrewindLast⟩ :=
    ((headDigitSeek_spec false L.readHead).2 w t trivial).1
  have hrewindLastPost :=
    (((headDigitSeek_spec false L.readHead).2 w t trivial).2 () q).mp hrewindLast
  have hrightMarker :=
    (headDigitEnd_iff false w (q L.readHead)).mpr hrewindLastPost.2
  have hzeroRead : (q L.readHead).val=0 :=
    (headMark_left_iff w (q L.readHead)).mp hrightMarker
  have hR_q : headRegValue R q=w.length := by
    have hval := uniformRegValue_frame R
      (fun j hj => by exact hreadFresh ⟨j, hj⟩) hrewindLastPost.1
    rw [← hval]
    exact hvalueSweep
  have hframeClear :
      HeadFrame (headRegHeads R ∪ {L.readHead}) p u :=
    uniformFrame_mono (by intro j hj; exact Or.inl hj) hclearFrame
  have hframeRewind :
      HeadFrame (headRegHeads R ∪ {L.readHead}) u v :=
    uniformFrame_mono (by intro j hj; exact Or.inr hj) hrewindPost.1
  have hframeMove :
      HeadFrame (headRegHeads R ∪ {L.readHead}) v z :=
    uniformFrame_mono (by intro j hj; exact Or.inr hj) hmovePost.1
  have hframeLast :
      HeadFrame (headRegHeads R ∪ {L.readHead}) t q :=
    uniformFrame_mono (by intro j hj; exact Or.inr hj) hrewindLastPost.1
  have hframe := transfer_frame_trans
    (transfer_frame_trans
      (transfer_frame_trans
        (transfer_frame_trans hframeClear hframeRewind) hframeMove)
      hframeSweep) hframeLast
  have hrun : HeadExec w (uniformLength L) p () q := by
    unfold uniformLength
    rw [headExec_seq_iff]
    refine ⟨u, hclear, ?_⟩
    rw [headExec_seq_iff]
    refine ⟨v, hrewind, ?_⟩
    rw [headExec_seq_iff]
    refine ⟨z, hmove, ?_⟩
    rw [headExec_seq_iff]
    exact ⟨t, hsweep, hrewindLast⟩
  exact ⟨q, hrun, hframe, hR_q, hzeroRead⟩

/-- Exact length contract on arbitrary initial head positions. The
strict guard is `w.length < headCap w.length d) (Holzer, Theorem 8). -/
theorem uniformLength_iff {k d : ℕ}
    (L : UniformInputLayout k d 1) (w : List Bool)
    (p q : HeadPos k w.length)
    (hcap : w.length < headCap w.length d) :
    HeadExec w (uniformLength L) p () q ↔
      HeadFrame (headRegHeads (L.registers.reg (0 : Fin 1)) ∪
        {L.readHead}) p q ∧
      headRegValue (L.registers.reg (0 : Fin 1)) q=w.length ∧
      (q L.readHead).val=0 := by
  obtain ⟨v, hv, hframe, hvalue, hleft⟩ := uniformLength_exists L w p hcap
  constructor
  · intro h
    obtain ⟨_, rfl⟩ := headExec_det_unique hv (uniformLength_det L) () q h
    exact ⟨hframe, hvalue, hleft⟩
  · rintro ⟨hq, hvalueQ, hleftQ⟩
    have heq := uniformLengthSweep_endpoint_unique
      (L.registers.reg (0 : Fin 1)) L.readHead
      (uniformInput_read_fresh L (0 : Fin 1)) hq hframe
      (hvalueQ.trans hvalue.symm) (by omega)
    cases heq
    exact hv

/-- The addressed read returns the actual padded tape symbol at address
`j`; addresses beyond the Right marker have the specified default
`.rightEnd` (Holzer, Theorem 8). -/
def uniformPaddedRead (w : List Bool) (j : ℕ) : InputSymbol :=
  headMarkInput (HolzerRead w
    ⟨min j (w.length+1), by omega⟩)

/-- The three disjoint registers used by addressed reading: address,
countdown spare, and auxiliary copy spare (Holzer, Lemma 7). -/
def uniformReadTriple {k d : ℕ} (L : UniformInputLayout k d 3) :
    UniformRegTriple k d :=
  L.registers.triple (0 : Fin 3) (1 : Fin 3) (2 : Fin 3)
    (by decide) (by decide) (by decide)

/-- The reserved head is fresh from the three addressed-read registers. -/
theorem uniformRead_fresh_x {k d : ℕ}
    (L : UniformInputLayout k d 3) :
    L.readHead ∉ headRegHeads (uniformReadTriple L).x :=
  uniformInput_read_fresh L 0

theorem uniformRead_fresh_y {k d : ℕ}
    (L : UniformInputLayout k d 3) :
    L.readHead ∉ headRegHeads (uniformReadTriple L).y :=
  uniformInput_read_fresh L 1

theorem uniformRead_fresh_z {k d : ℕ}
    (L : UniformInputLayout k d 3) :
    L.readHead ∉ headRegHeads (uniformReadTriple L).z :=
  uniformInput_read_fresh L 2

/-- Counted right moves are clipped at the Right marker; their endpoint
is the minimum of the requested address and the Right-marker position. -/
private theorem uniformCountedSteps_right_pos {k d : ℕ}
    (R : HeadReg k d) (i : Fin k) (hi : i ∉ headRegHeads R)
    (w : List Bool) :
    ∀ j (p q : HeadPos k w.length),
      UniformCountedSteps w
        (headSeq (uniformShift false R) (headInputMove i .right)) j p q →
      (q i).val = min ((p i).val+j) (w.length+1) := by
  intro j
  induction j with
  | zero =>
      intro p q h
      change q=p at h
      subst q
      simp [Nat.min_eq_left (by omega : (p i).val ≤ w.length+1)]
  | succ j ih =>
      intro p q h
      obtain ⟨u, hstep, htail⟩ := h
      obtain ⟨v, hshift, hmove⟩ :=
        (headExec_seq_iff w (uniformShift false R)
          (headInputMove i .right) p u ()).mp hstep
      have hshiftFrame := (uniformShift_iff false R w p v).mp hshift |>.1
      have hposV : (v i).val=(p i).val := by
        have heq := hshiftFrame i hi
        exact congrArg Fin.val heq
      have hmovePost :=
        ((headInputMove_holds k i .right).2 w v trivial).2 () u
      have hposU : (u i).val =
          min ((p i).val+1) (w.length+1) := by
        have hu : HeadFrame {i} v u ∧
            (u i).val = min (Move.right.apply (v i).val) (w.length+1) :=
          hmovePost.mp hmove
        rw [hposV] at hu
        simpa [Move.apply] using hu.2
      have htailPos := ih u q htail
      omega

/-- Every finite countdown can be executed by clipped right moves. -/
private theorem uniformCountedSteps_right_exists {k d : ℕ}
    (R : HeadReg k d) (i : Fin k) (hi : i ∉ headRegHeads R)
    (w : List Bool) :
    ∀ j (p : HeadPos k w.length),
      headRegValue R p=j →
      ∃ q, UniformCountedSteps w
        (headSeq (uniformShift false R) (headInputMove i .right)) j p q := by
  intro j
  induction j with
  | zero =>
      intro p hp
      exact ⟨p, rfl⟩
  | succ j ih =>
      intro p hp
      obtain ⟨u, hframe, hvalue⟩ :=
        uniformRegValue_exists R p j (by
          have hb := headRegValue_bound R p
          omega)
      have hshift : HeadExec w (uniformShift false R) p () u :=
        (uniformShift_iff false R w p u).mpr ⟨hframe, by
          have h1 : uniformDelta false 1 = -1 := by simp [uniformDelta]
          omega⟩
      obtain ⟨⟨⟩, v, hmove⟩ :=
        (uniformInputMove_returns i .right w u).1
      have hstep : HeadExec w
          (headSeq (uniformShift false R) (headInputMove i .right)) p () v :=
        (headExec_seq_iff w _ _ p v ()).mpr ⟨u, hshift, hmove⟩
      have hpres := uniformInputMove_preserves R i hi .right w u v hmove
      obtain ⟨q, htail⟩ := ih v (by rw [hpres, hvalue])
      exact ⟨q, ⟨v, hstep, htail⟩⟩

/-- A guarded repeat consumes its counter, preserves the other registers,
and performs exactly that many clipped right moves. -/
theorem uniformRepeat_right_exists {k d : ℕ}
    (T : UniformRegTriple k d) (i : Fin k)
    (hreadX : i ∉ headRegHeads T.x)
    (hreadY : i ∉ headRegHeads T.y)
    (hreadZ : i ∉ headRegHeads T.z)
    (w : List Bool) (p : HeadPos k w.length) :
    ∃ q, HeadExec w (uniformRepeat T.y (headInputMove i .right)) p () q ∧
      HeadFrame (headRegHeads T.y ∪ {i}) p q ∧
      headRegValue T.y q=0 ∧
      headRegValue T.x q=headRegValue T.x p ∧
      headRegValue T.z q=headRegValue T.z p ∧
      (q i).val=min ((p i).val+headRegValue T.y p) (w.length+1) := by
  have hpres : ∀ u v, HeadExec w (headInputMove i .right) u () v →
      headRegValue T.y v=headRegValue T.y u := by
    intro u v h
    exact uniformInputMove_preserves T.y i hreadY .right w u v h
  have hframe : ∀ u v, HeadExec w (headInputMove i .right) u () v →
      HeadFrame {i} u v := by
    intro u v h
    exact ((uniformInputMove_returns i .right w u).2 () v h).1
  obtain ⟨q, hcount⟩ :=
    uniformCountedSteps_right_exists T.y i hreadY w
      (headRegValue T.y p) p rfl
  have hrun := (uniformRepeat_iff T.y (headInputMove i .right)
    w hpres p q).mpr hcount
  obtain ⟨hframeRepeat, hzero⟩ :=
    uniformRepeat_frame_zero T.y (headInputMove i .right) w {i}
      hpres hframe p q hrun
  have hx := uniformRegValue_frame T.x
    (fun j hj => by
      rcases hj with ⟨t, ht⟩ | ht
      · exact T.xy j t ht.symm
      · exact hreadX ⟨j, ht⟩) hframeRepeat
  have hz := uniformRegValue_frame T.z
    (fun j hj => by
      rcases hj with ⟨t, ht⟩ | ht
      · exact T.yz t j ht
      · exact hreadZ ⟨j, ht⟩) hframeRepeat
  have hpos := uniformCountedSteps_right_pos T.y i hreadY w
    (headRegValue T.y p) p q hcount
  exact ⟨q, hrun, hframeRepeat, hzero, hx.symm, hz.symm, hpos⟩

/-- The addressed read program copies the address to a countdown spare,
moves right by that many clipped steps, reads the actual symbol, and
rewinds to Left (Holzer, Theorem 8). -/
def uniformReadBit {k d : ℕ} (L : UniformInputLayout k d 3) :
    HeadProg k InputSymbol :=
  let T := uniformReadTriple L
  headSeq (uniformClear T.z)
    (headSeq (uniformInputRewind L.readHead)
      (headSeq (uniformCopy T)
        (headSeq (uniformRepeat T.y (headInputMove L.readHead .right))
          (headBind (.read L.readHead) fun a =>
            headSeq (uniformInputRewind L.readHead) (.ret a)))))

/-- Addressed reading is deterministic (Holzer, Theorem 8). -/
theorem uniformReadBit_det {k d : ℕ} (L : UniformInputLayout k d 3) :
    HeadDet (uniformReadBit L) := by
  let T := uniformReadTriple L
  unfold uniformReadBit
  exact headSeq_det (uniformClear_det T.z)
    (headSeq_det (uniformInputRewind_det L.readHead)
      (headSeq_det (uniformCopy_det T)
        (headSeq_det
          (uniformRepeat_det T.y
            (headInputMove_holds k L.readHead .right).1)
          (HeadDet.bind (HeadDet.read L.readHead)
            (fun a => headSeq_det (uniformInputRewind_det L.readHead)
              (HeadDet.ret a))))))

/-- A successful addressed read has a canonical endpoint and returns the
padded symbol. -/
private theorem uniformReadBit_exists {k d : ℕ}
    (L : UniformInputLayout k d 3) (w : List Bool)
    (p : HeadPos k w.length) :
    ∃ a q, HeadExec w (uniformReadBit L) p a q ∧
      HeadFrame ((uniformReadTriple L).heads ∪ {L.readHead}) p q ∧
      headRegValue (uniformReadTriple L).x q =
        headRegValue (uniformReadTriple L).x p ∧
      headRegValue (uniformReadTriple L).y q=0 ∧
      headRegValue (uniformReadTriple L).z q=0 ∧
      (q L.readHead).val=0 ∧
      a=uniformPaddedRead w
        (headRegValue (uniformReadTriple L).x p) := by
  let T := uniformReadTriple L
  let i := L.readHead
  have hreadX := uniformRead_fresh_x L
  have hreadY := uniformRead_fresh_y L
  have hreadZ := uniformRead_fresh_z L
  obtain ⟨u0, hclearFrame, hclearValue⟩ :=
    uniformRegValue_exists T.z p 0 (by
      have hb := headRegValue_bound T.z p
      omega)
  have hclear : HeadExec w (uniformClear T.z) p () u0 :=
    (uniformClear_iff T.z w p u0).mpr ⟨hclearFrame, hclearValue⟩
  obtain ⟨⟨⟩, u1, hrewind⟩ :=
    ((headDigitSeek_spec false i).2 w u0 trivial).1
  have hrewindPost :=
    (((headDigitSeek_spec false i).2 w u0 trivial).2 () u1).mp hrewind
  have hleftMarker :=
    (headDigitEnd_iff false w (u1 i)).mpr hrewindPost.2
  have hleft : (u1 i).val=0 :=
    (headMark_left_iff w (u1 i)).mp hleftMarker
  have hZ_u1 : headRegValue T.z u1=0 := by
    have hv := uniformRegValue_frame T.z
      (fun j hj => hreadZ ⟨j, hj⟩) hrewindPost.1
    rw [← hv]
    exact hclearValue
  have hX_u1 : headRegValue T.x u1=headRegValue T.x p := by
    have hv := uniformRegValue_frame T.x
      (fun j hj => hreadX ⟨j, hj⟩) hrewindPost.1
    have hv0 := uniformRegValue_frame T.x
      (fun j hj => by
        rcases hj with ⟨t, ht⟩
        exact T.xz j t ht.symm) hclearFrame
    omega
  obtain ⟨u2, hframeCp, hxCp, hyCp, hzCp⟩ :=
    uniformTriple_exists T u1 (headRegValue T.x u1)
      (headRegValue T.x u1) 0
      (headRegValue_bound T.x u1)
      (headRegValue_bound T.x u1)
      (Nat.zero_lt_of_lt (headRegValue_bound T.x u1))
  have hcopy : HeadExec w (uniformCopy T) u1 () u2 :=
    (uniformCopy_iff T w u1 u2 hZ_u1).mpr ⟨hframeCp, hxCp, hyCp, hzCp⟩
  have hcopyPost :=
    (uniformCopy_iff T w u1 u2 hZ_u1).mp hcopy
  obtain ⟨u3, hwalk, hwalkFrame, hY_u3, hX_u3, hZ_u3, hposU3⟩ :=
    uniformRepeat_right_exists T i hreadX hreadY hreadZ w u2
  have hY_u2 : headRegValue T.y u2=headRegValue T.x p := by
    rw [hcopyPost.2.2.1, hX_u1]
  have hiT : i ∉ T.heads := by
    intro h
    rcases h with h | h | h
    · exact hreadX h
    · exact hreadY h
    · exact hreadZ h
  have hposU2 : (u2 i).val=0 := by
    rw [hframeCp i hiT]
    exact hleft
  have hposU3 :
      (u3 i).val=min (headRegValue T.x p) (w.length+1) := by
    rw [hposU2, hY_u2] at hposU3
    simpa using hposU3
  let a := uniformPaddedRead w (headRegValue T.x p)
  have hreadAt : HeadExec w (.read i) u3 a u3 := by
    unfold a uniformPaddedRead
    have hpos : (u3 i).val =
        min (headRegValue T.x p) (w.length+1) := hposU3
    have heq : u3 i =
        ⟨min (headRegValue T.x p) (w.length+1), by omega⟩ := by
      apply Fin.ext
      exact hpos
    rw [← heq]
    exact HeadExec.read i u3
  obtain ⟨⟨⟩, q, hrewindLast⟩ :=
    ((headDigitSeek_spec false i).2 w u3 trivial).1
  have hrewindLastPost :=
    (((headDigitSeek_spec false i).2 w u3 trivial).2 () q).mp hrewindLast
  have hleftLast :=
    (headDigitEnd_iff false w (q i)).mpr hrewindLastPost.2
  have hreadZero : (q i).val=0 :=
    (headMark_left_iff w (q i)).mp hleftLast
  have hX_q : headRegValue T.x q=headRegValue T.x p := by
    have hv := uniformRegValue_frame T.x
      (fun j hj => hreadX ⟨j, hj⟩) hrewindLastPost.1
    omega
  have hY_q : headRegValue T.y q=0 := by
    have hv := uniformRegValue_frame T.y
      (fun j hj => hreadY ⟨j, hj⟩) hrewindLastPost.1
    omega
  have hZ_q : headRegValue T.z q=0 := by
    have hv := uniformRegValue_frame T.z
      (fun j hj => hreadZ ⟨j, hj⟩) hrewindLastPost.1
    omega
  have hframeClear :
      HeadFrame (T.heads ∪ {i}) p u0 :=
    uniformFrame_mono (by intro j hj; exact Or.inl (Or.inr (Or.inr hj))) hclearFrame
  have hframeRewind :
      HeadFrame (T.heads ∪ {i}) u0 u1 :=
    uniformFrame_mono (by intro j hj; exact Or.inr hj) hrewindPost.1
  have hframeCopy :
      HeadFrame (T.heads ∪ {i}) u1 u2 :=
    uniformFrame_mono (by intro j hj; exact Or.inl hj) hcopyPost.1
  have hframeWalk :
      HeadFrame (T.heads ∪ {i}) u2 u3 :=
    uniformFrame_mono (by
      intro j hj
      rcases hj with hj | hj
      · exact Or.inl (Or.inr (Or.inl hj))
      · exact Or.inr hj) hwalkFrame
  have hframeLast :
      HeadFrame (T.heads ∪ {i}) u3 q :=
    uniformFrame_mono (by intro j hj; exact Or.inr hj) hrewindLastPost.1
  have hframe := transfer_frame_trans
    (transfer_frame_trans
      (transfer_frame_trans
        (transfer_frame_trans hframeClear hframeRewind) hframeCopy)
      hframeWalk) hframeLast
  have hrun : HeadExec w (uniformReadBit L) p a q := by
    unfold uniformReadBit
    rw [headExec_seq_iff]
    refine ⟨u0, hclear, ?_⟩
    rw [headExec_seq_iff]
    refine ⟨u1, hrewind, ?_⟩
    rw [headExec_seq_iff]
    refine ⟨u2, hcopy, ?_⟩
    rw [headExec_seq_iff]
    refine ⟨u3, hwalk, ?_⟩
    rw [headExec_bind_iff]
    refine ⟨a, u3, hreadAt, ?_⟩
    exact (headExec_seq_iff w _ _ u3 q a).mpr ⟨q, hrewindLast, HeadExec.ret a q⟩
  exact ⟨a, q, hrun, hframe, hX_q, hY_q, hZ_q, hreadZero, rfl⟩

/-- Endpoints of an addressed read are unique from the three register
values, the reserved-head position, and the outside frame. -/
private theorem uniformReadEndpoint_unique {k d n : ℕ}
    (T : UniformRegTriple k d) (i : Fin k) (_hi : i ∉ T.heads)
    {p q v : HeadPos k n}
    (hq : HeadFrame (T.heads ∪ {i}) p q)
    (hv : HeadFrame (T.heads ∪ {i}) p v)
    (hx : headRegValue T.x q = headRegValue T.x v)
    (hy : headRegValue T.y q = headRegValue T.y v)
    (hz : headRegValue T.z q = headRegValue T.z v)
    (hp : (q i).val = (v i).val) : q=v := by
  funext j
  by_cases hj : j ∈ T.heads
  · rcases hj with hxj | hyz
    · obtain ⟨t, rfl⟩ := hxj
      exact transfer_value_digits T.x hx t
    · rcases hyz with hyj | hzj
      · obtain ⟨t, rfl⟩ := hyj
        exact transfer_value_digits T.y hy t
      · obtain ⟨t, rfl⟩ := hzj
        exact transfer_value_digits T.z hz t
  · by_cases hji : j=i
    · subst j
      exact Fin.ext hp
    · have hout : j ∉ T.heads ∪ {i} := by simp [hj, hji]
      exact (hq j hout).trans (hv j hout).symm

/-- Exact addressed-read contract. The address is preserved, the countdown
spare is restored to zero, and an out-of-range address returns RightEnd. -/
theorem uniformReadBit_iff {k d : ℕ}
    (L : UniformInputLayout k d 3) (w : List Bool)
    (p q : HeadPos k w.length) (a : InputSymbol) :
    HeadExec w (uniformReadBit L) p a q ↔
      HeadFrame ((uniformReadTriple L).heads ∪ {L.readHead}) p q ∧
      headRegValue (uniformReadTriple L).x q =
        headRegValue (uniformReadTriple L).x p ∧
      headRegValue (uniformReadTriple L).y q=0 ∧
      headRegValue (uniformReadTriple L).z q=0 ∧
      (q L.readHead).val=0 ∧
      a=uniformPaddedRead w
        (headRegValue (uniformReadTriple L).x p) := by
  let T := uniformReadTriple L
  obtain ⟨a0, v, hv, hframe, hx, hy, hz, hp, ha⟩ :=
    uniformReadBit_exists L w p
  constructor
  · intro h
    obtain ⟨rfl, rfl⟩ := headExec_det_unique hv (uniformReadBit_det L) a q h
    exact ⟨hframe, hx, hy, hz, hp, ha⟩
  · rintro ⟨hq, hxq, hyq, hzq, hpq, haq⟩
    have heq := uniformReadEndpoint_unique T L.readHead
      (by
        intro h
        rcases h with h | h | h
        · exact uniformRead_fresh_x L h
        · exact uniformRead_fresh_y L h
        · exact uniformRead_fresh_z L h)
      hq hframe (hxq.trans hx.symm) (hyq.trans hy.symm) (hzq.trans hz.symm)
      (by omega)
    have haeq : a=a0 := by rw [haq, ha]
    cases heq
    cases haeq
    exact hv


end Agafonov.Holzer
