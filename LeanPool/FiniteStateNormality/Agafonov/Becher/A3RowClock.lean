/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3RowGain
public import Mathlib.Data.Fintype.Prod

/-!
# Exact execution of the row clock

Álvarez, Becher and Carton, JCSS 103 (2019), Theorem 1.
The control contains a phase in the current physical block and
the two primary words collected so far. A block boundary emits
exactly one complete record and resets the phase and the words.
-/

@[expose] public section



namespace Agafonov.Becher.A3

noncomputable section

/-!
Use the exact finite enumeration from A3RowGain, rather than constructing a
second Fintype instance. Its cardinal and equivalence are part of the numbered
machine's type, so retaining that instance is necessary for dependent equality.
-/

attribute [local instance] instFintypeRowBuffer

private def clockEmpty {a k : ℕ} (hk : 0 < k) : RowBuffer a k :=
  ⟨(0,([],[])),hk,Nat.zero_le _⟩

private def clockAppend {a base q : ℕ} (p s : Fin q) (c : Fin a ⊕ Fin base)
    (w : List (Fin a) × List (Fin a)) : List (Fin a) × List (Fin a) :=
  match c with
  | .inl z => if s=p then (w.1++[z],w.2) else (w.1,w.2++[z])
  | .inr _ => w

private theorem clock_append_length {a base q : ℕ} (p s : Fin q) (c : Fin a ⊕ Fin base)
    (w : List (Fin a) × List (Fin a)) :
    (clockAppend p s c w).1.length+(clockAppend p s c w).2.length ≤
      w.1.length+w.2.length+1 := by
  cases c with
  | inl z =>
      by_cases hp : s=p
      · simp only [clockAppend,ite_eq_left hp,List.length_append,List.length_singleton]
        omega
      · simp only [clockAppend,ite_eq_right hp,List.length_append,List.length_singleton]
        omega
  | inr z =>
      exact Nat.le_succ _

private def clockAdvance {a base q k : ℕ} (hk : 0 < k) (p s : Fin q)
    (code : RowRecord a k → List (Fin a)) (buffer : RowBuffer a k)
    (c : Fin a ⊕ Fin base) : RowBuffer a k × List (Fin a) := by
  let w := clockAppend p s c buffer.val.2
  have hw : w.1.length+w.2.length ≤ buffer.val.1+1 := by
    have h := clock_append_length p s c buffer.val.2
    have hb := buffer.property.2
    change w.1.length+w.2.length ≤ buffer.val.2.1.length+buffer.val.2.2.length+1 at h
    omega
  if h : buffer.val.1+1=k then
    exact (clockEmpty hk, code (rowEncode w.1 w.2 (by omega) (by omega)))
  else
    have hb := buffer.property.1
    exact (⟨(buffer.val.1+1,w),by omega,hw⟩,[])

private def clockEquiv (a q k : ℕ) :
    (Fin q × RowBuffer a k) ≃ Fin (Fintype.card (Fin q × RowBuffer a k)) :=
  Fintype.equivFin _

private def clockMachineView {a base q k : ℕ} (hk : 0 < k)
    (M : CompleteDriver a base (Fin q)) (p : Fin q)
    (code : RowRecord a k → List (Fin a)) :
    SerialTransducer a base a (Fin (Fintype.card (Fin q × RowBuffer a k))) where
  driver :=
    { start := clockEquiv a q k (M.start,clockEmpty hk)
      table := fun s =>
        let e := clockEquiv a q k
        let z := e.symm s
        match M.table z.1 with
        | .inl f => .inl (fun c =>
            some (e (f c,(clockAdvance (base := base) hk p z.1 code z.2 (.inl c)).1)))
        | .inr f => .inr (fun c =>
            some (e (f c,(clockAdvance hk p z.1 code z.2 (.inr c)).1))) }
  emit s c :=
    let z := (clockEquiv a q k).symm s
    (clockAdvance hk p z.1 code z.2 c).2

/-- The private implementation is retained verbatim up to unfolding
the local expressions; the same finite enumeration is used. -/
private theorem clock_machine_view {a base q k : ℕ} (hk : 0 < k)
    (M : CompleteDriver a base (Fin q)) (p : Fin q)
    (code : RowRecord a k → List (Fin a)) :
    rowClockMachine hk M p code = clockMachineView hk M p code := by
  rfl

private def clockConfig {a q k : ℕ} (c : Cursors (Fin q))
    (b : RowBuffer a k) (o : List (Fin a)) :
    WordConfig (Fin (Fintype.card (Fin q × RowBuffer a k))) a :=
  ⟨⟨clockEquiv a q k (c.state,b),c.left,c.right⟩,o⟩

/-- A physical read has precisely the driver's movement and the
clock's buffer update, with the emitted word appended. -/
private theorem clock_next {a base q k : ℕ} (hk : 0 < k)
    (M : CompleteDriver a base (Fin q)) (p : Fin q)
    (code : RowRecord a k → List (Fin a)) (x : ℕ → Fin a) (y : ℕ → Fin base)
    (c : Cursors (Fin q)) (b : RowBuffer a k) (o : List (Fin a)) :
    (rowClockMachine hk M p code).next x y (clockConfig c b o) =
      some (clockConfig (M.next x y c)
        (clockAdvance hk p c.state code b (M.readLabel x y c)).1
        (o ++ (clockAdvance hk p c.state code b (M.readLabel x y c)).2)) := by
  rw [clock_machine_view]
  cases ht : M.table c.state with
  | inl f =>
      simp only [clockConfig,SerialTransducer.next,SerialDriver.next,
        SerialDriver.readLabel,clockMachineView,Equiv.symm_apply_apply,
        CompleteDriver.next,CompleteDriver.readLabel,ht]
      rfl
  | inr f =>
      simp only [clockConfig,SerialTransducer.next,SerialDriver.next,
        SerialDriver.readLabel,clockMachineView,Equiv.symm_apply_apply,
        CompleteDriver.next,CompleteDriver.readLabel,ht]
      rfl

/-! The front-recursive block record also admits a last-letter update. -/

private def clockWords {a base q : ℕ} (M : CompleteDriver a base (Fin q)) (p : Fin q)
    (x : ℕ → Fin a) (y : ℕ → Fin base) (c : Cursors (Fin q)) (n : ℕ) :
    List (Fin a) × List (Fin a) :=
  ((rowBlock M p x y c n).selected,(rowBlock M p x y c n).skipped)

private def clockPrepend {a base q : ℕ} (p s : Fin q) (c : Fin a ⊕ Fin base)
    (w : List (Fin a) × List (Fin a)) : List (Fin a) × List (Fin a) :=
  match c with
  | .inl z => if s=p then (z::w.1,w.2) else (w.1,z::w.2)
  | .inr _ => w

private theorem clock_words_front {a base q : ℕ}
    (M : CompleteDriver a base (Fin q)) (p : Fin q) (x : ℕ → Fin a) (y : ℕ → Fin base)
    (c : Cursors (Fin q)) (n : ℕ) :
    clockWords M p x y c (n+1) =
      clockPrepend p c.state (M.readLabel x y c)
        (clockWords M p x y (M.next x y c) n) := by
  cases ht : M.table c.state with
  | inl f =>
      by_cases hp : c.state=p
      · simp only [clockWords,rowBlock,CompleteDriver.readLabel,ht,clockPrepend,ite_eq_left hp]
      · simp only [clockWords,rowBlock,CompleteDriver.readLabel,ht,clockPrepend,ite_eq_right hp]
  | inr f =>
      simp only [clockWords,rowBlock,CompleteDriver.readLabel,ht,clockPrepend]

private theorem clock_cursor_front {a base q : ℕ}
    (M : CompleteDriver a base (Fin q)) (p : Fin q) (x : ℕ → Fin a) (y : ℕ → Fin base)
    (c : Cursors (Fin q)) (n : ℕ) :
    (rowBlock M p x y c (n+1)).cursor =
      (rowBlock M p x y (M.next x y c) n).cursor := by
  cases ht : M.table c.state with
  | inl f =>
      by_cases hp : c.state=p
      · simp only [rowBlock,ht,ite_eq_left hp]
      · simp only [rowBlock,ht,ite_eq_right hp]
  | inr f => simp only [rowBlock,ht]

private theorem clock_prepend_empty {a base q : ℕ} (p s : Fin q)
    (c : Fin a ⊕ Fin base) :
    clockPrepend p s c ([],[]) = clockAppend p s c ([],[]) := by
  cases c with
  | inl z =>
      by_cases hp : s=p
      · simp only [clockPrepend,clockAppend,ite_eq_left hp]
        rfl
      · simp only [clockPrepend,clockAppend,ite_eq_right hp]
        rfl
  | inr z => rfl

private theorem clock_prepend_append {a base q : ℕ} (p s t : Fin q)
    (c d : Fin a ⊕ Fin base) (w : List (Fin a) × List (Fin a)) :
    clockPrepend p s c (clockAppend p t d w) =
      clockAppend p t d (clockPrepend p s c w) := by
  cases c with
  | inr z => rfl
  | inl z =>
      cases d with
      | inr u => rfl
      | inl u =>
          by_cases hs : s=p
          · by_cases ht : t=p
            · simp only [clockPrepend,clockAppend,ite_eq_left hs,ite_eq_left ht,List.cons_append]
            · simp only [clockPrepend,clockAppend,ite_eq_left hs,ite_eq_right ht]
          · by_cases ht : t=p
            · simp only [clockPrepend,clockAppend,ite_eq_right hs,ite_eq_left ht]
            · simp only [clockPrepend,clockAppend,ite_eq_right hs,ite_eq_right ht,List.cons_append]

/-- Appending the next scheduled primary letter gives the exact
two words of a segment extended by one physical transition. -/
private theorem clock_words_extend {a base q : ℕ}
    (M : CompleteDriver a base (Fin q)) (p : Fin q) (x : ℕ → Fin a) (y : ℕ → Fin base)
    (c : Cursors (Fin q)) (n : ℕ) :
    clockWords M p x y c (n+1) =
      clockAppend p (rowBlock M p x y c n).cursor.state
        (M.readLabel x y (rowBlock M p x y c n).cursor)
        (clockWords M p x y c n) := by
  induction n generalizing c with
  | zero =>
      rw [clock_words_front M p x y c 0]
      exact clock_prepend_empty p c.state (M.readLabel x y c)
  | succ n ih =>
      rw [clock_words_front M p x y c (n+1)]
      rw [ih (M.next x y c)]
      rw [clock_words_front M p x y c n,clock_cursor_front M p x y c n]
      exact clock_prepend_append p c.state
        (rowBlock M p x y (M.next x y c) n).cursor.state
        (M.readLabel x y c)
        (M.readLabel x y (rowBlock M p x y (M.next x y c) n).cursor)
        (clockWords M p x y (M.next x y c) n)

private theorem clock_words_append_at {a base q : ℕ}
    (M : CompleteDriver a base (Fin q)) (p : Fin q) (x : ℕ → Fin a) (y : ℕ → Fin base)
    (T h : ℕ) :
    clockAppend p (M.run x y (T+h)).state
        (M.readLabel x y (M.run x y (T+h)))
        (clockWords M p x y (M.run x y T) h) =
      clockWords M p x y (M.run x y T) (h+1) := by
  have he := clock_words_extend M p x y (M.run x y T) h
  rw [row_block_cursor M p x y T h] at he
  exact he.symm

private theorem clock_words_bound {a base q : ℕ}
    (M : CompleteDriver a base (Fin q)) (p : Fin q) (x : ℕ → Fin a) (y : ℕ → Fin base)
    (c : Cursors (Fin q)) (h : ℕ) :
    (clockWords M p x y c h).1.length+(clockWords M p x y c h).2.length ≤ h := by
  obtain ⟨he,hb⟩ := row_block_lengths M p x y c h
  exact he.le.trans hb

/-! Describe the actual buffer at a block number and phase. -/

private def clockBufferAt {a base q k : ℕ}
    (M : CompleteDriver a base (Fin q)) (p : Fin q)
    (x : ℕ → Fin a) (y : ℕ → Fin base) (j h : ℕ) (hh : h < k) : RowBuffer a k :=
  ⟨(h,clockWords M p x y (M.run x y (j*k)) h),hh,
    clock_words_bound M p x y (M.run x y (j*k)) h⟩

private theorem clock_buffer_zero {a base q k : ℕ} (hk : 0 < k)
    (M : CompleteDriver a base (Fin q)) (p : Fin q)
    (x : ℕ → Fin a) (y : ℕ → Fin base) (j : ℕ) :
    clockBufferAt M p x y j 0 hk = clockEmpty hk :=
  Subtype.ext rfl

private def clockRecord {a k : ℕ} (w : List (Fin a) × List (Fin a))
    (hw : w.1.length + w.2.length ≤ k) : RowRecord a k :=
  rowEncode w.1 w.2 (by omega) (by omega)

private theorem clock_record_congr {a k : ℕ}
    {w v : List (Fin a) × List (Fin a)} (h : w = v)
    (hw : w.1.length + w.2.length ≤ k) (hv : v.1.length + v.2.length ≤ k) :
    clockRecord w hw = clockRecord v hv := by
  subst v
  rfl

private theorem clock_record_at {a base q : ℕ} (M : CompleteDriver a base (Fin q))
    (p : Fin q) (x : ℕ → Fin a) (y : ℕ → Fin base) (k j : ℕ) :
    clockRecord (clockWords M p x y (M.run x y (j*k)) k)
        (clock_words_bound M p x y (M.run x y (j*k)) k) =
      rowRecordAt M p x y k j :=
  rfl

private theorem clock_advance_inside {a base q k : ℕ} (hk : 0 < k)
    (p s : Fin q) (code : RowRecord a k → List (Fin a))
    (b d : RowBuffer a k) (c : Fin a ⊕ Fin base)
    (hh : b.val.1 + 1 < k)
    (he : d.val = (b.val.1 + 1, clockAppend p s c b.val.2)) :
    clockAdvance hk p s code b c = (d,[]) := by
  unfold clockAdvance
  rw [dite_eq_right (Nat.ne_of_lt hh)]
  apply congrArg (fun z : RowBuffer a k => (z,([] : List (Fin a))))
  exact Subtype.ext he.symm

private theorem clock_advance_carry {a base q k : ℕ} (hk : 0 < k)
    (p s : Fin q) (code : RowRecord a k → List (Fin a))
    (b : RowBuffer a k) (c : Fin a ⊕ Fin base)
    (hh : b.val.1 + 1 = k)
    (hb : (clockAppend p s c b.val.2).1.length +
      (clockAppend p s c b.val.2).2.length ≤ k) :
    clockAdvance hk p s code b c =
      (clockEmpty hk, code (clockRecord (clockAppend p s c b.val.2) hb)) := by
  unfold clockAdvance
  rw [dite_eq_left hh]
  unfold clockRecord
  rfl

/-- An interior phase increments the clock, appends the appropriate
letter, and emits the empty word. -/
private theorem clock_advance_at_inside {a base q k : ℕ} (hk : 0 < k)
    (M : CompleteDriver a base (Fin q)) (p : Fin q)
    (code : RowRecord a k → List (Fin a)) (x : ℕ → Fin a) (y : ℕ → Fin base)
    (j h : ℕ) (hh : h < k) (hh' : h + 1 < k) :
    clockAdvance hk p (M.run x y (j * k + h)).state code
        (clockBufferAt M p x y j h hh)
        (M.readLabel x y (M.run x y (j * k + h))) =
      (clockBufferAt M p x y j (h+1) hh',[]) := by
  refine clock_advance_inside hk p _ code _ _ _ hh' ?_
  change (h+1,clockWords M p x y (M.run x y (j*k)) (h+1)) =
    (h+1,clockAppend p (M.run x y (j * k + h)).state
      (M.readLabel x y (M.run x y (j * k + h)))
      (clockWords M p x y (M.run x y (j*k)) h))
  exact congrArg (fun w => (h+1,w)) (clock_words_append_at M p x y (j*k) h).symm

/-- At the boundary the emitted code index is the actual complete
block record. The following buffer is empty, including when the
completed block has no primary reads. -/
private theorem clock_advance_at_carry {a base q k : ℕ} (hk : 0 < k)
    (M : CompleteDriver a base (Fin q)) (p : Fin q)
    (code : RowRecord a k → List (Fin a)) (x : ℕ → Fin a) (y : ℕ → Fin base)
    (j h : ℕ) (hh : h < k) (he : h + 1 = k) :
    clockAdvance hk p (M.run x y (j * k + h)).state code
        (clockBufferAt M p x y j h hh)
        (M.readLabel x y (M.run x y (j * k + h))) =
      (clockEmpty hk, code (rowRecordAt M p x y k j)) := by
  let w := clockAppend p (M.run x y (j * k + h)).state
    (M.readLabel x y (M.run x y (j * k + h)))
    (clockWords M p x y (M.run x y (j*k)) h)
  have hw : w = clockWords M p x y (M.run x y (j*k)) k := by
    calc
      _ = clockWords M p x y (M.run x y (j*k)) (h+1) :=
        clock_words_append_at M p x y (j*k) h
      _ = _ := congrArg (clockWords M p x y (M.run x y (j*k))) he
  have hb : w.1.length+w.2.length ≤ k := by
    rw [hw]
    exact clock_words_bound M p x y (M.run x y (j*k)) k
  have hrecord : clockRecord w hb = rowRecordAt M p x y k j := by
    calc
      _ = clockRecord (clockWords M p x y (M.run x y (j*k)) k)
          (clock_words_bound M p x y (M.run x y (j*k)) k) :=
        clock_record_congr hw _ _
      _ = _ := clock_record_at M p x y k j
  have hs := clock_advance_carry hk p (M.run x y (j * k + h)).state code
    (clockBufferAt M p x y j h hh) (M.readLabel x y (M.run x y (j * k + h))) he hb
  exact hs.trans (congrArg (fun z => (clockEmpty hk, code z)) hrecord)

/-! The finite run invariant, proved without dividing inside a
dependent buffer type. -/

private def clockAt {a base q k : ℕ} (M : CompleteDriver a base (Fin q))
    (p : Fin q) (code : RowRecord a k → List (Fin a))
    (x : ℕ → Fin a) (y : ℕ → Fin base) (j h : ℕ) (hh : h < k) :
    WordConfig (Fin (Fintype.card (Fin q × RowBuffer a k))) a :=
  clockConfig (M.run x y (j * k + h)) (clockBufferAt M p x y j h hh)
    ((rowRecords M p x y k j).flatMap code)

private theorem clock_at_start {a base q k : ℕ} (hk : 0 < k)
    (M : CompleteDriver a base (Fin q)) (p : Fin q)
    (code : RowRecord a k → List (Fin a)) (x : ℕ → Fin a) (y : ℕ → Fin base) :
    (rowClockMachine hk M p code).run x y 0 =
      some (clockAt M p code x y 0 0 hk) := by
  rw [clock_machine_view]
  unfold clockAt
  rw [clock_buffer_zero hk M p x y 0,Nat.zero_mul,Nat.zero_add]
  rfl

private theorem clock_at_inside {a base q k : ℕ} (hk : 0 < k)
    (M : CompleteDriver a base (Fin q)) (p : Fin q)
    (code : RowRecord a k → List (Fin a)) (x : ℕ → Fin a) (y : ℕ → Fin base)
    (j h : ℕ) (hh : h < k) (hh' : h + 1 < k) :
    (rowClockMachine hk M p code).next x y (clockAt M p code x y j h hh) =
      some (clockAt M p code x y j (h+1) hh') := by
  unfold clockAt
  rw [clock_next,clock_advance_at_inside hk M p code x y j h hh hh']
  simp only [List.append_nil]
  rfl

private theorem clock_at_carry {a base q k : ℕ} (hk : 0 < k)
    (M : CompleteDriver a base (Fin q)) (p : Fin q)
    (code : RowRecord a k → List (Fin a)) (x : ℕ → Fin a) (y : ℕ → Fin base)
    (j h : ℕ) (hh : h < k) (he : h + 1 = k) :
    (rowClockMachine hk M p code).next x y (clockAt M p code x y j h hh) =
      some (clockAt M p code x y (j + 1) 0 hk) := by
  unfold clockAt
  rw [clock_next,clock_advance_at_carry hk M p code x y j h hh he,
    clock_buffer_zero hk M p x y (j + 1),row_records_encoded_succ]
  have htime : (j + 1)*k+0 = (j * k + h)+1 := by
    rw [Nat.succ_mul]
    omega
  rw [htime]
  rfl

/-- The exact configuration after t physical reads, expressed using
any decomposition t = j*k+h with h strictly smaller than k. -/
private theorem clock_run_at {a base q k : ℕ} (hk : 0 < k)
    (M : CompleteDriver a base (Fin q)) (p : Fin q)
    (code : RowRecord a k → List (Fin a)) (x : ℕ → Fin a) (y : ℕ → Fin base) (t : ℕ) :
    ∀ (j h : ℕ) (hh : h < k), t = j*k+h →
      (rowClockMachine hk M p code).run x y t =
        some (clockAt M p code x y j h hh) := by
  induction t with
  | zero =>
      intro j h hh ht
      have hz : j*k=0 := by omega
      have hj : j=0 := (Nat.mul_eq_zero.mp hz).resolve_right (Nat.ne_of_gt hk)
      have hh' : h=0 := by omega
      subst j
      subst h
      exact clock_at_start hk M p code x y
  | succ t ih =>
      intro j h hh ht
      cases h with
      | zero =>
          cases j with
          | zero =>
              have hz : t+1=0 := ht.trans (by simp)
              omega
          | succ j =>
              have hcarry : k-1+1=k := by omega
              have hphase : k-1<k := by omega
              have hprev : t=j*k+(k-1) := by
                rw [Nat.succ_mul] at ht
                omega
              have hr := ih j (k-1) hphase hprev
              change ((rowClockMachine hk M p code).run x y t).bind
                ((rowClockMachine hk M p code).next x y) = _
              rw [hr]
              exact clock_at_carry hk M p code x y j (k-1) hphase hcarry
      | succ h =>
          have hphase : h<k := by omega
          have hprev : t=j*k+h := by omega
          have hr := ih j h hphase hprev
          change ((rowClockMachine hk M p code).run x y t).bind
            ((rowClockMachine hk M p code).next x y) = _
          rw [hr]
          exact clock_at_inside hk M p code x y j h hphase hh

/-- Álvarez, Becher and Carton, Theorem 1: the existing finite
row clock realizes the complete physical-block history, with
exactly the original input cursors at every time. -/
theorem row_clock_run_holds :
    ∀ (a base q k : ℕ) (hk : 0 < k)
      (M : CompleteDriver a base (Fin q)) (p : Fin q)
      (code : RowRecord a k → List (Fin a)),
      RowClockRun M p code (rowClockMachine hk M p code) := by
  intro a base q k hk M p code x y t
  have hh : t%k<k := Nat.mod_lt t hk
  have ht : (t/k)*k+t%k=t := Nat.div_add_mod' t k
  refine ⟨clockAt M p code x y (t/k) (t%k) hh,
    clock_run_at hk M p code x y t (t/k) (t%k) hh ht.symm,?_,?_,rfl⟩
  · change (M.run x y ((t/k)*k+t%k)).left = (M.run x y t).left
    rw [ht]
  · change (M.run x y ((t/k)*k+t%k)).right = (M.run x y t).right
    rw [ht]

/-- Theorem 1: a positive primary-row score gives a slice compressor
with strictly subunit normalized ratio. -/
theorem RowGainCompilerStatement_holds : RowGainCompilerStatement :=
  row_gain_of_clock row_clock_run_holds

/-- Theorem 1: a local imbalance on normal marginals gives a
strictly compressing serial slice in one of the two orientations. -/
theorem ImbalanceCodingStatement_holds : ImbalanceCodingStatement :=
  imbalance_coding_of_clock row_clock_run_holds

end
end Agafonov.Becher.A3
