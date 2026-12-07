/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.Transducer
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch22Ratios
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic.FinCases

/-!
# Oracle coding of a transducer output

Becher, Carton and Heiber, *Finite-state independence*, Theory Comput.
Syst. 62 (2018), Proposition 3.2.

The committed compressor contract is injectivity on its accepted
domain for a fixed oracle. Consequently a partial comparison machine
may reject at the first mismatch, rather than escape and copy. This
simplifies the proof without changing the conditional infimum:
every matching pair is accepted, and at most one primary is accepted
for each oracle. A zero is emitted after every complete block of
k+1 matching letters. The simulated output buffer contains only the
unread part of one bounded emission of the unary machine.
-/

@[expose] public section



namespace Agafonov.Becher

open Filter
open scoped ENNReal

noncomputable section

/-- Read a letter with the unary-tape oracle transducer. -/
def ocUnary {b : ℕ} (M : Transducer b 1) (p : Fin M.size)
    (a : Fin b) : Option (Fin M.size × List (Fin b)) :=
  M.step p (fun _ => a)

/-- Maximum output length of a single unary-transducer transition. -/
def ocCap {b : ℕ} (M : Transducer b 1) : ℕ :=
  (Finset.univ : Finset (Fin M.size × Fin b)).sup
    (fun pa => ((ocUnary M pa.1 pa.2).map (fun r => r.2.length)).getD 0)

private theorem oc_emission_bound {b : ℕ} (M : Transducer b 1)
    (p : Fin M.size) (a : Fin b) (r : Fin M.size × List (Fin b))
    (h : ocUnary M p a = some r) : r.2.length ≤ ocCap M := by
  have H := Finset.le_sup
    (f := fun pa : Fin M.size × Fin b =>
      ((ocUnary M pa.1 pa.2).map (fun v => v.2.length)).getD 0)
    (Finset.mem_univ (p,a))
  change ((ocUnary M p a).map (fun v => v.2.length)).getD 0 ≤ ocCap M at H
  rw [h] at H
  exact H

/-- Pending oracle output words of length at most the buffer capacity. -/
abbrev OCBuffer (b L : ℕ) := {l : List (Fin b) // l.length ≤ L}

/-- Enumerate the bounded oracle buffer by a finite encoding. -/
local instance ocBufferFintype (b L : ℕ) : Fintype (OCBuffer b L) :=
  Fintype.ofInjective (fun l : OCBuffer b L => fun i : Fin L => l.val[i.val]?) (by
    intro l l' he
    apply Subtype.ext
    apply List.ext_getElem?
    intro i
    by_cases hi : i < L
    · exact congrFun he ⟨i,hi⟩
    · have hl := l.property
      have hl' := l'.property
      rw [getElem?_neg l.val i (by omega), getElem?_neg l'.val i (by omega)])

/-- Discard the first letter of a pending output buffer. -/
def ocTail {b L : ℕ} (l : OCBuffer b L) : OCBuffer b L :=
  ⟨l.val.tail, by
    have h := l.property
    rw [List.length_tail]
    omega⟩

/-- State of the oracle compiler, including pending output and clock position. -/
abbrev OCState {b : ℕ} (M : Transducer b 1) (k : ℕ) :=
  Fin M.size × OCBuffer b (ocCap M) × Fin (k+1)

/-- Enumerate oracle compiler states by a finite interval. -/
def ocEquiv {b : ℕ} (M : Transducer b 1) (k : ℕ) :
    OCState M k ≃ Fin (Fintype.card (OCState M k)) :=
  Fintype.equivFin _

/-- Initial oracle compiler state with an empty buffer. -/
def ocStart {b : ℕ} (M : Transducer b 1) (k : ℕ) : OCState M k :=
  (M.start, ⟨[], Nat.zero_le _⟩, 0)

/-- Distinguished zero symbol used in the oracle construction. -/
def ocZero {b : ℕ} (hb : 0 < b) : Fin b := ⟨0,hb⟩

/-- Advance the clock and compute any output required at its current position. -/
def ocTick {b : ℕ} (hb : 0 < b) (k : ℕ) (r : Fin (k + 1)) :
    Fin (k+1) × List (Fin b) :=
  if h : r.val < k then (⟨r.val+1, by omega⟩, [])
  else (0, [ocZero hb])

private theorem oc_tick_account {b : ℕ} (hb : 0 < b) (k : ℕ)
    (r : Fin (k + 1)) (p : ℕ) (v : List (Fin b))
    (h : p = (k + 1) * v.length + r.val) :
    p+1 = (k+1)*(v++(ocTick hb k r).2).length+(ocTick hb k r).1.val := by
  by_cases hr : r.val < k
  · rw [ocTick, dite_eq_left hr]
    change p+1 = (k+1)*(v++[]).length+(r.val+1)
    rw [List.append_nil]
    omega
  · rw [ocTick, dite_eq_right hr]
    change p+1 = (k+1)*(v++[ocZero hb]).length+0
    rw [List.length_append, List.length_singleton, Nat.mul_add, Nat.mul_one]
    have hl := r.isLt
    omega

/-- Choose the input tape from whether oracle output is pending. -/
def ocRead {b : ℕ} {M : Transducer b 1} {k : ℕ} (s : OCState M k) : Fin 2 :=
  if s.2.1.val = [] then 1 else 0

/-- Store the next oracle state and its emitted word in the compiler state. -/
def ocFilled {b : ℕ} {M : Transducer b 1} {k : ℕ} (s : OCState M k)
    (r : Fin M.size × List (Fin b)) (h : r.2.length ≤ ocCap M) : OCState M k :=
  (r.1, ⟨r.2,h⟩, s.2.2)

/-- Read an oracle letter and fill the buffer when that transition is defined. -/
def ocFill {b : ℕ} (M : Transducer b 1) {k : ℕ}
    (s : OCState M k) (a : Fin b) : Option (OCState M k × List (Fin b)) :=
  (ocUnary M s.1 a).bind fun r =>
    if h : r.2.length ≤ ocCap M then some (ocFilled s r h, [])
    else none

private theorem oc_fill_some {b : ℕ} (M : Transducer b 1) {k : ℕ}
    (s : OCState M k) (a : Fin b) (r : Fin M.size × List (Fin b))
    (h : ocUnary M s.1 a = some r) :
    ocFill M s a = some (ocFilled s r (oc_emission_bound M s.1 a r h), []) := by
  simp only [ocFill, h, Option.bind_some, dite_eq_left (oc_emission_bound M s.1 a r h)]

/-- Update the compiler state after consuming one buffered letter. -/
def ocConsumed {b : ℕ} (hb : 0 < b) {M : Transducer b 1}
    {k : ℕ} (s : OCState M k) : OCState M k :=
  (s.1, ocTail s.2.1, (ocTick hb k s.2.2).1)

/-- Assemble the input-read and buffered-output transitions of the oracle compiler. -/
def ocTable {b : ℕ} (hb : 0 < b) (M : Transducer b 1)
    {k : ℕ} (s : OCState M k) (a : Fin b) :
    Option (OCState M k × List (Fin b)) :=
  if s.2.1.val = [] then ocFill M s a
  else if s.2.1.val.head? = some a then
    some (ocConsumed hb s, (ocTick hb k s.2.2).2)
  else none

/-- A single finite two-tape transducer. It reads exactly the oracle
when its buffer is empty, and exactly the primary otherwise. The
latter transition is undefined on a mismatch. -/
def oracleMatchMachine {b : ℕ} (hb : 0 < b) (M : Transducer b 1) (k : ℕ) :
    Transducer b 2 where
  size := Fintype.card (OCState M k)
  start := ocEquiv M k (ocStart M k)
  mask := fun p => {ocRead ((ocEquiv M k).symm p)}
  step := fun p a =>
    (ocTable hb M ((ocEquiv M k).symm p)
      (a ⟨ocRead ((ocEquiv M k).symm p), Finset.mem_singleton_self _⟩)).map
        (fun r => (ocEquiv M k r.1,r.2))
  mask_nonempty := fun p _ _ =>
    ⟨ocRead ((ocEquiv M k).symm p), Finset.mem_singleton_self _⟩

private def ocPos (p o : ℕ) : Fin 2 → ℕ := fun i => if i = 0 then p else o

private def ocPack {b : ℕ} (hb : 0 < b) (M : Transducer b 1) (k : ℕ)
    (s : OCState M k) (p o : ℕ) (v : List (Fin b)) :
    Config (oracleMatchMachine hb M k) :=
  ⟨ocEquiv M k s, ocPos p o, v⟩

private theorem oc_init_eq {b : ℕ} (hb : 0 < b) (M : Transducer b 1) (k : ℕ) :
    (oracleMatchMachine hb M k).init = ocPack hb M k (ocStart M k) 0 0 [] := by
  have hp : ocPos 0 0 = (fun _ => 0) := by
    funext i
    simp [ocPos]
  unfold ocPack
  rw [hp]
  rfl

private theorem oc_pos_update {b : ℕ} {M : Transducer b 1} {k : ℕ}
    (s : OCState M k) (p o : ℕ) :
    (fun j : Fin 2 => if j ∈ ({ocRead s} : Finset (Fin 2))
      then ocPos p o j+1 else ocPos p o j) =
      ocPos (if ocRead s = 0 then p+1 else p) (if ocRead s = 1 then o+1 else o) := by
  funext j
  by_cases he : s.2.1.val = [] <;>
    fin_cases j <;> simp [ocRead, ocPos, he]

/-- The finite encoding has no effect on the abstract comparison
transition or on the selected cursor increment. -/
private theorem oc_next_formula {b : ℕ} (hb : 0 < b) (M : Transducer b 1) (k : ℕ)
    (y x : ℕ → Fin b) (s : OCState M k) (p o : ℕ) (v : List (Fin b)) :
    (oracleMatchMachine hb M k).next (input2 y x) (ocPack hb M k s p o v) =
      (ocTable hb M s (input2 y x (ocRead s) (ocPos p o (ocRead s)))).map
        (fun r => ocPack hb M k r.1
          (if ocRead s = 0 then p+1 else p)
          (if ocRead s = 1 then o+1 else o) (v++r.2)) := by
  simp only [Transducer.next, ocPack, oracleMatchMachine, Equiv.symm_apply_apply,
    Option.map_map, Function.comp_def]
  rw [oc_pos_update s p o]

private theorem oc_next_empty {b : ℕ} (hb : 0 < b) (M : Transducer b 1) (k : ℕ)
    (y x : ℕ → Fin b) (s : OCState M k) (p o : ℕ) (v : List (Fin b))
    (he : s.2.1.val = []) :
    (oracleMatchMachine hb M k).next (input2 y x) (ocPack hb M k s p o v) =
      (ocFill M s (x o)).map (fun r => ocPack hb M k r.1 p (o+1) (v++r.2)) := by
  rw [oc_next_formula]
  simp only [ocRead, ite_eq_left he]
  change (ocTable hb M s (x o)).map
    (fun r => ocPack hb M k r.1 p (o+1) (v++r.2)) = _
  rw [ocTable, ite_eq_left he]

private theorem oc_next_cons {b : ℕ} (hb : 0 < b) (M : Transducer b 1) (k : ℕ)
    (y x : ℕ → Fin b) (s : OCState M k) (p o : ℕ) (v : List (Fin b))
    (a : Fin b) (l : List (Fin b)) (he : s.2.1.val = a :: l) :
    (oracleMatchMachine hb M k).next (input2 y x) (ocPack hb M k s p o v) =
      if y p = a then some (ocPack hb M k (ocConsumed hb s) (p+1) o
        (v++(ocTick hb k s.2.2).2)) else none := by
  have hne : s.2.1.val ≠ [] := by rw [he]; simp
  rw [oc_next_formula]
  simp only [ocRead, ite_eq_right hne]
  change (ocTable hb M s (y p)).map
    (fun r => ocPack hb M k r.1 (p+1) o (v++r.2)) = _
  rw [ocTable, ite_eq_right hne, he]
  by_cases h : y p = a
  · rw [ite_eq_left (by simp [h]), ite_eq_left h]
    rfl
  · rw [ite_eq_right (by simp [Ne.symm h]), ite_eq_right h]
    rfl

/-- Any enabled unary transition reads its single tape. It is therefore
the transition of the flattened one-letter table, with one input
cursor increment and an appended emission. -/
private theorem oc_unary_next {b : ℕ} (M : Transducer b 1) (x : ℕ → Fin b)
    (d : Config M) :
    M.next (input1 x) d =
      (ocUnary M d.state (x (d.pos 0))).map
        (fun r => (⟨r.1, fun _ => d.pos 0+1, d.out++r.2⟩ : Config M)) := by
  have he : (fun i : ↥(M.mask d.state) => input1 x i.val (d.pos i.val)) =
      (fun _ : ↥(M.mask d.state) => x (d.pos 0)) := by
    funext i
    exact congrArg (fun j : Fin 1 => x (d.pos j)) (Subsingleton.elim i.val 0)
  unfold Transducer.next
  rw [he]
  change (ocUnary M d.state (x (d.pos 0))).map _ = _
  cases ht : ocUnary M d.state (x (d.pos 0)) with
  | none => rfl
  | some r =>
    have hs : (M.step d.state (fun _ => x (d.pos 0))).isSome := by
      change (ocUnary M d.state (x (d.pos 0))).isSome
      rw [ht]
      rfl
    obtain ⟨i,hi⟩ := M.mask_nonempty d.state _ hs
    have hz : (0 : Fin 1) ∈ M.mask d.state :=
      (Subsingleton.elim i (0 : Fin 1)) ▸ hi
    have hp : (fun j : Fin 1 => if j ∈ M.mask d.state then d.pos j+1 else d.pos j) =
        (fun _ => d.pos 0+1) := by
      funext j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      rw [ite_eq_left hz]
    rw [hp]

private theorem oc_prefix_succ {b : ℕ} (y : ℕ → Fin b) (p : ℕ) :
    prefixList y (p+1) = prefixList y p ++ [y p] := by
  rw [prefix_add]
  simp [prefixList]

private theorem oc_prefix_get {b : ℕ} (y : ℕ → Fin b) (p i : ℕ) (hi : i < p)
    (l : List (Fin b)) :
    (prefixList y p ++ l)[i]? = some (y i) := by
  rw [List.getElem?_append_left (by rw [prefix_length]; exact hi)]
  simp only [prefixList, List.getElem?_ofFn, dite_eq_left hi]

private theorem oc_config_some {b l : ℕ} (M : Transducer b l)
    (x : Fin l → ℕ → Fin b) (t : ℕ) (h : (M.config x t).isSome) :
    ∃ d, M.config x t = some d := by
  cases he : M.config x t with
  | none => simp [he] at h
  | some d => exact ⟨d,rfl⟩

/-- A later successful unary configuration extends the output of every
earlier successful configuration on the same oracle. -/
private theorem oc_unary_prefix {b : ℕ} (M : Transducer b 1) (x : ℕ → Fin b)
    (u v : ℕ) (huv : u ≤ v) (c d : Config M)
    (hc : M.config (input1 x) u = some c)
    (hd : M.config (input1 x) v = some d) : ∃ l, d.out = c.out ++ l := by
  induction v generalizing d with
  | zero =>
    have hu : u = 0 := by omega
    subst u
    have hcd := Option.some.inj (hc.symm.trans hd)
    subst d
    exact ⟨[], by simp⟩
  | succ v ih =>
    by_cases heq : u = v+1
    · rw [heq] at hc
      have hcd := Option.some.inj (hc.symm.trans hd)
      subst d
      exact ⟨[], by simp⟩
    · cases he : M.config (input1 x) v with
      | none => simp [Transducer.config,he] at hd
      | some e =>
        have hn : M.next (input1 x) e = some d := by
          simpa only [Transducer.config,he,Option.bind_some] using hd
        rw [oc_unary_next] at hn
        cases ht : ocUnary M e.state (x (e.pos 0)) with
        | none => simp [ht] at hn
        | some r =>
          rw [ht] at hn
          have hconf : (⟨r.1,fun _ => e.pos 0+1,e.out++r.2⟩ : Config M) = d :=
            Option.some.inj hn
          have hout : d.out = e.out++r.2 :=
            (congrArg Config.out hconf).symm
          obtain ⟨l,hl⟩ := ih (by omega) e he
          exact ⟨l++r.2, by rw [hout,hl,List.append_assoc]⟩

/-- A successful comparison configuration records the exact oracle
simulation at the oracle cursor. Its emitted word is the consumed
primary prefix followed by the pending buffer. The counter measures
the unfinished block and p+o is the number of transitions. -/
private def ocGood {b : ℕ} (hb : 0 < b) (M : Transducer b 1) (k : ℕ)
    (y x : ℕ → Fin b) (t : ℕ) (c : Config (oracleMatchMachine hb M k)) : Prop :=
  ∃ (s : OCState M k) (p o : ℕ) (v : List (Fin b)) (d : Config M),
    c = ocPack hb M k s p o v ∧ M.config (input1 x) o = some d ∧
    d.state = s.1 ∧ d.pos 0 = o ∧ d.out = prefixList y p ++ s.2.1.val ∧
    p = (k+1)*v.length+s.2.2.val ∧ p+o = t

private theorem oc_good_init {b : ℕ} (hb : 0 < b) (M : Transducer b 1) (k : ℕ)
    (y x : ℕ → Fin b) :
    ocGood hb M k y x 0 (oracleMatchMachine hb M k).init := by
  refine ⟨ocStart M k,0,0,[],M.init,oc_init_eq hb M k,rfl,rfl,rfl,?_,?_,rfl⟩
  · change [] = prefixList y 0 ++ []
    rw [prefix_zero]
    rfl
  · change 0 = (k+1)*0+0
    omega

private theorem oc_good_step {b : ℕ} (hb : 0 < b) (M : Transducer b 1) (k : ℕ)
    (y x : ℕ → Fin b) (t : ℕ) (c c' : Config (oracleMatchMachine hb M k))
    (hg : ocGood hb M k y x t c)
    (hn : (oracleMatchMachine hb M k).next (input2 y x) c = some c') :
    ocGood hb M k y x (t+1) c' := by
  obtain ⟨s,p,o,v,d,rfl,hd,hs,hdo,hout,hcount,htime⟩ := hg
  cases hbuf : s.2.1.val with
  | nil =>
    rw [oc_next_empty hb M k y x s p o v hbuf] at hn
    cases ht : ocUnary M s.1 (x o) with
    | none => simp [ocFill,ht] at hn
    | some r =>
      rw [oc_fill_some M s (x o) r ht] at hn
      simp only [Option.map_some,List.append_nil] at hn
      have hcfg := Option.some.inj hn
      subst c'
      have he : M.config (input1 x) (o+1) =
          some (⟨r.1,fun _ => o+1,d.out++r.2⟩ : Config M) := by
        rw [Transducer.config,hd,Option.bind_some,oc_unary_next,hs,hdo,ht]
        rfl
      refine ⟨ocFilled s r (oc_emission_bound M s.1 (x o) r ht),
        p,o+1,v,⟨r.1,fun _ => o+1,d.out++r.2⟩,rfl,he,rfl,rfl,?_,hcount,by omega⟩
      change d.out++r.2 = prefixList y p ++ r.2
      rw [hout,hbuf,List.append_nil]
  | cons a l =>
    rw [oc_next_cons hb M k y x s p o v a l hbuf] at hn
    by_cases ha : y p = a
    · rw [ite_eq_left ha] at hn
      have he := Option.some.inj hn
      subst c'
      refine ⟨ocConsumed hb s,p+1,o,v++(ocTick hb k s.2.2).2,d,rfl,
        hd,hs,hdo,?_,oc_tick_account hb k s.2.2 p v hcount,by omega⟩
      change d.out = prefixList y (p+1) ++ s.2.1.val.tail
      rw [hout,hbuf,List.tail_cons,oc_prefix_succ,ha,List.append_assoc]
      rfl
    · rw [ite_eq_right ha] at hn
      cases hn

private theorem oc_good_config {b : ℕ} (hb : 0 < b) (M : Transducer b 1) (k : ℕ)
    (y x : ℕ → Fin b) (t : ℕ) (c : Config (oracleMatchMachine hb M k))
    (hc : (oracleMatchMachine hb M k).config (input2 y x) t = some c) :
    ocGood hb M k y x t c := by
  induction t generalizing c with
  | zero =>
    change some (oracleMatchMachine hb M k).init = some c at hc
    have he := Option.some.inj hc
    subst c
    exact oc_good_init hb M k y x
  | succ t ih =>
    cases hd : (oracleMatchMachine hb M k).config (input2 y x) t with
    | none => simp [Transducer.config,hd] at hc
    | some d =>
      have hn : (oracleMatchMachine hb M k).next (input2 y x) d = some c := by
        simpa only [Transducer.config,hd,Option.bind_some] using hc
      exact oc_good_step hb M k y x t d c (ih d hd) hn

/-- When the primary is the computed output, an empty buffer can
always be refilled, and a nonempty buffer has the correct next letter. -/
private theorem oc_match_next {b : ℕ} (hb : 0 < b) (M : Transducer b 1) (k : ℕ)
    (y x : ℕ → Fin b) (hM : M.Computes (input1 x) y)
    (t : ℕ) (c : Config (oracleMatchMachine hb M k)) (hg : ocGood hb M k y x t c) :
    ∃ c', (oracleMatchMachine hb M k).next (input2 y x) c = some c' := by
  obtain ⟨s,p,o,v,d,rfl,hd,hs,hdo,hout,_,_⟩ := hg
  cases hbuf : s.2.1.val with
  | nil =>
    obtain ⟨e,he⟩ := oc_config_some M (input1 x) (o+1) (hM.1.1 (o+1))
    have hn : M.next (input1 x) d = some e := by
      simpa only [Transducer.config,hd,Option.bind_some] using he
    rw [oc_unary_next,hs,hdo] at hn
    cases ht : ocUnary M s.1 (x o) with
    | none => simp [ht] at hn
    | some r =>
      refine ⟨ocPack hb M k (ocFilled s r (oc_emission_bound M s.1 (x o) r ht))
        p (o+1) v,?_⟩
      rw [oc_next_empty hb M k y x s p o v hbuf,oc_fill_some M s (x o) r ht]
      simp only [Option.map_some,List.append_nil]
  | cons a l =>
    have hp : p < d.out.length := by
      rw [hout,hbuf,List.length_append,prefix_length,List.length_cons]
      omega
    have ha : d.out[p]? = some a := by
      rw [hout,hbuf,List.getElem?_append_right (by rw [prefix_length])]
      rw [prefix_length,Nat.sub_self]
      rfl
    have hy : d.out[p]? = some (y p) := by
      rw [hM.2 o d hd]
      simp only [prefixList,List.getElem?_ofFn,dite_eq_left hp]
    have he := Option.some.inj (hy.symm.trans ha)
    refine ⟨ocPack hb M k (ocConsumed hb s) (p+1) o (v++(ocTick hb k s.2.2).2),?_⟩
    rw [oc_next_cons hb M k y x s p o v a l hbuf,ite_eq_left he]

private theorem oc_match_defined {b : ℕ} (hb : 0 < b) (M : Transducer b 1) (k : ℕ)
    (y x : ℕ → Fin b) (hM : M.Computes (input1 x) y) (t : ℕ) :
    ((oracleMatchMachine hb M k).config (input2 y x) t).isSome := by
  induction t with
  | zero => rfl
  | succ t ih =>
    obtain ⟨c,hc⟩ := oc_config_some (oracleMatchMachine hb M k) (input2 y x) t ih
    obtain ⟨c',hc'⟩ := oc_match_next hb M k y x hM t c
      (oc_good_config hb M k y x t c hc)
    rw [Transducer.config,hc,Option.bind_some,hc']
    rfl

/-- If the oracle cursor stayed below N, the consumed primary could
not exceed the unary output at time N. The sum of the cursors is
the transition count, ruling out that possibility. -/
private theorem oc_oracle_unbounded {b : ℕ} (hb : 0 < b) (M : Transducer b 1) (k : ℕ)
    (y x : ℕ → Fin b) (hM : M.Computes (input1 x) y) (N : ℕ) :
    ∃ t c, (oracleMatchMachine hb M k).config (input2 y x) t = some c ∧ N ≤ c.pos 1 := by
  obtain ⟨e,he⟩ := oc_config_some M (input1 x) N (hM.1.1 N)
  let t := N+e.out.length
  obtain ⟨c,hc⟩ := oc_config_some (oracleMatchMachine hb M k) (input2 y x) t
    (oc_match_defined hb M k y x hM t)
  obtain ⟨s,p,o,v,d,rfl,hd,_,_,hout,_,htime⟩ := oc_good_config hb M k y x t c hc
  refine ⟨t,ocPack hb M k s p o v,hc,?_⟩
  change N ≤ o
  by_contra hn
  obtain ⟨l,hl⟩ := oc_unary_prefix M x o N (by omega) d e hd he
  have hlen := congrArg List.length hl
  rw [hout] at hlen
  simp only [List.length_append,prefix_length] at hlen
  change p+o = N+e.out.length at htime
  omega

/-- The unary output is unbounded, and at most ocCap letters can
be pending. Once the oracle reaches a sufficiently productive
unary step, arbitrarily much primary input has been consumed. -/
private theorem oc_primary_unbounded {b : ℕ} (hb : 0 < b) (M : Transducer b 1) (k : ℕ)
    (y x : ℕ → Fin b) (hM : M.Computes (input1 x) y) (N : ℕ) :
    ∃ t c, (oracleMatchMachine hb M k).config (input2 y x) t = some c ∧ N ≤ c.pos 0 := by
  obtain ⟨u,e,he,hprod⟩ := hM.1.2.2 (N+ocCap M)
  obtain ⟨t,c,hc,ho⟩ := oc_oracle_unbounded hb M k y x hM u
  obtain ⟨s,p,o,v,d,rfl,hd,_,_,hout,_,_⟩ := oc_good_config hb M k y x t c hc
  change u ≤ o at ho
  obtain ⟨l,hl⟩ := oc_unary_prefix M x u o ho e d he hd
  have hlen := congrArg List.length hl
  rw [hout] at hlen
  simp only [List.length_append,prefix_length] at hlen
  have hcap := s.2.1.property
  refine ⟨t,ocPack hb M k s p o v,hc,?_⟩
  change N ≤ p
  omega

private theorem oc_output_unbounded {b : ℕ} (hb : 0 < b) (M : Transducer b 1) (k : ℕ)
    (y x : ℕ → Fin b) (hM : M.Computes (input1 x) y) (N : ℕ) :
    ∃ t c, (oracleMatchMachine hb M k).config (input2 y x) t = some c ∧
      N ≤ c.out.length := by
  obtain ⟨t,c,hc,hp⟩ := oc_primary_unbounded hb M k y x hM ((k+1)*N)
  obtain ⟨s,p,o,v,_d,rfl,_,_,_,_,hcount,_⟩ := oc_good_config hb M k y x t c hc
  change (k+1)*N ≤ p at hp
  refine ⟨t,ocPack hb M k s p o v,hc,?_⟩
  change N ≤ v.length
  by_contra hn
  have hm : (k+1)*(v.length+1) ≤ (k+1)*N :=
    Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_succ] at hm
  have hr := s.2.2.isLt
  omega

/-- The matching pair is accepted: all transitions exist and both
input cursors and the compressed output are unbounded. -/
theorem oracleMatchMachine_accepts {b : ℕ} (hb : 0 < b) (M : Transducer b 1) (k : ℕ)
    (y x : ℕ → Fin b) (hM : M.Computes (input1 x) y) :
    (oracleMatchMachine hb M k).Accepts (input2 y x) := by
  refine ⟨oc_match_defined hb M k y x hM,?_,oc_output_unbounded hb M k y x hM⟩
  intro i N
  fin_cases i
  · exact oc_primary_unbounded hb M k y x hM N
  · exact oc_oracle_unbounded hb M k y x hM N

/-- For each fixed oracle there is at most one accepted primary.
Every consumed primary prefix is part of the oracle simulation,
and the simulation prefixes from two finite times agree on their
common length. The compressed output is not needed for injectivity
on this restricted domain. -/
private theorem oc_accepted_primary_unique {b : ℕ} (hb : 0 < b) (M : Transducer b 1)
    (k : ℕ) (y y' x : ℕ → Fin b)
    (h : (oracleMatchMachine hb M k).Accepts (input2 y x))
    (h' : (oracleMatchMachine hb M k).Accepts (input2 y' x)) : y = y' := by
  funext i
  obtain ⟨t,c,hc,hi⟩ := h.2.1 0 (i+1)
  obtain ⟨t',c',hc',hi'⟩ := h'.2.1 0 (i+1)
  obtain ⟨s,p,o,v,d,rfl,hd,_,_,hout,_,_⟩ := oc_good_config hb M k y x t c hc
  obtain ⟨s',p',o',v',d',rfl,hd',_,_,hout',_,_⟩ := oc_good_config hb M k y' x t' c' hc'
  change i+1 ≤ p at hi
  change i+1 ≤ p' at hi'
  have hy : d.out[i]? = some (y i) := by
    rw [hout]
    exact oc_prefix_get y p i (by omega) s.2.1.val
  have hy' : d'.out[i]? = some (y' i) := by
    rw [hout']
    exact oc_prefix_get y' p' i (by omega) s'.2.1.val
  have hlen : i < d.out.length := by
    rw [hout,List.length_append,prefix_length]
    omega
  have hlen' : i < d'.out.length := by
    rw [hout',List.length_append,prefix_length]
    omega
  rcases le_total o o' with hle | hle
  · obtain ⟨l,hl⟩ := oc_unary_prefix M x o o' hle d d' hd hd'
    have he : d'.out[i]? = d.out[i]? := by rw [hl,List.getElem?_append_left hlen]
    exact Option.some.inj (hy.symm.trans (he.symm.trans hy'))
  · obtain ⟨l,hl⟩ := oc_unary_prefix M x o' o hle d' d hd' hd
    have he : d.out[i]? = d'.out[i]? := by rw [hl,List.getElem?_append_left hlen']
    exact Option.some.inj (hy.symm.trans (he.trans hy'))

/-- The partial matching machine is a compressor in the committed
accepted-domain sense. -/
theorem oracleMatchMachine_compressor {b : ℕ} (hb : 0 < b) (M : Transducer b 1) (k : ℕ) :
    Compressor (oracleMatchMachine hb M k) := by
  intro y y' x _z h h'
  exact oc_accepted_primary_unique hb M k y y' x h.1 h'.1

private theorem oc_ratioAt_bound {b : ℕ} (hb : 0 < b) (M : Transducer b 1) (k : ℕ)
    (y x : ℕ → Fin b) (t : ℕ) (c : Config (oracleMatchMachine hb M k))
    (hc : (oracleMatchMachine hb M k).config (input2 y x) t = some c) :
    (oracleMatchMachine hb M k).ratioAt c Nat.two_pos ≤ ((k+1 : ℕ) : ℝ≥0∞)⁻¹ := by
  obtain ⟨s,p,o,v,_d,rfl,_,_,_,_,hcount,_⟩ := oc_good_config hb M k y x t c hc
  change (if p=0 then 0 else (v.length : ℝ≥0∞)/(p : ℝ≥0∞)) ≤ _
  by_cases hp : p = 0
  · rw [ite_eq_left hp]
    exact zero_le
  · rw [ite_eq_right hp]
    have hk : k+1 ≠ 0 := by omega
    have hp' : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast hp
    have hk' : ((k+1 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hk
    have hn : v.length*(k+1) ≤ p := by
      rw [Nat.mul_comm v.length (k+1)]
      omega
    have hcast : (v.length : ℝ≥0∞)*((k+1 : ℕ) : ℝ≥0∞) ≤ (p : ℝ≥0∞) := by
      exact_mod_cast hn
    have hdiv : (v.length : ℝ≥0∞) ≤ (p : ℝ≥0∞)/((k+1 : ℕ) : ℝ≥0∞) :=
      (ENNReal.le_div_iff_mul_le (Or.inl hk') (Or.inl (ENNReal.natCast_ne_top (k+1)))).mpr hcast
    apply (ENNReal.div_le_iff hp' (ENNReal.natCast_ne_top p)).mpr
    calc
      (v.length : ℝ≥0∞) ≤ (p : ℝ≥0∞)/((k+1 : ℕ) : ℝ≥0∞) := hdiv
      _ = ((k+1 : ℕ) : ℝ≥0∞)⁻¹ * (p : ℝ≥0∞) := by rw [div_eq_mul_inv,mul_comm]

/-- The ratio is at most the reciprocal block size at every defined
configuration; taking the liminf preserves that bound. -/
theorem oracleMatchMachine_ratio_le {b : ℕ} (hb : 0 < b) (M : Transducer b 1) (k : ℕ)
    (y x : ℕ → Fin b) :
    (oracleMatchMachine hb M k).ratio Nat.two_pos (input2 y x) ≤
      ((k+1 : ℕ) : ℝ≥0∞)⁻¹ := by
  unfold Transducer.ratio
  calc
    _ ≤ liminf (fun _ : ℕ => ((k+1 : ℕ) : ℝ≥0∞)⁻¹) atTop := by
      refine Filter.liminf_le_liminf (Filter.Eventually.of_forall fun t => ?_)
      cases hc : (oracleMatchMachine hb M k).config (input2 y x) t with
      | none => exact zero_le
      | some c => exact oc_ratioAt_bound hb M k y x t c hc
    _ = _ := Filter.liminf_const _

private theorem oc_cond_bound {b : ℕ} (hb : 0 < b) (M : Transducer b 1)
    (x y : ℕ → Fin b) (hM : M.Computes (input1 x) y) (k : ℕ) :
    rhoCond y x ≤ ((k+1 : ℕ) : ℝ≥0∞)⁻¹ := by
  unfold rhoCond
  apply iInf_le_of_le (oracleMatchMachine hb M k)
  apply iInf_le_of_le (oracleMatchMachine_compressor hb M k)
  apply iInf_le_of_le (oracleMatchMachine_accepts hb M k y x hM)
  exact oracleMatchMachine_ratio_le hb M k y x

/-- Proposition 3.2: the output of a transducer is cheap to describe given its input. -/
theorem conditional_zero : conditionalZeroStatement := by
  intro b hb M x y hM
  have hb' : 0 < b := by omega
  by_contra hne
  obtain ⟨n,hn⟩ := ENNReal.exists_inv_nat_lt hne
  have hp : 0 < n := by
    by_contra hh
    have hz : n = 0 := by omega
    subst n
    simp at hn
  have hbound := oc_cond_bound hb' M x y hM (n-1)
  rw [show n-1+1 = n by omega] at hbound
  exact (not_lt_of_ge hbound) hn

end

end Agafonov.Becher
