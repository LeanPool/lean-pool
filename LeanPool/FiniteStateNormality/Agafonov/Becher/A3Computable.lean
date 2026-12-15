/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3TheoremTwo
public import Mathlib.Computability.Primrec.List

/-!
# Primitive recursion for the rational greedy construction

Álvarez, Becher and Carton (2019), Algorithm 5.22 and Theorem 2.
All searches in the specified rational construction are bounded.
The varying finite state sets are represented by natural cursor
triples, and the interpretation is proved against the actual driver.
No measure estimate or positive-mass premise is needed here.
-/

@[expose] public section



namespace Agafonov.Becher.A3

open scoped BigOperators

private theorem pr_pow : Primrec₂ (fun n m : ℕ => n ^ m) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

section Combinators

variable {α β : Type} [Primcodable α] [Primcodable β]

private theorem pr_prefix {n : α → ℕ} {f : α → ℕ → β}
    (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec (fun x => prefixList (f x) (n x)) := by
  refine (Primrec.list_map (Primrec.list_range.comp hn) hf).of_eq ?_
  intro x
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_range, prefixList, List.getElem_ofFn]

private theorem pr_all {l : α → List β} {f : α → β → Bool}
    (hl : Primrec l) (hf : Primrec₂ f) :
    Primrec (fun x => (l x).all (f x)) := by
  have hs : Primrec₂ (fun (x : α) (p : β × Bool) => f x p.1 && p.2) :=
    (Primrec.and.comp (hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂
  refine (Primrec.list_foldr hl (Primrec.const true) hs).of_eq ?_
  intro x
  induction l x with
  | nil => rfl
  | cons b bs ih =>
      change (f x b && bs.foldr (fun c s => f x c && s) true) =
        (f x b && bs.all (f x))
      rw [ih]

private theorem pr_sum {n : α → ℕ} {f : α → ℕ → ℕ}
    (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec (fun x => ∑ i ∈ Finset.range (n x), f x i) := by
  have hs : Primrec₂ (fun (x : α) (p : ℕ × ℕ) => p.2 + f x p.1) :=
    (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
      (hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd))).to₂
  refine (Primrec.nat_rec' hn (Primrec.const 0) hs).of_eq ?_
  intro x
  induction n x with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ]
      change (Nat.rec 0 (fun i v => v + f x i) k) + f x k = _
      rw [ih]

private theorem pr_list_beq {f g : α → List β} [DecidableEq β] (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun x => f x == g x) := by
  refine (Primrec.eq.comp hf hg).decide.of_eq ?_
  intro x
  apply Bool.eq_iff_iff.mpr
  simp

end Combinators

private theorem pr_digit (a : ℕ) (ha : 0 < a) :
    Primrec₂ (digit a ha) := by
  apply Primrec.fin_val_iff.mp
  exact Primrec.nat_mod.comp
    (Primrec.nat_div.comp Primrec.fst (pr_pow.comp (Primrec.const a) Primrec.snd))
    (Primrec.const a)

/-- Algorithm 5.22: the radix word enumeration is primitive recursive at each alphabet. -/
theorem codedWord_primrec (a : ℕ) (ha : 0 < a) :
    Primrec₂ (codedWord a ha) := by
  exact pr_prefix Primrec.fst ((pr_digit a ha).comp₂
    (Primrec.snd.comp₂ Primrec₂.left) Primrec₂.right)

private theorem pr_group (a : ℕ) : Primrec (codeGroupSize a) := by
  have hq : Primrec (fun q : ℕ => q+1) := Primrec.succ
  have hside : Primrec (fun q : ℕ => 2^(q+1)) :=
    pr_pow.comp (Primrec.const 2) hq
  have htarget : Primrec (fun q : ℕ => (q+1)^((q+1)*a)) :=
    pr_pow.comp hq (Primrec.nat_mul.comp hq (Primrec.const a))
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp hq hside) htarget

private def codeAdvance (a : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.2 < codeGroupSize a p.1 then p
  else (p.1+1, p.2-codeGroupSize a p.1)

private theorem pr_codeAdvance (a : ℕ) : Primrec (codeAdvance a) :=
  Primrec.ite (Primrec.nat_lt.comp Primrec.snd ((pr_group a).comp Primrec.fst))
    Primrec.id ((Primrec.succ.comp Primrec.fst).pair
      (Primrec.nat_sub.comp Primrec.snd ((pr_group a).comp Primrec.fst)))

private theorem codeAdvance_iterate (a f q i : ℕ) :
    (codeAdvance a)^[f] (q,i) = locateCode a f q i := by
  induction f generalizing q i with
  | zero => rfl
  | succ f ih =>
      rw [Function.iterate_succ_apply]
      by_cases h : i < codeGroupSize a q
      · have hs : codeAdvance a (q,i) = (q,i) := ite_eq_left h
        have hfix : ∀ n : ℕ, (codeAdvance a)^[n] (q,i) = (q,i) := by
          intro n
          induction n with
          | zero => rfl
          | succ n ihn => rw [Function.iterate_succ_apply, hs]; exact ihn
        rw [hs, hfix f]
        exact (ite_eq_left h).symm
      · have hs : codeAdvance a (q,i) = (q+1,i-codeGroupSize a q) := ite_eq_right h
        rw [hs, ih]
        exact (ite_eq_right h).symm

/-- Algorithm 5.22: the enumeration's bounded group search, including its fuel,
is primitive recursive. -/
theorem locateCode_primrec (a : ℕ) :
    Primrec₂ (fun f (p : ℕ × ℕ) => locateCode a f p.1 p.2) := by
  apply Primrec₂.mk
  refine (Primrec.nat_iterate Primrec.fst Primrec.snd
    ((pr_codeAdvance a).comp Primrec.snd).to₂).of_eq ?_
  intro p
  exact codeAdvance_iterate a p.1 p.2.1 p.2.2

private def enumCode (a i : ℕ) : ℕ × ℕ := locateCode a (i+1) 0 i

private theorem pr_enumCode (a : ℕ) : Primrec (enumCode a) :=
  (locateCode_primrec a).comp Primrec.succ ((Primrec.const 0).pair Primrec.id)

/-! The numerical interpretation of a decoded driver. The first
pair in CodeData is (group, code); the second is (left, right)
radix code. Every state transition is computed by the original digit
formulas, with no encoding of a function-valued table. -/

private abbrev CodeData := (ℕ × ℕ) × (ℕ × ℕ)
private abbrev NatCursor := ℕ × ℕ × ℕ

private def tableRadix (a q : ℕ) : ℕ := (q+1)^((q+1)*a)

private theorem pr_tableRadix (a : ℕ) : Primrec (tableRadix a) :=
  pr_pow.comp Primrec.succ (Primrec.nat_mul.comp Primrec.succ (Primrec.const a))

private def codeStart (a : ℕ) (p : CodeData) : NatCursor :=
  ((p.1.2 / (2^(p.1.1+1) * tableRadix a p.1.1)) % (p.1.1+1),0,0)

private theorem pr_codeStart (a : ℕ) : Primrec (codeStart a) := by
  have hq : Primrec (fun p : CodeData => p.1.1+1) :=
    Primrec.succ.comp (Primrec.fst.comp Primrec.fst)
  have hb : Primrec (fun p : CodeData => 2^(p.1.1+1)) :=
    pr_pow.comp (Primrec.const 2) hq
  have ht : Primrec (fun p : CodeData => tableRadix a p.1.1) :=
    (pr_tableRadix a).comp (Primrec.fst.comp Primrec.fst)
  have hc : Primrec (fun p : CodeData => p.1.2 / (2^(p.1.1+1)*tableRadix a p.1.1)) :=
    Primrec.nat_div.comp (Primrec.snd.comp Primrec.fst) (Primrec.nat_mul.comp hb ht)
  exact (Primrec.nat_mod.comp hc hq).pair (Primrec.const (0,0))

private def codeReadsLeft (a : ℕ) (p : CodeData) (s : NatCursor) : Prop :=
  (p.1.2 / tableRadix a p.1.1 / 2^(p.1.1-s.1)) % 2 = 0

private instance (a : ℕ) (p : CodeData) (s : NatCursor) :
    Decidable (codeReadsLeft a p s) := by
  unfold codeReadsLeft
  infer_instance

private theorem pr_codeReadsLeft (a : ℕ) : PrimrecRel (codeReadsLeft a) := by
  let D := CodeData × NatCursor
  have hq : Primrec (fun z : D => z.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hc : Primrec (fun z : D => z.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hs : Primrec (fun z : D => z.2.1) := Primrec.fst.comp Primrec.snd
  have ht : Primrec (fun z : D => tableRadix a z.1.1.1) := (pr_tableRadix a).comp hq
  have hp : Primrec (fun z : D => 2^(z.1.1.1-z.2.1)) :=
    pr_pow.comp (Primrec.const 2) (Primrec.nat_sub.comp hq hs)
  exact Primrec.eq.comp
    (Primrec.nat_mod.comp (Primrec.nat_div.comp (Primrec.nat_div.comp hc ht) hp)
      (Primrec.const 2)) (Primrec.const 0)

private def codeLetter (a : ℕ) (ha : 0 < a) (p : CodeData) (s : NatCursor) : Fin a :=
  if codeReadsLeft a p s then digit a ha p.2.1 s.2.1 else digit a ha p.2.2 s.2.2

private theorem pr_codeLetter (a : ℕ) (ha : 0 < a) :
    Primrec₂ (codeLetter a ha) :=
  Primrec.ite (pr_codeReadsLeft a)
    ((pr_digit a ha).comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
    ((pr_digit a ha).comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))

private def codeTarget (a : ℕ) (p : CodeData) (s : NatCursor) (z : Fin a) : ℕ :=
  (p.1.2 / (p.1.1+1)^((p.1.1+1)*a-1-(s.1*a+z.val))) % (p.1.1+1)

private theorem pr_codeTarget (a : ℕ) :
    Primrec (fun t : CodeData × NatCursor × Fin a => codeTarget a t.1 t.2.1 t.2.2) := by
  let D := CodeData × NatCursor × Fin a
  have hq : Primrec (fun t : D => t.1.1.1+1) :=
    Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hc : Primrec (fun t : D => t.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hs : Primrec (fun t : D => t.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hz : Primrec (fun t : D => t.2.2.val) :=
    Primrec.fin_val.comp (Primrec.snd.comp Primrec.snd)
  have hb : Primrec (fun t : D => (t.1.1.1+1)*a-1) :=
    Primrec.nat_sub.comp (Primrec.nat_mul.comp hq (Primrec.const a)) (Primrec.const 1)
  have hi : Primrec (fun t : D => t.2.1.1*a+t.2.2.val) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp hs (Primrec.const a)) hz
  exact Primrec.nat_mod.comp
    (Primrec.nat_div.comp hc (pr_pow.comp hq (Primrec.nat_sub.comp hb hi))) hq

private def codeStep (a : ℕ) (ha : 0 < a) (p : CodeData) (s : NatCursor) : NatCursor :=
  let t := codeTarget a p s (codeLetter a ha p s)
  if codeReadsLeft a p s then (t,s.2.1+1,s.2.2) else (t,s.2.1,s.2.2+1)

private theorem pr_codeStep (a : ℕ) (ha : 0 < a) : Primrec₂ (codeStep a ha) := by
  let D := CodeData × NatCursor
  have ht : Primrec (fun z : D => codeTarget a z.1 z.2 (codeLetter a ha z.1 z.2)) :=
    (pr_codeTarget a).comp (Primrec.fst.pair (Primrec.snd.pair (pr_codeLetter a ha)))
  have hl : Primrec (fun z : D => z.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hr : Primrec (fun z : D => z.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  exact Primrec.ite (pr_codeReadsLeft a)
    (ht.pair ((Primrec.succ.comp hl).pair hr))
    (ht.pair (hl.pair (Primrec.succ.comp hr)))

private def codeRun (a : ℕ) (ha : 0 < a) (p : CodeData) (t : ℕ) : NatCursor :=
  t.rec (codeStart a p) (fun _ s => codeStep a ha p s)

private theorem pr_codeRun (a : ℕ) (ha : 0 < a) : Primrec₂ (codeRun a ha) :=
  Primrec.nat_rec (pr_codeStart a)
    ((pr_codeStep a ha).comp Primrec.fst (Primrec.snd.comp Primrec.snd)).to₂

private def cursorVal {q : ℕ} (s : Cursors (Fin (q + 1))) : NatCursor :=
  (s.state.val,s.left,s.right)

private theorem codeStart_eq (a q c x y : ℕ) :
    codeStart a ((q,c),(x,y)) = cursorVal
      (⟨(decodeDriver a q c).start,0,0⟩ : Cursors (Fin (q+1))) := by
  simp only [codeStart,cursorVal,decodeDriver,digit,pow_zero,Nat.div_one,tableRadix]

private theorem codeStep_eq (a : ℕ) (ha : 0 < a) (q c x y : ℕ)
    (s : Cursors (Fin (q + 1))) :
    codeStep a ha ((q,c),(x,y)) (cursorVal s) =
      cursorVal ((decodeDriver a q c).next (digit a ha x) (digit a ha y) s) := by
  by_cases h : (c / (q+1)^((q+1)*a) / 2^(q-s.state.val)) % 2 = 0
  · have hh : codeReadsLeft a ((q,c),(x,y)) (cursorVal s) := h
    simp only [codeStep,codeLetter,ite_eq_left hh]
    simp only [codeTarget,cursorVal,CompleteDriver.next,decodeDriver,ite_eq_left h,digit]
  · have hh : ¬ codeReadsLeft a ((q,c),(x,y)) (cursorVal s) := h
    simp only [codeStep,codeLetter,ite_eq_right hh]
    simp only [codeTarget,cursorVal,CompleteDriver.next,decodeDriver,ite_eq_right h,digit]

private theorem codeRun_eq (a : ℕ) (ha : 0 < a) (q c x y t : ℕ) :
    codeRun a ha ((q,c),(x,y)) t =
      cursorVal ((decodeDriver a q c).run (digit a ha x) (digit a ha y) t) := by
  induction t with
  | zero => exact codeStart_eq a q c x y
  | succ t ih =>
      change codeStep a ha ((q,c),(x,y)) (codeRun a ha ((q,c),(x,y)) t) =
        cursorVal ((decodeDriver a q c).next (digit a ha x) (digit a ha y)
          ((decodeDriver a q c).run (digit a ha x) (digit a ha y) t))
      rw [ih]
      exact codeStep_eq a ha q c x y _

private theorem codeLetter_eq (a : ℕ) (ha : 0 < a) (q c x y : ℕ)
    (s : Cursors (Fin (q + 1))) :
    codeLetter a ha ((q,c),(x,y)) (cursorVal s) =
      Sum.elim id id ((decodeDriver a q c).readLabel (digit a ha x) (digit a ha y) s) := by
  by_cases h : (c / (q+1)^((q+1)*a) / 2^(q-s.state.val)) % 2 = 0
  · have hh : codeReadsLeft a ((q,c),(x,y)) (cursorVal s) := h
    simp only [codeLetter,ite_eq_left hh]
    simp only [cursorVal,CompleteDriver.readLabel,decodeDriver,ite_eq_left h,Sum.elim_inl,id_eq]
  · have hh : ¬ codeReadsLeft a ((q,c),(x,y)) (cursorVal s) := h
    simp only [codeLetter,ite_eq_right hh]
    simp only [cursorVal,CompleteDriver.readLabel,decodeDriver,ite_eq_right h,Sum.elim_inr,id_eq]

private theorem codeEmission_eq (a : ℕ) (ha : 0 < a) (i x y t : ℕ) :
    codeLetter a ha (enumCode a i,(x,y)) (codeRun a ha (enumCode a i,(x,y)) t) =
      (enumerateDriver a i).2.emission (digit a ha x) (digit a ha y) t := by
  unfold enumerateDriver enumCode
  generalize locateCode a (i+1) 0 i = p
  rcases p with ⟨q,c⟩
  rw [codeRun_eq]
  exact codeLetter_eq a ha q c x y _

private abbrev EnumData := ℕ × (ℕ × ℕ)

/-- Definition 15 and Algorithm 5.22: the exact copying emission is primitive recursive uniformly in
the machine index, both radix stream codes and transition time. -/
theorem enumEmission_primrec (a : ℕ) (ha : 0 < a) : Primrec₂ (fun (p : ℕ × (ℕ × ℕ)) t =>
      (enumerateDriver a p.1).2.emission (digit a ha p.2.1) (digit a ha p.2.2) t) := by
  have hp : Primrec (fun z : EnumData × ℕ => (enumCode a z.1.1,z.1.2)) :=
    ((pr_enumCode a).comp (Primrec.fst.comp Primrec.fst)).pair
      (Primrec.snd.comp Primrec.fst)
  refine ((pr_codeLetter a ha).comp hp ((pr_codeRun a ha).comp hp Primrec.snd)).of_eq ?_
  intro z
  exact codeEmission_eq a ha z.1.1 z.1.2.1 z.1.2.2 z.2

private theorem pr_emissionPrefix (a : ℕ) (ha : 0 < a) :
    Primrec (fun z : EnumData × ℕ =>
      (enumerateDriver a z.1.1).2.emissionPrefix
        (digit a ha z.1.2.1) (digit a ha z.1.2.2) z.2) :=
  pr_prefix Primrec.snd ((enumEmission_primrec a ha).comp₂
    (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)

/-! Bounded occurrence counts and natural inequalities. -/

private theorem pr_blockIndicator (a : ℕ) :
    Primrec (fun z : (List (Fin a) × List (Fin a)) × ℕ =>
      Agafonov.finiteBlockIndicator z.1.1 z.1.2 z.2) := by
  let D := (List (Fin a) × List (Fin a)) × ℕ
  have hu : Primrec (fun z : D => z.1.1) := Primrec.fst.comp Primrec.fst
  have hv : Primrec (fun z : D => z.1.2) := Primrec.snd.comp Primrec.fst
  have hw : Primrec (fun z : D => (z.1.2.drop z.2).take z.1.1.length) :=
    Primrec.list_take.comp (Primrec.list_length.comp hu)
      (Primrec.list_drop.comp Primrec.snd hv)
  exact Primrec.ite (Primrec.eq.comp hw hu) (Primrec.const 1) (Primrec.const 0)

private theorem pr_slidingCount (a : ℕ) :
    Primrec₂ (@Agafonov.finiteSlidingCount a) := by
  let D := List (Fin a) × List (Fin a)
  have hu : Primrec (fun z : D => z.1.length) := Primrec.list_length.comp Primrec.fst
  have hv : Primrec (fun z : D => z.2.length) := Primrec.list_length.comp Primrec.snd
  have hn : Primrec (fun z : D => z.2.length-(z.1.length-1)) :=
    Primrec.nat_sub.comp hv (Primrec.nat_sub.comp hu (Primrec.const 1))
  exact pr_sum hn (pr_blockIndicator a)

private theorem pr_containedCount (a : ℕ) : Primrec₂ (@containedCount a) :=
  Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const []))
    (Primrec.succ.comp (Primrec.list_length.comp Primrec.snd))
    (pr_slidingCount a)

/-- The cleared-denominator inequalities of Definition 15 are
primitive recursive without real comparisons. -/
theorem rationalTest_primrec (a : ℕ) :
    Primrec (fun z : ℕ × ℕ × ℕ × ℕ => rationalTest a z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  let D := ℕ × ℕ × ℕ × ℕ
  have hH : Primrec (fun z : D => z.1) := Primrec.fst
  have hl : Primrec (fun z : D => z.2.1) := Primrec.fst.comp Primrec.snd
  have hr : Primrec (fun z : D => z.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hO : Primrec (fun z : D => z.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hp : Primrec (fun z : D => a^(z.2.2.1+z.2.1)*z.2.2.2) :=
    Primrec.nat_mul.comp
      (pr_pow.comp (Primrec.const a) (Primrec.nat_add.comp hr hl)) hO
  have hL : Primrec (fun z : D => z.1*a^z.2.1) :=
    Primrec.nat_mul.comp hH (pr_pow.comp (Primrec.const a) hl)
  have hR : Primrec (fun z : D => z.1*a^z.2.2.1) :=
    Primrec.nat_mul.comp hH (pr_pow.comp (Primrec.const a) hr)
  exact ((Primrec.nat_lt.comp hp (Primrec.nat_add.comp hL hR)).and
    (Primrec.nat_lt.comp hL (Primrec.nat_add.comp hp hR))).decide

private abbrev GoodData := ℕ × ℕ × ℕ
private abbrev PatternData (a : ℕ) := ℕ × ℕ × ℕ × List (Fin a)

private def patternGood (a : ℕ) (ha : 0 < a) (p : PatternData a) (c : ℕ) : Bool :=
  rationalTest a p.1 p.2.1 p.2.2.1
    (containedCount (codedWord a ha p.2.2.1 c) p.2.2.2)

private theorem pr_patternCount (a : ℕ) (ha : 0 < a) :
    Primrec (fun z : PatternData a × ℕ =>
      containedCount (codedWord a ha z.1.2.2.1 z.2) z.1.2.2.2) := by
  let D := PatternData a × ℕ
  have hr : Primrec (fun z : D => z.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hw : Primrec (fun z : D => z.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hc : Primrec (fun z : D => z.2) := Primrec.snd
  have hu : Primrec (fun z : D => codedWord a ha z.1.2.2.1 z.2) :=
    Primrec₂.comp (codedWord_primrec a ha) hr hc
  exact Primrec₂.comp (pr_containedCount a) hu hw

private def patternArgs (a : ℕ) (ha : 0 < a) (z : PatternData a × ℕ) :
    ℕ × ℕ × ℕ × ℕ :=
  (z.1.1,z.1.2.1,z.1.2.2.1,
    containedCount (codedWord a ha z.1.2.2.1 z.2) z.1.2.2.2)

private theorem pr_patternArgs (a : ℕ) (ha : 0 < a) :
    Primrec (patternArgs a ha) := by
  let D := PatternData a × ℕ
  have hH : Primrec (fun z : D => z.1.1) := Primrec.fst.comp Primrec.fst
  have hl : Primrec (fun z : D => z.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hr : Primrec (fun z : D => z.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hO : Primrec (fun z : D =>
      containedCount (codedWord a ha z.1.2.2.1 z.2) z.1.2.2.2) :=
    pr_patternCount a ha
  change Primrec (fun z : D => (z.1.1,z.1.2.1,z.1.2.2.1,
    containedCount (codedWord a ha z.1.2.2.1 z.2) z.1.2.2.2))
  exact hH.pair (hl.pair (hr.pair hO))

private theorem patternArgs_eq (a : ℕ) (ha : 0 < a) (z : PatternData a × ℕ) :
    (let v := patternArgs a ha z
     rationalTest a v.1 v.2.1 v.2.2.1 v.2.2.2) =
      patternGood a ha z.1 z.2 := rfl

private theorem pr_patternGood (a : ℕ) (ha : 0 < a) :
    Primrec₂ (patternGood a ha) := by
  apply Primrec₂.mk
  exact Primrec.of_eq
    (g := fun z : PatternData a × ℕ => patternGood a ha z.1 z.2)
    (Primrec.comp (rationalTest_primrec a) (pr_patternArgs a ha))
    (patternArgs_eq a ha)

private def patternFamilyGood (a : ℕ) (ha : 0 < a) (p : PatternData a) : Bool :=
  (List.range (a^p.2.2.1)).all (patternGood a ha p)

private theorem pr_patternFamilyGood (a : ℕ) (ha : 0 < a) :
    Primrec (patternFamilyGood a ha) :=
  pr_all (Primrec.list_range.comp (pr_pow.comp (Primrec.const a)
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))) (pr_patternGood a ha)

private abbrev WordData (a : ℕ) := ℕ × ℕ × List (Fin a)

private def wordGood (a : ℕ) (ha : 0 < a) (p : WordData a) : Bool :=
  (List.range p.2.1).all fun j => patternFamilyGood a ha (p.1,p.2.1,j+1,p.2.2)

private theorem pr_wordGood (a : ℕ) (ha : 0 < a) : Primrec (wordGood a ha) := by
  let D := WordData a × ℕ
  have hp : Primrec (fun z : D => (z.1.1,z.1.2.1,z.2+1,z.1.2.2)) :=
    (Primrec.fst.comp Primrec.fst).pair
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
        ((Primrec.succ.comp Primrec.snd).pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
  exact pr_all (Primrec.list_range.comp (Primrec.fst.comp Primrec.snd))
    ((pr_patternFamilyGood a ha).comp hp).to₂

private def driverGood (a : ℕ) (ha : 0 < a) (p : GoodData) (i : ℕ) : Bool :=
  wordGood a ha (a^p.1,p.1/4,
    (enumerateDriver a i).2.emissionPrefix (digit a ha p.2.1) (digit a ha p.2.2) (a^p.1))

private theorem pr_driverGood (a : ℕ) (ha : 0 < a) : Primrec₂ (driverGood a ha) := by
  let D := GoodData × ℕ
  have hs : Primrec (fun z : D => z.1.1) := Primrec.fst.comp Primrec.fst
  have hH : Primrec (fun z : D => a^z.1.1) := pr_pow.comp (Primrec.const a) hs
  have hl : Primrec (fun z : D => z.1.1/4) :=
    Primrec.nat_div.comp hs (Primrec.const 4)
  have hw : Primrec (fun z : D =>
      (enumerateDriver a z.2).2.emissionPrefix
        (digit a ha z.1.2.1) (digit a ha z.1.2.2) (a^z.1.1)) :=
    (pr_emissionPrefix a ha).comp
      ((Primrec.snd.pair (Primrec.snd.comp Primrec.fst)).pair hH)
  exact (pr_wordGood a ha).comp (hH.pair (hl.pair hw))

/-- Definition 15 and Algorithm 5.22: the rational good test on radix streams is primitive
recursive in exponent and both stream codes. This is the domain
used by the cylinder-count algorithm. -/
theorem rationalGood_primrec (a : ℕ) (ha : 0 < a) :
    Primrec (fun p : ℕ × ℕ × ℕ =>
      rationalGood a ha p.1 (digit a ha p.2.1) (digit a ha p.2.2)) :=
  pr_all (Primrec.list_range.comp (pr_pow.comp (Primrec.const a) Primrec.fst))
    (pr_driverGood a ha)

/-- Definition 20 and Algorithm 5.22: all preceding rational cylinders are tested by one
additional bounded loop. -/
theorem allRationalGood_primrec (a : ℕ) (ha : 0 < a) :
    Primrec (fun p : ℕ × ℕ × ℕ =>
      allRationalGood a ha p.1 (digit a ha p.2.1) (digit a ha p.2.2)) := by
  let D := GoodData × ℕ
  have hs : Primrec (fun z : D => 96+z.2+1) :=
    Primrec.succ.comp (Primrec.nat_add.comp (Primrec.const 96) Primrec.snd)
  exact pr_all (Primrec.list_range.comp Primrec.fst)
    ((rationalGood_primrec a ha).comp (hs.pair (Primrec.snd.comp Primrec.fst))).to₂

/-! The exhaustive cylinder counts and the strict-update greedy fold. -/

private abbrev WordPair (a : ℕ) := List (Fin a) × List (Fin a)
private abbrev StageData (a : ℕ) := ℕ × WordPair a

-- The frozen PrefixPair is a definition, not an abbreviation.
-- Use the existing product/list coding for this type synonym locally.
attribute [local implicit_reducible] PrefixPair

/-- Primitive recursive encoding of finite prefix pairs. -/
local instance (a : ℕ) : Primcodable (PrefixPair a) :=
  (inferInstance : Primcodable (List (Fin a) × List (Fin a)))

private theorem pr_child (a : ℕ) :
    Primrec (fun z : StageData a × Fin a => child z.1.1 z.1.2 z.2) := by
  let D := StageData a × Fin a
  have hj : Primrec (fun z : D => z.1.1) := Primrec.fst.comp Primrec.fst
  have hx : Primrec (fun z : D => z.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hy : Primrec (fun z : D => z.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  exact Primrec.ite (Primrec.eq.comp
    (Primrec.nat_mod.comp hj (Primrec.const 2)) (Primrec.const 0))
      ((Primrec.list_concat.comp hx Primrec.snd).pair hy)
      (hx.pair (Primrec.list_concat.comp hy Primrec.snd))

private theorem pr_horizon (a : ℕ) : Primrec (horizon a) :=
  pr_pow.comp (Primrec.const a) (Primrec.nat_add.comp (Primrec.const 96) Primrec.id)

private def cylinderSize (a j : ℕ) : ℕ := a^(horizon a (j+1))

private theorem pr_cylinderSize (a : ℕ) : Primrec (cylinderSize a) :=
  pr_pow.comp (Primrec.const a) ((pr_horizon a).comp Primrec.succ)

private def cylinderOK (a : ℕ) (ha : 0 < a) (p : StageData a) (i k : ℕ) : Bool :=
  (prefixList (digit a ha i) p.2.1.length == p.2.1) &&
  (prefixList (digit a ha k) p.2.2.length == p.2.2) &&
  allRationalGood a ha (p.1+1) (digit a ha i) (digit a ha k)

private theorem pr_cylinderOK (a : ℕ) (ha : 0 < a) :
    Primrec (fun z : StageData a × ℕ × ℕ => cylinderOK a ha z.1 z.2.1 z.2.2) := by
  let D := StageData a × ℕ × ℕ
  have hx : Primrec (fun z : D => z.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hy : Primrec (fun z : D => z.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hi : Primrec (fun z : D => z.2.1) := Primrec.fst.comp Primrec.snd
  have hk : Primrec (fun z : D => z.2.2) := Primrec.snd.comp Primrec.snd
  have hpx : Primrec (fun z : D => prefixList (digit a ha z.2.1) z.1.2.1.length) :=
    pr_prefix (Primrec.list_length.comp hx)
      ((pr_digit a ha).comp₂ (hi.comp₂ Primrec₂.left) Primrec₂.right)
  have hpy : Primrec (fun z : D => prefixList (digit a ha z.2.2) z.1.2.2.length) :=
    pr_prefix (Primrec.list_length.comp hy)
      ((pr_digit a ha).comp₂ (hk.comp₂ Primrec₂.left) Primrec₂.right)
  have hg : Primrec (fun z : D =>
      allRationalGood a ha (z.1.1+1) (digit a ha z.2.1) (digit a ha z.2.2)) :=
    (allRationalGood_primrec a ha).comp
      ((Primrec.succ.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd)
  exact Primrec.and.comp (Primrec.and.comp (pr_list_beq hpx hx) (pr_list_beq hpy hy)) hg

private theorem range_fold_add (f : ℕ → ℕ) (n c : ℕ) :
    (List.range n).foldl (fun acc i => acc+f i) c =
      c + ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ,List.foldl_append,Finset.sum_range_succ,ih]
      simp only [List.foldl_cons,List.foldl_nil,Nat.add_assoc]

private theorem range_fold_count (f : ℕ → Bool) (n c : ℕ) :
    (List.range n).foldl (fun acc i => if f i then acc+1 else acc) c =
      c + ∑ i ∈ Finset.range n, (if f i then 1 else 0) := by
  have he : (fun (acc i : ℕ) => if f i then acc+1 else acc) =
      (fun acc i => acc+(if f i then 1 else 0)) := by
    funext acc i
    cases f i <;> rfl
  rw [he,range_fold_add]

private theorem cylinderCount_sum (a : ℕ) (ha : 0 < a) (p : StageData a) :
    cylinderCount a ha p.1 p.2 =
      ∑ i ∈ Finset.range (cylinderSize a p.1),
        (∑ k ∈ Finset.range (cylinderSize a p.1), (if cylinderOK a ha p i k then 1 else 0)) := by
  change (List.range (cylinderSize a p.1)).foldl (fun count i =>
    (List.range (cylinderSize a p.1)).foldl
      (fun acc k => if cylinderOK a ha p i k then acc+1 else acc) count) 0 = _
  simp_rw [range_fold_count]
  rw [range_fold_add,Nat.zero_add]

/-- Algorithm 5.22: the cylinder count is primitive recursive in the stage and
both finite prefixes. Every finite pair is counted exactly as in
the specified algorithm, even for prefixes not arising in its run. -/
theorem cylinderCount_primrec (a : ℕ) (ha : 0 < a) :
    Primrec (fun p : ℕ × (List (Fin a) × List (Fin a)) => cylinderCount a ha p.1 p.2) := by
  let D := StageData a × ℕ
  have hb : Primrec (fun z : D => cylinderSize a z.1.1) :=
    (pr_cylinderSize a).comp (Primrec.fst.comp Primrec.fst)
  have ht : Primrec₂ (fun (z : D) k =>
      if cylinderOK a ha z.1 z.2 k then (1 : ℕ) else 0) := by
    have hp : Primrec (fun z : D × ℕ => cylinderOK a ha z.1.1 z.1.2 z.2) :=
      (pr_cylinderOK a ha).comp ((Primrec.fst.comp Primrec.fst).pair
        ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))
    apply Primrec₂.mk
    have htest : PrimrecPred (fun z : D × ℕ =>
        cylinderOK a ha z.1.1 z.1.2 z.2 = true) :=
      Primrec.eq.comp hp (Primrec.const true)
    exact Primrec.ite htest (Primrec.const 1) (Primrec.const 0)
  have hinner : Primrec (fun z : D =>
      ∑ k ∈ Finset.range (cylinderSize a z.1.1), (if cylinderOK a ha z.1 z.2 k then 1 else 0)) :=
    pr_sum hb ht
  exact (pr_sum ((pr_cylinderSize a).comp Primrec.fst) hinner.to₂).of_eq
    (fun p => (cylinderCount_sum a ha p).symm)

private def childScore (a : ℕ) (ha : 0 < a) (p : StageData a) (c : Fin a) : ℕ :=
  cylinderCount a ha p.1 (child p.1 p.2 c)

private def childScoreInput (a : ℕ) (z : StageData a × Fin a) : StageData a :=
  (z.1.1,child z.1.1 z.1.2 z.2)

private theorem pr_childScoreInput (a : ℕ) : Primrec (childScoreInput a) := by
  have hj : Primrec (fun z : StageData a × Fin a => z.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hc : Primrec (fun z : StageData a × Fin a =>
      (child z.1.1 z.1.2 z.2 : WordPair a)) := pr_child a
  change Primrec (fun z : StageData a × Fin a =>
    (z.1.1,child z.1.1 z.1.2 z.2))
  exact hj.pair hc

private theorem childScoreInput_eq (a : ℕ) (ha : 0 < a) (z : StageData a × Fin a) :
    cylinderCount a ha (childScoreInput a z).1 (childScoreInput a z).2 =
      childScore a ha z.1 z.2 := rfl

private theorem pr_childScore (a : ℕ) (ha : 0 < a) : Primrec₂ (childScore a ha) := by
  apply Primrec₂.mk
  exact Primrec.of_eq
    (g := fun z : StageData a × Fin a => childScore a ha z.1 z.2)
    (Primrec.comp (cylinderCount_primrec a ha) (pr_childScoreInput a))
    (childScoreInput_eq a ha)

/-- Algorithm 5.22: the strict comparison fold, including its original tie-breaking
and initial score, is primitive recursive. -/
theorem bestLetter_primrec (a : ℕ) (ha : 0 < a) :
    Primrec (fun p : ℕ × (List (Fin a) × List (Fin a)) => bestLetter a ha p.1 p.2) := by
  let zero : Fin a := ⟨0,ha⟩
  let D := StageData a × ((Fin a × ℕ) × Fin a)
  have hscore : Primrec (fun z : D => childScore a ha z.1 z.2.2) :=
    (pr_childScore a ha).comp Primrec.fst (Primrec.snd.comp Primrec.snd)
  have hbest : Primrec (fun z : D => z.2.1) := Primrec.fst.comp Primrec.snd
  have hlt : PrimrecPred (fun z : D => z.2.1.2 < childScore a ha z.1 z.2.2) :=
    Primrec.nat_lt.comp (Primrec.snd.comp hbest) hscore
  have hstep : Primrec₂ (fun (p : StageData a) (v : (Fin a × ℕ) × Fin a) =>
      if v.1.2 < childScore a ha p v.2 then (v.2,childScore a ha p v.2) else v.1) :=
    Primrec.ite hlt ((Primrec.snd.comp Primrec.snd).pair hscore) hbest
  have hinit : Primrec (fun p : StageData a => (zero,childScore a ha p zero)) :=
    (Primrec.const zero).pair ((pr_childScore a ha).comp Primrec.id (Primrec.const zero))
  exact Primrec.fst.comp (Primrec.list_foldl
    (Primrec.const (List.ofFn (fun i : Fin a => i))) hinit hstep)

/-- Algorithm 5.22's entire stage recursion is primitive recursive. -/
theorem prefixes_primrec (a : ℕ) (ha : 0 < a) :
    Primrec (fun j => (prefixes a ha j : List (Fin a) × List (Fin a))) := by
  have hs : Primrec₂ (fun (j : ℕ) (p : WordPair a) => child j p (bestLetter a ha j p)) :=
    (pr_child a).comp (Primrec.id.pair (bestLetter_primrec a ha))
  refine (Primrec.nat_rec₁ (([],[]) : WordPair a) hs).of_eq ?_
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
      change child j (Nat.rec (([],[]) : WordPair a)
        (fun k p => child k p (bestLetter a ha k p)) j)
        (bestLetter a ha j (Nat.rec (([],[]) : WordPair a)
          (fun k p => child k p (bestLetter a ha k p)) j)) =
        child j (prefixes a ha j) (bestLetter a ha j (prefixes a ha j))
      exact congrArg (fun p => child j p (bestLetter a ha j p)) ih

/-- Theorem 2: the specified output digits, not merely some digits of
a pair satisfying the measure estimates, are computable. -/
theorem ComputedDigitsStatement_holds : ComputedDigitsStatement := by
  intro a ha _ha
  let z : Fin a := ⟨0,ha⟩
  have ht : Primrec (fun i : ℕ => 2*i+2) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
      (Primrec.const 2)
  have hp : Primrec (fun i : ℕ => (prefixes a ha (2*i+2) : WordPair a)) :=
    (prefixes_primrec a ha).comp ht
  have hl : Primrec (fun i : ℕ => (prefixes a ha (2*i+2)).1.getD i z) :=
    (Primrec.list_getD z).comp (Primrec.fst.comp hp) Primrec.id
  have hr : Primrec (fun i : ℕ => (prefixes a ha (2*i+2)).2.getD i z) :=
    (Primrec.list_getD z).comp (Primrec.snd.comp hp) Primrec.id
  constructor
  · apply Primrec.to_comp
    refine Primrec.fin_val.comp (hl.of_eq ?_)
    intro i
    have hi : i < (prefixes a ha (2*i+2)).1.length := by
      have he := (prefixes_lengths a ha (2*i+2)).1
      omega
    change (prefixes a ha (2*i+2)).1.getD i z = (prefixes a ha (2*i+2)).1[i]
    exact (List.getElem_eq_getD (h := hi) z).symm
  · apply Primrec.to_comp
    refine Primrec.fin_val.comp (hr.of_eq ?_)
    intro i
    have hi : i < (prefixes a ha (2*i+2)).2.length := by
      have he := (prefixes_lengths a ha (2*i+2)).2
      omega
    change (prefixes a ha (2*i+2)).2.getD i z = (prefixes a ha (2*i+2)).2[i]
    exact (List.getElem_eq_getD (h := hi) z).symm

end Agafonov.Becher.A3
