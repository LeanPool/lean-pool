/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3SerialCompilers
public import LeanPool.FiniteStateNormality.Agafonov.Becher.A2PrefixCodes
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch54RecordInjection
public import Mathlib.Data.Fintype.OfMap
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Serial output alphabet recoding

Álvarez, Becher and Carton, Finite-state independence and normal
sequences, JCSS 103 (2019), Definitions 4–5 and Theorem 1.
A bounded output buffer emits the codewords of complete blocks
without changing the scheduled input reads. On an accepting
infinite run every source output letter is eventually in a
complete block. Consequently there is no end-of-stream marker
or terminal flush to simulate.
-/

@[expose] public section



namespace Agafonov.Becher.A3

open Filter Topology
open scoped ENNReal BigOperators

noncomputable section

/-- Enumerate bounded output words through their finite encodings. -/
local instance (d m : ℕ) : Fintype (ShortOutput d m) :=
  Fintype.ofInjective encodeShortOutput encodeShortOutput_injective

private abbrev RecodeBlock (d m : ℕ) := Fin m → Fin d

private def recodeEmpty {d m : ℕ} (hm : 0 < m) : ShortOutput d m :=
  ⟨[],hm⟩

private def recodeVector {d m : ℕ} (w : List (Fin d)) (h : w.length = m) :
    RecodeBlock d m :=
  fun i => w[i.val]'(by rw [h]; exact i.isLt)

private theorem recode_vector_word {d m : ℕ} (w : List (Fin d))
    (h : w.length = m) : List.ofFn (recodeVector w h) = w := by
  subst m
  exact List.ofFn_getElem

/-- Release a block exactly when the last letter fills the buffer. -/
private def recodeCut {d m : ℕ} (hm : 0 < m)
    (b : ShortOutput d m) (c : Fin d) :
    ShortOutput d m × List (RecodeBlock d m) :=
  if h : (b.val ++ [c]).length = m then
    (recodeEmpty hm,[recodeVector (b.val ++ [c]) h])
  else
    (⟨b.val ++ [c],by
      have hb := b.property
      simp only [List.length_append,List.length_singleton] at h ⊢
      omega⟩,[])

private def recodeFeed {d m : ℕ} (hm : 0 < m) (b : ShortOutput d m) :
    List (Fin d) → ShortOutput d m × List (RecodeBlock d m)
  | [] => (b,[])
  | c::u =>
      let v := recodeCut hm b c
      let z := recodeFeed hm v.1 u
      (z.1,v.2 ++ z.2)

private theorem recode_cut_sound {d m : ℕ} (hm : 0 < m)
    (b : ShortOutput d m) (c : Fin d) :
    (recodeCut hm b c).2.flatMap List.ofFn ++ (recodeCut hm b c).1.val =
      b.val ++ [c] := by
  by_cases h : (b.val ++ [c]).length = m
  · rw [recodeCut,dite_eq_left h]
    change (List.ofFn (recodeVector (b.val ++ [c]) h) ++ []) ++ [] = _
    simp only [List.append_nil,recode_vector_word]
  · rw [recodeCut,dite_eq_right h]
    rfl

private theorem recode_feed_sound {d m : ℕ} (hm : 0 < m)
    (b : ShortOutput d m) (u : List (Fin d)) :
    (recodeFeed hm b u).2.flatMap List.ofFn ++ (recodeFeed hm b u).1.val =
      b.val ++ u := by
  induction u generalizing b with
  | nil =>
      change [] ++ b.val = b.val ++ []
      simp
  | cons c u ih =>
      let v := recodeCut hm b c
      let z := recodeFeed hm v.1 u
      change (v.2 ++ z.2).flatMap List.ofFn ++ z.1.val = b.val ++ c::u
      rw [List.flatMap_append,List.append_assoc]
      have hz : z.2.flatMap List.ofFn ++ z.1.val = v.1.val ++ u := ih v.1
      rw [hz,← List.append_assoc]
      have hv : v.2.flatMap List.ofFn ++ v.1.val = b.val ++ [c] :=
        recode_cut_sound hm b c
      rw [hv,List.append_assoc]
      rfl

private theorem recode_feed_append {d m : ℕ} (hm : 0 < m)
    (b : ShortOutput d m) (u v : List (Fin d)) :
    recodeFeed hm b (u ++ v) =
      ((recodeFeed hm (recodeFeed hm b u).1 v).1,
        (recodeFeed hm b u).2 ++ (recodeFeed hm (recodeFeed hm b u).1 v).2) := by
  induction u generalizing b with
  | nil =>
      change recodeFeed hm b v =
        ((recodeFeed hm b v).1,[] ++ (recodeFeed hm b v).2)
      cases recodeFeed hm b v
      rfl
  | cons c u ih =>
      let p := recodeCut hm b c
      change ((recodeFeed hm p.1 (u ++ v)).1,
        p.2 ++ (recodeFeed hm p.1 (u ++ v)).2) =
        ((recodeFeed hm (recodeFeed hm p.1 u).1 v).1,
          (p.2 ++ (recodeFeed hm p.1 u).2) ++
            (recodeFeed hm (recodeFeed hm p.1 u).1 v).2)
      rw [ih p.1]
      change ((recodeFeed hm (recodeFeed hm p.1 u).1 v).1,
        p.2 ++ ((recodeFeed hm p.1 u).2 ++
          (recodeFeed hm (recodeFeed hm p.1 u).1 v).2)) = _
      rw [List.append_assoc]

private def recodeParts {d m : ℕ} (hm : 0 < m) (u : List (Fin d)) :=
  recodeFeed hm (recodeEmpty hm) u

private theorem recode_parts_sound {d m : ℕ} (hm : 0 < m) (u : List (Fin d)) :
    (recodeParts hm u).2.flatMap List.ofFn ++ (recodeParts hm u).1.val = u :=
  recode_feed_sound hm (recodeEmpty hm) u

private theorem recode_flat_length {I B : Type} (f : I → List B) (l : ℕ)
    (hf : ∀ z, (f z).length = l) (u : List I) :
    (u.flatMap f).length = u.length*l := by
  induction u with
  | nil => simp
  | cons z u ih =>
      rw [List.flatMap_cons,List.length_append,hf,ih,List.length_cons,Nat.succ_mul,
        Nat.add_comm]

private theorem recode_parts_length {d m : ℕ} (hm : 0 < m) (u : List (Fin d)) :
    u.length = (recodeParts hm u).2.length*m + (recodeParts hm u).1.val.length := by
  have h := congrArg List.length (recode_parts_sound hm u)
  rw [List.length_append,recode_flat_length List.ofFn m (fun _ => List.length_ofFn)] at h
  exact h.symm

private theorem recode_blocks_ge {d m N : ℕ} (hm : 0 < m) (u : List (Fin d))
    (h : N * m ≤ u.length) : N ≤ (recodeParts hm u).2.length := by
  have hs := recode_parts_length hm u
  have hr := (recodeParts hm u).1.property
  by_contra hn
  have hlt : (recodeParts hm u).2.length+1 ≤ N := by omega
  have hh := Nat.mul_le_mul_right m hlt
  rw [Nat.succ_mul] at hh
  omega

private theorem recode_blocks_le {d m : ℕ} (hm : 0 < m) (u : List (Fin d)) :
    (recodeParts hm u).2.length ≤ u.length := by
  have h := Nat.mul_le_mul_left (recodeParts hm u).2.length (show 1 ≤ m by omega)
  rw [Nat.mul_one] at h
  have hs := recode_parts_length hm u
  omega

/-! ### Numbered serial control

The row representation is the same finite-control construction
as in the serialization compiler. Its private row lemmas are
specialized here to the output buffer.
-/

private abbrev RecodeRows (a d : ℕ) (Q : Type) :=
  Q → (Fin a → Option (Q × List (Fin d))) ⊕
      (Fin a → Option (Q × List (Fin d)))

private def recodeRowMachine {a d n : ℕ} {Q : Type}
    (e : Q ≃ Fin n) (s : Q) (R : RecodeRows a d Q) :
    SerialTransducer a a d (Fin n) where
  driver :=
    { start := e s
      table := fun p => match R (e.symm p) with
        | .inl f => .inl (fun c => (f c).map (fun z => e z.1))
        | .inr f => .inr (fun c => (f c).map (fun z => e z.1)) }
  emit := fun p c => match R (e.symm p), c with
    | .inl f, .inl u => ((f u).map Prod.snd).getD []
    | .inr f, .inr v => ((f v).map Prod.snd).getD []
    | _, _ => []

private def recodeRowConfig {d n : ℕ} {Q : Type} (e : Q ≃ Fin n)
    (p : Q) (l r : ℕ) (o : List (Fin d)) : WordConfig (Fin n) d :=
  ⟨⟨e p,l,r⟩,o⟩

private theorem recode_row_left {a d n : ℕ} {Q : Type}
    (e : Q ≃ Fin n) (s : Q) (R : RecodeRows a d Q)
    (x y : ℕ → Fin a) (p : Q) (l r : ℕ) (o : List (Fin d))
    (f : Fin a → Option (Q × List (Fin d))) (h : R p = .inl f) :
    (recodeRowMachine e s R).next x y (recodeRowConfig e p l r o) =
      (f (x l)).map (fun z => recodeRowConfig e z.1 (l+1) r (o ++ z.2)) := by
  have ht : (recodeRowMachine e s R).driver.table (e p) =
      Sum.inl (fun c => (f c).map (fun z => e z.1)) := by
    change (match R (e.symm (e p)) with
      | .inl g => Sum.inl (fun c => (g c).map (fun z : Q × List (Fin d) => e z.1))
      | .inr g => Sum.inr (fun c => (g c).map (fun z : Q × List (Fin d) => e z.1))) = _
    rw [Equiv.symm_apply_apply,h]
  have he : (recodeRowMachine e s R).emit (e p) (.inl (x l)) =
      ((f (x l)).map Prod.snd).getD [] := by
    change (match R (e.symm (e p)), (Sum.inl (x l) : Fin a ⊕ Fin a) with
      | .inl g, .inl u => ((g u).map Prod.snd).getD []
      | .inr g, .inr v => ((g v).map Prod.snd).getD []
      | _, _ => []) = _
    rw [Equiv.symm_apply_apply,h]
  unfold recodeRowConfig SerialTransducer.next SerialDriver.next SerialDriver.readLabel
  rw [ht]
  change (((f (x l)).map (fun z => e z.1)).map
      (fun j => (⟨j,l+1,r⟩ : Cursors (Fin n)))).map
    (fun v => (⟨v,o ++ (recodeRowMachine e s R).emit (e p) (.inl (x l))⟩ :
      WordConfig (Fin n) d)) = _
  rw [he]
  cases f (x l) <;> rfl

private theorem recode_row_right {a d n : ℕ} {Q : Type}
    (e : Q ≃ Fin n) (s : Q) (R : RecodeRows a d Q)
    (x y : ℕ → Fin a) (p : Q) (l r : ℕ) (o : List (Fin d))
    (f : Fin a → Option (Q × List (Fin d))) (h : R p = .inr f) :
    (recodeRowMachine e s R).next x y (recodeRowConfig e p l r o) =
      (f (y r)).map (fun z => recodeRowConfig e z.1 l (r+1) (o ++ z.2)) := by
  have ht : (recodeRowMachine e s R).driver.table (e p) =
      Sum.inr (fun c => (f c).map (fun z => e z.1)) := by
    change (match R (e.symm (e p)) with
      | .inl g => Sum.inl (fun c => (g c).map (fun z : Q × List (Fin d) => e z.1))
      | .inr g => Sum.inr (fun c => (g c).map (fun z : Q × List (Fin d) => e z.1))) = _
    rw [Equiv.symm_apply_apply,h]
  have he : (recodeRowMachine e s R).emit (e p) (.inr (y r)) =
      ((f (y r)).map Prod.snd).getD [] := by
    change (match R (e.symm (e p)), (Sum.inr (y r) : Fin a ⊕ Fin a) with
      | .inl g, .inl u => ((g u).map Prod.snd).getD []
      | .inr g, .inr v => ((g v).map Prod.snd).getD []
      | _, _ => []) = _
    rw [Equiv.symm_apply_apply,h]
  unfold recodeRowConfig SerialTransducer.next SerialDriver.next SerialDriver.readLabel
  rw [ht]
  change (((f (y r)).map (fun z => e z.1)).map
      (fun j => (⟨j,l,r+1⟩ : Cursors (Fin n)))).map
    (fun v => (⟨v,o ++ (recodeRowMachine e s R).emit (e p) (.inr (y r))⟩ :
      WordConfig (Fin n) d)) = _
  rw [he]
  cases f (y r) <;> rfl

private abbrev RecodeState (q d m : ℕ) := Fin q × ShortOutput d m

private def recodeEquiv (q d m : ℕ) :
    RecodeState q d m ≃ Fin (Fintype.card (RecodeState q d m)) :=
  Fintype.equivFin _

private def recodeRowResult {a d q m : ℕ} (hm : 0 < m)
    (code : RecodeBlock d m → List (Fin a)) (b : ShortOutput d m)
    (p : Fin q) (w : List (Fin d)) :
    RecodeState q d m × List (Fin a) :=
  let v := recodeFeed hm b w
  ((p,v.1),v.2.flatMap code)

private def recodeRows {a d q m : ℕ} (hm : 0 < m)
    (M : SerialTransducer a a d (Fin q)) (code : RecodeBlock d m → List (Fin a)) :
    RecodeRows a a (RecodeState q d m) :=
  fun z => match M.driver.table z.1 with
    | .inl f => .inl (fun c => (f c).map
        (fun p => recodeRowResult hm code z.2 p (M.emit z.1 (.inl c))))
    | .inr f => .inr (fun c => (f c).map
        (fun p => recodeRowResult hm code z.2 p (M.emit z.1 (.inr c))))

private def recoded {a d q m : ℕ} (hm : 0 < m)
    (M : SerialTransducer a a d (Fin q)) (code : RecodeBlock d m → List (Fin a)) :
    SerialTransducer a a a (Fin (Fintype.card (RecodeState q d m))) :=
  recodeRowMachine (recodeEquiv q d m) (M.driver.start,recodeEmpty hm)
    (recodeRows hm M code)

private def recodePack {a d q m : ℕ} (hm : 0 < m)
    (code : RecodeBlock d m → List (Fin a)) (c : WordConfig (Fin q) d) :
    WordConfig (Fin (Fintype.card (RecodeState q d m))) a :=
  let v := recodeParts hm c.out
  recodeRowConfig (recodeEquiv q d m) (c.cursor.state,v.1)
    c.cursor.left c.cursor.right (v.2.flatMap code)

private theorem recode_pack_append {a d q m : ℕ} (hm : 0 < m)
    (code : RecodeBlock d m → List (Fin a)) (p : Fin q) (l r : ℕ)
    (u v : List (Fin d)) :
    recodePack hm code ⟨⟨p,l,r⟩,u++v⟩ =
      recodeRowConfig (recodeEquiv q d m)
        (p,(recodeFeed hm (recodeParts hm u).1 v).1) l r
        ((recodeParts hm u).2.flatMap code ++
          (recodeFeed hm (recodeParts hm u).1 v).2.flatMap code) := by
  unfold recodePack recodeParts
  rw [recode_feed_append]
  change recodeRowConfig _ _ _ _ (List.flatMap code (_ ++ _)) = _
  rw [List.flatMap_append]

private theorem recode_next {a d q m : ℕ} (hm : 0 < m)
    (M : SerialTransducer a a d (Fin q)) (code : RecodeBlock d m → List (Fin a))
    (x y : ℕ → Fin a) (c : WordConfig (Fin q) d) :
    (recoded hm M code).next x y (recodePack hm code c) =
      (M.next x y c).map (recodePack hm code) := by
  rcases c with ⟨⟨p,l,r⟩,o⟩
  let e := recodeEquiv q d m
  let b := recodeParts hm o
  let R := recodeRows hm M code
  let s : RecodeState q d m := (M.driver.start,recodeEmpty hm)
  change (recodeRowMachine e s R).next x y
    (recodeRowConfig e (p,b.1) l r (b.2.flatMap code)) = _
  cases ht : M.driver.table p with
  | inl f =>
      have hrow : R (p,b.1) = .inl (fun z => (f z).map
          (fun j => recodeRowResult hm code b.1 j (M.emit p (.inl z)))) := by
        change (recodeRows hm M code) (p,b.1) = _
        simp only [recodeRows,ht]
      rw [recode_row_left e s R x y (p,b.1) l r (b.2.flatMap code) _ hrow]
      have hn : M.next x y ⟨⟨p,l,r⟩,o⟩ =
          (f (x l)).map (fun j => ⟨⟨j,l+1,r⟩,o++M.emit p (.inl (x l))⟩) := by
        simp only [SerialTransducer.next,SerialDriver.next,SerialDriver.readLabel,ht]
        change ((f (x l)).map (fun j => (⟨j,l+1,r⟩ : Cursors (Fin q)))).map
          (fun z => (⟨z,o++M.emit p (.inl (x l))⟩ : WordConfig (Fin q) d)) = _
        cases f (x l) <;> rfl
      rw [hn]
      cases f (x l) with
      | none => rfl
      | some j =>
          change some (recodeRowConfig e
            (j,(recodeFeed hm b.1 (M.emit p (.inl (x l)))).1) (l+1) (r)
            (b.2.flatMap code ++
              (recodeFeed hm b.1 (M.emit p (.inl (x l)))).2.flatMap code)) =
            some (recodePack hm code ⟨⟨j,l+1,r⟩,o++M.emit p (.inl (x l))⟩)
          rw [recode_pack_append]
  | inr f =>
      have hrow : R (p,b.1) = .inr (fun z => (f z).map
          (fun j => recodeRowResult hm code b.1 j (M.emit p (.inr z)))) := by
        change (recodeRows hm M code) (p,b.1) = _
        simp only [recodeRows,ht]
      rw [recode_row_right e s R x y (p,b.1) l r (b.2.flatMap code) _ hrow]
      have hn : M.next x y ⟨⟨p,l,r⟩,o⟩ =
          (f (y r)).map (fun j => ⟨⟨j,l,r+1⟩,o++M.emit p (.inr (y r))⟩) := by
        simp only [SerialTransducer.next,SerialDriver.next,SerialDriver.readLabel,ht]
        change ((f (y r)).map (fun j => (⟨j,l,r+1⟩ : Cursors (Fin q)))).map
          (fun z => (⟨z,o++M.emit p (.inr (y r))⟩ : WordConfig (Fin q) d)) = _
        cases f (y r) <;> rfl
      rw [hn]
      cases f (y r) with
      | none => rfl
      | some j =>
          change some (recodeRowConfig e
            (j,(recodeFeed hm b.1 (M.emit p (.inr (y r)))).1) (l) (r+1)
            (b.2.flatMap code ++
              (recodeFeed hm b.1 (M.emit p (.inr (y r)))).2.flatMap code)) =
            some (recodePack hm code ⟨⟨j,l,r+1⟩,o++M.emit p (.inr (y r))⟩)
          rw [recode_pack_append]

private theorem recode_run {a d q m : ℕ} (hm : 0 < m)
    (M : SerialTransducer a a d (Fin q)) (code : RecodeBlock d m → List (Fin a))
    (x y : ℕ → Fin a) (t : ℕ) :
    (recoded hm M code).run x y t = (M.run x y t).map (recodePack hm code) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      change ((recoded hm M code).run x y t).bind ((recoded hm M code).next x y) =
        ((M.run x y t).bind (M.next x y)).map (recodePack hm code)
      rw [ih]
      cases M.run x y t with
      | none => rfl
      | some c => exact recode_next hm M code x y c

private theorem recode_run_some {a d q m : ℕ} (hm : 0 < m)
    (M : SerialTransducer a a d (Fin q)) (code : RecodeBlock d m → List (Fin a))
    (x y : ℕ → Fin a) {t : ℕ}
    {c : WordConfig (Fin (Fintype.card (RecodeState q d m))) a}
    (hc : (recoded hm M code).run x y t = some c) :
    ∃ b, M.run x y t = some b ∧ recodePack hm code b = c := by
  rw [recode_run] at hc
  exact Option.map_eq_some_iff.mp hc

private theorem recode_pack_length {a d q m l : ℕ} (hm : 0 < m)
    (code : RecodeBlock d m → List (Fin a)) (hlen : ∀ b, (code b).length = l)
    (c : WordConfig (Fin q) d) :
    (recodePack hm code c).out.length = (recodeParts hm c.out).2.length*l :=
  recode_flat_length code l hlen _

/-- The same physical run is accepted in either alphabet, since
the output buffer has bounded residual length and the codewords
have a positive common length. -/
private theorem recode_accepts {a d q m l : ℕ} (hm : 0 < m) (hl : 0 < l)
    (M : SerialTransducer a a d (Fin q)) (code : RecodeBlock d m → List (Fin a))
    (hlen : ∀ b, (code b).length = l) (x y : ℕ → Fin a) :
    (recoded hm M code).Accepts x y ↔ M.Accepts x y := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro t
      have ht := h.1 t
      rw [recode_run,Option.isSome_map] at ht
      exact ht
    · intro N
      let J := max N (N*l+1)
      obtain ⟨t,c,hc,hleft,hright,hout⟩ := h.2 J
      obtain ⟨b,hb,he⟩ := recode_run_some hm M code x y hc
      subst c
      change J ≤ b.cursor.left at hleft
      change J ≤ b.cursor.right at hright
      rw [recode_pack_length hm code hlen b] at hout
      refine ⟨t,b,hb,(le_max_left _ _).trans hleft,(le_max_left _ _).trans hright,?_⟩
      by_contra hn
      have hs : (recodeParts hm b.out).2.length ≤ N :=
        (recode_blocks_le hm b.out).trans (by omega)
      have hmul := Nat.mul_le_mul_right l hs
      have hj : N*l+1 ≤ J := le_max_right _ _
      omega
  · intro h
    refine ⟨?_,?_⟩
    · intro t
      rw [recode_run,Option.isSome_map]
      exact h.1 t
    · intro N
      let J := max N (N*m)
      obtain ⟨t,c,hc,hleft,hright,hout⟩ := h.2 J
      have hn : N*m ≤ c.out.length := (le_max_right _ _).trans hout
      have hb := recode_blocks_ge hm c.out hn
      have hc' : (recoded hm M code).run x y t = some (recodePack hm code c) := by
        rw [recode_run,hc,Option.map_some]
      refine ⟨t,recodePack hm code c,hc', (le_max_left _ _).trans hleft,
        (le_max_left _ _).trans hright,?_⟩
      rw [recode_pack_length hm code hlen c]
      have hmul := Nat.mul_le_mul_left (recodeParts hm c.out).2.length
        (show 1 ≤ l by omega)
      rw [Nat.mul_one] at hmul
      exact hb.trans hmul

/-! ### Injection on accepting slices -/

private theorem recode_next_prefix {a d q : ℕ}
    (C : SerialTransducer a a d (Fin q)) (x y : ℕ → Fin a)
    {c b : WordConfig (Fin q) d} (h : C.next x y c = some b) :
    c.out <+: b.out := by
  cases he : C.driver.next x y c.cursor with
  | none => simp [SerialTransducer.next, he] at h
  | some s =>
      have hb : (⟨s,c.out++C.emit c.cursor.state (C.driver.readLabel x y c.cursor)⟩ :
          WordConfig (Fin q) d) = b := by
        simpa [SerialTransducer.next, he] using h
      rw [← hb]
      exact c.out.prefix_append _

private theorem recode_run_prefix {a d q : ℕ}
    (C : SerialTransducer a a d (Fin q)) (x y : ℕ → Fin a)
    {t s : ℕ} {c b : WordConfig (Fin q) d}
    (ht : t ≤ s) (hc : C.run x y t = some c) (hb : C.run x y s = some b) :
    c.out <+: b.out := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction n generalizing b with
  | zero =>
      have he := Option.some.inj (hc.symm.trans hb)
      subst b
      exact List.prefix_refl _
  | succ n ih =>
      change (C.run x y (t+n)).bind (C.next x y) = some b at hb
      cases hm : C.run x y (t+n) with
      | none => rw [hm] at hb; cases hb
      | some z =>
          have hn : C.next x y z = some b := by simpa only [hm, Option.bind_some] using hb
          exact (ih hm).trans (recode_next_prefix C x y hn)

private theorem recode_output_exists {a d q : ℕ}
    (C : SerialTransducer a a d (Fin q)) (x y : ℕ → Fin a)
    (ha : C.Accepts x y) : ∃ z, C.Computes x y z := by
  classical
  have hex (i : ℕ) : ∃ c : WordConfig (Fin q) d,
      (∃ t, C.run x y t = some c) ∧ i < c.out.length := by
    obtain ⟨t,c,hc,_,_,ho⟩ := ha.2 (i+1)
    exact ⟨c,⟨t,hc⟩,by omega⟩
  let cfg (i : ℕ) := Classical.choose (hex i)
  have hcfg (i : ℕ) : (∃ t, C.run x y t = some (cfg i)) ∧
      i < (cfg i).out.length := Classical.choose_spec (hex i)
  let z (i : ℕ) := (cfg i).out[i]'((hcfg i).2)
  refine ⟨z,ha,?_⟩
  intro t c hc
  apply List.ext_getElem
  · simp
  · intro i hi hj
    obtain ⟨s,hs⟩ := (hcfg i).1
    have hv : c.out[i] = (cfg i).out[i]'((hcfg i).2) := by
      rcases le_total t s with hle | hle
      · exact list_getElem_eq_of_prefix (recode_run_prefix C x y hle hc hs) hi
      · exact (list_getElem_eq_of_prefix (recode_run_prefix C x y hle hs hc) (hcfg i).2).symm
    simpa [prefixList, z, hj] using hv

private theorem recode_prefix_get {B : Type} {u v : List B}
    (hp : u <+: v) {i : ℕ} (hi : i < u.length) : u[i]? = v[i]? := by
  have hj : i < v.length := lt_of_lt_of_le hi hp.length_le
  have h := list_getElem_eq_of_prefix hp hi
  rw [getElem?_pos u i hi,getElem?_pos v i hj]
  exact congrArg some h

private theorem recode_stream_prefix {B : Type} (z : ℕ → B) {n m : ℕ}
    (h : n ≤ m) : prefixList z n <+: prefixList z m := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [prefix_add]
  exact List.prefix_append _ _

private theorem recode_flat_prefix {d m : ℕ} {u v : List (RecodeBlock d m)}
    (h : u <+: v) : u.flatMap List.ofFn <+: v.flatMap List.ofFn := by
  obtain ⟨w,hw⟩ := h
  exact ⟨w.flatMap List.ofFn,by rw [← hw,List.flatMap_append]⟩

private theorem recode_letter_of_prefix {a d m : ℕ} (hm : 0 < m)
    (code : RecodeBlock d m → List (Fin a)) (hfree : PrefixFree code)
    (hne : ∀ b, code b ≠ []) (u v : List (Fin d)) (i : ℕ)
    (hu : i + m ≤ u.length) (_hv : i + m ≤ v.length)
    (hp : (recodeParts hm u).2.flatMap code <+: (recodeParts hm v).2.flatMap code) :
    u[i]? = v[i]? := by
  let p := recodeParts hm u
  let r := recodeParts hm v
  have hb : p.2 <+: r.2 := flatMap_cancel a code hfree hne _ _ hp
  have hflat : p.2.flatMap List.ofFn <+: r.2.flatMap List.ofFn :=
    recode_flat_prefix hb
  have hpu : p.2.flatMap List.ofFn <+: u := ⟨p.1.val,recode_parts_sound hm u⟩
  have hrv : r.2.flatMap List.ofFn <+: v := ⟨r.1.val,recode_parts_sound hm v⟩
  have hlen := congrArg List.length (recode_parts_sound hm u)
  change (p.2.flatMap List.ofFn ++ p.1.val).length = u.length at hlen
  rw [List.length_append] at hlen
  have hres : p.1.val.length < m := p.1.property
  have hi : i < (p.2.flatMap List.ofFn).length := by omega
  have hj : i < (r.2.flatMap List.ofFn).length := hi.trans_le hflat.length_le
  exact (recode_prefix_get hpu hi).symm.trans
    ((recode_prefix_get hflat hi).trans (recode_prefix_get hrv hj))

private theorem recode_computed_letter {a d q : ℕ}
    (M : SerialTransducer a a d (Fin q)) (x y : ℕ → Fin a) (z : ℕ → Fin d)
    (h : M.Computes x y z) {t : ℕ} {c : WordConfig (Fin q) d}
    (hc : M.run x y t = some c) {i : ℕ} (hi : i < c.out.length) :
    c.out[i]? = some (z i) := by
  have he := congrArg (fun w : List (Fin d) => w[i]?) (h.2 t c hc)
  have hr : (prefixList z c.out.length)[i]? = some (z i) := by
    simp [prefixList,hi]
  exact he.trans hr

private theorem recode_compressor {a d q m l : ℕ} (hm : 0 < m) (hl : 0 < l)
    (M : SerialTransducer a a d (Fin q)) (hM : M.SliceCompressor)
    (code : RecodeBlock d m → List (Fin a)) (hfree : PrefixFree code)
    (hne : ∀ b, code b ≠ []) (hlen : ∀ b, (code b).length = l) :
    (recoded hm M code).SliceCompressor := by
  intro x x' y z hx hx'
  have hacc := (recode_accepts hm hl M code hlen x y).mp hx.1
  have hacc' := (recode_accepts hm hl M code hlen x' y).mp hx'.1
  obtain ⟨u,hu⟩ := recode_output_exists M x y hacc
  obtain ⟨v,hv⟩ := recode_output_exists M x' y hacc'
  have he : u = v := by
    funext i
    obtain ⟨t,c,hc,_,_,ho⟩ := hacc.2 (i+m)
    obtain ⟨t',c',hc',_,_,ho'⟩ := hacc'.2 (i+m)
    have hs : (recoded hm M code).run x y t = some (recodePack hm code c) := by
      rw [recode_run,hc,Option.map_some]
    have hs' : (recoded hm M code).run x' y t' = some (recodePack hm code c') := by
      rw [recode_run,hc',Option.map_some]
    have hz := hx.2 t (recodePack hm code c) hs
    have hz' := hx'.2 t' (recodePack hm code c') hs'
    have hleft := recode_computed_letter M x y u hu hc (i := i) (by omega)
    have hright := recode_computed_letter M x' y v hv hc' (i := i) (by omega)
    have hsame : c.out[i]? = c'.out[i]? := by
      rcases le_total (recodePack hm code c).out.length
        (recodePack hm code c').out.length with hle | hle
      · have hp : (recodePack hm code c).out <+: (recodePack hm code c').out := by
          rw [hz,hz']
          exact recode_stream_prefix z hle
        exact recode_letter_of_prefix hm code hfree hne c.out c'.out i ho ho' hp
      · have hp : (recodePack hm code c').out <+: (recodePack hm code c).out := by
          rw [hz',hz]
          exact recode_stream_prefix z hle
        exact (recode_letter_of_prefix hm code hfree hne c'.out c.out i ho' ho hp).symm
    exact Option.some.inj (hleft.symm.trans (hsame.trans hright))
  rw [← he] at hv
  exact hM x x' y u hu hv

/-! ### Uniform code lengths and the strict rate threshold -/

private def recodeUnit (a d : ℕ) : ℝ :=
  Real.log (d : ℝ) / Real.log (a : ℝ)

private theorem recode_unit_pos {a d : ℕ} (ha : 2 ≤ a) (hd : 2 ≤ d) :
    0 < recodeUnit a d := by
  have haR : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by omega)
  have hdR : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  exact div_pos (Real.log_pos hdR) (Real.log_pos haR)

private theorem recode_uniform_code (a d m : ℕ) (ha : 2 ≤ a) (hd : 2 ≤ d)
    (hm : 0 < m) :
    ∃ l : ℕ, ∃ code : RecodeBlock d m → List (Fin a),
      0 < l ∧ PrefixFree code ∧ (∀ b, code b ≠ []) ∧
      (∀ b, (code b).length = l) ∧ (l : ℝ) < (m : ℝ)*recodeUnit a d+1 := by
  let p : RecodeBlock d m → ℝ := fun _ => ((d : ℝ)^m)⁻¹
  have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hpow : 0 < (d : ℝ)^m := pow_pos hdR m
  have hsum : (∑ b, p b) ≤ 1 := by
    change (∑ _b : Fin m → Fin d, ((d : ℝ)^m)⁻¹) ≤ 1
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fun,
      Fintype.card_fin,Fintype.card_fin,Nat.cast_pow,mul_inv_cancel₀ hpow.ne']
  obtain ⟨code,hfree,hne,hlen,_⟩ :=
    A2.positiveWeights_exactCode a ha (A2.groupedCard_ge_two d m hd hm) p
      (fun _ => inv_pos.mpr hpow) hsum
  let l : ℕ := ⌈-Real.logb (a : ℝ) (((d : ℝ)^m)⁻¹)⌉₊
  have hlen' (b : RecodeBlock d m) : (code b).length = l := hlen b
  let b : RecodeBlock d m := fun _ => ⟨0,by omega⟩
  have hl : 0 < l :=
    (hlen' b) ▸ (List.length_pos_iff.mpr (hne b))
  have hlog : -Real.logb (a : ℝ) (((d : ℝ)^m)⁻¹) = (m : ℝ)*recodeUnit a d := by
    change -Real.logb (a : ℝ) (((d : ℝ)^m)⁻¹) =
      (m : ℝ)*Real.logb (a : ℝ) (d : ℝ)
    rw [Real.logb_inv,Real.logb_pow,neg_neg]
  refine ⟨l,code,hl,hfree,hne,hlen',?_⟩
  change (⌈-Real.logb (a : ℝ) (((d : ℝ)^m)⁻¹)⌉₊ : ℝ) <
    (m : ℝ)*recodeUnit a d+1
  rw [hlog]
  exact Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (recode_unit_pos ha hd).le)

private theorem recode_slack {R t : ℝ≥0∞} (h : R < t) :
    ∃ K : ℝ, 1 < K ∧ ENNReal.ofReal K*R < t := by
  have hR : R ≠ ∞ := ne_top_of_lt h
  by_cases ht : t = ∞
  · refine ⟨2,by norm_num,?_⟩
    rw [ht]
    exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hR)
  · have hlt := (ENNReal.toReal_lt_toReal hR ht).mpr h
    have hR0 : 0 ≤ R.toReal := ENNReal.toReal_nonneg
    let K := (t.toReal+1)/(R.toReal+1)
    have hden : 0 < R.toReal+1 := by linarith
    have hK : 1 < K := by
      change 1 < (t.toReal+1)/(R.toReal+1)
      apply (lt_div_iff₀ hden).mpr
      linarith
    have hmul : K*(R.toReal+1) = t.toReal+1 := div_mul_cancel₀ _ hden.ne'
    have hstrict : K*R.toReal < t.toReal := by nlinarith only [hmul,hK]
    have hK0 : 0 ≤ K := le_trans zero_le_one hK.le
    refine ⟨K,hK,?_⟩
    calc
      ENNReal.ofReal K*R = ENNReal.ofReal (K*R.toReal) := by
        rw [ENNReal.ofReal_mul hK0,ENNReal.ofReal_toReal hR]
      _ < t := (ENNReal.ofReal_lt_iff_lt_toReal (mul_nonneg hK0 hR0) ht).mpr hstrict

private theorem recode_large_block {L K : ℝ} (hL : 0 < L) (hK : 1 < K) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ)*L+1 ≤ K*L*(m : ℝ) := by
  have hp : 0 < L*(K-1) := mul_pos hL (sub_pos.mpr hK)
  obtain ⟨m,hm⟩ := exists_nat_gt (1/(L*(K-1)))
  have hmpos : 0 < (m : ℝ) := (div_pos zero_lt_one hp).trans hm
  have hmul := (div_lt_iff₀ hp).mp hm
  exact ⟨m,by exact_mod_cast hmpos,by nlinarith only [hmul]⟩

private theorem recode_length_bound {a d q m l : ℕ} (hm : 0 < m)
    (code : RecodeBlock d m → List (Fin a)) (hlen : ∀ b, (code b).length = l)
    (K L : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hcost : (l : ℝ) ≤ K * L * (m : ℝ)) (c : WordConfig (Fin q) d) :
    ((recodePack hm code c).out.length : ℝ) ≤ K*L*(c.out.length : ℝ) := by
  let n := (recodeParts hm c.out).2.length
  have hnm : n*m ≤ c.out.length := by
    have h := recode_parts_length hm c.out
    change c.out.length = n*m + (recodeParts hm c.out).1.val.length at h
    omega
  have hnR : (n : ℝ)*(m : ℝ) ≤ (c.out.length : ℝ) := by exact_mod_cast hnm
  rw [recode_pack_length hm code hlen,Nat.cast_mul]
  change (n : ℝ)*(l : ℝ) ≤ _
  calc
    _ ≤ (n : ℝ)*(K*L*(m : ℝ)) := mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg _)
    _ = K*L*((n : ℝ)*(m : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hnR (mul_nonneg hK hL)

private theorem recode_liminf_scale (K : ℝ≥0∞) (hK : K ≠ 0) (hKt : K ≠ ∞)
    (f : ℕ → ℝ≥0∞) :
    liminf (fun n => K*f n) atTop = K*liminf f atTop := by
  have hlo := ENNReal.le_liminf_mul (u := fun _ : ℕ => K) (v := f) (f := atTop)
  rw [liminf_const] at hlo
  have hhi := ENNReal.liminf_mul_le (u := fun _ : ℕ => K) (v := f) (f := atTop)
    (Or.inl (by rw [limsup_const]; exact hK))
    (Or.inl (by rw [limsup_const]; exact hKt))
  rw [limsup_const] at hhi
  exact le_antisymm hhi hlo

private theorem recode_rate {a d q m l : ℕ} (ha : 2 ≤ a) (hd : 2 ≤ d)
    (hm : 0 < m) (hl : 0 < l) (M : SerialTransducer a a d (Fin q))
    (code : RecodeBlock d m → List (Fin a)) (hlen : ∀ b, (code b).length = l)
    (x y : ℕ → Fin a) (hacc : M.Accepts x y)
    (K : ℝ) (hK : 1 < K) (hcost : (l : ℝ) ≤ K * recodeUnit a d * (m : ℝ)) :
    (recoded hm M code).normalizedRatio ha ha x y ≤
      ENNReal.ofReal K * M.normalizedRatio ha hd x y := by
  classical
  let S := recoded hm M code
  let L := recodeUnit a d
  have hL : 0 < L := recode_unit_pos ha hd
  have hKpos : 0 < K := zero_lt_one.trans hK
  have hs : S.Accepts x y := (recode_accepts hm hl M code hlen x y).mpr hacc
  have haR : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by omega)
  have hfactor : ENNReal.ofReal (Real.log (a : ℝ)/Real.log (a : ℝ)) = 1 := by
    rw [div_self (Real.log_pos haR).ne',ENNReal.ofReal_one]
  let f : ℕ → ℝ≥0∞ := fun t => match M.run x y t with
    | none => 0
    | some c => if c.cursor.left = 0 then 0 else
        ENNReal.ofReal L*((c.out.length : ℝ≥0∞)/(c.cursor.left : ℝ≥0∞))
  let g : ℕ → ℝ≥0∞ := fun t => match S.run x y t with
    | none => 0
    | some c => if c.cursor.left = 0 then 0 else
        (c.out.length : ℝ≥0∞)/(c.cursor.left : ℝ≥0∞)
  have hp (t : ℕ) : g t ≤ ENNReal.ofReal K*f t := by
    change (match S.run x y t with
      | none => 0
      | some c => if c.cursor.left = 0 then 0 else
          (c.out.length : ℝ≥0∞)/(c.cursor.left : ℝ≥0∞)) ≤
      ENNReal.ofReal K*(match M.run x y t with
        | none => 0
        | some c => if c.cursor.left = 0 then 0 else
            ENNReal.ofReal L*((c.out.length : ℝ≥0∞)/(c.cursor.left : ℝ≥0∞)))
    rw [show S.run x y t = (M.run x y t).map (recodePack hm code) from
      recode_run hm M code x y t]
    cases M.run x y t with
    | none => simp
    | some c =>
        change (if c.cursor.left = 0 then 0 else
            ((recodePack hm code c).out.length : ℝ≥0∞)/(c.cursor.left : ℝ≥0∞)) ≤
          ENNReal.ofReal K*(if c.cursor.left = 0 then 0 else
            ENNReal.ofReal L*((c.out.length : ℝ≥0∞)/(c.cursor.left : ℝ≥0∞)))
        by_cases hz : c.cursor.left = 0
        · simp only [ite_eq_left hz,mul_zero,le_refl]
        · simp only [ite_eq_right hz]
          have hb := recode_length_bound hm code hlen K L hKpos.le hL.le hcost c
          have he := ENNReal.ofReal_le_ofReal hb
          rw [ENNReal.ofReal_natCast,ENNReal.ofReal_mul (mul_nonneg hKpos.le hL.le),
            ENNReal.ofReal_mul hKpos.le,ENNReal.ofReal_natCast] at he
          calc
            _ ≤ ((ENNReal.ofReal K*ENNReal.ofReal L)*(c.out.length : ℝ≥0∞))/
                (c.cursor.left : ℝ≥0∞) :=
              ENNReal.div_le_div_right he _
            _ = _ := by simp only [div_eq_mul_inv,mul_assoc]
  have hg : S.normalizedRatio ha ha x y = liminf g atTop := by
    unfold SerialTransducer.normalizedRatio
    rw [ite_eq_left hs]
    apply Filter.liminf_congr
    apply Filter.Eventually.of_forall
    intro t
    dsimp only [g]
    cases S.run x y t with
    | none => rfl
    | some c =>
        change (if c.cursor.left = 0 then 0 else
          ENNReal.ofReal (Real.log (a : ℝ)/Real.log (a : ℝ)) *
            ((c.out.length : ℝ≥0∞)/(c.cursor.left : ℝ≥0∞))) =
          (if c.cursor.left = 0 then 0 else
            (c.out.length : ℝ≥0∞)/(c.cursor.left : ℝ≥0∞))
        rw [hfactor,one_mul]
  have hf : M.normalizedRatio ha hd x y = liminf f atTop := by
    dsimp only [f,L,recodeUnit]
    unfold SerialTransducer.normalizedRatio
    rw [ite_eq_left hacc]
    congr 1
    funext t
    cases M.run x y t <;> simp
  change S.normalizedRatio ha ha x y ≤ _
  rw [hg,hf]
  calc
    _ ≤ liminf (fun t => ENNReal.ofReal K*f t) atTop :=
      liminf_le_liminf (Eventually.of_forall hp)
    _ = _ := recode_liminf_scale _ (ENNReal.ofReal_pos.mpr hKpos).ne'
      ENNReal.ofReal_ne_top f

/-- Definitions 4–5: recoding an accepted serial slice compressor
into the common alphabet preserves every strict upper rate
threshold, with arbitrarily small block rounding overhead. -/
theorem serial_recode_holds :
    ∀ (a d q : ℕ) (ha : 2 ≤ a) (hd : 2 ≤ d)
      (M : SerialTransducer a a d (Fin q)), M.SliceCompressor →
      ∀ x y : ℕ → Fin a, M.Accepts x y → ∀ t : ℝ≥0∞,
        M.normalizedRatio ha hd x y < t →
        ∃ (r : ℕ) (S : SerialTransducer a a a (Fin r)),
          S.SliceCompressor ∧ S.Accepts x y ∧ S.normalizedRatio ha ha x y < t := by
  intro a d q ha hd M hM x y hacc t ht
  obtain ⟨K,hK,hslack⟩ := recode_slack ht
  obtain ⟨m,hm,hlarge⟩ := recode_large_block (recode_unit_pos ha hd) hK
  obtain ⟨l,code,hl,hfree,hne,hlen,hcost⟩ := recode_uniform_code a d m ha hd hm
  exact ⟨_,recoded hm M code,recode_compressor hm hl M hM code hfree hne hlen,
    (recode_accepts hm hl M code hlen x y).mpr hacc,
    (recode_rate ha hd hm hl M code hlen x y hacc K hK
      (hcost.le.trans hlarge)).trans_lt hslack⟩

/-- Definitions 4–5: serial and masked conditional compression
infima agree on the common input alphabet, allowing all finite
output alphabets in the serial infimum. -/
theorem commonSerialRatioStatement_holds : commonSerialRatioStatement :=
  commonSerialRatioStatement_of_compilers serialization_compiler_holds serial_recode_holds

end

end Agafonov.Becher.A3
