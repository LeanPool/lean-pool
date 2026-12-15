/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3SerialRatio
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod

/-!
# Serialization of a two-input mask transducer

Álvarez, Becher and Carton, *Finite-state independence and normal
sequences*, JCSS 103 (2019), Definitions 4–5.

A mask reading both tapes is replaced by two serial reads, in order
left then right. The intermediate state remembers the first letter,
and emits nothing. Single-tape masks are unchanged. Undefined
transitions remain undefined at the corresponding completed read.
The boundary clock is cofinal, which suffices for the rate inequality.
-/

@[expose] public section



namespace Agafonov.Becher.A3

open Filter
open scoped ENNReal

noncomputable section

open Classical in
private abbrev SerialRows (a d : ℕ) (Q : Type) :=
  Q → (Fin a → Option (Q × List (Fin d))) ⊕
      (Fin a → Option (Q × List (Fin d)))

open Classical in
private def rowMachine {a d n : ℕ} {Q : Type}
    (e : Q ≃ Fin n) (s : Q) (R : SerialRows a d Q) :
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

open Classical in
private def rowConfig {d n : ℕ} {Q : Type} (e : Q ≃ Fin n)
    (p : Q) (l r : ℕ) (o : List (Fin d)) : WordConfig (Fin n) d :=
  ⟨⟨e p,l,r⟩,o⟩

open Classical in
private theorem row_left {a d n : ℕ} {Q : Type}
    (e : Q ≃ Fin n) (s : Q) (R : SerialRows a d Q)
    (x y : ℕ → Fin a) (p : Q) (l r : ℕ) (o : List (Fin d))
    (f : Fin a → Option (Q × List (Fin d))) (h : R p = .inl f) :
    (rowMachine e s R).next x y (rowConfig e p l r o) =
      (f (x l)).map (fun z => rowConfig e z.1 (l+1) r (o ++ z.2)) := by
  have ht : (rowMachine e s R).driver.table (e p) =
      Sum.inl (fun c => (f c).map (fun z => e z.1)) := by
    change (match R (e.symm (e p)) with
      | .inl g => Sum.inl (fun c => (g c).map (fun z : Q × List (Fin d) => e z.1))
      | .inr g => Sum.inr (fun c => (g c).map (fun z : Q × List (Fin d) => e z.1))) = _
    rw [Equiv.symm_apply_apply,h]
  have he : (rowMachine e s R).emit (e p) (.inl (x l)) =
      ((f (x l)).map Prod.snd).getD [] := by
    change (match R (e.symm (e p)), (Sum.inl (x l) : Fin a ⊕ Fin a) with
      | .inl g, .inl u => ((g u).map Prod.snd).getD []
      | .inr g, .inr v => ((g v).map Prod.snd).getD []
      | _, _ => []) = _
    rw [Equiv.symm_apply_apply,h]
  unfold rowConfig SerialTransducer.next SerialDriver.next SerialDriver.readLabel
  rw [ht]
  change (((f (x l)).map (fun z => e z.1)).map
      (fun j => (⟨j,l+1,r⟩ : Cursors (Fin n)))).map
    (fun v => (⟨v,o ++ (rowMachine e s R).emit (e p) (.inl (x l))⟩ :
      WordConfig (Fin n) d)) = _
  rw [he]
  cases f (x l) <;> rfl

open Classical in
private theorem row_right {a d n : ℕ} {Q : Type}
    (e : Q ≃ Fin n) (s : Q) (R : SerialRows a d Q)
    (x y : ℕ → Fin a) (p : Q) (l r : ℕ) (o : List (Fin d))
    (f : Fin a → Option (Q × List (Fin d))) (h : R p = .inr f) :
    (rowMachine e s R).next x y (rowConfig e p l r o) =
      (f (y r)).map (fun z => rowConfig e z.1 l (r+1) (o ++ z.2)) := by
  have ht : (rowMachine e s R).driver.table (e p) =
      Sum.inr (fun c => (f c).map (fun z => e z.1)) := by
    change (match R (e.symm (e p)) with
      | .inl g => Sum.inl (fun c => (g c).map (fun z : Q × List (Fin d) => e z.1))
      | .inr g => Sum.inr (fun c => (g c).map (fun z : Q × List (Fin d) => e z.1))) = _
    rw [Equiv.symm_apply_apply,h]
  have he : (rowMachine e s R).emit (e p) (.inr (y r)) =
      ((f (y r)).map Prod.snd).getD [] := by
    change (match R (e.symm (e p)), (Sum.inr (y r) : Fin a ⊕ Fin a) with
      | .inl g, .inl u => ((g u).map Prod.snd).getD []
      | .inr g, .inr v => ((g v).map Prod.snd).getD []
      | _, _ => []) = _
    rw [Equiv.symm_apply_apply,h]
  unfold rowConfig SerialTransducer.next SerialDriver.next SerialDriver.readLabel
  rw [ht]
  change (((f (y r)).map (fun z => e z.1)).map
      (fun j => (⟨j,l,r+1⟩ : Cursors (Fin n)))).map
    (fun v => (⟨v,o ++ (rowMachine e s R).emit (e p) (.inr (y r))⟩ :
      WordConfig (Fin n) d)) = _
  rw [he]
  cases f (y r) <;> rfl

open Classical in
private abbrev SerialMemory {a : ℕ} (M : Transducer a 2) :=
  Fin M.size ⊕ (Fin M.size × Fin a)

open Classical in
private def memoryEquiv {a : ℕ} (M : Transducer a 2) :
    SerialMemory M ≃ Fin (Fintype.card (SerialMemory M)) :=
  Fintype.equivFin _

open Classical in
private def serialActions {a : ℕ} (M : Transducer a 2) :
    SerialRows a a (SerialMemory M)
  | .inl p =>
      if (0 : Fin 2) ∈ M.mask p then
        .inl (fun u =>
          if (1 : Fin 2) ∈ M.mask p then some (.inr (p,u),[])
          else (M.step p (fun _ => u)).map (fun z => (.inl z.1,z.2)))
      else
        .inr (fun v =>
          if (1 : Fin 2) ∈ M.mask p then
            (M.step p (fun _ => v)).map (fun z => (.inl z.1,z.2))
          else none)
  | .inr (p,u) =>
      .inr (fun v =>
        (M.step p (fun i => if i.val = 0 then u else v)).map
          (fun z => (.inl z.1,z.2)))

open Classical in
private def serialized {a : ℕ} (M : Transducer a 2) :
    SerialTransducer a a a (Fin (Fintype.card (SerialMemory M))) :=
  rowMachine (memoryEquiv M) (.inl M.start) (serialActions M)

open Classical in
private def boundary {a : ℕ} (M : Transducer a 2) (c : Config M) :
    WordConfig (Fin (Fintype.card (SerialMemory M))) a :=
  rowConfig (memoryEquiv M) (.inl c.state) (c.pos 0) (c.pos 1) c.out

open Classical in
private def buffered {a : ℕ} (M : Transducer a 2) (x : ℕ → Fin a)
    (c : Config M) : WordConfig (Fin (Fintype.card (SerialMemory M))) a :=
  rowConfig (memoryEquiv M) (.inr (c.state,x (c.pos 0)))
    (c.pos 0+1) (c.pos 1) c.out

open Classical in
private theorem tape_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> decide

open Classical in
private theorem only_left_input {a : ℕ} (M : Transducer a 2)
    (x y : ℕ → Fin a) (c : Config M) (hr : (1 : Fin 2) ∉ M.mask c.state) :
    (fun i : ↥(M.mask c.state) => input2 x y i.val (c.pos i.val)) =
      (fun _ => x (c.pos 0)) := by
  funext i
  have hi : i.val = 0 :=
    (tape_cases i.val).resolve_right (fun h => hr (h ▸ i.property))
  change input2 x y i.val (c.pos i.val) = x (c.pos 0)
  rw [hi]; rfl

open Classical in
private theorem only_right_input {a : ℕ} (M : Transducer a 2)
    (x y : ℕ → Fin a) (c : Config M) (hl : (0 : Fin 2) ∉ M.mask c.state) :
    (fun i : ↥(M.mask c.state) => input2 x y i.val (c.pos i.val)) =
      (fun _ => y (c.pos 1)) := by
  funext i
  have hi : i.val = 1 :=
    (tape_cases i.val).resolve_left (fun h => hl (h ▸ i.property))
  change input2 x y i.val (c.pos i.val) = y (c.pos 1)
  rw [hi]; rfl

open Classical in
private theorem pair_input {a : ℕ} (M : Transducer a 2)
    (x y : ℕ → Fin a) (c : Config M) :
    (fun i : ↥(M.mask c.state) => input2 x y i.val (c.pos i.val)) =
      (fun i => if i.val = 0 then x (c.pos 0) else y (c.pos 1)) := by
  funext i
  rcases tape_cases i.val with h | h
  · rw [h, ite_eq_left (rfl : (0 : Fin 2) = 0)]; rfl
  · rw [h, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]; rfl

open Classical in
private theorem serial_left_only {a : ℕ} (M : Transducer a 2)
    (x y : ℕ → Fin a) (c : Config M)
    (hl : (0 : Fin 2) ∈ M.mask c.state)
    (hr : (1 : Fin 2) ∉ M.mask c.state) :
    (serialized M).next x y (boundary M c) =
      (M.next (input2 x y) c).map (boundary M) := by
  have hrow : serialActions M (.inl c.state) =
      Sum.inl (fun u => (M.step c.state (fun _ => u)).map
        (fun z => (Sum.inl z.1,z.2))) := by
    simp only [serialActions,ite_eq_left hl,ite_eq_right hr]
  change (rowMachine (memoryEquiv M) (.inl M.start) (serialActions M)).next x y
    (rowConfig (memoryEquiv M) (.inl c.state) (c.pos 0) (c.pos 1) c.out) = _
  rw [row_left _ _ _ x y _ _ _ _ _ hrow]
  unfold Transducer.next
  rw [only_left_input M x y c hr]
  cases M.step c.state (fun _ => x (c.pos 0)) with
  | none => rfl
  | some z =>
      change some (rowConfig (memoryEquiv M) (.inl z.1)
          (c.pos 0+1) (c.pos 1) (c.out ++ z.2)) =
        some (rowConfig (memoryEquiv M) (.inl z.1)
          (if (0 : Fin 2) ∈ M.mask c.state then c.pos 0+1 else c.pos 0)
          (if (1 : Fin 2) ∈ M.mask c.state then c.pos 1+1 else c.pos 1)
          (c.out ++ z.2))
      rw [ite_eq_left hl,ite_eq_right hr]

open Classical in
private theorem serial_right_only {a : ℕ} (M : Transducer a 2)
    (x y : ℕ → Fin a) (c : Config M)
    (hl : (0 : Fin 2) ∉ M.mask c.state)
    (hr : (1 : Fin 2) ∈ M.mask c.state) :
    (serialized M).next x y (boundary M c) =
      (M.next (input2 x y) c).map (boundary M) := by
  have hrow : serialActions M (.inl c.state) =
      Sum.inr (fun v => (M.step c.state (fun _ => v)).map
        (fun z => (Sum.inl z.1,z.2))) := by
    simp only [serialActions,ite_eq_right hl,ite_eq_left hr]
  change (rowMachine (memoryEquiv M) (.inl M.start) (serialActions M)).next x y
    (rowConfig (memoryEquiv M) (.inl c.state) (c.pos 0) (c.pos 1) c.out) = _
  rw [row_right _ _ _ x y _ _ _ _ _ hrow]
  unfold Transducer.next
  rw [only_right_input M x y c hl]
  cases M.step c.state (fun _ => y (c.pos 1)) with
  | none => rfl
  | some z =>
      change some (rowConfig (memoryEquiv M) (.inl z.1)
          (c.pos 0) (c.pos 1+1) (c.out ++ z.2)) =
        some (rowConfig (memoryEquiv M) (.inl z.1)
          (if (0 : Fin 2) ∈ M.mask c.state then c.pos 0+1 else c.pos 0)
          (if (1 : Fin 2) ∈ M.mask c.state then c.pos 1+1 else c.pos 1)
          (c.out ++ z.2))
      rw [ite_eq_right hl,ite_eq_left hr]

open Classical in
private theorem serial_empty_mask {a : ℕ} (M : Transducer a 2)
    (x y : ℕ → Fin a) (c : Config M)
    (hl : (0 : Fin 2) ∉ M.mask c.state)
    (hr : (1 : Fin 2) ∉ M.mask c.state) :
    (serialized M).next x y (boundary M c) =
      (M.next (input2 x y) c).map (boundary M) := by
  have hrow : serialActions M (.inl c.state) =
      Sum.inr (fun _ => none) := by
    simp only [serialActions,ite_eq_right hl,ite_eq_right hr]
  have hn : ¬ (M.mask c.state).Nonempty := by
    rintro ⟨i,hi⟩
    rcases tape_cases i with h | h
    · exact hl (h ▸ hi)
    · exact hr (h ▸ hi)
  let u : ↥(M.mask c.state) → Fin a := fun i => input2 x y i.val (c.pos i.val)
  have hs : M.step c.state u = none := by
    cases h : M.step c.state u with
    | none => rfl
    | some z =>
        have he : (M.step c.state u).isSome := Option.isSome_iff_exists.mpr ⟨z,h⟩
        exact (hn (M.mask_nonempty c.state u he)).elim
  change (rowMachine (memoryEquiv M) (.inl M.start) (serialActions M)).next x y
    (rowConfig (memoryEquiv M) (.inl c.state) (c.pos 0) (c.pos 1) c.out) = _
  rw [row_right _ _ _ x y _ _ _ _ _ hrow]
  change none = ((M.step c.state u).map
    (fun z => (⟨z.1,fun j => if j ∈ M.mask c.state then c.pos j+1 else c.pos j,
      c.out ++ z.2⟩ : Config M))).map (boundary M)
  simp only [hs, Option.map_none]

open Classical in
private theorem serial_pair_left {a : ℕ} (M : Transducer a 2)
    (x y : ℕ → Fin a) (c : Config M)
    (hl : (0 : Fin 2) ∈ M.mask c.state)
    (hr : (1 : Fin 2) ∈ M.mask c.state) :
    (serialized M).next x y (boundary M c) = some (buffered M x c) := by
  have hrow : serialActions M (.inl c.state) =
      Sum.inl (fun u => some (Sum.inr (c.state,u),[])) := by
    simp only [serialActions,ite_eq_left hl,ite_eq_left hr]
  change (rowMachine (memoryEquiv M) (.inl M.start) (serialActions M)).next x y
    (rowConfig (memoryEquiv M) (.inl c.state) (c.pos 0) (c.pos 1) c.out) = _
  rw [row_left _ _ _ x y _ _ _ _ _ hrow]
  change some (rowConfig (memoryEquiv M) (.inr (c.state,x (c.pos 0)))
      (c.pos 0+1) (c.pos 1) (c.out ++ [])) =
    some (rowConfig (memoryEquiv M) (.inr (c.state,x (c.pos 0)))
      (c.pos 0+1) (c.pos 1) c.out)
  rw [List.append_nil]

open Classical in
private theorem serial_pair_right {a : ℕ} (M : Transducer a 2)
    (x y : ℕ → Fin a) (c : Config M)
    (hl : (0 : Fin 2) ∈ M.mask c.state)
    (hr : (1 : Fin 2) ∈ M.mask c.state) :
    (serialized M).next x y (buffered M x c) =
      (M.next (input2 x y) c).map (boundary M) := by
  have hrow : serialActions M (.inr (c.state,x (c.pos 0))) =
      Sum.inr (fun v =>
        (M.step c.state (fun i => if i.val = 0 then x (c.pos 0) else v)).map
          (fun z => (Sum.inl z.1,z.2))) := rfl
  change (rowMachine (memoryEquiv M) (.inl M.start) (serialActions M)).next x y
    (rowConfig (memoryEquiv M) (.inr (c.state,x (c.pos 0)))
      (c.pos 0+1) (c.pos 1) c.out) = _
  rw [row_right _ _ _ x y _ _ _ _ _ hrow]
  unfold Transducer.next
  rw [pair_input M x y c]
  cases M.step c.state (fun i => if i.val = 0 then x (c.pos 0) else y (c.pos 1)) with
  | none => rfl
  | some z =>
      change some (rowConfig (memoryEquiv M) (.inl z.1)
          (c.pos 0+1) (c.pos 1+1) (c.out ++ z.2)) =
        some (rowConfig (memoryEquiv M) (.inl z.1)
          (if (0 : Fin 2) ∈ M.mask c.state then c.pos 0+1 else c.pos 0)
          (if (1 : Fin 2) ∈ M.mask c.state then c.pos 1+1 else c.pos 1)
          (c.out ++ z.2))
      rw [ite_eq_left hl,ite_eq_left hr]

open Classical in
private theorem serial_single {a : ℕ} (M : Transducer a 2)
    (x y : ℕ → Fin a) (c : Config M)
    (h : ¬ ((0 : Fin 2) ∈ M.mask c.state ∧ (1 : Fin 2) ∈ M.mask c.state)) :
    (serialized M).next x y (boundary M c) =
      (M.next (input2 x y) c).map (boundary M) := by
  by_cases hl : (0 : Fin 2) ∈ M.mask c.state
  · exact serial_left_only M x y c hl (fun hr => h ⟨hl,hr⟩)
  · by_cases hr : (1 : Fin 2) ∈ M.mask c.state
    · exact serial_right_only M x y c hl hr
    · exact serial_empty_mask M x y c hl hr

open Classical in
private def serialCost {a : ℕ} (M : Transducer a 2) (c : Option (Config M)) : ℕ :=
  match c with
  | none => 1
  | some v => if (0 : Fin 2) ∈ M.mask v.state ∧ (1 : Fin 2) ∈ M.mask v.state
      then 2 else 1

open Classical in
private theorem serialCost_pos {a : ℕ} (M : Transducer a 2)
    (c : Option (Config M)) : 1 ≤ serialCost M c := by
  cases c with
  | none => exact le_rfl
  | some v =>
      change 1 ≤ (if (0 : Fin 2) ∈ M.mask v.state ∧ (1 : Fin 2) ∈ M.mask v.state
        then 2 else 1)
      split <;> omega

open Classical in
private def serialClock {a : ℕ} (M : Transducer a 2)
    (x y : ℕ → Fin a) : ℕ → ℕ
  | 0 => 0
  | n+1 => serialClock M x y n + serialCost M (M.config (input2 x y) n)

open Classical in
private theorem serialClock_ge {a : ℕ} (M : Transducer a 2)
    (x y : ℕ → Fin a) (n : ℕ) : n ≤ serialClock M x y n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
      change n+1 ≤ serialClock M x y n + serialCost M (M.config (input2 x y) n)
      have h := serialCost_pos M (M.config (input2 x y) n)
      omega

open Classical in
private theorem serial_boundary_run {a : ℕ} (M : Transducer a 2)
    (x y : ℕ → Fin a) (n : ℕ) :
    (serialized M).run x y (serialClock M x y n) =
      (M.config (input2 x y) n).map (boundary M) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      let s := serialClock M x y n
      change (serialized M).run x y (s + serialCost M (M.config (input2 x y) n)) =
        ((M.config (input2 x y) n).bind (M.next (input2 x y))).map (boundary M)
      cases hc : M.config (input2 x y) n with
      | none =>
          have hs : (serialized M).run x y s = none := by
            change (serialized M).run x y (serialClock M x y n) = none
            simp only [ih,hc,Option.map_none]
          change ((serialized M).run x y s).bind ((serialized M).next x y) = none
          rw [hs]; rfl
      | some c =>
          have hs : (serialized M).run x y s = some (boundary M c) := by
            change (serialized M).run x y (serialClock M x y n) = _
            simp only [ih,hc,Option.map_some]
          by_cases h : (0 : Fin 2) ∈ M.mask c.state ∧ (1 : Fin 2) ∈ M.mask c.state
          · change (serialized M).run x y
              (s + (if (0 : Fin 2) ∈ M.mask c.state ∧ (1 : Fin 2) ∈ M.mask c.state
                then 2 else 1)) = (M.next (input2 x y) c).map (boundary M)
            rw [ite_eq_left h]
            have hm : (serialized M).run x y (s+1) = some (buffered M x c) := by
              change ((serialized M).run x y s).bind ((serialized M).next x y) = _
              rw [hs]
              exact serial_pair_left M x y c h.1 h.2
            change ((serialized M).run x y (s+1)).bind ((serialized M).next x y) = _
            rw [hm]
            exact serial_pair_right M x y c h.1 h.2
          · change (serialized M).run x y
              (s + (if (0 : Fin 2) ∈ M.mask c.state ∧ (1 : Fin 2) ∈ M.mask c.state
                then 2 else 1)) = (M.next (input2 x y) c).map (boundary M)
            rw [ite_eq_right h]
            change ((serialized M).run x y s).bind ((serialized M).next x y) = _
            rw [hs]
            exact serial_single M x y c h

open Classical in
private theorem serial_defined {a b d : ℕ} {Q : Type}
    (S : SerialTransducer a b d Q) (x : ℕ → Fin a) (y : ℕ → Fin b)
    {t u : ℕ} (htu : t ≤ u) (hu : (S.run x y u).isSome) :
    (S.run x y t).isSome := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le htu
  clear htu
  induction k with
  | zero => exact hu
  | succ k ih =>
      apply ih
      change ((S.run x y (t+k)).bind (S.next x y)).isSome at hu
      obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hu
      obtain ⟨c,hc,_⟩ := Option.bind_eq_some_iff.mp hv
      exact Option.isSome_iff_exists.mpr ⟨c,hc⟩

open Classical in
private theorem serial_step_lengths {a b d : ℕ} {Q : Type}
    (S : SerialTransducer a b d Q) (x : ℕ → Fin a) (y : ℕ → Fin b)
    {c v : WordConfig Q d} (h : S.next x y c = some v) :
    c.cursor.left ≤ v.cursor.left ∧ c.cursor.right ≤ v.cursor.right ∧
      c.out.length ≤ v.out.length := by
  unfold SerialTransducer.next at h
  obtain ⟨p,hp,hv⟩ := Option.map_eq_some_iff.mp h
  subst v
  have hc : c.cursor.left ≤ p.left ∧ c.cursor.right ≤ p.right := by
    unfold SerialDriver.next at hp
    cases ht : S.driver.table c.cursor.state with
    | inl f =>
        rw [ht] at hp
        obtain ⟨r,_,he⟩ := Option.map_eq_some_iff.mp hp
        subst p
        exact ⟨Nat.le_succ _,le_rfl⟩
    | inr f =>
        rw [ht] at hp
        obtain ⟨r,_,he⟩ := Option.map_eq_some_iff.mp hp
        subst p
        exact ⟨le_rfl,Nat.le_succ _⟩
  refine ⟨hc.1,hc.2,?_⟩
  change c.out.length ≤ (c.out ++ S.emit c.cursor.state
    (S.driver.readLabel x y c.cursor)).length
  rw [List.length_append]
  exact Nat.le_add_right _ _

open Classical in
private theorem serial_run_lengths {a b d : ℕ} {Q : Type}
    (S : SerialTransducer a b d Q) (x : ℕ → Fin a) (y : ℕ → Fin b)
    {t u : ℕ} (htu : t ≤ u) {c v : WordConfig Q d}
    (hc : S.run x y t = some c) (hv : S.run x y u = some v) :
    c.cursor.left ≤ v.cursor.left ∧ c.cursor.right ≤ v.cursor.right ∧
      c.out.length ≤ v.out.length := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le htu
  clear htu
  induction k generalizing v with
  | zero =>
      have he : c = v := Option.some.inj (hc.symm.trans hv)
      subst v
      exact ⟨le_rfl,le_rfl,le_rfl⟩
  | succ k ih =>
      change (S.run x y (t+k)).bind (S.next x y) = some v at hv
      obtain ⟨p,hp,hs⟩ := Option.bind_eq_some_iff.mp hv
      obtain ⟨hl,hr,ho⟩ := ih hp
      obtain ⟨hl',hr',ho'⟩ := serial_step_lengths S x y hs
      exact ⟨hl.trans hl',hr.trans hr',ho.trans ho'⟩

open Classical in
private theorem serial_boundary_some {a : ℕ} (M : Transducer a 2)
    (x y : ℕ → Fin a) {t : ℕ} {c : Config M}
    (h : M.config (input2 x y) t = some c) :
    (serialized M).run x y (serialClock M x y t) = some (boundary M c) := by
  simp only [serial_boundary_run,h,Option.map_some]

open Classical in
private theorem serial_accepts_of_mask {a : ℕ} (M : Transducer a 2)
    (x y : ℕ → Fin a) (h : M.Accepts (input2 x y)) :
    (serialized M).Accepts x y := by
  have hall (t : ℕ) : ((serialized M).run x y t).isSome := by
    apply serial_defined (serialized M) x y (serialClock_ge M x y t)
    obtain ⟨c,hc⟩ := Option.isSome_iff_exists.mp (h.1 t)
    exact Option.isSome_iff_exists.mpr ⟨boundary M c,serial_boundary_some M x y hc⟩
  refine ⟨hall,?_⟩
  intro N
  obtain ⟨l,c,hc,hl⟩ := h.2.1 0 N
  obtain ⟨r,d,hd,hr⟩ := h.2.1 1 N
  obtain ⟨o,v,hv,ho⟩ := h.2.2 N
  let L := serialClock M x y l
  let R := serialClock M x y r
  let O := serialClock M x y o
  let T := max (max L R) O
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp (hall T)
  have hL : L ≤ T := (le_max_left L R).trans (le_max_left (max L R) O)
  have hR : R ≤ T := (le_max_right L R).trans (le_max_left (max L R) O)
  have hO : O ≤ T := le_max_right (max L R) O
  have hml := serial_run_lengths (serialized M) x y hL
    (serial_boundary_some M x y hc) hz
  have hmr := serial_run_lengths (serialized M) x y hR
    (serial_boundary_some M x y hd) hz
  have hmo := serial_run_lengths (serialized M) x y hO
    (serial_boundary_some M x y hv) hz
  exact ⟨T,z,hz,hl.trans hml.1,hr.trans hmr.2.1,ho.trans hmo.2.2⟩

open Classical in
private theorem mask_accepts_of_serial {a : ℕ} (M : Transducer a 2)
    (x y : ℕ → Fin a) (h : (serialized M).Accepts x y) :
    M.Accepts (input2 x y) := by
  have hall (t : ℕ) : (M.config (input2 x y) t).isSome := by
    have hs := h.1 (serialClock M x y t)
    rw [serial_boundary_run,Option.isSome_map] at hs
    exact hs
  have hcut (N : ℕ) : ∃ t c, M.config (input2 x y) t = some c ∧
      N ≤ c.pos 0 ∧ N ≤ c.pos 1 ∧ N ≤ c.out.length := by
    obtain ⟨t,c,hc,hl,hr,ho⟩ := h.2 N
    obtain ⟨d,hd⟩ := Option.isSome_iff_exists.mp (hall t)
    have hm := serial_run_lengths (serialized M) x y (serialClock_ge M x y t)
      hc (serial_boundary_some M x y hd)
    exact ⟨t,d,hd,hl.trans hm.1,hr.trans hm.2.1,ho.trans hm.2.2⟩
  refine ⟨hall,?_,?_⟩
  · intro j N
    obtain ⟨t,c,hc,hl,hr,_⟩ := hcut N
    refine ⟨t,c,hc,?_⟩
    rcases tape_cases j with rfl | rfl
    · exact hl
    · exact hr
  · intro N
    obtain ⟨t,c,hc,_,_,ho⟩ := hcut N
    exact ⟨t,c,hc,ho⟩

open Classical in
private theorem mask_computes_of_serial {a : ℕ} (M : Transducer a 2)
    (x y z : ℕ → Fin a) (h : (serialized M).Computes x y z) :
    M.Computes (input2 x y) z := by
  refine ⟨mask_accepts_of_serial M x y h.1,?_⟩
  intro t c hc
  exact h.2 (serialClock M x y t) (boundary M c) (serial_boundary_some M x y hc)

open Classical in
private theorem serialized_compressor {a : ℕ} (M : Transducer a 2)
    (hM : Compressor M) : (serialized M).SliceCompressor := by
  intro x x' y z hx hx'
  exact hM x x' y z (mask_computes_of_serial M x y z hx)
    (mask_computes_of_serial M x' y z hx')

open Classical in
private theorem serialized_ratio {a : ℕ} (ha : 2 ≤ a) (M : Transducer a 2)
    (x y : ℕ → Fin a) (h : M.Accepts (input2 x y)) :
    (serialized M).normalizedRatio ha ha x y ≤ M.ratio Nat.two_pos (input2 x y) := by
  classical
  have hs := serial_accepts_of_mask M x y h
  have haR : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by omega)
  have hlog := ne_of_gt (Real.log_pos haR)
  have hf : ENNReal.ofReal (Real.log (a : ℝ) / Real.log (a : ℝ)) = 1 := by
    rw [div_self hlog,ENNReal.ofReal_one]
  have ht : Tendsto (serialClock M x y) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro n
    exact ⟨n,fun m hm => hm.trans (serialClock_ge M x y m)⟩
  unfold SerialTransducer.normalizedRatio
  rw [ite_eq_left hs]
  unfold Transducer.ratio
  refine (ht.liminf_le_liminf_comp (u := _)).trans (le_of_eq ?_)
  congr 1
  funext t
  simp only [Function.comp_apply]
  rw [serial_boundary_run]
  cases M.config (input2 x y) t with
  | none => rfl
  | some c =>
      simp only [Option.map_some]
      unfold Transducer.ratioAt
      rw [show c.pos ⟨0, Nat.two_pos⟩ = c.pos 0 from rfl]
      by_cases hz : c.pos 0 = 0
      · simp only [boundary, rowConfig, ite_eq_left hz]
        exact ite_eq_left hz
      · simp only [boundary, rowConfig, ite_eq_right hz, hf, one_mul]

open Classical in
/-- Definitions 4–5: simultaneous reads can be serialized, preserving
the accepting slice and bounding the normalized output rate above by
the masked rate. No totality or productivity is assumed on other pairs. -/
theorem serialization_compiler_holds :
    ∀ (a : ℕ) (ha : 2 ≤ a) (M : Transducer a 2),
      Compressor M → ∀ x y : ℕ → Fin a, M.Accepts (input2 x y) →
        ∃ (q : ℕ) (S : SerialTransducer a a a (Fin q)),
          S.SliceCompressor ∧ S.Accepts x y ∧
            S.normalizedRatio ha ha x y ≤ M.ratio Nat.two_pos (input2 x y) := by
  intro a ha M hM x y h
  exact ⟨_,serialized M,serialized_compressor M hM,
    serial_accepts_of_mask M x y h,serialized_ratio ha M x y h⟩

end

end Agafonov.Becher.A3
