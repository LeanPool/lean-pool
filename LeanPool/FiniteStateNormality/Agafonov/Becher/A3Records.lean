/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3Coding
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch54RecordInjection
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Uniform records for serial slices

Álvarez, Becher and Carton, Finite-state independence and normal
sequences, JCSS 103 (2019), Theorem 1, converse coding implication.
A physical path is recorded by its endpoint, oracle word and output
word. An accepting continuation proves injectivity within each
fixed physical length. Uniform length headers give logarithmic cost.
-/

@[expose] public section



namespace Agafonov.Becher.A3

open scoped BigOperators

noncomputable section

/-- Theorem 1: the partial serial transition at a tagged input letter. -/
def recordTarget {a b d q : ℕ} (C : SerialTransducer a b d (Fin q))
    (p : Fin q) (c : Fin a ⊕ Fin b) : Option (Fin q) :=
  match C.driver.table p, c with
  | .inl f, .inl z => f z
  | .inr f, .inr z => f z
  | _, _ => none

/-- Theorem 1: a legal finite serial path with its physical word,
primary word, oracle word and accumulated output. -/
inductive RecordPath {a b d q : ℕ}
    (C : SerialTransducer a b d (Fin q)) (r : Fin q) :
    Fin q → List (Fin a ⊕ Fin b) → List (Fin a) → List (Fin b) → List (Fin d) → Prop
  | nil : RecordPath C r r [] [] [] []
  | left {p s : Fin q} {c : Fin a} {w : List (Fin a ⊕ Fin b)} {u : List (Fin a)} {v : List (Fin
    b)} {o : List (Fin d)}
      (he : recordTarget C p (.inl c) = some s)
      (tail : RecordPath C r s w u v o) :
      RecordPath C r p (.inl c :: w) (c :: u) v (C.emit p (.inl c) ++ o)
  | right {p s : Fin q} {c : Fin b} {w : List (Fin a ⊕ Fin b)} {u : List (Fin a)} {v : List (Fin
    b)} {o : List (Fin d)}
      (he : recordTarget C p (.inr c) = some s)
      (tail : RecordPath C r s w u v o) :
      RecordPath C r p (.inr c :: w) u (c :: v) (C.emit p (.inr c) ++ o)

private theorem record_path_append {a b d q : ℕ}
    {C : SerialTransducer a b d (Fin q)} {p r s : Fin q}
    {w w' : List (Fin a ⊕ Fin b)} {u u' : List (Fin a)} {v v' : List (Fin b)} {o o' : List (Fin d)}
    (h : RecordPath C r p w u v o) (h' : RecordPath C s r w' u' v' o') :
    RecordPath C s p (w ++ w') (u ++ u') (v ++ v') (o ++ o') := by
  induction h with
  | nil => exact h'
  | left he _ ih =>
      rw [List.append_assoc]
      exact .left he ih
  | right he _ ih =>
      rw [List.append_assoc]
      exact .right he ih

/-- Theorem 1: each physical transition consumes exactly one letter on one tape. -/
theorem record_path_length {a b d q : ℕ}
    {C : SerialTransducer a b d (Fin q)} {p r : Fin q}
    {w : List (Fin a ⊕ Fin b)} {u : List (Fin a)} {v : List (Fin b)} {o : List (Fin d)}
    (h : RecordPath C r p w u v o) : w.length = u.length + v.length := by
  induction h <;> simp_all <;> omega

/-- A transition in the completed table uses the scheduled tape. -/
theorem record_target_allowed {a b d q : ℕ}
    {C : SerialTransducer a b d (Fin q)} {p r : Fin q} {c : Fin a ⊕ Fin b}
    (h : C.driver.completeTable.target p c = some r) :
    C.driver.completeTable.allowed p c := by
  cases ht : C.driver.completeTable.table p <;> cases c <;>
    simp_all [CompleteDriver.target, CompleteDriver.allowed]

/-- On an enabled edge, the completion and partial table have the same target. -/
theorem record_target_partial {a b d q : ℕ}
    {C : SerialTransducer a b d (Fin q)} {p r : Fin q} {c : Fin a ⊕ Fin b}
    (h : C.driver.completeTable.target p c = some r)
    (he : codingEnabled C.driver p c) : recordTarget C p c = some r := by
  cases ht : C.driver.table p with
  | inl f =>
      cases c with
      | inl z =>
          cases hf : f z with
          | none => simp [codingEnabled, ht, hf] at he
          | some s =>
              simpa [recordTarget, CompleteDriver.target, SerialDriver.completeTable,
                ht, hf] using h
      | inr z => simp [codingEnabled, ht] at he
  | inr f =>
      cases c with
      | inl z => simp [codingEnabled, ht] at he
      | inr z =>
          cases hf : f z with
          | none => simp [codingEnabled, ht, hf] at he
          | some s =>
              simpa [recordTarget, CompleteDriver.target, SerialDriver.completeTable,
                ht, hf] using h

/-- Theorem 1: every physical word determines a valid path from an enabled closed-class state. -/
theorem record_class_word {a d q : ℕ}
    (C : SerialTransducer a a d (Fin q)) (K : Set (Fin q))
    (hK : C.driver.completeTable.ClosedClass K)
    (he : ∀ p ∈ K, ∀ c, C.driver.completeTable.allowed p c →
      codingEnabled C.driver p c)
    (p : Fin q) (hp : p ∈ K) (w : List (Fin a)) :
    ∃ r g u v o, r ∈ K ∧ RecordPath C r p g u v o ∧ g.map (Sum.elim id id) = w := by
  induction w generalizing p with
  | nil => exact ⟨p, [], [], [], [], hp, .nil, rfl⟩
  | cons c w ih =>
      cases ht : C.driver.completeTable.table p with
      | inl f =>
          have htar : C.driver.completeTable.target p (.inl c) = some (f c) := by
            simp [CompleteDriver.target, ht]
          have hmem := hK.2.2 p hp (f c) ⟨.inl c, htar⟩
          have hen := record_target_partial htar (he p hp _ (record_target_allowed htar))
          obtain ⟨r, g, u, v, o, hr, hpath, hw⟩ := ih (f c) hmem
          exact ⟨r, .inl c :: g, c :: u, v, C.emit p (.inl c) ++ o, hr, .left hen hpath,
            by simp [hw]⟩
      | inr f =>
          have htar : C.driver.completeTable.target p (.inr c) = some (f c) := by
            simp [CompleteDriver.target, ht]
          have hmem := hK.2.2 p hp (f c) ⟨.inr c, htar⟩
          have hen := record_target_partial htar (he p hp _ (record_target_allowed htar))
          obtain ⟨r, g, u, v, o, hr, hpath, hw⟩ := ih (f c) hmem
          exact ⟨r, .inr c :: g, u, c :: v, C.emit p (.inr c) ++ o, hr, .right hen hpath,
            by simp [hw]⟩

private theorem record_class_route {a b d q : ℕ}
    (C : SerialTransducer a b d (Fin q)) (K : Set (Fin q))
    (hK : C.driver.completeTable.ClosedClass K)
    (he : ∀ p ∈ K, ∀ c, C.driver.completeTable.allowed p c →
      codingEnabled C.driver p c)
    {p r : Fin q} (hp : p ∈ K) (hr : C.driver.completeTable.Reaches p r) :
    ∃ w u v o, RecordPath C r p w u v o := by
  induction hr with
  | refl => exact ⟨[], [], [], [], .nil⟩
  | @tail s t hreach hadj ih =>
      have hmem := C.driver.completeTable.closedClass_reaches_mem hK hp hreach
      obtain ⟨w, u, v, o, hpath⟩ := ih
      obtain ⟨c, hc⟩ := hadj
      have hen := record_target_partial hc (he s hmem c (record_target_allowed hc))
      cases c with
      | inl z =>
          have hstep : RecordPath C t s [.inl z] [z] [] (C.emit s (.inl z) ++ []) :=
            .left hen .nil
          exact ⟨_, _, _, _, record_path_append hpath hstep⟩
      | inr z =>
          have hstep : RecordPath C t s [.inr z] [] [z] (C.emit s (.inr z) ++ []) :=
            .right hen .nil
          exact ⟨_, _, _, _, record_path_append hpath hstep⟩

private theorem record_path_from_run {a b d q : ℕ}
    (C : SerialTransducer a b d (Fin q)) (x : ℕ → Fin a) (y : ℕ → Fin b)
    (t : ℕ) (c : WordConfig (Fin q) d) (hc : C.run x y t = some c) :
    ∃ w u v o, RecordPath C c.cursor.state C.driver.start w u v o := by
  induction t generalizing c with
  | zero =>
      have h : (⟨⟨C.driver.start, 0, 0⟩, []⟩ : WordConfig (Fin q) d) = c :=
        Option.some.inj hc
      subst c
      exact ⟨[], [], [], [], .nil⟩
  | succ t ih =>
      cases hb : C.run x y t with
      | none => simp [SerialTransducer.run, hb] at hc
      | some b =>
          have hn : C.next x y b = some c := by
            simpa [SerialTransducer.run, hb] using hc
          obtain ⟨w, u, v, o, hpath⟩ := ih b hb
          cases ht : C.driver.table b.cursor.state with
          | inl f =>
              cases hf : f (x b.cursor.left) with
              | none => simp [SerialTransducer.next, SerialDriver.next, ht, hf] at hn
              | some s =>
                  have hs : (⟨⟨s, b.cursor.left + 1, b.cursor.right⟩,
                      b.out ++ C.emit b.cursor.state (.inl (x b.cursor.left))⟩ :
                      WordConfig (Fin q) d) = c := by
                    simpa [SerialTransducer.next, SerialDriver.next,
                      SerialDriver.readLabel, ht, hf] using hn
                  subst c
                  have hstep : RecordPath C s b.cursor.state [.inl (x b.cursor.left)]
                      [x b.cursor.left] []
                      (C.emit b.cursor.state (.inl (x b.cursor.left)) ++ []) :=
                    .left (by simp [recordTarget, ht, hf]) .nil
                  exact ⟨_, _, _, _, record_path_append hpath hstep⟩
          | inr f =>
              cases hf : f (y b.cursor.right) with
              | none => simp [SerialTransducer.next, SerialDriver.next, ht, hf] at hn
              | some s =>
                  have hs : (⟨⟨s, b.cursor.left, b.cursor.right + 1⟩,
                      b.out ++ C.emit b.cursor.state (.inr (y b.cursor.right))⟩ :
                      WordConfig (Fin q) d) = c := by
                    simpa [SerialTransducer.next, SerialDriver.next,
                      SerialDriver.readLabel, ht, hf] using hn
                  subst c
                  have hstep : RecordPath C s b.cursor.state [.inr (y b.cursor.right)]
                      [] [y b.cursor.right]
                      (C.emit b.cursor.state (.inr (y b.cursor.right)) ++ []) :=
                    .right (by simp [recordTarget, ht, hf]) .nil
                  exact ⟨_, _, _, _, record_path_append hpath hstep⟩

private theorem record_word_unique {a b d q : ℕ}
    {C : SerialTransducer a b d (Fin q)} {p r : Fin q}
    {w : List (Fin a ⊕ Fin b)} {u : List (Fin a)} {v : List (Fin b)} {o : List (Fin d)}
    (h : RecordPath C r p w u v o) :
    ∀ {r' : Fin q} {w' : List (Fin a ⊕ Fin b)} {u' : List (Fin a)} {v' : List (Fin b)} {o' : List
      (Fin d)},
      RecordPath C r' p w' u' v' o' → u = u' → v = v' → w = w' := by
  induction h with
  | nil =>
      intro r' w' u' v' o' hp hu hv
      have hl := record_path_length hp
      have hw : w' = [] := by simpa [← hu, ← hv] using hl
      exact hw.symm
  | @left p s c w u v o he _ ih =>
      intro r' w' u' v' o' hp hu hv
      cases hp with
      | nil => simp at hu
      | left he' hp' =>
          obtain ⟨hc, hu'⟩ := List.cons.inj hu
          cases hc
          have hs := Option.some.inj (he.symm.trans he')
          cases hs
          exact congrArg (List.cons _) (ih hp' hu' hv)
      | right he' _ =>
          cases ht : C.driver.table p <;> simp [recordTarget, ht] at he he'
  | @right p s c w u v o he _ ih =>
      intro r' w' u' v' o' hp hu hv
      cases hp with
      | nil => simp at hv
      | left he' _ =>
          cases ht : C.driver.table p <;> simp [recordTarget, ht] at he he'
      | right he' hp' =>
          obtain ⟨hc, hv'⟩ := List.cons.inj hv
          cases hc
          have hs := Option.some.inj (he.symm.trans he')
          cases hs
          exact congrArg (List.cons _) (ih hp' hu hv')

private def recordTape {α : Type} : List α → (ℕ → α) → ℕ → α
  | [], z => z
  | c :: u, z => fun i => match i with
    | 0 => c
    | j + 1 => recordTape u z j

private theorem record_tape_drop {α : Type} (u : List α) (z : ℕ → α) (i : ℕ) :
    recordTape u z (u.length + i) = z i := by
  induction u with
  | nil => simp [recordTape]
  | cons c u ih =>
      change recordTape (c :: u) z (u.length + 1 + i) = z i
      rw [show u.length + 1 + i = (u.length + i) + 1 by omega]
      exact ih

private theorem record_tape_injective {α : Type} {u v : List α} (z : ℕ → α)
    (hl : u.length = v.length) (he : recordTape u z = recordTape v z) : u = v := by
  induction u generalizing v with
  | nil =>
      have hv : v = [] := List.length_eq_zero_iff.mp (by simpa using hl.symm)
      exact hv.symm
  | cons c u ih =>
      cases v with
      | nil => simp at hl
      | cons d v =>
          have hc : c = d := congrFun he 0
          have ht : recordTape u z = recordTape v z :=
            funext (fun i => congrFun he (i + 1))
          have hlen : u.length = v.length := by simpa using hl
          rw [hc, ih hlen ht]

private def recordRunFrom {a b d q : ℕ}
    (C : SerialTransducer a b d (Fin q)) (x : ℕ → Fin a) (y : ℕ → Fin b)
    (c : WordConfig (Fin q) d) : ℕ → Option (WordConfig (Fin q) d)
  | 0 => some c
  | n + 1 => (recordRunFrom C x y c n).bind (C.next x y)

private theorem record_run_start {a b d q : ℕ}
    (C : SerialTransducer a b d (Fin q)) (x : ℕ → Fin a) (y : ℕ → Fin b) (n : ℕ) :
    C.run x y n = recordRunFrom C x y ⟨⟨C.driver.start, 0, 0⟩, []⟩ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [SerialTransducer.run, recordRunFrom, ih]

private theorem record_run_cut {a b d q : ℕ}
    (C : SerialTransducer a b d (Fin q)) (x : ℕ → Fin a) (y : ℕ → Fin b) (t s : ℕ) :
    C.run x y (t + s) =
      (C.run x y t).bind (fun c => recordRunFrom C x y c s) := by
  induction s with
  | zero => cases C.run x y t <;> rfl
  | succ s ih =>
      change (C.run x y (t+s)).bind (C.next x y) =
        (C.run x y t).bind (fun c => (recordRunFrom C x y c s).bind (C.next x y))
      rw [ih]
      cases C.run x y t <;> rfl

private theorem record_run_first {a b d q : ℕ}
    (C : SerialTransducer a b d (Fin q)) (x : ℕ → Fin a) (y : ℕ → Fin b)
    (c : WordConfig (Fin q) d) (n : ℕ) :
    recordRunFrom C x y c (n+1) =
      (C.next x y c).bind (fun b => recordRunFrom C x y b n) := by
  induction n with
  | zero =>
      change C.next x y c = (C.next x y c).bind (fun b => some b)
      cases C.next x y c <;> rfl
  | succ n ih =>
      change (recordRunFrom C x y c (n+1)).bind (C.next x y) =
        (C.next x y c).bind (fun b => (recordRunFrom C x y b n).bind (C.next x y))
      rw [ih]
      cases C.next x y c <;> rfl

private theorem record_run_path {a b d q : ℕ}
    {C : SerialTransducer a b d (Fin q)} {p r : Fin q}
    {w : List (Fin a ⊕ Fin b)} {u : List (Fin a)} {v : List (Fin b)} {o : List (Fin d)}
    (h : RecordPath C r p w u v o)
    (x : ℕ → Fin a) (y : ℕ → Fin b)
    (X : ℕ → Fin a) (Y : ℕ → Fin b) (l k : ℕ) (out : List (Fin d))
    (hx : ∀ i, x (l + i) = recordTape u X i)
    (hy : ∀ i, y (k + i) = recordTape v Y i) :
    recordRunFrom C x y ⟨⟨p,l,k⟩,out⟩ w.length =
      some ⟨⟨r,l+u.length,k+v.length⟩,out++o⟩ := by
  induction h generalizing l k out with
  | nil => simp [recordRunFrom]
  | @left p s c w u v o he _ ih =>
      cases ht : C.driver.table p with
      | inl f =>
          have hf : f c = some s := by simpa [recordTarget, ht] using he
          have hc : x l = c := by simpa [recordTape] using hx 0
          have hn : C.next x y ⟨⟨p,l,k⟩,out⟩ =
              some ⟨⟨s,l+1,k⟩,out++C.emit p (.inl c)⟩ := by
            simp [SerialTransducer.next, SerialDriver.next, SerialDriver.readLabel, ht, hc, hf]
          have hx' (i : ℕ) : x (l+1+i) = recordTape u X i := by
            rw [show l+1+i = l+(i+1) by omega]
            exact hx (i+1)
          rw [List.length_cons, record_run_first, hn, Option.bind_some,
            ih (l+1) k (out++C.emit p (.inl c)) hx' hy]
          have hlen : l+1+u.length = l+(c::u).length := by
            rw [List.length_cons]
            omega
          exact congrArg₂
            (fun i z => (some ⟨⟨r,i,k+v.length⟩,z⟩ : Option (WordConfig (Fin q) d)))
            hlen (List.append_assoc out (C.emit p (.inl c)) o)
      | inr f => simp [recordTarget, ht] at he
  | @right p s c w u v o he _ ih =>
      cases ht : C.driver.table p with
      | inl f => simp [recordTarget, ht] at he
      | inr f =>
          have hf : f c = some s := by simpa [recordTarget, ht] using he
          have hc : y k = c := by simpa [recordTape] using hy 0
          have hn : C.next x y ⟨⟨p,l,k⟩,out⟩ =
              some ⟨⟨s,l,k+1⟩,out++C.emit p (.inr c)⟩ := by
            simp [SerialTransducer.next, SerialDriver.next, SerialDriver.readLabel, ht, hc, hf]
          have hy' (i : ℕ) : y (k+1+i) = recordTape v Y i := by
            rw [show k+1+i = k+(i+1) by omega]
            exact hy (i+1)
          rw [List.length_cons, record_run_first, hn, Option.bind_some,
            ih l (k+1) (out++C.emit p (.inr c)) hx hy']
          have hlen : k+1+v.length = k+(c::v).length := by
            rw [List.length_cons]
            omega
          exact congrArg₂
            (fun i z => (some ⟨⟨r,l+u.length,i⟩,z⟩ : Option (WordConfig (Fin q) d)))
            hlen (List.append_assoc out (C.emit p (.inr c)) o)

private def recordShift {d q : ℕ} (l k : ℕ) (out : List (Fin d))
    (c : WordConfig (Fin q) d) : WordConfig (Fin q) d :=
  ⟨⟨c.cursor.state, l+c.cursor.left, k+c.cursor.right⟩, out++c.out⟩

private theorem record_next_shift {a b d q : ℕ}
    (C : SerialTransducer a b d (Fin q)) (x : ℕ → Fin a) (y : ℕ → Fin b)
    (X : ℕ → Fin a) (Y : ℕ → Fin b)
    (l k : ℕ) (out : List (Fin d))
    (hx : ∀ i, x (l + i) = X i) (hy : ∀ i, y (k + i) = Y i)
    (c : WordConfig (Fin q) d) :
    C.next x y (recordShift l k out c) =
      (C.next X Y c).map (recordShift l k out) := by
  cases ht : C.driver.table c.cursor.state with
  | inl f =>
      cases hf : f (X c.cursor.left) with
      | none => simp [recordShift, SerialTransducer.next, SerialDriver.next, ht, hx, hf]
      | some s =>
          simp [recordShift, SerialTransducer.next, SerialDriver.next,
            SerialDriver.readLabel, ht, hx, hf, Nat.add_assoc, List.append_assoc]
  | inr f =>
      cases hf : f (Y c.cursor.right) with
      | none => simp [recordShift, SerialTransducer.next, SerialDriver.next, ht, hy, hf]
      | some s =>
          simp [recordShift, SerialTransducer.next, SerialDriver.next,
            SerialDriver.readLabel, ht, hy, hf, Nat.add_assoc, List.append_assoc]

private theorem record_run_shift {a b d q : ℕ}
    (C : SerialTransducer a b d (Fin q)) (x : ℕ → Fin a) (y : ℕ → Fin b)
    (X : ℕ → Fin a) (Y : ℕ → Fin b)
    (l k : ℕ) (out : List (Fin d)) (p : Fin q) (n : ℕ)
    (hx : ∀ i, x (l + i) = X i) (hy : ∀ i, y (k + i) = Y i) :
    recordRunFrom C x y ⟨⟨p,l,k⟩,out⟩ n =
      (recordRunFrom C X Y ⟨⟨p,0,0⟩,[]⟩ n).map (recordShift l k out) := by
  induction n with
  | zero => simp [recordRunFrom, recordShift]
  | succ n ih =>
      change (recordRunFrom C x y ⟨⟨p,l,k⟩,out⟩ n).bind (C.next x y) =
        ((recordRunFrom C X Y ⟨⟨p,0,0⟩,[]⟩ n).bind (C.next X Y)).map
          (recordShift l k out)
      rw [ih]
      cases recordRunFrom C X Y ⟨⟨p,0,0⟩,[]⟩ n with
      | none => rfl
      | some c => exact record_next_shift C x y X Y l k out hx hy c

private theorem record_some {α : Type} {o : Option α} (h : o.isSome) :
    ∃ c, o = some c := by
  cases o <;> simp_all

private theorem record_next_prefix {a b d q : ℕ}
    (C : SerialTransducer a b d (Fin q)) (x : ℕ → Fin a) (y : ℕ → Fin b)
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

private theorem record_run_prefix {a b d q : ℕ}
    (C : SerialTransducer a b d (Fin q)) (x : ℕ → Fin a) (y : ℕ → Fin b)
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
          exact (ih hm).trans (record_next_prefix C x y hn)

private theorem record_output_exists {a b d q : ℕ}
    (C : SerialTransducer a b d (Fin q)) (x : ℕ → Fin a) (y : ℕ → Fin b)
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
      · exact list_getElem_eq_of_prefix (record_run_prefix C x y hle hc hs) hi
      · exact (list_getElem_eq_of_prefix (record_run_prefix C x y hle hs hc) (hcfg i).2).symm
    simpa [prefixList, z, hj] using hv

private theorem record_common_suffix {a b d q : ℕ}
    (C : SerialTransducer a b d (Fin q)) (hC : C.SliceCompressor)
    (x x' : ℕ → Fin a) (y : ℕ → Fin b) (hacc : C.Accepts x y) (hacc' : C.Accepts x' y)
    (t t' : ℕ) (h : ∀ s, C.run x y (t + s) = C.run x' y (t' + s)) : x = x' := by
  obtain ⟨z,hz⟩ := record_output_exists C x y hacc
  refine hC x x' y z hz ⟨hacc',?_⟩
  intro s c hc
  obtain ⟨b,hb⟩ := record_some (hacc.1 (t+s))
  have hb' : C.run x' y (t'+s) = some b := (h s).symm.trans hb
  have hpre := record_run_prefix C x' y (by omega : s ≤ t'+s) hc hb'
  have he := hz.2 (t+s) b hb
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hi' : i < b.out.length := lt_of_lt_of_le hi hpre.length_le
    have he' := congrArg (fun l : List (Fin d) => l[i]?) he
    have hv : b.out[i] = z i := by simpa [prefixList, hi'] using he'
    simpa [prefixList, hj] using (list_getElem_eq_of_prefix hpre hi).trans hv

private theorem record_splice {a b d q : ℕ}
    (C : SerialTransducer a b d (Fin q)) (x : ℕ → Fin a) (y : ℕ → Fin b)
    (hacc : C.Accepts x y) (T : ℕ) (c : WordConfig (Fin q) d)
    (hc : C.run x y T =
      some c) {w : List (Fin a ⊕ Fin b)} {u : List (Fin a)} {v : List (Fin b)} {o : List (Fin d)}
    (h : RecordPath C c.cursor.state C.driver.start w u v o) :
    let X := fun i => x (c.cursor.left+i)
    let Y := fun i => y (c.cursor.right+i)
    let x' := recordTape u X
    let y' := recordTape v Y
    C.Accepts x' y' ∧ ∀ s,
      C.run x' y' (w.length+s) =
        (recordRunFrom C X Y ⟨⟨c.cursor.state,0,0⟩,[]⟩ s).map
          (recordShift u.length v.length o) := by
  let X (i : ℕ) := x (c.cursor.left+i)
  let Y (i : ℕ) := y (c.cursor.right+i)
  let x' := recordTape u X
  let y' := recordTape v Y
  let R := recordRunFrom C X Y ⟨⟨c.cursor.state,0,0⟩,[]⟩
  change C.Accepts x' y' ∧ ∀ s, C.run x' y' (w.length+s) =
    (R s).map (recordShift u.length v.length o)
  have hbase (s : ℕ) : C.run x y (T+s) =
      (R s).map (recordShift c.cursor.left c.cursor.right c.out) := by
    rw [record_run_cut, hc, Option.bind_some]
    exact record_run_shift C x y X Y c.cursor.left c.cursor.right c.out
      c.cursor.state s (fun _ => rfl) (fun _ => rfl)
  have hdefined (s : ℕ) : ∃ b, R s = some b := by
    have hs := hacc.1 (T+s)
    rw [hbase] at hs
    cases hr : R s with
    | none => simp [hr] at hs
    | some b => exact ⟨b,rfl⟩
  have hlarge (N : ℕ) : ∃ s b, R s = some b ∧
      N ≤ b.cursor.left ∧ N ≤ b.cursor.right ∧ N ≤ b.out.length := by
    obtain ⟨t,b,hb,hl,hr,ho⟩ :=
      hacc.2 (N+c.cursor.left+c.cursor.right+c.out.length+T+1)
    have hcons : b.cursor.left + b.cursor.right = t := by
      have he := Option.some.inj ((coding_run_eq C x y hacc.1 t).symm.trans hb)
      rw [← he]
      exact C.driver.completeTable.run_consumption x y t
    have ht : T ≤ t := by omega
    obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le ht
    rw [hs,hbase] at hb
    obtain ⟨z,hz⟩ := hdefined s
    rw [hz,Option.map_some] at hb
    have he := Option.some.inj hb
    rw [← he] at hl hr ho
    simp only [recordShift,List.length_append] at hl hr ho
    exact ⟨s,z,hz,by omega,by omega,by omega⟩
  have hcut : C.run x' y' w.length = some ⟨⟨c.cursor.state,u.length,v.length⟩,o⟩ := by
    rw [record_run_start]
    have hp := record_run_path h x' y' X Y 0 0 []
      (fun i => by simp [x']) (fun i => by simp [y'])
    simpa using hp
  have hs (s : ℕ) : C.run x' y' (w.length+s) =
      (R s).map (recordShift u.length v.length o) := by
    rw [record_run_cut,hcut,Option.bind_some]
    exact record_run_shift C x' y' X Y u.length v.length o c.cursor.state s
      (record_tape_drop u X) (record_tape_drop v Y)
  refine ⟨⟨?_,?_⟩,hs⟩
  · intro t
    by_cases ht : w.length ≤ t
    · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le ht
      obtain ⟨b,hb⟩ := hdefined s
      rw [hs,hb]
      rfl
    · obtain ⟨s,he⟩ := Nat.exists_eq_add_of_le (show t ≤ w.length by omega)
      cases hr : C.run x' y' t with
      | none =>
          rw [he,record_run_cut,hr] at hcut
          cases hcut
      | some b => rfl
  · intro N
    obtain ⟨s,b,hb,hl,hr,ho⟩ := hlarge N
    refine ⟨w.length+s,recordShift u.length v.length o b,?_,?_,?_,?_⟩
    · rw [hs,hb]
      rfl
    · change N ≤ u.length+b.cursor.left
      omega
    · change N ≤ v.length+b.cursor.right
      omega
    · change N ≤ (o++b.out).length
      rw [List.length_append]
      omega

/-- Theorem 1: equal endpoint, oracle word and output at equal physical lengths force equal
  physical words, by splicing an accepting continuation. -/
theorem record_collision {a b d q : ℕ}
    (C : SerialTransducer a b d (Fin q)) (hC : C.SliceCompressor)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (hacc : C.Accepts x y)
    (K : Set (Fin q)) (hK : C.driver.completeTable.ClosedClass K)
    (hentry : ∃ T, ∀ t ≥ T, (C.driver.completeTable.run x y t).state ∈ K)
    (he : ∀ p ∈ K, ∀ c, C.driver.completeTable.allowed p c →
      codingEnabled C.driver p c)
    {p r : Fin q} (hp : p ∈ K) (hr : r ∈ K)
    {w w' : List (Fin a ⊕ Fin b)} {u u' : List (Fin a)} {v : List (Fin b)} {o : List (Fin d)}
    (h : RecordPath C r p w u v o) (h' : RecordPath C r p w' u' v o)
    (hlen : w.length = w'.length) : w = w' ∧ u = u' := by
  obtain ⟨T,hT⟩ := hentry
  obtain ⟨c,hc⟩ := record_some (hacc.1 T)
  have hmem : c.cursor.state ∈ K := by
    have heq := Option.some.inj ((coding_run_eq C x y hacc.1 T).symm.trans hc)
    rw [← heq]
    exact hT T le_rfl
  obtain ⟨wA,uA,vA,oA,hA⟩ := record_path_from_run C x y T c hc
  obtain ⟨wP,uP,vP,oP,hP⟩ := record_class_route C K hK he hmem
    (hK.2.1 c.cursor.state hmem p hp)
  obtain ⟨wR,uR,vR,oR,hR⟩ := record_class_route C K hK he hr
    (hK.2.1 r hr c.cursor.state hmem)
  have hpref := record_path_append hA hP
  have hfull := record_path_append (record_path_append hpref h) hR
  have hfull' := record_path_append (record_path_append hpref h') hR
  have hu : u.length = u'.length := by
    have ha := record_path_length h
    have hb := record_path_length h'
    omega
  let X (i : ℕ) := x (c.cursor.left+i)
  let Y (i : ℕ) := y (c.cursor.right+i)
  let U := ((uA++uP)++u)++uR
  let U' := ((uA++uP)++u')++uR
  let V := ((vA++vP)++v)++vR
  let O := ((oA++oP)++o)++oR
  let W := ((wA++wP)++w)++wR
  let W' := ((wA++wP)++w')++wR
  let R := recordRunFrom C X Y ⟨⟨c.cursor.state,0,0⟩,[]⟩
  have hsplice : C.Accepts (recordTape U X) (recordTape V Y) ∧
      ∀ s, C.run (recordTape U X) (recordTape V Y) (W.length+s) =
        (R s).map (recordShift U.length V.length O) :=
    record_splice C x y hacc T c hc hfull
  have hsplice' : C.Accepts (recordTape U' X) (recordTape V Y) ∧
      ∀ s, C.run (recordTape U' X) (recordTape V Y) (W'.length+s) =
        (R s).map (recordShift U'.length V.length O) :=
    record_splice C x y hacc T c hc hfull'
  have hU : U.length = U'.length := by simp [U,U',hu]
  have hstreams := record_common_suffix C hC (recordTape U X) (recordTape U' X)
    (recordTape V Y) hsplice.1 hsplice'.1 W.length W'.length (fun s => by
      rw [hsplice.2 s,hsplice'.2 s,hU])
  have hwords := record_tape_injective X hU hstreams
  change ((uA++uP)++u)++uR = ((uA++uP)++u')++uR at hwords
  have hmid := (List.append_left_inj uR).mp hwords
  have heq := (List.append_right_inj (uA++uP)).mp hmid
  exact ⟨record_word_unique h h' heq rfl, heq⟩

private theorem record_score_left {a d q : ℕ}
    {C : SerialTransducer a a d (Fin q)} {p s : Fin q} {c : Fin a}
    (he : recordTarget C p (.inl c) = some s)
    (score : Fin q × (Fin a ⊕ Fin a) → ℝ) (w : List (Fin a)) :
    codingFiniteScore C.driver.completeTable score p (c::w) =
      score (p,.inl c) + codingFiniteScore C.driver.completeTable score s w := by
  cases ht : C.driver.table p with
  | inl f =>
      have hf : f c = some s := by simpa [recordTarget,ht] using he
      change score (p,(C.driver.completeTable.table p).elim
          (fun _ => .inl c) (fun _ => .inr c)) +
        codingFiniteScore C.driver.completeTable score
          ((C.driver.completeTable.table p).elim (fun g => g c) (fun g => g c)) w = _
      simp [SerialDriver.completeTable,ht,hf]
  | inr f => simp [recordTarget,ht] at he

private theorem record_score_right {a d q : ℕ}
    {C : SerialTransducer a a d (Fin q)} {p s : Fin q} {c : Fin a}
    (he : recordTarget C p (.inr c) = some s)
    (score : Fin q × (Fin a ⊕ Fin a) → ℝ) (w : List (Fin a)) :
    codingFiniteScore C.driver.completeTable score p (c::w) =
      score (p,.inr c) + codingFiniteScore C.driver.completeTable score s w := by
  cases ht : C.driver.table p with
  | inl f => simp [recordTarget,ht] at he
  | inr f =>
      have hf : f c = some s := by simpa [recordTarget,ht] using he
      change score (p,(C.driver.completeTable.table p).elim
          (fun _ => .inl c) (fun _ => .inr c)) +
        codingFiniteScore C.driver.completeTable score
          ((C.driver.completeTable.table p).elim (fun g => g c) (fun g => g c)) w = _
      simp [SerialDriver.completeTable,ht,hf]

/-- Theorem 1: the primary and output scores are the lengths of their respective finite path
  words. -/
theorem record_path_scores {a d q : ℕ}
    {C : SerialTransducer a a d (Fin q)} {p r : Fin q}
    {w : List (Fin a ⊕ Fin a)} {u v : List (Fin a)} {o : List (Fin d)}
    (h : RecordPath C r p w u v o) :
    codingFiniteScore C.driver.completeTable codingPrimaryScore p (w.map (Sum.elim id id)) =
      (u.length : ℝ) ∧
    codingFiniteScore C.driver.completeTable (codingOutputScore C) p (w.map (Sum.elim id id)) =
      (o.length : ℝ) := by
  induction h with
  | nil => simp [codingFiniteScore]
  | @left p s c w u v o he _ ih =>
      simp only [List.map_cons, Sum.elim_inl, id_eq]
      constructor
      · rw [record_score_left he,ih.1]
        change ((1 : ℕ) : ℝ) + (u.length : ℝ) = ((c::u).length : ℝ)
        simp [add_comm]
      · rw [record_score_left he,ih.2]
        change ((C.emit p (.inl c)).length : ℝ) + (o.length : ℝ) =
          ((C.emit p (.inl c) ++ o).length : ℝ)
        rw [List.length_append,Nat.cast_add]
  | @right p s c w u v o he _ ih =>
      simp only [List.map_cons, Sum.elim_inr, id_eq]
      constructor
      · rw [record_score_right he,ih.1]
        change ((0 : ℕ) : ℝ) + (u.length : ℝ) = (u.length : ℝ)
        simp
      · rw [record_score_right he,ih.2]
        change ((C.emit p (.inr c)).length : ℝ) + (o.length : ℝ) =
          ((C.emit p (.inr c) ++ o).length : ℝ)
        rw [List.length_append,Nat.cast_add]

/-- Theorem 1: the sum of all edge output lengths bounds every individual edge output length. -/
def recordBudget {a b d q : ℕ} (C : SerialTransducer a b d (Fin q)) : ℕ :=
  ∑ e : Fin q × (Fin a ⊕ Fin b), (C.emit e.1 e.2).length

private theorem record_budget_edge {a b d q : ℕ}
    (C : SerialTransducer a b d (Fin q)) (p : Fin q) (c : Fin a ⊕ Fin b) :
    (C.emit p c).length ≤ recordBudget C := by
  classical
  unfold recordBudget
  exact Finset.single_le_sum
    (f := fun e : Fin q × (Fin a ⊕ Fin b) => (C.emit e.1 e.2).length)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (p,c))

/-- Theorem 1: the finite output length is bounded by the number of transitions times the edge
  budget. -/
theorem record_output_bound {a b d q : ℕ}
    {C : SerialTransducer a b d (Fin q)} {p r : Fin q}
    {w : List (Fin a ⊕ Fin b)} {u : List (Fin a)} {v : List (Fin b)} {o : List (Fin d)}
    (h : RecordPath C r p w u v o) : o.length ≤ w.length * recordBudget C := by
  induction h with
  | nil => simp
  | @left p s c w u v o he _ ih =>
      have hb := record_budget_edge C p (.inl c)
      rw [List.length_append,List.length_cons,Nat.add_mul,one_mul]
      omega
  | @right p s c w u v o he _ ih =>
      have hb := record_budget_edge C p (.inr c)
      rw [List.length_append,List.length_cons,Nat.add_mul,one_mul]
      omega

end
end Agafonov.Becher.A3
