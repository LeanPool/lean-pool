/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3Statements
public import Mathlib.Tactic.FinCases

/-!
# Serial compression with a common output alphabet

Álvarez, Becher and Carton (2019), Definitions 3–5.
A serial machine with the same alphabet on all three tapes
is a mask machine with singleton masks. The finite computation
is preserved exactly, including undefined transitions.
-/

@[expose] public section



namespace Agafonov.Becher.A3

open Filter
open scoped ENNReal

open Classical in
/-- The single tape read by the serial table at a given state. -/
def serialMaskTape {a q : ℕ} (M : SerialTransducer a a a (Fin q))
    (p : Fin q) : Fin 2 :=
  match M.driver.table p with
  | .inl _ => 0
  | .inr _ => 1

open Classical in
/-- Encode a serial transition in the common-alphabet mask model. -/
def serialMaskTransition {a q : ℕ} (M : SerialTransducer a a a (Fin q))
    (p : Fin q) (c : Fin a) : Option (Fin q × List (Fin a)) :=
  match M.driver.table p with
  | .inl f => (f c).map (fun r => (r,M.emit p (.inl c)))
  | .inr f => (f c).map (fun r => (r,M.emit p (.inr c)))

open Classical in
/-- Each serial row is represented by the singleton read mask
of its chosen tape, with precisely the same transition and output. -/
def serialMaskMachine {a q : ℕ} (M : SerialTransducer a a a (Fin q)) :
    Transducer a 2 where
  size := q
  start := M.driver.start
  mask := fun p => {serialMaskTape M p}
  step := fun p v => serialMaskTransition M p
    (v ⟨serialMaskTape M p,Finset.mem_singleton_self _⟩)
  mask_nonempty := fun p _ _ => ⟨serialMaskTape M p,Finset.mem_singleton_self _⟩

open Classical in
/-- The two absolute cursor coordinates and the output word are
unchanged by encoding a serial configuration as a mask configuration. -/
def serialMaskConfig {a q : ℕ} (M : SerialTransducer a a a (Fin q))
    (c : WordConfig (Fin q) a) : Config (serialMaskMachine M) :=
  ⟨c.cursor.state,![c.cursor.left,c.cursor.right],c.out⟩

open Classical in
/-- Explicit branch equations reduce the scheduled row before splitting
the option-valued successor. This preserves failed as well as successful
reads (Álvarez, Becher and Carton, Definitions 4–5). -/
private theorem serial_next_left_eq {a q : ℕ}
    (M : SerialTransducer a a a (Fin q)) (x y : ℕ → Fin a)
    (c : WordConfig (Fin q) a) (f : Fin a → Option (Fin q))
    (ht : M.driver.table c.cursor.state = Sum.inl f) :
    M.next x y c =
      (f (x c.cursor.left)).map
        (fun r => ⟨⟨r,c.cursor.left+1,c.cursor.right⟩,
          c.out ++ M.emit c.cursor.state (.inl (x c.cursor.left))⟩) := by
  unfold SerialTransducer.next SerialDriver.next SerialDriver.readLabel
  rw [ht]
  change ((f (x c.cursor.left)).map
    (fun r => (⟨r,c.cursor.left+1,c.cursor.right⟩ : Cursors (Fin q)))).map
      (fun v => (⟨v,c.out ++ M.emit c.cursor.state (.inl (x c.cursor.left))⟩ :
        WordConfig (Fin q) a)) = _
  cases f (x c.cursor.left) <;> rfl

open Classical in
private theorem serial_next_right_eq {a q : ℕ}
    (M : SerialTransducer a a a (Fin q)) (x y : ℕ → Fin a)
    (c : WordConfig (Fin q) a) (f : Fin a → Option (Fin q))
    (ht : M.driver.table c.cursor.state = Sum.inr f) :
    M.next x y c =
      (f (y c.cursor.right)).map
        (fun r => ⟨⟨r,c.cursor.left,c.cursor.right+1⟩,
          c.out ++ M.emit c.cursor.state (.inr (y c.cursor.right))⟩) := by
  unfold SerialTransducer.next SerialDriver.next SerialDriver.readLabel
  rw [ht]
  change ((f (y c.cursor.right)).map
    (fun r => (⟨r,c.cursor.left,c.cursor.right+1⟩ : Cursors (Fin q)))).map
      (fun v => (⟨v,c.out ++ M.emit c.cursor.state (.inr (y c.cursor.right))⟩ :
        WordConfig (Fin q) a)) = _
  cases f (y c.cursor.right) <;> rfl

open Classical in
private theorem serialMask_next_left {a q : ℕ}
    (M : SerialTransducer a a a (Fin q)) (x y : ℕ → Fin a)
    (c : WordConfig (Fin q) a) (f : Fin a → Option (Fin q))
    (ht : M.driver.table c.cursor.state = Sum.inl f) :
    (serialMaskMachine M).next (input2 x y) (serialMaskConfig M c) =
      (M.next x y c).map (serialMaskConfig M) := by
  have htape : serialMaskTape M c.cursor.state = 0 := by
    unfold serialMaskTape
    rw [ht]
  have htable :
      (serialMaskMachine M).step (serialMaskConfig M c).state
        (fun i => input2 x y i.val ((serialMaskConfig M c).pos i.val)) =
      (f (x c.cursor.left)).map (fun r => (r,M.emit c.cursor.state (.inl (x c.cursor.left)))) := by
    change serialMaskTransition M c.cursor.state
      (input2 x y (serialMaskTape M c.cursor.state)
        ((serialMaskConfig M c).pos (serialMaskTape M c.cursor.state))) = _
    rw [htape]
    change serialMaskTransition M c.cursor.state (x c.cursor.left) = _
    unfold serialMaskTransition
    rw [ht]
  have hserial := serial_next_left_eq M x y c f ht
  have hmask : (serialMaskMachine M).mask (serialMaskConfig M c).state =
      ({0} : Finset (Fin 2)) := by
    change {serialMaskTape M c.cursor.state} = _
    rw [htape]
  unfold Transducer.next
  rw [htable,hserial]
  cases hs : f (x c.cursor.left) with
  | none => rfl
  | some r =>
      have hp :
          (fun j : Fin 2 => if j ∈ (serialMaskMachine M).mask (serialMaskConfig M c).state
            then (serialMaskConfig M c).pos j+1 else (serialMaskConfig M c).pos j) =
          ![c.cursor.left+1,c.cursor.right] := by
        rw [hmask]
        funext j
        fin_cases j <;> simp [serialMaskConfig]
      change some (⟨r,(fun j : Fin 2 =>
          if j ∈ (serialMaskMachine M).mask (serialMaskConfig M c).state
          then (serialMaskConfig M c).pos j+1 else (serialMaskConfig M c).pos j),
        c.out ++ M.emit c.cursor.state (.inl (x c.cursor.left))⟩ :
        Config (serialMaskMachine M)) =
        some ⟨r,![c.cursor.left+1,c.cursor.right],
          c.out ++ M.emit c.cursor.state (.inl (x c.cursor.left))⟩
      exact congrArg some (congrArg
        (fun p => (⟨r,p,c.out ++ M.emit c.cursor.state (.inl (x c.cursor.left))⟩ :
          Config (serialMaskMachine M))) hp)

open Classical in
private theorem serialMask_next_right {a q : ℕ}
    (M : SerialTransducer a a a (Fin q)) (x y : ℕ → Fin a)
    (c : WordConfig (Fin q) a) (f : Fin a → Option (Fin q))
    (ht : M.driver.table c.cursor.state = Sum.inr f) :
    (serialMaskMachine M).next (input2 x y) (serialMaskConfig M c) =
      (M.next x y c).map (serialMaskConfig M) := by
  have htape : serialMaskTape M c.cursor.state = 1 := by
    unfold serialMaskTape
    rw [ht]
  have htable :
      (serialMaskMachine M).step (serialMaskConfig M c).state
        (fun i => input2 x y i.val ((serialMaskConfig M c).pos i.val)) =
      (f (y c.cursor.right)).map (fun r => (r,M.emit c.cursor.state (.inr (y c.cursor.right)))) :=
        by
    change serialMaskTransition M c.cursor.state
      (input2 x y (serialMaskTape M c.cursor.state)
        ((serialMaskConfig M c).pos (serialMaskTape M c.cursor.state))) = _
    rw [htape]
    change serialMaskTransition M c.cursor.state (y c.cursor.right) = _
    unfold serialMaskTransition
    rw [ht]
  have hserial := serial_next_right_eq M x y c f ht
  have hmask : (serialMaskMachine M).mask (serialMaskConfig M c).state =
      ({1} : Finset (Fin 2)) := by
    change {serialMaskTape M c.cursor.state} = _
    rw [htape]
  unfold Transducer.next
  rw [htable,hserial]
  cases hs : f (y c.cursor.right) with
  | none => rfl
  | some r =>
      have hp :
          (fun j : Fin 2 => if j ∈ (serialMaskMachine M).mask (serialMaskConfig M c).state
            then (serialMaskConfig M c).pos j+1 else (serialMaskConfig M c).pos j) =
          ![c.cursor.left,c.cursor.right+1] := by
        rw [hmask]
        funext j
        fin_cases j <;> simp [serialMaskConfig]
      change some (⟨r,(fun j : Fin 2 =>
          if j ∈ (serialMaskMachine M).mask (serialMaskConfig M c).state
          then (serialMaskConfig M c).pos j+1 else (serialMaskConfig M c).pos j),
        c.out ++ M.emit c.cursor.state (.inr (y c.cursor.right))⟩ :
        Config (serialMaskMachine M)) =
        some ⟨r,![c.cursor.left,c.cursor.right+1],
          c.out ++ M.emit c.cursor.state (.inr (y c.cursor.right))⟩
      exact congrArg some (congrArg
        (fun p => (⟨r,p,c.out ++ M.emit c.cursor.state (.inr (y c.cursor.right))⟩ :
          Config (serialMaskMachine M))) hp)

open Classical in
/-- Definitions 4–5: one actual serial step, including a possible failed read, is
exactly the corresponding masked step. -/
theorem serialMask_next {a q : ℕ}
    (M : SerialTransducer a a a (Fin q)) (x y : ℕ → Fin a)
    (c : WordConfig (Fin q) a) :
    (serialMaskMachine M).next (input2 x y) (serialMaskConfig M c) =
      (M.next x y c).map (serialMaskConfig M) := by
  cases ht : M.driver.table c.cursor.state with
  | inl f => exact serialMask_next_left M x y c f ht
  | inr f => exact serialMask_next_right M x y c f ht

open Classical in
/-- Definitions 4–5: at every finite time, the two computations have the same
control, cursor coordinates and output, or are both undefined. -/
theorem serialMask_run {a q : ℕ}
    (M : SerialTransducer a a a (Fin q)) (x y : ℕ → Fin a) (t : ℕ) :
    (serialMaskMachine M).config (input2 x y) t =
      (M.run x y t).map (serialMaskConfig M) := by
  induction t with
  | zero =>
      change some (⟨M.driver.start,fun _ => 0,[]⟩ : Config (serialMaskMachine M)) =
        some ⟨M.driver.start,![0,0],[]⟩
      have hp : (fun _ : Fin 2 => (0 : ℕ)) = ![0,0] := by
        funext j
        fin_cases j <;> rfl
      exact congrArg some (congrArg
        (fun p => (⟨M.driver.start,p,[]⟩ : Config (serialMaskMachine M))) hp)
  | succ t ih =>
      rw [Transducer.config,SerialTransducer.run,ih]
      cases M.run x y t with
      | none => rfl
      | some c => exact serialMask_next M x y c

open Classical in
private theorem serialRun_step_mono {a q : ℕ}
    (M : SerialTransducer a a a (Fin q)) (x y : ℕ → Fin a)
    {c d : WordConfig (Fin q) a} (h : M.next x y c = some d) :
    c.cursor.left ≤ d.cursor.left ∧ c.cursor.right ≤ d.cursor.right ∧
      c.out.length ≤ d.out.length := by
  cases ht : M.driver.table c.cursor.state with
  | inl f =>
      cases hs : f (x c.cursor.left) with
      | none =>
          rw [serial_next_left_eq M x y c f ht, hs] at h
          cases h
      | some r =>
          rw [serial_next_left_eq M x y c f ht, hs] at h
          have he : (⟨⟨r,c.cursor.left+1,c.cursor.right⟩,
              c.out ++ M.emit c.cursor.state (.inl (x c.cursor.left))⟩ :
                WordConfig (Fin q) a) = d := Option.some.inj h
          subst d
          exact ⟨Nat.le_succ _,le_rfl,by rw [List.length_append]; omega⟩
  | inr f =>
      cases hs : f (y c.cursor.right) with
      | none =>
          rw [serial_next_right_eq M x y c f ht, hs] at h
          cases h
      | some r =>
          rw [serial_next_right_eq M x y c f ht, hs] at h
          have he : (⟨⟨r,c.cursor.left,c.cursor.right+1⟩,
              c.out ++ M.emit c.cursor.state (.inr (y c.cursor.right))⟩ :
                WordConfig (Fin q) a) = d := Option.some.inj h
          subst d
          exact ⟨le_rfl,Nat.le_succ _,by rw [List.length_append]; omega⟩

open Classical in
private theorem serialRun_mono_add {a q : ℕ}
    (M : SerialTransducer a a a (Fin q)) (x y : ℕ → Fin a)
    {t s : ℕ} {c d : WordConfig (Fin q) a}
    (hc : M.run x y t = some c) (hd : M.run x y (t + s) = some d) :
    c.cursor.left ≤ d.cursor.left ∧ c.cursor.right ≤ d.cursor.right ∧
      c.out.length ≤ d.out.length := by
  induction s generalizing d with
  | zero =>
      have he : c = d := Option.some.inj (hc.symm.trans hd)
      subst d
      exact ⟨le_rfl,le_rfl,le_rfl⟩
  | succ s ih =>
      change (M.run x y (t+s)).bind (M.next x y) = some d at hd
      cases hm : M.run x y (t+s) with
      | none => rw [hm] at hd; cases hd
      | some e =>
          rw [hm] at hd
          have hn : M.next x y e = some d := hd
          obtain ⟨hl,hr,ho⟩ := ih hm
          obtain ⟨hl',hr',ho'⟩ := serialRun_step_mono M x y hn
          exact ⟨hl.trans hl',hr.trans hr',ho.trans ho'⟩

open Classical in
private theorem serialRun_mono {a q : ℕ}
    (M : SerialTransducer a a a (Fin q)) (x y : ℕ → Fin a)
    {t u : ℕ} {c d : WordConfig (Fin q) a} (ht : t ≤ u)
    (hc : M.run x y t = some c) (hd : M.run x y u = some d) :
    c.cursor.left ≤ d.cursor.left ∧ c.cursor.right ≤ d.cursor.right ∧
      c.out.length ≤ d.out.length := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le ht
  exact serialRun_mono_add M x y hc hd

open Classical in
private theorem serialMask_some {a q : ℕ}
    (M : SerialTransducer a a a (Fin q)) (x y : ℕ → Fin a) (t : ℕ)
    {d : Config (serialMaskMachine M)}
    (hd : (serialMaskMachine M).config (input2 x y) t = some d) :
    ∃ c, M.run x y t = some c ∧ serialMaskConfig M c = d := by
  rw [serialMask_run] at hd
  cases h : M.run x y t with
  | none => rw [h] at hd; cases hd
  | some c =>
      rw [h] at hd
      exact ⟨c,rfl,Option.some.inj hd⟩

open Classical in
/-- Definitions 4–5: the separate unboundedness tests for the mask model are
equivalent to the common-cutoff test for the serial model, since
all three consumed or emitted lengths are monotone. -/
theorem serialMask_accepts {a q : ℕ}
    (M : SerialTransducer a a a (Fin q)) (x y : ℕ → Fin a) :
    (serialMaskMachine M).Accepts (input2 x y) ↔ M.Accepts x y := by
  constructor
  · intro h
    have hdefined (t : ℕ) : ∃ c, M.run x y t = some c := by
      have ht := h.1 t
      rw [serialMask_run] at ht
      cases he : M.run x y t with
      | none => rw [he] at ht; cases ht
      | some c => exact ⟨c,rfl⟩
    refine ⟨?_,?_⟩
    · intro t
      obtain ⟨c,hc⟩ := hdefined t
      rw [hc]; rfl
    · intro N
      obtain ⟨tl,cl,hcl,hl⟩ := h.2.1 0 N
      obtain ⟨tr,cr,hcr,hr⟩ := h.2.1 1 N
      obtain ⟨tout,co,hco,ho⟩ := h.2.2 N
      obtain ⟨u,hu,heu⟩ := serialMask_some M x y tl hcl
      obtain ⟨v,hv,hev⟩ := serialMask_some M x y tr hcr
      obtain ⟨e,he,hee⟩ := serialMask_some M x y tout hco
      rw [← heu] at hl
      rw [← hev] at hr
      rw [← hee] at ho
      change N ≤ u.cursor.left at hl
      change N ≤ v.cursor.right at hr
      change N ≤ e.out.length at ho
      let T := max (max tl tr) tout
      obtain ⟨d,hd⟩ := hdefined T
      have hlt : tl≤T := (le_max_left tl tr).trans (le_max_left (max tl tr) tout)
      have hrt : tr≤T := (le_max_right tl tr).trans (le_max_left (max tl tr) tout)
      have hot : tout≤T := le_max_right (max tl tr) tout
      exact ⟨T,d,hd,hl.trans (serialRun_mono M x y hlt hu hd).1,
        hr.trans (serialRun_mono M x y hrt hv hd).2.1,
        ho.trans (serialRun_mono M x y hot he hd).2.2⟩
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro t
      have ht := h.1 t
      rw [serialMask_run]
      cases he : M.run x y t with
      | none => rw [he] at ht; cases ht
      | some c => rfl
    · intro j N
      obtain ⟨t,c,hc,hl,hr,_⟩ := h.2 N
      refine ⟨t,serialMaskConfig M c,?_,?_⟩
      · simp only [serialMask_run,hc,Option.map_some]
      · fin_cases j
        · exact hl
        · exact hr
    · intro N
      obtain ⟨t,c,hc,_,_,ho⟩ := h.2 N
      exact ⟨t,serialMaskConfig M c,by simp only [serialMask_run,hc,Option.map_some],ho⟩

open Classical in
/-- Definitions 4–5: accepted output streams coincide, not merely output lengths. -/
theorem serialMask_computes {a q : ℕ}
    (M : SerialTransducer a a a (Fin q)) (x y z : ℕ → Fin a) :
    (serialMaskMachine M).Computes (input2 x y) z ↔ M.Computes x y z := by
  constructor
  · intro h
    refine ⟨(serialMask_accepts M x y).mp h.1,?_⟩
    intro t c hc
    exact h.2 t (serialMaskConfig M c) (by simp only [serialMask_run,hc,Option.map_some])
  · intro h
    refine ⟨(serialMask_accepts M x y).mpr h.1,?_⟩
    intro t d hd
    obtain ⟨c,hc,he⟩ := serialMask_some M x y t hd
    rw [← he]
    exact h.2 t c hc

open Classical in
/-- Definitions 4–5: slice injection is preserved for every fixed oracle. -/
theorem serialMask_compressor {a q : ℕ}
    (M : SerialTransducer a a a (Fin q)) (hM : M.SliceCompressor) :
    Compressor (serialMaskMachine M) := by
  intro x x' y z hx hx'
  exact hM x x' y z ((serialMask_computes M x y z).mp hx)
    ((serialMask_computes M x' y z).mp hx')

open Classical in
/-- Definitions 4–5: in the common output alphabet the normalization factor is
one; the exact finite simulation therefore preserves the liminf. -/
theorem serialMask_ratio {a q : ℕ} (ha : 2 ≤ a)
    (M : SerialTransducer a a a (Fin q)) (x y : ℕ → Fin a)
    (h : M.Accepts x y) :
    M.normalizedRatio ha ha x y =
      (serialMaskMachine M).ratio Nat.two_pos (input2 x y) := by
  have haR : (1 : ℝ) < a := by exact_mod_cast (show 1<a by omega)
  have hlog := ne_of_gt (Real.log_pos haR)
  have hfactor : ENNReal.ofReal (Real.log (a : ℝ) / Real.log (a : ℝ)) = 1 := by
    rw [div_self hlog,ENNReal.ofReal_one]
  unfold SerialTransducer.normalizedRatio
  rw [ite_eq_left h]
  unfold Transducer.ratio
  apply Filter.liminf_congr
  apply Filter.Eventually.of_forall
  intro t
  rw [serialMask_run]
  cases M.run x y t with
  | none => rfl
  | some c =>
      change (if c.cursor.left=0 then 0 else
        ENNReal.ofReal (Real.log (a : ℝ) / Real.log (a : ℝ)) *
          ((c.out.length : ℝ≥0∞)/(c.cursor.left : ℝ≥0∞))) =
        (if c.cursor.left=0 then 0 else
          ((c.out.length : ℝ≥0∞)/(c.cursor.left : ℝ≥0∞)))
      rw [hfactor,one_mul]

open Classical in
/-- Definitions 4–5: every common-alphabet serial compressor is a candidate for
the existing conditional compression infimum. -/
theorem rhoCond_le_serial_common {a q : ℕ} (ha : 2 ≤ a)
    (M : SerialTransducer a a a (Fin q)) (x y : ℕ → Fin a)
    (hM : M.SliceCompressor) (h : M.Accepts x y) :
    rhoCond x y ≤ M.normalizedRatio ha ha x y := by
  rw [serialMask_ratio ha M x y h]
  unfold rhoCond
  apply iInf_le_of_le (serialMaskMachine M)
  apply iInf_le_of_le (serialMask_compressor M hM)
  exact iInf_le _ ((serialMask_accepts M x y).mpr h)

open Classical in
/-- Definitions 4–5: every accepted serial compressor, including
a common-output-alphabet one, is a candidate in the typed infimum. -/
theorem serialRhoCond_le_serial_candidate {a d q : ℕ} (ha : 2 ≤ a)
    (hd : 2 ≤ d) (M : SerialTransducer a a d (Fin q))
    (x y : ℕ → Fin a) (hM : M.SliceCompressor) (h : M.Accepts x y) :
    serialRhoCond ha ha x y ≤ M.normalizedRatio ha hd x y := by
  unfold serialRhoCond
  apply iInf_le_of_le d
  apply iInf_le_of_le hd
  apply iInf_le_of_le q
  apply iInf_le_of_le M
  apply iInf_le_of_le hM
  exact iInf_le _ h

open Classical in
/-- Definitions 4–5: common-output serial-to-mask simulation proves the
infimum equality after the two missing compiler contracts. Serialization
needs only an upper rate bound, and output recoding only arbitrarily
close strict upper approximations, not preservation of every cutoff. -/
theorem commonSerialRatioStatement_of_compilers
    (hserialize : ∀ (a : ℕ) (ha : 2 ≤ a) (M : Transducer a 2),
      Compressor M → ∀ x y : ℕ → Fin a, M.Accepts (input2 x y) →
        ∃ (q : ℕ) (S : SerialTransducer a a a (Fin q)),
          S.SliceCompressor ∧ S.Accepts x y ∧
            S.normalizedRatio ha ha x y ≤ M.ratio Nat.two_pos (input2 x y))
    (hrecode : ∀ (a d q : ℕ) (ha : 2 ≤ a) (hd : 2 ≤ d)
      (M : SerialTransducer a a d (Fin q)), M.SliceCompressor →
      ∀ x y : ℕ → Fin a, M.Accepts x y → ∀ t : ℝ≥0∞,
        M.normalizedRatio ha hd x y < t →
        ∃ (r : ℕ) (S : SerialTransducer a a a (Fin r)),
          S.SliceCompressor ∧ S.Accepts x y ∧ S.normalizedRatio ha ha x y < t) :
    commonSerialRatioStatement := by
  intro a ha x y
  apply le_antisymm
  · unfold rhoCond
    refine le_iInf (fun M => le_iInf (fun hM => le_iInf (fun h => ?_)))
    obtain ⟨q,S,hS,hacc,hr⟩ := hserialize a ha M hM x y h
    exact (serialRhoCond_le_serial_candidate ha ha S x y hS hacc).trans hr
  · unfold serialRhoCond
    refine le_iInf (fun d => le_iInf (fun hd => le_iInf (fun q =>
      le_iInf (fun M => le_iInf (fun hM => le_iInf (fun h => ?_))))))
    by_contra hnot
    have hlt : M.normalizedRatio ha hd x y < rhoCond x y := lt_of_not_ge hnot
    obtain ⟨r,S,hS,hacc,hr⟩ := hrecode a d q ha hd M hM x y h (rhoCond x y) hlt
    exact (not_lt_of_ge (rhoCond_le_serial_common ha S x y hS hacc)) hr

end Agafonov.Becher.A3
