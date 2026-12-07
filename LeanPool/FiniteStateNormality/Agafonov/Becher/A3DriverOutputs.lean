/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3Balance
public import LeanPool.FiniteStateNormality.Agafonov.AgafonovTheorem
public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.SelectorNormalRuns

/-!
# Complete copying schedules and ordinary selections

Álvarez, Becher and Carton (2019), Theorem 1, Definitions 11–12.
A partial accepted serial transducer can be completed on its unused
table entries. Its output is then an ordinary state-only selection
of the complete copying emission. The completion asserts nothing
about acceptance of other inputs.
-/

@[expose] public section



namespace Agafonov.Becher.A3

namespace CompleteDriver

variable {a : ℕ} {Q : Type}

/-- The copying emission can be read by an ordinary selector that
replays the controller and chooses from its pre-read state. -/
def emissionSelector (M : CompleteDriver a a Q) (keep : Q → Bool) :
    Agafonov.Selector (Fin a) Q where
  start := M.start
  keep := keep
  step p c := (M.table p).elim (fun f => f c) (fun f => f c)

theorem emissionSelector_run (M : CompleteDriver a a Q) (keep : Q → Bool)
    (x y : ℕ → Fin a) (t : ℕ) :
    (M.emissionSelector keep).run M.start (prefixList (M.emission x y) t) =
      (M.run x y t).state := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [prefix_add,Selector.run_append,ih]
      change (M.emissionSelector keep).step (M.run x y t).state (M.emission x y t) =
        (M.next x y (M.run x y t)).state
      cases h : M.table (M.run x y t).state <;>
        simp [emissionSelector,emission,readLabel,next,h]

theorem emissionSelector_select_succ (M : CompleteDriver a a Q) (keep : Q → Bool)
    (x y : ℕ → Fin a) (t : ℕ) :
    (M.emissionSelector keep).select M.start (prefixList (M.emission x y) (t+1)) =
      (M.emissionSelector keep).select M.start (prefixList (M.emission x y) t) ++
        (if keep (M.run x y t).state then [M.emission x y t] else []) := by
  calc
    _ = (M.emissionSelector keep).select M.start (prefixList (M.emission x y) t) ++
        (M.emissionSelector keep).select (M.run x y t).state
          (prefixList (fun i => M.emission x y (t + i)) 1) := by
      rw [prefix_add,Selector.select_append,emissionSelector_run]
    _ = _ := rfl

/-- Exchanging the tapes exchanges the table tags, not the symbols. -/
def exchange {b : ℕ} (M : CompleteDriver a b Q) : CompleteDriver b a Q where
  start := M.start
  table p := (M.table p).swap

/-- Exchange left and right read counts while retaining the control state. -/
def exchangeCursor (c : Cursors Q) : Cursors Q :=
  ⟨c.state,c.right,c.left⟩

private theorem exchange_next {b : ℕ} (M : CompleteDriver a b Q)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (c : Cursors Q) :
    M.exchange.next y x (exchangeCursor c) = exchangeCursor (M.next x y c) := by
  cases h : M.table c.state <;> simp [exchange,exchangeCursor,next,h,Sum.swap]

theorem exchange_run {b : ℕ} (M : CompleteDriver a b Q) (x : ℕ → Fin a) (y : ℕ → Fin b) (t : ℕ) :
    M.exchange.run y x t = exchangeCursor (M.run x y t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      change M.exchange.next y x (M.exchange.run y x t) =
        exchangeCursor (M.next x y (M.run x y t))
      rw [ih,exchange_next]

theorem exchange_emission (M : CompleteDriver a a Q) (x y : ℕ → Fin a) :
    M.exchange.emission y x = M.emission x y := by
  funext t
  unfold emission
  rw [exchange_run]
  cases h : M.table (M.run x y t).state <;>
    simp [exchange,exchangeCursor,readLabel,h,Sum.swap]

/-- Swapping the tapes preserves the label and state count discrepancy
when the edge tag is also swapped. -/
theorem exchange_discrepancy {b : ℕ} (M : CompleteDriver a b Q)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (p : Q) (c : Fin a ⊕ Fin b) (t : ℕ) :
    M.exchange.edgeFrequency y x p c.swap t -
        M.exchange.stateFrequency y x p t / (M.exchange.degree p : ℝ) =
      M.edgeFrequency x y p c t - M.stateFrequency x y p t / (M.degree p : ℝ) := by
  classical
  have hdegree : M.exchange.degree p = M.degree p := by
    cases ht : M.table p <;> simp [degree,exchange,ht,Sum.swap]
  have hs (t : ℕ) : M.exchange.stateFrequency y x p t = M.stateFrequency x y p t := by
    unfold stateFrequency
    apply congrArg (fun n : ℕ => (n : ℝ)/(t : ℝ))
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter,exchange_run,exchangeCursor]
  have he (t : ℕ) : M.exchange.edgeFrequency y x p c.swap t = M.edgeFrequency x y p c t := by
    unfold edgeFrequency
    apply congrArg (fun n : ℕ => (n : ℝ)/(t : ℝ))
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter,exchange_run,exchangeCursor]
    cases ht : M.table (M.run x y i).state <;> cases c <;>
      simp [readLabel,exchange,ht,Sum.swap]
  rw [hs, he, hdegree]

theorem exchange_localBalance {b : ℕ} (M : CompleteDriver a b Q) (x : ℕ → Fin a) (y : ℕ → Fin b)
    (h : M.exchange.LocalBalanced y x) : M.LocalBalanced x y := by
  classical
  intro p c hc
  have hc' : M.exchange.allowed p c.swap := by
    cases ht : M.table p <;> cases c <;> simp_all [allowed,exchange,Sum.swap]
  exact (h p c.swap hc').congr (fun t => M.exchange_discrepancy x y p c t)

end CompleteDriver

theorem totalEmissions_exchange {a : ℕ} {x y : ℕ → Fin a}
    (h : AllTotalEmissionsNormal x y) : AllTotalEmissionsNormal y x := by
  intro q M
  have hn := h q M.exchange
  rw [CompleteDriver.exchange_emission] at hn
  exact hn

theorem localBalance_exchange {a b : ℕ} {x : ℕ → Fin a} {y : ℕ → Fin b}
    (h : UniversalLocalBalance x y) : UniversalLocalBalance y x := by
  intro q M
  exact M.exchange_localBalance y x (h q M.exchange)

namespace SerialDriver

variable {a b : ℕ} {Q : Type}

/-- Complete a partial table on the same state set. The default
target is never used along a genuine infinite run. -/
def completeTable (M : SerialDriver a b Q) : CompleteDriver a b Q where
  start := M.start
  table p := match M.table p with
    | .inl f => .inl (fun c => (f c).getD M.start)
    | .inr f => .inr (fun c => (f c).getD M.start)

theorem completeTable_next (M : SerialDriver a b Q) (x : ℕ → Fin a)
    (y : ℕ → Fin b) (c d : Cursors Q) (h : M.next x y c = some d) :
    M.completeTable.next x y c = d := by
  cases ht : M.table c.state with
  | inl f =>
      cases hf : f (x c.left) with
      | none => simp [next,ht,hf] at h
      | some r =>
          have he : d = ⟨r,c.left+1,c.right⟩ := by
            simpa [next,ht,hf,eq_comm] using h
          subst d
          simp [completeTable,CompleteDriver.next,ht,hf]
  | inr f =>
      cases hf : f (y c.right) with
      | none => simp [next,ht,hf] at h
      | some r =>
          have he : d = ⟨r,c.left,c.right+1⟩ := by
            simpa [next,ht,hf,eq_comm] using h
          subst d
          simp [completeTable,CompleteDriver.next,ht,hf]

theorem completeTable_run (M : SerialDriver a b Q) (x : ℕ → Fin a)
    (y : ℕ → Fin b) (t : ℕ) (c : Cursors Q) (h : M.run x y t = some c) :
    M.completeTable.run x y t = c := by
  induction t generalizing c with
  | zero =>
      exact Option.some.inj h
  | succ t ih =>
      change (M.run x y t).bind (M.next x y) = some c at h
      cases hs : M.run x y t with
      | none => simp [hs] at h
      | some d =>
          have hnext : M.next x y d = some c := by
            simpa only [hs,Option.bind_some] using h
          change M.completeTable.next x y (M.completeTable.run x y t) = c
          rw [ih d hs]
          exact M.completeTable_next x y d c hnext

theorem completeTable_label (M : SerialDriver a b Q) (x : ℕ → Fin a)
    (y : ℕ → Fin b) (c : Cursors Q) :
    M.completeTable.readLabel x y c = M.readLabel x y c := by
  cases ht : M.table c.state <;>
    simp [completeTable,CompleteDriver.readLabel,readLabel,ht]

theorem label_allowed (M : SerialDriver a b Q) (x : ℕ → Fin a)
    (y : ℕ → Fin b) (c : Cursors Q) :
    M.allowed c.state (M.readLabel x y c) := by
  cases ht : M.table c.state <;> simp [allowed,readLabel,ht]

end SerialDriver

namespace SerialTransducer

variable {a : ℕ} {Q : Type}

/-- Erasing the output gives exactly the driver run. -/
theorem run_cursor (M : SerialTransducer a a a Q) (x y : ℕ → Fin a)
    (t : ℕ) (c : WordConfig Q a) (hc : M.run x y t = some c) :
    M.driver.run x y t = some c.cursor := by
  induction t generalizing c with
  | zero =>
      have he := Option.some.inj hc
      cases he
      rfl
  | succ t ih =>
      change (M.run x y t).bind (M.next x y) = some c at hc
      cases ht : M.run x y t with
      | none => simp [ht] at hc
      | some d =>
          have hn : M.next x y d = some c := by
            simpa only [ht,Option.bind_some] using hc
          unfold next at hn
          cases hs : M.driver.next x y d.cursor with
          | none => simp [hs] at hn
          | some e =>
              have he : c = ⟨e,d.out ++ M.emit d.cursor.state
                  (M.driver.readLabel x y d.cursor)⟩ := by
                exact (Option.some.inj (by simpa only [hs,Option.map_some] using hn)).symm
              subst c
              change (M.driver.run x y t).bind (M.driver.next x y) = some e
              rw [ih d ht,Option.bind_some,hs]

/-- The entire output word equals the ordinary selection of the
corresponding complete copying prefix. -/
theorem run_emission_select (M : SerialTransducer a a a Q)
    (keep : Q → Bool)
    (hkeep : ∀ p c, M.driver.allowed p c →
      M.emit p c = if keep p then [Sum.elim id id c] else [])
    (x y : ℕ → Fin a) (t : ℕ) (c : WordConfig Q a)
    (hc : M.run x y t = some c) :
    (M.driver.completeTable.emissionSelector keep).select M.driver.start
      (prefixList (M.driver.completeTable.emission x y) t) = c.out := by
  induction t generalizing c with
  | zero =>
      have he := Option.some.inj hc
      cases he
      rfl
  | succ t ih =>
      change (M.run x y t).bind (M.next x y) = some c at hc
      cases ht : M.run x y t with
      | none => simp [ht] at hc
      | some d =>
          have hn : M.next x y d = some c := by
            simpa only [ht,Option.bind_some] using hc
          unfold next at hn
          cases hs : M.driver.next x y d.cursor with
          | none => simp [hs] at hn
          | some e =>
              have he : c = ⟨e,d.out ++ M.emit d.cursor.state
                  (M.driver.readLabel x y d.cursor)⟩ := by
                exact (Option.some.inj (by simpa only [hs,Option.map_some] using hn)).symm
              subst c
              have hrun := M.driver.completeTable_run x y t d.cursor
                (M.run_cursor x y t d ht)
              have hsel :
                  (M.driver.completeTable.emissionSelector keep).select M.driver.start
                    (prefixList (M.driver.completeTable.emission x y) (t+1)) =
                  (M.driver.completeTable.emissionSelector keep).select M.driver.start
                    (prefixList (M.driver.completeTable.emission x y) t) ++
                    (if keep (M.driver.completeTable.run x y t).state then
                      [M.driver.completeTable.emission x y t] else []) :=
                CompleteDriver.emissionSelector_select_succ
                  M.driver.completeTable keep x y t
              rw [hsel,ih d ht,hrun]
              have hletter : M.driver.completeTable.emission x y t =
                  Sum.elim id id (M.driver.readLabel x y d.cursor) := by
                unfold CompleteDriver.emission
                rw [hrun,M.driver.completeTable_label]
              rw [hletter,hkeep _ _ (M.driver.label_allowed x y d.cursor)]

theorem emission_select_produces (M : SerialTransducer a a a Q) (keep : Q → Bool)
    (hkeep : ∀ p c, M.driver.allowed p c →
      M.emit p c = if keep p then [Sum.elim id id c] else [])
    (x y z : ℕ → Fin a) (h : M.Computes x y z) :
    (M.driver.completeTable.emissionSelector keep).InfiniteOutput
        (M.driver.completeTable.emission x y) ∧
      (M.driver.completeTable.emissionSelector keep).Produces
        (M.driver.completeTable.emission x y) z := by
  constructor
  · intro N
    obtain ⟨t,c,hc,_,_,hN⟩ := h.1.2 N
    refine ⟨t,?_⟩
    change N ≤ ((M.driver.completeTable.emissionSelector keep).select M.driver.start
      (prefixList (M.driver.completeTable.emission x y) t)).length
    rw [M.run_emission_select keep hkeep x y t c hc]
    exact hN
  · intro t
    have ht := h.1.1 t
    cases hc : M.run x y t with
    | none => simp [hc] at ht
    | some c =>
        change (M.driver.completeTable.emissionSelector keep).select M.driver.start
            (prefixList (M.driver.completeTable.emission x y) t) =
          prefixList z ((M.driver.completeTable.emissionSelector keep).select M.driver.start
            (prefixList (M.driver.completeTable.emission x y) t)).length
        rw [M.run_emission_select keep hkeep x y t c hc]
        exact h.2 t c hc

end SerialTransducer

/-- Total-copying normality implies normality of every accepted
oblivious selection in the same orientation. -/
theorem selections_of_totalEmissions {a : ℕ} (ha : 2 ≤ a)
    (x y : ℕ → Fin a) (h : AllTotalEmissionsNormal x y) :
    AllSelectionsNormal x y := by
  intro q M hM z hz
  obtain ⟨keep,hside,hemit⟩ := hM
  have hk (p : Fin q) (c : Fin a ⊕ Fin a) (hc : M.driver.allowed p c) :
      M.emit p c = if keep p then [Sum.elim id id c] else [] := by
    cases c with
    | inl u => exact hemit p (.inl u) hc
    | inr u =>
        have hf : keep p = false := by
          cases hh : keep p
          · rfl
          · have hs := hside p hh
            cases ht : M.driver.table p <;> simp_all [SerialDriver.leftSide,SerialDriver.allowed]
        rw [hemit p (.inr u) hc,hf]
        rfl
  obtain ⟨hi,hp⟩ := M.emission_select_produces keep hk x y z hz
  exact Agafonov.agafonov a ha q (M.driver.completeTable.emissionSelector keep)
    (M.driver.completeTable.emission x y) z (h q M.driver.completeTable) hi hp

/-- Total copying is stronger than the accepted-shuffler test. -/
theorem shuffles_of_totalEmissions {a : ℕ} (ha : 2 ≤ a)
    (x y : ℕ → Fin a) (h : AllTotalEmissionsNormal x y) :
    AllAcceptedShufflesNormal x y := by
  intro q M hM z hz
  have hk (p : Fin q) (c : Fin a ⊕ Fin a) (hc : M.driver.allowed p c) :
      M.emit p c = if true then [Sum.elim id id c] else [] := hM p c hc
  obtain ⟨hi,hp⟩ := M.emission_select_produces (fun _ => true) hk x y z hz
  exact Agafonov.agafonov a ha q (M.driver.completeTable.emissionSelector (fun _ => true))
    (M.driver.completeTable.emission x y) z (h q M.driver.completeTable) hi hp

/-- The complete copying transducer accumulates precisely the
emission prefix, whether or not both cursors are unbounded. -/
theorem copying_run {a : ℕ} {Q : Type} (M : CompleteDriver a a Q)
    (x y : ℕ → Fin a) (t : ℕ) :
    (SerialTransducer.copying M).run x y t =
      some ⟨M.run x y t,prefixList (M.emission x y) t⟩ := by
  induction t with
  | zero => rfl
  | succ t ih =>
      change ((SerialTransducer.copying M).run x y t).bind
        ((SerialTransducer.copying M).next x y) = _
      rw [ih,Option.bind_some]
      change ((M.toSerial.next x y (M.run x y t)).map
        (fun v => (⟨v,prefixList (M.emission x y) t ++
          [Sum.elim id id (M.toSerial.readLabel x y (M.run x y t))]⟩ :
          WordConfig Q a))) = _
      have hnext : M.toSerial.next x y (M.run x y t) = some (M.run x y (t+1)) := by
        cases ht : M.table (M.run x y t).state <;>
          simp [CompleteDriver.toSerial,SerialDriver.next,CompleteDriver.run,
            CompleteDriver.next,ht]
      have hl : M.toSerial.readLabel x y (M.run x y t) =
          M.readLabel x y (M.run x y t) := by
        cases ht : M.table (M.run x y t).state <;>
          simp [CompleteDriver.toSerial,SerialDriver.readLabel,CompleteDriver.readLabel,ht]
      rw [hnext,Option.map_some,hl,prefix_add]
      rfl

theorem copying_computes_of_productive {a : ℕ} {Q : Type} (M : CompleteDriver a a Q)
    (x y : ℕ → Fin a) (h : M.toSerial.Productive x y) :
    (SerialTransducer.copying M).Computes x y (M.emission x y) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro t
    rw [copying_run]
    rfl
  · intro N
    obtain ⟨t,c,hc,hl,hr⟩ := h.2 N
    rw [CompleteDriver.toSerial_run] at hc
    have he := Option.some.inj hc
    have htotal := M.run_consumption x y t
    rw [he] at htotal
    refine ⟨t,⟨M.run x y t,prefixList (M.emission x y) t⟩,copying_run M x y t,
      ?_,?_,?_⟩
    · rw [he]
      exact hl
    · rw [he]
      exact hr
    · rw [prefix_length]
      omega
  · intro t c hc
    rw [copying_run] at hc
    have he := Option.some.inj hc
    subst c
    rw [prefix_length]

end Agafonov.Becher.A3
