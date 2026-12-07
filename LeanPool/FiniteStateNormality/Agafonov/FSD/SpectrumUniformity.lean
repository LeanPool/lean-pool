/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.FSD.SpectrumCircuits
public import LeanPool.FiniteStateNormality.Agafonov.FSD.SpectrumRegisters
public import LeanPool.FiniteStateNormality.Agafonov.FSD.CircuitQueryMachine

/-!
# Uniformity of the depth-two spectrum circuits

Dai, Lathrop, Lutz and Mayordomo (2004), Theorems 6.2 and 6.3.
A logspace direct-connection machine parses one of three fixed-arity unary
tuples. Register arithmetic verifies its tag, indices and gate or wire
condition. The exact query language also rejects malformed encodings.
-/

@[expose] public section



namespace Agafonov.FSD

open Holzer Holzer.Logspace

private abbrev activeGate (r : ℚ) (n g : ℕ) : Prop :=
  2 * n ≤ g ∧ g < spectrumTop n ∧ spectrumActive r n (g - 2 * n)

private abbrev shortQuery (r : ℚ) (a : Fin 3 → ℕ) : Prop :=
  let n := a 0
  let tag := a 1
  let g := a 2
  (tag = 0 ∧ g = spectrumTop n + 1) ∨
    (tag = 1 ∧ g = spectrumTop n) ∨
    (tag = 4 ∧ activeGate r n g) ∨
    (tag = 5 ∧ 2 * n ≤ g ∧ g ≤ spectrumTop n ∧ ¬ activeGate r n g)

private abbrev wireQuery (r : ℚ) (a : Fin 4 → ℕ) : Prop :=
  a 1 = 2 ∧ a 2 ≤ spectrumTop (a 0) ∧ a 3 ≤ spectrumTop (a 0) ∧
    spectrumWire r (a 0) (a 2) (a 3) = true

private abbrev literalQuery (a : Fin 5 → ℕ) : Prop :=
  a 1 = 3 ∧ a 2 < 2 * a 0 ∧ a 3 = a 0 - 1 - a 2 / 2 ∧ a 4 = a 2 % 2

private theorem register_and {l : ℕ} {P Q : (Fin l → ℕ) → Prop}
    [DecidablePred P] [DecidablePred Q] (hp : IndReg P) (hq : IndReg Q) :
    IndReg (fun a => P a ∧ Q a) := by
  refine RegComp.of_eq (fun a => ?_) (RegComp.mul hp hq)
  by_cases hP : P a <;> by_cases hQ : Q a <;> simp [hP, hQ]

private theorem register_of_iff {l : ℕ} {P Q : (Fin l → ℕ) → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ a, P a ↔ Q a) (hp : IndReg P) :
    IndReg Q := by
  refine RegComp.of_eq (fun a => ?_) hp
  by_cases hP : P a
  · simp [hP, (h a).mp hP]
  · have hQ : ¬ Q a := fun hQ => hP ((h a).mpr hQ)
    simp [hP, hQ]

private theorem register_top {l : ℕ} {f : (Fin l → ℕ) → ℕ} (hf : RegComp l f) :
    RegComp l (fun a => spectrumTop (f a)) :=
  RegComp.add (RegComp.mul (RegComp.const l 2) hf) (regComp_spectrumWidth hf)

private theorem register_active {l : ℕ} (r : ℚ) {n i : (Fin l → ℕ) → ℕ}
    (hn : RegComp l n) (hi : RegComp l i) :
    IndReg (fun a => spectrumActive r (n a) (i a)) := by
  have hA : RegComp l (fun a => spectrumDataWidth r (n a)) :=
    RegComp.div (RegComp.mul (RegComp.const l r.num.natAbs) (regComp_spectrumWidth hn))
      (RegComp.const l r.den)
  have he : RegComp l (fun a => spectrumEll (n a)) := regComp_spectrumExponent hn
  exact register_and (IndReg.lt hi hA) (IndReg.lt (RegComp.add he hi) hn)

private theorem register_activeGate {l : ℕ} (r : ℚ) {n g : (Fin l → ℕ) → ℕ}
    (hn : RegComp l n) (hg : RegComp l g) :
    IndReg (fun a => activeGate r (n a) (g a)) := by
  have ht := RegComp.mul (RegComp.const l 2) hn
  exact register_and (IndReg.le ht hg) (register_and (IndReg.lt hg (register_top hn))
    (register_active r hn (RegComp.sub hg ht)))

private theorem register_literalMatch {l : ℕ} {n i g : (Fin l → ℕ) → ℕ}
    (hn : RegComp l n) (hi : RegComp l i) (hg : RegComp l g) :
    IndReg (fun a => spectrumLiteralMatch (n a) (i a) (g a)) := by
  have hp := RegComp.div hg (RegComp.const l 2)
  have he : RegComp l (fun a => spectrumEll (n a)) := regComp_spectrumExponent hn
  have h2p := RegComp.mul (RegComp.const l 2) hp
  have hd := regComp_testBit_value hi hp
  have hcode : RegComp l (fun a => spectrumLiteralCode (g a / 2) ((i a).testBit (g a / 2))) := by
    refine RegComp.of_eq (fun a => ?_) (RegComp.add h2p (RegComp.sub (RegComp.const l 1) hd))
    unfold spectrumLiteralCode
    cases (i a).testBit (g a / 2) <;> rfl
  exact IndReg.or (register_and (IndReg.lt hp he) (IndReg.eq hg hcode))
    (IndReg.eq hg (RegComp.mul (RegComp.const l 2) (RegComp.add he hi)))

private theorem register_wire {l : ℕ} (r : ℚ) {n g h : (Fin l → ℕ) → ℕ}
    (hn : RegComp l n) (hg : RegComp l g) (hh : RegComp l h) :
    IndReg (fun a => spectrumWire r (n a) (g a) (h a) = true) := by
  have ht := RegComp.mul (RegComp.const l 2) hn
  have ho := register_top hn
  have hi := RegComp.sub hh ht
  have hwire := IndReg.or (register_and (IndReg.lt hg ht)
    (register_and (IndReg.le ht hh) (register_and (IndReg.lt hh ho)
      (register_and (register_active r hn hi) (register_literalMatch hn hi hg)))))
    (register_and (IndReg.le ht hg) (register_and (IndReg.lt hg ho) (IndReg.eq hh ho)))
  exact register_of_iff (fun _ => by simp only [spectrumWire, decide_eq_true_eq]) hwire

private theorem shortQuery_register (r : ℚ) : IndReg (shortQuery r) := by
  let n := RegComp.coord 3 0
  let tag := RegComp.coord 3 1
  let g := RegComp.coord 3 2
  have htop := register_top n
  have hactive := register_activeGate r n g
  exact IndReg.or
    (register_and (IndReg.eq tag (RegComp.const 3 0))
      (IndReg.eq g (RegComp.add htop (RegComp.const 3 1))))
    (IndReg.or (register_and (IndReg.eq tag (RegComp.const 3 1)) (IndReg.eq g htop))
      (IndReg.or (register_and (IndReg.eq tag (RegComp.const 3 4)) hactive)
        (register_and (IndReg.eq tag (RegComp.const 3 5))
          (register_and (IndReg.le (RegComp.mul (RegComp.const 3 2) n) g)
            (register_and (IndReg.le g htop) (IndReg.not hactive))))))

private theorem wireQuery_register (r : ℚ) : IndReg (wireQuery r) := by
  let n := RegComp.coord 4 0
  let tag := RegComp.coord 4 1
  let g := RegComp.coord 4 2
  let h := RegComp.coord 4 3
  have ho := register_top n
  exact register_and (IndReg.eq tag (RegComp.const 4 2))
    (register_and (IndReg.le g ho) (register_and (IndReg.le h ho) (register_wire r n g h)))

private theorem literalQuery_register : IndReg literalQuery := by
  let c := RegComp.const 5
  let a := RegComp.coord 5
  exact register_and (IndReg.eq (a 1) (c 3))
    (register_and (IndReg.lt (a 2) (RegComp.mul (c 2) (a 0)))
      (register_and (IndReg.eq (a 3) (RegComp.sub (RegComp.sub (a 0) (c 1))
        (RegComp.div (a 2) (c 2)))) (IndReg.eq (a 4) (RegComp.mod (a 2) (c 2)))))

private theorem holds_wire (r : ℚ) (n g h : ℕ) :
    (CircuitFact.wire g h).Holds (spectrumCircuit r n) ↔
      g ≤ spectrumTop n ∧ h ≤ spectrumTop n ∧ spectrumWire r n g h = true := by
  constructor
  · rintro ⟨g', h', rfl, rfl, hw⟩
    exact ⟨Nat.le_of_lt_succ g'.isLt, Nat.le_of_lt_succ h'.isLt, hw⟩
  · rintro ⟨hg, hh, hw⟩
    exact ⟨⟨g, Nat.lt_succ_of_le hg⟩, ⟨h, Nat.lt_succ_of_le hh⟩, rfl, rfl, hw⟩

private theorem holds_conjunction (r : ℚ) (n g : ℕ) :
    (CircuitFact.conjunction g).Holds (spectrumCircuit r n) ↔ activeGate r n g := by
  constructor
  · rintro ⟨g', rfl, hg⟩
    change spectrumGate r n g'.val = .conjunction at hg
    unfold spectrumGate at hg
    split at hg
    · cases hg
    · rename_i hn
      split at hg
      · rename_i ht
        exact ⟨Nat.le_of_not_gt hn, ht.1, ht.2⟩
      · cases hg
  · rintro ⟨hn, ht, ha⟩
    refine ⟨⟨g, by change g < spectrumTop n + 1; omega⟩, rfl, ?_⟩
    change spectrumGate r n g = .conjunction
    have hh : g < spectrumTop n ∧ spectrumActive r n (g - 2 * n) := ⟨ht, ha⟩
    simp only [spectrumGate, dite_eq_right (not_lt.mpr hn), ite_eq_left hh]

private theorem holds_disjunction (r : ℚ) (n g : ℕ) :
    (CircuitFact.disjunction g).Holds (spectrumCircuit r n) ↔
      2 * n ≤ g ∧ g ≤ spectrumTop n ∧ ¬ activeGate r n g := by
  constructor
  · rintro ⟨g', rfl, hg⟩
    change spectrumGate r n g'.val = .disjunction at hg
    unfold spectrumGate at hg
    split at hg
    · cases hg
    · rename_i hn
      split at hg
      · cases hg
      · rename_i ht
        exact ⟨Nat.le_of_not_gt hn, Nat.le_of_lt_succ g'.isLt,
          fun hh => ht ⟨hh.2.1, hh.2.2⟩⟩
  · rintro ⟨hn, ht, ha⟩
    refine ⟨⟨g, Nat.lt_succ_of_le ht⟩, rfl, ?_⟩
    change spectrumGate r n g = .disjunction
    simp only [spectrumGate, dite_eq_right (not_lt.mpr hn), ite_eq_right
      (show ¬ (g < spectrumTop n ∧ spectrumActive r n (g - 2 * n)) from
        fun h => ha ⟨hn, h.1, h.2⟩)]

private theorem literal_flag (g : ℕ) :
    (if decide (g % 2 = 1) then 1 else 0 : ℕ) = g % 2 := by
  have hb : g % 2 < 2 := Nat.mod_lt g (by decide)
  by_cases hh : g % 2 = 1
  · simp [hh]
  · have hz : g % 2 = 0 := by omega
    simp [hz]

private theorem holds_literal (r : ℚ) (n g i : ℕ) (b : Bool) :
    (CircuitFact.literal g i b).Holds (spectrumCircuit r n) ↔
      g < 2 * n ∧ i = n - 1 - g / 2 ∧ (if b then 1 else 0) = g % 2 := by
  constructor
  · rintro ⟨g', i', rfl, rfl, hg⟩
    change spectrumGate r n g'.val = .literal i' b at hg
    unfold spectrumGate at hg
    split at hg
    · rename_i ht
      injection hg with h₁ h₂
      refine ⟨ht, ?_, ?_⟩
      · exact (congrArg (fun j : Fin n => j.val) h₁).symm
      · rw [← h₂, literal_flag]
    · split at hg <;> cases hg
  · rintro ⟨hg, rfl, hb⟩
    have ht : g < spectrumTop n + 1 := by unfold spectrumTop; omega
    have hi : n - 1 - g / 2 < n := by omega
    refine ⟨⟨g, ht⟩, ⟨n - 1 - g / 2, hi⟩, rfl, rfl, ?_⟩
    change spectrumGate r n g = .literal ⟨n - 1 - g / 2, hi⟩ b
    rw [spectrumGate, dite_eq_left hg]
    have h : decide (g % 2 = 1) = b := by
      cases b
      · simp_all
      · simp_all
    rw [h]

private theorem spectrum_direct_language (r : ℚ) :
    directConnections (spectrumCircuit r) =
      circuitTupleLanguage (shortQuery r) ∪
        (circuitTupleLanguage (wireQuery r) ∪ circuitTupleLanguage literalQuery) := by
  ext w
  constructor
  · rintro ⟨n, q, rfl, h⟩
    cases q with
    | size g =>
        exact Or.inl ⟨![n, 0, g], rfl, Or.inl ⟨rfl, h⟩⟩
    | output g =>
        exact Or.inl ⟨![n, 1, g], rfl, Or.inr (Or.inl ⟨rfl, h⟩)⟩
    | conjunction g =>
        exact Or.inl ⟨![n, 4, g], rfl, Or.inr (Or.inr (Or.inl
          ⟨rfl, (holds_conjunction r n g).mp h⟩))⟩
    | disjunction g =>
        exact Or.inl ⟨![n, 5, g], rfl, Or.inr (Or.inr (Or.inr
          ⟨rfl, (holds_disjunction r n g).mp h⟩))⟩
    | wire g h' =>
        exact Or.inr (Or.inl ⟨![n, 2, g, h'], rfl, rfl, (holds_wire r n g h').mp h⟩)
    | literal g i b =>
        exact Or.inr (Or.inr ⟨![n, 3, g, i, if b then 1 else 0], rfl, rfl,
          (holds_literal r n g i b).mp h⟩)
  · rintro (⟨a, rfl, ha⟩ | ⟨a, rfl, ha⟩ | ⟨a, rfl, ha⟩)
    · rcases ha with ⟨ht, h⟩ | ⟨ht, h⟩ | ⟨ht, h⟩ | ⟨ht, h⟩
      · exact ⟨a 0, .size (a 2), by simp [holzerTuple, List.ofFn_succ, CircuitFact.fields, ht], h⟩
      · exact ⟨a 0, .output (a 2), by simp [holzerTuple, List.ofFn_succ, CircuitFact.fields, ht], h⟩
      · exact ⟨a 0, .conjunction (a 2), by simp [holzerTuple, List.ofFn_succ, CircuitFact.fields,
        ht],
          (holds_conjunction r _ _).mpr h⟩
      · exact ⟨a 0, .disjunction (a 2), by simp [holzerTuple, List.ofFn_succ, CircuitFact.fields,
        ht],
          (holds_disjunction r _ _).mpr h⟩
    · obtain ⟨ht, h⟩ := ha
      exact ⟨a 0, .wire (a 2) (a 3), by simp [holzerTuple, List.ofFn_succ, CircuitFact.fields, ht],
        (holds_wire r _ _ _).mpr h⟩
    · obtain ⟨ht, hg, hi, hb⟩ := ha
      let b := decide (a 2 % 2 = 1)
      have hflag : (if b then 1 else 0 : ℕ) = a 4 := (literal_flag _).trans hb.symm
      exact ⟨a 0, .literal (a 2) (a 3) b,
        by simp [holzerTuple, List.ofFn_succ, CircuitFact.fields, ht, hflag],
        (holds_literal r _ _ _ _).mpr ⟨hg, hi, hflag.trans hb⟩⟩

/-- The explicit spectrum family has logspace-uniform direct connections. -/
theorem spectrumCircuit_holds : spectrumCircuitStatement := by
  intro r _ _
  refine ⟨spectrumCircuit r, spectrumCircuit_bounds r, spectrumCircuit_recognizes r, ?_⟩
  rw [spectrum_direct_language]
  exact tupleQuery_logspace _ _ _
    (shortQuery_register r) (wireQuery_register r) literalQuery_register

end Agafonov.FSD
