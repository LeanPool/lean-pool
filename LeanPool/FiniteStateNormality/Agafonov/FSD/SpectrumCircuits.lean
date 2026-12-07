/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.FSD.SpectrumStages
public import Mathlib.Data.Nat.Bitwise

/-!
# Depth-two circuits for the rational dimension spectrum

Dai, Lathrop, Lutz and Mayordomo (2004), Theorems 6.2 and 6.3.
The low input bits select a lane. The term for that lane returns the
designated high input bit if the lane carries data.
-/

@[expose] public section



namespace Agafonov.FSD

/-- Number of selector bits at a given input length (DLLM, Theorem 6.2). -/
def spectrumEll (n : ℕ) : ℕ := Nat.log 2 (n + 1) / 2

/-- Index of the output OR. Literal pairs precede all lane gates. -/
def spectrumTop (n : ℕ) : ℕ := 2 * n + spectrumWidth n

/-- A lane needs a data slot and an existing high input bit. -/
abbrev spectrumActive (r : ℚ) (n i : ℕ) : Prop :=
  i < spectrumDataWidth r n ∧ spectrumEll n + i < n

private theorem ell_le (n : ℕ) : spectrumEll n ≤ n := by
  have h := Nat.log_lt_self 2 (by omega : n + 1 ≠ 0)
  unfold spectrumEll
  omega

/-- The literal requiring bit p (numbered from the right) to equal b.
Even identifiers are positive literals, odd identifiers are negative literals. -/
def spectrumLiteralCode (p : ℕ) (b : Bool) : ℕ :=
  2 * p + if b then 0 else 1

private theorem literalCode_div (p : ℕ) (b : Bool) :
    spectrumLiteralCode p b / 2 = p := by
  cases b
  · simp [spectrumLiteralCode]
    omega
  · simp [spectrumLiteralCode]

private theorem literalCode_mod (p : ℕ) (b : Bool) :
    spectrumLiteralCode p b % 2 = (if b then 0 else 1) := by
  cases b <;> simp [spectrumLiteralCode]

private theorem literalCode_lt {n p : ℕ} (hp : p < n) (b : Bool) :
    spectrumLiteralCode p b < 2 * n := by
  cases b <;> simp [spectrumLiteralCode] <;> omega

/-- Direct incoming-literal query for lane i: either a selector bit or its
positive data bit. The separate active-lane test is imposed by the wire predicate. -/
abbrev spectrumLiteralMatch (n i g : ℕ) : Prop :=
  (g / 2 < spectrumEll n ∧
    g = spectrumLiteralCode (g / 2) (i.testBit (g / 2))) ∨
    g = 2 * (spectrumEll n + i)

/-- Gate labels by flat natural identifiers. Unused lane gates are empty ORs. -/
def spectrumGate (r : ℚ) (n g : ℕ) : BooleanGate n :=
  if h : g < 2 * n then
    .literal ⟨n - 1 - g / 2, by omega⟩ (decide (g % 2 = 1))
  else if g < spectrumTop n ∧ spectrumActive r n (g - 2 * n) then
    .conjunction
  else .disjunction

/-- Direct wire formula: selected signed literals to active lanes, and
every lane to the output. There are no other wires. -/
def spectrumWire (r : ℚ) (n g h : ℕ) : Bool :=
  decide ((g < 2 * n ∧ 2 * n ≤ h ∧ h < spectrumTop n ∧
    spectrumActive r n (h - 2 * n) ∧ spectrumLiteralMatch n (h - 2 * n) g) ∨
    (2 * n ≤ g ∧ g < spectrumTop n ∧ h = spectrumTop n))

/-- Literal, lane and output levels respectively. -/
def spectrumLevel (n g : ℕ) : ℕ :=
  if g < 2 * n then 0 else if g < spectrumTop n then 1 else 2

private theorem wire_term_iff (r : ℚ) (n i g : ℕ)
    (hi : i < spectrumWidth n) :
    spectrumWire r n g (2 * n + i) = true ↔
      g < 2 * n ∧ spectrumActive r n i ∧ spectrumLiteralMatch n i g := by
  have ht : 2 * n + i < spectrumTop n := by
    unfold spectrumTop
    omega
  have hs : 2 * n + i - 2 * n = i := by omega
  unfold spectrumWire
  rw [decide_eq_true_eq, hs]
  constructor
  · rintro (⟨hg, _, _, ha, hm⟩ | ⟨_, _, he⟩)
    · exact ⟨hg, ha, hm⟩
    · omega
  · rintro ⟨hg, ha, hm⟩
    exact Or.inl ⟨hg, by omega, ht, ha, hm⟩

private theorem wire_top_iff (r : ℚ) (n g : ℕ) :
    spectrumWire r n g (spectrumTop n) = true ↔
      2 * n ≤ g ∧ g < spectrumTop n := by
  unfold spectrumWire
  rw [decide_eq_true_eq]
  constructor
  · rintro (⟨_, _, h, _, _⟩ | ⟨hg, ht, _⟩)
    · omega
    · exact ⟨hg, ht⟩
  · intro h
    exact Or.inr ⟨h.1, h.2, rfl⟩

theorem wire_level (r : ℚ) (n g h : ℕ)
    (hw : spectrumWire r n g h = true) :
    spectrumLevel n g < spectrumLevel n h := by
  unfold spectrumWire at hw
  rw [decide_eq_true_eq] at hw
  rcases hw with ⟨hg, hh, ht, _, _⟩ | ⟨hg, ht, rfl⟩
  · have hn : ¬ h < 2 * n := by omega
    simp [spectrumLevel, hg, hn, ht]
  · have hn : ¬ g < 2 * n := by omega
    have htop : ¬ spectrumTop n < 2 * n := by
      unfold spectrumTop
      omega
    simp [spectrumLevel, hn, ht, htop]

theorem wire_no_literal (r : ℚ) (n g h : ℕ)
    (a : Fin n) (b : Bool) (hg : spectrumGate r n h = .literal a b) :
    spectrumWire r n g h = false := by
  cases hw : spectrumWire r n g h with
  | false => rfl
  | true =>
      have hn : ¬ h < 2 * n := by
        unfold spectrumWire at hw
        rw [decide_eq_true_eq] at hw
        rcases hw with ⟨_, hh, _, _, _⟩ | ⟨_, _, he⟩
        · omega
        · rw [he]
          unfold spectrumTop
          omega
      unfold spectrumGate at hg
      rw [dite_eq_right hn] at hg
      split at hg <;> cases hg

/-- The explicit depth-two circuit for the rational spectrum sequence
(DLLM, Theorems 6.2 and 6.3). -/
def spectrumCircuit (r : ℚ) (n : ℕ) : BooleanCircuit n where
  size := spectrumTop n + 1
  output := ⟨spectrumTop n, Nat.lt_succ_self _⟩
  gate g := spectrumGate r n g.val
  wire g h := spectrumWire r n g.val h.val
  level g := spectrumLevel n g.val
  wire_increases g h hw := wire_level r n g.val h.val hw
  literal_no_wires g h a b hg := wire_no_literal r n g.val h.val a b hg

/-- Two signed literals per input, one lane gate per lane and a final OR:
the family has level bound two and linear size (DLLM, Theorem 6.2). -/
theorem spectrumCircuit_bounds (r : ℚ) :
    ACZeroBounds (spectrumCircuit r) := by
  refine ⟨2, 3, 1, by decide, ?_⟩
  intro n
  constructor
  · have hw := spectrumWidth_le n
    change spectrumTop n + 1 ≤ 3 * (n + 1) ^ 1
    unfold spectrumTop
    rw [pow_one]
    omega
  · intro g
    change spectrumLevel n g.val ≤ 2
    unfold spectrumLevel
    split
    · omega
    · split <;> omega

private theorem binaryValue_lt (w : Word) :
    binaryWordValue w < 2 ^ w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
      have hp := Nat.two_pow_pos w.length
      simp only [binaryWordValue, List.length_cons, Nat.pow_succ]
      cases b <;> simp <;> omega

private theorem wordValue_bit :
    ∀ (n : ℕ) (x : Fin n → Bool) (p : ℕ) (hp : p < n),
      (binaryWordValue (List.ofFn x)).testBit p = x ⟨n - 1 - p, by omega⟩ := by
  intro n
  induction n with
  | zero =>
      intro x p hp
      omega
  | succ n ih =>
      intro x p hp
      let y : Fin n → Bool := fun a => x a.succ
      have htail : binaryWordValue (List.ofFn y) < 2 ^ n := by
        simpa only [List.length_ofFn] using binaryValue_lt (List.ofFn y)
      have hword : binaryWordValue (List.ofFn x) =
          2 ^ n * (x 0).toNat + binaryWordValue (List.ofFn y) := by
        rw [List.ofFn_succ]
        change (if x 0 then 2 ^ (List.ofFn y).length else 0) +
          binaryWordValue (List.ofFn y) = _
        rw [List.length_ofFn]
        cases x 0 <;> simp
      rw [hword, Nat.testBit_two_pow_mul_add _ htail p]
      by_cases hpn : p < n
      · rw [ite_eq_left hpn]
        calc
          (binaryWordValue (List.ofFn y)).testBit p =
              y ⟨n - 1 - p, by omega⟩ := ih y p hpn
          _ = x ⟨n + 1 - 1 - p, by omega⟩ := by
            apply congrArg x
            apply Fin.ext
            change n - 1 - p + 1 = n + 1 - 1 - p
            omega
      · have he : p = n := by omega
        subst p
        rw [ite_eq_right (Nat.lt_irrefl n), Nat.sub_self, Nat.testBit_bool_toNat]
        have hi : (⟨n + 1 - 1 - n, by omega⟩ : Fin (n + 1)) = 0 :=
          Fin.ext (by change n + 1 - 1 - n = 0; omega)
        rw [hi]
        simp

private theorem lowBits_iff (J i e : ℕ) (hi : i < 2 ^ e) :
    (∀ p < e, J.testBit p = i.testBit p) ↔ J % 2 ^ e = i := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro p
    rw [Nat.testBit_mod_two_pow]
    by_cases hp : p < e
    · rw [show decide (p < e) = true from decide_eq_true hp]
      exact h p hp
    · have hpow : 2 ^ e ≤ (2 : ℕ) ^ p :=
        (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).2 (by omega)
      have hz := Nat.testBit_lt_two_pow (hi.trans_le hpow)
      simp [hp, hz]
  · intro h p hp
    have hb := congrArg (fun z : ℕ => z.testBit p) h
    rw [Nat.testBit_mod_two_pow] at hb
    simpa [hp] using hb

private def literalValue (J g : ℕ) : Bool :=
  if g % 2 = 1 then !(J.testBit (g / 2)) else J.testBit (g / 2)

private theorem literalValue_code (J p : ℕ) (b : Bool) :
    literalValue J (spectrumLiteralCode p b) = true ↔ J.testBit p = b := by
  unfold literalValue
  rw [literalCode_div, literalCode_mod]
  cases b <;> cases J.testBit p <;> decide

private theorem lane_literals_iff (n i J : ℕ)
    (hi : i < spectrumWidth n) (hd : spectrumEll n + i < n) :
    (∀ g, g < 2 * n → spectrumLiteralMatch n i g → literalValue J g = true) ↔
      J % spectrumWidth n = i ∧ J.testBit (spectrumEll n + i) = true := by
  have hi' : i < 2 ^ spectrumEll n := hi
  constructor
  · intro h
    constructor
    · apply (lowBits_iff J i (spectrumEll n) hi').1
      intro p hp
      have hpn : p < n := by omega
      have hs := literalCode_lt hpn (i.testBit p)
      have hm : spectrumLiteralMatch n i (spectrumLiteralCode p (i.testBit p)) := by
        apply Or.inl
        rw [literalCode_div]
        exact ⟨hp, rfl⟩
      exact (literalValue_code J p (i.testBit p)).1 (h _ hs hm)
    · have hs := literalCode_lt hd true
      have hm : spectrumLiteralMatch n i
          (spectrumLiteralCode (spectrumEll n + i) true) := Or.inr rfl
      exact (literalValue_code J (spectrumEll n + i) true).1 (h _ hs hm)
  · rintro ⟨hm, hdval⟩ g _hg hmatch
    have hlow := (lowBits_iff J i (spectrumEll n) hi').2 hm
    rcases hmatch with ⟨hp, he⟩ | he
    · exact (congrArg (literalValue J) he).trans
        ((literalValue_code J (g / 2) (i.testBit (g / 2))).2 (hlow _ hp))
    · have he' : g = spectrumLiteralCode (spectrumEll n + i) true := he
      exact (congrArg (literalValue J) he').trans
        ((literalValue_code J (spectrumEll n + i) true).2 hdval)

private def termValue (r : ℚ) (n J i : ℕ) : Bool :=
  decide (spectrumActive r n i ∧ J % spectrumWidth n = i ∧
    J.testBit (spectrumEll n + i) = true)

private def circuitValue (r : ℚ) (n J g : ℕ) : Bool :=
  if g < 2 * n then literalValue J g
  else if g < spectrumTop n then termValue r n J (g - 2 * n)
  else termValue r n J (J % spectrumWidth n)

private theorem circuitValue_literal (r : ℚ) (n J g : ℕ) (hg : g < 2 * n) :
    circuitValue r n J g = literalValue J g := by
  unfold circuitValue
  rw [ite_eq_left hg]

private theorem circuitValue_term (r : ℚ) (n J i : ℕ)
    (hi : i < spectrumWidth n) :
    circuitValue r n J (2 * n + i) = termValue r n J i := by
  have hg : ¬ 2 * n + i < 2 * n := by omega
  have ht : 2 * n + i < spectrumTop n := by
    unfold spectrumTop
    omega
  have hs : 2 * n + i - 2 * n = i := by omega
  unfold circuitValue
  rw [ite_eq_right hg, ite_eq_left ht, hs]

private theorem circuitValue_top (r : ℚ) (n J : ℕ) :
    circuitValue r n J (spectrumTop n) =
      termValue r n J (J % spectrumWidth n) := by
  have hg : ¬ spectrumTop n < 2 * n := by
    unfold spectrumTop
    omega
  unfold circuitValue
  rw [ite_eq_right hg, ite_eq_right (Nat.lt_irrefl _)]

private theorem term_gate_semantics (r : ℚ) (n J i : ℕ)
    (hi : i < spectrumWidth n) (ha : spectrumActive r n i) :
    circuitValue r n J (2 * n + i) = true ↔
      ∀ g : Fin (spectrumTop n + 1),
        spectrumWire r n g.val (2 * n + i) = true →
          circuitValue r n J g.val = true := by
  rw [circuitValue_term r n J i hi, termValue, decide_eq_true_eq]
  constructor
  · intro hv g hw
    obtain ⟨hg, _, hm⟩ := (wire_term_iff r n i g.val hi).1 hw
    rw [circuitValue_literal r n J g.val hg]
    exact (lane_literals_iff n i J hi ha.2).2 hv.2 g.val hg hm
  · intro h
    refine ⟨ha, (lane_literals_iff n i J hi ha.2).1 ?_⟩
    intro g hg hm
    let a : Fin (spectrumTop n + 1) := ⟨g, by
      unfold spectrumTop
      omega⟩
    have hw : spectrumWire r n a.val (2 * n + i) = true :=
      (wire_term_iff r n i g hi).2 ⟨hg, ha, hm⟩
    have hv := h a hw
    change circuitValue r n J g = true at hv
    rw [circuitValue_literal r n J g hg] at hv
    exact hv

private theorem inactive_gate_semantics (r : ℚ) (n J i : ℕ)
    (hi : i < spectrumWidth n) (ha : ¬ spectrumActive r n i) :
    circuitValue r n J (2 * n + i) = true ↔
      ∃ g : Fin (spectrumTop n + 1),
        spectrumWire r n g.val (2 * n + i) = true ∧
          circuitValue r n J g.val = true := by
  constructor
  · intro hv
    rw [circuitValue_term r n J i hi, termValue, decide_eq_true_eq] at hv
    exact (ha hv.1).elim
  · rintro ⟨g, hw, _⟩
    exact (ha ((wire_term_iff r n i g.val hi).1 hw).2.1).elim

private theorem top_gate_semantics (r : ℚ) (n J : ℕ) :
    circuitValue r n J (spectrumTop n) = true ↔
      ∃ g : Fin (spectrumTop n + 1),
        spectrumWire r n g.val (spectrumTop n) = true ∧
          circuitValue r n J g.val = true := by
  rw [circuitValue_top]
  constructor
  · intro hv
    let i := J % spectrumWidth n
    have hi : i < spectrumWidth n := Nat.mod_lt _ (spectrumWidth_pos n)
    have ht : 2 * n + i < spectrumTop n := by
      unfold spectrumTop
      omega
    let g : Fin (spectrumTop n + 1) := ⟨2 * n + i, by omega⟩
    have hg : 2 * n ≤ g.val := by change 2 * n ≤ 2 * n + i; omega
    refine ⟨g, (wire_top_iff r n g.val).2 ⟨hg, ht⟩, ?_⟩
    change circuitValue r n J (2 * n + i) = true
    rw [circuitValue_term r n J i hi]
    exact hv
  · rintro ⟨g, hw, hv⟩
    obtain ⟨hg, ht⟩ := (wire_top_iff r n g.val).1 hw
    let i := g.val - 2 * n
    have he : g.val = 2 * n + i := by dsimp [i]; omega
    have hi : i < spectrumWidth n := by
      unfold spectrumTop at ht
      dsimp [i]
      omega
    rw [he, circuitValue_term r n J i hi] at hv
    have hterm : spectrumActive r n i ∧ J % spectrumWidth n = i ∧
        J.testBit (spectrumEll n + i) = true := by
      unfold termValue at hv
      exact of_decide_eq_true hv
    rw [hterm.2.1]
    exact hv

private theorem spectrumEvaluation (r : ℚ) (n : ℕ) (x : Fin n → Bool) :
    (spectrumCircuit r n).Evaluation x
      (fun g => circuitValue r n (binaryWordValue (List.ofFn x)) g.val) := by
  let J := binaryWordValue (List.ofFn x)
  intro g
  change (match spectrumGate r n g.val with
    | .literal a b => circuitValue r n J g.val = (if b then !(x a) else x a)
    | .conjunction => circuitValue r n J g.val = true ↔
        ∀ h : Fin (spectrumTop n + 1),
          spectrumWire r n h.val g.val = true → circuitValue r n J h.val = true
    | .disjunction => circuitValue r n J g.val = true ↔
        ∃ h : Fin (spectrumTop n + 1),
          spectrumWire r n h.val g.val = true ∧ circuitValue r n J h.val = true)
  by_cases hg : g.val < 2 * n
  · rw [spectrumGate, dite_eq_left hg]
    change circuitValue r n J g.val =
      (if decide (g.val % 2 = 1) then !(x ⟨n - 1 - g.val / 2, by omega⟩)
        else x ⟨n - 1 - g.val / 2, by omega⟩)
    rw [circuitValue_literal r n J g.val hg]
    unfold literalValue
    have hb : J.testBit (g.val / 2) =
        x ⟨n - 1 - g.val / 2, by omega⟩ := wordValue_bit n x _ (by omega)
    rw [hb]
    by_cases hs : g.val % 2 = 1 <;> simp [hs]
  · by_cases ht : g.val < spectrumTop n
    · let i := g.val - 2 * n
      have he : g.val = 2 * n + i := by dsimp [i]; omega
      have hi : i < spectrumWidth n := by
        unfold spectrumTop at ht
        dsimp [i]
        omega
      have hs : 2 * n + i - 2 * n = i := by omega
      have hn : ¬ 2 * n + i < 2 * n := by omega
      have htop : 2 * n + i < spectrumTop n := by omega
      rw [he, spectrumGate, dite_eq_right hn, hs]
      by_cases ha : spectrumActive r n i
      · rw [ite_eq_left (And.intro htop ha)]
        exact term_gate_semantics r n J i hi ha
      · rw [ite_eq_right (show ¬ (2 * n + i < spectrumTop n ∧ spectrumActive r n i) from
            fun h => ha h.2)]
        exact inactive_gate_semantics r n J i hi ha
    · have hb : g.val < spectrumTop n + 1 := g.isLt
      have he : g.val = spectrumTop n := by omega
      have hn : ¬ spectrumTop n < 2 * n := by
        unfold spectrumTop
        omega
      rw [he, spectrumGate, dite_eq_right hn,
        ite_eq_right (show ¬ (spectrumTop n < spectrumTop n ∧
          spectrumActive r n (spectrumTop n - 2 * n)) from
            fun h => (Nat.lt_irrefl _) h.1)]
      exact top_gate_semantics r n J

private theorem spectrum_at_word (r : ℚ) (w : Word) :
    rationalSpectrumSequence r (lengthLexIndex w) =
      if binaryWordValue w % spectrumWidth w.length < spectrumDataWidth r w.length then
        (binaryWordValue w).testBit
          (spectrumEll w.length + binaryWordValue w % spectrumWidth w.length)
      else false := by
  have hv := binaryValue_lt w
  have hp := Nat.two_pow_pos w.length
  have hidx : lengthLexIndex w + 1 = 2 ^ w.length + binaryWordValue w := by
    unfold lengthLexIndex
    omega
  have hlog : Nat.log 2 (2 ^ w.length + binaryWordValue w) = w.length := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · omega
    · rw [Nat.pow_succ]
      omega
  have hsub : 2 ^ w.length + binaryWordValue w - 2 ^ w.length =
      binaryWordValue w := by omega
  unfold rationalSpectrumSequence
  dsimp only
  rw [hidx, hlog, hsub]
  change (if binaryWordValue w % 2 ^ spectrumEll w.length < spectrumDataWidth r w.length then
      (binaryWordValue w / 2 ^ spectrumEll w.length).testBit
        (binaryWordValue w % 2 ^ spectrumEll w.length) else false) = _
  rw [Nat.testBit_div_two_pow, Nat.add_comm
    (binaryWordValue w % 2 ^ spectrumEll w.length) (spectrumEll w.length)]
  rfl

private theorem termValue_selected (r : ℚ) (n J : ℕ) (hJ : J < 2 ^ n) :
    termValue r n J (J % spectrumWidth n) =
      if J % spectrumWidth n < spectrumDataWidth r n then
        J.testBit (spectrumEll n + J % spectrumWidth n) else false := by
  let i := J % spectrumWidth n
  change termValue r n J i =
    (if i < spectrumDataWidth r n then J.testBit (spectrumEll n + i) else false)
  by_cases ha : i < spectrumDataWidth r n
  · by_cases hd : spectrumEll n + i < n
    · have he : J % spectrumWidth n = i := rfl
      unfold termValue
      change decide ((i < spectrumDataWidth r n ∧ spectrumEll n + i < n) ∧
        J % spectrumWidth n = i ∧ J.testBit (spectrumEll n + i) = true) = _
      simp [ha, hd, he]
    · have hpow : 2 ^ n ≤ (2 : ℕ) ^ (spectrumEll n + i) :=
        (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).2 (by omega)
      have hz := Nat.testBit_lt_two_pow (hJ.trans_le hpow)
      unfold termValue
      change decide ((i < spectrumDataWidth r n ∧ spectrumEll n + i < n) ∧
        J % spectrumWidth n = i ∧ J.testBit (spectrumEll n + i) = true) = _
      simp [ha, hd, hz]
  · unfold termValue
    change decide ((i < spectrumDataWidth r n ∧ spectrumEll n + i < n) ∧
      J % spectrumWidth n = i ∧ J.testBit (spectrumEll n + i) = true) = _
    simp [ha]

/-- The circuit family recognizes the length-lexicographic characteristic
language of the explicit rational spectrum sequence (DLLM, Theorem 6.2).
No unit-interval restriction on r is needed for this circuit identity. -/
theorem spectrumCircuit_recognizes (r : ℚ) :
    ACCircuitsRecognize (spectrumCircuit r)
      (sequenceLanguage (rationalSpectrumSequence r)) := by
  intro n x
  let J := binaryWordValue (List.ofFn x)
  refine ⟨fun g => circuitValue r n J g.val, spectrumEvaluation r n x, ?_⟩
  change rationalSpectrumSequence r (lengthLexIndex (List.ofFn x)) = true ↔
    circuitValue r n J (spectrumTop n) = true
  rw [circuitValue_top]
  have hJ : J < 2 ^ n := by
    simpa only [List.length_ofFn] using binaryValue_lt (List.ofFn x)
  rw [termValue_selected r n J hJ, spectrum_at_word, List.length_ofFn]


end Agafonov.FSD
