/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.FactorialInput

/-!
# A quadratic family in every radix

The generator counts a final run of ones modulo the state budget. Two independently chosen
residues give a pair of distinguishable starting phases.
-/

@[expose] public section

namespace FactorBound
namespace Reset

open Witness

variable {k : ℕ}

/-- The output records whether the final run of digit ones has length
divisible by the modulus. Every other digit resets the state. -/
def step {m : ℕ} (x : ZMod m) (d : Fin k) : ZMod m :=
  if d.val = 1 then x + 1 else 0

/-- The output is true precisely at residue zero. -/
def red {m : ℕ} (x : ZMod m) : Bool := decide (x = 0)

/-- The binary sequence read from the reset generator. -/
def seq (hk : 2 ≤ k) (m : ℕ) (x : ℕ) : Bool :=
  red (locate hk (0 : ZMod m) step x)

lemma generate (hk : 2 ≤ k) (m : ℕ) [NeZero m] :
    ∃ (q : Fin m) (δ : Fin m → Fin k → Fin m) (τ : Fin m → Bool),
      Generates (seq hk m) q δ τ :=
  realize hk (0 : ZMod m) step (by simp [step]) red
    (Fintype.equivFinOfCardEq (ZMod.card m))

/-- Use the digits zero and one in the chosen base. -/
def digit (hk : 2 ≤ k) (a : Bool) : Fin k :=
  if a then ⟨1, by omega⟩ else ⟨0, by omega⟩

/-- Encode two Boolean position digits and one Boolean length digit. -/
def col (hk : 2 ≤ k) (u : Bool → Bool) (last : Bool) : Col k :=
  (fun i => digit hk (u i), digit hk last)

/-- Interpret a word as a comparison query. -/
def read (w : List (Col k)) : Query := w.foldl extend initial

/-- The reset state at one of the two input positions. -/
def phase (hk : 2 ≤ k) (m : ℕ) (w : List (Col k)) (i : Bool) : ZMod m :=
  locate hk (0 : ZMod m) step ((read w).pos i)

/-- Repeat a position column with zero length digits. -/
def block (hk : 2 ≤ k) (u : Bool → Bool) (r : ℕ) : List (Col k) :=
  List.replicate r (col hk u false)

lemma read_last (w : List (Col k)) (d : Col k) :
    read (w ++ [d]) = extend (read w) d := by
  simp [read]

lemma phase_last (hk : 2 ≤ k) (m : ℕ) (w : List (Col k)) (u : Bool → Bool)
    (last i : Bool) :
    phase hk m (w ++ [col hk u last]) i =
      if u i then phase hk m w i + 1 else 0 := by
  unfold phase
  rw [read_last]
  change locate hk (0 : ZMod m) step ((read w).pos i * k + (digit hk (u i)).val) = _
  rw [locate_next hk (0 : ZMod m) step (by simp [step])]
  cases h : u i <;> simp [step, digit]

lemma phase_block (hk : 2 ≤ k) (m : ℕ) (w : List (Col k)) (u : Bool → Bool)
    (i : Bool) (on : u i = true) (r : ℕ) :
    phase hk m (w ++ block hk u r) i = phase hk m w i + (r : ZMod m) := by
  induction r with
  | zero => simp [block]
  | succ r ih =>
    rw [block, List.replicate_succ', ← List.append_assoc, phase_last, on, ite_eq_left rfl]
    rw [block] at ih
    rw [ih, Nat.cast_succ, add_assoc]

lemma phase_zero (hk : 2 ≤ k) (m : ℕ) (u : Bool → Bool) (i : Bool)
    (off : u i = false) (r : ℕ) :
    phase hk m (block hk u r) i = 0 := by
  cases r with
  | zero => simp [phase, read, block, initial, locate_zero]
  | succ r => rw [block, List.replicate_succ', phase_last, off]; rfl

lemma len_block (hk : 2 ≤ k) (w : List (Col k)) (u : Bool → Bool) (r : ℕ)
    (hw : (read w).len = 0) : (read (w ++ block hk u r)).len = 0 := by
  induction r with
  | zero => simpa [block] using hw
  | succ r ih =>
    rw [block, List.replicate_succ', ← List.append_assoc, read_last]
    rw [block] at ih
    simp only [extend, ih, Nat.zero_mul, Nat.zero_add]
    rfl

variable {m : ℕ} [NeZero m]

/-- Generate the first residue minus the second on the first track,
then advance both tracks by the second residue. -/
def prefixPair (hk : 2 ≤ k) (x : Bool → ZMod m) : List (Col k) :=
  block hk Bool.not (x false - x true).val ++
    block hk (fun _ => true) (x true).val

omit [NeZero m] in
lemma prefix_len (hk : 2 ≤ k) (x : Bool → ZMod m) :
    (read (prefixPair hk x)).len = 0 := by
  unfold prefixPair
  apply len_block
  simpa using len_block hk [] Bool.not (x false - x true).val rfl

lemma prefix_phase (hk : 2 ≤ k) (x : Bool → ZMod m) (i : Bool) :
    phase hk m (prefixPair hk x) i = x i := by
  rw [prefixPair, phase_block hk m _ _ _ rfl, ZMod.natCast_zmod_val]
  cases i with
  | false =>
    have h := phase_block hk m [] Bool.not false rfl (x false - x true).val
    rw [List.nil_append, ZMod.natCast_zmod_val] at h
    have z : phase hk m [] false = 0 := locate_zero _ _ _
    rw [h, z, zero_add, sub_add_cancel]
  | true =>
    rw [phase_zero hk m Bool.not true rfl, zero_add]

/-- The final column sets the length to one, resets the other track
and completes a strictly positive run of ones on track i. -/
def probe (hk : 2 ≤ k) (i : Bool) (r : ZMod m) : List (Col k) :=
  block hk (fun j => j == i) (-r - 1).val ++ [col hk (fun j => j == i) true]

omit [NeZero m] in
lemma probe_len (hk : 2 ≤ k) (x : Bool → ZMod m) (i : Bool) (r : ZMod m) :
    (read (prefixPair hk x ++ probe hk i r)).len = 1 := by
  rw [probe, ← List.append_assoc, read_last]
  have z := len_block hk (prefixPair hk x) (fun j => j == i) (-r - 1).val (prefix_len hk x)
  simp [extend, z, col, digit]

lemma probe_phase (hk : 2 ≤ k) (x : Bool → ZMod m) (i j : Bool) (r : ZMod m) :
    phase hk m (prefixPair hk x ++ probe hk i r) j =
      if j = i then x j - r else 0 := by
  rw [probe, ← List.append_assoc, phase_last]
  by_cases h : j = i
  · have b : (j == i) = true := by simp [h]
    rw [ite_eq_left h, ite_eq_left b, phase_block hk m _ (fun j => j == i) j b, prefix_phase,
      ZMod.natCast_zmod_val, add_assoc, sub_add_cancel, sub_eq_add_neg]
  · simp [h]

lemma query_one (hk : 2 ≤ k) (m : ℕ) (w : List (Col k)) (hw : (read w).len = 1) :
    equalAt (seq hk m) (read w) ↔ red (phase hk m w false) = red (phase hk m w true) := by
  simp [equalAt, hw, seq, phase]

lemma probe_test (hk : 2 ≤ k) (x : Bool → ZMod m) (i : Bool) (r : ZMod m) :
    equalAt (seq hk m) (read (prefixPair hk x ++ probe hk i r)) ↔ x i = r := by
  rw [query_one hk m _ (probe_len hk x i r), probe_phase, probe_phase]
  cases i <;> simp [red, sub_eq_zero]

end Reset

open Reset

/-- In every base, binary output suffices for a quadratic lower bound,
including partial deterministic factor-equality recognizers. -/
theorem reset_lower (k m : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) :
    ∃ (h : ℕ → Bool) (q : Fin m) (δ : Fin m → Fin k → Fin m) (τ : Fin m → Bool),
      Generates h q δ τ ∧
      ∀ (n : ℕ) (s : Fin n) (f : Fin n → Col k → Option (Fin n)) (out : Fin n → Bool),
        (∀ w, accepts s f out w ↔ equalAt h (w.foldl extend initial)) → m ^ 2 ≤ n := by
  let : NeZero m := ⟨by omega⟩
  obtain ⟨q, δ, τ, gen⟩ := generate hk m
  refine ⟨seq hk m, q, δ, τ, gen, ?_⟩
  intro n s f out correct
  let next (a : Option (Fin n)) (d : Col k) := a.bind (fun z => f z d)
  let reach (x : Bool → ZMod m) := (prefixPair hk x).foldl next (some s)
  have live (x : Bool → ZMod m) : ∃ z, reach x = some z := by
    have resp : equalAt (seq hk m) (read (prefixPair hk x)) := by
      simp [equalAt, prefix_len]
    have acc := (correct (prefixPair hk x)).mpr resp
    change (reach x).any out = true at acc
    cases eq : reach x with
    | none => rw [eq] at acc; contradiction
    | some z => exact ⟨z, rfl⟩
  let code (x : Bool → ZMod m) := Classical.choose (live x)
  have eqn (x : Bool → ZMod m) : reach x = some (code x) := Classical.choose_spec (live x)
  have test (x : Bool → ZMod m) (i : Bool) (r : ZMod m) :
      ((probe hk i r).foldl next (reach x)).any out = true ↔ x i = r := by
    have eq := correct (prefixPair hk x ++ probe hk i r)
    unfold accepts at eq
    rw [List.foldl_append] at eq
    exact eq.trans (probe_test hk x i r)
  have inj : Function.Injective code := by
    intro x y same
    funext i
    apply (test x i (y i)).mp
    rw [eqn, same, ← eqn]
    exact (test y i (y i)).mpr rfl
  simpa only [Fintype.card_fun, Fintype.card_bool, ZMod.card, Fintype.card_fin]
    using Fintype.card_le_of_injective code inj

end FactorBound
