/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.AnalyticFamily
public import LeanPool.Hilbert16.Proof.PositiveWord.ExponentAppend
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Tactic.Linarith

/-!
# Representation accounting for interleaved words

Source: Hilbert16_PowerLowerBound_Proof.tex §3.3, lines 369–378.
Node C09_FoldingWordAccounting. These are actual lists of atoms; no legality or
map-inverse claim is built into the constructors or the accounting results.
-/

@[expose] public section

noncomputable section
namespace Hilbert16.FoldingWordAccounting

/-- A fixed word as a constant coefficient family (source §1.1, lines 72–74). -/
def constantFamily (W : PositiveWord) : PositiveWordFamily := W.map (fun s _ ↦ s)

/-- The two outer-flow atoms, with affine translation and fixed positive exponents.
Source §3.3, lines 330 and 357. -/
def flow (h : ℕ) (c : ℝ) : PositiveWordFamily :=
  let p : ℝ := (h : ℝ) + 1
  have hp : 0 < p := add_pos_of_nonneg_of_pos (Nat.cast_nonneg h) zero_lt_one
  [(fun u ↦ (⟨p * c * u, 1, p, zero_lt_one, hp⟩ : PowerSegment)),
   (fun _ ↦ (⟨0, 1, p⁻¹, zero_lt_one, inv_pos.mpr hp⟩ : PowerSegment))]

/-- Insert one outer flow before each transition and one at the end.
Source §3.3, line 359; i is the index of the first outer flow. -/
def forward (h : ℕ) (c : ℕ → ℝ) (i : ℕ) : List PositiveWord → PositiveWordFamily
  | [] => flow h (c i)
  | T :: Ts => flow h (c i) ++ constantFamily T ++ forward h c (i + 1) Ts

/-- Undo the transitions in reverse order, using the supplied inverse transition
words in their original indexed order. Source §3.3, lines 369–378. -/
def backward (h : ℕ) (c : ℕ → ℝ) (i : ℕ) : List PositiveWord → PositiveWordFamily
  | [] => flow h (-c i)
  | T :: Ts => backward h c (i + 1) Ts ++ constantFamily T ++ flow h (-c i)

/-- A transition in the weight coordinate: Y acts first, then the source steps,
then X. Source §3.3, lines 369–371. -/
def transition {α : Type*} (X Y : PositiveWord) (f : α → PositiveWord)
    (s : List α) : PositiveWord := Y ++ s.flatMap f ++ X

/-- Number of source steps across a finite list of transition blocks. -/
def count {α : Type*} (blocks : List (List α)) : ℕ := (blocks.map List.length).sum

/-- Analytic coefficient families concatenate. Source §1.1, lines 72–74.
Proof: each member of an append belongs to one of the two lists. -/
theorem analytic_append {A B : PositiveWordFamily} {S : Set ℝ}
    (ha : A.AnalyticOn S) (hb : B.AnalyticOn S) : (A ++ B).AnalyticOn S := by
  intro s hs
  rcases List.mem_append.mp hs with hs | hs
  · exact ha s hs
  · exact hb s hs

/-- Constant words have analytic coefficients. Source §1.1, lines 72–74.
Proof: every coefficient is a constant function. -/
theorem constant_analytic (W : PositiveWord) (S : Set ℝ) : (constantFamily W).AnalyticOn S := by
  intro s hs
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hs
  exact ⟨analyticOnNhd_const, analyticOnNhd_const, analyticOnNhd_const⟩

/-- Outer flow coefficients are analytic everywhere. Source §3.3, line 357.
Proof: the first translation is affine; all other coefficients are constant. -/
theorem flow_analytic (h : ℕ) (c : ℝ) (S : Set ℝ) : (flow h c).AnalyticOn S := by
  intro s hs
  simp only [flow, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact ⟨analyticOnNhd_const.mul analyticOnNhd_id,
      analyticOnNhd_const, analyticOnNhd_const⟩
  · exact ⟨analyticOnNhd_const, analyticOnNhd_const, analyticOnNhd_const⟩

/-- Both ordered interleavings have analytic coefficients. Source §3.3, lines 357–378.
Proof: induction concatenating affine outer atoms and constant transition atoms. -/
theorem interleaving_analytic (h : ℕ) (c : ℕ → ℝ) (Ts : List PositiveWord)
    (S : Set ℝ) (i : ℕ) :
    (forward h c i Ts).AnalyticOn S ∧ (backward h c i Ts).AnalyticOn S := by
  induction Ts generalizing i with
  | nil => exact ⟨flow_analytic h (c i) S, flow_analytic h (-c i) S⟩
  | cons T Ts ih =>
    exact ⟨analytic_append (analytic_append (flow_analytic _ _ _) (constant_analytic _ _))
        (ih (i + 1)).1,
      analytic_append (analytic_append (ih (i + 1)).2 (constant_analytic _ _))
        (flow_analytic _ _ _)⟩

/-- Exact length of either interleaving. Source §3.3, lines 369–372.
Proof: each transition is used once and there are length(Ts)+1 two-atom flows. -/
theorem interleaving_length (h : ℕ) (c : ℕ → ℝ) (Ts : List PositiveWord) (i : ℕ) :
    (forward h c i Ts).length = count Ts + 2 * (Ts.length + 1) ∧
    (backward h c i Ts).length = count Ts + 2 * (Ts.length + 1) := by
  induction Ts generalizing i with
  | nil => simp [forward, backward, flow, count]
  | cons T Ts ih =>
    obtain ⟨hf, hb⟩ := ih (i + 1)
    simp only [forward, backward, List.length_append, constantFamily, List.length_map,
      flow, List.length_cons, List.length_nil, hf, hb, count, List.map_cons, List.sum_cons]
    constructor <;> omega

/-- The outer atoms have exponent product one. Source §3.3, line 330.
Proof: their exponents are p and p inverse, with p=h+1 positive. -/
theorem flow_product (h : ℕ) (c u : ℝ) : ((flow h c).word u).exponentProduct = 1 := by
  have hp : (h : ℝ) + 1 ≠ 0 := ne_of_gt (by positivity)
  simp [flow, PositiveWordFamily.word, PositiveWord.exponentProduct, hp]

/-- Product-one transitions give product-one interleavings in either direction.
Source §3.3, line 378. Proof: induction and multiplicativity under concatenation. -/
theorem interleaving_product (h : ℕ) (c : ℕ → ℝ) (Ts : List PositiveWord)
    (ht : ∀ T ∈ Ts, T.exponentProduct = 1) (i : ℕ) (u : ℝ) :
    ((forward h c i Ts).word u).exponentProduct = 1 ∧
    ((backward h c i Ts).word u).exponentProduct = 1 := by
  induction Ts generalizing i with
  | nil => exact ⟨flow_product _ _ _, flow_product _ _ _⟩
  | cons T Ts ih =>
    have hT := ht T (by simp)
    have hs := ih (fun V hv ↦ ht V (by simp [hv])) (i + 1)
    have happ (A B : PositiveWordFamily) :
        ((A ++ B).word u).exponentProduct =
          (A.word u).exponentProduct * (B.word u).exponentProduct := by
      simp only [PositiveWordFamily.word, List.map_append, PositiveWord.exponentProduct_append]
    have hconst : ((constantFamily T).word u).exponentProduct = 1 := by
      simpa [constantFamily, PositiveWordFamily.word, List.map_map, Function.comp_def] using hT
    simp only [forward, backward, happ, flow_product, hconst, hs.1, hs.2, mul_one, and_self]

/-- Concatenating bounded source words bounds the total source length.
Source §3.3, lines 369–372. Proof: induction adds one summand bounded by a. -/
theorem flatMap_length_le {α : Type*} (f : α → PositiveWord) (s : List α) (a : ℕ)
    (hf : ∀ x, (f x).length ≤ a) : (s.flatMap f).length ≤ s.length * a := by
  induction s with
  | nil => simp
  | cons x s ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    nlinarith [hf x]

/-- Multiplicativity gives product one for a finite source path.
Source §3.3, lines 369–378. Proof: induction over the path. -/
theorem flatMap_product {α : Type*} (f : α → PositiveWord) (s : List α)
    (hf : ∀ x, (f x).exponentProduct = 1) : PositiveWord.exponentProduct (s.flatMap f) = 1 := by
  induction s with
  | nil => rfl
  | cons x s ih => simp [List.flatMap_cons, PositiveWord.exponentProduct_append, hf, ih]

/-- A transition has the source-step cost plus one pair of coordinate words.
Source §3.3, lines 369–372. Proof: append lengths and the finite source bound. -/
theorem transition_length {α : Type*} (X Y : PositiveWord) (f : α → PositiveWord)
    (s : List α) (a c : ℕ) (hXY : X.length + Y.length ≤ c)
    (hf : ∀ x, (f x).length ≤ a) : (transition X Y f s).length ≤ s.length * a + c := by
  have hs := flatMap_length_le f s a hf
  simp only [transition, List.length_append]
  omega

/-- Coordinate exponent products cancel around the source path.
Source §3.3, line 378. Proof: append multiplicativity and the source product. -/
theorem transition_product {α : Type*} (X Y : PositiveWord) (f : α → PositiveWord)
    (s : List α) (hXY : Y.exponentProduct * X.exponentProduct = 1)
    (hf : ∀ x, (f x).exponentProduct = 1) :
    (transition X Y f s).exponentProduct = 1 := by
  simpa [transition, PositiveWord.exponentProduct_append, flatMap_product f s hf] using hXY

/-- Summing transition costs counts all source steps and all coordinate pairs.
Source §3.3, lines 369–372. Proof: induction on blocks, adding the transition bound. -/
theorem transitions_length {α : Type*} (X Y : PositiveWord) (f : α → PositiveWord)
    (blocks : List (List α)) (a c : ℕ) (hXY : X.length + Y.length ≤ c)
    (hf : ∀ x, (f x).length ≤ a) :
    count (blocks.map (transition X Y f)) ≤ count blocks * a + blocks.length * c := by
  induction blocks with
  | nil => simp [count]
  | cons s blocks ih =>
    have hs := transition_length X Y f s a c hXY hf
    simp only [count, List.map_cons, List.sum_cons, List.length_cons] at *
    nlinarith

/-- The source's total budget for any partition into P transitions of Q source steps.
Source §3.3, lines 369–372. The reverse path is accounted for by using reverse source
lists and the supplied inverse blocks, which preserve both counts.
Proof: substitute the transition sum bound into the exact interleaving length. -/
theorem accounting {α : Type*} (X Y : PositiveWord) (f : α → PositiveWord)
    (blocks : List (List α)) (h : ℕ) (outer : ℕ → ℝ) (a c : ℕ)
    (hXY : X.length + Y.length ≤ c) (hf : ∀ x, (f x).length ≤ a)
    (hp : Y.exponentProduct * X.exponentProduct = 1)
    (hfp : ∀ x, (f x).exponentProduct = 1) :
    let Ts := blocks.map (transition X Y f)
    (forward h outer 0 Ts).length ≤ count blocks * a + blocks.length * c +
      2 * (blocks.length + 1) ∧
    (backward h outer 0 Ts).length ≤ count blocks * a + blocks.length * c +
      2 * (blocks.length + 1) ∧
    (forward h outer 0 Ts).AnalyticOn Set.univ ∧
    (backward h outer 0 Ts).AnalyticOn Set.univ ∧
    ∀ u, ((forward h outer 0 Ts).word u).exponentProduct = 1 ∧
      ((backward h outer 0 Ts).word u).exponentProduct = 1 := by
  dsimp only
  have hl := interleaving_length h outer (blocks.map (transition X Y f)) 0
  have ht := transitions_length X Y f blocks a c hXY hf
  have ha := interleaving_analytic h outer (blocks.map (transition X Y f)) Set.univ 0
  refine ⟨?_, ?_, ha.1, ha.2, ?_⟩
  · rw [hl.1, List.length_map]; omega
  · rw [hl.2, List.length_map]; omega
  · intro u
    apply interleaving_product
    intro T hT
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hT
    exact transition_product X Y f s hp hfp

end Hilbert16.FoldingWordAccounting
