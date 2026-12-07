/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3CodingCount
public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3CodingDefect
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Physical-block records and codes

Álvarez, Becher and Carton, JCSS 103 (2019), Theorem 1.
Block boundaries are measured in physical transition time, but
only primary letters are charged. Causal replay uses the oracle
to reconstruct the interleaving of the two primary words.
-/

@[expose] public section



namespace Agafonov.Becher.A3

open Filter Topology
open scoped BigOperators ENNReal

noncomputable section

/-- Theorem 1: the endpoint and three finite histories of a segment. -/
structure RowBlock (a q : ℕ) where
  /-- Driver cursor at the end of the row block. -/
  cursor : Cursors (Fin q)
  /-- Primary letters read in the distinguished row. -/
  selected : List (Fin a)
  /-- Primary letters read outside the distinguished row. -/
  skipped : List (Fin a)
  /-- All primary letters of the block in their original order. -/
  primary : List (Fin a)

/-- Theorem 1: follow the serial schedule from arbitrary cursors. -/
def rowBlock {a b q : ℕ} (M : CompleteDriver a b (Fin q)) (p : Fin q)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (c : Cursors (Fin q)) : ℕ → RowBlock a q
  | 0 => ⟨c, [], [], []⟩
  | n+1 =>
      let v := rowBlock M p x y (M.next x y c) n
      match M.table c.state with
      | .inl _ =>
          if c.state = p then
            { v with selected := x c.left :: v.selected,
                     primary := x c.left :: v.primary }
          else
            { v with skipped := x c.left :: v.skipped,
                     primary := x c.left :: v.primary }
      | .inr _ => v

private theorem row_block_cursor_succ {a b q : ℕ}
    (M : CompleteDriver a b (Fin q)) (p : Fin q)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (c : Cursors (Fin q)) (n : ℕ) :
    (rowBlock M p x y c (n+1)).cursor =
      (rowBlock M p x y (M.next x y c) n).cursor := by
  cases ht : M.table c.state with
  | inl f =>
      by_cases hp : c.state = p
      · simp only [rowBlock, ht, ite_eq_left hp]
      · simp only [rowBlock, ht, ite_eq_right hp]
  | inr f => simp only [rowBlock, ht]

/-- Theorem 1: the segment endpoint is the actual driver endpoint. -/
theorem row_block_cursor {a b q : ℕ} (M : CompleteDriver a b (Fin q))
    (p : Fin q) (x : ℕ → Fin a) (y : ℕ → Fin b) (T n : ℕ) :
    (rowBlock M p x y (M.run x y T) n).cursor = M.run x y (T+n) := by
  induction n generalizing T with
  | zero => rfl
  | succ n ih =>
      rw [row_block_cursor_succ]
      change (rowBlock M p x y (M.run x y (T+1)) n).cursor = _
      rw [ih, show T+1+n = T+(n+1) by omega]

/-- Theorem 1: precisely the primary letters are partitioned. -/
theorem row_block_lengths {a b q : ℕ} (M : CompleteDriver a b (Fin q))
    (p : Fin q) (x : ℕ → Fin a) (y : ℕ → Fin b) (c : Cursors (Fin q)) (n : ℕ) :
    (rowBlock M p x y c n).selected.length +
      (rowBlock M p x y c n).skipped.length =
        (rowBlock M p x y c n).primary.length ∧
      (rowBlock M p x y c n).primary.length ≤ n := by
  induction n generalizing c with
  | zero => exact ⟨rfl, Nat.zero_le _⟩
  | succ n ih =>
      obtain ⟨he,hb⟩ := ih (M.next x y c)
      cases ht : M.table c.state with
      | inl f =>
          by_cases hp : c.state = p
          · simp only [rowBlock,ht,ite_eq_left hp,List.length_cons]
            omega
          · simp only [rowBlock,ht,ite_eq_right hp,List.length_cons]
            omega
      | inr f =>
          simp only [rowBlock,ht]
          exact ⟨he,hb.trans (Nat.le_succ n)⟩

private theorem row_prefix_cons {a : ℕ} (x : ℕ → Fin a) (n : ℕ) :
    prefixList x (n+1) = x 0 :: prefixList (fun i => x (i+1)) n := by
  unfold prefixList
  rw [List.ofFn_succ]
  rfl

private theorem row_primary_succ_left {a b q : ℕ}
    (M : CompleteDriver a b (Fin q)) (p : Fin q) (x : ℕ → Fin a) (y : ℕ → Fin b)
    (c : Cursors (Fin q)) (n : ℕ) (f : Fin a → Fin q)
    (ht : M.table c.state = Sum.inl f) :
    (rowBlock M p x y c (n+1)).primary =
      x c.left :: (rowBlock M p x y (M.next x y c) n).primary := by
  by_cases hp : c.state = p
  · simp only [rowBlock,ht,ite_eq_left hp]
  · simp only [rowBlock,ht,ite_eq_right hp]

/-- Theorem 1: recover the exact consumed primary segment. -/
theorem row_block_primary {a b q : ℕ} (M : CompleteDriver a b (Fin q))
    (p : Fin q) (x : ℕ → Fin a) (y : ℕ → Fin b) (c : Cursors (Fin q)) (n : ℕ) :
    (rowBlock M p x y c n).cursor.left =
      c.left + (rowBlock M p x y c n).primary.length ∧
    (rowBlock M p x y c n).primary =
      prefixList (fun j => x (c.left+j)) (rowBlock M p x y c n).primary.length := by
  induction n generalizing c with
  | zero => exact ⟨rfl,(prefix_zero _).symm⟩
  | succ n ih =>
      have h := ih (M.next x y c)
      cases ht : M.table c.state with
      | inl f =>
          have hpos : (M.next x y c).left = c.left+1 := by
            simp only [CompleteDriver.next,ht]
          have hf : (fun i : ℕ => x (c.left+(i+1))) =
              (fun i : ℕ => x ((M.next x y c).left+i)) := by
            funext i
            rw [hpos]
            exact congrArg x (by omega)
          rw [row_block_cursor_succ,row_primary_succ_left M p x y c n f ht]
          constructor
          · rw [List.length_cons,h.1,hpos]
            omega
          · rw [List.length_cons,row_prefix_cons]
            rw [hf,Nat.add_zero]
            exact congrArg (List.cons (x c.left)) h.2
      | inr f =>
          have hpos : (M.next x y c).left = c.left := by
            simp only [CompleteDriver.next,ht]
          rw [hpos] at h
          simp only [rowBlock,ht]
          exact h

/-- Theorem 1: no interleaving mask is needed. The next tape and
the choice of primary word are known before the next read. -/
theorem row_block_replay {a b q : ℕ} (M : CompleteDriver a b (Fin q))
    (p : Fin q) (x x' : ℕ → Fin a) (y : ℕ → Fin b) (c : Cursors (Fin q)) (n : ℕ)
    (hs : (rowBlock M p x y c n).selected = (rowBlock M p x' y c n).selected)
    (hu : (rowBlock M p x y c n).skipped = (rowBlock M p x' y c n).skipped) :
    (rowBlock M p x y c n).cursor = (rowBlock M p x' y c n).cursor ∧
      (rowBlock M p x y c n).primary = (rowBlock M p x' y c n).primary := by
  induction n generalizing c with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
      cases ht : M.table c.state with
      | inl f =>
          by_cases hp : c.state = p
          · simp only [rowBlock,ht,ite_eq_left hp] at hs hu ⊢
            obtain ⟨hc,hs'⟩ := List.cons.inj hs
            have hn : M.next x y c = M.next x' y c := by
              simp only [CompleteDriver.next,ht,hc]
            rw [← hn] at hs' hu ⊢
            obtain ⟨he,hw⟩ := ih (M.next x y c) hs' hu
            exact ⟨he,congrArg₂ List.cons hc hw⟩
          · simp only [rowBlock,ht,ite_eq_right hp] at hs hu ⊢
            obtain ⟨hc,hu'⟩ := List.cons.inj hu
            have hn : M.next x y c = M.next x' y c := by
              simp only [CompleteDriver.next,ht,hc]
            rw [← hn] at hs hu' ⊢
            obtain ⟨he,hw⟩ := ih (M.next x y c) hs hu'
            exact ⟨he,congrArg₂ List.cons hc hw⟩
      | inr f =>
          have hn : M.next x y c = M.next x' y c := by
            simp only [CompleteDriver.next,ht]
          simp only [rowBlock,ht] at hs hu ⊢
          rw [← hn] at hs hu ⊢
          exact ih (M.next x y c) hs hu

/-- Theorem 1: the log gain of a finite selected word. -/
def rowWordScore {a : ℕ} (r : LetterDistribution a) (u : List (Fin a)) : ℝ :=
  (u.map (fun c => Real.log ((a : ℝ)*r.prob c))).sum

private theorem row_word_score_cons {a : ℕ} (r : LetterDistribution a)
    (c : Fin a) (u : List (Fin a)) :
    rowWordScore r (c::u) = Real.log ((a : ℝ)*r.prob c) + rowWordScore r u := rfl

theorem row_score_succ {a b q : ℕ} (M : CompleteDriver a b (Fin q))
    (p : Fin q) (r : LetterDistribution a) (x : ℕ → Fin a) (y : ℕ → Fin b) (T : ℕ) :
    codingPrimaryRowScore M x y p r (T+1) =
      codingPrimaryRowScore M x y p r T +
        (if (M.run x y T).state = p then
          Real.log ((a : ℝ)*r.prob (x (M.run x y T).left)) else 0) := by
  classical
  unfold codingPrimaryRowScore
  rw [Finset.sum_range_succ]

/-- Theorem 1: the selected-word score is the physical-time score
increment; the marked state must be a primary-reading state. -/
theorem row_block_score {a b q : ℕ} (M : CompleteDriver a b (Fin q))
    (p : Fin q) (hleft : M.leftSide p) (r : LetterDistribution a)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (T n : ℕ) :
    rowWordScore r (rowBlock M p x y (M.run x y T) n).selected =
      codingPrimaryRowScore M x y p r (T+n) - codingPrimaryRowScore M x y p r T := by
  classical
  induction n generalizing T with
  | zero => simp [rowBlock,rowWordScore]
  | succ n ih =>
      have hn : M.next x y (M.run x y T) = M.run x y (T+1) := rfl
      have htime : T+(n+1) = T+1+n := by omega
      have hstep := row_score_succ M p r x y T
      cases ht : M.table (M.run x y T).state with
      | inl f =>
          by_cases hp : (M.run x y T).state = p
          · rw [ite_eq_left hp] at hstep
            simp only [rowBlock,ht,ite_eq_left hp,row_word_score_cons]
            rw [hn,ih,htime]
            linarith only [hstep]
          · rw [ite_eq_right hp] at hstep
            simp only [rowBlock,ht,ite_eq_right hp]
            rw [hn,ih,htime]
            linarith only [hstep]
      | inr f =>
          have hp : (M.run x y T).state ≠ p := by
            intro he
            have hb : M.table p = Sum.inr f := by rw [← he]; exact ht
            simp [CompleteDriver.leftSide,hb] at hleft
          rw [ite_eq_right hp] at hstep
          simp only [rowBlock,ht]
          rw [hn,ih,htime]
          linarith only [hstep]

private theorem row_mass_pos {a : ℕ} (r : LetterDistribution a)
    (hr : ∀ c, 0 < r.prob c) (u : List (Fin a)) : 0 < r.wordMass u := by
  induction u with
  | nil => exact zero_lt_one
  | cons c u ih =>
      rw [LetterDistribution.wordMass_cons]
      exact mul_pos (hr c) ih

private theorem row_score_log_mass {a : ℕ} (ha : 0 < a)
    (r : LetterDistribution a) (hr : ∀ c, 0 < r.prob c) (u : List (Fin a)) :
    rowWordScore r u = (u.length : ℝ)*Real.log (a : ℝ) + Real.log (r.wordMass u) := by
  have haR : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  induction u with
  | nil => simp [rowWordScore]
  | cons c u ih =>
      rw [row_word_score_cons,LetterDistribution.wordMass_cons,List.length_cons,
        Nat.cast_add,Nat.cast_one,Real.log_mul haR (hr c).ne',
        Real.log_mul (hr c).ne' (row_mass_pos r hr u).ne']
      linarith only [ih]

/-- Theorem 1: two bounded words, represented by the existing
finite enumeration. All reachable pairs have total length at most k. -/
abbrev RowRecord (a k : ℕ) := ShortWords a (k+1) × ShortWords a (k+1)

/-- Decode the distinguished and remaining words of a row record. -/
def rowDecode {a k : ℕ} (e : RowRecord a k) : List (Fin a) × List (Fin a) :=
  (decodeShortOutput e.1,decodeShortOutput e.2)

/-- Encode the two bounded words of a row record. -/
def rowEncode {a k : ℕ} (u v : List (Fin a))
    (hu : u.length ≤ k) (hv : v.length ≤ k) : RowRecord a k :=
  (encodeShortOutput ⟨u,Nat.lt_succ_of_le hu⟩,
    encodeShortOutput ⟨v,Nat.lt_succ_of_le hv⟩)

@[simp] theorem row_decode_encode {a k : ℕ} (u v : List (Fin a))
    (hu : u.length ≤ k) (hv : v.length ≤ k) :
    rowDecode (rowEncode u v hu hv) = (u,v) := by
  simp [rowDecode,rowEncode]

private def rowWordWeight {a k : ℕ} (r : LetterDistribution a)
    (u : ShortWords a (k + 1)) : ℝ :=
  (((k+1 : ℕ) : ℝ))⁻¹ * r.wordMass (decodeShortOutput u)

private theorem row_word_weight_pos {a k : ℕ} (r : LetterDistribution a)
    (hr : ∀ c, 0 < r.prob c) (u : ShortWords a (k + 1)) : 0 < rowWordWeight r u :=
  mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos k))) (row_mass_pos r hr _)

private theorem row_word_weight_sum {a k : ℕ} (r : LetterDistribution a) :
    ∑ u : ShortWords a (k+1), rowWordWeight r u = 1 := by
  classical
  have hrow (j : Fin (k+1)) :
      (∑ v : Fin j.val → Fin a, rowWordWeight r ⟨j,v⟩) = (((k+1 : ℕ) : ℝ))⁻¹ := by
    change (∑ v : Fin j.val → Fin a,
      (((k+1 : ℕ) : ℝ))⁻¹ * r.wordMass (List.ofFn v)) = _
    rw [← Finset.mul_sum,r.sum_wordMass,mul_one]
  change (∑ u : Σ j : Fin (k+1), Fin j.val → Fin a, rowWordWeight r u) = 1
  rw [Fintype.sum_sigma]
  simp_rw [hrow]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fin]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))

private theorem row_word_weight_log {a k : ℕ} (r : LetterDistribution a)
    (hr : ∀ c, 0 < r.prob c) (u : ShortWords a (k + 1)) :
    Real.log (rowWordWeight r u) =
      -Real.log (((k+1 : ℕ) : ℝ)) + Real.log (r.wordMass (decodeShortOutput u)) := by
  have hk : (((k+1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [rowWordWeight,Real.log_mul (inv_ne_zero hk) (row_mass_pos r hr _).ne',Real.log_inv]

private def rowRecordWeight {a k : ℕ} (ha : 0 < a) (r : LetterDistribution a)
    (e : RowRecord a k) : ℝ :=
  rowWordWeight r e.1 * rowWordWeight (LetterDistribution.uniform a ha) e.2

private theorem row_record_weight_pos {a k : ℕ} (ha : 0 < a)
    (r : LetterDistribution a) (hr : ∀ c, 0 < r.prob c) (e : RowRecord a k) :
    0 < rowRecordWeight ha r e :=
  mul_pos (row_word_weight_pos r hr e.1)
    (row_word_weight_pos (LetterDistribution.uniform a ha)
      (fun _ => inv_pos.mpr (Nat.cast_pos.mpr ha)) e.2)

private theorem row_record_weight_sum {a k : ℕ} (ha : 0 < a)
    (r : LetterDistribution a) : ∑ e : RowRecord a k, rowRecordWeight ha r e = 1 := by
  classical
  unfold rowRecordWeight
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ u : ShortWords a (k+1), rowWordWeight r u *
        (∑ v : ShortWords a (k+1), rowWordWeight (LetterDistribution.uniform a ha) v) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum]
    _ = 1 := by
      rw [row_word_weight_sum (k := k) (LetterDistribution.uniform a ha)]
      simp only [mul_one]
      exact row_word_weight_sum r

/-- Theorem 1: two length headers and one letter of rounding, in nats. -/
def rowHeader (a k : ℕ) : ℝ :=
  Real.log (a : ℝ) + 2*Real.log (((k+1 : ℕ) : ℝ))

private theorem row_record_weight_log {a k : ℕ} (ha : 0 < a)
    (r : LetterDistribution a) (hr : ∀ c, 0 < r.prob c) (e : RowRecord a k) :
    Real.log (rowRecordWeight ha r e) =
      rowWordScore r (rowDecode e).1 -
        (((rowDecode e).1.length : ℝ)+((rowDecode e).2.length : ℝ))*Real.log (a : ℝ) -
          2*Real.log (((k+1 : ℕ) : ℝ)) := by
  have hu : ∀ c, 0 < (LetterDistribution.uniform a ha).prob c :=
    fun _ => inv_pos.mpr (Nat.cast_pos.mpr ha)
  have h := row_score_log_mass ha r hr (decodeShortOutput e.1)
  change Real.log (rowWordWeight r e.1 *
      rowWordWeight (LetterDistribution.uniform a ha) e.2) =
    rowWordScore r (decodeShortOutput e.1) -
      (((decodeShortOutput e.1).length : ℝ)+((decodeShortOutput e.2).length : ℝ))*
        Real.log (a : ℝ) - 2*Real.log (((k+1 : ℕ) : ℝ))
  rw [Real.log_mul (row_word_weight_pos r hr e.1).ne'
      (row_word_weight_pos (LetterDistribution.uniform a ha) hu e.2).ne',
    row_word_weight_log r hr e.1,row_word_weight_log (LetterDistribution.uniform a ha) hu e.2,
    LetterDistribution.uniform_wordMass,Real.log_inv,Real.log_pow]
  linarith only [h]

/-- Theorem 1: the physical-block codebook charges exactly the
primary letters, with logarithmic overhead and the marked gain. -/
theorem row_physical_codebook {a k : ℕ} (ha : 2 ≤ a) (hk : 0 < k)
    (r : LetterDistribution a) (hr : ∀ c, 0 < r.prob c) :
    ∃ code : RowRecord a k → List (Fin a),
      PrefixFree code ∧ (∀ e, code e ≠ []) ∧
      ∀ e, ((code e).length : ℝ)*Real.log (a : ℝ) ≤
        (((rowDecode e).1.length : ℝ)+((rowDecode e).2.length : ℝ))*
          Real.log (a : ℝ) + rowHeader a k - rowWordScore r (rowDecode e).1 := by
  have haP : 0 < a := by omega
  let f : Fin (k+1) → RowRecord a k := fun j =>
    (⟨j,fun _ => ⟨0,haP⟩⟩,⟨⟨0,Nat.succ_pos k⟩,fun _ => ⟨0,haP⟩⟩)
  have hf : Function.Injective f := by
    intro i j h
    exact congrArg (fun e : RowRecord a k => e.1.1) h
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin] at hcard
  have hcard' : 2 ≤ Fintype.card (RowRecord a k) := by omega
  obtain ⟨code,hfree,hne,hcost⟩ :=
    exists_prefix_code_of_weights a ha hcard' (rowRecordWeight haP r)
      (row_record_weight_pos haP r hr) (row_record_weight_sum haP r).le
  have haR : 1 < (a : ℝ) := by exact_mod_cast (show 1 < a by omega)
  have hL := Real.log_pos haR
  refine ⟨code,hfree,hne,fun e => ?_⟩
  have h := hcost e
  change ((code e).length : ℝ) <
    1-Real.log (rowRecordWeight haP r e)/Real.log (a : ℝ) at h
  have hm := mul_lt_mul_of_pos_right h hL
  rw [sub_mul,one_mul,div_mul_cancel₀ _ hL.ne'] at hm
  rw [row_record_weight_log haP r hr e] at hm
  unfold rowHeader
  linarith only [hm]

/-- Theorem 1: a sufficiently long physical block makes the
header charge negligible compared with the positive gain. -/
theorem row_header_small (a : ℕ) (g : ℝ) (hg : 0 < g) :
    ∃ k : ℕ, 0 < k ∧ rowHeader a k ≤ (g/4)*(k : ℝ) := by
  have ht : Tendsto (fun z : ℝ => Real.log z / (z-1)) atTop (𝓝 0) := by
    simpa only [pow_one,one_mul,sub_eq_add_neg] using
      Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) (-1) 1 one_ne_zero
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    (ht.eventually (gt_mem_nhds (show (0 : ℝ) < g/16 by positivity)))
  obtain ⟨k,hk⟩ := exists_nat_gt (max T (max 1 (8*Real.log (a : ℝ)/g)))
  have hkR : (1 : ℝ) < k :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right T _)) hk
  have hkP : 0 < (k : ℝ) := zero_lt_one.trans hkR
  have hkT : T ≤ (k : ℝ)+1 := by
    have h := (le_max_left T (max 1 (8*Real.log (a : ℝ)/g))).trans hk.le
    linarith
  have hx := hT ((k : ℝ)+1) hkT
  change Real.log ((k : ℝ)+1)/((k : ℝ)+1-1) < g/16 at hx
  rw [show (k : ℝ)+1-1 = (k : ℝ) by ring] at hx
  have hl := (div_lt_iff₀ hkP).mp hx
  have hb : 8*Real.log (a : ℝ)/g < (k : ℝ) :=
    lt_of_le_of_lt ((le_max_right 1 _).trans (le_max_right T _)) hk
  have hb' := (div_lt_iff₀ hg).mp hb
  refine ⟨k,Nat.cast_pos.mp hkP,?_⟩
  unfold rowHeader
  rw [Nat.cast_add,Nat.cast_one]
  nlinarith only [hl,hb']

/-- Theorem 1: enumerate the two words of the actual j-th block. -/
def rowRecordAt {a b q : ℕ} (M : CompleteDriver a b (Fin q)) (p : Fin q)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (k j : ℕ) : RowRecord a k := by
  let B := rowBlock M p x y (M.run x y (j*k)) k
  have h : B.selected.length+B.skipped.length=B.primary.length ∧ B.primary.length≤k :=
    row_block_lengths M p x y (M.run x y (j*k)) k
  exact rowEncode B.selected B.skipped
    (by have he := h.1; have hb := h.2; omega)
    (by have he := h.1; have hb := h.2; omega)

theorem row_record_at_decode {a b q : ℕ} (M : CompleteDriver a b (Fin q))
    (p : Fin q) (x : ℕ → Fin a) (y : ℕ → Fin b) (k j : ℕ) :
    rowDecode (rowRecordAt M p x y k j) =
      ((rowBlock M p x y (M.run x y (j*k)) k).selected,
        (rowBlock M p x y (M.run x y (j*k)) k).skipped) := by
  unfold rowRecordAt
  exact row_decode_encode _ _ _ _

/-- Theorem 1: history of complete physical blocks. -/
def rowRecords {a b q : ℕ} (M : CompleteDriver a b (Fin q)) (p : Fin q)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (k : ℕ) : ℕ → List (RowRecord a k)
  | 0 => []
  | n+1 => rowRecords M p x y k n ++ [rowRecordAt M p x y k n]

@[simp] theorem row_records_length {a b q : ℕ} (M : CompleteDriver a b (Fin q))
    (p : Fin q) (x : ℕ → Fin a) (y : ℕ → Fin b) (k n : ℕ) :
    (rowRecords M p x y k n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rowRecords,List.length_append,List.length_singleton,ih]

theorem row_records_encoded_succ {a b q : ℕ}
    (M : CompleteDriver a b (Fin q)) (p : Fin q) (x : ℕ → Fin a) (y : ℕ → Fin b)
    (k n : ℕ) (code : RowRecord a k → List (Fin a)) :
    (rowRecords M p x y k (n+1)).flatMap code =
      (rowRecords M p x y k n).flatMap code ++ code (rowRecordAt M p x y k n) := by
  simp [rowRecords,List.flatMap_append]

theorem row_records_output_ge {a b q : ℕ} (M : CompleteDriver a b (Fin q))
    (p : Fin q) (x : ℕ → Fin a) (y : ℕ → Fin b) (k n : ℕ)
    (code : RowRecord a k → List (Fin a)) (hne : ∀ e, code e ≠ []) :
    n ≤ ((rowRecords M p x y k n).flatMap code).length := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
      rw [row_records_encoded_succ,List.length_append]
      have h := List.length_pos_iff.mpr (hne (rowRecordAt M p x y k n))
      omega

/-- Theorem 1: sum complete-block costs and telescope the score. -/
theorem row_records_charge {a b q : ℕ} (M : CompleteDriver a b (Fin q))
    (p : Fin q) (hp : M.leftSide p) (r : LetterDistribution a)
    (x : ℕ → Fin a) (y : ℕ → Fin b) (k n : ℕ) (code : RowRecord a k → List (Fin a))
    (hcode : ∀ e, ((code e).length : ℝ) * Real.log (a : ℝ) ≤
      (((rowDecode e).1.length : ℝ) + ((rowDecode e).2.length : ℝ)) * Real.log (a : ℝ) +
        rowHeader a k - rowWordScore r (rowDecode e).1) :
    (((rowRecords M p x y k n).flatMap code).length : ℝ)*Real.log (a : ℝ) ≤
      ((M.run x y (n*k)).left : ℝ)*Real.log (a : ℝ) +
        (n : ℝ)*rowHeader a k - codingPrimaryRowScore M x y p r (n*k) := by
  classical
  induction n with
  | zero => simp [rowRecords,CompleteDriver.run,codingPrimaryRowScore]
  | succ n ih =>
      let B := rowBlock M p x y (M.run x y (n*k)) k
      have hlen : B.selected.length+B.skipped.length=B.primary.length :=
        (row_block_lengths M p x y (M.run x y (n*k)) k).1
      have hlenR : (B.selected.length : ℝ)+(B.skipped.length : ℝ) =
          (B.primary.length : ℝ) := by exact_mod_cast hlen
      have hs : rowWordScore r B.selected =
          codingPrimaryRowScore M x y p r (n*k+k)-codingPrimaryRowScore M x y p r (n*k) :=
        row_block_score M p hp r x y (n*k) k
      have hleft : (M.run x y (n*k+k)).left =
          (M.run x y (n*k)).left+B.primary.length := by
        rw [← row_block_cursor M p x y (n*k) k]
        exact (row_block_primary M p x y (M.run x y (n*k)) k).1
      have hleftR : ((M.run x y (n*k+k)).left : ℝ) =
          ((M.run x y (n*k)).left : ℝ)+(B.primary.length : ℝ) := by exact_mod_cast hleft
      have hc := hcode (rowRecordAt M p x y k n)
      rw [row_record_at_decode] at hc
      change ((code (rowRecordAt M p x y k n)).length : ℝ)*Real.log (a : ℝ) ≤
        ((B.selected.length : ℝ)+(B.skipped.length : ℝ))*Real.log (a : ℝ) +
          rowHeader a k-rowWordScore r B.selected at hc
      rw [hlenR,hs] at hc
      rw [row_records_encoded_succ,List.length_append,Nat.cast_add,Nat.cast_succ,
        Nat.succ_mul,hleftR]
      nlinarith only [ih,hc]

private theorem row_prefix_mono {a : ℕ} (x : ℕ → Fin a)
    {m n : ℕ} (h : m ≤ n) : (prefixList x m).IsPrefix (prefixList x n) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [prefix_add]
  exact List.prefix_append _ _

/-- Theorem 1: prefix cancellation at equal physical block counts. -/
theorem row_coded_records_eq {a k : ℕ} (code : RowRecord a k → List (Fin a))
    (hfree : PrefixFree code) (hne : ∀ e, code e ≠ [])
    (u v : List (RowRecord a k)) (hlen : u.length = v.length)
    (z : ℕ → Fin a)
    (hu : u.flatMap code = prefixList z (u.flatMap code).length)
    (hv : v.flatMap code = prefixList z (v.flatMap code).length) :
    u = v := by
  let N := max (u.flatMap code).length (v.flatMap code).length
  have hup : (u.flatMap code).IsPrefix (prefixList z N) := by
    have h : (prefixList z (u.flatMap code).length).IsPrefix (prefixList z N) :=
      row_prefix_mono z (le_max_left _ _)
    obtain ⟨w,hw⟩ := h
    exact ⟨w,(congrArg (fun l => l ++ w) hu).trans hw⟩
  have hvp : (v.flatMap code).IsPrefix (prefixList z N) := by
    have h : (prefixList z (v.flatMap code).length).IsPrefix (prefixList z N) :=
      row_prefix_mono z (le_max_right _ _)
    obtain ⟨w,hw⟩ := h
    exact ⟨w,(congrArg (fun l => l ++ w) hv).trans hw⟩
  rcases List.prefix_or_prefix_of_prefix hup hvp with h | h
  · exact (flatMap_cancel a code hfree hne u v h).eq_of_length hlen
  · exact ((flatMap_cancel a code hfree hne v u h).eq_of_length hlen.symm).symm

/-- Theorem 1: reconstruct the whole primary prefix from equal
complete-block histories and the common oracle. -/
theorem row_records_replay {a b q : ℕ} (M : CompleteDriver a b (Fin q))
    (p : Fin q) (x x' : ℕ → Fin a) (y : ℕ → Fin b) (k n : ℕ)
    (h : rowRecords M p x y k n = rowRecords M p x' y k n) :
    M.run x y (n*k) = M.run x' y (n*k) ∧
      prefixList x (M.run x y (n*k)).left = prefixList x' (M.run x' y (n*k)).left := by
  induction n with
  | zero => simp [CompleteDriver.run]
  | succ n ih =>
      change rowRecords M p x y k n ++ [rowRecordAt M p x y k n] =
        rowRecords M p x' y k n ++ [rowRecordAt M p x' y k n] at h
      obtain ⟨hprev,hcode⟩ := List.append_inj' h (by simp)
      obtain ⟨hc,hw⟩ := ih hprev
      have he := congrArg rowDecode (List.cons.inj hcode).1
      rw [row_record_at_decode,row_record_at_decode] at he
      have hs := congrArg Prod.fst he
      have hu := congrArg Prod.snd he
      change (rowBlock M p x y (M.run x y (n*k)) k).selected =
        (rowBlock M p x' y (M.run x' y (n*k)) k).selected at hs
      change (rowBlock M p x y (M.run x y (n*k)) k).skipped =
        (rowBlock M p x' y (M.run x' y (n*k)) k).skipped at hu
      rw [← hc] at hs hu
      obtain ⟨hec,hew⟩ := row_block_replay M p x x' y (M.run x y (n*k)) k hs hu
      have hce : (rowBlock M p x y (M.run x y (n*k)) k).cursor =
          (rowBlock M p x' y (M.run x' y (n*k)) k).cursor := by
        rw [← hc]
        exact hec
      have hwe : (rowBlock M p x y (M.run x y (n*k)) k).primary =
          (rowBlock M p x' y (M.run x' y (n*k)) k).primary := by
        rw [← hc]
        exact hew
      have hprefix (z : ℕ → Fin a) :
          prefixList z (M.run z y (n*k+k)).left =
            prefixList z (M.run z y (n*k)).left ++
              (rowBlock M p z y (M.run z y (n*k)) k).primary := by
        rw [← row_block_cursor M p z y (n*k) k]
        obtain ⟨hl,hu⟩ := row_block_primary M p z y (M.run z y (n*k)) k
        rw [hl,prefix_add,← hu]
      rw [Nat.succ_mul]
      constructor
      · rw [← row_block_cursor M p x y (n*k) k,← row_block_cursor M p x' y (n*k) k]
        exact hce
      · rw [hprefix x,hprefix x',hw,hwe]

end
end Agafonov.Becher.A3
