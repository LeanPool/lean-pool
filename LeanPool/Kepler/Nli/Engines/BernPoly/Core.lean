/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Core.Monotone
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Core

Kepler.Text.TaylorSecond.NLI6.BernPoly — lane `slim-c549-c257-w1`.

Tiny kernel-reflected multivariate integer polynomial Bernstein positivity
engine + 9th-order arctan Taylor upper bound.

Represents an `n`-variate polynomial over `ℤ` in recursive Horner form
(`Poly 0 = ℤ`, `Poly (n + 1) = List (Poly n)`), converts it via exact
degree-elevation to unnormalized Bernstein form (`∑ c_i t^i (1 - t)^(d - i)`),
and certifies strict positivity on `[0, 1]^n` by a single kernel `decide`
(`allPos (polyToUB (pTrim p)) = true`).

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/

@[expose] public section


namespace Kepler.Nli.Engines.BernPoly

/-- Recursive Horner representation of an `n`-variate polynomial over `ℤ`. -/
abbrev Poly : ℕ → Type
  | 0 => ℤ
  | n + 1 => List (Poly n)

/-- The zero polynomial in `n` variables. -/
def pZero : {n : ℕ} → Poly n
  | 0 => (0 : ℤ)
  | _ + 1 => []

/-- Constant integer polynomial in `n` variables. -/
def pConst : {n : ℕ} → ℤ → Poly n
  | 0, c => c
  | _ + 1, c => [pConst c]

/-- Coordinate variable `x_i` in `n` variables. -/
def pVar : {n : ℕ} → Fin n → Poly n
  | 0, i => Fin.elim0 i
  | n + 1, i =>
    Fin.cases [pZero (n := n), pConst (n := n) 1] (fun j => [pVar j]) i

/-- Pointwise list addition for Horner polynomials. -/
def listAdd {α : Type} (add : α → α → α) : List α → List α → List α
  | [], b => b
  | a, [] => a
  | a0 :: as, b0 :: bs => add a0 b0 :: listAdd add as bs

/-- Polynomial addition (power basis). -/
def pAdd : {n : ℕ} → Poly n → Poly n → Poly n
  | 0, a, b => a + b
  | n + 1, a, b => listAdd (pAdd (n := n)) a b

/-- Polynomial negation (power basis). -/
def pNeg : {n : ℕ} → Poly n → Poly n
  | 0, a => -a
  | n + 1, a => a.map (pNeg (n := n))

/-- Polynomial subtraction (power basis). -/
def pSub {n : ℕ} (a b : Poly n) : Poly n :=
  pAdd a (pNeg b)

/-- List multiplication for Horner polynomials. -/
def listMul {α : Type} (z : α) (add mul : α → α → α) : List α → List α → List α
  | [], _ => []
  | a0 :: as, b =>
    listAdd add (b.map (mul a0)) (z :: listMul z add mul as b)

/-- Polynomial multiplication (power basis). -/
def pMul : {n : ℕ} → Poly n → Poly n → Poly n
  | 0, a, b => a * b
  | n + 1, a, b => listMul (pZero (n := n)) (pAdd (n := n)) (pMul (n := n)) a b

/-- Check if a polynomial is identically zero (syntactically). -/
def pIsZero : {n : ℕ} → Poly n → Bool
  | 0, c => decide (c = 0)
  | n + 1, ps => ps.all (pIsZero (n := n))

/-- Drop trailing zero coefficients in a list of polynomials. -/
def trimList {n : ℕ} : List (Poly n) → List (Poly n)
  | [] => []
  | p :: ps =>
    let ps' := trimList ps
    if ps'.isEmpty && pIsZero p then [] else p :: ps'

/-- Recursively trim trailing zero coefficients in all variables. -/
def pTrim : {n : ℕ} → Poly n → Poly n
  | 0, c => c
  | n + 1, ps => trimList (ps.map (pTrim (n := n)))

/-! ## Real evaluation in the power basis -/

/-- Horner evaluation of a coefficient list at scalar `t`. -/
noncomputable def evalListPoly {α : Type} (ev : α → ℝ) (t : ℝ) : List α → ℝ
  | [] => 0
  | p :: ps => ev p + t * evalListPoly ev t ps

/-- Horner evaluation of `Poly n` at `x : Fin n → ℝ`. -/
noncomputable def evalPoly : {n : ℕ} → Poly n → (Fin n → ℝ) → ℝ
  | 0, c, _ => (c : ℝ)
  | _ + 1, ps, x => evalListPoly (fun p => evalPoly p (fun i => x i.succ)) (x 0) ps

theorem evalPoly_zero {n : ℕ} (x : Fin n → ℝ) :
    evalPoly (pZero (n := n)) x = 0 := by
  cases n with
  | zero => simp [pZero, evalPoly]
  | succ m => rfl

theorem evalPoly_const {n : ℕ} (c : ℤ) (x : Fin n → ℝ) :
    evalPoly (pConst (n := n) c) x = (c : ℝ) := by
  induction n with
  | zero => simp [pConst, evalPoly]
  | succ m ih =>
    simp [pConst, evalPoly, evalListPoly, ih]

theorem evalPoly_var {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    evalPoly (pVar i) x = x i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    refine Fin.cases ?_ ?_ i
    · simp [pVar, evalPoly, evalListPoly, evalPoly_zero, evalPoly_const]
    · intro j
      simp [pVar, evalPoly, evalListPoly, ih]

private theorem evalListPoly_add {α : Type} (ev : α → ℝ) (add : α → α → α)
    (hadd : ∀ a b, ev (add a b) = ev a + ev b) (t : ℝ) (a b : List α) :
    evalListPoly ev t (listAdd add a b) = evalListPoly ev t a + evalListPoly ev t b := by
  induction a generalizing b with
  | nil => simp [listAdd, evalListPoly]
  | cons a0 as ih =>
    cases b with
    | nil => simp [listAdd, evalListPoly]
    | cons b0 bs =>
      simp only [listAdd, evalListPoly, hadd, ih]
      ring

theorem evalPoly_add {n : ℕ} (a b : Poly n) (x : Fin n → ℝ) :
    evalPoly (pAdd a b) x = evalPoly a x + evalPoly b x := by
  induction n with
  | zero => simp [pAdd, evalPoly]
  | succ m ih =>
    exact evalListPoly_add _ _ (fun u v => ih u v _) (x 0) a b

private theorem evalListPoly_map_neg {α : Type} (ev : α → ℝ) (neg : α → α)
    (hneg : ∀ a, ev (neg a) = -ev a) (t : ℝ) (a : List α) :
    evalListPoly ev t (a.map neg) = -evalListPoly ev t a := by
  induction a with
  | nil => simp [evalListPoly]
  | cons a0 as ih =>
    simp only [List.map_cons, evalListPoly, hneg, ih]
    ring

theorem evalPoly_neg {n : ℕ} (a : Poly n) (x : Fin n → ℝ) :
    evalPoly (pNeg a) x = -evalPoly a x := by
  induction n with
  | zero => simp [pNeg, evalPoly]
  | succ m ih =>
    exact evalListPoly_map_neg _ _ (fun u => ih u _) (x 0) a

theorem evalPoly_sub {n : ℕ} (a b : Poly n) (x : Fin n → ℝ) :
    evalPoly (pSub a b) x = evalPoly a x - evalPoly b x := by
  rw [pSub, evalPoly_add, evalPoly_neg, sub_eq_add_neg]

private theorem evalListPoly_map_mul {α : Type} (ev : α → ℝ) (mul : α → α → α)
    (hmul : ∀ a b, ev (mul a b) = ev a * ev b) (t : ℝ) (a0 : α) (b : List α) :
    evalListPoly ev t (b.map (mul a0)) = ev a0 * evalListPoly ev t b := by
  induction b with
  | nil => simp [evalListPoly]
  | cons b0 bs ih =>
    simp only [List.map_cons, evalListPoly, hmul, ih]
    ring

private theorem evalListPoly_mul {α : Type} (ev : α → ℝ) (z : α) (add mul : α → α → α)
    (hz : ev z = 0) (hadd : ∀ a b, ev (add a b) = ev a + ev b)
    (hmul : ∀ a b, ev (mul a b) = ev a * ev b) (t : ℝ) (a b : List α) :
    evalListPoly ev t (listMul z add mul a b) = evalListPoly ev t a * evalListPoly ev t b := by
  induction a with
  | nil => simp [listMul, evalListPoly]
  | cons a0 as ih =>
    simp only [listMul, evalListPoly_add ev add hadd, evalListPoly_map_mul ev mul hmul,
      evalListPoly, hz, zero_add, ih]
    ring

theorem evalPoly_mul {n : ℕ} (a b : Poly n) (x : Fin n → ℝ) :
    evalPoly (pMul a b) x = evalPoly a x * evalPoly b x := by
  induction n with
  | zero => simp [pMul, evalPoly]
  | succ m ih =>
    exact evalListPoly_mul _ (pZero (n := m)) (pAdd (n := m)) (pMul (n := m))
      (evalPoly_zero _) (fun u v => evalPoly_add u v _) (fun u v => ih u v _) (x 0) a b

theorem evalPoly_of_isZero {n : ℕ} (p : Poly n) (x : Fin n → ℝ)
    (h : pIsZero p = true) : evalPoly p x = 0 := by
  induction n with
  | zero =>
    simp only [pIsZero, decide_eq_true_eq] at h
    simp [evalPoly, h]
  | succ m ih =>
    induction p with
    | nil => rfl
    | cons p0 ps ihp =>
      simp only [pIsZero, List.all_cons, Bool.and_eq_true] at h
      have hps : evalListPoly (fun p => evalPoly p (fun i => x i.succ)) (x 0) ps = 0 := ihp h.2
      simp [evalPoly, evalListPoly, ih p0 _ h.1, hps]

private theorem evalListPoly_trimList {m : ℕ} (ps : List (Poly m)) (x : Fin (m + 1) → ℝ) :
    evalListPoly (fun p => evalPoly p (fun i => x i.succ)) (x 0) (trimList ps) =
      evalListPoly (fun p => evalPoly p (fun i => x i.succ)) (x 0) ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [trimList]
    split_ifs with h
    · simp only [Bool.and_eq_true] at h
      have hps : trimList ps = [] := List.isEmpty_iff.mp h.1
      rw [hps] at ih
      have hp0 : evalPoly p (fun i => x i.succ) = 0 := evalPoly_of_isZero p _ h.2
      simp [evalListPoly, hp0, ← ih]
    · simp [evalListPoly, ih]

private theorem evalListPoly_map_eq {α : Type} (ev : α → ℝ) (f : α → α)
    (hf : ∀ a, ev (f a) = ev a) (t : ℝ) (ps : List α) :
    evalListPoly ev t (ps.map f) = evalListPoly ev t ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp [evalListPoly, hf, ih]

theorem evalPoly_trim {n : ℕ} (p : Poly n) (x : Fin n → ℝ) :
    evalPoly (pTrim p) x = evalPoly p x := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [pTrim, evalPoly]
    rw [evalListPoly_trimList, evalListPoly_map_eq _ _ (fun a => ih a _)]

/-! ## Unnormalized Bernstein form -/

/-- Unnormalized Bernstein evaluation of a coefficient list at scalar `t`. -/
noncomputable def evalListUB {α : Type} (ev : α → ℝ) (t : ℝ) : List α → ℝ
  | [] => 0
  | b :: bs => ev b * (1 - t) ^ bs.length + t * evalListUB ev t bs

/-- Unnormalized Bernstein evaluation:
for `bs = [b_0, ..., b_d]`, computes `∑_{i=0}^d b_i * t^i * (1 - t)^(d - i)`
recursively in every coordinate. -/
noncomputable def evalUB : {n : ℕ} → Poly n → (Fin n → ℝ) → ℝ
  | 0, c, _ => (c : ℝ)
  | _ + 1, bs, x => evalListUB (fun b => evalUB b (fun i => x i.succ)) (x 0) bs

theorem evalUB_zero {n : ℕ} (x : Fin n → ℝ) :
    evalUB (pZero (n := n)) x = 0 := by
  cases n with
  | zero => simp [pZero, evalUB]
  | succ m => rfl

/-- Degree elevation in the top variable (multiplies by `(1 - t) + t = 1`). -/
def ubElevateStep {α : Type} (z : α) (add : α → α → α) (u : List α) : List α :=
  List.zipWith add (u ++ [z]) (z :: u)

/-- Repeat `ubElevateStep` `k` times. -/
def ubElevateN {α : Type} (z : α) (add : α → α → α) : ℕ → List α → List α
  | 0, u => u
  | k + 1, u => ubElevateN z add k (ubElevateStep z add u)

/-- List-level Bernstein addition (elevates the shorter list to match lengths). -/
def listUBAdd {α : Type} (z : α) (add : α → α → α) : List α → List α → List α
  | [], v => v
  | u, [] => u
  | u, v =>
    let lu := u.length
    let lv := v.length
    if lu < lv then
      List.zipWith add (ubElevateN z add (lv - lu) u) v
    else if lv < lu then
      List.zipWith add u (ubElevateN z add (lu - lv) v)
    else
      List.zipWith add u v

/-- Addition of two unnormalized Bernstein polynomials. -/
def ubAdd : {n : ℕ} → Poly n → Poly n → Poly n
  | 0, a, b => a + b
  | n + 1, u, v => listUBAdd (pZero (n := n)) (ubAdd (n := n)) u v

/-- List-level conversion from power-basis coefficients to unnormalized Bernstein form. -/
def listToUB {α : Type} (z : α) (add : α → α → α) (conv : α → α) : List α → List α
  | [] => []
  | [a] => [conv a]
  | a :: q =>
    let bq := listToUB z add conv q
    let ba := ubElevateN z add bq.length [conv a]
    listUBAdd z add ba (z :: bq)

/-- Convert power-basis `Poly n` into unnormalized Bernstein form `Poly n`. -/
def polyToUB : {n : ℕ} → Poly n → Poly n
  | 0, c => c
  | n + 1, p => listToUB (pZero (n := n)) (ubAdd (n := n)) (polyToUB (n := n)) p

/-- Check that every Bernstein coefficient is strictly positive (and no list is empty). -/
def allPos : {n : ℕ} → Poly n → Bool
  | 0, c => decide (0 < c)
  | n + 1, bs => !bs.isEmpty && bs.all (allPos (n := n))

/-! ## Soundness of `ubAdd`, `polyToUB`, and `allPos` -/

private theorem evalListUB_zipWith {α : Type} (ev : α → ℝ) (add : α → α → α)
    (hadd : ∀ a b, ev (add a b) = ev a + ev b) (t : ℝ)
    (u v : List α) (hlen : u.length = v.length) :
    evalListUB ev t (List.zipWith add u v) = evalListUB ev t u + evalListUB ev t v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp [evalListUB]
    | cons _ _ => simp at hlen
  | cons u0 us ih =>
    cases v with
    | nil => simp at hlen
    | cons v0 vs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zipWith_cons_cons, evalListUB, List.length_zipWith, hlen, Nat.min_self,
        hadd, ih vs hlen]
      ring

private theorem evalListUB_snoc_zero {α : Type} (ev : α → ℝ) (z : α) (hz : ev z = 0)
    (t : ℝ) (u : List α) :
    evalListUB ev t (u ++ [z]) = (1 - t) * evalListUB ev t u := by
  induction u with
  | nil => simp [evalListUB, hz]
  | cons u0 us ih =>
    simp only [List.cons_append, evalListUB, List.length_append, List.length_singleton, ih,
      pow_succ]
    ring

private theorem evalListUB_cons_zero {α : Type} (ev : α → ℝ) (z : α) (hz : ev z = 0)
    (t : ℝ) (u : List α) :
    evalListUB ev t (z :: u) = t * evalListUB ev t u := by
  simp [evalListUB, hz]

private theorem ubElevateStep_length {α : Type} (z : α) (add : α → α → α) (u : List α) :
    (ubElevateStep z add u).length = u.length + 1 := by
  simp [ubElevateStep]

private theorem ubElevateN_length {α : Type} (z : α) (add : α → α → α) (k : ℕ) (u : List α) :
    (ubElevateN z add k u).length = u.length + k := by
  induction k generalizing u with
  | zero => simp [ubElevateN]
  | succ k ih =>
    simp only [ubElevateN, ih, ubElevateStep_length]
    omega

private theorem evalListUB_ubElevateStep {α : Type} (ev : α → ℝ) (z : α) (add : α → α → α)
    (hz : ev z = 0) (hadd : ∀ a b, ev (add a b) = ev a + ev b) (t : ℝ) (u : List α) :
    evalListUB ev t (ubElevateStep z add u) = evalListUB ev t u := by
  unfold ubElevateStep
  rw [evalListUB_zipWith ev add hadd t _ _ (by simp),
    evalListUB_snoc_zero ev z hz t u, evalListUB_cons_zero ev z hz t u]
  ring

private theorem evalListUB_ubElevateN {α : Type} (ev : α → ℝ) (z : α) (add : α → α → α)
    (hz : ev z = 0) (hadd : ∀ a b, ev (add a b) = ev a + ev b) (t : ℝ) (k : ℕ) (u : List α) :
    evalListUB ev t (ubElevateN z add k u) = evalListUB ev t u := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    simp only [ubElevateN, ih, evalListUB_ubElevateStep ev z add hz hadd]

private theorem evalListUB_listUBAdd {α : Type} (ev : α → ℝ) (z : α) (add : α → α → α)
    (hz : ev z = 0) (hadd : ∀ a b, ev (add a b) = ev a + ev b) (t : ℝ) (u v : List α) :
    evalListUB ev t (listUBAdd z add u v) = evalListUB ev t u + evalListUB ev t v := by
  cases u with
  | nil => simp [listUBAdd, evalListUB]
  | cons u0 us =>
    cases v with
    | nil => simp [listUBAdd, evalListUB]
    | cons v0 vs =>
      dsimp only [listUBAdd]
      split_ifs with h1 h2
      · rw [evalListUB_zipWith ev add hadd t _ _ (by rw [ubElevateN_length]; omega)]
        rw [evalListUB_ubElevateN ev z add hz hadd]
      · rw [evalListUB_zipWith ev add hadd t _ _ (by rw [ubElevateN_length]; omega)]
        rw [evalListUB_ubElevateN ev z add hz hadd]
      · rw [evalListUB_zipWith ev add hadd t _ _ (by omega)]

theorem evalUB_ubAdd {n : ℕ} (u v : Poly n) (x : Fin n → ℝ) :
    evalUB (ubAdd u v) x = evalUB u x + evalUB v x := by
  induction n with
  | zero => simp [ubAdd, evalUB]
  | succ m ih =>
    exact evalListUB_listUBAdd _ (pZero (n := m)) (ubAdd (n := m))
      (evalUB_zero _) (fun a b => ih a b _) (x 0) u v

private theorem evalListUB_listToUB {α : Type} (evP evU : α → ℝ) (z : α)
    (add : α → α → α) (conv : α → α)
    (hz : evU z = 0)
    (hadd : ∀ a b, evU (add a b) = evU a + evU b)
    (hconv : ∀ a, evU (conv a) = evP a)
    (t : ℝ) (p : List α) :
    evalListUB evU t (listToUB z add conv p) = evalListPoly evP t p := by
  induction p with
  | nil => rfl
  | cons a q ih =>
    cases q with
    | nil =>
      simp [listToUB, evalListUB, evalListPoly, hconv]
    | cons q0 qs =>
      dsimp only [listToUB]
      rw [evalListUB_listUBAdd evU z add hz hadd,
        evalListUB_ubElevateN evU z add hz hadd,
        evalListUB_cons_zero evU z hz, ih]
      simp [evalListUB, evalListPoly, hconv]

theorem evalUB_polyToUB {n : ℕ} (p : Poly n) (x : Fin n → ℝ) :
    evalUB (polyToUB p) x = evalPoly p x := by
  induction n with
  | zero => rfl
  | succ m ih =>
    exact evalListUB_listToUB _ _ (pZero (n := m)) (ubAdd (n := m)) (polyToUB (n := m))
      (evalUB_zero _) (fun a b => evalUB_ubAdd a b _) (fun a => ih a _) (x 0) p

private theorem evalListUB_pos {α : Type} (ev : α → ℝ) (posB : α → Bool)
    (hposB : ∀ a, posB a = true → 0 < ev a) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (bs : List α) (hne : bs ≠ []) (hall : bs.all posB = true) :
    0 < evalListUB ev t bs := by
  induction bs with
  | nil => exact absurd rfl hne
  | cons b0 bs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hall
    have hb0 : 0 < ev b0 := hposB b0 hall.1
    cases bs with
    | nil =>
      simpa [evalListUB] using hb0
    | cons b1 bs' =>
      have hbs : 0 < evalListUB ev t (b1 :: bs') := ih (List.cons_ne_nil _ _) hall.2
      change 0 < ev b0 * (1 - t) ^ (b1 :: bs').length + t * evalListUB ev t (b1 :: bs')
      by_cases ht : t = 0
      · rw [ht]
        norm_num
        exact hb0
      · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
        have h1 : 0 ≤ ev b0 * (1 - t) ^ (b1 :: bs').length :=
          mul_nonneg hb0.le (pow_nonneg (by linarith) _)
        have h2 : 0 < t * evalListUB ev t (b1 :: bs') := mul_pos htpos hbs
        linarith

theorem evalUB_pos {n : ℕ} (b : Poly n) (x : Fin n → ℝ)
    (hpos : allPos b = true) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    0 < evalUB b x := by
  induction n with
  | zero =>
    simp only [allPos, decide_eq_true_eq] at hpos
    exact Int.cast_pos.mpr hpos
  | succ m ih =>
    simp only [allPos, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hpos
    exact evalListUB_pos _ (allPos (n := m)) (fun a ha => ih a _ ha (fun i => hx i.succ))
      (x 0) (hx 0).1 (hx 0).2 b hpos.1 hpos.2

/-- Master positivity bridge: if `allPos (polyToUB (pTrim p)) = true`, then
`0 < evalPoly p x` for all `x ∈ [0, 1]^n`. -/
theorem evalPoly_pos_of_bern {n : ℕ} (p : Poly n) (x : Fin n → ℝ)
    (hcert : allPos (polyToUB (pTrim p)) = true)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    0 < evalPoly p x := by
  rw [← evalPoly_trim p x, ← evalUB_polyToUB (pTrim p) x]
  exact evalUB_pos (polyToUB (pTrim p)) x hcert hx

/-! ## 9th-order alternating Taylor upper bound for `Real.arctan` -/

/-- For all `x ≥ 0`, `arctan x ≤ x - x^3/3 + x^5/5 - x^7/7 + x^9/9`.
Proof: the difference vanishes at `0` and has derivative `x^10 / (1 + x^2) ≥ 0`. -/
theorem arctan_le_poly9 {x : ℝ} (hx : 0 ≤ x) :
    Real.arctan x ≤ x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 + x ^ 9 / 9 := by
  let f : ℝ → ℝ := fun t =>
    t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7 + t ^ 9 / 9 - Real.arctan t
  have hderiv : ∀ t : ℝ, HasDerivAt f (t ^ 10 / (1 + t ^ 2)) t := by
    intro t
    have h1 : HasDerivAt (fun y : ℝ => y) 1 t := hasDerivAt_id t
    have h3 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (t ^ 2) t := by
      have h := (hasDerivAt_pow 3 t).div_const (3 : ℝ)
      exact h.congr_deriv (by ring)
    have h5 : HasDerivAt (fun y : ℝ => y ^ 5 / 5) (t ^ 4) t := by
      have h := (hasDerivAt_pow 5 t).div_const (5 : ℝ)
      exact h.congr_deriv (by ring)
    have h7 : HasDerivAt (fun y : ℝ => y ^ 7 / 7) (t ^ 6) t := by
      have h := (hasDerivAt_pow 7 t).div_const (7 : ℝ)
      exact h.congr_deriv (by ring)
    have h9 : HasDerivAt (fun y : ℝ => y ^ 9 / 9) (t ^ 8) t := by
      have h := (hasDerivAt_pow 9 t).div_const (9 : ℝ)
      exact h.congr_deriv (by ring)
    have ha : HasDerivAt Real.arctan (1 / (1 + t ^ 2)) t := Real.hasDerivAt_arctan t
    have hall := ((((h1.sub h3).add h5).sub h7).add h9).sub ha
    refine hall.congr_deriv ?_
    have hden : 1 + t ^ 2 ≠ 0 := by positivity
    field_simp [hden]
    ring
  have hC : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  have hD : Differentiable ℝ f := fun t => (hderiv t).differentiableAt
  have hnn : 0 ≤ f x := Kepler.NliBanks12.nb12_nonneg_of_deriv hC hD
    (by simp [f])
    (fun t _ => by
      rw [(hderiv t).deriv]
      positivity)
    x hx
  dsimp only [f] at hnn
  linarith

end Kepler.Nli.Engines.BernPoly
