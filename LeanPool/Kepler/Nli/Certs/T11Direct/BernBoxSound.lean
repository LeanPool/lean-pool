/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Certs.T11Direct.BernBoxCore
public import LeanPool.Kepler.Nli.Engines.BernPoly.Subbox

/-!
# Bern Box Sound

Kepler.Nli.T11Direct.BernBoxSound — lane `t11-direct-20-close-w1` (2026-12-10).

Soundness bridge connecting the strictly zero-Mathlib `BernBoxCore` fast
flat-box Bernstein engine (binomial `pascalRow` singleton elevation + zero
short-circuit + single-leaf `checkLeaf`) to `BernPoly.evalPoly`.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/

@[expose] public section


namespace Kepler.Nli.T11Direct.BernBoxSound

open Kepler.Nli.Engines.BernPoly (evalListPoly evalListUB)
open Kepler.Nli.T11Direct.BernBoxCore

/-- Horner evaluation of `BernBoxCore.Poly n` at `x : Fin n → ℝ`. -/
noncomputable def evalPoly : {n : Nat} → Poly n → (Fin n → ℝ) → ℝ
  | 0, c, _ => (c : ℝ)
  | _ + 1, ps, x => evalListPoly (fun p => evalPoly p (fun i => x i.succ)) (x 0) ps

/-- Unnormalized Bernstein evaluation of `BernBoxCore.Poly n` at `x : Fin n → ℝ`. -/
noncomputable def evalUB : {n : Nat} → Poly n → (Fin n → ℝ) → ℝ
  | 0, c, _ => (c : ℝ)
  | _ + 1, ps, x => evalListUB (fun p => evalUB p (fun i => x i.succ)) (x 0) ps

theorem evalUB_zero {n : Nat} (x : Fin n → ℝ) : evalUB (pZero (n := n)) x = 0 := by
  cases n <;> simp [pZero, evalUB, evalListUB]

private theorem evalListUB_pos {α : Type} (ev : α → ℝ) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (u : List α) (hne : u ≠ []) (hall : ∀ a ∈ u, 0 < ev a) :
    0 < evalListUB ev t u := by
  induction u with
  | nil => exact absurd rfl hne
  | cons a us ih =>
    cases us with
    | nil =>
      simp only [evalListUB, List.length_nil, pow_zero, mul_one, mul_zero, add_zero]
      exact hall a (List.mem_cons_self ..)
    | cons b bs =>
      have ha : 0 < ev a := hall a (List.mem_cons_self ..)
      have hrec : 0 < evalListUB ev t (b :: bs) :=
        ih (List.cons_ne_nil _ _) (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      rw [evalListUB]
      rcases eq_or_lt_of_le ht0 with rfl | ht0'
      · simp [ha]
      · have h1 : 0 ≤ ev a * (1 - t) ^ (b :: bs).length :=
          mul_nonneg ha.le (pow_nonneg (by linarith) _)
        have h2 : 0 < t * evalListUB ev t (b :: bs) := mul_pos ht0' hrec
        linarith

theorem evalUB_pos {n : Nat} (u : Poly n) (x : Fin n → ℝ)
    (h : allPos u = true) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    0 < evalUB u x := by
  induction n with
  | zero =>
    simp only [allPos, decide_eq_true_eq] at h
    simp only [evalUB]; exact Int.cast_pos.mpr h
  | succ m ih =>
    simp only [allPos, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.all_eq_true] at h
    exact evalListUB_pos _ (x 0) (hx 0).1 (hx 0).2 u h.1
      (fun a ha => ih a (fun i => x i.succ) (h.2 a ha) (fun i => hx i.succ))

/-! ## 1. Definitional & algebraic alignment of `BernBoxCore` ops with `BernPoly` -/

private theorem evalListPoly_add' {α : Type} (ev : α → ℝ) (add : α → α → α)
    (hadd : ∀ a b, ev (add a b) = ev a + ev b) (t : ℝ) (a b : List α) :
    evalListPoly ev t (listAdd add a b) = evalListPoly ev t a + evalListPoly ev t b := by
  induction a generalizing b with
  | nil => simp [listAdd, evalListPoly]
  | cons a0 as ih =>
    cases b with
    | nil => simp [listAdd, evalListPoly]
    | cons b0 bs => simp only [listAdd, evalListPoly, hadd, ih]; ring

theorem c_evalPoly_zero {n : Nat} (x : Fin n → ℝ) :
    evalPoly (pZero (n := n)) x = 0 := by
  cases n <;> simp [pZero, evalPoly, evalListPoly]

theorem c_evalPoly_const {n : Nat} (c : Int) (x : Fin n → ℝ) :
    evalPoly (pConst (n := n) c) x = (c : ℝ) := by
  induction n with
  | zero => simp [pConst, evalPoly]
  | succ m ih => simp [pConst, evalPoly, evalListPoly, ih]

theorem c_evalPoly_var {n : Nat} (i : Fin n) (x : Fin n → ℝ) :
    evalPoly (pVar i) x = x i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    refine Fin.cases ?_ ?_ i
    · simp [pVar, evalPoly, evalListPoly, c_evalPoly_zero, c_evalPoly_const]
    · intro j; simp [pVar, evalPoly, evalListPoly, ih]

theorem c_evalPoly_add {n : Nat} (a b : Poly n) (x : Fin n → ℝ) :
    evalPoly (pAdd a b) x = evalPoly a x + evalPoly b x := by
  induction n with
  | zero => simp [pAdd, evalPoly]
  | succ m ih => exact evalListPoly_add' _ _ (fun u v => ih u v _) (x 0) a b

theorem c_evalPoly_neg {n : Nat} (a : Poly n) (x : Fin n → ℝ) :
    evalPoly (pNeg a) x = -evalPoly a x := by
  induction n with
  | zero => simp [pNeg, evalPoly]
  | succ m ih =>
    change evalListPoly _ (x 0) (a.map (pNeg (n := m))) = -evalListPoly _ (x 0) a
    induction a with
    | nil => simp [evalListPoly]
    | cons a0 as iha => simp only [List.map_cons, evalListPoly, ih, iha]; ring

theorem c_evalPoly_sub {n : Nat} (a b : Poly n) (x : Fin n → ℝ) :
    evalPoly (pSub a b) x = evalPoly a x - evalPoly b x := by
  rw [pSub, c_evalPoly_add, c_evalPoly_neg]; ring

private theorem evalListPoly_mul' {α : Type} (ev : α → ℝ) (z : α) (add mul : α → α → α)
    (hz : ev z = 0) (hadd : ∀ a b, ev (add a b) = ev a + ev b)
    (hmul : ∀ a b, ev (mul a b) = ev a * ev b) (t : ℝ) (a b : List α) :
    evalListPoly ev t (listMul z add mul a b) = evalListPoly ev t a * evalListPoly ev t b := by
  induction a with
  | nil => simp [listMul, evalListPoly]
  | cons a0 as ih =>
    simp only [listMul, evalListPoly_add' ev add hadd, evalListPoly, hz, zero_add, ih]
    have hmap : ∀ (bs : List α), evalListPoly ev t (bs.map (mul a0)) = ev a0 * evalListPoly ev t bs
      := by
      intro bs
      induction bs with
      | nil => simp [evalListPoly]
      | cons b0 bss ihb => simp only [List.map_cons, evalListPoly, hmul, ihb]; ring
    rw [hmap]; ring

theorem c_evalPoly_mul {n : Nat} (a b : Poly n) (x : Fin n → ℝ) :
    evalPoly (pMul a b) x = evalPoly a x * evalPoly b x := by
  induction n with
  | zero => simp [pMul, evalPoly]
  | succ m ih =>
    exact evalListPoly_mul' (fun p => evalPoly p (fun i => x i.succ))
      (pZero (n := m)) (pAdd (n := m)) (pMul (n := m))
      (c_evalPoly_zero _) (fun u v => c_evalPoly_add u v _)
      (fun u v => ih u v _) (x 0) a b

theorem c_evalPoly_pSq {n : Nat} (p : Poly n) (x : Fin n → ℝ) :
    evalPoly (pSq p) x = evalPoly p x * evalPoly p x :=
  c_evalPoly_mul p p x

theorem c_evalPoly_pLin {n : Nat} (a w : Int) (i : Fin n) (x : Fin n → ℝ) :
    evalPoly (pLin a w i) x = (a : ℝ) + (w : ℝ) * x i := by
  unfold pLin
  rw [c_evalPoly_add, c_evalPoly_const, c_evalPoly_mul, c_evalPoly_const, c_evalPoly_var]

theorem c_evalPoly_pDeltaX {n : Nat} (x1 x2 x3 x4 x5 x6 : Poly n) (t : Fin n → ℝ) :
    evalPoly (pDeltaX x1 x2 x3 x4 x5 x6) t =
      Kepler.Text.deltaX (evalPoly x1 t) (evalPoly x2 t) (evalPoly x3 t)
        (evalPoly x4 t) (evalPoly x5 t) (evalPoly x6 t) := by
  unfold pDeltaX Kepler.Text.deltaX
  simp only [c_evalPoly_add, c_evalPoly_sub, c_evalPoly_mul]
  ring

theorem c_evalPoly_pDeltaX1 {n : Nat} (x1 x2 x3 x4 x5 x6 : Poly n) (t : Fin n → ℝ) :
    evalPoly (pDeltaX1 x1 x2 x3 x4 x5 x6) t =
      -(evalPoly x1 t) * (evalPoly x4 t) + (evalPoly x2 t) * (evalPoly x5 t) -
        (evalPoly x3 t) * (evalPoly x5 t) - (evalPoly x2 t) * (evalPoly x6 t) +
        (evalPoly x3 t) * (evalPoly x6 t) +
        (evalPoly x4 t) * (-(evalPoly x1 t) + evalPoly x2 t + evalPoly x3 t -
          evalPoly x4 t + evalPoly x5 t + evalPoly x6 t) := by
  unfold pDeltaX1
  simp only [c_evalPoly_add, c_evalPoly_sub, c_evalPoly_mul, c_evalPoly_neg]
  ring

theorem c_evalPoly_of_isZero {n : Nat} (p : Poly n) (h : pIsZero p = true) (x : Fin n → ℝ) :
    evalPoly p x = 0 := by
  induction n with
  | zero =>
    simp only [pIsZero, decide_eq_true_eq] at h
    subst h; simp [evalPoly]
  | succ m ih =>
    simp only [pIsZero, List.all_eq_true] at h
    change evalListPoly (fun q => evalPoly q (fun i => x i.succ)) (x 0) p = 0
    induction p with
    | nil => rfl
    | cons q qs ihq =>
      simp only [evalListPoly]
      rw [ih q (h q (List.mem_cons_self ..)), ihq (fun r hr => h r (List.mem_cons_of_mem _ hr))]
      ring

private theorem evalListPoly_trimList {n : Nat} (ps : List (Poly n)) (x : Fin (n + 1) → ℝ) :
    evalListPoly (fun q => evalPoly q (fun i => x i.succ)) (x 0) (trimList ps) =
      evalListPoly (fun q => evalPoly q (fun i => x i.succ)) (x 0) ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [trimList]
    split_ifs with h
    · simp only [Bool.and_eq_true, List.isEmpty_iff] at h
      rw [h.1] at ih
      simp only [evalListPoly] at ih ⊢
      rw [c_evalPoly_of_isZero p h.2, ← ih]; ring
    · simp only [evalListPoly, ih]

theorem c_evalPoly_trim {n : Nat} (p : Poly n) (x : Fin n → ℝ) :
    evalPoly (pTrim p) x = evalPoly p x := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change evalListPoly (fun q => evalPoly q (fun i => x i.succ)) (x 0)
        (trimList (p.map (pTrim (n := m)))) =
      evalListPoly (fun q => evalPoly q (fun i => x i.succ)) (x 0) p
    rw [evalListPoly_trimList]
    induction p with
    | nil => rfl
    | cons q qs ihq => simp only [List.map_cons, evalListPoly, ih, ihq]

/-! ## 2. Soundness of `evalUB`, `pScale`, `ubAdd`, and `ubElevSingleton` -/

private theorem evalListUB_map_scale {α : Type} (ev : α → ℝ) (f : α → α) (c : ℝ)
    (hf : ∀ a, ev (f a) = c * ev a) (s : ℝ) (u : List α) :
    evalListUB ev s (u.map f) = c * evalListUB ev s u := by
  induction u with
  | nil => simp [evalListUB]
  | cons a us ih => simp only [List.map_cons, evalListUB, List.length_map, hf, ih]; ring

theorem c_evalUB_pScale {n : Nat} (k : Nat) (b : Poly n) (x : Fin n → ℝ) :
    evalUB (pScale k b) x = (k : ℝ) * evalUB b x := by
  induction n with
  | zero => simp [pScale, evalUB]
  | succ m ih => exact evalListUB_map_scale _ (pScale (n := m) k) (k : ℝ) (fun a => ih a _) (x 0) b

private theorem evalListUB_zipWith {α : Type} (ev : α → ℝ) (add : α → α → α)
    (hadd : ∀ a b, ev (add a b) = ev a + ev b) (s : ℝ)
    (u v : List α) (hlen : u.length = v.length) :
    evalListUB ev s (List.zipWith add u v) = evalListUB ev s u + evalListUB ev s v := by
  induction u generalizing v with
  | nil => cases v with | nil => simp [evalListUB] | cons _ _ => simp at hlen
  | cons u0 us ih =>
    cases v with
    | nil => simp at hlen
    | cons v0 vs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zipWith_cons_cons, evalListUB, List.length_zipWith, hlen, Nat.min_self,
        hadd, ih vs hlen]
      ring

private theorem ubElevateN_len {α : Type} (z : α) (add : α → α → α) (k : Nat) (u : List α) :
    (ubElevateN z add k u).length = u.length + k := by
  induction k generalizing u with
  | zero => simp [ubElevateN]
  | succ k ih => simp [ubElevateN, ih, ubElevateStep]; omega

private theorem evalListUB_ubElevateN {α : Type} (ev : α → ℝ) (z : α) (add : α → α → α)
    (hz : ev z = 0) (hadd : ∀ a b, ev (add a b) = ev a + ev b) (s : ℝ) (k : Nat) (u : List α) :
    evalListUB ev s (ubElevateN z add k u) = evalListUB ev s u := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    simp only [ubElevateN]
    rw [ih]
    unfold ubElevateStep
    have hsnoc : ∀ (v : List α), evalListUB ev s (v ++ [z]) = (1 - s) * evalListUB ev s v := by
      intro v
      induction v with
      | nil => simp [evalListUB, hz]
      | cons v0 vs ihv => simp [List.cons_append, evalListUB, ihv, pow_succ]; ring
    rw [evalListUB_zipWith ev add hadd s _ _ (by simp), hsnoc]
    simp only [evalListUB, hz, zero_mul, zero_add]
    ring

private theorem evalListUB_listUBAdd {α : Type} (ev : α → ℝ) (z : α) (add : α → α → α)
    (hz : ev z = 0) (hadd : ∀ a b, ev (add a b) = ev a + ev b) (s : ℝ) (u v : List α) :
    evalListUB ev s (listUBAdd z add u v) = evalListUB ev s u + evalListUB ev s v := by
  cases u with
  | nil => simp [listUBAdd, evalListUB]
  | cons u0 us =>
    cases v with
    | nil => simp [listUBAdd, evalListUB]
    | cons v0 vs =>
      dsimp only [listUBAdd]
      split_ifs with h1 h2
      · rw [evalListUB_zipWith ev add hadd s _ _ (by rw [ubElevateN_len]; omega),
          evalListUB_ubElevateN ev z add hz hadd]
      · rw [evalListUB_zipWith ev add hadd s _ _ (by rw [ubElevateN_len]; omega),
          evalListUB_ubElevateN ev z add hz hadd]
      · rw [evalListUB_zipWith ev add hadd s _ _ (by omega)]

theorem c_evalUB_ubAdd {n : Nat} (u v : Poly n) (x : Fin n → ℝ) :
    evalUB (ubAdd u v) x = evalUB u x + evalUB v x := by
  induction n with
  | zero => simp [ubAdd, evalUB]
  | succ m ih =>
    exact evalListUB_listUBAdd _ (pZero (n := m)) (ubAdd (n := m))
      (evalUB_zero _) (fun a b => ih a b _) (x 0) u v

/-! ## 3. Soundness of `pascalRow` & `ubElevSingleton` -/

private theorem nextPascalGo_len (prev : Nat) (ys : List Nat) :
    (nextPascalGo prev ys).length = ys.length + 1 := by
  induction ys generalizing prev with
  | nil => rfl
  | cons y ys ih => simp [nextPascalGo, ih]

private theorem nextPascalRow_len (r : List Nat) (hne : r ≠ []) :
    (nextPascalRow r).length = r.length + 1 := by
  cases r with
  | nil => exact absurd rfl hne
  | cons x xs => simp [nextPascalRow, nextPascalGo_len]

private theorem pascalRow_len (d : Nat) : (pascalRow d).length = d + 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hne : pascalRow d ≠ [] := by intro h; rw [h] at ih; simp at ih
    rw [pascalRow, nextPascalRow_len _ hne, ih]

private theorem evalListUB_nextPascalGo (s : ℝ) (prev : Nat) (ys : List Nat) :
    evalListUB (fun k : Nat => (k : ℝ)) s (nextPascalGo prev ys) =
      (prev : ℝ) * (1 - s) ^ ys.length + evalListUB (fun k : Nat => (k : ℝ)) s ys := by
  induction ys generalizing prev with
  | nil => simp [nextPascalGo, evalListUB]
  | cons y ys ih =>
    simp only [nextPascalGo, evalListUB, nextPascalGo_len, ih, List.length_cons, pow_succ]
    push_cast
    ring

private theorem evalListUB_nextPascalRow (s : ℝ) (r : List Nat) (hne : r ≠ []) :
    evalListUB (fun k : Nat => (k : ℝ)) s (nextPascalRow r) =
      evalListUB (fun k : Nat => (k : ℝ)) s r := by
  cases r with
  | nil => exact absurd rfl hne
  | cons x xs =>
    simp only [nextPascalRow, evalListUB, nextPascalGo_len, evalListUB_nextPascalGo, pow_succ]
    ring

private theorem evalListUB_pascalRow (s : ℝ) (d : Nat) :
    evalListUB (fun k : Nat => (k : ℝ)) s (pascalRow d) = 1 := by
  induction d with
  | zero => simp [pascalRow, evalListUB]
  | succ d ih =>
    have hne : pascalRow d ≠ [] := by
      intro h; have hlen := pascalRow_len d; rw [h] at hlen; simp at hlen
    rw [pascalRow, evalListUB_nextPascalRow s _ hne, ih]

private theorem ubElevSingleton_len {α : Type} (scale : Nat → α → α) (d : Nat) (c : α) :
    (ubElevSingleton scale d c).length = d + 1 := by
  simp [ubElevSingleton, pascalRow_len]

private theorem evalListUB_ubElevSingleton {α : Type} (ev : α → ℝ) (scale : Nat → α → α)
    (hscale : ∀ k u, ev (scale k u) = (k : ℝ) * ev u) (s : ℝ) (d : Nat) (c : α) :
    evalListUB ev s (ubElevSingleton scale d c) = ev c := by
  unfold ubElevSingleton
  have hgen : ∀ (ks : List Nat),
      evalListUB ev s (ks.map (fun k => if k == 1 then c else scale k c)) =
        evalListUB (fun k : Nat => (k : ℝ)) s ks * ev c := by
    intro ks
    induction ks with
    | nil => simp [evalListUB]
    | cons k ks ih =>
      simp only [List.map_cons, evalListUB, List.length_map, ih]
      split_ifs with hk
      · have hk1 : k = 1 := beq_iff_eq.mp hk
        subst hk1; simp; ring
      · rw [hscale]; ring
  rw [hgen, evalListUB_pascalRow, one_mul]

/-! ## 4. Soundness of `ubMulAffine`, `listToUBBoxFast`, `polyToUBBoxFast` -/

private theorem ubMulAffineGo_len {α : Type} (add : α → α → α) (scale : Nat → α → α)
    (a : Nat) (prev : α) (xs : List α) :
    (ubMulAffineGo add scale a prev xs).length = xs.length + 1 := by
  induction xs generalizing prev with
  | nil => rfl
  | cons x xs ih => simp [ubMulAffineGo, ih]

private theorem ubMulAffine_len {α : Type} (z : α) (add : α → α → α) (scale : Nat → α → α)
    (a : Nat) (u : List α) (hne : u ≠ []) :
    (ubMulAffine z add scale a u).length = u.length + 1 := by
  cases u with
  | nil => exact absurd rfl hne
  | cons x xs =>
    unfold ubMulAffine
    split_ifs
    · simp
    · simp [ubMulAffineGo_len]

private theorem evalListUB_ubMulAffineGo {α : Type} (ev : α → ℝ)
    (add : α → α → α) (scale : Nat → α → α)
    (hadd : ∀ u v, ev (add u v) = ev u + ev v)
    (hscale : ∀ k u, ev (scale k u) = (k : ℝ) * ev u)
    (a : Nat) (s : ℝ) (prev : α) (xs : List α) :
    evalListUB ev s (ubMulAffineGo add scale a prev xs) =
      ((a : ℝ) + 1) * ev prev * (1 - s) ^ xs.length + ((a : ℝ) + s) * evalListUB ev s xs := by
  induction xs generalizing prev with
  | nil => simp [ubMulAffineGo, evalListUB, hscale]
  | cons x xs ih =>
    simp only [ubMulAffineGo, evalListUB, ubMulAffineGo_len, hadd, hscale, ih,
      List.length_cons, pow_succ]
    push_cast; ring

private theorem evalListUB_ubMulAffine {α : Type} (ev : α → ℝ) (z : α)
    (add : α → α → α) (scale : Nat → α → α)
    (hz : ev z = 0)
    (hadd : ∀ u v, ev (add u v) = ev u + ev v)
    (hscale : ∀ k u, ev (scale k u) = (k : ℝ) * ev u)
    (a : Nat) (s : ℝ) (u : List α) :
    evalListUB ev s (ubMulAffine z add scale a u) = ((a : ℝ) + s) * evalListUB ev s u := by
  cases u with
  | nil => simp [ubMulAffine, evalListUB]
  | cons x xs =>
    unfold ubMulAffine
    split_ifs with ha
    · have ha0 : a = 0 := beq_iff_eq.mp ha
      subst ha0; simp [evalListUB, hz]
    · simp only [evalListUB, ubMulAffineGo_len, hscale,
        evalListUB_ubMulAffineGo ev add scale hadd hscale, pow_succ]
      ring

private theorem listToUBBoxFast_len {α : Type} (z : α) (isZero : α → Bool)
    (add : α → α → α) (scale : Nat → α → α) (conv : α → α) (a m : Nat) (p : List α) :
    (listToUBBoxFast z isZero add scale conv a m p).length = p.length := by
  induction p with
  | nil => rfl
  | cons c q ih =>
    cases q with
    | nil => rfl
    | cons q0 qs =>
      dsimp only [listToUBBoxFast]
      set bq := listToUBBoxFast z isZero add scale conv a m (q0 :: qs)
      have hne_bq : bq ≠ [] := by intro h; rw [h] at ih; simp at ih
      have haff_len : (ubMulAffine z add scale a bq).length = bq.length + 1 :=
        ubMulAffine_len z add scale a bq hne_bq
      split_ifs
      · rw [haff_len, ih]; rfl
      · rw [List.length_zipWith, ubElevSingleton_len, haff_len, Nat.min_self, ih]; rfl
      · rw [List.length_zipWith, ubElevSingleton_len, haff_len, Nat.min_self, ih]; rfl

private theorem evalListUB_listToUBBoxFast {α : Type} (evP evU : α → ℝ) (z : α)
    (isZero : α → Bool) (add : α → α → α) (scale : Nat → α → α) (conv : α → α)
    (hz : evU z = 0)
    (hadd : ∀ u v, evU (add u v) = evU u + evU v)
    (hscale : ∀ k u, evU (scale k u) = (k : ℝ) * evU u)
    (a m : Nat) (hm : m ≠ 0) (s : ℝ) (p : List α)
    (hzero : ∀ c ∈ p, isZero c = true → evP c = 0)
    (hconv : ∀ c ∈ p, evU (conv c) = evP c) :
    evalListUB evU s (listToUBBoxFast z isZero add scale conv a m p) =
      (m : ℝ) ^ (p.length - 1) * evalListPoly evP (((a : ℝ) + s) / (m : ℝ)) p := by
  induction p with
  | nil => simp [listToUBBoxFast, evalListUB, evalListPoly]
  | cons c q ih =>
    have hc_conv : evU (conv c) = evP c := hconv c (List.mem_cons_self ..)
    have hc_zero : isZero c = true → evP c = 0 := hzero c (List.mem_cons_self ..)
    have hq_zero : ∀ x ∈ q, isZero x = true → evP x = 0 :=
      fun x hx => hzero x (List.mem_cons_of_mem _ hx)
    have hq_conv : ∀ x ∈ q, evU (conv x) = evP x :=
      fun x hx => hconv x (List.mem_cons_of_mem _ hx)
    cases q with
    | nil => simp [listToUBBoxFast, evalListUB, evalListPoly, hc_conv]
    | cons q0 qs =>
      dsimp only [listToUBBoxFast]
      set bq := listToUBBoxFast z isZero add scale conv a m (q0 :: qs)
      have hlen : bq.length = (q0 :: qs).length :=
        listToUBBoxFast_len z isZero add scale conv a m (q0 :: qs)
      have hne_bq : bq ≠ [] := by intro h; rw [h] at hlen; simp at hlen
      have haff_len : (ubMulAffine z add scale a bq).length = bq.length + 1 :=
        ubMulAffine_len z add scale a bq hne_bq
      have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
      have hpow : (m : ℝ) ^ (q0 :: qs).length = (m : ℝ) * (m : ℝ) ^ qs.length := by
        simp only [List.length_cons, pow_succ]; ring
      split_ifs with hcz hm1
      · rw [evalListUB_ubMulAffine evU z add scale hz hadd hscale, ih hq_zero hq_conv]
        simp only [evalListPoly, List.length_cons, Nat.add_sub_cancel]
        rw [hc_zero hcz, pow_succ]
        field_simp [hmR]
        ring
      · have h1 : m = 1 := beq_iff_eq.mp hm1
        subst h1
        rw [evalListUB_zipWith evU add hadd s _ _ (by rw [ubElevSingleton_len, haff_len]),
            evalListUB_ubElevSingleton evU scale hscale,
            evalListUB_ubMulAffine evU z add scale hz hadd hscale, ih hq_zero hq_conv, hc_conv]
        simp only [evalListPoly, List.length_cons, Nat.add_sub_cancel, Nat.cast_one, one_pow,
          one_mul, div_one]
      · rw [evalListUB_zipWith evU add hadd s _ _ (by rw [ubElevSingleton_len, haff_len]),
            evalListUB_ubElevSingleton evU scale hscale,
            evalListUB_ubMulAffine evU z add scale hz hadd hscale, ih hq_zero hq_conv,
            hscale, hc_conv, hlen]
        simp only [evalListPoly, List.length_cons, Nat.add_sub_cancel, pow_succ]
        push_cast
        field_simp [hmR]

private theorem evalListUB_listToUBBoxDegFast {α : Type} (evP evU : α → ℝ) (z : α)
    (isZero : α → Bool) (add : α → α → α) (scale : Nat → α → α) (conv : α → α)
    (hz : evU z = 0)
    (hadd : ∀ u v, evU (add u v) = evU u + evU v)
    (hscale : ∀ k u, evU (scale k u) = (k : ℝ) * evU u)
    (a m d : Nat) (hm : m ≠ 0) (s : ℝ) (p : List α) (hdeg : p.length - 1 ≤ d)
    (hzero : ∀ c ∈ p, isZero c = true → evP c = 0)
    (hconv : ∀ c ∈ p, evU (conv c) = evP c) :
    evalListUB evU s (listToUBBoxDegFast z isZero add scale conv a m d p) =
      (m : ℝ) ^ d * evalListPoly evP (((a : ℝ) + s) / (m : ℝ)) p := by
  cases p with
  | nil => simp [listToUBBoxDegFast, evalListUB, evalListPoly]
  | cons c q =>
    dsimp only [listToUBBoxDegFast]
    split_ifs with hskip
    · rw [evalListUB_listToUBBoxFast evP evU z isZero add scale conv hz hadd hscale a m hm s
        (c :: q) hzero hconv]
      simp only [Bool.or_eq_true, beq_iff_eq] at hskip
      rcases hskip with rfl | hgap
      · simp
      · have hlen : (c :: q).length - 1 = d := by simp only [List.length_cons] at hdeg hgap ⊢; omega
        rw [hlen]
    · rw [evalListUB_map_scale evU (scale (m ^ (d + 1 - (c :: q).length)))
        ((m ^ (d + 1 - (c :: q).length) : Nat) : ℝ) (fun u => hscale _ u)]
      rw [evalListUB_listToUBBoxFast evP evU z isZero add scale conv hz hadd hscale a m hm s
        (c :: q) hzero hconv]
      push_cast
      rw [← mul_assoc, ← pow_add]
      have hsum : (d + 1 - (c :: q).length) + ((c :: q).length - 1) = d := by
        simp only [List.length_cons] at hdeg ⊢; omega
      rw [hsum]

/-- Scale a Bernstein coordinate box to the corresponding real interval domain. -/
noncomputable def boxScale : {n : Nat} → (Fin n → Nat × Nat) → (Fin n → Nat) → ℝ
  | 0, _, _ => 1
  | n + 1, box, degs =>
    ((box 0).2 : ℝ) ^ (degs 0) * boxScale (n := n) (fun i => box i.succ) (fun i => degs i.succ)

theorem boxScale_pos {n : Nat} (box : Fin n → Nat × Nat) (degs : Fin n → Nat)
    (hm : ∀ i, (box i).2 ≠ 0) : 0 < boxScale box degs := by
  induction n with
  | zero => simp [boxScale]
  | succ m ih =>
    simp only [boxScale]
    have h0 : (0 : ℝ) < ((box 0).2 : ℝ) ^ (degs 0) :=
      pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hm 0))) _
    exact mul_pos h0 (ih _ _ (fun i => hm i.succ))

private theorem evalListPoly_scale {α : Type} (ev : α → ℝ) (c t : ℝ) (ps : List α) :
    evalListPoly (fun p => c * ev p) t ps = c * evalListPoly ev t ps := by
  induction ps with
  | nil => simp [evalListPoly]
  | cons p ps ih => simp only [evalListPoly, ih]; ring

theorem evalUB_polyToUBBoxFast {n : Nat} (box : Fin n → Nat × Nat) (degs : Fin n → Nat)
    (p : Poly n) (hdeg : pDegsOK degs p = true) (hm : ∀ i, (box i).2 ≠ 0) (s : Fin n → ℝ) :
    evalUB (polyToUBBoxFast box degs p) s =
      boxScale box degs * evalPoly p (fun i => ((box i).1 + s i) / (box i).2) := by
  induction n with
  | zero => simp [polyToUBBoxFast, evalUB, evalPoly, boxScale]
  | succ m ih =>
    simp only [pDegsOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hdeg
    simp only [polyToUBBoxFast, evalUB, boxScale, evalPoly]
    let sc := boxScale (fun i => box i.succ) (fun i => degs i.succ)
    let evP : Poly m → ℝ := fun a => sc * evalPoly a (fun i => ((box i.succ).1 + s i.succ) / (box
      i.succ).2)
    have hzero : ∀ c ∈ p, pIsZero c = true → evP c = 0 := by
      intro c _ hc
      dsimp only [evP]
      rw [c_evalPoly_of_isZero c hc, mul_zero]
    have hconv : ∀ c ∈ p, evalUB (polyToUBBoxFast (fun i => box i.succ) (fun i => degs i.succ) c)
        (fun i => s i.succ) = evP c := by
      intro c hc
      exact ih (fun i => box i.succ) (fun i => degs i.succ) c (hdeg.2 c hc) (fun i => hm i.succ)
        (fun i => s i.succ)
    rw [evalListUB_listToUBBoxDegFast evP (fun b => evalUB b (fun i => s i.succ))
      (pZero (n := m)) (pIsZero (n := m)) (ubAdd (n := m)) (pScale (n := m))
      (polyToUBBoxFast (fun i => box i.succ) (fun i => degs i.succ))
      (evalUB_zero _) (fun u v => c_evalUB_ubAdd u v _) (fun k u => c_evalUB_pScale k u _)
      (box 0).1 (box 0).2 (degs 0) (hm 0) (s 0) p hdeg.1 hzero hconv]
    dsimp only [evP]
    rw [evalListPoly_scale]
    ring

/-! ## 5. Soundness of `ubBoxCombFast`, `checkLeaf`, and `checkBoxTree` -/

private theorem ubBoxCombFast_nonpos {n : Nat} (ps : List (Poly n)) (degs : List (Fin n → Nat))
    (box : Fin n → Nat × Nat) (ws : List (Nat × Nat)) (s : Fin n → ℝ)
    (hm : ∀ i, (box i).2 ≠ 0)
    (hdegs : ∀ (idx : Nat) (p : Poly n) (dg : Fin n → Nat),
      ps[idx]? = some p → degs[idx]? = some dg → pDegsOK dg p = true)
    (hall : ∀ p ∈ ps, evalPoly p (fun i => ((box i).1 + s i) / (box i).2) ≤ 0) :
    evalUB (ubBoxCombFast ps degs box ws) s ≤ 0 := by
  induction ws with
  | nil => simp [ubBoxCombFast, evalUB_zero]
  | cons pr rest ih =>
    rcases pr with ⟨idx, w⟩
    have hterm : evalUB (match ps[idx]?, degs[idx]? with
        | some p, some dg =>
          let b := polyToUBBoxFast box dg p
          if w == 1 then b else pScale w b
        | _, _ => pZero (n := n)) s ≤ 0 := by
      cases hp : ps[idx]? with
      | none => simp [evalUB_zero]
      | some p =>
        cases hd : degs[idx]? with
        | none => simp [evalUB_zero]
        | some dg =>
          have hb : evalUB (polyToUBBoxFast box dg p) s ≤ 0 := by
            rw [evalUB_polyToUBBoxFast box dg p (hdegs idx p dg hp hd) hm s]
            exact mul_nonpos_of_nonneg_of_nonpos (boxScale_pos box dg hm).le
              (hall p (List.mem_of_getElem? hp))
          dsimp only
          split_ifs
          · exact hb
          · rw [c_evalUB_pScale]; exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hb
    cases rest with
    | nil => exact hterm
    | cons p2 rest2 =>
      change evalUB (ubAdd _ (ubBoxCombFast ps degs box (p2 :: rest2))) s ≤ 0
      rw [c_evalUB_ubAdd]
      exact add_nonpos hterm ih

private theorem allDegsOK_get {n : Nat} (ps : List (Poly n)) (degs : List (Fin n → Nat))
    (h : allDegsOK ps degs = true) (idx : Nat) (p : Poly n) (dg : Fin n → Nat)
    (hp : ps[idx]? = some p) (hd : degs[idx]? = some dg) :
    pDegsOK dg p = true := by
  induction ps generalizing degs idx with
  | nil => simp at hp
  | cons p0 ps ih =>
    cases degs with
    | nil => simp [allDegsOK] at h
    | cons dg0 dgs =>
      simp only [allDegsOK, Bool.and_eq_true] at h
      cases idx with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hd
        subst hp
        subst hd
        exact h.1
      | succ k => exact ih dgs h.2 k hp hd

private theorem checkBoxTree_aux {n : Nat} (ps : List (Poly n)) (degs : List (Fin n → Nat))
    (hdegs : allDegsOK ps degs = true) (box : Fin n → Nat × Nat) (T : BernTree n)
    (hcert : checkBoxTree ps degs box T = true) (hm : ∀ i, (box i).2 ≠ 0)
    (x : Fin n → ℝ)
    (hx : ∀ i, ((box i).1 : ℝ) / (box i).2 ≤ x i ∧ x i ≤ ((box i).1 + 1 : ℝ) / (box i).2) :
    ∃ p ∈ ps, 0 < evalPoly p x := by
  induction T generalizing box with
  | leaf ws =>
    simp only [checkBoxTree, checkLeaf] at hcert
    let s : Fin n → ℝ := fun i => (box i).2 * x i - (box i).1
    have hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1 := by
      intro i
      have hmp : (0 : ℝ) < ((box i).2 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hm i))
      have h1 := (div_le_iff₀ hmp).mp (hx i).1
      have h2 := (le_div_iff₀ hmp).mp (hx i).2
      exact ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
    have hpos : 0 < evalUB (ubBoxCombFast ps degs box ws) s := evalUB_pos _ s hcert hs
    have hxeq : (fun i => (((box i).1 : ℝ) + s i) / ((box i).2 : ℝ)) = x := by
      funext i
      have hmR : ((box i).2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hm i)
      dsimp [s]; field_simp [hmR]; ring
    by_contra hnone
    push Not at hnone
    have hle := ubBoxCombFast_nonpos ps degs box ws s hm (allDegsOK_get ps degs hdegs)
      (by rwa [hxeq])
    linarith
  | split axis l r ihl ihr =>
    simp only [checkBoxTree, Bool.and_eq_true] at hcert
    set a := (box axis).1
    set m := (box axis).2
    have hm_ne : m ≠ 0 := hm axis
    have h2m_ne : 2 * m ≠ 0 := by omega
    by_cases hleft : x axis ≤ ((2 * a + 1 : Nat) : ℝ) / ((2 * m : Nat) : ℝ)
    · refine ihl (boxLeft box axis) hcert.1 ?_ ?_
      · intro i
        unfold boxLeft boxUpd; dsimp only
        split_ifs
        · exact h2m_ne
        · exact hm i
      · intro i
        unfold boxLeft boxUpd; dsimp only
        split_ifs with hi
        · subst hi
          have hlo : ((2 * a : Nat) : ℝ) / ((2 * m : Nat) : ℝ) = (a : ℝ) / (m : ℝ) := by
            have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_ne
            push_cast; field_simp [hmR]
          have hhi : ((2 * a : Nat) + 1 : ℝ) / ((2 * m : Nat) : ℝ) =
              ((2 * a + 1 : Nat) : ℝ) / ((2 * m : Nat) : ℝ) := by push_cast; ring
          exact ⟨by rw [hlo]; exact (hx i).1, by rw [hhi]; exact hleft⟩
        · exact hx i
    · refine ihr (boxRight box axis) hcert.2 ?_ ?_
      · intro i
        unfold boxRight boxUpd; dsimp only
        split_ifs
        · exact h2m_ne
        · exact hm i
      · intro i
        unfold boxRight boxUpd; dsimp only
        split_ifs with hi
        · subst hi
          have hhi : (((2 * a + 1 : Nat) : ℝ) + 1) / ((2 * m : Nat) : ℝ) =
              ((a : ℝ) + 1) / (m : ℝ) := by
            have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_ne
            push_cast; field_simp [hmR]; ring
          exact ⟨le_of_not_ge hleft, by rw [hhi]; exact (hx i).2⟩
        · exact hx i

/-- Master fast flat-box soundness theorem. -/
theorem checkBoxTree_sound {n : Nat} (ps : List (Poly n)) (degs : List (Fin n → Nat))
    (T : BernTree n)
    (hdegs : allDegsOK ps degs = true)
    (hcert : checkBoxTree ps degs (unitBox n) T = true)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    ∃ p ∈ ps, 0 < evalPoly p x :=
  checkBoxTree_aux ps degs hdegs (unitBox n) T hcert (fun _ => by simp [unitBox]) x
    (fun i => by simp [unitBox, hx i])

end Kepler.Nli.T11Direct.BernBoxSound
