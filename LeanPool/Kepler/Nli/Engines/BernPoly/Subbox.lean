/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
module

public import LeanPool.Kepler.Nli.Engines.BernPoly.Core
public import LeanPool.Kepler.Text.Trig.SphereKit
public import LeanPool.Kepler.Text.Packing.PackDefs.DuunhorOapvion

/-!
# Subbox

Kepler.Text.TaylorSecond.NLI6.BernP1.BernSubbox — lane `bernpoly-p1-poly-w1`.

Kernel-reflected Bernstein subdivision + Farkas/conic-combination disjunction
engine built on top of `Kepler.Text.TaylorSecond.NLI6.BernPoly`.

Features:
1. Exact integer de Casteljau bisection (`ubBisectL`, `ubBisectR`) directly in
   unnormalized Bernstein form (zero power-basis re-expansion per leaf).
2. Conic-combination leaf certificates (`ubComb`): proves `∑ w_j * B_j > 0`
   for `w_j : ℕ`, eliminating codimension-1 disjunction interfaces!
3. Master theorem `checkTree_sound`: a single kernel `by decide` on
   `checkTree (ps.map (fun p => polyToUB (pTrim p))) T = true` proves
   `∃ p ∈ ps, 0 < evalPoly p x` for all `x ∈ [0, 1]^n`.
4. Generic `Poly n` builders (`pDeltaX`, `pDeltaX1`, `pDeltaX4`) + `sol0` bounds
   (`689/1250 < sol0 < 5513/10000`) for `taudD1numX` / `taudX` debts.

Trust: no `axiom` / `sorry` / `admit` / `native_decide`; Standard Three only.
-/

@[expose] public section


namespace Kepler.Nli.Engines.BernPoly.Subbox

open Kepler.Nli.Engines.BernPoly

/-! ## Scaling operations on `Poly n` -/

/-- Scale every integer coefficient of `Poly n` by a natural number `k`. -/
def pScale : {n : ℕ} → ℕ → Poly n → Poly n
  | 0, k, c => (k : ℤ) * c
  | n + 1, k, ps => ps.map (pScale (n := n) k)

/-- Double every integer coefficient of `Poly n`. -/
def pScale2 : {n : ℕ} → Poly n → Poly n
  | 0, c => c + c
  | n + 1, ps => ps.map (pScale2 (n := n))

private theorem evalListUB_map_scale {α : Type} (ev : α → ℝ) (f : α → α) (c : ℝ)
    (hf : ∀ a, ev (f a) = c * ev a) (t : ℝ) (u : List α) :
    evalListUB ev t (u.map f) = c * evalListUB ev t u := by
  induction u with
  | nil => simp [evalListUB]
  | cons a us ih =>
    simp only [List.map_cons, evalListUB, List.length_map, hf, ih]
    ring

theorem evalUB_pScale {n : ℕ} (k : ℕ) (b : Poly n) (x : Fin n → ℝ) :
    evalUB (pScale k b) x = (k : ℝ) * evalUB b x := by
  induction n with
  | zero => simp [pScale, evalUB]
  | succ m ih =>
    exact evalListUB_map_scale _ (pScale (n := m) k) (k : ℝ) (fun a => ih a _) (x 0) b

theorem evalUB_pScale2 {n : ℕ} (b : Poly n) (x : Fin n → ℝ) :
    evalUB (pScale2 b) x = 2 * evalUB b x := by
  induction n with
  | zero =>
    simp only [pScale2, evalUB, Int.cast_add]
    ring
  | succ m ih =>
    exact evalListUB_map_scale _ (pScale2 (n := m)) 2 (fun a => ih a _) (x 0) b

/-! ## Reversal identity for `evalListUB` -/

private theorem evalListUB_snoc {α : Type} (ev : α → ℝ) (t : ℝ) (u : List α) (a : α) :
    evalListUB ev t (u ++ [a]) = (1 - t) * evalListUB ev t u + t ^ u.length * ev a := by
  induction u with
  | nil => simp [evalListUB]
  | cons b bs ih =>
    simp [List.cons_append, evalListUB, ih, pow_succ]
    ring

private theorem evalListUB_reverse {α : Type} (ev : α → ℝ) (t : ℝ) (u : List α) :
    evalListUB ev t u.reverse = evalListUB ev (1 - t) u := by
  induction u with
  | nil => rfl
  | cons b bs ih =>
    rw [List.reverse_cons, evalListUB_snoc, ih, List.length_reverse]
    simp only [evalListUB]
    have h1 : 1 - (1 - t) = t := by ring
    rw [h1]
    ring

/-! ## 1D exact integer de Casteljau bisection -/

private theorem evalListUB_zipWith' {α : Type} (ev : α → ℝ) (add : α → α → α)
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

/-- Multiply an unnormalized Bernstein list by `((1 - t) + 2*t) = 1 + t`. -/
def ubElevRStep {α : Type} (z : α) (add : α → α → α) (scale2 : α → α) (u : List α) : List α :=
  List.zipWith add (u ++ [z]) (z :: u.map scale2)

private theorem ubElevRStep_length {α : Type} (z : α) (add : α → α → α) (scale2 : α → α)
    (u : List α) : (ubElevRStep z add scale2 u).length = u.length + 1 := by
  simp [ubElevRStep]

private theorem evalListUB_ubElevRStep {α : Type} (ev : α → ℝ) (z : α)
    (add : α → α → α) (scale2 : α → α)
    (hz : ev z = 0) (hadd : ∀ a b, ev (add a b) = ev a + ev b)
    (hs2 : ∀ a, ev (scale2 a) = 2 * ev a) (t : ℝ) (u : List α) :
    evalListUB ev t (ubElevRStep z add scale2 u) = (1 + t) * evalListUB ev t u := by
  unfold ubElevRStep
  rw [evalListUB_zipWith' ev add hadd t _ _ (by simp)]
  rw [evalListUB_snoc, hz, mul_zero, add_zero]
  simp only [evalListUB, hz, zero_mul, zero_add]
  rw [evalListUB_map_scale ev scale2 2 hs2]
  ring

/-- Right-half bisection of an unnormalized Bernstein list:
`evalListUB ev t (listBisectR u) = 2^(u.length - 1) * evalListUB ev ((1 + t) / 2) u`. -/
def listBisectR {α : Type} (z : α) (add : α → α → α) (scale2 : α → α) : List α → List α
  | [] => []
  | [b] => [b]
  | b :: bs =>
    let r := listBisectR z add scale2 bs
    match ubElevRStep z add scale2 r with
    | [] => [b]
    | r0 :: rs => add b r0 :: rs

private theorem listBisectR_length {α : Type} (z : α) (add : α → α → α) (scale2 : α → α)
    (u : List α) : (listBisectR z add scale2 u).length = u.length := by
  induction u with
  | nil => rfl
  | cons b bs ih =>
    cases bs with
    | nil => rfl
    | cons b1 bs' =>
      dsimp only [listBisectR]
      have hlen : (ubElevRStep z add scale2 (listBisectR z add scale2 (b1 :: bs'))).length =
          (b1 :: bs').length + 1 := by
        rw [ubElevRStep_length, ih]
      cases h : ubElevRStep z add scale2 (listBisectR z add scale2 (b1 :: bs')) with
      | nil => rw [h] at hlen; simp at hlen
      | cons r0 rs =>
        rw [h] at hlen
        simp only [List.length_cons] at hlen ⊢
        omega

private theorem evalListUB_listBisectR {α : Type} (ev : α → ℝ) (z : α)
    (add : α → α → α) (scale2 : α → α)
    (hz : ev z = 0) (hadd : ∀ a b, ev (add a b) = ev a + ev b)
    (hs2 : ∀ a, ev (scale2 a) = 2 * ev a) (t : ℝ) (u : List α) :
    evalListUB ev t (listBisectR z add scale2 u) =
      (2 : ℝ) ^ (u.length - 1) * evalListUB ev ((1 + t) / 2) u := by
  induction u with
  | nil => simp [listBisectR, evalListUB]
  | cons b bs ih =>
    cases bs with
    | nil => simp [listBisectR, evalListUB]
    | cons b1 bs' =>
      dsimp only [listBisectR]
      set bs'' := b1 :: bs'
      set r := listBisectR z add scale2 bs''
      have hrlen : r.length = bs''.length := listBisectR_length z add scale2 bs''
      have helen : (ubElevRStep z add scale2 r).length = bs''.length + 1 := by
        rw [ubElevRStep_length, hrlen]
      cases he : ubElevRStep z add scale2 r with
      | nil => rw [he] at helen; simp at helen
      | cons r0 rs =>
        have hrslen : rs.length = bs''.length := by
          rw [he, List.length_cons] at helen; omega
        have heval_er : evalListUB ev t (r0 :: rs) = (1 + t) * evalListUB ev t r := by
          rw [← he]
          exact evalListUB_ubElevRStep ev z add scale2 hz hadd hs2 t r
        have hstep : evalListUB ev t (add b r0 :: rs) =
            ev b * (1 - t) ^ bs''.length + evalListUB ev t (r0 :: rs) := by
          simp only [evalListUB, hrslen, hadd]
          ring
        rw [hstep, heval_er, ih]
        have hd_pos : 1 ≤ bs''.length := by simp [bs'']
        have hpow : (2 : ℝ) ^ bs''.length = 2 * (2 : ℝ) ^ (bs''.length - 1) := by
          conv_lhs => rw [show bs''.length = (bs''.length - 1) + 1 by omega, pow_succ]
          ring
        simp only [List.length_cons, Nat.add_sub_cancel, evalListUB]
        have hhalf : (2 : ℝ) ^ bs''.length * (1 - (1 + t) / 2) ^ bs''.length = (1 - t) ^ bs''.length
          := by
          rw [← mul_pow]
          congr 1
          ring
        calc ev b * (1 - t) ^ bs''.length +
              (1 + t) * ((2 : ℝ) ^ (bs''.length - 1) * evalListUB ev ((1 + t) / 2) bs'')
            = ev b * ((2 : ℝ) ^ bs''.length * (1 - (1 + t) / 2) ^ bs''.length) +
              (2 * (2 : ℝ) ^ (bs''.length - 1)) * ((1 + t) / 2 * evalListUB ev ((1 + t) / 2) bs'')
                := by
                rw [hhalf]; ring
          _ = (2 : ℝ) ^ bs''.length *
              (ev b * (1 - (1 + t) / 2) ^ bs''.length + (1 + t) / 2 * evalListUB ev ((1 + t) / 2)
                bs'') := by
                rw [← hpow]; ring

/-- Left-half bisection of an unnormalized Bernstein list:
`evalListUB ev t (listBisectL u) = 2^(u.length - 1) * evalListUB ev (t / 2) u`. -/
def listBisectL {α : Type} (z : α) (add : α → α → α) (scale2 : α → α) (u : List α) : List α :=
  (listBisectR z add scale2 u.reverse).reverse

private theorem evalListUB_listBisectL {α : Type} (ev : α → ℝ) (z : α)
    (add : α → α → α) (scale2 : α → α)
    (hz : ev z = 0) (hadd : ∀ a b, ev (add a b) = ev a + ev b)
    (hs2 : ∀ a, ev (scale2 a) = 2 * ev a) (t : ℝ) (u : List α) :
    evalListUB ev t (listBisectL z add scale2 u) =
      (2 : ℝ) ^ (u.length - 1) * evalListUB ev (t / 2) u := by
  unfold listBisectL
  rw [evalListUB_reverse, evalListUB_listBisectR ev z add scale2 hz hadd hs2,
    List.length_reverse, evalListUB_reverse]
  have h1 : 1 - (1 + (1 - t)) / 2 = t / 2 := by ring
  rw [h1]

/-! ## Uniform-degree 1D bisection (handles ragged inner lists safely) -/

private theorem ubElevateN_length' {α : Type} (z : α) (add : α → α → α) (k : ℕ) (u : List α) :
    (ubElevateN z add k u).length = u.length + k := by
  induction k generalizing u with
  | zero => simp [ubElevateN]
  | succ k ih =>
    simp [ubElevateN, ih, ubElevateStep]
    omega

private theorem evalListUB_ubElevateN' {α : Type} (ev : α → ℝ) (z : α) (add : α → α → α)
    (hz : ev z = 0) (hadd : ∀ a b, ev (add a b) = ev a + ev b) (t : ℝ) (k : ℕ) (u : List α) :
    evalListUB ev t (ubElevateN z add k u) = evalListUB ev t u := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    simp only [ubElevateN]
    rw [ih]
    unfold ubElevateStep
    rw [evalListUB_zipWith' ev add hadd t _ _ (by simp)]
    rw [evalListUB_snoc, hz, mul_zero, add_zero]
    simp only [evalListUB, hz, zero_mul, zero_add]
    ring

/-- Left-half bisection padded to uniform degree `d`. -/
def listBisectLDeg {α : Type} (z : α) (add : α → α → α) (scale2 : α → α) (d : ℕ) :
    List α → List α
  | [] => []
  | u => listBisectL z add scale2 (ubElevateN z add (d + 1 - u.length) u)

/-- Right-half bisection padded to uniform degree `d`. -/
def listBisectRDeg {α : Type} (z : α) (add : α → α → α) (scale2 : α → α) (d : ℕ) :
    List α → List α
  | [] => []
  | u => listBisectR z add scale2 (ubElevateN z add (d + 1 - u.length) u)

private theorem evalListUB_listBisectLDeg {α : Type} (ev : α → ℝ) (z : α)
    (add : α → α → α) (scale2 : α → α)
    (hz : ev z = 0) (hadd : ∀ a b, ev (add a b) = ev a + ev b)
    (hs2 : ∀ a, ev (scale2 a) = 2 * ev a) (d : ℕ) (t : ℝ) (u : List α)
    (hdeg : u.length - 1 ≤ d) :
    evalListUB ev t (listBisectLDeg z add scale2 d u) =
      (2 : ℝ) ^ d * evalListUB ev (t / 2) u := by
  cases u with
  | nil => simp [listBisectLDeg, evalListUB]
  | cons a us =>
    dsimp only [listBisectLDeg]
    rw [evalListUB_listBisectL ev z add scale2 hz hadd hs2,
      evalListUB_ubElevateN' ev z add hz hadd, ubElevateN_length']
    have hlen : (a :: us).length + (d + 1 - (a :: us).length) - 1 = d := by
      simp only [List.length_cons] at hdeg ⊢
      omega
    rw [hlen]

private theorem evalListUB_listBisectRDeg {α : Type} (ev : α → ℝ) (z : α)
    (add : α → α → α) (scale2 : α → α)
    (hz : ev z = 0) (hadd : ∀ a b, ev (add a b) = ev a + ev b)
    (hs2 : ∀ a, ev (scale2 a) = 2 * ev a) (d : ℕ) (t : ℝ) (u : List α)
    (hdeg : u.length - 1 ≤ d) :
    evalListUB ev t (listBisectRDeg z add scale2 d u) =
      (2 : ℝ) ^ d * evalListUB ev ((1 + t) / 2) u := by
  cases u with
  | nil => simp [listBisectRDeg, evalListUB]
  | cons a us =>
    dsimp only [listBisectRDeg]
    rw [evalListUB_listBisectR ev z add scale2 hz hadd hs2,
      evalListUB_ubElevateN' ev z add hz hadd, ubElevateN_length']
    have hlen : (a :: us).length + (d + 1 - (a :: us).length) - 1 = d := by
      simp only [List.length_cons] at hdeg ⊢
      omega
    rw [hlen]

/-! ## Multivariate axis bisection on `Poly n` -/

/-- Maximum degree of `b : Poly n` along coordinate `axis`. -/
def ubDegAt : {n : ℕ} → Fin n → Poly n → ℕ
  | 0, i, _ => Fin.elim0 i
  | n + 1, i, bs =>
    Fin.cases (bs.length - 1)
      (fun j => bs.foldl (fun acc b => max acc (ubDegAt (n := n) j b)) 0) i

/-- Left-half bisection of `b : Poly n` along coordinate `axis` at uniform degree `d`. -/
def ubBisectL : {n : ℕ} → Fin n → ℕ → Poly n → Poly n
  | 0, i, _, _ => Fin.elim0 i
  | n + 1, i, d, bs =>
    Fin.cases
      (listBisectLDeg (pZero (n := n)) (ubAdd (n := n)) (pScale2 (n := n)) d bs)
      (fun j => bs.map (ubBisectL (n := n) j d)) i

/-- Right-half bisection of `b : Poly n` along coordinate `axis` at uniform degree `d`. -/
def ubBisectR : {n : ℕ} → Fin n → ℕ → Poly n → Poly n
  | 0, i, _, _ => Fin.elim0 i
  | n + 1, i, d, bs =>
    Fin.cases
      (listBisectRDeg (pZero (n := n)) (ubAdd (n := n)) (pScale2 (n := n)) d bs)
      (fun j => bs.map (ubBisectR (n := n) j d)) i

private theorem foldl_max_le {α : Type} (f : α → ℕ) (l : List α) (init d : ℕ)
    (h : l.foldl (fun acc a => max acc (f a)) init ≤ d) :
    init ≤ d ∧ ∀ a ∈ l, f a ≤ d := by
  induction l generalizing init with
  | nil => exact ⟨h, fun _ ha => by simp at ha⟩
  | cons x xs ih =>
    simp only [List.foldl_cons] at h
    obtain ⟨h1, h2⟩ := ih (max init (f x)) h
    exact ⟨le_trans (le_max_left _ _) h1, fun a ha => by
      rcases List.mem_cons.mp ha with rfl | hmem
      · exact le_trans (le_max_right _ _) h1
      · exact h2 a hmem⟩

private theorem evalListUB_map_scale_mem {α : Type} (ev1 ev2 : α → ℝ) (f : α → α) (c : ℝ)
    (u : List α) (hf : ∀ a ∈ u, ev1 (f a) = c * ev2 a) (t : ℝ) :
    evalListUB ev1 t (u.map f) = c * evalListUB ev2 t u := by
  induction u with
  | nil => simp [evalListUB]
  | cons a us ih =>
    simp only [List.map_cons, evalListUB, List.length_map]
    rw [hf a (List.mem_cons_self ..), ih (fun b hb => hf b (List.mem_cons_of_mem _ hb))]
    ring

theorem evalUB_ubBisectL {n : ℕ} (axis : Fin n) (d : ℕ) (b : Poly n)
    (hdeg : ubDegAt axis b ≤ d) (x : Fin n → ℝ) :
    evalUB (ubBisectL axis d b) (Function.update x axis (2 * x axis)) =
      (2 : ℝ) ^ d * evalUB b x := by
  induction n with
  | zero => exact Fin.elim0 axis
  | succ m ih =>
    refine Fin.cases ?_ ?_ axis hdeg
    · intro hdeg0
      simp only [ubDegAt, Fin.cases_zero] at hdeg0
      simp only [ubBisectL, Fin.cases_zero, evalUB, Function.update_self]
      have hsucc : (fun i : Fin m => Function.update x 0 (2 * x 0) i.succ) =
          (fun i : Fin m => x i.succ) := by
        funext i; exact Function.update_of_ne (Fin.succ_ne_zero i) _ _
      rw [hsucc]
      rw [evalListUB_listBisectLDeg _ (pZero (n := m)) (ubAdd (n := m)) (pScale2 (n := m))
        (evalUB_zero _) (fun u v => evalUB_ubAdd u v _) (fun u => evalUB_pScale2 u _) d _ b hdeg0]
      have hhalf : 2 * x 0 / 2 = x 0 := by ring
      rw [hhalf]
    · intro j hdegj
      simp only [ubDegAt, Fin.cases_succ] at hdegj
      have hall := (foldl_max_le (ubDegAt (n := m) j) b 0 d hdegj).2
      simp only [ubBisectL, Fin.cases_succ, evalUB]
      have h0 : Function.update x j.succ (2 * x j.succ) 0 = x 0 :=
        Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
      have hsucc : (fun i : Fin m => Function.update x j.succ (2 * x j.succ) i.succ) =
          Function.update (fun i : Fin m => x i.succ) j (2 * x j.succ) := by
        funext i
        by_cases hij : i = j
        · subst hij; simp
        · have hne : i.succ ≠ j.succ := fun h => hij (Fin.succ_inj.mp h)
          rw [Function.update_of_ne hne, Function.update_of_ne hij]
      rw [h0, hsucc]
      exact evalListUB_map_scale_mem _ _ (ubBisectL (n := m) j d) ((2 : ℝ) ^ d) b
        (fun a ha => ih j a (hall a ha) (fun i => x i.succ)) (x 0)

theorem evalUB_ubBisectR {n : ℕ} (axis : Fin n) (d : ℕ) (b : Poly n)
    (hdeg : ubDegAt axis b ≤ d) (x : Fin n → ℝ) :
    evalUB (ubBisectR axis d b) (Function.update x axis (2 * x axis - 1)) =
      (2 : ℝ) ^ d * evalUB b x := by
  induction n with
  | zero => exact Fin.elim0 axis
  | succ m ih =>
    refine Fin.cases ?_ ?_ axis hdeg
    · intro hdeg0
      simp only [ubDegAt, Fin.cases_zero] at hdeg0
      simp only [ubBisectR, Fin.cases_zero, evalUB, Function.update_self]
      have hsucc : (fun i : Fin m => Function.update x 0 (2 * x 0 - 1) i.succ) =
          (fun i : Fin m => x i.succ) := by
        funext i; exact Function.update_of_ne (Fin.succ_ne_zero i) _ _
      rw [hsucc]
      rw [evalListUB_listBisectRDeg _ (pZero (n := m)) (ubAdd (n := m)) (pScale2 (n := m))
        (evalUB_zero _) (fun u v => evalUB_ubAdd u v _) (fun u => evalUB_pScale2 u _) d _ b hdeg0]
      have hhalf : (1 + (2 * x 0 - 1)) / 2 = x 0 := by ring
      rw [hhalf]
    · intro j hdegj
      simp only [ubDegAt, Fin.cases_succ] at hdegj
      have hall := (foldl_max_le (ubDegAt (n := m) j) b 0 d hdegj).2
      simp only [ubBisectR, Fin.cases_succ, evalUB]
      have h0 : Function.update x j.succ (2 * x j.succ - 1) 0 = x 0 :=
        Function.update_of_ne (Fin.succ_ne_zero j).symm _ _
      have hsucc : (fun i : Fin m => Function.update x j.succ (2 * x j.succ - 1) i.succ) =
          Function.update (fun i : Fin m => x i.succ) j (2 * x j.succ - 1) := by
        funext i
        by_cases hij : i = j
        · subst hij; simp
        · have hne : i.succ ≠ j.succ := fun h => hij (Fin.succ_inj.mp h)
          rw [Function.update_of_ne hne, Function.update_of_ne hij]
      rw [h0, hsucc]
      exact evalListUB_map_scale_mem _ _ (ubBisectR (n := m) j d) ((2 : ℝ) ^ d) b
        (fun a ha => ih j a (hall a ha) (fun i => x i.succ)) (x 0)

/-! ## Conic combination & Bernstein subdivision tree checker -/

/-- Conic combination `∑_{(idx, w) ∈ ws} w * bs[idx]` in unnormalized Bernstein form. -/
def ubComb {n : ℕ} (bs : List (Poly n)) : List (ℕ × ℕ) → Poly n
  | [] => pZero (n := n)
  | [(idx, w)] =>
    match bs[idx]? with
    | some b => if w == 1 then b else pScale w b
    | none => pZero (n := n)
  | (idx, w) :: p2 :: rest =>
    let term := match bs[idx]? with
      | some b => if w == 1 then b else pScale w b
      | none => pZero (n := n)
    ubAdd term (ubComb bs (p2 :: rest))

private theorem ubComb_nonpos {n : ℕ} (bs : List (Poly n)) (ws : List (ℕ × ℕ)) (x : Fin n → ℝ)
    (hall : ∀ b ∈ bs, evalUB b x ≤ 0) :
    evalUB (ubComb bs ws) x ≤ 0 := by
  induction ws with
  | nil => simp [ubComb, evalUB_zero]
  | cons p rest ih =>
    rcases p with ⟨idx, w⟩
    have hterm : evalUB (match bs[idx]? with
        | some b => if w == 1 then b else pScale w b
        | none => pZero (n := n)) x ≤ 0 := by
      cases hget : bs[idx]? with
      | none => simp [evalUB_zero]
      | some b =>
        split_ifs
        · exact hall b (List.mem_of_getElem? hget)
        · rw [evalUB_pScale]
          exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hall b (List.mem_of_getElem?
            hget))
    cases rest with
    | nil =>
      simpa only [ubComb] using hterm
    | cons p2 rest2 =>
      simp only [ubComb, evalUB_ubAdd]
      linarith

/-- Binary Bernstein subdivision tree with conic-combination leaves. -/
inductive BernTree (n : ℕ) where
  | leaf (ws : List (ℕ × ℕ))
  | split (axis : Fin n) (left right : BernTree n)

/-- Kernel-decidable verifier for a `BernTree` on a list of Bernstein polynomials. -/
def checkTree {n : ℕ} (bs : List (Poly n)) : BernTree n → Bool
  | .leaf ws => allPos (ubComb bs ws)
  | .split axis l r =>
    checkTree (bs.map (fun b => ubBisectL axis (ubDegAt axis b) b)) l &&
    checkTree (bs.map (fun b => ubBisectR axis (ubDegAt axis b) b)) r

theorem checkTree_ub_sound {n : ℕ} (bs : List (Poly n)) (T : BernTree n)
    (hcert : checkTree bs T = true) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    ∃ b ∈ bs, 0 < evalUB b x := by
  induction T generalizing bs x with
  | leaf ws =>
    simp only [checkTree] at hcert
    have hpos : 0 < evalUB (ubComb bs ws) x := evalUB_pos _ x hcert hx
    by_contra hnone
    push Not at hnone
    have hle := ubComb_nonpos bs ws x hnone
    linarith
  | split axis l r ihl ihr =>
    simp only [checkTree, Bool.and_eq_true] at hcert
    by_cases hmid : x axis ≤ (1 : ℝ) / 2
    · let x' : Fin n → ℝ := Function.update x axis (2 * x axis)
      have hx' : ∀ i, 0 ≤ x' i ∧ x' i ≤ 1 := by
        intro i
        by_cases hi : i = axis
        · subst hi; simp only [x', Function.update_self]; constructor <;> linarith [(hx i).1]
        · simp only [x', Function.update_of_ne hi]; exact hx i
      obtain ⟨b', hb', hpos'⟩ := ihl _ hcert.1 x' hx'
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
      rw [evalUB_ubBisectL axis (ubDegAt axis b) b le_rfl x] at hpos'
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (ubDegAt axis b) := by positivity
      exact ⟨b, hb, by nlinarith⟩
    · let x' : Fin n → ℝ := Function.update x axis (2 * x axis - 1)
      have hx' : ∀ i, 0 ≤ x' i ∧ x' i ≤ 1 := by
        intro i
        by_cases hi : i = axis
        · subst hi; simp only [x', Function.update_self]; constructor <;> linarith [(hx i).2]
        · simp only [x', Function.update_of_ne hi]; exact hx i
      obtain ⟨b', hb', hpos'⟩ := ihr _ hcert.2 x' hx'
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
      rw [evalUB_ubBisectR axis (ubDegAt axis b) b le_rfl x] at hpos'
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (ubDegAt axis b) := by positivity
      exact ⟨b, hb, by nlinarith⟩

/-- Master disjunction theorem: if `checkTree (ps.map (fun p => polyToUB (pTrim p))) T = true`,
then for every `x ∈ [0, 1]^n`, at least one `p ∈ ps` satisfies `0 < evalPoly p x`. -/
theorem checkTree_sound {n : ℕ} (ps : List (Poly n)) (T : BernTree n)
    (hcert : checkTree (ps.map (fun p => polyToUB (pTrim p))) T = true)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    ∃ p ∈ ps, 0 < evalPoly p x := by
  obtain ⟨b, hb, hpos⟩ := checkTree_ub_sound _ T hcert x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
  rw [evalUB_polyToUB, evalPoly_trim] at hpos
  exact ⟨p, hp, hpos⟩

/-! ## Generic `Poly n` polynomial builders -/

/-- Square of a polynomial. -/
def pSq {n : ℕ} (p : Poly n) : Poly n := pMul p p

theorem evalPoly_pSq {n : ℕ} (p : Poly n) (x : Fin n → ℝ) :
    evalPoly (pSq p) x = evalPoly p x ^ 2 := by
  simp only [pSq, evalPoly_mul, sq]

/-- Affine slot `lo + w * t_i` in `Poly n`. -/
def pLin {n : ℕ} (lo w : ℤ) (i : Fin n) : Poly n :=
  pAdd (pConst lo) (pMul (pConst w) (pVar i))

theorem evalPoly_pLin {n : ℕ} (lo w : ℤ) (i : Fin n) (t : Fin n → ℝ) :
    evalPoly (pLin lo w i) t = (lo : ℝ) + (w : ℝ) * t i := by
  simp [pLin, evalPoly_add, evalPoly_const, evalPoly_mul, evalPoly_var]

/-- Generic `deltaX` in `Poly n`. -/
def pDeltaX {n : ℕ} (a1 a2 a3 a4 a5 a6 : Poly n) : Poly n :=
  let t1 := pMul (pMul a1 a4) (pAdd (pNeg a1) (pAdd a2 (pAdd a3 (pAdd (pNeg a4) (pAdd a5 a6)))))
  let t2 := pMul (pMul a2 a5) (pAdd a1 (pAdd (pNeg a2) (pAdd a3 (pAdd a4 (pAdd (pNeg a5) a6)))))
  let t3 := pMul (pMul a3 a6) (pAdd a1 (pAdd a2 (pAdd (pNeg a3) (pAdd a4 (pAdd a5 (pNeg a6))))))
  pSub (pSub (pSub (pSub (pAdd t1 (pAdd t2 t3))
    (pMul (pMul a2 a3) a4)) (pMul (pMul a1 a3) a5)) (pMul (pMul a1 a2) a6)) (pMul (pMul a4 a5) a6)

/-- Generic `deltaX1` in `Poly n`. -/
def pDeltaX1 {n : ℕ} (a1 a2 a3 a4 a5 a6 : Poly n) : Poly n :=
  pAdd (pNeg (pMul a1 a4))
    (pAdd (pMul a2 a5)
      (pAdd (pNeg (pMul a3 a5))
        (pAdd (pNeg (pMul a2 a6))
          (pAdd (pMul a3 a6)
            (pMul a4 (pAdd (pNeg a1) (pAdd a2 (pAdd a3 (pAdd (pNeg a4) (pAdd a5 a6))))))))))

/-- Generic `deltaX4` in `Poly n`. -/
def pDeltaX4 {n : ℕ} (a1 a2 a3 a4 a5 a6 : Poly n) : Poly n :=
  pAdd (pNeg (pMul a2 a3))
    (pAdd (pNeg (pMul a1 a4))
      (pAdd (pMul a2 a5)
        (pAdd (pMul a3 a6)
          (pAdd (pNeg (pMul a5 a6))
            (pMul a1 (pAdd (pNeg a1) (pAdd a2 (pAdd a3 (pAdd (pNeg a4) (pAdd a5 a6))))))))))

theorem evalPoly_pDeltaX {n : ℕ} (a1 a2 a3 a4 a5 a6 : Poly n) (t : Fin n → ℝ) :
    evalPoly (pDeltaX a1 a2 a3 a4 a5 a6) t =
      Kepler.Text.deltaX (evalPoly a1 t) (evalPoly a2 t) (evalPoly a3 t)
        (evalPoly a4 t) (evalPoly a5 t) (evalPoly a6 t) := by
  simp only [pDeltaX, Kepler.Text.deltaX, evalPoly_add, evalPoly_sub, evalPoly_neg, evalPoly_mul]
  ring

theorem evalPoly_pDeltaX1 {n : ℕ} (a1 a2 a3 a4 a5 a6 : Poly n) (t : Fin n → ℝ) :
    evalPoly (pDeltaX1 a1 a2 a3 a4 a5 a6) t =
      -(evalPoly a1 t) * evalPoly a4 t + evalPoly a2 t * evalPoly a5 t -
        evalPoly a3 t * evalPoly a5 t - evalPoly a2 t * evalPoly a6 t +
        evalPoly a3 t * evalPoly a6 t +
        evalPoly a4 t * (-evalPoly a1 t + evalPoly a2 t + evalPoly a3 t -
          evalPoly a4 t + evalPoly a5 t + evalPoly a6 t) := by
  simp only [pDeltaX1, evalPoly_add, evalPoly_neg, evalPoly_mul]
  ring

theorem evalPoly_pDeltaX4 {n : ℕ} (a1 a2 a3 a4 a5 a6 : Poly n) (t : Fin n → ℝ) :
    evalPoly (pDeltaX4 a1 a2 a3 a4 a5 a6) t =
      Kepler.Text.deltaX4 (evalPoly a1 t) (evalPoly a2 t) (evalPoly a3 t)
        (evalPoly a4 t) (evalPoly a5 t) (evalPoly a6 t) := by
  simp only [pDeltaX4, Kepler.Text.deltaX4, evalPoly_add, evalPoly_neg, evalPoly_mul]
  ring

/-! ## Exact rational bounds on `sol0` (`0.5512 < sol0 < 0.5513`) -/

/-- For all `x ≥ 0`, `x - x^3/3 + x^5/5 - x^7/7 + x^9/9 - x^11/11 ≤ arctan x`.
Proof: the difference vanishes at `0` and has derivative `x^12 / (1 + x^2) ≥ 0`. -/
theorem poly11_le_arctan {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 3 + x ^ 5 / 5 - x ^ 7 / 7 + x ^ 9 / 9 - x ^ 11 / 11 ≤ Real.arctan x := by
  let f : ℝ → ℝ := fun t =>
    Real.arctan t - (t - t ^ 3 / 3 + t ^ 5 / 5 - t ^ 7 / 7 + t ^ 9 / 9 - t ^ 11 / 11)
  have hderiv : ∀ t : ℝ, HasDerivAt f (t ^ 12 / (1 + t ^ 2)) t := by
    intro t
    have h1 : HasDerivAt (fun y : ℝ => y) 1 t := hasDerivAt_id t
    have h3 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (t ^ 2) t :=
      ((hasDerivAt_pow 3 t).div_const (3 : ℝ)).congr_deriv (by ring)
    have h5 : HasDerivAt (fun y : ℝ => y ^ 5 / 5) (t ^ 4) t :=
      ((hasDerivAt_pow 5 t).div_const (5 : ℝ)).congr_deriv (by ring)
    have h7 : HasDerivAt (fun y : ℝ => y ^ 7 / 7) (t ^ 6) t :=
      ((hasDerivAt_pow 7 t).div_const (7 : ℝ)).congr_deriv (by ring)
    have h9 : HasDerivAt (fun y : ℝ => y ^ 9 / 9) (t ^ 8) t :=
      ((hasDerivAt_pow 9 t).div_const (9 : ℝ)).congr_deriv (by ring)
    have h11 : HasDerivAt (fun y : ℝ => y ^ 11 / 11) (t ^ 10) t :=
      ((hasDerivAt_pow 11 t).div_const (11 : ℝ)).congr_deriv (by ring)
    have ha : HasDerivAt Real.arctan (1 / (1 + t ^ 2)) t := Real.hasDerivAt_arctan t
    refine (ha.sub (((((h1.sub h3).add h5).sub h7).add h9).sub h11)).congr_deriv ?_
    have hden : 1 + t ^ 2 ≠ 0 := by positivity
    field_simp [hden]
    ring
  have hC : Continuous f := continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  have hD : Differentiable ℝ f := fun t => (hderiv t).differentiableAt
  have hnn : 0 ≤ f x := Kepler.NliBanks12.nb12_nonneg_of_deriv hC hD
    (by simp [f]) (fun t _ => by rw [(hderiv t).deriv]; positivity) x hx
  dsimp only [f] at hnn
  linarith

private theorem sol0_eq_pi_half_sub_three_arctan :
    Kepler.Text.sol0 = Real.pi / 2 - 3 * Real.arctan (1 / Real.sqrt 8) := by
  have harccos : Real.arccos ((1 : ℝ) / 3) = Real.pi / 2 - Real.arcsin ((1 : ℝ) / 3) :=
    Real.arccos_eq_pi_div_two_sub_arcsin _
  have harcsin : Real.arcsin ((1 : ℝ) / 3) = Real.arctan (1 / Real.sqrt 8) := by
    rw [Real.arcsin_eq_arctan ⟨by norm_num, by norm_num⟩]
    congr 1
    have h8 : 1 - ((1 : ℝ) / 3) ^ 2 = 8 / 9 := by norm_num
    rw [h8, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 8),
      show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    field_simp
  unfold Kepler.Text.sol0
  rw [harccos, harcsin]
  ring

theorem sol0_gt_5512 : (5512 : ℝ) / 10000 < Kepler.Text.sol0 := by
  rw [sol0_eq_pi_half_sub_three_arctan]
  have hs8_pos : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have hinv_le : 1 / Real.sqrt 8 ≤ (353554 : ℝ) / 1000000 := by
    rw [div_le_iff₀ hs8_pos]
    have hsq : ((1 : ℝ) / ((353554 : ℝ) / 1000000)) ^ 2 ≤ (Real.sqrt 8) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]; norm_num
    have hle : (1 : ℝ) / ((353554 : ℝ) / 1000000) ≤ Real.sqrt 8 := by
      nlinarith [hs8_pos]
    nlinarith [hle]
  have hatan_le : Real.arctan (1 / Real.sqrt 8) ≤ Real.arctan ((353554 : ℝ) / 1000000) :=
    Real.arctan_mono hinv_le
  have hpoly := arctan_le_poly9 (x := (353554 : ℝ) / 1000000) (by norm_num)
  have hpi : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hnum : (5512 : ℝ) / 10000 < (3.141592 : ℝ) / 2 -
      3 * ((353554 : ℝ) / 1000000 - ((353554 : ℝ) / 1000000) ^ 3 / 3 +
        ((353554 : ℝ) / 1000000) ^ 5 / 5 - ((353554 : ℝ) / 1000000) ^ 7 / 7 +
        ((353554 : ℝ) / 1000000) ^ 9 / 9) := by norm_num
  linarith

theorem sol0_lt_5513 : Kepler.Text.sol0 < (5513 : ℝ) / 10000 := by
  rw [sol0_eq_pi_half_sub_three_arctan]
  have hs8_pos : 0 < Real.sqrt 8 := Real.sqrt_pos.mpr (by norm_num)
  have hinv_ge : (353553 : ℝ) / 1000000 ≤ 1 / Real.sqrt 8 := by
    rw [le_div_iff₀ hs8_pos]
    have hsq : (Real.sqrt 8) ^ 2 ≤ ((1 : ℝ) / ((353553 : ℝ) / 1000000)) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]; norm_num
    have hle : Real.sqrt 8 ≤ (1 : ℝ) / ((353553 : ℝ) / 1000000) := by
      nlinarith [hs8_pos]
    nlinarith [hle]
  have hatan_ge : Real.arctan ((353553 : ℝ) / 1000000) ≤ Real.arctan (1 / Real.sqrt 8) :=
    Real.arctan_mono hinv_ge
  have hpoly := poly11_le_arctan (x := (353553 : ℝ) / 1000000) (by norm_num)
  have hpi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hnum : (3.141593 : ℝ) / 2 -
      3 * ((353553 : ℝ) / 1000000 - ((353553 : ℝ) / 1000000) ^ 3 / 3 +
        ((353553 : ℝ) / 1000000) ^ 5 / 5 - ((353553 : ℝ) / 1000000) ^ 7 / 7 +
        ((353553 : ℝ) / 1000000) ^ 9 / 9 - ((353553 : ℝ) / 1000000) ^ 11 / 11) <
      (5513 : ℝ) / 10000 := by norm_num
  linarith

end Kepler.Nli.Engines.BernPoly.Subbox
