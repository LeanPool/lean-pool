/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200RawCertificate
public import LeanPool.ConservedThermalRegister.CountableRotors
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Algebra.BigOperators.Option
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! # Smooth entropy bounds for deterministic grouping at fixed stochastic terminals -/

@[expose] public section

namespace C200.Coding
open Finset
open scoped ENNReal
noncomputable section

/-- A single descriptor's mass is bounded by the mass of its image; no finite
support or uniform lower bound on the atom probabilities. -/
theorem atom_le_image {D Y : Type*} (P : D → ℝ≥0∞) (f : D → Y) (a : D) :
    P a ≤ Physical.epush P f (f a) := by
  classical
  unfold Physical.epush
  simpa only [↓reduceIte] using (le_tsum (f := fun x => if f x = f a then P x else 0) a)

/-- The subunit-order power sum of a pushforward is no greater than that of
its true descriptor distribution. This includes all unbounded carried digits. -/
theorem grouped_renyi {D Y : Type*} (P : D → ℝ≥0∞) (f : D → Y) (pn : ∑' a, P a = 1)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    (∑' y, (Physical.epush P f y) ^ (1 - s)) ≤ ∑' a, (P a) ^ (1 - s) := by
  classical
  let Q := Physical.epush P f
  have sn : ∑' y, Q y = 1 := by
    have e := Physical.epush_eval P f (fun _ => 1)
    simpa only [mul_one, pn] using e
  have fac {x : ℝ≥0∞} (ex : x ≤ 1) : x ^ (1 - s) = x * x ^ (-s) := by
    rw [sub_eq_add_neg, ENNReal.rpow_add_of_add_pos (ex.trans_lt ENNReal.one_lt_top).ne _ _ (by
      linarith), ENNReal.rpow_one]
  have Qle (y) : Q y ≤ 1 := (le_tsum (f := Q) y).trans sn.le
  have Ple (a) : P a ≤ 1 := (le_tsum (f := P) a).trans pn.le
  change (∑' y, (Q y) ^ (1 - s)) ≤ _
  simp_rw [fun y => fac (Qle y)]
  rw [show (∑' y, Q y * (Q y) ^ (-s)) = ∑' a, P a * (Q (f a)) ^ (-s)
      from Physical.epush_eval P f (fun y => (Q y) ^ (-s))]
  apply tsum_le_tsum; intro a
  change P a * (Q (f a)) ^ (-s) ≤ (P a) ^ (1 - s)
  rw [fac (Ple _), ENNReal.rpow_neg, ENNReal.rpow_neg]
  have le := ENNReal.rpow_le_rpow (atom_le_image P f a) hs.le
  gcongr

/-- Full law mixed over the possibly unbounded signed terminal data. The
channel sending local phases to a global address may depend on these terminals. -/
def mix {T A Y : Type*} [Fintype A] [DecidableEq Y]
    (w : T → A → ℝ≥0∞) (glue : T → A → Y) (y : Y) :=
  ∑' t, ∑ a, if glue t a = y then w t a else 0

/-- Keep only those descriptors with conditional atom mass >V and their actual
terminal tuple; no assumption that T has finite support. -/
def heavyPart {T A : Type*} (w : T → A → ℝ≥0∞) (m : T → ℝ≥0∞) (V : ℝ≥0∞)
    (t : T) (a : A) := if V * m t < w t a then w t a else 0

/-- A light conditional atom costs at most V on the normalized terminal mixture:
at every terminal only ONE local phase can map to the tested output. -/
theorem mix_bound {T A Y : Type*} [Fintype A] [DecidableEq Y]
    (w : T → A → ℝ≥0∞) (m : T → ℝ≥0∞) (mn : ∑' t, m t = 1)
    (f : T → A → Y) (inj : ∀ t, Function.Injective (f t)) (V : ℝ≥0∞) (y : Y) :
    mix w f y ≤ V + mix (heavyPart w m V) f y := by
  classical
  have row (t : T) : (∑ a, if f t a = y then w t a else 0) ≤
      V * m t + (∑ a, if f t a = y then heavyPart w m V t a else 0) := by
    by_cases h : ∃ a, f t a = y
    · obtain ⟨a, rfl⟩ := h
      have simp' (b : A) : f t b = f t a ↔ b = a := (inj t).eq_iff
      simp only [simp', sum_ite_eq', mem_univ, ↓reduceIte, heavyPart]
      split
      · exact le_add_self
      · rename_i h; simpa using (le_of_not_gt h)
    · have h' (a : A) : f t a ≠ y := fun eq => h ⟨a, eq⟩
      simp [h']
  have z := tsum_le_tsum (f := fun t => ∑ a, if f t a = y then w t a else 0) row
  simpa only [mix, tsum_add, ENNReal.tsum_mul_left, mn, mul_one] using z

/-- Countable Jensen for normalized terminal masses; finite restrictions are
completed by a zero-valued dummy atom before passing to the supremum. -/
theorem countable_jensen {T : Type*} (m z : T → ℝ≥0∞) (mn : ∑' t, m t = 1)
    (r : ℝ) (hr : 1 ≤ r) :
    (∑' t, m t * z t) ^ r ≤ ∑' t, m t * (z t) ^ r := by
  classical
  have rp : 0 < r := by linarith
  rw [tsum_eq_iSup_sum, ENNReal.iSup_rpow_of_pos rp]
  refine iSup_le fun I => ?_
  have sub : (∑ t∈I, m t) ≤ 1 := (sum_le_tsum I).trans mn.le
  let w : Option T → ℝ≥0∞ := fun t => t.elim (1 - ∑ x∈I, m x) m
  let b : Option T → ℝ≥0∞ := fun t => t.elim 0 z
  have n : (∑ t∈I.insertNone, w t) = 1 := by simp [sum_insertNone, w, tsub_add_cancel_of_le sub]
  have j := ENNReal.rpow_arith_mean_le_arith_mean_rpow I.insertNone w b n hr
  simp only [sum_insertNone, w, b, Option.elim, ENNReal.zero_rpow_of_pos rp, mul_zero,
    zero_add] at j
  exact j.trans (sum_le_tsum I)

/-- The other (superunit-order) moment of a charge mixture: at fixed terminals
the injective native reconstruction preserves all phase atoms, hence Jensen
requires only the conditional phase-power sums, not terminal Rényi overhead. -/
theorem injective_mixture_renyi {T A Y : Type*} [Fintype A] [Fintype Y] [DecidableEq Y]
    (m : T → ℝ≥0∞) (cond : T → A → ℝ≥0∞) (mn : ∑' t, m t = 1)
    (f : T → A → Y) (fi : ∀ t, Function.Injective (f t))
    (r : ℝ) (hr : 1 ≤ r) :
    (∑ y, (mix (fun t a => m t * cond t a) f y) ^ r) ≤ ∑' t, m t * (∑ a, (cond t a) ^ r) := by
  classical
  let g (t : T) (y : Y) := ∑ a, if f t a = y then cond t a else 0
  have factor (y : Y) : mix (fun t a => m t * cond t a) f y = ∑' t, m t * g t y := by
    unfold mix; apply tsum_congr; intro t
    simp only [g, mul_sum, mul_ite, mul_zero]
  have pwr (t : T) (y : Y) : (g t y) ^ r = ∑ a, if f t a = y then (cond t a) ^ r else 0 := by
    by_cases im : ∃ a, f t a = y
    · obtain ⟨a, rfl⟩ := im; simp [g, (fi t).eq_iff]
    · have ne (a : A) : f t a ≠ y := fun h => im ⟨a, h⟩
      simp [g, ne, ENNReal.zero_rpow_of_pos (lt_of_lt_of_le zero_lt_one hr)]
  have upper (y : Y) := countable_jensen m (fun t => g t y) mn r hr
  simp_rw [factor]
  refine (sum_le_sum (fun y _ => upper y)).trans_eq ?_
  rw [←tsum_fintype (L := .unconditional Y), tsum_comm]
  apply tsum_congr; intro t
  rw [tsum_fintype, ←mul_sum]
  congr 1
  simp_rw [pwr]; rw [sum_comm]; simp

/-- Reassembly on n disjoint raw blocks with normalized terminal and conditional
phase laws. The terminal law is countably supported, phase alphabet finite. -/
def blockLaw {T A Y : Type*} [Fintype A] [DecidableEq Y] (n : ℕ)
    (m : T → ℝ≥0∞) (c : T → A → ℝ≥0∞) (f : (Fin n → T) → (Fin n → A) → Y) : Y → ℝ≥0∞ :=
  mix (fun t a => (∏ i, m (t i)) * (∏ i, c (t i) (a i))) f

/-- A mixture over terminal tuples is the deterministic pushforward of their
joint law with the local phases. -/
theorem mix_eq_epush {T A Y : Type*} [Fintype A] [DecidableEq Y] (w : T → A → ℝ≥0∞)
    (f : T → A → Y) : mix w f = Physical.epush (fun p : T×A => w p.1 p.2) (fun p => f p.1 p.2) := by
  classical
  funext y; unfold mix Physical.epush
  rw [tsum_prod']; simp only [tsum_fintype]

/-- The first power-sum bound in manuscript §4, with the actual product of joint
phase/terminal masses, normalized on the full (possibly infinite) terminal alphabet. -/
theorem block_renyi_low {T A Y : Type*} [Fintype A] [DecidableEq Y] (n : ℕ)
    (m : T → ℝ≥0∞) (c : T → A → ℝ≥0∞) (mn : ∑' t, m t = 1) (cn : ∀ t, ∑ a, c t a = 1)
    (f : (Fin n → T) → (Fin n → A) → Y) {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    (∑' y, (blockLaw n m c f y) ^ (1 - s)) ≤ (∑' t, ∑ a, (m t * c t a) ^ (1 - s)) ^ n := by
  let P (x : (Fin n → T)×(Fin n → A)) := (∏ i, m (x.1 i)) * (∏ i, c (x.1 i) (x.2 i))
  have fac (v : T → A → ℝ≥0∞) : (∑' t : Fin n → T, ∑ a : Fin n → A, ∏ i, v (t i) (a i)) =
      (∑' z, ∑ a, v z a) ^ n := by
    simp_rw [←Fintype.prod_sum]
    simpa using raw_grid_factor n (fun _ z => ∑ a, v z a)
  have dec (x : (Fin n → T)×(Fin n → A)) : P x = ∏ i, m (x.1 i) * c (x.1 i) (x.2 i) := by
    simp [P, prod_mul_distrib]
  have pn : ∑' x, P x = 1 := by
    simp_rw [dec]; rw [tsum_prod']; simp only [tsum_fintype]
    rw [fac (fun t a => m t * c t a)]; simp_rw [←mul_sum, cn, mul_one, mn, one_pow]
  unfold blockLaw; rw [mix_eq_epush]
  apply (grouped_renyi P _ pn hs hs').trans_eq
  simp_rw [dec, ←ENNReal.prod_rpow_of_nonneg (show 0 ≤ 1 - s by linarith)]
  rw [tsum_prod']; simp only [tsum_fintype]
  exact fac (fun t a => (m t * c t a) ^ (1 - s))

/-- The second §4 power-sum bound: injectivity at fixed terminals excludes an
exponential cost for carrying unknown boundary values through the global map. -/
theorem block_renyi_high {T A Y : Type*} [Fintype A] [Fintype Y] [DecidableEq Y] (n : ℕ)
    (m : T → ℝ≥0∞) (c : T → A → ℝ≥0∞) (mn : ∑' t, m t = 1)
    (f : (Fin n → T) → (Fin n → A) → Y) (fi : ∀ t, Function.Injective (f t)) {s : ℝ} (hs : 0 ≤ s) :
    (∑ y, (blockLaw n m c f y) ^ (1 + s)) ≤ (∑' t, m t * (∑ a, (c t a) ^ (1 + s))) ^ n := by
  have nrm : (∑' t : Fin n → T, ∏ i, m (t i)) = 1 := by rw [raw_grid_factor]; simp [mn]
  have h := injective_mixture_renyi (T := Fin n → T) (A := Fin n → A) (Y := Y)
      (fun t => ∏ i, m (t i)) (fun t a => ∏ i, c (t i) (a i))
      nrm f fi (1 + s) (by linarith)
  refine h.trans_eq ?_
  have one (t : Fin n → T) : (∑ a : Fin n → A, (∏ i, c (t i) (a i)) ^ (1 + s)) =
      ∏ i, ∑ a, (c (t i) a) ^ (1 + s) := by
    simp_rw [←ENNReal.prod_rpow_of_nonneg (show 0 ≤ 1 + s by linarith)]
    exact (Fintype.prod_sum (fun (i : Fin n) (a : A) => (c (t i) a) ^ (1 + s))).symm
  simp_rw [one, ←prod_mul_distrib]
  simpa using raw_grid_factor n (fun _ t => m t * (∑ a, (c t a) ^ (1 + s)))

end
end C200.Coding
