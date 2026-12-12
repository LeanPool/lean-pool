/-
Copyright (c) 2026 Kuber Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kuber Mehta
-/
module

-- Modified for Lean Pool.

public import LeanPool.ExactVolumeBinPacking.ExactPacking
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Normalized Packing
-/

@[expose] public section

namespace NormalizedPacking

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The output packing formulation uses labeled items, including repeated sizes. -/
def Fits (s : V → ℝ) (n : ℕ) (f : V → Fin n) : Prop :=
  ∀ b, ∑ x ∈ univ.filter (fun x => f x = b), s x ≤ 1

/-- A configuration cover supported on exactly full three-item configurations. -/
def FullTripleCover (s : V → ℝ) (w : Finset V → ℝ) : Prop :=
  (∀ T, 0 ≤ w T) ∧
  (∀ T, 0 < w T → T.card = 3 ∧ ∑ x ∈ T, s x = 1) ∧
  ∀ x, ∑ T ∈ univ.filter (fun T => x ∈ T), w T = 1

omit [DecidableEq V] in
/-- Every packing into at most m + c bins uses at least m−2c three-item bins. -/
theorem extract_triples {m c : ℕ} {s : V → ℝ}
    (hcard : Fintype.card V = 3 * m) (hsmall : ∀ x, 1 / 4 < s x)
    (f : V → Fin (m + c)) (hf : Fits s (m + c) f) :
    ∃ P : Finset (Finset V),
      (∀ T ∈ P, T.card = 3) ∧
      (P : Set (Finset V)).PairwiseDisjoint id ∧
      (∀ T ∈ P, ∑ x ∈ T, s x ≤ 1) ∧ m ≤ P.card + 2 * c := by
  classical
  let fib (b : Fin (m + c)) := univ.filter (fun x => f x = b)
  have fits (b : Fin (m + c)) : ∑ x ∈ fib b, s x ≤ 1 := hf b
  have hcap (b : Fin (m + c)) : (fib b).card ≤ 3 := by
    by_contra! hn
    have nonempty : (fib b).Nonempty := card_pos.mp (by omega)
    have hsum := sum_lt_sum_of_nonempty nonempty (fun x (_ : x ∈ fib b) => hsmall x)
    have hlt : ((fib b).card : ℝ) * (1 / 4) < ∑ x ∈ fib b, s x := by
      simpa [nsmul_eq_mul] using hsum
    have hcount : (4 : ℝ) ≤ (fib b).card := by exact_mod_cast hn
    linarith [fits b]
  have hdis (b d : Fin (m + c)) (h : b ≠ d) : Disjoint (fib b) (fib d) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact h ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
  let used := univ.filter (fun b : Fin (m + c) => (fib b).card = 3)
  let P := used.image fib
  have hinj : Set.InjOn fib (used : Set (Fin (m + c))) := by
    intro b hb d _ he
    by_contra hn
    have hcd : (fib b).card = 3 := (mem_filter.mp hb).2
    have hempty : fib b = ∅ := disjoint_self.mp (he ▸ hdis b d hn)
    simp [hempty] at hcd
  have hcP : P.card = used.card := card_image_of_injOn hinj
  have count : (∑ b : Fin (m + c), (fib b).card) = 3 * m := by
    rw [← hcard]
    exact (card_eq_sum_card_fiberwise (f := f) (fun x _ => mem_univ (f x))).symm
  have bound (b : Fin (m + c)) :
      (fib b).card ≤ 2 + if (fib b).card = 3 then 1 else 0 := by
    by_cases h : (fib b).card = 3
    · simp [h]
    · simp [h]
      have := hcap b
      omega
  have hcount : 3 * m ≤ 2*(m + c) + used.card := by
    rw [← count]
    calc
      _ ≤ ∑ b : Fin (m + c), (2 + if (fib b).card = 3 then 1 else 0) :=
        sum_le_sum fun b _ => bound b
      _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp [used, Nat.mul_comm]
  refine ⟨P, ?_, ?_, ?_, by omega⟩
  · intro T hT
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hT
    exact (mem_filter.mp hb).2
  · intro T hT U hU hne
    obtain ⟨b, _, rfl⟩ := mem_image.mp hT
    obtain ⟨d, _, rfl⟩ := mem_image.mp hU
    exact hdis b d (fun h => hne (congrArg fib h))
  · intro T hT
    obtain ⟨b, _, rfl⟩ := mem_image.mp hT
    exact fits b

omit [DecidableEq V] in
/-- Scale finitely many centered scores by a common positive factor and add 1 / 3. -/
theorem normalize {m : ℕ} (a : V → ℝ) (hcard : Fintype.card V = 3 * m)
    (htot : ∑ x, a x = 0) :
    ∃ s : V → ℝ, (∀ x, 1 / 4 < s x ∧ s x < 1 / 2) ∧
      (∑ x, s x) = m ∧
      ∀ T : Finset V, T.card = 3 →
        ((∑ x ∈ T, s x) = 1 ↔ (∑ x ∈ T, a x) = 0) ∧
        ((∑ x ∈ T, s x) ≤ 1 ↔ (∑ x ∈ T, a x) ≤ 0) := by
  let S : ℝ := (∑ x, |a x|) + 1
  have hS : 0 < S := by
    dsimp [S]
    linarith [sum_nonneg (s := (univ : Finset V)) fun x _ => abs_nonneg (a x)]
  let δ : ℝ := 1 / (12 * S)
  have hδ : 0 < δ := by positivity
  have hmul : δ * S = 1 / 12 := by
    dsimp [δ]
    field_simp
  let s (x : V) := (1:ℝ)/3 + δ * a x
  have hSlt (x : V) : |a x| < S := by
    have hh : |a x| ≤ ∑ y : V, |a y| :=
      single_le_sum (f := fun y => |a y|) (fun y _ => abs_nonneg _) (mem_univ x)
    dsimp [S]
    linarith
  have small (x : V) : (1:ℝ)/4 < s x ∧ s x < 1 / 2 := by
    have hh : |δ * a x| < 1 / 12 := by
      rw [abs_mul, abs_of_pos hδ, ← hmul]
      exact mul_lt_mul_of_pos_left (hSlt x) hδ
    obtain ⟨lo, hi⟩ := abs_lt.mp hh
    dsimp [s]
    constructor <;> linarith
  refine ⟨s, small, ?_, ?_⟩
  · simp only [s, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, htot,
      hcard, Nat.cast_mul, Nat.cast_ofNat, mul_zero, add_zero]
    ring
  · intro T hT
    have he : ∑ x ∈ T, s x = 1 + δ * (∑ x ∈ T, a x) := by
      simp [s, sum_add_distrib, nsmul_eq_mul, hT, ← mul_sum]
    rw [he]
    constructor
    · constructor
      · intro h
        have hz : δ * (∑ x ∈ T, a x) = 0 := by linarith
        exact (mul_eq_zero.mp hz).resolve_left hδ.ne'
      · intro h
        simp [h]
    · constructor
      · intro h
        by_contra! hp
        linarith [mul_pos hδ hp]
      · intro h
        linarith [mul_nonpos_of_nonneg_of_nonpos hδ.le h]

/-- The displayed cover has objective m and the volume bound proves optimality among
all configuration covers with incidence at least one. -/
theorem configuration_value {s : V → ℝ} {m : ℕ}
    (hpos : ∀ x, 0 ≤ s x) (hvol : ∑ x, s x = m)
    {w : Finset V → ℝ} (hw : FullTripleCover s w) :
    (∑ T, w T) = m ∧
      ∀ (v : Finset V → ℝ), (∀ T, 0 ≤ v T) →
        (∀ T, 0 < v T → ∑ x ∈ T, s x ≤ 1) →
        (∀ x, 1 ≤ ∑ T ∈ univ.filter (fun T => x ∈ T), v T) →
        (m : ℝ) ≤ ∑ T, v T := by
  classical
  have reindex (v : Finset V → ℝ) :
      (∑ T, v T * ∑ x ∈ T, s x) =
        ∑ x, s x * ∑ T ∈ univ.filter (fun T => x ∈ T), v T := by
    simp only [mul_sum, sum_filter]
    rw [show
      (∑ T : Finset V, ∑ x ∈ T, v T * s x) =
        ∑ T : Finset V, ∑ x : V, if x ∈ T then v T * s x else 0 by
        apply sum_congr rfl
        intro T _
        rw [← sum_filter]
        simp]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro T _
    by_cases h : x ∈ T <;> simp [h, mul_comm]
  refine ⟨?_, ?_⟩
  · calc
      (∑ T, w T) = ∑ T, w T * ∑ x ∈ T, s x := by
        apply sum_congr rfl
        intro T _
        by_cases h : 0 < w T
        · rw [(hw.2.1 T h).2, mul_one]
        · have hz : w T = 0 := le_antisymm (le_of_not_gt h) (hw.1 T)
          simp [hz]
      _ = ∑ x, s x * ∑ T ∈ univ.filter (fun T => x ∈ T), w T := reindex w
      _ = m := by simp [hw.2.2, hvol]
  · intro v hv hfit hcov
    calc
      (m : ℝ) = ∑ x, s x := hvol.symm
      _ ≤ ∑ x, s x * ∑ T ∈ univ.filter (fun T => x ∈ T), v T := by
        apply sum_le_sum
        intro x _
        simpa using mul_le_mul_of_nonneg_left (hcov x) (hpos x)
      _ = ∑ T, v T * ∑ x ∈ T, s x := (reindex v).symm
      _ ≤ ∑ T, v T := by
        apply sum_le_sum
        intro T _
        by_cases h : 0 < v T
        · simpa using mul_le_mul_of_nonneg_left (hfit T h) (hv T)
        · have hz : v T = 0 := le_antisymm (le_of_not_gt h) (hv T)
          simp [hz]

/-- A centered assignment with triple deficit larger than 2c gives an exact-volume,
LP-tight bin-packing instance with no integral packing into m + c bins. -/
theorem of_assignment (c : ℕ) (X : ExactPacking.Assignment)
    (htot : ∑ x, X.a x = 0) (hf : X.Fractional)
    (hgap : ∀ P, X.Matching P → P.card + 2 * c < X.m) :
    ∃ (s : X.V → ℝ) (w : Finset X.V → ℝ),
      (∀ x, 1 / 4 < s x ∧ s x < 1 / 2) ∧ (∑ x, s x) = X.m ∧
      FullTripleCover s w ∧ (∑ T, w T) = X.m ∧
      (∀ v : Finset X.V → ℝ, (∀ T, 0 ≤ v T) →
        (∀ T, 0 < v T → ∑ x ∈ T, s x ≤ 1) →
        (∀ x, 1 ≤ ∑ T ∈ univ.filter (fun T => x ∈ T), v T) →
        (X.m : ℝ) ≤ ∑ T, v T) ∧
      ¬ ∃ f : X.V → Fin (X.m + c), Fits s (X.m + c) f := by
  obtain ⟨s, hsmall, hs, hscale⟩ := normalize X.a X.card_eq htot
  obtain ⟨w, hnon, hsupport, hinc⟩ := hf
  have hc : FullTripleCover s w := by
    refine ⟨hnon, ?_, hinc⟩
    intro T hp
    obtain ⟨hcard, hzero⟩ := hsupport T hp
    exact ⟨hcard, ((hscale T hcard).1).mpr hzero⟩
  have hpos (x : X.V) : 0 ≤ s x := by linarith [(hsmall x).1]
  obtain ⟨hmass, hopt⟩ := configuration_value hpos hs hc
  refine ⟨s, w, hsmall, hs, hc, hmass, hopt, ?_⟩
  rintro ⟨f, hfit⟩
  obtain ⟨P, hP, hdis, hsP, hcount⟩ :=
    extract_triples X.card_eq (fun x => (hsmall x).1) f hfit
  have hm : X.Matching P := ⟨hP, hdis, fun T hT =>
    ((hscale T (hP T hT)).2).mp (hsP T hT)⟩
  exact (not_lt_of_ge hcount) (hgap P hm)

/-- For each prescribed additive gap c, there is an exact-volume configuration-LP
instance with sizes strictly between 1 / 4 and 1 / 2 whose integral packing needs more
than m + c bins. The configuration-LP value is m, witnessed using full triples only. -/
theorem unbounded_normalized_gap (c : ℕ) :
    ∃ (Y : ExactPacking.Assignment) (w : Finset Y.V → ℝ),
      (∀ x, 1 / 4 < Y.a x ∧ Y.a x < 1 / 2) ∧ (∑ x, Y.a x) = Y.m ∧
      FullTripleCover Y.a w ∧ (∑ T, w T) = Y.m ∧
      (∀ v : Finset Y.V → ℝ, (∀ T, 0 ≤ v T) →
        (∀ T, 0 < v T → ∑ x ∈ T, Y.a x ≤ 1) →
        (∀ x, 1 ≤ ∑ T ∈ univ.filter (fun T => x ∈ T), v T) →
        (Y.m : ℝ) ≤ ∑ T, v T) ∧
      ¬ ∃ f : Y.V → Fin (Y.m + c), Fits Y.a (Y.m + c) f := by
  obtain ⟨X, htot, hfrac, hgap⟩ := ExactPacking.unbounded_deficit (2 * c)
  obtain ⟨s, w, hs, hvol, hc, hmass, hopt, hno⟩ := of_assignment c X htot hfrac hgap
  exact ⟨{ X with a := s }, w, hs, hvol, hc, hmass, hopt, hno⟩

end NormalizedPacking
