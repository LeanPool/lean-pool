/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Levels.Criterion
public import LeanPool.OrdinaryChowla.Levels.Marks
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! # The two elementary norm bounds of §A.17

If the support ratio is at most D, its harmonic mass on multiples of d
is at most D/d by counting the quotients up to D times the minimum.
With D = 64 and the second reciprocal mass at least two this already
gives the constant ten at level zero. At the initial level D = 16
gives the required norm bound four.
-/

@[expose] public section
noncomputable section

/-! ## The exact harmonic recurrence for ordered prime products

Harmonic sums are over the naturals. Division by zero contributes zero,
so the effective domain is precisely the positive integers.
-/

section

open Function

namespace Chowla.Levels

/-- Real part of the harmonic pairing against a real sequence. -/
def pairing (f : ℕ → ℝ) (a : ℕ → ℂ) : ℝ :=
  ∑' n : ℕ, f n * (a n).re / (n : ℝ)

namespace Band

/-- Signed average of the multiplicative restrictions, with reciprocal weights. -/
def U (P : Finset ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ P, (-weight P p) • a (p * n)

theorem U_eq (P : Finset ℕ) (a : ℕ → ℂ) (n : ℕ) :
    U P a n = -(∑ p ∈ P, weight P p • a (p * n)) := by
  simp [U, Finset.sum_neg_distrib]

theorem finite_U {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    {a : ℕ → ℂ} (ha : HasFiniteSupport a) : HasFiniteSupport (U P a) := by
  refine Set.Finite.subset
    (P.finite_toSet.biUnion (fun p h => ha.fun_comp_of_injective
      (show Injective (fun n : ℕ => p * n) from fun _ _ e => Nat.mul_left_cancel (hp p h).pos e)))
    ?_
  intro n hn
  by_contra h
  apply hn
  refine Finset.sum_eq_zero fun p hmem => ?_
  have hz : a (p * n) = 0 := by
    by_contra hne
    exact h (Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hmem, hne⟩⟩)
  rw [hz, smul_zero]

/-- Substitution at one prime, including its exact harmonic multiplier.
No summability hypothesis is needed for this reindexing. -/
theorem single_prime (P : Finset ℕ) {p : ℕ} (hp : 0 < p) (f : ℕ → ℝ) (a : ℕ → ℂ) :
    (∑' n : ℕ, (if p ∣ n then -(mass P)⁻¹ * f (n / p) else 0) * (a n).re / (n : ℝ)) =
      ∑' n : ℕ, f n * ((-weight P p) • a (p * n)).re / (n : ℝ) := by
  have hinj : Injective (fun m : ℕ => p * m) := fun _ _ e => Nat.mul_left_cancel hp e
  let g (n : ℕ) := (if p ∣ n then -(mass P)⁻¹ * f (n / p) else 0) * (a n).re / (n : ℝ)
  have hs : support g ⊆ Set.range (fun m : ℕ => p * m) := by
    intro n hn
    by_cases hd : p ∣ n
    · obtain ⟨m, rfl⟩ := hd
      exact ⟨m, rfl⟩
    · exact (hn (by simp [g, hd])).elim
  rw [← hinj.tsum_eq hs]
  refine tsum_congr fun n => ?_
  simp only [g, dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left n hp, Nat.cast_mul,
    Complex.smul_re, smul_eq_mul, weight, div_eq_mul_inv, mul_inv_rev]
  ring

theorem summable_pairing (f : ℕ → ℝ) {a : ℕ → ℂ} (ha : HasFiniteSupport a) :
    Summable fun n : ℕ => f n * (a n).re / (n : ℝ) := by
  apply summable_of_hasFiniteSupport
  refine Set.Finite.subset ha fun n hn => ?_
  intro hz
  exact hn (by simp [hz])

/-- Removing one coordinate gives the exact recurrence at every order
with any supplementary weight invariant under the selected primes. -/
theorem recurrence_invariant {P : Finset ℕ} {W : ℕ → ℝ} (hp : ∀ p ∈ P, Nat.Prime p)
    (hw : ∀ p ∈ P, ∀ n, W (p * n) = W n)
    (j : ℕ) {a : ℕ → ℂ} (ha : HasFiniteSupport a) :
    pairing (F P W (j + 1)) a = pairing (F P W j) (U P a) := by
  have hr (p : ℕ) (hmem : p ∈ P) :
      Summable fun n : ℕ => F P W j n * ((-weight P p) • a (p * n)).re / (n : ℝ) := by
    have hinj : Injective (fun n : ℕ => p * n) := fun _ _ e => Nat.mul_left_cancel (hp p hmem).pos e
    have hfin : HasFiniteSupport fun n : ℕ => (-weight P p) • a (p * n) :=
      HasFiniteSupport.smul_right (fun _ => -weight P p) (ha.fun_comp_of_injective hinj)
    exact summable_pairing _ hfin
  let f (p n : ℕ) := if p ∣ n then -(mass P)⁻¹ * F P W j (n / p) else 0
  have hl (p : ℕ) (_ : p ∈ P) :
      Summable fun n : ℕ => f p n * (a n).re / (n : ℝ) := summable_pairing _ ha
  calc
    _ = ∑' n : ℕ, ∑ p ∈ P, f p n * (a n).re / (n : ℝ) := by
      refine tsum_congr fun n => ?_
      simp only [F_succ hp hw, f, Finset.sum_mul, Finset.sum_div]
    _ = ∑ p ∈ P, ∑' n : ℕ, f p n * (a n).re / (n : ℝ) :=
      Summable.tsum_finsetSum hl
    _ = ∑ p ∈ P, ∑' n : ℕ, F P W j n * ((-weight P p) • a (p * n)).re / (n : ℝ) :=
      Finset.sum_congr rfl fun p hmem => single_prime P (hp p hmem).pos _ _
    _ = ∑' n : ℕ, ∑ p ∈ P, F P W j n * ((-weight P p) • a (p * n)).re / (n : ℝ) :=
      (Summable.tsum_finsetSum hr).symm
    _ = _ := by
      refine tsum_congr fun n => ?_
      simp only [U, Complex.re_sum, Finset.mul_sum, Finset.sum_div]

/-- The exact identity (E:rec) for the two disjoint prime bands of §A.17. -/
theorem recurrence {P Q : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (hq : ∀ q ∈ Q, Nat.Prime q) (hd : Disjoint P Q)
    (j : ℕ) {a : ℕ → ℂ} (ha : HasFiniteSupport a) :
    pairing (F P (mark Q) (j + 1)) a = pairing (F P (mark Q) j) (U P a) :=
  recurrence_invariant hp (fun _ hmem => mark_mul hp hq hd hmem) j ha

end Band
end Chowla.Levels

end

/-! ## The finite walk on actual harmonic sequences

The abstract size and pairings are instantiated on complex sequences.
It remains to supply only geometric closure of the wave class and the
local analytic estimates. The exact recurrence is automatic.
-/

section

open Function

namespace Chowla.Levels.Harmonic

/-- Real part of the complex pairing at one integer. -/
def term (a b : ℕ → ℂ) (n : ℕ) : ℝ :=
  ((a n).re * (b n).re + (a n).im * (b n).im) / (n : ℝ)

/-- Real part of the harmonic inner product. -/
def cross (a b : ℕ → ℂ) : ℝ := ∑' n, term a b n

/-- Harmonic size of a complex sequence. -/
def size (a : ℕ → ℂ) : ℝ := Real.sqrt (cross a a)

theorem size_nonneg (a : ℕ → ℂ) : 0 ≤ size a := Real.sqrt_nonneg _

theorem term_nonneg (a : ℕ → ℂ) (n : ℕ) : 0 ≤ term a a n := by
  unfold term
  exact div_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (Nat.cast_nonneg _)

theorem size_sq (a : ℕ → ℂ) : size a ^ 2 = cross a a :=
  Real.sq_sqrt (tsum_nonneg (term_nonneg a))

theorem size_scale (a : ℕ → ℂ) {t : ℝ} (ht : 0 ≤ t) : size (t • a) = t * size a := by
  have h : cross (t • a) (t • a) = t ^ 2 * cross a a := by
    rw [cross, cross, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [term, Pi.smul_apply, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  rw [size, h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht]
  rfl

theorem summable_term {a : ℕ → ℂ} (ha : HasFiniteSupport a) (b : ℕ → ℂ) :
    Summable (term a b) := by
  apply summable_of_hasFiniteSupport
  refine Set.Finite.subset ha fun n hn => ?_
  intro hz
  exact hn (by simp [term, hz])

theorem size_sub {a b : ℕ → ℂ} (ha : HasFiniteSupport a) (hb : HasFiniteSupport b) (t : ℝ) :
    size (a - t • b) ^ 2 = size a ^ 2 - 2 * t * cross a b + t ^ 2 * size b ^ 2 := by
  have h₁ := summable_term ha a
  have h₂ := (summable_term ha b).mul_left (2 * t)
  have h₃ := (summable_term hb b).mul_left (t ^ 2)
  simp only [size_sq, cross]
  rw [← tsum_mul_left, ← tsum_mul_left, ← h₁.tsum_sub h₂, ← (h₁.sub h₂).tsum_add h₃]
  refine tsum_congr fun n => ?_
  simp only [term, Pi.sub_apply, Pi.smul_apply, Complex.sub_re, Complex.sub_im, Complex.smul_re,
    Complex.smul_im, smul_eq_mul]
  ring

theorem pairing_scale (f : ℕ → ℝ) (a : ℕ → ℂ) (t : ℝ) :
    pairing f (t • a) = t * pairing f a := by
  rw [pairing, pairing, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [Pi.smul_apply, Complex.smul_re, smul_eq_mul]
  ring

theorem pairing_sub (f : ℕ → ℝ) {a b : ℕ → ℂ}
    (ha : HasFiniteSupport a) (hb : HasFiniteSupport b) (t : ℝ) :
    pairing f (a - t • b) = pairing f a - t * pairing f b := by
  have h₁ := Band.summable_pairing f ha
  have h₂ := (Band.summable_pairing f hb).mul_left t
  unfold pairing
  rw [← tsum_mul_left, ← h₁.tsum_sub h₂]
  refine tsum_congr fun n => ?_
  simp only [Pi.sub_apply, Pi.smul_apply, Complex.sub_re, Complex.smul_re, smul_eq_mul]
  ring

/-- An admissibility predicate on complex sequences indexed by level,
support radius, and cost. -/
abbrev Tests := ℕ → ℝ → ℝ → (ℕ → ℂ) → Prop

/-- Algebraic stability of the test class itself. -/
structure Closed (D : Tests) (P : Finset ℕ) (ξ : ℝ) : Prop where
  finite {j : ℕ} {r k : ℝ} {a : ℕ → ℂ} : D j r k a → HasFiniteSupport a
  weaken {j : ℕ} {r r' k k' : ℝ} {a : ℕ → ℂ} : D j r k a → r ≤ r' → k ≤ k' → D j r' k' a
  scale {j : ℕ} {r k t : ℝ} {a : ℕ → ℂ} :
    D j r k a → 0 ≤ t → D j r (t * k) (t • a)
  sub {j : ℕ} {r k l : ℝ} {a b : ℕ → ℂ} :
    D j r k a → D j r l b → D j r (k + l) (a - b)
  lower {j : ℕ} {r k : ℝ} {a : ℕ → ℂ} :
    D (j + 1) r k a → D j (r + ξ) (3 * k) (Band.U P a)

/-- Harmonic model with first prime band P and second prime band Q. -/
def model (D : Tests) (P Q : Finset ℕ) : System (ℕ → ℂ) where
  test := D
  U := Band.U P
  size := size
  cross := cross
  pair j := pairing (Band.F P (Band.mark Q) j)

/-- Closure and the disjoint prime sets imply the abstract structural rules. -/
theorem Closed.rules {D : Tests} {P Q : Finset ℕ} {ξ : ℝ} (H : Closed D P ξ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q) (hd : Disjoint P Q) :
    (model D P Q).Rules ξ where
  nonneg := size_nonneg
  weaken := H.weaken
  scale := H.scale
  sub := H.sub
  size_scale _ ht := size_scale _ ht
  size_sub t ha hb := size_sub (H.finite ha) (H.finite hb) t
  pair_scale t _ := pairing_scale _ _ t
  pair_sub t ha hb := pairing_sub _ (H.finite ha) (H.finite hb) t
  lower := H.lower
  recurrence ha := Band.recurrence hp hq hd _ (H.finite ha)

end Chowla.Levels.Harmonic

end

open Function

namespace Chowla.Levels
open Band

/-- A finite set of positive integers of multiplicative diameter at most D. -/
structure Window (S : Finset ℕ) (D : ℕ) : Prop where
  positive : ∀ n ∈ S, 0 < n
  ratio : ∀ n ∈ S, ∀ m ∈ S, n ≤ D * m

namespace Window
variable {S : Finset ℕ} {D : ℕ} (h : Window S D)
include h

/-- A harmonic estimate with any positive modulus. -/
theorem multiples {d : ℕ} (hd : 0 < d) :
    ∑ n ∈ S, (if d ∣ n then (1 : ℝ) else 0) / (n : ℝ) ≤ (D : ℝ) / (d : ℝ) := by
  let T := S.filter (fun n => d ∣ n)
  have heq : (∑ n ∈ S, (if d ∣ n then (1 : ℝ) else 0) / (n : ℝ)) =
      ∑ n ∈ T, 1 / (n : ℝ) := by simp [T, Finset.sum_filter, ite_div]
  rw [heq]
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [show T = ∅ by simp [T, hS], Finset.sum_empty]
    positivity
  let m := S.min' hS
  have hm : m ∈ S := S.min'_mem _
  have hmpos := h.positive m hm
  have hcard : T.card ≤ D * m / d := by
    have hsub : Set.MapsTo (fun n : ℕ => n / d) (T : Set ℕ)
        (Finset.Icc 1 (D * m / d)) := by
      intro n hn
      obtain ⟨hn', hdn⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (h.positive n hn') hdn) hd,
        Nat.div_le_div_right (h.ratio n hn' m hm)⟩
    have hinj : Set.InjOn (fun n : ℕ => n / d) (T : Set ℕ) := by
      intro n hn n' hn' he
      have hh := congrArg (fun m : ℕ => d * m) he
      change d * (n / d) = d * (n' / d) at hh
      rwa [Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2,
        Nat.mul_div_cancel' (Finset.mem_filter.mp hn').2] at hh
    simpa using Finset.card_le_card_of_injOn (fun n : ℕ => n / d) hsub hinj
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hmpos
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  calc
    _ ≤ ∑ _n ∈ T, 1 / (m : ℝ) := by
      refine Finset.sum_le_sum fun n hn => one_div_le_one_div_of_le hm' ?_
      exact_mod_cast S.min'_le n (Finset.mem_filter.mp hn).1
    _ = (T.card : ℝ) / (m : ℝ) := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      rw [div_le_div_iff₀ hm' hd']
      exact_mod_cast (Nat.le_div_iff_mul_le hd).mp hcard

theorem harmonic : ∑ n ∈ S, 1 / (n : ℝ) ≤ (D : ℝ) := by
  simpa using h.multiples (d := 1) Nat.one_pos

private theorem pair_marks {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) :
    (∑ n ∈ S, (if p ∣ n then (1 : ℝ) else 0) * (if q ∣ n then (1 : ℝ) else 0) / (n : ℝ)) ≤
      (D : ℝ) * (1 / (p : ℝ)) * (1 / (q : ℝ)) +
        (if p = q then (D : ℝ) * (1 / (p : ℝ)) else 0) := by
  by_cases hne : p = q
  · subst q
    have hpos : 0 ≤ (D : ℝ) * (1 / (p : ℝ)) * (1 / (p : ℝ)) := by positivity
    calc
      _ = ∑ n ∈ S, (if p ∣ n then (1 : ℝ) else 0) / (n : ℝ) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        split <;> simp
      _ ≤ (D : ℝ) / (p : ℝ) := h.multiples hp.pos
      _ ≤ _ := by
        simp only [ite_true, mul_one_div] at hpos ⊢
        exact le_add_of_nonneg_left hpos
  · have hc := (Nat.coprime_primes hp hq).2 hne
    calc
      _ = ∑ n ∈ S, (if p * q ∣ n then (1 : ℝ) else 0) / (n : ℝ) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        have hiff : p * q ∣ n ↔ p ∣ n ∧ q ∣ n :=
          ⟨fun hh => ⟨(dvd_mul_right _ _).trans hh, (dvd_mul_left _ _).trans hh⟩,
            fun hh => hc.mul_dvd_of_dvd_of_dvd hh.1 hh.2⟩
        by_cases hp' : p ∣ n <;> by_cases hq' : q ∣ n <;> simp [hiff, hp', hq']
      _ ≤ (D : ℝ) / ((p * q : ℕ) : ℝ) := h.multiples (Nat.mul_pos hp.pos hq.pos)
      _ = _ := by
        simp only [Nat.cast_mul, div_mul_eq_div_div, ite_eq_right hne, add_zero, mul_one_div]

/-- Both prime-square coincidences and distinct-prime terms are included. -/
theorem second_moment {Q : Finset ℕ} (hq : ∀ q ∈ Q, Nat.Prime q) :
    ∑ n ∈ S, mark Q n ^ 2 / (n : ℝ) ≤
      (mass Q)⁻¹ ^ 2 * ((D : ℝ) * mass Q * mass Q + (D : ℝ) * mass Q) := by
  let f (p n : ℕ) := if p ∣ n then (1 : ℝ) else 0
  have hexp (n : ℕ) : mark Q n ^ 2 / (n : ℝ) =
      (mass Q)⁻¹ ^ 2 * (∑ p ∈ Q, ∑ q ∈ Q, f p n * f q n / (n : ℝ)) := by
    unfold mark f
    rw [mul_pow, sq (∑ p ∈ Q, _), Finset.sum_mul_sum, mul_div_assoc]
    simp only [Finset.sum_div]
  simp_rw [hexp]
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  calc
    _ = ∑ p ∈ Q, ∑ q ∈ Q, ∑ n ∈ S, f p n * f q n / (n : ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
    _ ≤ ∑ p ∈ Q, ∑ q ∈ Q, ((D : ℝ) * (1 / (p : ℝ)) * (1 / (q : ℝ)) +
          (if p = q then (D : ℝ) * (1 / (p : ℝ)) else 0)) := by
      exact Finset.sum_le_sum fun p hp =>
        Finset.sum_le_sum fun q hq' => h.pair_marks (hq p hp) (hq q hq')
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      congr 1
      · unfold mass
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum, Finset.sum_mul]
      · unfold mass
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p hp => by simp [hp]

theorem mark_sq_le {Q : Finset ℕ} (hq : ∀ q ∈ Q, Nat.Prime q) (hm : 2 ≤ mass Q) :
    ∑ n ∈ S, mark Q n ^ 2 / (n : ℝ) ≤ (D : ℝ) * (3 / 2) := by
  have hpos : 0 < mass Q := by linarith
  refine le_trans (h.second_moment hq) ?_
  rw [inv_pow, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hm
    (show 0 ≤ (D : ℝ) * mass Q by positivity)]

end Window

namespace Harmonic

/-- A positive finite window can be used for all sums involving this test. -/
def Supported (a : ℕ → ℂ) (D : ℕ) : Prop :=
  ∃ S : Finset ℕ, Window S D ∧ ∀ n, n ∉ S → a n = 0

theorem finite_of_supported {a : ℕ → ℂ} {D : ℕ} (ha : Supported a D) :
    HasFiniteSupport a := by
  obtain ⟨S, _, hs⟩ := ha
  exact Set.Finite.subset S.finite_toSet fun n hn => by_contra fun hu => hn (hs n hu)

theorem size_eq_sum {a : ℕ → ℂ} {S : Finset ℕ} (ha : ∀ n, n ∉ S → a n = 0) :
    size a ^ 2 = ∑ n ∈ S, term a a n := by
  rw [size_sq, cross]
  exact tsum_eq_sum fun n hn => by simp [term, ha n hn]

theorem size_le_four {a : ℕ → ℂ} (ha : Supported a 16) (hu : ∀ n, ‖a n‖ ≤ 1) :
    size a ≤ 4 := by
  obtain ⟨S, h, hs⟩ := ha
  have he : size a ^ 2 ≤ 16 := by
    rw [size_eq_sum hs]
    refine le_trans (Finset.sum_le_sum (g := fun n : ℕ => 1 / (n : ℝ)) ?_) ?_
    · intro n _
      rw [term, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
      exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) (hu n)) (Nat.cast_nonneg _)
    · simpa using h.harmonic
  nlinarith

/-- Harmonic Cauchy–Schwarz on any finite support of the second input. -/
theorem pairing_sq_le (f : ℕ → ℝ) {a : ℕ → ℂ} {S : Finset ℕ} (ha : ∀ n, n ∉ S → a n = 0) :
    pairing f a ^ 2 ≤ (∑ n ∈ S, f n ^ 2 / (n : ℝ)) * size a ^ 2 := by
  rw [pairing, tsum_eq_sum (s := S) (fun n hn => by simp [ha n hn]), size_eq_sum ha]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun _ _ => by positivity)
    (fun n _ => term_nonneg _ n) ?_
  intro n _
  rw [term, div_pow, mul_pow, div_mul_div_comm, sq (n : ℝ)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [sq (a n).re]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_self_nonneg _)) (sq_nonneg _)

/-- The endpoint estimate at level zero on support radius at most three. -/
theorem low {P Q : Finset ℕ} (hq : ∀ q ∈ Q, Nat.Prime q) (hm : 2 ≤ mass Q)
    {a : ℕ → ℂ} (ha : Supported a 64) :
    pairing (F P (mark Q) 0) a ≤ 10 * size a := by
  obtain ⟨S, h, hs⟩ := ha
  have h₁ (n : ℕ) (hn : n ∈ S) : L n ^ 2 = 1 := by
    rw [L, ArithmeticFunction.liouville_apply (h.positive n hn).ne']
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have he : (∑ n ∈ S, F P (mark Q) 0 n ^ 2 / (n : ℝ)) ≤ 100 := by
    calc
      _ = ∑ n ∈ S, mark Q n ^ 2 / (n : ℝ) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [F_zero, mul_pow, h₁ n hn, one_mul]
      _ ≤ _ := by
        have h₂ := h.mark_sq_le hq hm
        norm_num at h₂
        linarith
  have hh := (pairing_sq_le (F P (mark Q) 0) hs).trans
    (mul_le_mul_of_nonneg_right he (sq_nonneg _))
  by_contra! hb
  have hpos : 0 ≤ 10 * size a := mul_nonneg (by norm_num) (size_nonneg _)
  nlinarith only [hh, mul_pos (sub_pos.mpr hb) (add_pos_of_pos_of_nonneg (hpos.trans_lt hb) hpos)]

end Harmonic
end Chowla.Levels
