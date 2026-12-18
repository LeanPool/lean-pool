/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Transport.Choices
public import LeanPool.OrdinaryChowla.Transport.Grid
public import LeanPool.OrdinaryChowla.Transport.Matrix
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite transport down a subgroup chain

A pair of left and right factors (A,R) leaves A⁻¹gR⁻¹ as its
remainder. Factoring the remainder by (B,C) gives the pair
(AB,CR). Each stage fixes its list before seeing the prime, residue
or local factors.
-/

@[expose] public section
noncomputable section

/-! ## Removing the prime from a single lifted coefficient

The order-zero coordinate is handled separately in the triangular step.
At positive order j the recurrence test is at precision Q/Hʲ.
-/

section

open Finset
open scoped BigOperators

namespace Chowla.Transport
open Chowla.Sieve Chowla.Law

/-- A near-integral dilate by `p ^ j` forces a finer approximation with bounded denominator. -/
def Detects (P U p j : ℕ) (Q H θ : ℝ) : Prop :=
  Near (Q / H ^ j) (θ * (p : ℝ) ^ j) →
    ∃ b : ℕ, 0 < b ∧ b ≤ U ∧ Near (U * Q / (P * H) ^ j) (b * θ)

variable {P U p J j : ℕ} {Q H x y : ℝ}

theorem Detects.whole (h : Detects P U p j Q H (x + y)) (hp : p ∈ primes P)
    (hj : 0 < j) (hj' : j ≤ J) (hH : 1 ≤ H)
    (hU : U < P) (hsize : ((2 : ℝ) ^ J + 1) * U * Q < H)
    (hx : |x * (p : ℝ) ^ j| * H ^ j ≤ Q) (hy : Whole ((p : ℝ) ^ j * y)) :
    Whole y := by
  obtain ⟨⟨hp₁, hp₂⟩, hp'⟩ := mem_primes.mp hp
  have hP : 0 < P := by omega
  have hH' := zero_lt_one.trans_le hH
  have hn : Near (Q / H ^ j) ((x + y) * (p : ℝ) ^ j) := by
    obtain ⟨z, hz⟩ := hy
    refine ⟨z, ?_⟩
    rw [hz, add_mul, mul_comm y, add_sub_cancel_right]
    exact (le_div_iff₀ (by positivity)).mpr hx
  obtain ⟨b, hb, hbU, a, ha⟩ := h hn
  apply Whole.remove_prime hp' hb (by omega : b < p) hy a
  have ha' := (le_div_iff₀ (by positivity : 0 < (P * H) ^ j)).mp ha
  have hs : (p : ℝ) ^ j * H ^ j ≤ 2 ^ J * (P * H) ^ j := by
    calc
      _ ≤ (2 * (P : ℝ)) ^ j * H ^ j :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hp₂.le) _) (by positivity)
      _ = 2 ^ j * (P * H) ^ j := by rw [mul_pow, mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj') (by positivity)
  have ha'' : |(p : ℝ) ^ j * (b * (x + y) - a)| * H ^ j ≤ 2 ^ J * (U * Q) := by
    rw [abs_mul, abs_pow, Nat.abs_cast, mul_comm ((p : ℝ) ^ j), mul_assoc]
    exact (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans
      (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left ha' (by positivity))
  have hb' : |b * (x * (p : ℝ) ^ j)| * H ^ j ≤ U * Q := by
    rw [abs_mul, Nat.abs_cast, mul_assoc]
    exact mul_le_mul (Nat.cast_le.mpr hbU) hx (by positivity) (Nat.cast_nonneg _)
  have hz : |(p : ℝ) ^ j * (b * y - a)| * H ^ j ≤ ((2 : ℝ) ^ J + 1) * U * Q := by
    rw [show (p : ℝ) ^ j * (b * y - a) =
      (p : ℝ) ^ j * (b * (x + y) - a) - b * (x * (p : ℝ) ^ j) by ring]
    refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity : 0 ≤ H ^ j)).trans ?_
    rw [add_mul]
    exact (add_le_add ha'' hb').trans_eq (by ring)
  apply (mul_lt_mul_iff_left₀ (show 0 < H ^ j by positivity)).mp
  rw [one_mul]
  exact (hz.trans_lt hsize).trans_le (le_self_pow₀ hH hj.ne')

end Chowla.Transport

end

/-! ## Exact triangular transport on a real vector quotient

The affine pullback is inverted first. The error is automatically
small at the global scale. The provisional rational part has only
powers of p obstructing the desired denominator bound. Removing these
one degree at a time keeps the two transported factors exact.
-/

section

open Finset
open scoped BigOperators

namespace Chowla.Transport
open Chowla.Sieve Chowla.Law

variable {ι : Type*} [Fintype ι] {d : ι → ℕ} {p L q D J P U : ℕ}
  {K Q H E : ℝ} {f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)} {x y v : ι → ℝ}

/-- Detection conditions for the bounded multiples of every positive-degree coordinate. -/
def Tests (d : ι → ℕ) (P U p M : ℕ) (Q H : ℝ) (v : ι → ℝ) : Prop :=
  ∀ i, 0 < d i → ∀ m : ℕ, 0 < m → m ≤ M → Detects P U p (d i) Q H (m * v i)

omit [Fintype ι] in
lemma Tests.whole (h : Tests d P U p D Q H (x + y)) (hp : p ∈ primes P)
    (hd : ∀ i, d i ≤ J) (hH : 1 ≤ H) (hu : U < P)
    (hs : ((2 : ℝ) ^ J + 1) * U * Q < H) (hx : Smooth d (p * H) E x)
    (hq : D * E ≤ Q)
    (i : ι) (m : ℕ) (hm : 0 < m) (hm' : m ≤ D)
    (hy : Whole ((p : ℝ) ^ (d i) * (m * y i))) : Whole (m * y i) := by
  by_cases hi : d i = 0
  · simpa only [hi, pow_zero, one_mul] using hy
  have hdet := h i (Nat.pos_of_ne_zero hi) m hm hm'
  rw [Pi.add_apply, mul_add] at hdet
  apply hdet.whole hp (Nat.pos_of_ne_zero hi) (hd i) hH hu hs _ hy
  rw [abs_mul, abs_mul, Nat.abs_cast, abs_pow, Nat.abs_cast]
  have he' := (mul_le_mul (Nat.cast_le.mpr hm') (hx i) (by positivity) (Nat.cast_nonneg _)).trans hq
  rw [mul_pow] at he'
  exact le_of_eq_of_le (by ring) he'

theorem Triangle.grid (h : Triangle d p L K f) (hd : ∀ i, d i ≤ J)
    (hL : 0 < L) (hq : 0 < q) (hq' : q ≤ D) (hp : p ∈ primes P)
    (hH : 1 ≤ H) (hu : U < P) (hs : ((2 : ℝ) ^ J + 1) * U * Q < H)
    (hx : Smooth d (p * H) E x) (hQ : (↑(D * L ^ (J + 1) : ℕ) : ℝ) * E ≤ Q)
    (hy : OnGrid q (f y))
    (hdet : Tests d P U p (D * L ^ (J + 1)) Q H (x + y)) :
    OnGrid (q * L ^ (J + 1)) y := by
  have down (t : ℕ) (ht : t ≤ J + 1) : ∀ i, J + 1 ≤ d i + t →
      Whole ((↑(q * L ^ t : ℕ) : ℝ) * y i) := by
    induction t with
    | zero =>
      intro i hi
      have := hd i
      omega
    | succ t ih =>
      intro i hi
      have ht' : t ≤ J + 1 := by omega
      have ih' := ih ht'
      obtain ⟨c, hz, hc, _, hout⟩ := h.row i
      have hsum : Whole ((↑(q * L ^ (t + 1) : ℕ) : ℝ) * (∑ k, c k * y k)) := by
        rw [mul_sum]
        apply Whole.sum
        intro k _
        rcases le_or_gt (d k) (d i) with hk | hk
        · rw [hz k hk, zero_mul, mul_zero]
          exact Whole.zero
        · have hk' := (hc k).mul (ih' k (by omega))
          rw [show (↑(q * L ^ (t + 1) : ℕ) : ℝ) * (c k * y k) =
            (L * c k) * ((↑(q * L ^ t : ℕ) : ℝ) * y k) by push_cast; rw [pow_succ]; ring]
          exact hk'
      have hf : Whole ((↑(q * L ^ (t + 1) : ℕ) : ℝ) * f y i) := by
        rw [Nat.cast_mul, mul_comm (q : ℝ), mul_assoc]
        exact (Whole.of_nat _).mul (hy i)
      have hm : q * L ^ (t + 1) ≤ D * L ^ (J + 1) :=
        Nat.mul_le_mul hq' (Nat.pow_le_pow_right hL ht)
      apply hdet.whole hp hd hH hu hs hx hQ i _ (by positivity) hm
      have hz' := hf.sub hsum
      rw [hout, mul_add, add_sub_cancel_right, mul_left_comm] at hz'
      exact hz'
  exact fun i => down (J + 1) le_rfl i (by omega)

/-- The global decomposition has the prescribed local components
exactly, with denominator growth independent of p. -/
theorem Triangle.pullback (h : Triangle d p L K f) (hd : ∀ i, d i ≤ J)
    (hL : 0 < L) (hk : 0 ≤ K) (he : 0 ≤ E)
    (hq : 0 < q) (hq' : q ≤ D) (hp : p ∈ primes P)
    (hH : 1 ≤ H) (hu : U < P) (hs : ((2 : ℝ) ^ J + 1) * U * Q < H)
    (hQ : (↑(D * L ^ (J + 1) : ℕ) : ℝ) * expanded J (Fintype.card ι) K E ≤ Q)
    (hdet : Tests d P U p (D * L ^ (J + 1)) Q H v)
    (hxy : f v = x + y) (hx : Smooth d H E x) (hy : OnGrid q y) :
    ∃ r : ι → ℝ, OnGrid (q * L ^ (J + 1)) r ∧
      Smooth d (P * H) (expanded J (Fintype.card ι) K E) (v - r) ∧
      f (v - r) = x ∧ f r = y := by
  obtain ⟨r, hr⟩ := h.surjective hd (mem_primes.mp hp).2.pos hk y
  have hv : f (v - r) = x := by rw [map_sub, hxy, hr, add_sub_cancel_right]
  have ha := h.smooth hd hk he hH (x := v - r) (hv.symm ▸ hx)
  have hH' := zero_le_one.trans hH
  refine ⟨r, ?_, ha.mono (by positivity) (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (mem_primes.mp hp).1.1) hH'), hv, hr⟩
  exact h.grid hd hL hq hq' hp hH hu hs ha hQ (hr.symm ▸ hy) (by rw [sub_add_cancel]; exact hdet)

end Chowla.Transport

end

/-! ## Uniform prime tests at all positive degrees and multipliers -/

section

open Finset
open scoped BigOperators

namespace Chowla.Transport
open Chowla.Sieve Chowla.Law

variable {ι : Type*} [Fintype ι] {d : ι → ℕ} {P T U J M : ℕ} {Q H : ℝ}

theorem tests_outside (v : ι → ℝ) (hd : ∀ i, d i ≤ J)
    (hrec : ∀ j : ℕ, 0 < j → j ≤ J → Recurs j P T U)
    (hH : 1 ≤ H) (hQ : 0 ≤ Q) (hu : U * Q ≤ H) :
    ∃ E ⊆ primes P, T * E.card ≤ Fintype.card ι * M * (primes P).card ∧
      ∀ p ∈ primes P, p ∉ E → Tests d P U p M Q H v := by
  let I := (univ.filter fun i => 0 < d i) ×ˢ Icc 1 M
  let j (x : ι × ℕ) := d x.1
  let α (x : ι × ℕ) := x.2 * v x.1
  have hj (x) (hx : x ∈ I) : 0 < j x ∧ j x ≤ J :=
    ⟨(mem_filter.mp (mem_product.mp hx).1).2, hd x.1⟩
  obtain ⟨E, hE, hc, h⟩ := recurrence_dilated I j α hrec hj hH hQ hu
  refine ⟨E, hE, hc.trans (Nat.mul_le_mul_right _ ?_), ?_⟩
  · unfold I
    rw [card_product, Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.mul_le_mul_right _ (card_le_univ _)
  intro p hp he i hi m hm hm'
  exact h p hp he (i, m) (mem_product.mpr
    ⟨mem_filter.mpr ⟨mem_univ _, hi⟩, mem_Icc.mpr ⟨hm, hm'⟩⟩)

end Chowla.Transport

end

open Finset
open scoped BigOperators

namespace Chowla.Transport
open Chowla.Law

variable {G : Type*} [Group G]

/-- Family of group endomorphisms indexed by a prime parameter and residue. -/
abbrev Action (G : Type*) [Group G] := ∀ p : ℕ, Fin p → G →* G
/-- Constraint on the two outer factors of a group element. -/
abbrev Bound (G : Type*) := G → G → Prop

/-- Compose pairs of outer factors in their multiplication order. -/
def comp (z w : G × G) : G × G := (z.1 * w.1, w.2 * z.2)
/-- Middle term left after removing the two outer factors. -/
def rem (g : G) (z : G × G) : G := z.1⁻¹ * g * z.2⁻¹

/-- Residual outer factors after transporting a global pair by the endomorphism. -/
def residual (l : G →* G) (z : G × G) (a r : G) : G × G :=
  ((l z.1)⁻¹ * a, r * (l z.2)⁻¹)

/-- Intermediate form. The row condition and the global remainder
must both land in the next subgroup, with updated local bounds. -/
def Step (L : Action G) (B U V : Subgroup G) (loc loc' out : Bound G)
    (P T c m : ℕ) : Prop :=
  ∀ g ∈ U, ∃ E ⊆ primes P, T * E.card ≤ c * (primes P).card ∧
    ∃ S : Finset (G × G), S.card ≤ m ∧
      (∀ z ∈ S, out z.1 z.2 ∧ rem g z ∈ V) ∧
      ∀ p ∈ primes P, p ∉ E → ∀ b : Fin p, ∀ a ∈ U, ∀ r ∈ U, loc a r →
        rem (L p b g) (a, r) ∈ B → ∃ z ∈ S,
          let t := residual (L p b) z a r
          t.1 ∈ V ∧ t.2 ∈ V ∧ loc' t.1 t.2

/-- The global pair is selected from a fixed list. Only its position
in the list is allowed to depend on the local factorization. -/
def Factor (L : Action G) (B U : Subgroup G) (loc out : Bound G)
    (P T c m : ℕ) : Prop :=
  ∀ g ∈ U, ∃ E ⊆ primes P, T * E.card ≤ c * (primes P).card ∧
    ∃ S : Finset (G × G), S.card ≤ m ∧
      (∀ z ∈ S, out z.1 z.2 ∧ rem g z ∈ B) ∧
      ∀ p ∈ primes P, p ∉ E → ∀ b : Fin p, ∀ a ∈ U, ∀ r ∈ U, loc a r →
        rem (L p b g) (a, r) ∈ B → ∃ z ∈ S,
          a⁻¹ * L p b z.1 ∈ B ∧ r * (L p b z.2)⁻¹ ∈ B

variable {L : Action G} {B U V : Subgroup G} {loc loc' out out' finalBound : Bound G}
  {P T c c' m m' : ℕ}

theorem rem_comp (g : G) (z w : G × G) : rem g (comp z w) = rem (rem g z) w := by
  simp only [rem, comp, mul_inv_rev]
  group

theorem rem_residual (l : G →* G) (g : G) (z : G × G) (a r : G) :
    rem (l (rem g z)) (residual l z a r) = rem (l g) (a, r) := by
  simp only [rem, residual, map_mul, map_inv]
  group

theorem Factor.terminal (L : Action G) (B : Subgroup G) (loc : Bound G)
    (P T : ℕ) (h : out 1 1) : Factor L B B loc out P T 0 1 := by
  refine fun g hg => ⟨∅, empty_subset _, by simp, {(1, 1)}, by simp, ?_, ?_⟩
  · simp [h, rem, hg]
  · intro p hp he b a ha r hr _ _
    exact ⟨(1, 1), mem_singleton_self _, by simp [B.inv_mem ha], by simp [hr]⟩

theorem Step.compose (h : Step L B U V loc loc' out P T c m)
    (h' : Factor L B V loc' out' P T c' m')
    (hcomp : ∀ A R A' R' : G, out A R → out' A' R' → finalBound (A * A') (R' * R)) :
    Factor L B U loc finalBound P T (c + m * c') (m * m') := by
  classical
  intro g hg
  obtain ⟨E, hE, he, S, hs, hglobal, hlocal⟩ := h g hg
  choose! F hf hfc W hw hglob hloc using fun z hz => h' (rem g z) (hglobal z hz).2
  let E' := E ∪ S.biUnion F
  let S' := S.biUnion (fun z => (W z).image (comp z))
  refine ⟨E', ?_, ?_, S', ?_, ?_, ?_⟩
  · intro p hp
    rcases mem_union.mp hp with hp | hp
    · exact hE hp
    obtain ⟨z, hz, hp⟩ := mem_biUnion.mp hp
    exact hf z hz hp
  · calc
      _ ≤ T * (E.card + ∑ z ∈ S, (F z).card) := Nat.mul_le_mul_left _
        ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
      _ = T * E.card + ∑ z ∈ S, T * (F z).card := by rw [mul_add, mul_sum]
      _ ≤ c * (primes P).card + ∑ _z ∈ S, c' * (primes P).card :=
        add_le_add he (sum_le_sum hfc)
      _ = (c + S.card * c') * (primes P).card := by
        rw [sum_const, smul_eq_mul]
        ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hs) _)
  · refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _z ∈ S, m' := sum_le_sum fun z hz => card_image_le.trans (hw z hz)
      _ ≤ _ := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hs
  · intro w hw
    obtain ⟨z, hz, hw⟩ := mem_biUnion.mp hw
    obtain ⟨z', hz', rfl⟩ := mem_image.mp hw
    rw [rem_comp]
    exact ⟨hcomp _ _ _ _ (hglobal z hz).1 (hglob z hz z' hz').1, (hglob z hz z' hz').2⟩
  intro p hp hgood b a ha r hr hl hrem
  have he' : p ∉ E := fun he => hgood (mem_union_left _ he)
  obtain ⟨z, hz, ha', hr', ht⟩ := hlocal p hp he' b a ha r hr hl hrem
  have hf' : p ∉ F z := fun he => hgood (mem_union_right _ (mem_biUnion.mpr ⟨z, hz, he⟩))
  obtain ⟨w, hw, hw₁, hw₂⟩ := hloc z hz p hp hf' b _ ha' _ hr' ht
    (by rw [rem_residual]; exact hrem)
  refine ⟨comp z w, mem_biUnion.mpr ⟨z, hz, mem_image_of_mem _ hw⟩, ?_, ?_⟩
  · simpa only [comp, residual, map_mul, mul_inv_rev, inv_inv, mul_assoc] using hw₁
  · simpa only [comp, residual, map_mul, mul_inv_rev, inv_inv, mul_assoc] using hw₂

end Chowla.Transport
