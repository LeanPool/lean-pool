/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Injectivity.Essential
public import Mathlib.Tactic.NoncommRing
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.Continuity.Init

/-! # Utumi's theorem: a two-sided CS ring is Dedekind finite

**Theorem (Utumi 1965).**  If both `_R R` and `R_R` are CS modules — in particular if `R` is left
*and* right self-injective — then `R` is Dedekind finite (`a * b = 1 → b * a = 1`).

The proof is Lam, *Lectures on Modules and Rings* (GTM 189), Theorem (6.48) and Corollary (6.49),
which is a streamlined version of Utumi, *On continuous rings and self injective rings*,
Trans. AMS **118** (1965), Theorem 5.1/Lemma 5.3.  Both hypotheses are needed: `End_D(V)` for an
infinite-dimensional vector space is left self-injective (hence left CS) and not Dedekind finite.

Outline.  If `a * b = 1 ≠ b * a`, Jacobson's observation gives a countably infinite family of
matrix units `matrixUnit b a i j = b ^ (i+1) * (1 - b * a) * a ^ (j+1)` (`matrixUnit_mul`,
`matrixUnit_ne_zero`).  Left CS puts `∑ᵢ R (eᵢᵢ)` essentially inside a summand
`R g`; right CS puts `∑_{j ≥ 1} g (e₀ⱼ + eⱼⱼ) R` essentially inside a summand
`f R`; and the interaction of the two essentiality statements with the matrix relations is
contradictory.
-/

@[expose] public section



namespace DartLean

universe u

variable {R : Type u} [Ring R]

/-! ## Jacobson's matrix units -/

section MatrixUnits

variable {a b : R}

private theorem pow_mul_pow_cancel (hab : a * b = 1) (n : ℕ) : a ^ n * b ^ n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      have : a ^ (n + 1) * b ^ (n + 1) = a ^ n * (a * b) * b ^ n := by
        rw [pow_succ, pow_succ']
        noncomm_ring
      rw [this, hab, mul_one, ih]

private theorem pow_mul_pow_left (hab : a * b = 1) (p q : ℕ) : a ^ (p + q) * b ^ q = a ^ p := by
  rw [pow_add, mul_assoc, pow_mul_pow_cancel hab, mul_one]

private theorem pow_mul_pow_right (hab : a * b = 1) (p q : ℕ) : a ^ p * b ^ (p + q) = b ^ q := by
  rw [pow_add, ← mul_assoc, pow_mul_pow_cancel hab, one_mul]

/-- Jacobson's matrix units attached to a one-sided inverse pair `a * b = 1`:
`matrixUnit b a i j = b ^ (i+1) * (1 - b * a) * a ^ (j+1)`. -/
def matrixUnit (b a : R) (i j : ℕ) : R := b ^ (i + 1) * (1 - b * a) * a ^ (j + 1)

private theorem mul_one_sub (hab : a * b = 1) : a * (1 - b * a) = 0 := by
  rw [mul_sub, mul_one, ← mul_assoc, hab, one_mul, sub_self]

private theorem one_sub_mul (hab : a * b = 1) : (1 - b * a) * b = 0 := by
  rw [sub_mul, one_mul, mul_assoc, hab, mul_one, sub_self]

private theorem one_sub_idem (hab : a * b = 1) : (1 - b * a) * (1 - b * a) = 1 - b * a := by
  have h : (1 - b * a) * (1 - b * a) = 1 - b * a - b * a + b * (a * b) * a := by noncomm_ring
  rw [h, hab, mul_one]
  abel

private theorem pow_mul_one_sub (hab : a * b = 1) {m : ℕ} (hm : m ≠ 0) :
    a ^ m * (1 - b * a) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [pow_succ, mul_assoc, mul_one_sub hab, mul_zero]

private theorem one_sub_mul_pow (hab : a * b = 1) {m : ℕ} (hm : m ≠ 0) :
    (1 - b * a) * b ^ m = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [pow_succ', ← mul_assoc, one_sub_mul hab, zero_mul]

/-- The matrix-unit relations `eᵢⱼ eₖₗ = δⱼₖ eᵢₗ`. -/
theorem matrixUnit_mul (hab : a * b = 1) (i j k l : ℕ) :
    matrixUnit b a i j * matrixUnit b a k l = if j = k then matrixUnit b a i l else 0 := by
  have hmid : matrixUnit b a i j * matrixUnit b a k l
      = b ^ (i + 1) * ((1 - b * a) * (a ^ (j + 1) * b ^ (k + 1)) * (1 - b * a)) * a ^ (l + 1) := by
    simp only [matrixUnit]
    noncomm_ring
  rw [hmid]
  rcases lt_trichotomy j k with h | h | h
  · -- `j < k`: the middle collapses to a positive power of `b`, killed on the left
    have hk : k + 1 = (j + 1) + (k - j) := by omega
    rw [hk, pow_mul_pow_right hab, one_sub_mul_pow hab (by omega : k - j ≠ 0), zero_mul,
      mul_zero, zero_mul]
    simp [show ¬ j = k by omega]
  · subst h
    rw [pow_mul_pow_cancel hab, mul_one, one_sub_idem hab]
    simp [matrixUnit]
  · -- `j > k`: the middle collapses to a positive power of `a`, killed on the right
    have hj : j + 1 = (j - k) + (k + 1) := by omega
    rw [hj, pow_mul_pow_left hab, mul_assoc (1 - b * a) (a ^ (j - k)),
      pow_mul_one_sub hab (by omega : j - k ≠ 0), mul_zero, mul_zero, zero_mul]
    simp [show ¬ j = k by omega]

theorem matrixUnit_mul_self (hab : a * b = 1) (i j l : ℕ) :
    matrixUnit b a i j * matrixUnit b a j l = matrixUnit b a i l := by
  rw [matrixUnit_mul hab]; simp

theorem matrixUnit_mul_of_ne (hab : a * b = 1) {j k : ℕ} (hjk : j ≠ k) (i l : ℕ) :
    matrixUnit b a i j * matrixUnit b a k l = 0 := by
  rw [matrixUnit_mul hab]; simp [hjk]

/-- The matrix units are nonzero as soon as `b * a ≠ 1`. -/
theorem matrixUnit_ne_zero (hab : a * b = 1) (hba : b * a ≠ 1) (i j : ℕ) :
    matrixUnit b a i j ≠ 0 := by
  intro hc
  have : a ^ (i + 1) * matrixUnit b a i j * b ^ (j + 1) = 1 - b * a := by
    simp only [matrixUnit]
    rw [show a ^ (i + 1) * (b ^ (i + 1) * (1 - b * a) * a ^ (j + 1)) * b ^ (j + 1)
        = (a ^ (i + 1) * b ^ (i + 1)) * (1 - b * a) * (a ^ (j + 1) * b ^ (j + 1)) by noncomm_ring,
      pow_mul_pow_cancel hab, one_mul, pow_mul_pow_cancel hab, mul_one]
  rw [hc, mul_zero, zero_mul] at this
  exact hba (sub_eq_zero.mp this.symm).symm

end MatrixUnits

/-! ## Decomposing members of the two spans -/

/-- An element of the left ideal spanned by a family of orthogonal idempotents `e i` is the
(finite) sum of its "coordinates" `w * e i`. -/
theorem exists_finset_sum_mul_of_mem_span {ι : Type} {e : ι → R}
    (horth : ∀ i j, i ≠ j → e i * e j = 0) (hidem : ∀ i, e i * e i = e i)
    {w : R} (hw : w ∈ Ideal.span (Set.range e)) :
    ∃ s : Finset ι, (∀ i ∉ s, w * e i = 0) ∧ w = ∑ i ∈ s, w * e i := by
  classical
  induction hw using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      refine ⟨{k}, ?_, ?_⟩
      · intro i hi
        exact horth k i fun h => hi (by simp [h])
      · simp [hidem k]
  | zero => exact ⟨∅, by simp, by simp⟩
  | add x y hx hy ihx ihy =>
      obtain ⟨s, hs0, hs⟩ := ihx
      obtain ⟨t, ht0, ht⟩ := ihy
      refine ⟨s ∪ t, fun i hi => ?_, ?_⟩
      · have hxi : x * e i = 0 := hs0 i fun h => hi (Finset.mem_union_left _ h)
        have hyi : y * e i = 0 := ht0 i fun h => hi (Finset.mem_union_right _ h)
        rw [add_mul, hxi, hyi, add_zero]
      · have hx' : ∑ i ∈ s ∪ t, x * e i = x := by
          rw [← Finset.sum_subset Finset.subset_union_left (fun i _ hi => hs0 i hi)]
          exact hs.symm
        have hy' : ∑ i ∈ s ∪ t, y * e i = y := by
          rw [← Finset.sum_subset Finset.subset_union_right (fun i _ hi => ht0 i hi)]
          exact ht.symm
        simp only [add_mul, Finset.sum_add_distrib]
        rw [hx', hy']
  | smul c x hx ihx =>
      obtain ⟨s, hs0, hs⟩ := ihx
      refine ⟨s, fun i hi => ?_, ?_⟩
      · rw [smul_eq_mul, mul_assoc, hs0 i hi, mul_zero]
      · simp only [smul_eq_mul]
        conv_lhs => rw [hs]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => (mul_assoc c x (e i)).symm

/-- An element of the right ideal spanned by `t j` (read inside `Rᵐᵒᵖ`) is a finite sum
`∑ t j * z j`. -/
private theorem exists_finset_sum_mul_of_mem_span_op {t : ℕ → R} {V : Rᵐᵒᵖ}
    (hV : V ∈ Ideal.span (Set.range fun j => MulOpposite.op (t j))) :
    ∃ (s : Finset ℕ) (z : ℕ → R), V.unop = ∑ j ∈ s, t j * z j := by
  classical
  induction hV using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      exact ⟨{k}, fun _ => 1, by simp⟩
  | zero => exact ⟨∅, fun _ => 0, by simp⟩
  | add x y hx hy ihx ihy =>
      obtain ⟨s, z, hs⟩ := ihx
      obtain ⟨u, v, hu⟩ := ihy
      refine ⟨s ∪ u, fun j => (if j ∈ s then z j else 0) + (if j ∈ u then v j else 0), ?_⟩
      have h1 : ∑ j ∈ s ∪ u, t j * (if j ∈ s then z j else 0) = ∑ j ∈ s, t j * z j := by
        rw [← Finset.sum_subset Finset.subset_union_left
          (fun i _ hi => by simp [hi])]
        exact Finset.sum_congr rfl fun i hi => by simp [hi]
      have h2 : ∑ j ∈ s ∪ u, t j * (if j ∈ u then v j else 0) = ∑ j ∈ u, t j * v j := by
        rw [← Finset.sum_subset Finset.subset_union_right
          (fun i _ hi => by simp [hi])]
        exact Finset.sum_congr rfl fun i hi => by simp [hi]
      simp only [MulOpposite.unop_add, mul_add, Finset.sum_add_distrib, h1, h2, hs, hu]
  | smul c x hx ihx =>
      obtain ⟨s, z, hs⟩ := ihx
      refine ⟨s, fun j => z j * c.unop, ?_⟩
      simp only [smul_eq_mul, MulOpposite.unop_mul, hs, Finset.sum_mul, mul_assoc]

/-! ## Packaging the CS condition -/

/-- For a left ideal `L` of a left CS ring pick a summand `R g ⊇ L` in which `L` is essential:
`g` acts as a right identity on `L`, and every nonzero element of `R g` has a left multiple that
is a nonzero element of `L`. -/
theorem exists_mul_self_of_isCSRing (h : IsCSRing R) (L : Ideal R) :
    ∃ g : R, (∀ d ∈ L, d * g = d) ∧
      ∀ y : R, y * g ≠ 0 → ∃ x : R, x * (y * g) ≠ 0 ∧ x * (y * g) ∈ L := by
  obtain ⟨D, ⟨D', hcompl⟩, hess⟩ := h L
  have h1 : (1 : R) ∈ D ⊔ D' := by rw [hcompl.sup_eq_top]; trivial
  obtain ⟨g, hg, g', hg', hsum⟩ := Submodule.mem_sup.mp h1
  have hself : ∀ d ∈ D, d * g = d := by
    intro d hd
    have hd1 : d * g + d * g' = d := by rw [← mul_add, hsum, mul_one]
    have hmem : d - d * g ∈ D ⊓ D' := by
      refine ⟨D.sub_mem hd (D.smul_mem d hg), ?_⟩
      have : d - d * g = d * g' := (eq_sub_of_add_eq' hd1).symm
      rw [this]
      exact D'.smul_mem d hg'
    rw [hcompl.inf_eq_bot] at hmem
    have hzero : d - d * g = 0 := by simpa using hmem
    exact (sub_eq_zero.mp hzero).symm
  refine ⟨g, fun d hd => hself d (hess.le hd), fun y hy => ?_⟩
  have hyD : y * g ∈ D := D.smul_mem y hg
  have hspan : Ideal.span ({y * g} : Set R) ≤ D := by
    rw [Ideal.span_le, Set.singleton_subset_iff]; exact hyD
  have hne : Ideal.span ({y * g} : Set R) ≠ ⊥ := by
    intro hc
    exact hy (by simpa [hc] using Ideal.subset_span (Set.mem_singleton (y * g)))
  obtain ⟨v, hv, hv0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (hess.2 _ hspan hne)
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.mp hv.2
  exact ⟨x, by rw [hx]; exact hv0, by rw [hx]; exact hv.1⟩

/-! ## Utumi's theorem -/

/-- **Utumi's theorem** (Lam, *Lectures on Modules and Rings*, Theorem (6.48); Utumi 1965,
Theorem 5.1): a ring whose left *and* right regular modules are CS is Dedekind finite. -/
theorem isDedekindFiniteMonoid_of_isCSRing (hl : IsCSRing R) (hr : IsCSRing Rᵐᵒᵖ) :
    IsDedekindFiniteMonoid R := by
  classical
  refine ⟨fun {a b} hab => ?_⟩
  by_contra hba
  set E : ℕ → ℕ → R := matrixUnit b a with hEdef
  have horth : ∀ i j : ℕ, i ≠ j → E i i * E j j = 0 :=
    fun i j hij => matrixUnit_mul_of_ne hab hij i j
  have hidem : ∀ i : ℕ, E i i * E i i = E i i := fun i => matrixUnit_mul_self hab i i i
  have hEne : ∀ i j : ℕ, E i j ≠ 0 := matrixUnit_ne_zero hab hba
  -- (A) left CS: `∑ᵢ R (E i i)` is essential in a summand `R g`
  obtain ⟨g, hgL, hgess⟩ :=
    exists_mul_self_of_isCSRing hl (Ideal.span (Set.range fun i => E i i))
  have hEg : ∀ i : ℕ, E i i * g = E i i := fun i => hgL _ (Ideal.subset_span ⟨i, rfl⟩)
  -- (B) right CS: `∑_{j ≥ 1} g (E 0 j + E j j) R` is essential in a summand `f R`
  set t : ℕ → R := fun j => g * (E 0 (j + 1) + E (j + 1) (j + 1)) with htdef
  obtain ⟨F, hFT, hFess⟩ :=
    exists_mul_self_of_isCSRing hr (Ideal.span (Set.range fun j => MulOpposite.op (t j)))
  set f : R := F.unop with hfdef
  have hft : ∀ j : ℕ, f * t j = t j := by
    intro j
    have h := hFT _ (Ideal.subset_span ⟨j, rfl⟩)
    simpa [hfdef] using congrArg MulOpposite.unop h
  -- Step 2 of Lam's proof: `g = f * g`
  have hstep2 : f * g = g := by
    by_contra hne
    have hy : (1 - f) * g ≠ 0 := by
      intro hc
      refine hne ?_
      have : g - f * g = 0 := by rw [← hc]; noncomm_ring
      exact (sub_eq_zero.mp this).symm
    obtain ⟨x, hw0, hwL⟩ := hgess (1 - f) hy
    set w : R := x * ((1 - f) * g) with hwdef
    -- `w` kills every `E 0 j + E j j` with `j ≥ 1`
    have ha : ∀ j : ℕ, w * (E 0 (j + 1) + E (j + 1) (j + 1)) = 0 := by
      intro j
      have h1 : w * (E 0 (j + 1) + E (j + 1) (j + 1)) = x * ((1 - f) * t j) := by
        rw [hwdef, htdef]; noncomm_ring
      rw [h1, sub_mul, one_mul, hft j, sub_self, mul_zero]
    obtain ⟨s, hs0, hs⟩ := exists_finset_sum_mul_of_mem_span horth hidem hwL
    -- an index beyond the (finite) support
    set n : ℕ := s.sup id + 1 with hndef
    have hns : n ∉ s := by
      intro hmem
      have := Finset.le_sup (f := (id : ℕ → ℕ)) hmem
      simp only [id] at this
      omega
    have hnpos : n - 1 + 1 = n := by omega
    have hc0 : w * E 0 n = 0 := by
      have h := ha (n - 1)
      rw [hnpos, mul_add, hs0 n hns, add_zero] at h
      exact h
    have hd0 : ∀ j : ℕ, w * E 0 j = 0 := by
      intro j
      have hsplit : w * E 0 n * E n j = w * E 0 j := by
        rw [mul_assoc w (E 0 n) (E n j), matrixUnit_mul_self hab 0 n j]
      rw [← hsplit, hc0, zero_mul]
    have he0 : ∀ i : ℕ, w * E i i = 0 := by
      intro i
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · exact hd0 0
      · have h := ha (i - 1)
        rw [show i - 1 + 1 = i from by omega, mul_add, hd0 i, zero_add] at h
        exact h
    exact hw0 (by rw [hs]; simp [he0])
  -- Step 3 of Lam's proof: the contradiction
  have hg00 : g * E 0 0 ≠ 0 := by
    intro hc
    refine hEne 0 0 ?_
    calc E 0 0 = E 0 0 * E 0 0 := (hidem 0).symm
      _ = E 0 0 * g * E 0 0 := by rw [hEg 0]
      _ = E 0 0 * (g * E 0 0) := by rw [mul_assoc]
      _ = 0 := by rw [hc, mul_zero]
  have hYF : MulOpposite.op (g * E 0 0) * F = MulOpposite.op (g * E 0 0) := by
    refine MulOpposite.unop_injective ?_
    simp only [MulOpposite.unop_mul, MulOpposite.unop_op, ← hfdef]
    rw [← mul_assoc, hstep2]
  have hYFne : MulOpposite.op (g * E 0 0) * F ≠ 0 := by
    rw [hYF]
    exact fun hc => hg00 (by simpa using congrArg MulOpposite.unop hc)
  obtain ⟨X, hX0, hXT⟩ := hFess (MulOpposite.op (g * E 0 0)) hYFne
  rw [hYF] at hX0 hXT
  set z : R := X.unop with hzdef
  set v : R := g * E 0 0 * z with hvdef
  have hv0 : v ≠ 0 := by
    intro hc
    refine hX0 ?_
    refine MulOpposite.unop_injective ?_
    simpa [hvdef, hzdef] using hc
  obtain ⟨s, z', hsum⟩ := exists_finset_sum_mul_of_mem_span_op hXT
  have hsum' : v = ∑ j ∈ s, t j * z' j := by simpa [hvdef, hzdef] using hsum
  -- each `E (k+1) (k+1)` kills `v`
  have hEv : ∀ k : ℕ, E (k + 1) (k + 1) * v = 0 := by
    intro k
    have h1 : E (k + 1) (k + 1) * v = E (k + 1) (k + 1) * g * E 0 0 * z := by
      rw [hvdef]; noncomm_ring
    rw [h1, hEg (k + 1), horth (k + 1) 0 (by omega), zero_mul]
  -- hence each coefficient dies
  have hcoef : ∀ k ∈ s, E (k + 1) (k + 1) * z' k = 0 := by
    intro k hk
    have hsplit : ∀ j : ℕ, E (k + 1) (k + 1) * (t j * z' j)
        = (E (k + 1) (k + 1) * E 0 (j + 1) + E (k + 1) (k + 1) * E (j + 1) (j + 1)) * z' j := by
      intro j
      rw [htdef]
      have : E (k + 1) (k + 1) * (g * (E 0 (j + 1) + E (j + 1) (j + 1)) * z' j)
          = E (k + 1) (k + 1) * g * (E 0 (j + 1) + E (j + 1) (j + 1)) * z' j := by noncomm_ring
      rw [this, hEg (k + 1)]
      noncomm_ring
    have h0 : (0 : R) = ∑ j ∈ s, E (k + 1) (k + 1) * (t j * z' j) := by
      rw [← Finset.mul_sum, ← hsum', hEv k]
    rw [Finset.sum_eq_single k] at h0
    · rw [hsplit k, matrixUnit_mul_of_ne hab (by omega : k + 1 ≠ 0) (k + 1) (j := k + 1),
        matrixUnit_mul_self hab (k + 1) (k + 1) (k + 1), zero_add] at h0
      exact h0.symm
    · intro j _ hjk
      rw [hsplit j, matrixUnit_mul_of_ne hab (by omega : k + 1 ≠ 0) (k + 1) (j := k + 1),
        matrixUnit_mul_of_ne hab (by omega : k + 1 ≠ j + 1) (k + 1) (j + 1), add_zero, zero_mul]
    · intro hk'
      exact absurd hk hk'
  -- so every summand dies, contradicting `v ≠ 0`
  refine hv0 ?_
  rw [hsum']
  refine Finset.sum_eq_zero fun k hk => ?_
  have h1 : E 0 (k + 1) * z' k = 0 := by
    have : E 0 (k + 1) = E 0 (k + 1) * E (k + 1) (k + 1) :=
      (matrixUnit_mul_self hab 0 (k + 1) (k + 1)).symm
    rw [this, mul_assoc, hcoef k hk, mul_zero]
  rw [htdef]
  have : g * (E 0 (k + 1) + E (k + 1) (k + 1)) * z' k
      = g * (E 0 (k + 1) * z' k + E (k + 1) (k + 1) * z' k) := by noncomm_ring
  rw [this, h1, hcoef k hk, add_zero, mul_zero]

end DartLean
