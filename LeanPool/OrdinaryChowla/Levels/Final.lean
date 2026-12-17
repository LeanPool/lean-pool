/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Levels.Application
public import LeanPool.OrdinaryChowla.Levels.Cross

/-! # Applying the finite walk to aligned blocks

This file packages §§A.17–18 at the natural block lengths. The only
analytic hypotheses of Partition.last_length are the raising estimate
and a sliding estimate for each pair of single bands. Tests are words
in the closed convex hull of a fixed family of atoms on each block.
-/

@[expose] public section
noncomputable section

/-! ## Averaging and selecting disjoint prime bands in §A.17

The same exact identity handles selection in the first prime range and
the upper bound on averaging over the second range.
-/

section

open Function
open scoped ComplexConjugate

namespace Chowla.Levels.Harmonic
open Band

variable {ι : Type*}

/-- A decomposition with positive reciprocal mass in each band. -/
structure Partition (A : Finset ℕ) (s : Finset ι) (P : ι → Finset ℕ) : Prop where
  nonempty : s.Nonempty
  disjoint : Set.PairwiseDisjoint (↑s) P
  cover : s.biUnion P = A
  positive : ∀ i ∈ s, 0 < mass (P i)

/-- Harmonic pairing after inserting one normalized prime-divisor mark. -/
def marked (P : Finset ℕ) (f : ℕ → ℝ) (a : ℕ → ℂ) : ℂ :=
  ip (fun n => ((f n * mark P n : ℝ) : ℂ)) a

namespace Partition

variable {A : Finset ℕ} {s : Finset ι} {P : ι → Finset ℕ}
variable (H : Partition A s P)
include H

theorem mass_eq : mass A = ∑ i ∈ s, mass (P i) := by
  unfold mass
  rw [← H.cover, Finset.sum_biUnion H.disjoint]

theorem mass_positive : 0 < mass A := by
  rw [H.mass_eq]
  exact Finset.sum_pos H.positive H.nonempty

theorem mark_eq (n : ℕ) :
    mass A * mark A n = ∑ i ∈ s, mass (P i) * mark (P i) n := by
  unfold mark
  rw [← mul_assoc, mul_inv_cancel₀ H.mass_positive.ne', one_mul, ← H.cover,
    Finset.sum_biUnion H.disjoint]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← mul_assoc, mul_inv_cancel₀ (H.positive i hi).ne', one_mul]

theorem marked_eq (f : ℕ → ℝ) {a : ℕ → ℂ} (ha : HasFiniteSupport a) :
    (mass A : ℂ) * marked A f a = ∑ i ∈ s, (mass (P i) : ℂ) * marked (P i) f a := by
  classical
  let S := (show (support a).Finite from ha).toFinset
  have hs (n : ℕ) (hn : n ∉ S) : a n = 0 := by simpa [S] using hn
  have hf (R : Finset ℕ) : marked R f a =
      ∑ n ∈ S, ((f n * mark R n : ℝ) : ℂ) * conj (a n) / (n : ℂ) :=
    tsum_eq_sum fun n hn => by simp [hs n hn]
  simp_rw [hf, Finset.mul_sum]
  rw [Finset.sum_comm (s := s)]
  refine Finset.sum_congr rfl fun n _ => ?_
  have he := congrArg Complex.ofReal (H.mark_eq n)
  simp only [Complex.ofReal_mul, Complex.ofReal_sum] at he
  calc
    _ = (f n : ℂ) * ((mass A : ℂ) * mark A n) * conj (a n) / (n : ℂ) := by push_cast; ring
    _ = _ := by
      rw [he, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      ring

/-- Selection of a single band whenever the merged real pairing is large. -/
theorem select (f : ℕ → ℝ) {a : ℕ → ℂ} (ha : HasFiniteSupport a) {u : ℝ}
    (hu : u ≤ (marked A f a).re) : ∃ i ∈ s, u ≤ (marked (P i) f a).re := by
  by_contra! hn
  have he := congrArg Complex.re (H.marked_eq f ha)
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] at he
  have hb : mass A * u ≤ ∑ i ∈ s, mass (P i) * (marked (P i) f a).re :=
    (mul_le_mul_of_nonneg_left hu H.mass_positive.le).trans_eq he
  rw [H.mass_eq, Finset.sum_mul] at hb
  exact (not_lt_of_ge hb) (Finset.sum_lt_sum_of_nonempty H.nonempty
    fun i hi => mul_lt_mul_of_pos_left (hn i hi) (H.positive i hi))

/-- An upper bound uniform over the bands passes to their merged pairing. -/
theorem merge (f : ℕ → ℝ) {a : ℕ → ℂ} (ha : HasFiniteSupport a) {u : ℝ}
    (hu : ∀ i ∈ s, ‖marked (P i) f a‖ ≤ u) : ‖marked A f a‖ ≤ u := by
  apply le_of_mul_le_mul_left _ H.mass_positive
  calc
    _ = ‖(mass A : ℂ) * marked A f a‖ := by
      rw [norm_mul, Complex.norm_of_nonneg H.mass_positive.le]
    _ ≤ ∑ i ∈ s, ‖(mass (P i) : ℂ) * marked (P i) f a‖ := by
      rw [H.marked_eq f ha]
      exact norm_sum_le _ _
    _ ≤ ∑ i ∈ s, mass (P i) * u := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [norm_mul, Complex.norm_of_nonneg (H.positive i hi).le]
      exact mul_le_mul_of_nonneg_left (hu i hi) (H.positive i hi).le
    _ = _ := by rw [H.mass_eq, Finset.sum_mul]

omit H in
private theorem marked_F (Q P : Finset ℕ) (j : ℕ) (a : ℕ → ℂ) :
    marked Q (fun n => L n * ν P j n) a =
      ip (fun n => (F P (mark Q) j n : ℂ)) a := by
  unfold marked F
  congr 1
  funext n
  push_cast
  ring

/-- The averaging step at the terminal level with the repeated first-band mark. -/
theorem merge_terminal (Q : Finset ℕ) (J : ℕ) {a : ℕ → ℂ}
    (ha : HasFiniteSupport a) {u : ℝ}
    (hu : ∀ i ∈ s, ‖ip (fun n => (F Q (mark (P i)) J n : ℂ)) a‖ ≤ u) :
    ‖ip (fun n => (F Q (mark A) J n : ℂ)) a‖ ≤ u := by
  rw [← marked_F]
  apply H.merge _ ha
  intro i hi
  rw [marked_F]
  exact hu i hi

/-- Contradict the initial merged-band pairing before any band is selected.
The costs on upper blocks and the lower edges can vary with the band. -/
theorem initial {Q : Finset ℕ} {cost : ι → Cost} {B : ι → ℝ} {J : ℕ} {Z δ z R C : ℝ}
    (hcost : ∀ i ∈ s, CostRules (cost i) (P i))
    (hrange : ∀ i ∈ s, Ranges (P i) Q Z (B i) δ)
    (hlocal : ∀ i ∈ s, LocalEstimates (cost i) (P i) Q J Z (B i) δ z R C)
    (hJ : 2 ≤ J) (hδ : (100000 * (J : ℝ) ^ 3) ^ 2 ≤ 1 / δ)
    (hz : z = (1 / δ) ^ 100) (hR : z ≤ R) (hC : C ≤ 1 / δ)
    {d : ℕ → ℂ} (hd : InWindow Z 2 d) (hk : ∀ i ∈ s, cost i 1 1 d) :
    (ip (fun n => ((L n * mark A n * mark Q n : ℝ) : ℂ)) d).re < δ / 2 := by
  by_contra! hv
  have hsel : δ / 2 ≤ (marked A (fun n => L n * mark Q n) d).re := by
    convert hv using 3
    unfold marked
    congr 1
    funext n
    push_cast
    ring
  obtain ⟨i, hi, hb⟩ := H.select _ hd.finite hsel
  exact (not_lt_of_ge hb)
    ((hlocal i hi).initial_re (hcost i hi) (hrange i hi) hJ hδ hz hR hC hd (hk i hi))

end Partition
end Chowla.Levels.Harmonic

end

namespace Chowla.Levels.Harmonic
open Band

/-- The §A.5 estimate with lower block length H B^j and support centered
at Z B^j. The index j here starts at zero, so the walk level is j+1. -/
def Raising (W : Waves) (P : Finset ℕ) (J H B : ℕ) (Z δ z : ℝ) : Prop :=
  ∀ (j : ℕ), j + 1 < J → ∀ {r k : ℝ} {a : Word},
    1 ≤ r → r ≤ 3 → 1 ≤ k → k ≤ Real.exp (Real.sqrt z) →
    InWindow (Z * (B : ℝ) ^ j) r a → W.Aligned (H * B ^ j) k a →
    ∃ c : Word, InWindow (Z * (B : ℝ) ^ (j + 1)) (r + 2 * δ ^ 10) c ∧
      W.Aligned (H * B ^ (j + 1)) (2 * k) c ∧
      |size c ^ 2 - size (U P a) ^ 2| +
      ‖ip a (U P c) - ((size (U P a) ^ 2 : ℝ) : ℂ)‖ +
      max 0 (size (U P c) ^ 2 - size (U P a) ^ 2) ≤ Real.exp (-z / 2)

/-- A single-band §A.16 bound after passing to aligned tests and harmonic
weights. The integer J counts all first-band primes, with repetitions. -/
def Terminal (W : Waves) (P Q : Finset ℕ) (J H B : ℕ) (Z z R C : ℝ) : Prop :=
  ∀ {r k : ℝ} {a : Word}, 1 ≤ r → r ≤ 3 → 1 ≤ k → k ≤ Real.exp (Real.sqrt z) →
    InWindow (Z * (B : ℝ) ^ (J - 1)) r a → W.Aligned (H * B ^ (J - 1)) k a →
    ‖ip (fun n => (F P (mark Q) J n : ℂ)) a‖ ≤ C * Real.exp (-Real.sqrt R)

variable {ι κ : Type*} {A Q : Finset ℕ} {s : Finset ι} {t : Finset κ}
variable {P : ι → Finset ℕ} {Qs : κ → Finset ℕ}
variable {W : Waves} {J H : ℕ} {Z δ z R C : ℝ}

theorem Partition.localEstimates (hQ : Partition Q t Qs)
    {D : Finset ℕ} {B : ℕ} (hB : 0 < B) (hJ : 2 ≤ J)
    (hraise : Raising W D J H B Z δ z)
    (hend : ∀ l ∈ t, Terminal W D (Qs l) J H B Z z R C) :
    LocalEstimates (W.levelCost H B) D Q J Z B δ z R C where
  raise := by
    intro j r k a hj hj' hr hr' hk hk' ha hka
    cases j with
    | zero => omega
    | succ j =>
      have hb : 0 < (B : ℝ) := by exact_mod_cast hB
      rw [center_succ hb] at ha
      rw [center_succ hb]
      exact hraise j hj' hr hr' hk hk' ha hka
  terminal := by
    intro r k a hr hr' hk hk' ha hka _
    have hb : 0 < (B : ℝ) := by exact_mod_cast hB
    have hsub : J - 1 + 1 = J := Nat.sub_add_cancel (by omega)
    have hc : center Z B J = Z * (B : ℝ) ^ (J - 1) := by
      conv_lhs => rw [← hsub]
      rw [center_succ hb]
    have hc' : W.Aligned (H * B ^ (J - 1)) k a := by
      rw [← hsub] at hka
      exact hka
    rw [hc] at ha
    exact hQ.merge_terminal D J ha.finite fun l hl => hend l hl hr hr' hk hk' ha hc'

theorem Partition.band_subset (h : Partition A s P) {i : ι} (hi : i ∈ s) : P i ⊆ A := by
  rw [← h.cover]
  exact fun p hp => Finset.mem_biUnion.mpr ⟨i, hi, hp⟩

theorem Partition.band_nonempty (h : Partition A s P) {i : ι} (hi : i ∈ s) :
    (P i).Nonempty := by
  have hm := h.positive i hi
  by_contra he
  simp [Finset.not_nonempty_iff_eq_empty.mp he, mass] at hm

/-- The marked test at the last length cannot have a large real pairing.
The two partitions may be unequal in cardinality, mass, and index type. -/
theorem Partition.initial_aligned (hfirst : Partition A s P) (hsecond : Partition Q t Qs)
    {B : ι → ℕ} (hH : 0 < H) (hZ : 0 < Z)
    (hA : ∀ p ∈ A, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q)
    (hdis : Disjoint A Q) (hmass : 2 ≤ mass Q)
    (hB : ∀ i ∈ s, 0 < B i)
    (hband : ∀ i ∈ s, ∀ p ∈ P i, (B i : ℝ) ≤ p ∧ (p : ℝ) ≤ (B i : ℝ) * (2 : ℝ) ^ (δ ^ 10))
    (hraise : ∀ i ∈ s, Raising W (P i) J H (B i) Z δ z)
    (hend : ∀ i ∈ s, ∀ l ∈ t, Terminal W (P i) (Qs l) J H (B i) Z z R C)
    (hJ : 2 ≤ J) (hδ : (100000 * (J : ℝ) ^ 3) ^ 2 ≤ 1 / δ)
    (hz : z = (1 / δ) ^ 100) (hR : z ≤ R) (hC : C ≤ 1 / δ)
    {d : Word} (hd : InWindow Z 2 d) (hk : W.Aligned H 1 d) :
    (ip (fun n => ((L n * mark A n * mark Q n : ℝ) : ℂ)) d).re < δ / 2 := by
  have hlarge : Large J (1 / δ) := ⟨hJ, hδ⟩
  have hpos : 0 < δ := by
    simpa only [schedule, one_div, inv_inv] using hlarge.regular.delta_pos
  have hsmall : δ ≤ 1 / 200 := by
    simpa only [schedule, one_div, inv_inv] using hlarge.regular.delta_small
  have he : (2 : ℝ) ^ (δ ^ 10) ≤ 2 := by
    have hpow : δ ^ 10 ≤ 1 := pow_le_one₀ hpos.le (by linarith)
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hpow
  have hp (i : ι) (hi : i ∈ s) (p : ℕ) (hp : p ∈ P i) : Nat.Prime p :=
    hA p (hfirst.band_subset hi hp)
  refine hfirst.initial (Q := Q) (cost := fun i => W.levelCost H (B i))
    (B := fun i => (B i : ℝ)) ?_ ?_
    (fun i hi => hsecond.localEstimates (hB i hi) hJ (hraise i hi) (hend i hi))
    hJ hδ hz hR hC hd ?_
  · intro i hi
    refine W.levelCost_rules hH (hB i hi) (hp i hi) (hfirst.band_nonempty hi) ?_
    intro p hmem
    have hupper := (hband i hi p hmem).2.trans
      (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
    rw [mul_comm] at hupper
    exact_mod_cast hupper
  · intro i hi
    exact ⟨hp i hi, hQ, Disjoint.mono_left (hfirst.band_subset hi) hdis, hmass,
      hZ, by exact_mod_cast hB i hi, hband i hi⟩
  · intro i hi
    simpa only [Waves.levelCost, pow_zero, mul_one] using hk

/-- Convert the sliding estimate on individual waves into the terminal
bound for every admissible aligned test, including the full cost loss. -/
theorem terminal_of_sliding {D E : Finset ℕ} {B : ℕ} {ε : ℝ}
    (hH : 0 < H) (hB : 0 < B)
    (hY : 32 * (↑(H * B ^ (J - 1)) : ℝ) ≤ Z * (B : ℝ) ^ (J - 1))
    (he : 0 ≤ ε) (hε : 384 * Real.exp (Real.sqrt z) * ε ≤ C * Real.exp (-Real.sqrt R))
    (hs : Sliding.Estimate W (fun n => (F D (mark E) J n : ℂ))
      (Z * (B : ℝ) ^ (J - 1)) (3 * (H * B ^ (J - 1))) ε) :
    Terminal W D E J H B Z z R C := by
  intro r k a _ hr _ hk ha hka
  exact (hs.aligned (by positivity) hY he hka hr ha).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by norm_num)) he).trans hε)

/-- A uniform power saving in the first band absorbs the exponential
cost and gives the required high-level decay. -/
theorem terminal_of_power {D E : Finset ℕ} {B : ℕ} {η : ℝ}
    (hH : 0 < H) (hB : 0 < B) (hZ : 32 * (H : ℝ) ≤ Z) (hC : 0 ≤ C)
    (hR : z ≤ R) (hp : 2 * Real.sqrt R ≤ η * Real.log (B : ℝ))
    (hs : Sliding.Estimate W (fun n => (F D (mark E) J n : ℂ))
      (Z * (B : ℝ) ^ (J - 1)) (3 * (H * B ^ (J - 1))) (C * (B : ℝ) ^ (-η))) :
    Terminal W D E J H B Z z R (384 * C) := by
  have hb : 0 < (B : ℝ) := by exact_mod_cast hB
  refine @terminal_of_sliding W J H Z z R (384 * C) D E B (C * (B : ℝ) ^ (-η))
    hH hB ?_ (by positivity) ?_ hs
  · push_cast
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hZ (by positivity)
  · have he : Real.sqrt z + Real.log (B : ℝ) * -η ≤ -Real.sqrt R := by
      linarith [Real.sqrt_le_sqrt hR]
    rw [Real.rpow_def_of_pos hb]
    calc
      _ = 384 * C * Real.exp (Real.sqrt z + Real.log (B : ℝ) * -η) := by
        rw [Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)

/-- Finite contradiction at the last length. The hypotheses on the
marked sequence are sliding bounds for single waves on dyadic ranges.
There are no convex-hull, partial-summation or terminal-bound assumptions. -/
theorem Partition.last_length (hfirst : Partition A s P) (hsecond : Partition Q t Qs)
    {B : ι → ℕ} {η : ℝ} (hH : 0 < H) (hZ : 32 * (H : ℝ) ≤ Z)
    (hA : ∀ p ∈ A, Nat.Prime p) (hQ : ∀ q ∈ Q, Nat.Prime q)
    (hdis : Disjoint A Q) (hmass : 2 ≤ mass Q)
    (hB : ∀ i ∈ s, 0 < B i)
    (hband : ∀ i ∈ s, ∀ p ∈ P i, (B i : ℝ) ≤ p ∧ (p : ℝ) ≤ (B i : ℝ) * (2 : ℝ) ^ (δ ^ 10))
    (hraise : ∀ i ∈ s, Raising W (P i) J H (B i) Z δ z)
    (hslide : ∀ i ∈ s, ∀ l ∈ t, Sliding.Estimate W
      (fun n => (F (P i) (mark (Qs l)) J n : ℂ))
      (Z * (B i : ℝ) ^ (J - 1)) (3 * (H * B i ^ (J - 1))) (C * (B i : ℝ) ^ (-η)))
    (hJ : 2 ≤ J) (hδ : (100000 * (J : ℝ) ^ 3) ^ 2 ≤ 1 / δ)
    (hz : z = (1 / δ) ^ 100) (hR : z ≤ R)
    (hC : 0 ≤ C) (hc : 384 * C ≤ 1 / δ)
    (hp : ∀ i ∈ s, 2 * Real.sqrt R ≤ η * Real.log (B i : ℝ)) :
    best W (fun n => ((L n * mark A n * mark Q n : ℝ) : ℂ)) Z H 2 < δ := by
  have hy : 0 < Z := lt_of_lt_of_le (by positivity) hZ
  have hlarge : Large J (1 / δ) := ⟨hJ, hδ⟩
  have hpos : 0 < δ := by
    simpa only [schedule, one_div, inv_inv] using hlarge.regular.delta_pos
  refine lt_of_le_of_lt (best_le ?_) (show δ / 2 < δ by linarith)
  intro d hd hk
  exact (hfirst.initial_aligned hsecond hH hy hA hQ hdis hmass hB hband hraise
    (fun i hi l hl => terminal_of_power hH (hB i hi) hZ hC hR (hp i hi) (hslide i hi l hl))
    hJ hδ hz hR hc hd hk).le

end Chowla.Levels.Harmonic
