/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Lift.Split
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.Real.Sqrt

/-! # Bounding the largest rational denominator on the last graph -/

@[expose] public section

namespace Chowla.Lift

open Finset

variable {α : Type*} {d b : ℕ} {a : α → ℚ} {V : Finset α}
  {E : Edges α} {P : Finset ℕ} {R A t η Q : ℝ}

/-- Number of labelled edges, cast to the reals for the density estimates. -/
noncomputable def countEdges (E : Edges α) (S T : Finset α) : ℝ :=
  ((∑ x ∈ S, ∑ y ∈ T, (E x y).card : ℕ) : ℝ)

theorem count_rows [DecidableEq α] (E : Edges α) (S T : Finset α) :
    countEdges E S T = ∑ x ∈ S, ((row E T x).card : ℝ) := by
  simp only [countEdges, Nat.cast_sum, row_card]

/-- The upper bound used for the rational part of the last graph.
The constants in this formulation already absorb the local multiplicity
of the positions and an upper bound for the mass of the ambient vertex set. -/
def TwistedMix (E : Edges α) (V : Finset α) (P : Finset ℕ) (d : ℕ)
    (R η A : ℝ) : Prop :=
  ∀ b : ℕ, 0 < b → (b : ℝ) ≤ R → ∀ S ⊆ V, ∀ (f : α → ZMod b) (E' : Edges α),
    (∀ i ∈ S, IsUnit (f i)) →
    (∀ x ∈ S, ∀ y ∈ S, ∀ ⦃p q : ℕ⦄, (p, q) ∈ E' x y →
      (p, q) ∈ E x y ∧ p.Coprime b ∧ q.Coprime b ∧
      f y * (p : ZMod b) ^ d = f x * (q : ZMod b) ^ d) →
    countEdges E' S S ≤ (η + A / Real.sqrt b) * S.card * (P.card : ℝ) ^ 2

/-- Keep the edges whose two labels are coprime to the denominator. -/
def clean (E : Edges α) (b : ℕ) : Edges α :=
  fun x y => (E x y).filter (fun z => z.1.Coprime b ∧ z.2.Coprime b)

@[simp] theorem mem_clean {x y : α} {p q : ℕ} :
    (p, q) ∈ clean E b x y ↔ (p, q) ∈ E x y ∧ p.Coprime b ∧ q.Coprime b := by
  simp [clean]

theorem few_factors (hb : 0 < b) : 2 ^ b.primeFactors.card ≤ b := by
  calc
    2 ^ b.primeFactors.card = ∏ _ ∈ b.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ b.primeFactors, p :=
      prod_le_prod (fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le)
    _ ≤ b := Nat.le_of_dvd hb (Nat.prod_primeFactors_dvd b)

/-- Delete both prime labels dividing b. Each surviving row loses at most
twice the number of prime factors of b times the size of the prime set. -/
theorem clean_cost [DecidableEq α] (hE : Labelling E P) (hb : 0 < b) (x : α) :
    (row E V x).card ≤ (row (clean E b) V x).card +
      (b.primeFactors.card + b.primeFactors.card) * P.card := by
  have sub : row (clean E b) V x ⊆ row E V x := by
    rintro ⟨y, p, q⟩ hz
    exact mem_row.mpr ⟨(mem_row.mp hz).1, (mem_clean.mp (mem_row.mp hz).2).1⟩
  rw [← card_sdiff_add_card_eq_card sub, Nat.add_comm]
  apply Nat.add_le_add_left
  have h := hE.delete_cost V x b.primeFactors b.primeFactors false
    (row E V x \ row (clean E b) V x) sdiff_subset
  simp only [Bool.toNat_false, Nat.add_zero] at h
  refine h ?_
  rintro ⟨y, p, q⟩ hz
  obtain ⟨he, hn⟩ := mem_sdiff.mp hz
  obtain ⟨hy, hxy⟩ := mem_row.mp he
  obtain ⟨hp, hq⟩ := hE.labels hxy
  have pp := hE.primes _ hp
  have pq := hE.primes _ hq
  by_cases hpb : p ∣ b
  · exact .inl (Nat.mem_primeFactors.mpr ⟨pp, hpb, hb.ne'⟩)
  by_cases hqb : q ∣ b
  · exact .inr (.inl (Nat.mem_primeFactors.mpr ⟨pq, hqb, hb.ne'⟩))
  exact (hn (mem_row.mpr ⟨hy, mem_clean.mpr ⟨hxy, pp.coprime_iff_not_dvd.mpr hpb,
    pq.coprime_iff_not_dvd.mpr hqb⟩⟩)).elim

/-- All maximal denominator vertices form a closed set for the cleaned edges. -/
theorem row_max [DecidableEq α] (he : ExactEdges E V a d) (hb : ∀ y ∈ V, (a y).den ≤ b)
    {x : α} (hx : x ∈ V) (hxb : (a x).den = b) :
    row (clean E b) (V.filter fun y => (a y).den = b) x = row (clean E b) V x := by
  ext ⟨y, p, q⟩
  rw [mem_row, mem_row, mem_filter, mem_clean]
  constructor
  · exact fun h => ⟨h.1.1, h.2⟩
  · rintro ⟨hy, hxy, hp, hq⟩
    have hd := he.transfer hx hy hxy (by rw [hxb]; exact hq)
    rw [hxb] at hd
    exact ⟨⟨hy, le_antisymm (hb y hy) (Nat.le_of_dvd (a y).den_pos hd)⟩, hxy, hp, hq⟩

theorem ExactEdges.max_bound [DecidableEq α]
    (h : ExactEdges E V a d) (hE : Labelling E P)
    (hv : V.Nonempty) (hp : 0 < P.card) (ht : 0 < t)
    (hdeg : ∀ x ∈ V, t * (P.card : ℝ) ^ 2 ≤ (row E V x).card)
    (hR : ∀ x ∈ V, ((a x).den : ℝ) ≤ R)
    (hfac : ∀ b : ℕ, 0 < b → (b : ℝ) ≤ R →
      2 * (b.primeFactors.card : ℝ) ≤ (t / 4) * P.card)
    (hmix : TwistedMix E V P d R η A) (hη : η ≤ t / 4) :
    ∀ x ∈ V, ((a x).den : ℝ) ≤ (2 * A / t) ^ 2 := by
  obtain ⟨x, hx, hmax⟩ := exists_max_image V (fun x => (a x).den) hv
  let b := (a x).den
  have hb : 0 < b := (a x).den_pos
  have hb' : (b : ℝ) ≤ R := hR x hx
  let S := V.filter fun y => (a y).den = b
  have hS : S.Nonempty := ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
  have hm := hmix b hb hb' S (filter_subset _ _) (fun y => ((a y).num : ZMod b))
    (clean E b) (fun i hi => by
      have hden : (a i).den = b := (mem_filter.mp hi).2
      rw [← hden]
      exact Near.num_unit _)
    (by
      intro i hi j hj p q he
      obtain ⟨hi, hbi⟩ := mem_filter.mp hi
      obtain ⟨hj, hbj⟩ := mem_filter.mp hj
      obtain ⟨he, hp, hq⟩ := mem_clean.mp he
      exact ⟨he, hp, hq, h.edge_congr hi hj he hbi hbj⟩)
  have hl : 3 * t / 4 * (S.card : ℝ) * (P.card : ℝ) ^ 2 ≤ countEdges (clean E b) S S := by
    rw [count_rows, mul_right_comm _ (S.card : ℝ), mul_comm _ (S.card : ℝ),
      ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum ?_
    intro y hy
    obtain ⟨hy, hby⟩ := mem_filter.mp hy
    rw [show row (clean E b) S y = _ from row_max h hmax hy hby]
    have hc : ((row E V y).card : ℝ) ≤ (row (clean E b) V y).card +
        (b.primeFactors.card + (b.primeFactors.card : ℝ)) * P.card :=
      by exact_mod_cast clean_cost (V := V) hE hb y
    linarith [hdeg y hy, mul_le_mul_of_nonneg_right (hfac b hb hb') (Nat.cast_nonneg P.card)]
  have hS' : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hS
  have hle := le_of_mul_le_mul_right
    (le_of_mul_le_mul_right (hl.trans hm) (by positivity)) hS'
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hr : Real.sqrt b ≤ 2 * A / t := by
    have h0 : t / 2 ≤ A / Real.sqrt b := by linarith
    have h1 := (le_div_iff₀ (Real.sqrt_pos.mpr hb0)).mp h0
    exact (le_div_iff₀ ht).mpr (by linarith)
  intro y hy
  have hsmall : ((a y).den : ℝ) ≤ b := Nat.cast_le.mpr (hmax y hy)
  exact hsmall.trans ((Real.sq_sqrt hb0.le).symm.le.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hr 2))

/-- Once all denominators are below the prime band, they agree along every edge. -/
theorem ExactEdges.equal_den (h : ExactEdges E V a d) (hE : Labelling E P)
    (hl : ∀ p ∈ P, Q ≤ (p : ℝ))
    (hsmall : ∀ x ∈ V, ((a x).den : ℝ) < Q)
    {x y : α} (hx : x ∈ V) (hy : y ∈ V) {p q : ℕ} (he : (p, q) ∈ E x y) :
    (a x).den = (a y).den := by
  have hcop : ∀ p ∈ P, ∀ x ∈ V, p.Coprime (a x).den := by
    intro p hp x hx
    apply (hE.primes p hp).coprime_iff_not_dvd.mpr
    intro hd
    exact (hsmall x hx).not_ge ((hl p hp).trans (Nat.cast_le.mpr
      (Nat.le_of_dvd (a x).den_pos hd)))
  obtain ⟨hp, hq⟩ := hE.labels he
  refine Nat.dvd_antisymm (h.transfer hx hy he (hcop q hq x hx)) ?_
  have hh := (h hx hy he).neg
  rw [neg_sub, ← Nat.cast_pow, ← Nat.cast_pow] at hh
  exact Near.den_dvd hh ((hcop p hp y hy).pow_left _)

end Chowla.Lift
