/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import LeanPool.ExpAlpha.ThmA5a
public import LeanPool.ExpAlpha.Measure
public import LeanPool.ExpAlpha.ThmA3

/-!
# Theorem A: μ(e^α) ≤ d · n(α), and the corollary μ(e^α) ≤ d (d+1).
-/

@[expose] public section

open Polynomial Module NumberField

namespace ExpAlpha

/-- `E_k(1)`: the `k`-th elementary symmetric function of `exp(α_j)` -/
noncomputable def Ek (p : ℚ[X]) (k : ℕ) : ℂ := ((p.aroots ℂ).map Complex.exp).esymm k

/-- relations among the coefficient vectors give the same relations among the `E_k(1)` -/
theorem Ek_eq_sum (p : ℚ[X]) (hp : Irreducible p) {n : ℕ} (idx : Fin n → ℕ) (lamk : Fin n → ℚ)
    (k : ℕ) (h : cvec p k = ∑ i, lamk i • cvec p (idx i)) :
    Ek p k = ∑ i, (lamk i : ℂ) * Ek p (idx i) := by
  classical
  have τ0 : p.SplittingField →+* ℂ := Classical.arbitrary _
  unfold Ek
  rw [← theta_eq p hp τ0 k]
  have hc : ∀ β : BK p, ((Multiset.count (β : p.SplittingField) (Mk p k) : ℕ) : ℂ)
      = ∑ i, (lamk i : ℂ) * ((Multiset.count (β : p.SplittingField) (Mk p (idx i)) : ℕ) : ℂ) := by
    intro β
    have h1 := congrFun h β
    rw [Finset.sum_apply] at h1
    have h2 := congrArg (fun r : ℚ => (r : ℂ)) h1
    simp only [cvec, Pi.smul_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul,
      Rat.cast_natCast] at h2
    exact h2
  simp only [hc, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← theta_eq p hp τ0 (idx i), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro β _
  ring

/-- `L ∏_j (q e^{α_j} - p) = ∑_i y_i θ_i` -/
theorem W_eq (p0 : ℚ[X]) (hp : Irreducible p0) {n : ℕ} (idx : Fin n → Fin (p0.natDegree + 1))
    (lam : Fin (p0.natDegree + 1) → Fin n → ℚ)
    (hlam : ∀ k : Fin (p0.natDegree + 1), cvec p0 k = ∑ i, lam k i • cvec p0 (idx i))
    (L : ℕ) (z : Fin (p0.natDegree + 1) → Fin n → ℤ)
    (hz : ∀ k i, (z k i : ℚ) = (L : ℚ) * lam k i) (p : ℤ) (q : ℕ) :
    (L : ℂ) * ((p0.aroots ℂ).map (fun a => (q : ℂ) * Complex.exp a - (p : ℂ))).prod
      = ∑ i, ((∑ k : Fin (p0.natDegree + 1),
          ((q : ℤ) ^ (k : ℕ) * (-p) ^ (p0.natDegree - (k : ℕ))) * z k i : ℤ) : ℂ)
            * Ek p0 (idx i) := by
  classical
  have h1 : ((p0.aroots ℂ).map (fun a => (q : ℂ) * Complex.exp a - (p : ℂ))).prod
      = (((p0.aroots ℂ).map Complex.exp).map (fun u => (q : ℂ) * u - (p : ℂ))).prod :=
    congrArg Multiset.prod
      (Multiset.map_map (fun u => (q : ℂ) * u - (p : ℂ)) Complex.exp (p0.aroots ℂ)).symm
  have hE : ∀ k : Fin (p0.natDegree + 1),
      ((p0.aroots ℂ).map Complex.exp).esymm (k : ℕ) = ∑ i, (lam k i : ℂ) * Ek p0 (idx i) :=
    fun k => Ek_eq_sum p0 hp (fun i => (idx i : ℕ)) (lam k) k (hlam k)
  have hzc : ∀ k i, ((z k i : ℤ) : ℂ) = (L : ℂ) * (lam k i : ℂ) := by
    intro k i
    have h := congrArg (fun r : ℚ => (r : ℂ)) (hz k i)
    simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] at h
    exact h
  rw [h1, prod_linear_eq_sum_esymm, Multiset.card_map, card_aroots_complex, Finset.sum_range,
    Finset.mul_sum]
  simp only [hE, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [hzc k i]
  ring

/-- the integer vector `y` is nonzero when `p ≠ q` -/
theorem y_ne_zero (p0 : ℚ[X]) {n : ℕ} (idx : Fin n → Fin (p0.natDegree + 1))
    (lam : Fin (p0.natDegree + 1) → Fin n → ℚ)
    (hlam : ∀ k : Fin (p0.natDegree + 1), cvec p0 k = ∑ i, lam k i • cvec p0 (idx i))
    (L : ℕ) (hL : 0 < L) (z : Fin (p0.natDegree + 1) → Fin n → ℤ)
    (hz : ∀ k i, (z k i : ℚ) = (L : ℚ) * lam k i) (p : ℤ) (q : ℕ) (hpq : p ≠ (q : ℤ)) :
    (fun i => ∑ k : Fin (p0.natDegree + 1),
      ((q : ℤ) ^ (k : ℕ) * (-p) ^ (p0.natDegree - (k : ℕ))) * z k i) ≠ 0 := by
  classical
  intro hy
  have hyi : ∀ i, ∑ k : Fin (p0.natDegree + 1),
      ((q : ℚ) ^ (k : ℕ) * (-(p : ℚ)) ^ (p0.natDegree - (k : ℕ))) * lam k i = 0 := by
    intro i
    have h1 : (∑ k : Fin (p0.natDegree + 1),
        ((q : ℤ) ^ (k : ℕ) * (-p) ^ (p0.natDegree - (k : ℕ))) * z k i) = 0 := congrFun hy i
    have h2 : ((∑ k : Fin (p0.natDegree + 1),
        ((q : ℤ) ^ (k : ℕ) * (-p) ^ (p0.natDegree - (k : ℕ))) * z k i : ℤ) : ℚ) = 0 := by
      rw [h1, Int.cast_zero]
    push_cast at h2
    have h3 : (L : ℚ) * ∑ k : Fin (p0.natDegree + 1),
        ((q : ℚ) ^ (k : ℕ) * (-(p : ℚ)) ^ (p0.natDegree - (k : ℕ))) * lam k i = 0 := by
      rw [Finset.mul_sum]
      refine Eq.trans ?_ h2
      apply Finset.sum_congr rfl
      intro k _
      rw [hz k i]
      ring
    exact (mul_eq_zero.mp h3).resolve_left (Nat.cast_ne_zero.mpr hL.ne')
  have hvec : ∑ k : Fin (p0.natDegree + 1),
      ((q : ℚ) ^ (k : ℕ) * (-(p : ℚ)) ^ (p0.natDegree - (k : ℕ))) • cvec p0 k = 0 := by
    have h1 : ∀ k : Fin (p0.natDegree + 1),
        ((q : ℚ) ^ (k : ℕ) * (-(p : ℚ)) ^ (p0.natDegree - (k : ℕ))) • cvec p0 k
          = ∑ i, (((q : ℚ) ^ (k : ℕ) * (-(p : ℚ)) ^ (p0.natDegree - (k : ℕ))) * lam k i)
              • cvec p0 (idx i) := by
      intro k
      conv_lhs => rw [hlam k]
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_smul]
    rw [Finset.sum_congr rfl (fun k _ => h1 k), Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    rw [← Finset.sum_smul, hyi i, zero_smul]
  have h5 := congrArg (fun f : BK p0 → ℚ => ∑ β, f β) hvec
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    Finset.sum_const_zero] at h5
  rw [Finset.sum_comm] at h5
  have h6 : ∑ k : Fin (p0.natDegree + 1),
      ((q : ℚ) ^ (k : ℕ) * (-(p : ℚ)) ^ (p0.natDegree - (k : ℕ)))
        * ((p0.natDegree.choose (k : ℕ) : ℕ) : ℚ) = 0 := by
    refine Eq.trans ?_ h5
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.mul_sum, sum_cvec]
  have h7 : ((q : ℚ) + (-(p : ℚ))) ^ p0.natDegree = 0 := by
    rw [add_pow, Finset.sum_range]
    exact h6
  have h8 : (q : ℚ) + (-(p : ℚ)) = 0 := eq_zero_of_pow_eq_zero h7
  apply hpq
  have h9 : (p : ℚ) = (q : ℚ) := by linarith
  exact_mod_cast h9

section main
variable (α : ℝ)

local notation "Pα" => minpoly ℚ α
local notation "dα" => Polynomial.natDegree (minpoly ℚ α)
local notation "Kα" => Polynomial.SplittingField (minpoly ℚ α)

/-- the measure of linear independence for an independent subfamily of the `E_k(1)` -/
theorem measure_Ek (hα : IsIntegral ℚ α) (ε1 : ℝ) (hε1 : 0 < ε1) :
    ∃ (n : ℕ) (idx : Fin n → Fin (dα + 1)) (lam : Fin (dα + 1) → Fin n → ℚ),
      n = nA α ∧ 1 ≤ n ∧
      (∀ k : Fin (dα + 1), cvec Pα k = ∑ i, lam k i • cvec Pα (idx i)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ x : Fin n → ℤ, x ≠ 0 → ∀ X : ℝ, 1 ≤ X → (∀ i, |(x i : ℝ)| ≤ X) →
        C * X ^ (-((n : ℝ) - 1 + ε1)) ≤ ‖∑ i, (x i : ℂ) * Ek Pα (idx i)‖ := by
  classical
  have hP : Irreducible Pα := minpoly.irreducible hα
  obtain ⟨n, idx, hli, hn, hlam⟩ :=
    exists_indep_subfamily (fun k : Fin (dα + 1) => cvec Pα k)
  choose lam hlam using hlam
  have hlam' : ∀ k : Fin (dα + 1), cvec Pα k = ∑ i, lam k i • cvec Pα (idx i) := hlam
  have hE0 : Ek Pα 0 = 1 := Multiset.esymm_zero _
  have hEsum := Ek_eq_sum Pα hP (fun i => (idx i : ℕ)) (lam 0) ((0 : Fin (dα + 1)) : ℕ) (hlam' 0)
  have h00 : ((0 : Fin (dα + 1)) : ℕ) = 0 := Fin.val_zero _
  rw [h00, hE0] at hEsum
  have hn1 : 1 ≤ n := by
    by_contra h
    have hn0 : n = 0 := by omega
    subst hn0
    simp at hEsum
  have hθ0 : ∃ i0, Ek Pα (idx i0) ≠ 0 := by
    by_contra h
    have h' : ∀ i, Ek Pα (idx i) = 0 := fun i => not_not.mp (fun hne => h ⟨i, hne⟩)
    rw [Finset.sum_eq_zero (fun i _ => by rw [h' i, mul_zero])] at hEsum
    exact one_ne_zero hEsum
  obtain ⟨i0, hi0⟩ := hθ0
  refine ⟨n, idx, lam, hn, hn1, hlam', ?_⟩
  by_cases hn2 : 2 ≤ n
  · obtain ⟨D, hD, hDint⟩ := exists_denominator Pα
    have hbIex : ∀ β : BK Pα, ∃ y : 𝓞 Kα,
        algebraMap (𝓞 Kα) Kα y = (D : Kα) * (β : Kα) := fun β =>
      (IsIntegralClosure.isIntegral_iff (A := 𝓞 Kα)).mp (hDint β β.property)
    choose bI hbI using hbIex
    exact measure_theorem (K := Kα) (𝔅 := BK Pα) hn2 bI D hD (fun β => (β : Kα))
      (fun β => (hbI β).symm) Subtype.val_injective
      (fun i β => ((Multiset.count (β : Kα) (Mk Pα (idx i)) : ℕ) : 𝓞 Kα))
      (fun v hv => indep_over_field (fun i => cvec Pα (idx i)) hli v (fun β => by
        refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) (hv β)
        change v i * (((Multiset.count (β : Kα) (Mk Pα (idx i)) : ℕ) : ℚ) : Kα)
          = v i * algebraMap (𝓞 Kα) Kα (((Multiset.count (β : Kα) (Mk Pα (idx i)) : ℕ) : 𝓞 Kα))
        rw [Rat.cast_natCast, map_natCast]))
      (fun i => Ek Pα (idx i))
      (fun τ i => by
        change ∑ β : BK Pα, τ (algebraMap (𝓞 Kα) Kα
            (((Multiset.count (β : Kα) (Mk Pα (idx i)) : ℕ) : 𝓞 Kα))) * Complex.exp (τ (β : Kα))
          = (((Pα).aroots ℂ).map Complex.exp).esymm (idx i)
        rw [← theta_eq Pα hP τ (idx i)]
        apply Finset.sum_congr rfl
        intro β _
        rw [map_natCast, map_natCast])
      i0 hi0 ε1 hε1
  · have hn1' : n = 1 := by omega
    subst hn1'
    have h0 : Ek Pα (idx 0) ≠ 0 := by
      have e : i0 = 0 := Fin.eq_zero i0
      rw [← e]
      exact hi0
    exact measure_one (fun i => Ek Pα (idx i)) h0 ε1 hε1

/-- bound for `∏_j (q e^{α_j} - p)` -/
theorem W_bound (hα : IsIntegral ℚ α) (p : ℤ) (q : ℕ) (X : ℝ) (hX0 : 0 ≤ X)
    (hpX : |(p : ℝ)| ≤ X) (hqX : (q : ℝ) ≤ X) :
    ‖(((Pα).aroots ℂ).map (fun a => (q : ℂ) * Complex.exp a - (p : ℂ))).prod‖
      ≤ |(q : ℝ) * Real.exp α - (p : ℝ)|
        * (X * (1 + (((Pα).aroots ℂ).map (fun a => ‖Complex.exp a‖)).sum)) ^ (dα - 1) := by
  classical
  obtain ⟨rest, hrest⟩ := Multiset.exists_cons_of_mem (mem_aroots_complex α hα)
  have hcard : Multiset.card rest = dα - 1 := by
    have h := card_aroots_complex Pα
    rw [hrest, Multiset.card_cons] at h
    omega
  have hsum0 : ∀ x ∈ ((Pα).aroots ℂ).map (fun a => ‖Complex.exp a‖), 0 ≤ x := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx
    exact norm_nonneg _
  obtain ⟨U1, hU1⟩ : ∃ U1 : ℝ,
      U1 = 1 + (((Pα).aroots ℂ).map (fun a => ‖Complex.exp a‖)).sum := ⟨_, rfl⟩
  rw [← hU1]
  have hU1pos : 0 ≤ U1 := by
    rw [hU1]
    have := Multiset.sum_nonneg hsum0
    linarith
  have hterm : ∀ a ∈ (Pα).aroots ℂ, ‖(q : ℂ) * Complex.exp a - (p : ℂ)‖ ≤ X * U1 := by
    intro a ha
    have h1 : ‖Complex.exp a‖ ≤ (((Pα).aroots ℂ).map (fun a => ‖Complex.exp a‖)).sum :=
      le_sum_of_mem _ hsum0 _ (Multiset.mem_map_of_mem _ ha)
    have h2 : ‖(q : ℂ) * Complex.exp a - (p : ℂ)‖ ≤ (q : ℝ) * ‖Complex.exp a‖ + |(p : ℝ)| := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_natCast, Complex.norm_intCast]
    have h3 : (q : ℝ) * ‖Complex.exp a‖ ≤ X * ‖Complex.exp a‖ :=
      mul_le_mul_of_nonneg_right hqX (norm_nonneg _)
    have h4 := mul_le_mul_of_nonneg_left h1 hX0
    rw [hU1]
    linarith
  rw [hrest, Multiset.map_cons, Multiset.prod_cons, norm_mul]
  have e1 : ‖(q : ℂ) * Complex.exp (α : ℂ) - (p : ℂ)‖ = |(q : ℝ) * Real.exp α - (p : ℝ)| := by
    have e : (q : ℂ) * Complex.exp (α : ℂ) - (p : ℂ)
        = (((q : ℝ) * Real.exp α - (p : ℝ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_natCast,
        Complex.ofReal_intCast]
    rw [e, Complex.norm_real, Real.norm_eq_abs]
  rw [e1]
  have h4 : ‖(rest.map (fun a => (q : ℂ) * Complex.exp a - (p : ℂ))).prod‖
      ≤ (X * U1) ^ (Multiset.card (rest.map (fun a => (q : ℂ) * Complex.exp a - (p : ℂ)))) :=
    norm_multiset_prod_le _ (X * U1) (mul_nonneg hX0 hU1pos) (by
      intro y hy
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hy
      apply hterm a
      rw [hrest]
      exact Multiset.mem_cons_of_mem ha)
  rw [Multiset.card_map, hcard] at h4
  exact mul_le_mul_of_nonneg_left h4 (abs_nonneg _)

/-- **Theorem A.**  For real algebraic `α ≠ 0` of degree `d`:  `μ(e^α) ≤ d · n(α)`, i.e. for every
`ε > 0` there is `c > 0` with `c / q^(d n(α) + ε) ≤ |e^α - p/q|` for all integers `p`, `q ≥ 1`. -/
theorem theoremA (hα : IsIntegral ℚ α) (hα0 : α ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : ℤ) (q : ℕ), 0 < q →
      c / (q : ℝ) ^ ((((dα * nA α : ℕ)) : ℝ) + ε) ≤ |Real.exp α - (p : ℝ) / (q : ℝ)| := by
  classical
  have hP : Irreducible Pα := minpoly.irreducible hα
  have hd1 : 1 ≤ dα := minpoly.natDegree_pos hα
  have hdr : (0 : ℝ) < (dα : ℝ) := by exact_mod_cast hd1
  obtain ⟨n, idx, lam, hn, hn1, hlam, C, hC, hmeas⟩ :=
    measure_Ek α hα (ε / (dα : ℝ)) (div_pos hε hdr)
  obtain ⟨L, hL, hzex⟩ := exists_common_den lam
  choose z hz using hzex
  obtain ⟨U1, hU1⟩ : ∃ U1 : ℝ,
      U1 = 1 + (((Pα).aroots ℂ).map (fun a => ‖Complex.exp a‖)).sum := ⟨_, rfl⟩
  have hU11 : 1 ≤ U1 := by
    rw [hU1]
    have h : 0 ≤ (((Pα).aroots ℂ).map (fun a => ‖Complex.exp a‖)).sum :=
      Multiset.sum_nonneg (by
        intro x hx
        obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx
        exact norm_nonneg _)
    linarith
  obtain ⟨Cz, hCz⟩ : ∃ Cz : ℝ, Cz = 1 + ∑ k, ∑ i, |(z k i : ℝ)| := ⟨_, rfl⟩
  have hCzs : 0 ≤ ∑ k, ∑ i, |(z k i : ℝ)| :=
    Finset.sum_nonneg (fun k _ => Finset.sum_nonneg (fun i _ => abs_nonneg _))
  have hCz1 : 1 ≤ Cz := by
    rw [hCz]
    linarith
  have hexp : 0 < Real.exp α := Real.exp_pos α
  have hC31 : 1 ≤ Real.exp α + 1 := by linarith
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  obtain ⟨c2, hc2, hfin⟩ := final_arith dα n hd1 ε hε hn1 C Cz (L : ℝ) U1 (Real.exp α + 1)
    hC hCz1 hL1 hU11 hC31
  have hg0 : 0 < |Real.exp α - 1| := by
    apply abs_pos.mpr
    intro h
    exact hα0 ((Real.exp_eq_one_iff α).mp (by linarith))
  have hc0 : 0 < min (min c2 |Real.exp α - 1|) 1 := lt_min (lt_min hc2 hg0) one_pos
  refine ⟨min (min c2 |Real.exp α - 1|) 1, hc0, ?_⟩
  intro p q hq
  rw [← hn]
  have hQ1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hQ0 : (0 : ℝ) < (q : ℝ) := by linarith
  have hQne : (q : ℝ) ≠ 0 := hQ0.ne'
  have hexp0 : 0 ≤ (((dα * n : ℕ)) : ℝ) + ε := add_nonneg (Nat.cast_nonneg _) hε.le
  have hQe1 : 1 ≤ (q : ℝ) ^ ((((dα * n : ℕ)) : ℝ) + ε) := Real.one_le_rpow hQ1 hexp0
  have hQe0 : 0 < (q : ℝ) ^ ((((dα * n : ℕ)) : ℝ) + ε) := by linarith
  have hcle : min (min c2 |Real.exp α - 1|) 1 / (q : ℝ) ^ ((((dα * n : ℕ)) : ℝ) + ε)
      ≤ min (min c2 |Real.exp α - 1|) 1 := div_le_self hc0.le hQe1
  by_cases hbig : 1 ≤ |Real.exp α - (p : ℝ) / (q : ℝ)|
  · exact hcle.trans ((min_le_right _ _).trans hbig)
  by_cases hpq : p = (q : ℤ)
  · have e : (p : ℝ) / (q : ℝ) = 1 := by
      rw [hpq]
      push_cast
      exact div_self hQne
    rw [e]
    exact hcle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hsmall : |Real.exp α - (p : ℝ) / (q : ℝ)| < 1 := not_le.mp hbig
  have hpabs : |(p : ℝ)| ≤ (Real.exp α + 1) * (q : ℝ) := by
    have h1 : |(p : ℝ) / (q : ℝ)| ≤ Real.exp α + 1 := by
      have h3 := abs_sub (Real.exp α) (Real.exp α - (p : ℝ) / (q : ℝ))
      have e : Real.exp α - (Real.exp α - (p : ℝ) / (q : ℝ)) = (p : ℝ) / (q : ℝ) := by ring
      rw [e, abs_of_pos hexp] at h3
      linarith
    rw [abs_div, abs_of_pos hQ0] at h1
    have h4 := mul_le_mul_of_nonneg_right h1 hQ0.le
    have e4 : |(p : ℝ)| / (q : ℝ) * (q : ℝ) = |(p : ℝ)| := by
      field_simp
    rw [e4] at h4
    exact h4
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = max |(p : ℝ)| (q : ℝ) := ⟨_, rfl⟩
  have hpX : |(p : ℝ)| ≤ X := by
    rw [hXdef]
    exact le_max_left _ _
  have hqX : (q : ℝ) ≤ X := by
    rw [hXdef]
    exact le_max_right _ _
  have hX1 : 1 ≤ X := hQ1.trans hqX
  have hXQ : X ≤ (Real.exp α + 1) * (q : ℝ) := by
    rw [hXdef]
    exact max_le hpabs (le_mul_of_one_le_left hQ0.le hC31)
  have hy0 := y_ne_zero Pα idx lam hlam L hL z hz p q hpq
  have hsumle : ∀ i, ∑ k, |(z k i : ℝ)| ≤ Cz := by
    intro i
    have h : ∑ k, |(z k i : ℝ)| ≤ ∑ k, ∑ i, |(z k i : ℝ)| :=
      Finset.sum_le_sum (fun k _ => Finset.single_le_sum (f := fun i => |(z k i : ℝ)|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ i))
    rw [hCz]
    linarith
  have hyb : ∀ i, |((∑ k : Fin (dα + 1),
      ((q : ℤ) ^ (k : ℕ) * (-p) ^ (dα - (k : ℕ))) * z k i : ℤ) : ℝ)| ≤ Cz * X ^ dα := by
    intro i
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin (dα + 1))),
        |(q : ℝ) ^ (k : ℕ) * (-(p : ℝ)) ^ (dα - (k : ℕ)) * (z k i : ℝ)|
          ≤ X ^ dα * |(z k i : ℝ)| := by
      intro k _
      rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_of_nonneg hQ0.le]
      have h1 : (q : ℝ) ^ (k : ℕ) ≤ X ^ (k : ℕ) := pow_le_pow_left₀ hQ0.le hqX _
      have h2 : |(p : ℝ)| ^ (dα - (k : ℕ)) ≤ X ^ (dα - (k : ℕ)) :=
        pow_le_pow_left₀ (abs_nonneg _) hpX _
      have h3 : X ^ (k : ℕ) * X ^ (dα - (k : ℕ)) = X ^ dα := by
        rw [← pow_add]
        congr 1
        have := k.isLt
        omega
      rw [← h3]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul h1 h2 (pow_nonneg (abs_nonneg _) _) (pow_nonneg (by linarith) _))
        (abs_nonneg _)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hsumle i) (pow_nonneg (by linarith) _)).trans
      (le_of_eq (mul_comm _ _))
  have hm := hmeas _ hy0 (Cz * X ^ dα)
    (one_le_mul_of_one_le_of_one_le hCz1 (one_le_pow₀ hX1)) hyb
  rw [← W_eq Pα hP idx lam hlam L z hz p q, norm_mul, Complex.norm_natCast] at hm
  have hWb := W_bound α hα p q X (by linarith) hpX hqX
  rw [← hU1] at hWb
  have hG0 : 0 ≤ |(q : ℝ) * Real.exp α - (p : ℝ)| := abs_nonneg _
  have hfinal := hfin (q : ℝ) X |(q : ℝ) * Real.exp α - (p : ℝ)| hQ1 hX1 hXQ hG0
    (hm.trans (mul_le_mul_of_nonneg_left hWb (by linarith)))
  have e6 : Real.exp α - (p : ℝ) / (q : ℝ) = ((q : ℝ) * Real.exp α - (p : ℝ)) / (q : ℝ) := by
    field_simp
  have e5 : |(q : ℝ) * Real.exp α - (p : ℝ)| / (q : ℝ) = |Real.exp α - (p : ℝ) / (q : ℝ)| := by
    rw [e6, abs_div, abs_of_pos hQ0]
  rw [e5] at hfinal
  exact (div_le_div₀ hc2.le ((min_le_left _ _).trans (min_le_left _ _)) hQe0 le_rfl).trans hfinal

/-- Theorem A with any upper bound `m ≥ n(α)` in the exponent -/
theorem theoremA_of_le (α : ℝ) (hα : IsIntegral ℚ α) (hα0 : α ≠ 0) (m : ℕ) (hm : nA α ≤ m)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : ℤ) (q : ℕ), 0 < q →
      c / (q : ℝ) ^ (((((minpoly ℚ α).natDegree * m : ℕ)) : ℝ) + ε)
        ≤ |Real.exp α - (p : ℝ) / (q : ℝ)| := by
  classical
  obtain ⟨c, hc, h⟩ := theoremA α hα hα0 ε hε
  refine ⟨c, hc, ?_⟩
  intro p q hq
  have hQ1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h1 : (minpoly ℚ α).natDegree * nA α ≤ (minpoly ℚ α).natDegree * m :=
    Nat.mul_le_mul_left _ hm
  have h2 : ((((minpoly ℚ α).natDegree * nA α : ℕ)) : ℝ)
      ≤ ((((minpoly ℚ α).natDegree * m : ℕ)) : ℝ) := by exact_mod_cast h1
  have hle : ((((minpoly ℚ α).natDegree * nA α : ℕ)) : ℝ) + ε
      ≤ ((((minpoly ℚ α).natDegree * m : ℕ)) : ℝ) + ε := by linarith
  have hpow : (q : ℝ) ^ (((((minpoly ℚ α).natDegree * nA α : ℕ)) : ℝ) + ε)
      ≤ (q : ℝ) ^ (((((minpoly ℚ α).natDegree * m : ℕ)) : ℝ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le hQ1 hle
  have hpos : 0 < (q : ℝ) ^ (((((minpoly ℚ α).natDegree * nA α : ℕ)) : ℝ) + ε) :=
    Real.rpow_pos_of_pos (by linarith) _
  exact (div_le_div₀ hc.le le_rfl hpos hpow).trans (h p q hq)

theorem nA_le : nA α ≤ dα + 1 := by
  classical
  have h := finrank_range_le_card (R := ℚ) (fun k : Fin (dα + 1) => cvec Pα k)
  rw [Fintype.card_fin] at h
  exact h

/-- The degree-only corollary of Theorem A gives `μ(e^α) ≤ d (d+1)`. -/
theorem theoremA_cor (hα : IsIntegral ℚ α) (hα0 : α ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : ℤ) (q : ℕ), 0 < q →
      c / (q : ℝ) ^ ((((dα * (dα + 1) : ℕ)) : ℝ) + ε) ≤ |Real.exp α - (p : ℝ) / (q : ℝ)| :=
  theoremA_of_le α hα hα0 _ (nA_le α) ε hε

end main

end ExpAlpha
