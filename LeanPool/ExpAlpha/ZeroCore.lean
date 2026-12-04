/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import LeanPool.ExpAlpha.WronskianGen
public import LeanPool.ExpAlpha.Perp
public import Mathlib.Algebra.Order.Star.Rat

/-!
# The zero estimate in core form (paper, Lemma 3.8 + Lemma 3.4 => first half of Proposition 3.12).
-/

@[expose] public section

open Polynomial Module

namespace ExpAlpha
variable {K : Type*} [Field K] [CharZero K] {ι γ : Type*} [Fintype ι] [Fintype γ]

open Classical in
/-- a subspace of `K^ι` is graded (by the exponents `ω`) if it is stable under the projections
onto the coordinates with a given exponent -/
def IsGraded (ω : ι → K) (S : Submodule K (ι → K)) : Prop :=
  ∀ v ∈ S, ∀ u : K, (fun a => if ω a = u then v a else 0) ∈ S

omit [CharZero K] in
theorem relSub_graded (ω : ι → K) (P : ι → K[X]) : IsGraded ω (relSub ω P) := by
  classical
  intro κ hκ u u'
  by_cases h : u' = u
  · subst h
    refine Eq.trans ?_ (hκ u')
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : ω a = u' <;> simp [ha]
  · apply Finset.sum_eq_zero
    intro a _
    by_cases ha : ω a = u'
    · simp [ha, h]
    · simp [ha]

omit [CharZero K] in
theorem perp_graded (ω : ι → K) (N : Submodule K (ι → K)) (hN : IsGraded ω N) :
    IsGraded ω (perp N) := by
  classical
  intro v hv u
  rw [mem_perp] at hv ⊢
  intro κ hκ
  refine Eq.trans ?_ (hv _ (hN κ hκ u))
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : ω a = u <;> simp [ha]

omit [CharZero K] [Fintype ι] in
theorem rowSp_le_of_rows (Cm : Matrix γ ι K) (V : Submodule K (ι → K))
    (hrows : ∀ A, (fun a => Cm A a) ∈ V) : rowSp Cm ≤ V := by
  classical
  rintro v ⟨lam, rfl⟩
  have h : Cm.transpose.mulVecLin lam = ∑ A, lam A • (fun a => Cm A a) := by
    funext a
    rw [Matrix.mulVecLin_apply, Finset.sum_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro A _
    ring
  rw [h]
  exact Submodule.sum_mem _ (fun A _ => Submodule.smul_mem _ _ (hrows A))

/-- **Zero estimate, core form.**  `P_a exp(ω_a x)` a family with `deg P_a ≤ H`; the forms
`L_A = ∑_a C_{A,a} P_a exp(ω_a x)` vanish to order `T ≥ (μ - ε) H` at `0`, where every graded
subspace has slope `≤ μ`.  Then a combination of the functions vanishing at `x0 ≠ 0` to order
`M0 ≥ ε |γ| H + |γ| |ι| + |ι| + 1` is a linear relation among the functions. -/
theorem zero_estimate_core (ω : ι → K) (P : ι → K[X]) (H : ℕ) (hdeg : ∀ a, (P a).natDegree ≤ H)
    (Cm : Matrix γ ι K) (T : ℕ) (hrows : ∀ A, (fun a => Cm A a) ∈ vanishG ω P 0 T)
    (μ ε : ℚ) (hε : 0 ≤ ε)
    (hslope : ∀ S : Submodule K (ι → K), IsGraded ω S →
      (finrank K S : ℚ) ≤ μ * finrank K (S.map Cm.mulVecLin))
    (hT : (μ - ε) * H ≤ T) (x0 : K) (hx0 : x0 ≠ 0) (M0 : ℕ)
    (hM0 : ε * Fintype.card γ * H + Fintype.card γ * Fintype.card ι + Fintype.card ι + 1
      ≤ (M0 : ℚ)) :
    vanishG ω P x0 M0 ≤ relSub ω P := by
  classical
  have h1 := perp_finrank (relSub ω P)
  have h2 := perp_map_finrank Cm (relSub ω P)
  have hsl := hslope (perp (relSub ω P)) (perp_graded ω _ (relSub_graded ω P))
  have hle : rowSp Cm ⊔ relSub ω P ≤ vanishG ω P 0 T :=
    sup_le (rowSp_le_of_rows Cm _ hrows) (relSub_le_vanishG ω P 0 T)
  have h3 := Submodule.finrank_mono hle
  have h4 := Submodule.finrank_mono (relSub_le_vanishG ω P 0 T)
  have h5 : finrank K ((perp (relSub ω P)).map Cm.mulVecLin) ≤ Fintype.card γ := by
    have h := Submodule.finrank_le ((perp (relSub ω P)).map Cm.mulVecLin)
    rw [Module.finrank_fintype_fun_eq_card] at h
    exact h
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = finrank K (relSub ω P) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = finrank K (perp (relSub ω P)) := ⟨_, rfl⟩
  obtain ⟨eL, heL⟩ : ∃ eL : ℕ, eL = finrank K ((perp (relSub ω P)).map Cm.mulVecLin) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = finrank K (vanishG ω P 0 T) - r := ⟨_, rfl⟩
  rw [← hr, ← hd] at h1
  rw [← hr, ← heL] at h2
  rw [← hd, ← heL] at hsl
  rw [← hr] at h4
  rw [← heL] at h5
  have hgen := wronskian_lemma_gen ω P H hdeg T d e (by rw [← hr]; omega) (by rw [← hr]; omega)
  have heLe : eL ≤ e := by omega
  have hdι : d ≤ Fintype.card ι := by omega
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = T - (d - 1) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = d * H - e * t := ⟨_, rfl⟩
  -- arithmetic in ℚ
  have A1 : (d : ℚ) * H ≤ μ * eL * H := mul_le_mul_of_nonneg_right hsl (Nat.cast_nonneg H)
  have A2 : (eL : ℚ) * ((μ - ε) * H) ≤ eL * T := mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg eL)
  have htq : (T : ℚ) ≤ t + ((d - 1 : ℕ) : ℚ) := by
    have h : T ≤ t + (d - 1) := by omega
    exact_mod_cast h
  have A3 : (eL : ℚ) * T ≤ eL * (t + ((d - 1 : ℕ) : ℚ)) :=
    mul_le_mul_of_nonneg_left htq (Nat.cast_nonneg eL)
  have heLeq : (eL : ℚ) ≤ e := by exact_mod_cast heLe
  have A4 : (eL : ℚ) * t ≤ e * t := mul_le_mul_of_nonneg_right heLeq (Nat.cast_nonneg t)
  have P1 : (0 : ℚ) ≤ ε * eL * H :=
    mul_nonneg (mul_nonneg hε (Nat.cast_nonneg eL)) (Nat.cast_nonneg H)
  have P2 : (0 : ℚ) ≤ eL * ((d - 1 : ℕ) : ℚ) := mul_nonneg (Nat.cast_nonneg eL) (Nat.cast_nonneg _)
  have hXq : (X : ℚ) ≤ ε * eL * H + eL * ((d - 1 : ℕ) : ℚ) := by
    by_cases hc : e * t ≤ d * H
    · have hXc : (X : ℚ) = d * H - e * t := by
        rw [hX, Nat.cast_sub hc, Nat.cast_mul, Nat.cast_mul]
      rw [hXc]
      linarith
    · have hX0 : X = 0 := by omega
      rw [hX0, Nat.cast_zero]
      linarith
  have heLγ : (eL : ℚ) ≤ Fintype.card γ := by exact_mod_cast h5
  have B1 : ε * eL * H ≤ ε * Fintype.card γ * H :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left heLγ hε) (Nat.cast_nonneg H)
  have hd1 : ((d - 1 : ℕ) : ℚ) ≤ Fintype.card ι := by
    have h : d - 1 ≤ Fintype.card ι := by omega
    exact_mod_cast h
  have B2 : (eL : ℚ) * ((d - 1 : ℕ) : ℚ) ≤ Fintype.card γ * Fintype.card ι :=
    mul_le_mul heLγ hd1 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hN1q : ((X + (d - 1) + 1 : ℕ) : ℚ) ≤ M0 := by
    push_cast
    linarith
  have hN1 : X + (d - 1) + 1 ≤ M0 := by exact_mod_cast hN1q
  rw [hX, ht] at hN1
  intro lam hlam
  apply hgen.2 x0 hx0
  intro m hm
  exact hlam m (lt_of_lt_of_le hm hN1)

end ExpAlpha
