/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import LeanPool.ExpAlpha.SiegelMat
public import LeanPool.ExpAlpha.SiegelK
public import LeanPool.ExpAlpha.RowsDet
public import LeanPool.ExpAlpha.HouseAux

/-!
# Proposition 3.10: construction of the solution P by Siegel's lemma over the number field K.
-/

@[expose] public section

open Polynomial Module NumberField

namespace ExpAlpha

universe u v
variable {K : Type u} [Field K] [NumberField K] {ι : Type*} {γ : Type v} [Fintype ι] [Fintype γ]
variable {d : ℕ}

local notation "φ" => algebraMap (𝓞 K) K

omit [Fintype γ] in
/-- **Siegel's construction.**  `s_j` an integral basis of the graded subspace `Sg`, `γ0` a row set
on which `C(Sg)` is faithfully represented.  If `|γ0| T < d (H+1)` there is `ξ ≠ 0` with bounded
house such that `P = polyOf (gOf s H ξ) H` is nonzero and all forms `L_A` vanish to order `T`. -/
theorem siegel_solution [Finite γ] (ω : ι → K) (Cm : Matrix γ ι K) (Sg : Submodule K (ι → K))
    (hSg : IsGraded ω Sg) (D : 𝓞 K) (ωI : ι → 𝓞 K) (CI : Matrix γ ι (𝓞 K))
    (hωI : ∀ a, φ (ωI a) = φ D * ω a) (hCI : ∀ A a, φ (CI A a) = Cm A a) (hD : φ D ≠ 0)
    (s : Fin d → ι → 𝓞 K) (hsmem : ∀ j, (fun a => φ (s j a)) ∈ Sg)
    (hsli : ∀ t : Fin d → K, (∀ a, ∑ j, t j * φ (s j a) = 0) → t = 0)
    (γ0 : Finset γ) (hγ0 : ∀ y ∈ Sg.map Cm.mulVecLin, (∀ A ∈ γ0, y A = 0) → y = 0) :
    ∃ c0 : ℝ, 1 ≤ c0 ∧ ∀ (H T : ℕ) (A : ℝ), 0 < γ0.card * T → γ0.card * T < d * (H + 1) → 1 ≤ A →
      (∀ r c, house (φ (sMat D ωI CI s H T γ0 r c)) ≤ A) →
      ∃ ξ : Fin d × Fin (H + 1) → 𝓞 K,
        (∀ l, house (φ (ξ l)) ≤ c0 * (c0 * ((d * (H + 1) : ℕ) : ℝ) * A)
          ^ (((γ0.card * T : ℕ) : ℝ) / (((d * (H + 1) : ℕ) : ℝ) - ((γ0.card * T : ℕ) : ℝ)))) ∧
        polyOf φ (gOf s H ξ) H ≠ 0 ∧
        ∀ A', (fun a => Cm A' a) ∈ vanishG ω (polyOf φ (gOf s H ξ) H) 0 T := by
  classical
  obtain ⟨c0, hc0, hS⟩ := siegelK.{u, v, 0} K
  refine ⟨c0, hc0, ?_⟩
  intro H T A hp hpq hA1 hA
  have hcα : Fintype.card (γ0 × Fin T) = γ0.card * T := by simp
  have hcβ : Fintype.card (Fin d × Fin (H + 1)) = d * (H + 1) := by simp
  obtain ⟨ξ, hξ0, hmul, hb⟩ := hS (γ0 × Fin T) (Fin d × Fin (H + 1)) (sMat D ωI CI s H T γ0) A
    (by rw [hcα]; exact hp) (by rw [hcα, hcβ]; exact hpq) hA1 hA
  refine ⟨ξ, ?_, ?_, ?_⟩
  · intro l
    have h := hb l
    rw [hcα, hcβ] at h
    exact h
  · intro hP0
    apply hξ0
    have hk : ∀ k : Fin (H + 1), (fun j => φ (ξ (j, k))) = 0 := by
      intro k
      apply hsli
      intro a
      have h1 := coeff_polyOf φ (gOf s H ξ) H (gOf_zero s H ξ) a k.val
      rw [hP0] at h1
      simp only [Pi.zero_apply, Polynomial.coeff_zero] at h1
      have hk0 : (k.val.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2 : φ (gOf s H ξ a k.val) = 0 := by
        rcases div_eq_zero_iff.mp h1.symm with h | h
        · exact h
        · exact absurd h hk0
      rw [gOf_fin, map_sum] at h2
      refine Eq.trans ?_ h2
      apply Finset.sum_congr rfl
      intro j _
      rw [map_mul, mul_comm]
    funext l
    obtain ⟨j, k⟩ := l
    have h3 : φ (ξ (j, k)) = 0 := congrFun (hk k) j
    apply NumberField.RingOfIntegers.coe_injective
    change φ (ξ (j, k)) = φ 0
    rw [map_zero]
    exact h3
  · have hPcoef : ∀ k, (fun a => (polyOf φ (gOf s H ξ) H a).coeff k) ∈ Sg := by
      intro k
      have e : (fun a => (polyOf φ (gOf s H ξ) H a).coeff k)
          = fun a => φ (gOf s H ξ a k) / (k.factorial : K) :=
        funext (fun a => coeff_polyOf φ _ H (gOf_zero s H ξ) a k)
      rw [e]
      by_cases hk : k < H + 1
      · have e2 : (fun a => φ (gOf s H ξ a k) / (k.factorial : K))
            = ∑ j, (φ (ξ (j, ⟨k, hk⟩)) / (k.factorial : K)) • (fun a => φ (s j a)) := by
          funext a
          have h1 : gOf s H ξ a k = ∑ j, s j a * ξ (j, ⟨k, hk⟩) := gOf_fin s H ξ a ⟨k, hk⟩
          rw [h1, map_sum, Finset.sum_div, Finset.sum_apply]
          apply Finset.sum_congr rfl
          intro j _
          rw [map_mul]
          simp only [Pi.smul_apply, smul_eq_mul]
          ring
        rw [e2]
        exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (hsmem j))
      · have e2 : (fun a => φ (gOf s H ξ a k) / (k.factorial : K)) = 0 := by
          funext a
          simp [gOf_zero s H ξ a k (by omega)]
        rw [e2]
        exact Submodule.zero_mem _
    apply rows_of_subrows ω _ Cm Sg hSg hPcoef γ0 hγ0 T
    intro A' hA'
    rw [mem_vanishG_iff_dvd, PowerSeries.X_pow_dvd_iff]
    intro m hm
    have h1 : φ ((sMat D ωI CI s H T γ0).mulVec ξ (⟨A', hA'⟩, ⟨m, hm⟩))
        = (m.factorial : K) * (φ D) ^ m * PowerSeries.coeff m
            (gps ω (polyOf φ (gOf s H ξ) H) (fun a => Cm A' a) 0) :=
      mulVec_sMat φ ω Cm D ωI CI hωI hCI s H T γ0 ξ (⟨A', hA'⟩, ⟨m, hm⟩)
    rw [hmul] at h1
    simp only [Pi.zero_apply, map_zero] at h1
    have hm0 : ((m.factorial : K) * (φ D) ^ m) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)) (pow_ne_zero m hD)
    exact (mul_eq_zero.mp h1.symm).resolve_left hm0

omit [Fintype γ] in
/-- the entries of the Siegel matrix have house at most `2^T hD^H |ι| Cc Cs R1^T` -/
theorem house_sMat_le (D : 𝓞 K) (ωI : ι → 𝓞 K) (CI : Matrix γ ι (𝓞 K)) (s : Fin d → ι → 𝓞 K)
    (H T : ℕ) (γ0 : Finset γ) (hD Cc Cs R1 : ℝ) (hD1 : 1 ≤ hD) (hDb : house (φ D) ≤ hD)
    (hCc0 : 0 ≤ Cc) (hCs0 : 0 ≤ Cs) (hCc : ∀ A a, house (φ (CI A a)) ≤ Cc)
    (hCs : ∀ j a, house (φ (s j a)) ≤ Cs) (hR : ∀ a, house (φ (ωI a)) ≤ R1) (hR1 : 1 ≤ R1)
    (r : γ0 × Fin T) (c : Fin d × Fin (H + 1)) :
    house (φ (sMat D ωI CI s H T γ0 r c))
      ≤ 2 ^ T * hD ^ H * ((Fintype.card ι : ℝ) * (Cc * Cs * R1 ^ T)) := by
  classical
  change house (φ (((r.2.val.choose c.2.val : ℕ) : 𝓞 K) * D ^ c.2.val *
    ∑ a, CI (r.1 : γ) a * s c.1 a * (ωI a) ^ (r.2.val - c.2.val))) ≤ _
  rw [map_mul, map_mul, map_natCast, map_pow, map_sum]
  have hm : r.2.val < T := r.2.isLt
  have hk : c.2.val < H + 1 := c.2.isLt
  have hR0 : (0 : ℝ) ≤ R1 := by linarith
  have hD0 : (0 : ℝ) ≤ hD := by linarith
  have hchoose : ((r.2.val.choose c.2.val : ℕ) : ℝ) ≤ 2 ^ T := by
    have h : r.2.val.choose c.2.val ≤ 2 ^ T :=
      (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) hm.le)
    exact_mod_cast h
  have hpow : house ((φ D) ^ c.2.val) ≤ hD ^ H := by
    rw [house_pow]
    exact (pow_le_pow_left₀ (house_nonneg _) hDb _).trans (pow_le_pow_right₀ hD1 (by omega))
  have h1 : house (((r.2.val.choose c.2.val : ℕ) : K) * (φ D) ^ c.2.val) ≤ 2 ^ T * hD ^ H :=
    (house_natCast_mul_le _ _).trans
      (mul_le_mul hchoose hpow (house_nonneg _) (pow_nonneg (by norm_num) _))
  have ht : ∀ a ∈ (Finset.univ : Finset ι),
      house (φ (CI (r.1 : γ) a * s c.1 a * (ωI a) ^ (r.2.val - c.2.val))) ≤ Cc * Cs * R1 ^ T := by
    intro a _
    rw [map_mul, map_mul, map_pow]
    have e1 := house_mul_le (φ (CI (r.1 : γ) a) * φ (s c.1 a)) (φ (ωI a) ^ (r.2.val - c.2.val))
    have e2 := house_mul_le (φ (CI (r.1 : γ) a)) (φ (s c.1 a))
    have e3 : house (φ (ωI a) ^ (r.2.val - c.2.val)) ≤ R1 ^ T := by
      rw [house_pow]
      exact (pow_le_pow_left₀ (house_nonneg _) (hR a) _).trans (pow_le_pow_right₀ hR1 (by omega))
    have e4 : house (φ (CI (r.1 : γ) a)) * house (φ (s c.1 a)) ≤ Cc * Cs :=
      mul_le_mul (hCc _ _) (hCs _ _) (house_nonneg _) hCc0
    exact e1.trans (mul_le_mul (e2.trans e4) e3 (house_nonneg _) (mul_nonneg hCc0 hCs0))
  have h2 : house (∑ a, φ (CI (r.1 : γ) a * s c.1 a * (ωI a) ^ (r.2.val - c.2.val)))
      ≤ (Fintype.card ι : ℝ) * (Cc * Cs * R1 ^ T) := by
    refine (house_sum_le_sum_house _ _).trans ?_
    refine (Finset.sum_le_sum ht).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (house_mul_le _ _).trans (mul_le_mul h1 h2 (house_nonneg _)
    (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg hD0 _)))

end ExpAlpha
