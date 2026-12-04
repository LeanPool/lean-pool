/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import LeanPool.ExpAlpha.DetBound
public import LeanPool.ExpAlpha.RowSelect
public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar

/-!
# The determinant argument of the measure theorem.
-/

@[expose] public section

open NumberField

namespace ExpAlpha

theorem prod_ite_single {n : ℕ} (j0 : Fin n) (a b : ℝ) :
    ∏ j, (if j = j0 then a else b) = a * b ^ (n - 1) := by
  have h : ∀ j ∈ ({j0}ᶜ : Finset (Fin n)), (if j = j0 then a else b) = b := by
    intro j hj
    exact ite_eq_right (fun h => (Finset.mem_compl.mp hj) (Finset.mem_singleton.mpr h))
  rw [Fintype.prod_eq_mul_prod_compl j0,
        ite_eq_left rfl, Finset.prod_congr rfl h, Finset.prod_const,
    Finset.card_compl, Finset.card_singleton, Fintype.card_fin]

theorem pow_pred_le (Ht : ℝ) (hHt1 : 1 ≤ Ht) (n : ℕ) : Ht ^ (n - 1) ≤ Ht * Ht ^ (n - 2) := by
  by_cases h2 : 2 ≤ n
  · have e : n - 1 = (n - 2) + 1 := by omega
    rw [e, pow_succ, mul_comm]
  · have e1 : n - 1 = 0 := by omega
    have e2 : n - 2 = 0 := by omega
    rw [e1, e2, pow_zero, mul_one]
    exact hHt1

variable {K : Type*} [Field K] [NumberField K]

local notation "φ" => algebraMap (𝓞 K) K

theorem det_argument {n M : ℕ} (hn : 1 ≤ n) (θ : Fin n → ℂ) (i0 : Fin n) (x : Fin n → ℤ)
    (hx : x ≠ 0) (X : ℝ) (hX1 : 1 ≤ X) (hxX : ∀ i, |(x i : ℝ)| ≤ X)
    (q : Fin M → Fin n → 𝓞 K)
    (hq : ∀ u : Fin n → K, (∀ m, ∑ i, u i * φ (q m i) = 0) → u = 0)
    (Ht Sm : ℝ) (hHt1 : 1 ≤ Ht) (hSm0 : 0 ≤ Sm)
    (hHt : ∀ m i, house (φ (q m i)) ≤ Ht)
    (hSm : ∀ (τ : K →+* ℂ) m, ‖∑ i, τ (φ (q m i)) * θ i‖ ≤ Sm) :
    ‖θ i0‖ ≤ (n.factorial : ℝ) *
      (‖∑ i, (x i : ℂ) * θ i‖ * Ht ^ (n - 1) + X * Sm * Ht ^ (n - 2)) := by
  have hx' : (fun i => ((x i : ℤ) : K)) ≠ 0 := by
    intro h
    apply hx
    funext i
    have h1 : ((x i : ℤ) : K) = 0 := congrFun h i
    exact Int.cast_eq_zero.mp h1
  obtain ⟨F, hdet, hFx, hFq⟩ :=
    exists_det_ne_zero hn (fun i => ((x i : ℤ) : K)) hx' (fun m i => φ (q m i)) hq
  choose mm hmm using hFq
  have hent : ∀ j i, ∃ z : 𝓞 K, F j i = φ z := by
    intro j i
    by_cases h : (j : ℕ) = n - 1
    · refine ⟨((x i : ℤ) : 𝓞 K), ?_⟩
      rw [hFx j h]
      simp
    · exact ⟨q (mm j h) i, by rw [hmm j h]⟩
  choose FI hFI using hent
  have hdetI : F.det = φ (Matrix.det (Matrix.of FI)) := by
    rw [RingHom.map_det]
    congr 1
    ext j i
    simp [hFI]
  have hint : IsIntegral ℤ F.det := by
    rw [hdetI]
    exact RingOfIntegers.isIntegral_coe _
  have hh := house_eq_sup' F.det
  obtain ⟨τ, _, hτ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun φ' : K →+* ℂ => ‖φ' F.det‖₊)
  rw [hτ] at hh
  have h1τ : 1 ≤ ‖τ F.det‖ := by
    have h1 := one_le_house_of_isIntegral hint hdet
    rw [hh] at h1
    simpa using h1
  have hdetc : (F.map τ).det = τ F.det := (RingHom.map_det τ F).symm
  have hcr : (F.map τ).det * θ i0
      = ((F.map τ).updateCol i0 ((F.map τ).mulVec θ)).det := by
    have hc : (F.map τ).cramer ((F.map τ).mulVec θ) = (F.map τ).det • θ := by
      rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul]
      funext i
      simp [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply]
    have h2 := congrFun hc i0
    rw [Matrix.cramer_apply] at h2
    rw [h2]
    simp
  have hv : ∀ j, ((F.map τ).mulVec θ) j = ∑ i', (F.map τ) j i' * θ i' := fun j => rfl
  have hrow_last : ∀ j : Fin n, (j : ℕ) = n - 1 → ∀ i, (F.map τ) j i = (x i : ℂ) := by
    intro j h i
    simp [Matrix.map_apply, hFx j h]
  have hrow_other : ∀ (j : Fin n) (h : (j : ℕ) ≠ n - 1) (i : Fin n),
      (F.map τ) j i = τ (φ (q (mm j h) i)) := by
    intro j h i
    simp [Matrix.map_apply, hmm j h]
  have hXpos : (0 : ℝ) < X := by linarith
  have hHtpos : (0 : ℝ) < Ht := by linarith
  have hX0 : X ≠ 0 := hXpos.ne'
  have hHt0 : Ht ≠ 0 := hHtpos.ne'
  have ha0 : 0 ≤ ‖∑ i, (x i : ℂ) * θ i‖ := norm_nonneg _
  have hκa : ‖∑ i, (x i : ℂ) * θ i‖ / X ≤ max (‖∑ i, (x i : ℂ) * θ i‖ / X) (Sm / Ht) :=
    le_max_left _ _
  have hκs : Sm / Ht ≤ max (‖∑ i, (x i : ℂ) * θ i‖ / X) (Sm / Ht) := le_max_right _ _
  have hκ0 : 0 ≤ max (‖∑ i, (x i : ℂ) * θ i‖ / X) (Sm / Ht) :=
    (div_nonneg ha0 hXpos.le).trans hκa
  have hentry : ∀ j i, ‖((F.map τ).updateCol i0 ((F.map τ).mulVec θ)) j i‖
      ≤ (if j = (⟨n - 1, by omega⟩ : Fin n) then X else Ht)
        * (if i = i0 then max (‖∑ i, (x i : ℂ) * θ i‖ / X) (Sm / Ht) else 1) := by
    intro j i
    rw [Matrix.updateCol_apply]
    by_cases hi : i = i0
    · rw [ite_eq_left hi, ite_eq_left hi]
      by_cases hj : j = (⟨n - 1, by omega⟩ : Fin n)
      · have hj' : (j : ℕ) = n - 1 := by rw [hj]
        rw [ite_eq_left hj, hv, Finset.sum_congr rfl (fun i' _ => by rw [hrow_last j hj' i'])]
        have e : ‖∑ i, (x i : ℂ) * θ i‖ = X * (‖∑ i, (x i : ℂ) * θ i‖ / X) := by
          field_simp
        calc ‖∑ i, (x i : ℂ) * θ i‖ = X * (‖∑ i, (x i : ℂ) * θ i‖ / X) := e
          _ ≤ X * max (‖∑ i, (x i : ℂ) * θ i‖ / X) (Sm / Ht) :=
              mul_le_mul_of_nonneg_left hκa hXpos.le
      · have hj' : (j : ℕ) ≠ n - 1 := fun h => hj (Fin.ext h)
        rw [ite_eq_right hj, hv, Finset.sum_congr rfl (fun i' _ => by rw [hrow_other j hj' i'])]
        have e : Sm = Ht * (Sm / Ht) := by
          field_simp
        calc ‖∑ i', τ (φ (q (mm j hj') i')) * θ i'‖ ≤ Sm := hSm τ (mm j hj')
          _ = Ht * (Sm / Ht) := e
          _ ≤ Ht * max (‖∑ i, (x i : ℂ) * θ i‖ / X) (Sm / Ht) :=
              mul_le_mul_of_nonneg_left hκs hHtpos.le
    · rw [ite_eq_right hi, ite_eq_right hi, mul_one]
      by_cases hj : j = (⟨n - 1, by omega⟩ : Fin n)
      · have hj' : (j : ℕ) = n - 1 := by rw [hj]
        rw [ite_eq_left hj, hrow_last j hj' i, Complex.norm_intCast]
        exact hxX i
      · have hj' : (j : ℕ) ≠ n - 1 := fun h => hj (Fin.ext h)
        rw [ite_eq_right hj, hrow_other j hj' i]
        exact (norm_embedding_le_house _ τ).trans (hHt _ _)
  have hmain : X * Ht ^ (n - 1) * max (‖∑ i, (x i : ℂ) * θ i‖ / X) (Sm / Ht)
      ≤ ‖∑ i, (x i : ℂ) * θ i‖ * Ht ^ (n - 1) + X * Sm * Ht ^ (n - 2) := by
    have hmax : max (‖∑ i, (x i : ℂ) * θ i‖ / X) (Sm / Ht)
        ≤ ‖∑ i, (x i : ℂ) * θ i‖ / X + Sm / Ht :=
      max_le (le_add_of_nonneg_right (div_nonneg hSm0 hHtpos.le))
        (le_add_of_nonneg_left (div_nonneg ha0 hXpos.le))
    have hpos : 0 ≤ X * Ht ^ (n - 1) := mul_nonneg hXpos.le (pow_nonneg hHtpos.le _)
    have e1 : X * Ht ^ (n - 1) * (‖∑ i, (x i : ℂ) * θ i‖ / X)
        = ‖∑ i, (x i : ℂ) * θ i‖ * Ht ^ (n - 1) := by
      field_simp
    have e3 : X * Ht ^ (n - 1) * (Sm / Ht) = (X * Sm / Ht) * Ht ^ (n - 1) := by ring
    have e4 : (X * Sm / Ht) * (Ht * Ht ^ (n - 2)) = X * Sm * Ht ^ (n - 2) := by
      field_simp
    have e2 : X * Ht ^ (n - 1) * (Sm / Ht) ≤ X * Sm * Ht ^ (n - 2) := by
      rw [e3, ← e4]
      exact mul_le_mul_of_nonneg_left (pow_pred_le Ht hHt1 n)
        (div_nonneg (mul_nonneg hXpos.le hSm0) hHtpos.le)
    calc X * Ht ^ (n - 1) * max (‖∑ i, (x i : ℂ) * θ i‖ / X) (Sm / Ht)
        ≤ X * Ht ^ (n - 1) * (‖∑ i, (x i : ℂ) * θ i‖ / X + Sm / Ht) :=
          mul_le_mul_of_nonneg_left hmax hpos
      _ = X * Ht ^ (n - 1) * (‖∑ i, (x i : ℂ) * θ i‖ / X) + X * Ht ^ (n - 1) * (Sm / Ht) := by
          ring
      _ ≤ ‖∑ i, (x i : ℂ) * θ i‖ * Ht ^ (n - 1) + X * Sm * Ht ^ (n - 2) := by
          rw [e1]
          exact add_le_add (le_refl _) e2
  have hfin : ‖θ i0‖ ≤ ‖(F.map τ).det * θ i0‖ := by
    rw [norm_mul, hdetc]
    exact le_mul_of_one_le_left (norm_nonneg _) h1τ
  rw [hcr] at hfin
  refine hfin.trans ?_
  refine (norm_det_le_rank_one _ _ _ hentry).trans ?_
  rw [prod_ite_single (⟨n - 1, by omega⟩ : Fin n) X Ht,
    prod_ite_single i0 (max (‖∑ i, (x i : ℂ) * θ i‖ / X) (Sm / Ht)) 1, one_pow, mul_one]
  exact mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg _)

end ExpAlpha
