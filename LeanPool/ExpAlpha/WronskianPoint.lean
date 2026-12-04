/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import LeanPool.ExpAlpha.WronskianOrder
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Paper, Lemma 3.4, final form (algebraic version).
-/

@[expose] public section

open Polynomial

namespace ExpAlpha
variable {K : Type*} [Field K]

theorem twist_comp (w x0 : K) (p : K[X]) :
    (twist w p).comp (X + C x0) = twist w (p.comp (X + C x0)) := by
  classical
  unfold twist
  rw [add_comp, mul_comp, C_comp, derivative_comp]
  simp

theorem coeff_zero_comp (p : K[X]) (x0 : K) : (p.comp (X + C x0)).coeff 0 = p.eval x0 := by
  classical
  rw [coeff_zero_eq_eval_zero, eval_comp]
  simp

theorem X_sub_C_pow_dvd_of_comp (D : K[X]) (x0 : K) (N : ℕ) (h : X ^ N ∣ D.comp (X + C x0)) :
    (X - C x0) ^ N ∣ D := by
  classical
  obtain ⟨q, hq⟩ := h
  refine ⟨q.comp (X - C x0), ?_⟩
  have h3 : (D.comp (X + C x0)).comp (X - C x0) = D := by
    rw [comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X]
  calc D = (D.comp (X + C x0)).comp (X - C x0) := h3.symm
    _ = (X ^ N * q).comp (X - C x0) := by rw [hq]
    _ = (X - C x0) ^ N * q.comp (X - C x0) := by simp

variable {ι : Type*}

theorem Q_comp (ω : ι → K) (P : ι → K[X]) (x0 : K) (m : ℕ) (α : ι) :
    Q ω (fun α => (P α).comp (X + C x0)) m α = (Q ω P m α).comp (X + C x0) := by
  classical
  induction m with
  | zero => rfl
  | succ m ih =>
    have h1 : Q ω (fun α => (P α).comp (X + C x0)) (m + 1) α
        = twist (ω α) (Q ω (fun α => (P α).comp (X + C x0)) m α) := by
      unfold Q
      rw [Function.iterate_succ_apply']
    have h2 : Q ω P (m + 1) α = twist (ω α) (Q ω P m α) := by
      unfold Q
      rw [Function.iterate_succ_apply']
    rw [h1, h2, ih, twist_comp]

variable [CharZero K]

/-- Divisibility at an arbitrary point `x0`. -/
theorem X_sub_C_pow_dvd_det {d : ℕ} (ω : Fin d → K) (P : Fin d → K[X])
    (G : Matrix (Fin d) (Fin d) K) (hG : G.det ≠ 0) (S : Finset (Fin d)) (T : ℕ) (x0 : K)
    (hS : ∀ j ∈ S, ∀ m < T, ∑ α, G α j * (Q ω P m α).eval x0 = 0) :
    (X - C x0) ^ (S.card * (T - (d - 1))) ∣
      (Matrix.of fun (m : Fin d) (α : Fin d) => Q ω P m α).det := by
  classical
  have h1 := X_pow_dvd_det ω (fun α => (P α).comp (X + C x0)) G hG S T (by
    intro j hj m hm
    have h0 := hS j hj m hm
    simpa only [Q_comp, coeff_zero_comp] using h0)
  have h2 : (Matrix.of fun (m : Fin d) (α : Fin d) => Q ω (fun α => (P α).comp (X + C x0)) m α)
      = (compRingHom (X + C x0)).mapMatrix
        (Matrix.of fun (m : Fin d) (α : Fin d) => Q ω P m α) := by
    apply Matrix.ext
    intro m α
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [Q_comp]
    rfl
  rw [h2, ← RingHom.map_det] at h1
  exact X_sub_C_pow_dvd_of_comp _ x0 _ h1

/-- **Lemma 3.4** in algebraic form.  `φ_α = P_α exp(ω_α x)`, `deg P_α ≤ H`, linearly independent.
The columns `j ∈ S` of the invertible matrix `G` are `|S|` independent combinations vanishing to
order `T` at `0`.  Then (a) `|S| (T - (d-1)) ≤ d H`, and (b) no nonzero combination vanishes at
`x0 ≠ 0` to order `> d H - |S| (T - (d-1)) + (d-1)`. -/
theorem wronskian_lemma {d : ℕ} (ω : Fin d → K) (P : Fin d → K[X]) (H : ℕ)
    (hdeg : ∀ α, (P α).natDegree ≤ H)
    (hind : ∀ κ : Fin d → K, (∀ α β, κ α ≠ 0 → κ β ≠ 0 → ω α = ω β) →
      ∑ α, C (κ α) * P α = 0 → κ = 0)
    (G : Matrix (Fin d) (Fin d) K) (hG : G.det ≠ 0) (S : Finset (Fin d)) (T : ℕ)
    (hS : ∀ j ∈ S, ∀ m < T, ∑ α, G α j * (Q ω P m α).eval 0 = 0) :
    S.card * (T - (d - 1)) ≤ d * H ∧
    ∀ x0 : K, x0 ≠ 0 → ∀ lam : Fin d → K,
      (∀ m, m ≤ d * H - S.card * (T - (d - 1)) + (d - 1) →
        ∑ α, lam α * (Q ω P m α).eval x0 = 0) → lam = 0 := by
  classical
  have hD0 := det_Q_ne_zero ω P hind
  have hDdeg : (Matrix.of fun (m : Fin d) (α : Fin d) => Q ω P m α).det.natDegree ≤ d * H :=
    natDegree_det_le _ H
      (fun m α => (natDegree_iterate_twist_le (ω α) (P α) m).trans (hdeg α))
  have hdvd0 := X_sub_C_pow_dvd_det ω P G hG S T 0 hS
  have hN : S.card * (T - (d - 1)) ≤ d * H := by
    have h1 := natDegree_le_of_dvd hdvd0 hD0
    rw [natDegree_pow, natDegree_X_sub_C, mul_one] at h1
    exact h1.trans hDdeg
  refine ⟨hN, ?_⟩
  intro x0 hx0 lam hlam
  by_contra hne
  obtain ⟨α0, hα0⟩ : ∃ α0, lam α0 ≠ 0 := by
    by_contra hcon
    exact hne (funext fun α => by
      by_contra h
      exact hcon ⟨α, h⟩)
  have hd : 0 < d := Fin.pos α0
  have hdetG' : ((1 : Matrix (Fin d) (Fin d) K).updateCol α0 lam).det = lam α0 := by
    rw [← Matrix.cramer_apply, Matrix.cramer_one]
    rfl
  have hdvd1 := X_sub_C_pow_dvd_det ω P ((1 : Matrix (Fin d) (Fin d) K).updateCol α0 lam)
    (by rw [hdetG']; exact hα0) {α0} (d * H - S.card * (T - (d - 1)) + d) x0 (by
      intro j hj m hm
      rw [Finset.mem_singleton] at hj
      subst hj
      have h0 := hlam m (by omega)
      simpa [Matrix.updateCol_self] using h0)
  rw [Finset.card_singleton, one_mul] at hdvd1
  have hcop : IsCoprime ((X - C (0 : K)) ^ (S.card * (T - (d - 1))))
      ((X - C x0) ^ (d * H - S.card * (T - (d - 1)) + d - (d - 1))) :=
    IsCoprime.pow (isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (by rw [zero_sub]; exact neg_ne_zero.mpr hx0)))
  have hmul := hcop.mul_dvd hdvd0 hdvd1
  have h2 := natDegree_le_of_dvd hmul hD0
  rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ (X_sub_C_ne_zero _)),
    natDegree_pow, natDegree_pow, natDegree_X_sub_C, natDegree_X_sub_C] at h2
  omega

end ExpAlpha
