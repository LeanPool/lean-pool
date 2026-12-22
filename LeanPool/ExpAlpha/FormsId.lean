/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import LeanPool.ExpAlpha.Graded
public import Mathlib.Analysis.Complex.Exponential

/-!
# The identity  ∑_i τ(p_{m,i}) θ^τ_i = ∑_A exp(τ A) Λ^τ_{A,m}  for the graded system.
-/

@[expose] public section

open Polynomial

namespace ExpAlpha
variable {K : Type*} [Field K] [CharZero K]

variable {n : ℕ} {𝔅 : Type*} [Fintype 𝔅]

/-- the coefficients of the approximating forms: `p_{m,i} = ∑_w ((d/dx - w)^m P_(i,w))(1)` -/
noncomputable def pm (Ω : Finset K) (P : Fin n × Ω → K[X]) (m : ℕ) (i : Fin n) : K :=
  ∑ w : Ω, (Q (omG n Ω) P m (i, w)).eval 1

/-- `Λ^τ_{A,m}`: the value at `1` of the `m`-th derivative of `L_A`, transported by `τ` -/
noncomputable def Lam (τ : K →+* ℂ) (b : 𝔅 → K) (c : Fin n → 𝔅 → K) (Ω Γ : Finset K)
    (P : Fin n × Ω → K[X]) (m : ℕ) (A : Γ) : ℂ :=
  ∑ p : Fin n × Ω, τ (CmG b c Ω Γ A p) *
    (τ ((Q (omG n Ω) P m p).eval 1) * Complex.exp (τ (omG n Ω p)))

open Classical in
theorem Lam_term (τ : K →+* ℂ) (b : 𝔅 → K) (c : Fin n → 𝔅 → K) (Ω Γ : Finset K)
    (P : Fin n × Ω → K[X]) (m : ℕ) (A : Γ) :
    Complex.exp (τ (A : K)) * Lam τ b c Ω Γ P m A
      = ∑ i, ∑ w : Ω, ∑ β, if b β + (w : K) = (A : K) then
          τ (c i β) * τ ((Q (omG n Ω) P m (i, w)).eval 1) * Complex.exp (τ (b β)) else 0 := by
  classical
  unfold Lam
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  change Complex.exp (τ (A : K)) * (τ (∑ β, if b β + (w : K) = (A : K) then c i β else 0) *
      (τ ((Q (omG n Ω) P m (i, w)).eval 1) * Complex.exp (τ (-(w : K))))) = _
  rw [map_sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro β _
  split_ifs with h
  · have e : (A : K) + -(w : K) = b β := by
      rw [← h]
      ring
    have hE : Complex.exp (τ (A : K)) * Complex.exp (τ (-(w : K))) = Complex.exp (τ (b β)) := by
      rw [← Complex.exp_add, ← map_add, e]
    rw [← hE]
    ring
  · rw [map_zero, zero_mul, mul_zero]

theorem forms_identity (τ : K →+* ℂ) (b : 𝔅 → K) (c : Fin n → 𝔅 → K) (Ω Γ : Finset K)
    (hΩ : ∀ w ∈ Ω, ∀ β, b β + w ∈ Γ) (P : Fin n × Ω → K[X]) (m : ℕ) :
    ∑ i, τ (pm Ω P m i) * (∑ β, τ (c i β) * Complex.exp (τ (b β)))
      = ∑ A : Γ, Complex.exp (τ (A : K)) * Lam τ b c Ω Γ P m A := by
  classical
  have hmid : ∑ A : Γ, Complex.exp (τ (A : K)) * Lam τ b c Ω Γ P m A
      = ∑ i, ∑ w : Ω, ∑ β,
          τ (c i β) * τ ((Q (omG n Ω) P m (i, w)).eval 1) * Complex.exp (τ (b β)) := by
    rw [Finset.sum_congr rfl (fun A _ => Lam_term τ b c Ω Γ P m A)]
    refine Finset.sum_comm.trans ?_
    apply Finset.sum_congr rfl
    intro i _
    refine Finset.sum_comm.trans ?_
    apply Finset.sum_congr rfl
    intro w _
    refine Finset.sum_comm.trans ?_
    apply Finset.sum_congr rfl
    intro β _
    rw [Finset.sum_eq_single (⟨b β + (w : K), hΩ _ w.property β⟩ : Γ)]
    · exact ite_eq_left rfl
    · intro A _ hne
      exact ite_eq_right (fun h => hne (Subtype.ext h.symm))
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hmid]
  apply Finset.sum_congr rfl
  intro i _
  change τ (∑ w : Ω, (Q (omG n Ω) P m (i, w)).eval 1) * (∑ β, τ (c i β) * Complex.exp (τ (b β))) = _
  rw [map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro β _
  ring

end ExpAlpha
