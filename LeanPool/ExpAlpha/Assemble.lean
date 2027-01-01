/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import LeanPool.ExpAlpha.Graded
public import LeanPool.ExpAlpha.MaxSlope

/-!
# Proposition 3.12, assembled: maximal slope + core zero estimate + Proposition 3.11.
-/

@[expose] public section

open Polynomial Module

namespace ExpAlpha
variable {K : Type*} [Field K] [CharZero K]

variable {n : ℕ} {𝔅 : Type*} [Fintype 𝔅]

omit [CharZero K] in
/-- the matrix of the graded system is injective on each exponent class -/
theorem classInj_CmG (b : 𝔅 → K) (hb : Function.Injective b) (c : Fin n → 𝔅 → K)
    (hc : ∀ v : Fin n → K, (∀ β, ∑ i, v i * c i β = 0) → v = 0)
    (Ω Γ : Finset K) (hΩ : ∀ w ∈ Ω, ∀ β, b β + w ∈ Γ) :
    ClassInj (omG n Ω) (CmG b c Ω Γ) := by
  classical
  intro v u hsupp hCv
  funext p
  obtain ⟨i0, w0⟩ := p
  by_cases hu : -(w0 : K) = u
  · have hv : (fun i => v (i, w0)) = 0 := by
      apply hc
      intro β
      have h1 := congrFun hCv (⟨b β + (w0 : K), hΩ _ w0.property β⟩ : Γ)
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h1
      rw [Fintype.sum_prod_type] at h1
      refine Eq.trans ?_ h1
      apply Finset.sum_congr rfl
      intro i _
      symm
      rw [Finset.sum_eq_single w0]
      · change (∑ β', if b β' + (w0 : K) = b β + (w0 : K) then c i β' else 0) * v (i, w0)
          = v (i, w0) * c i β
        rw [Finset.sum_eq_single β]
        · rw [ite_eq_left rfl, mul_comm]
        · intro β' _ hne
          exact ite_eq_right (fun h => hne (hb (add_right_cancel h)))
        · intro h
          exact absurd (Finset.mem_univ _) h
      · intro w _ hne
        have hw : v (i, w) = 0 := by
          apply hsupp
          intro h
          have h' : -(w : K) = -(w0 : K) := h.trans hu.symm
          exact hne (Subtype.ext (neg_injective h'))
        rw [hw, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    exact congrFun hv i0
  · exact hsupp (i0, w0) hu

/-- **Proposition 3.12.**  For the graded system on `Ω`, `Γ` (with `b_β + Ω ⊂ Γ`) there is a graded
subspace `Sg` of maximal slope `μ* = d/e ≥ n|Ω|/|Γ|` such that: if `P ≠ 0` has degrees `≤ H`, all
forms `L_A` vanish at `0` to order `T ≥ (μ* - ε) H`, and the conclusion of Proposition 3.11 holds
for `T`, then for `x0 ≠ 0` and `M0 ≥ ε|Γ|H + |Γ||𝒜| + |𝒜| + 1` the vectors `(P_i^<m>(x0))_i`,
`m < M0`, span `K^n`. -/
theorem prop312 (b : 𝔅 → K) (hb : Function.Injective b) (c : Fin n → 𝔅 → K)
    (hc : ∀ v : Fin n → K, (∀ β, ∑ i, v i * c i β = 0) → v = 0) (hn : 0 < n)
    (Ω Γ : Finset K) (hΩ : ∀ w ∈ Ω, ∀ β, b β + w ∈ Γ) (hΩne : Ω.Nonempty) :
    ∃ Sg : Submodule K (Fin n × Ω → K), IsGraded (omG n Ω) Sg ∧
      0 < finrank K (Sg.map (CmG b c Ω Γ).mulVecLin) ∧
      Fintype.card (Fin n × Ω) * finrank K (Sg.map (CmG b c Ω Γ).mulVecLin)
        ≤ finrank K Sg * Γ.card ∧
      ∀ (P : Fin n × Ω → K[X]) (H : ℕ), (∀ p, (P p).natDegree ≤ H) → P ≠ 0 → ∀ T : ℕ,
        (∀ A : Γ, (fun p => CmG b c Ω Γ A p) ∈ vanishG (omG n Ω) P 0 T) →
        (∀ Qp : Fin n → K[X], (∀ i, (Qp i).natDegree ≤ H) → Qp ≠ 0 →
          c1 c ∈ vanishG (om1 n b) (P1 𝔅 Qp) 0 T → finrank K (LinearMap.range (QL Qp)) = n) →
        ∀ ε : ℚ, 0 ≤ ε →
        (((finrank K Sg : ℚ) / (finrank K (Sg.map (CmG b c Ω Γ).mulVecLin) : ℚ)) - ε) * H ≤ T →
        ∀ x0 : K, x0 ≠ 0 → ∀ M0 : ℕ,
        ε * Fintype.card Γ * H + Fintype.card Γ * Fintype.card (Fin n × Ω)
          + Fintype.card (Fin n × Ω) + 1 ≤ (M0 : ℚ) →
        ∀ u : Fin n → K, (fun p : Fin n × Ω => u p.1) ∈ vanishG (omG n Ω) P x0 M0 → u = 0 := by
  classical
  obtain ⟨w0, hw0⟩ := hΩne
  have hne : Nonempty (Fin n × Ω) := ⟨(⟨0, hn⟩, ⟨w0, hw0⟩)⟩
  obtain ⟨Sg, hSg, hpos, hmax⟩ := exists_max_slope (omG n Ω) (CmG b c Ω Γ)
    (classInj_CmG b hb c hc Ω Γ hΩ)
  refine ⟨Sg, hSg, hpos, ?_, ?_⟩
  · have h := hmax ⊤ (fun v _ u => Submodule.mem_top)
    have h1 : finrank K (⊤ : Submodule K (Fin n × Ω → K)) = Fintype.card (Fin n × Ω) := by
      rw [finrank_top, Module.finrank_fintype_fun_eq_card]
    have h2 := Submodule.finrank_le
      ((⊤ : Submodule K (Fin n × Ω → K)).map (CmG b c Ω Γ).mulVecLin)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h2
    rw [h1] at h
    exact h.trans (Nat.mul_le_mul_left _ h2)
  · intro P H hdeg hP T hrows hindep ε hε hT x0 hx0 M0 hM0 u hu
    have hz := zero_estimate_core (omG n Ω) P H hdeg (CmG b c Ω Γ) T hrows
      ((finrank K Sg : ℚ) / (finrank K (Sg.map (CmG b c Ω Γ).mulVecLin) : ℚ)) ε hε
      (fun S hS => slope_bound_of_max _ Sg S hpos (hmax S hS)) hT x0 hx0 M0 hM0
    exact zero_estimate_graded b c Ω Γ hΩ P H hdeg hP T hrows hindep x0 M0 hz u hu

end ExpAlpha
