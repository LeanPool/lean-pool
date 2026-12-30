/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.StepDrop.Statement
public import LeanPool.OrdinaryChowla.StepDrop.PullBound
public import LeanPool.OrdinaryChowla.Progressions.Polynomial.PolynomialDensityBudget

/-! # Transport the subgroup criterion from intervals to progressions -/

@[expose] public section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

namespace Chowla.StepDrop

theorem growth {a : ℕ} (ha : 2 ≤ a) {p : ℝ} (hp : 0 ≤ p) : p ≤ (p + a) ^ a := by
  have ha' : 2 ≤ (a : ℝ) := by exact_mod_cast ha
  exact (le_add_of_nonneg_right (Nat.cast_nonneg a)).trans
    (le_self_pow₀ (by linarith) (by omega))

theorem compose (a b : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → ((p + a) ^ a + b) ^ b ≤ (p + C) ^ C := by
  obtain ⟨C, hC, h⟩ := exists_natPolynomial_eval_budget
    (((Polynomial.X + Polynomial.C a) ^ a + Polynomial.C b) ^ b)
  refine ⟨C, hC, fun p hp => ?_⟩
  simpa [Polynomial.eval₂_pow] using h p hp

theorem affine_budget (s c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      (s + 1 : ℝ) * ((p + c) ^ c + 2) ≤ (p + C) ^ C := by
  obtain ⟨C, hC, h⟩ := exists_natPolynomial_eval_budget
    ((Polynomial.C s + 1) * ((Polynomial.X + Polynomial.C c) ^ c + 2))
  refine ⟨C, hC, fun p hp => ?_⟩
  simpa [Polynomial.eval₂_pow] using h p hp

theorem affine_slow_cost (s : ℕ) (p : ℝ) :
    (s + 1 : ℝ) * ((Real.exp p * 2) ^ s * Real.exp p) ≤
      Real.exp ((s + 1 : ℝ) * (p + 2)) := by
  calc
    _ ≤ Real.exp s * ((Real.exp p * Real.exp 1) ^ s * Real.exp p) := by
      have h₁ : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
      have hs := Real.add_one_le_exp s
      gcongr
    _ = Real.exp (s + (s * (p + 1) + p)) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_natCast_mul, Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L s d)

theorem Small.mono {K : LieSubalgebra ℚ L} {p r : ℝ}
    (h : Small D K p) (hpr : p ≤ r) : Small D K r := by
  obtain ⟨v, hv, hh⟩ := h
  exact ⟨v, hv, fun i j => (hh i j).trans hpr⟩

theorem Split.mono {g : PolyGroup D.filtration.realification} {K : LieSubalgebra ℚ L}
    {p r H : ℝ} (h : Split D g K H p) (hH : 0 < H) (hpr : p ≤ r) : Split D g K H r := by
  obtain ⟨E, b, R, m, he, hE, hm, hm', hR, hb⟩ := h
  have hr := Real.exp_le_exp.mpr hpr
  exact ⟨E, b, R, m, he, D.filtration.polynomialSlowBound_mono D.basis wt (fun _ => H)
    (fun _ => hH) hr E hE, hm, hm'.trans hr, hR, hb⟩

theorem Split.back {g : PolyGroup D.filtration.realification} {K : LieSubalgebra ℚ L}
    {p H : ℝ} (hp : 0 ≤ p) (hH : 0 < H)
    {a : ℤ} {q : ℕ} (ha : |(a : ℝ)| ≤ Real.exp p * H) (hq : 0 < q)
    (hq' : (q : ℝ) ≤ Real.exp p) (h : Split D (pull D.filtration.realification a q g) K H p) :
    Split D g K H ((s + 1 : ℝ) * (p + 2)) := by
  obtain ⟨E, b, R, m, he, hE, hm, hm', hR, hb⟩ := h
  let f := pull D.filtration.realification (-(a : ℚ) / q) (q : ℚ)⁻¹
  refine ⟨f E, f b, f R, q ^ s * m, pull_factorization _ _ _ (by positivity) _ _ _ _ he, ?_,
    by positivity, ?_, back_grid _ _ a q hq _ _ hR, ?_⟩
  · exact D.filtration.polynomialSlowBound_mono D.basis wt (fun _ => H) (fun _ => hH)
      (affine_slow_cost s p) _ (back_slow _ _ a q hq H (Real.exp p) (Real.exp p)
        hH (Real.one_le_exp hp) (Real.exp_pos p).le ha E hE)
  · rw [Nat.cast_mul, Nat.cast_pow]
    calc
      _ ≤ Real.exp p ^ s * Real.exp p := by gcongr
      _ = Real.exp (s * p + p) := by rw [Real.exp_add, Real.exp_natCast_mul]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) s])
  · exact pull_mem _ _ _ _ ((realificationLieSubalgebra K).toSubmodule.restrictScalars ℚ) hb

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem Conclusion.mono {T : D.Niltest wt} {p r H : ℝ} (h : Conclusion D T H p)
    (hH : 0 < H) (hpr : p ≤ r) : Conclusion D T H r := by
  obtain ⟨K, hK, hz, hg⟩ := h
  exact ⟨K, hK.mono D hpr, hz, hg.mono D hH hpr⟩

/-- Keep the observable and restrict its orbit to an arithmetic progression. -/
def restrict (T : D.Niltest wt) (a : ℤ) (q : ℕ) : D.Niltest wt :=
  { T with
    orbit := (D.filtration.realification.polynomialOrbitCoordinates wt).symm
      (pull D.filtration.realification a q (traj D T)) }

theorem restrict_eval (T : D.Niltest wt) (a : ℤ) (q : ℕ) (t : ℤ) :
    (restrict D T a q).eval (fun _ => t) = T.eval (fun _ => a + q * t) := by
  exact congrArg (fun z => T.observable (QuotientGroup.mk z))
    (pull_eval D.filtration.realification a q (traj D T) t)

universe u

/-- Step reduction criterion for a biased test evaluated on the initial interval. -/
def Centered (s C : ℕ) : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L s d) (w : Fin d → ℕ),
    (∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i})) →
    ∀ (T : D.Niltest wt) (n : ℕ) (p H : ℝ),
    1 ≤ p → T.ComplexityLE p → Real.exp ((p + C) ^ C) ≤ H →
    Real.exp (-p) * H ≤ n → (n : ℝ) ≤ Real.exp p * H →
    Real.exp (-p) ≤ ‖𝔼 i ∈ Finset.range n, T.eval (fun _ => i)‖ →
    Conclusion D T H ((p + C) ^ C)

theorem of_centered {c : ℕ} (hc : 2 ≤ c) (h : Centered.{u} s c) :
    ∃ C : ℕ, 2 ≤ C ∧ Criterion.{u} s C := by
  obtain ⟨C, hC, hcost⟩ := affine_budget s c
  refine ⟨C, hC, ?_⟩
  intro L _ _ d _ _ _ _ D w hw T a q n p H hp hT hH ha hq hq' hn hn' hB
  have hp' : 0 ≤ p := by linarith
  let r := (p + c) ^ c
  have hpr : p ≤ r := growth hc hp'
  have hr : 0 ≤ r := hp'.trans hpr
  have hrC : r ≤ (s + 1 : ℝ) * (r + 2) := by nlinarith [Nat.cast_nonneg (α := ℝ) s]
  have hrr := hrC.trans (hcost p hp')
  have hH' : 0 < H := (Real.exp_pos _).trans_le hH
  have hB' : Real.exp (-p) ≤ ‖𝔼 i ∈ Finset.range n, (restrict D T a q).eval (fun _ => i)‖ := by
    simp only [restrict_eval]
    exact hB
  obtain ⟨K, hK, hz, hg⟩ := h D w hw (restrict D T a q) n p H hp hT
    ((Real.exp_le_exp.mpr hrr).trans hH) hn hn' hB'
  have hae := ha.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hpr) hH'.le)
  have hqe := hq'.trans (Real.exp_le_exp.mpr hpr)
  have he : Split D (pull D.filtration.realification a q (traj D T)) K H r := hg
  exact ⟨K, hK.mono D hrr, hz, (he.back D hr hH' hae hq hqe).mono D hH' (hcost p hp')⟩

end Chowla.StepDrop
