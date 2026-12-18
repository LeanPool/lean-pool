/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Horizontal.Period

/-! # The polynomial family on one common quotient

The horizontal component is split into an integral monomial polynomial
divided by m and one scalar error polynomial. The latter is independent
of the residue class.
-/

@[expose] public noncomputable section

open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup Finset
open scoped TensorProduct
namespace Chowla.Horizontal
open PrimeTwist.Spectrum
open Subdirect (realForm)

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]
  {s d e u h k m A : ℕ} {χ : L →ₗ[ℚ] ℚ} {U : L}
  {F : NilpotentLieFiltration L s} {D : RationalFilteredNilmanifold L s d} {V : ℝ}

theorem residual (hU : χ U = 1) (g : F.realification.PolynomialOrbit wt)
    (R : ℕ → ℤ) (hm : 0 < m)
    (he : ∀ n ∈ Ico u (u + h), |(m : ℝ) * realForm χ (atN g n).coord - rightEval A R n| ≤ V) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ s + A ∧
      (∀ n : ℕ, P.eval (n : ℝ) = realForm χ (atN g n).coord - rightEval A R n / m) ∧
      ∀ n ∈ Ico u (u + h), |P.eval (n : ℝ)| ≤ V := by
  obtain ⟨r, hr, he'⟩ := right_log A R m 0 U
  have hf := degree_add (degree_mono g.degreeLE (Nat.le_add_right s A))
    (degree_mono hr (Nat.le_add_left A s))
  obtain ⟨P, hP, hp⟩ := scalar_log hf χ
  have hp' (n : ℕ) : P.eval (n : ℝ) = realForm χ (atN g n).coord - rightEval A R n / m := by
    rw [hp, atN_coord, show valAt (g.log + r) n = valAt g.log n + valAt r n from map_add _ _ _,
      map_add, he', map_smul, Subdirect.realForm_tmul, hU]
    simp [sub_eq_add_neg]
  refine ⟨P, hP, hp', fun n hn => ?_⟩
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  rw [hp', show realForm χ (atN g n).coord - rightEval A R n / m =
      ((m : ℝ) * realForm χ (atN g n).coord - rightEval A R n) / m by field_simp,
    abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
  exact (div_le_self (abs_nonneg _) hm').trans (he n hn)

theorem class_orbit (hc : Subdirect.Horizontal χ)
    (E : RationalFilteredNilmanifold (kernel hc) s e)
    (hU : χ U = 1) (hu : (fun i => D.basis.repr U i) ∈ denominatorGrid k)
    (hk : 0 < k) (g : D.filtration.realification.PolynomialOrbit wt)
    (R : ℕ → ℤ) (hm : 0 < m)
    {P : Polynomial ℝ}
    (hP : ∀ n : ℕ, P.eval (n : ℝ) = realForm χ (atN g n).coord - rightEval A R n / m)
    (b : ℕ) :
    let M := D.grid * k * m
    let E' := slowModel E (s * (s + A + 1))
    ∃ c : ℝ, |c| ≤ M ∧ ∃ v : E'.filtration.realification.PolynomialOrbit wt,
      ∀ n : ℕ, n%M = b → (QuotientGroup.mk (atN g n) : D.Space) =
        QuotientGroup.mk (line D.filtration U (P.eval (n : ℝ) + c) *
          inclusion D.filtration hc E'.filtration (atN v n)) := by
  let M := D.grid * k * m
  let c := rep A R m M b
  obtain ⟨r, hr, he⟩ := right_log A R m c U
  have hM := Nat.mul_pos (Nat.mul_pos D.grid_pos hk) hm
  obtain ⟨v, hv⟩ := factor D.filtration hc E.filtration hU g (Nat.le_add_right s A)
    (degree_mono hr (Nat.le_add_left A s)) he
  refine ⟨c, rep_le A R hm hM b, v, fun n hn => ?_⟩
  have heq : P.eval (n : ℝ) + c = realForm χ (atN g n).coord + (c - rightEval A R n / m) := by
    rw [hP]
    ring
  have hb : line D.filtration U (c - rightEval A R n / m) ∈ D.realLattice := by
    obtain ⟨z, hz⟩ := rep_diff A R hm hn
    change rep A R m (D.grid * k * m) b - rightEval A R n / m = _ at hz
    exact (congrArg (line D.filtration U) hz).symm ▸ line_mem D hu z
  have hv' := hv n
  rw [heq]
  refine (QuotientGroup.mk_mul_of_mem (atN g n) hb).symm.trans ?_
  exact congrArg (fun z : D.RealGroup => (QuotientGroup.mk z : D.Space)) hv'.symm

end Chowla.Horizontal
