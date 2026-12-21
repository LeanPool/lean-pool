/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Transport.Orbit
public import LeanPool.OrdinaryChowla.Transport.Layer
public import LeanPool.OrdinaryChowla.Progressions.Polynomial.MixedWeightedPolynomialRename

/-! # The induced affine action in one homogeneous quotient

The leading coefficient scales by pᵏ and all translated higher terms
already lie in the next subgroup. This eliminates the need to bound
off-diagonal maps between different quotient bases. -/

@[expose] public section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped BigOperators

namespace Chowla.Transport

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  {F : NilpotentLieFiltration L s}

/-- Affine polynomial substitution for the progression with slope `p` and offset `b`. -/
def affineSub (p b : ℕ) (i : Unit) : MvPolynomial Unit ℚ :=
  MvPolynomial.C (b : ℚ) + MvPolynomial.C (p : ℚ) * MvPolynomial.X i

lemma affine_degree (p b : ℕ) (i : Unit) :
    affineSub p b i ∈ weightedSupportLE (fun _ : Unit => 1) 1 := by
  apply Submodule.add_mem
  · exact weightedSupportLE_C _ _ _
  · simpa only [zero_add] using weightedSupportLE_mul
      (weightedSupportLE_C (fun _ : Unit => 1) 0 (p : ℚ)) (weightedSupportLE_X _ i)

/-- Action on polynomial orbits by restriction to arithmetic progressions. -/
def progression (F : NilpotentLieFiltration L s) : Action (Orbit F) :=
  fun p b => F.polynomialOrbitSubstitute (affineSub p b) (affine_degree p b)

lemma progression_eval (p : ℕ) (b : Fin p) (g : Orbit F) (n : ℤ) :
    F.polynomialOrbitEval (fun _ : Unit => 1) (fun _ => n) (progression F p b g) =
      F.polynomialOrbitEval (fun _ : Unit => 1) (fun _ => b.val + p * n) g := by
  apply F.polynomialOrbitSubstitute_eval
  intro i
  simp [affineSub]

lemma progression_log (p : ℕ) (b : Fin p) (g : Orbit F) :
    (progression F p b g).log =
      weightedDilation (fun _ : Unit => 1) (p : ℚ)
        (translate (fun _ => (b.val : ℚ)) g.log) := by
  rw [progression, F.polynomialOrbitSubstitute_log]
  apply sub_eq_zero.mp
  apply eq_zero_of_eval_zero
  intro x
  rw [map_sub, eval_substitute, eval_weightedDilation, eval_translate]
  simp [affineSub, add_comm]

theorem translated_lower (a : Unit →₀ ℕ) (b : ℚ) (g : Poly L)
    (W : Submodule ℚ L) (h : ∀ β, deg a < deg β → coefficients g β ∈ W) :
    coefficients (translate (fun _ => b) g - g) a ∈ W := by
  rw [coefficients_translate_sub]
  apply Submodule.sum_mem
  intro β _
  by_cases hz : (polynomialTranslate (fun _ : Unit => b) (MvPolynomial.monomial β 1)
      - MvPolynomial.monomial β 1).coeff a = 0
  · rw [hz, zero_smul]
    exact W.zero_mem
  apply W.smul_mem
  exact h _ ((polynomialTranslate_monomial_bounds (fun _ => b) (fun _ : Unit => 1)
    (fun _ => by decide) β).2 (MvPolynomial.mem_support_iff.mpr hz))

namespace Target
variable (A : Target F)

theorem progression_mem (t k p : ℕ) (b : Fin p) (g : Orbit F)
    (hg : g ∈ A.flag t k) : progression F p b g ∈ A.flag t k := by
  apply A.mem_flag.mpr
  intro a
  rw [progression_log, coefficients_weightedDilation]
  apply Submodule.smul_mem
  have h := translated_lower a b.val g.log (A.cut t k (deg a))
    (fun β hb => A.nested _ _ hb.le (A.mem_flag.mp hg β))
  rw [map_sub, Finsupp.sub_apply] at h
  simpa only [sub_add_cancel] using (A.cut t k (deg a)).add_mem h (A.mem_flag.mp hg a)

theorem homogeneous (t k p : ℕ) (b : Fin p) (g : Orbit F)
    (hg : g ∈ A.flag t (k + 1)) :
    coefficients (progression F p b g).log (monoIndex k) -
      (p : ℚ) ^ k • coefficients g.log (monoIndex k) ∈ A.cut t k k := by
  have h := translated_lower (monoIndex k) b.val g.log (A.cut t k k)
    (fun β hb => A.higher (by simpa only [deg_monoIndex] using hb) t (A.mem_flag.mp hg β))
  rw [map_sub, Finsupp.sub_apply] at h
  rw [progression_log, coefficients_weightedDilation,
    show Finsupp.weight (fun _ : Unit => (1 : ℕ)) (monoIndex k) = k from deg_monoIndex k,
    ← smul_sub]
  exact (A.cut t k k).smul_mem _ h

end Target
end Chowla.Transport
