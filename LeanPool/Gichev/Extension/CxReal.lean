/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.CxPoles
public import LeanPool.Gichev.Extension.CxIndependent
public import LeanPool.Gichev.Extension.RealPair

/-!
# Real harmonic perturbations and their complex extensions
-/

@[expose] public section

noncomputable section
namespace Extremal.Cx
open MvPolynomial Finset Filter Topology ComplexConjugate
open ForgetDB.Harmonics.Signed ForgetDB.Harmonics.Signed.Gichev
open ForgetDB.Harmonics.Signed.Gichev.Higher
open SplitRoots.Joint (blend)

lemma conjugate_extend (a : Form) :
    MvPolynomial.map (starRingEnd ℂ) (extend a) = extend a := by
  have he : (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom := by
    ext x; simp
  rw [extend, MvPolynomial.map_map, he]

lemma realPoly_split (a b : Form) :
    realPoly (extend a + C Complex.I * extend b) = extend a := by
  simp only [realPoly, map_add, map_mul, map_C, conjugate_extend, Complex.conj_I, map_neg]
  have h : (C ((2 : ℂ)⁻¹) : CForm) * 2 = 1 := by
    rw [←show (C (2 : ℂ) : CForm) = 2 by rw [show (2 : ℂ) = 1 + 1 by norm_num,
      map_add, map_one, one_add_one_eq_two], ←map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
  linear_combination (extend a) * h

lemma realPoly_extend (a : Form) : realPoly (extend a) = extend a := by
  simpa using realPoly_split a 0

lemma real_form {n : ℕ} {p : CForm} (h : Solid n p) :
    ∃ a : Form, Harmonic n a ∧ realPoly p = extend a := by
  obtain ⟨a, b, ha, _, he⟩ := split_complex h.1
  have E : realPoly p = extend a := by rw [he, realPoly_split]
  refine ⟨a, ⟨ha, ?_⟩, E⟩
  apply MvPolynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
  have h0 := (realPoly_solid h).2
  rw [E, extend] at h0
  simp only [pderiv_map, ←map_sum] at h0
  rw [map_zero, h0]

lemma extend_eval (a : Form) (z : Fin 3 → ℂ) :
    eval z (extend a) = eval₂Hom Complex.ofRealHom z a := eval_map _ _ _

lemma extend_real (a : Form) (x : Fin 3 → ℝ) :
    eval (fun i => (x i : ℂ)) (extend a) = (eval x a : ℂ) := by
  induction a using MvPolynomial.induction_on with
  | C c => simp [extend]
  | add a b ha hb => simp only [map_add, ha, hb, Complex.ofReal_add]
  | mul_X a i ha =>
    rw [map_mul, map_mul, ha, map_mul, Complex.ofReal_mul]
    simp [extend]

/-- The linear restriction of real ternary polynomials to the unit sphere. -/
def restrictReal : Form →ₗ[ℝ] (Points (Fin 3) → ℝ) where
  toFun a x := eval x.val a
  map_add' _ _ := by funext x;simp
  map_smul' _ _ := by funext x;simp [smul_eval]

lemma restrict_eq {a : Form} {p : CForm} (h : realPoly p = extend a) :
    restrict p = restrictReal a := by
  funext x
  apply Complex.ofReal_injective
  rw [restrict, ←realPoly_value, h, extend_real]
  rfl

lemma quadric_eq {p : Fin 2 → CForm} {a : Fin 2 → Form}
    (h : ∀ i, realPoly (p i) = extend (a i)) : quadric p = complexPair (a 0) (a 1) := by
  ext z
  simp only [quadric, common, complexPair, Set.mem_ofPred_eq, h, extend_eval, Fin.forall_fin_two]
  exact and_comm

/-- Two real harmonic directions work for every original pair. The
exceptions form a finite subset of the entire real parameter line. -/
theorem pair_directions (d : Fin 2 → ℕ) (hd : ∀ i, 0 < d i) :
    ∃ q : Fin 2 → Form, (∀ i, Harmonic (d i) (q i)) ∧
      ∀ p : Fin 2 → Form, (∀ i, (p i).IsHomogeneous (d i)) →
      ∀ᶠ t : ℝ in cofinite, LinearIndependent ℝ (blend p q t) ∧
        (complexPair (blend p q t 0) (blend p q t 1)).Finite := by
  let e : Option (Fin 2) ≃ Fin 3 := Fintype.equivOfCardEq (by simp)
  have ht (i : Fin 2) : Solid (d i) (template e d i) :=
    pure_wave (e.injective.ne (by simp)) Complex.I_sq _
  choose q hq hq' using fun i => real_form (ht i)
  refine ⟨q, hq, fun p hp => ?_⟩
  let P (i) := extend (p i)
  have hh (i) : (P i).IsHomogeneous (d i) := (hp i).map _
  filter_upwards [generic_complex e hd hh, generic_independent P e hd] with t hf hi
  have he (i) : realPoly (vary P e d t i) = extend (blend p q t i) := by
    unfold P
    rw [vary, realPoly_add, realPoly_scale, realPoly_extend, hq', blend,
      smul_eq_C_mul, map_add, map_mul]
    simp [extend]
  refine ⟨LinearIndependent.of_comp restrictReal ?_, ?_⟩
  · have eq : restrictReal ∘ blend p q t = fun i => restrict (vary P e d t i) :=
      funext fun i => (restrict_eq (he i)).symm
    rw [eq]; exact hi
  rw [←quadric_eq he]
  exact hf.2.2

end Extremal.Cx
end
