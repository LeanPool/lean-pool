/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.CxPencil

/-!
# Harmonic perturbations with a diagonal complex model
-/

@[expose] public section

noncomputable section
namespace Extremal.Cx
open MvPolynomial Finset Module Filter Topology ComplexConjugate
open ForgetDB.Harmonics.Signed.Gichev.Higher

variable {ι J : Type} {n : ℕ}

/-- Complexify the real-valued harmonic x ↦ Re p(x) by taking real
parts of the coefficients. Conjugation acts only on coefficients. -/
def realPoly (p : Poly ι) : Poly ι :=
  C ((2 : ℂ)⁻¹) * (p + MvPolynomial.map (starRingEnd ℂ) p)

lemma realPoly_hom {p : Poly ι} (hp : p.IsHomogeneous n) :
    (realPoly p).IsHomogeneous n := (hp.add (hp.map _)).C_mul _

lemma realPoly_solid [Fintype ι] {p : Poly ι} (hp : Solid n p) :
    Solid n (realPoly p) := by
  apply Solid.scale
  apply hp.plus
  refine ⟨hp.1.map _, ?_⟩
  simp only [pderiv_map, ←map_sum, hp.2, map_zero]

lemma realPoly_value (p : Poly ι) (x : ι → ℝ) :
    eval (fun i => (x i : ℂ)) (realPoly p) = (val p x : ℂ) := by
  let z := fun i => (x i : ℂ)
  have he : eval z (MvPolynomial.map (starRingEnd ℂ) p) = conj (eval z p) := by
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add a b h k => simp only [map_add, h, k]
    | mul_X a i h => simp [h, z]
  change eval z (realPoly p) = ((eval z p).re : ℂ)
  rw [realPoly, map_mul, map_add, eval_C, he, Complex.add_conj]
  push_cast
  ring

lemma realPoly_add (p q : Poly ι) :
    realPoly (p + q) = realPoly p + realPoly q := by
  simp only [realPoly, map_add]
  ring

lemma realPoly_scale (p : Poly ι) (t : ℝ) :
    realPoly (C (t : ℂ) * p) = C (t : ℂ) * realPoly p := by
  simp only [realPoly, map_mul, map_C, Complex.conj_ofReal]
  ring

lemma wave_expansion (i k : ι) (c : ℂ) (n : ℕ) :
    ∃ b : Poly ι, b.IsHomogeneous (n - 1) ∧ wave i k c n = X i ^ n + X k * b := by
  induction n with
  | zero => exact ⟨0, isHomogeneous_zero _ _ _, by simp [wave]⟩
  | succ n ih =>
    cases n with
    | zero => exact ⟨C c, isHomogeneous_C _ _, by simp [wave, mul_comm]⟩
    | succ n =>
      obtain ⟨b, hb, hb'⟩ := ih
      have hw : (wave i k c (n + 1)).IsHomogeneous (n + 1) := by
        simpa [wave] using ((isHomogeneous_X ℂ i).add ((isHomogeneous_X ℂ k).C_mul c)).pow (n + 1)
      refine ⟨b * X i + C c * wave i k c (n + 1),
        (hb.mul (isHomogeneous_X _ _)).add (hw.C_mul _), ?_⟩
      rw [show wave i k c (n + 1 + 1) = wave i k c (n + 1) * (X i + C c * X k)
        by unfold wave;rw [pow_succ], hb', pow_succ (X i) (n + 1)]
      ring

/-- A complex wave in the plane of the selected and distinguished coordinates. -/
def template (e : Option J ≃ ι) (d : J → ℕ) (j : J) : Poly ι :=
  wave (e (some j)) (e none) Complex.I (d j)

lemma diagonal_template (e : Option J ≃ ι) (d : J → ℕ) :
    Diagonal e d (fun j => realPoly (template e d j)) := by
  intro j
  obtain ⟨a, ha, ha'⟩ := wave_expansion (e (some j)) (e none) Complex.I (d j)
  refine ⟨realPoly a, realPoly_hom ha, ?_⟩
  simp only [template, ha', realPoly, map_add, map_mul, map_X, map_pow]
  have h : (C ((2 : ℂ)⁻¹) : Poly ι) * 2 = 1 := by
    rw [←show (C (2 : ℂ) : Poly ι) = 2 by
      rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one, one_add_one_eq_two],
      ←map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
  linear_combination (X (e (some j)) ^ d j) * h

/-- Perturb the given family by a real multiple of the template waves. -/
def vary (p : J → Poly ι) (e : Option J ≃ ι) (d : J → ℕ) (t : ℝ) (j : J) :=
  p j + C (t : ℂ) * template e d j

lemma vary_zero (p : J → Poly ι) (e : Option J ≃ ι) (d : J → ℕ) :
    vary p e d 0 = p := by funext j;simp [vary]

lemma vary_solid [Fintype ι] {p : J → Poly ι} {d : J → ℕ} (e : Option J ≃ ι)
    (hp : ∀ j, Solid (d j) (p j)) (t : ℝ) (j : J) : Solid (d j) (vary p e d t j) :=
  (hp j).plus ((pure_wave (e.injective.ne (by simp)) Complex.I_sq _).scale _)

/-- Common complex zeros after taking real parts of all polynomial coefficients. -/
def common (p : J → Poly ι) : Set (ι → ℂ) := {z | ∀ j, eval z (realPoly (p j)) = 0}
/-- Common complex zeros lying on the quadric where the coordinate squares sum to one. -/
def quadric [Fintype ι] (p : J → Poly ι) : Set (ι → ℂ) :=
  {z ∈ common p | ∑ i, (z i) ^ 2 = 1}

theorem generic_complex [Fintype ι] {p : J → Poly ι} {d : J → ℕ} (e : Option J ≃ ι)
    (hd : ∀ j, 0 < d j) (hp : ∀ j, (p j).IsHomogeneous (d j)) :
    ∀ᶠ t : ℝ in cofinite, (normal (e none) '' (common (vary p e d t) \ {0})).Finite ∧
      (∀ z ∈ common (vary p e d t), z ≠ 0 → z (e none) ≠ 0) ∧
      (quadric (vary p e d t)).Finite := by
  have H := cofinite_pencil hd (fun j => realPoly_hom (hp j)) (diagonal_template e d)
  filter_upwards [Complex.ofReal_injective.tendsto_cofinite.eventually H] with t ht
  have he : common (vary p e d t) =
      pencil (fun j => realPoly (p j)) (fun j => realPoly (template e d j)) (t : ℂ) := by
    ext z
    simp only [common, vary, realPoly_add, realPoly_scale, map_add, map_mul, eval_C, pencil]
  unfold quadric
  rw [he]
  exact ht

end Extremal.Cx
end
