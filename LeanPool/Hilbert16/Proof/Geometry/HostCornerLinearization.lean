/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostCornerOrientation
public import LeanPool.Hilbert16.Proof.Geometry.HostSourceAlgebra
public import LeanPool.Hilbert16.Proof.Geometry.PolynomialJacobian
public import LeanPool.Hilbert16.Proof.Geometry.PolynomialPairJet

/-! # Weighted first jet in the incident factor coordinates

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.2, lines 205–213.
DAG node: `G05_HostCornerLinearization`.
-/

@[expose] public section

noncomputable section
namespace Hilbert16.HostSourceFamily

/-- The first jet of the actual source field in outgoing/incoming factor coordinates.
This holds for every real parameter, without positivity or interpolation hypotheses.

Source: §2.2, lines 205–213. Proof:
Put p=vertex k, i=active k and j=active(previous k). `hostCornerOrientation` gives
F_i(p)=F_j(p)=0, i≠j, D=det(grad F_i(p),grad F_j(p))<0, and negativity of the remaining
factor F_l(p). There is exactly one remaining index l in Fin 3. Set c=F_l(p) and a=cD;
then a>0. Let P have rows dF_i(p), dF_j(p). Its determinant D is nonzero, so its inverse
is the adjugate matrix divided by D; both maps are continuous linear on the real plane.

Evaluate the explicit component polynomials using `eval_component`. Differentiate these
identities to identify the formal partial derivatives with the entries of the geometric
gradients (the standard coordinate equivalence identifies the two versions of the plane).
Apply `polynomialJacobian` to the explicit three-summand field. The product rule at p
leaves only w_i(p)c dF_j(p) Jgrad F_i(p) and
w_j(p)c dF_i(p) Jgrad F_j(p): derivatives of weights, of c, and of rotated gradients
multiply a vanishing factor; the l summand has both F_i and F_j and hence has zero first
jet. The dot products dF_i(Jgrad F_i)=dF_j(Jgrad F_j)=0,
dF_i(Jgrad F_j)=-D and dF_j(Jgrad F_i)=D give
P(DX(p)z)=(-a*w_j(p)*(Pz).1,a*w_i(p)*(Pz).2).
Convert the field derivative to pair coordinates by the chain rule for the standard
continuous linear equivalence. The component labels in `weight` are exactly those of
active(previous k) and active k by the definition of `component`. This proves the formula.
No assumption on the values or signs of the weights enters this first-jet calculation.
-/
theorem hostCornerLinearization {s : ℕ} (d : Data s) (τ : ℝ) (k : Edge s) :
    ∃ (a : ℝ) (P : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)), 0 < a ∧
      ∀ z : ℝ × ℝ,
        P (fderiv ℝ (InvariantSaddles.pairValue (unperturbedField d τ))
          (d.labeling.geometry.vertex k) z) =
        (-a * MvPolynomial.eval (InvariantSaddles.coordinates (d.labeling.geometry.vertex k))
            (weight d (component d.labeling.geometry (previous k)) τ) * (P z).1,
          a * MvPolynomial.eval (InvariantSaddles.coordinates (d.labeling.geometry.vertex k))
            (weight d (component d.labeling.geometry k) τ) * (P z).2) := by
  let g := d.labeling.geometry
  let p := g.vertex k
  let i := g.active k
  let j := g.active (previous k)
  let C : Fin 3 → PerturbationFamily.Component := ![.A, .B, .C]
  let F := fun r ↦ PerturbationFamily.componentPolynomial (perturbationData d) (C r)
  let W := fun r ↦ weight d (C r) τ
  let ev := MvPolynomial.eval (InvariantSaddles.coordinates p)
  let G := fun r ↦ (ev (MvPolynomial.pderiv 0 (F r)), ev (MvPolynomial.pderiv 1 (F r)))
  obtain ⟨hi, hj, hij, hdet, hneg⟩ := hostCornerOrientation d k
  change ChebyshevGeometry.factor s i p = 0 at hi
  change ChebyshevGeometry.factor s j p = 0 at hj
  change i ≠ j at hij
  have heval (r : Fin 3) (x : ℝ × ℝ) :
      MvPolynomial.eval (InvariantSaddles.coordinates x) (F r) =
        ChebyshevGeometry.factor s r x := by
    have h := eval_component d (C r) x
    fin_cases r <;>
      simpa [F, C, ChebyshevGeometry.factor, SamplingData.componentValue] using h
  have hgrad (r : Fin 3) : G r = ChebyshevGeometry.gradient s r p := by
    let E := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
    have hd := (hasFDerivAt_pi.mp
      ((polynomialJacobian (fun _ ↦ F r)).2.1 (InvariantSaddles.coordinates p)).1 0).comp
        p E.symm.hasFDerivAt
    change HasFDerivAt
      (fun x ↦ MvPolynomial.eval (InvariantSaddles.coordinates x) (F r)) _ p at hd
    rw [funext (heval r)] at hd
    rw [ChebyshevGeometry.gradient, hd.fderiv]
    simp [G, ev, ContinuousLinearMap.comp_apply, Fin.sum_univ_two, E,
      InvariantSaddles.coordinates]
  have hei : ev (F i) = 0 := (heval i p).trans hi
  have hej : ev (F j) = 0 := (heval j p).trans hj
  obtain ⟨l, hli, hlj⟩ : ∃ l : Fin 3, l ≠ i ∧ l ≠ j := by
    exact (by decide : ∀ i j : Fin 3, ∃ l : Fin 3, l ≠ i ∧ l ≠ j) i j
  have hc : ev (F l) < 0 := by
    rw [heval]
    exact hneg l hli hlj
  let D := (G i).1 * (G j).2 - (G i).2 * (G j).1
  have hD : D < 0 := by simpa only [D, hgrad] using hdet
  have hDn : D ≠ 0 := ne_of_lt hD
  let P₀ : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun z ↦ ((G i).1 * z.1 + (G i).2 * z.2,
        (G j).1 * z.1 + (G j).2 * z.2)
      invFun := fun z ↦ (((G j).2 * z.1 - (G i).2 * z.2) / D,
        (-(G j).1 * z.1 + (G i).1 * z.2) / D)
      map_add' := by intro x y; ext <;> dsimp <;> ring
      map_smul' := by intro c x; ext <;> dsimp <;> ring
      left_inv := by intro z; ext <;> dsimp <;> field_simp [hDn] <;> dsimp [D] <;> ring
      right_inv := by intro z; ext <;> dsimp <;> field_simp [hDn] <;> dsimp [D] <;> ring }
  let P := P₀.toContinuousLinearEquiv
  have hP (z : ℝ × ℝ) : P z =
      ((G i).1 * z.1 + (G i).2 * z.2, (G j).1 * z.1 + (G j).2 * z.2) := rfl
  have hjet : ∀ z : ℝ × ℝ,
      fderiv ℝ (InvariantSaddles.pairValue (unperturbedField d τ)) p z =
        (ev (W i) * ev (F l) * ((G j).1 * z.1 + (G j).2 * z.2)) •
          (-(G i).2, (G i).1) +
        (ev (W j) * ev (F l) * ((G i).1 * z.1 + (G i).2 * z.2)) •
          (-(G j).2, (G j).1) := by
    intro z
    rw [InvariantSaddles.pairValue_fderiv]
    have hcoord := ((polynomialJacobian (unperturbedField d τ)).2.1
      (InvariantSaddles.coordinates p)).2.2.1 (InvariantSaddles.coordinates z)
    change (fderiv ℝ (Hilbert16Target.fieldValue (unperturbedField d τ))
      (InvariantSaddles.coordinates p) (InvariantSaddles.coordinates z) 0,
      fderiv ℝ (Hilbert16Target.fieldValue (unperturbedField d τ))
      (InvariantSaddles.coordinates p) (InvariantSaddles.coordinates z) 1) = _
    simp only [hcoord, Fin.sum_univ_two]
    generalize hi' : i = ii at hei hij hli ⊢
    generalize hj' : j = jj at hej hij hlj ⊢
    generalize hl' : l = ll at hli hlj ⊢
    fin_cases ii <;> fin_cases jj <;> fin_cases ll <;>
      try contradiction
    all_goals
      dsimp [F, C, PerturbationFamily.componentPolynomial, ev,
        InvariantSaddles.coordinates] at hei hej
      dsimp [G, W, F, C, PerturbationFamily.componentPolynomial]
      ext <;>
        simp only [unperturbedField, rotatedGradient, PerturbationFamily.gradient,
          PerturbationFamily.complementProduct, MvPolynomial.pderiv_mul,
          ev, InvariantSaddles.coordinates, map_add, map_mul, map_neg,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Fin.isValue, one_ne_zero, reduceIte] <;>
        simp only [hei, hej, zero_mul, mul_zero, zero_add, add_zero] <;> ring
  have hlabel (e : Edge s) : C (g.active e) = component g e := by
    unfold component
    generalize g.active e = r
    fin_cases r <;> rfl
  refine ⟨ev (F l) * D, P, mul_pos_of_neg_of_neg hc hD, ?_⟩
  intro z
  change P (fderiv ℝ (InvariantSaddles.pairValue (unperturbedField d τ)) p z) = _
  rw [hjet, hP, hP]
  have hwi : W i = weight d (component g k) τ := by dsimp [W, i]; rw [hlabel]
  have hwj : W j = weight d (component g (previous k)) τ := by
    dsimp [W, j]; rw [hlabel]
  rw [← hwi, ← hwj]
  ext <;> dsimp [D] <;> ring

end Hilbert16.HostSourceFamily
