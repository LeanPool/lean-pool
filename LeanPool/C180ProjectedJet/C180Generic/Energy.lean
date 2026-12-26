/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C180ProjectedJet.C180ReviewModel.ProjectedJet
public import LeanPool.C180ProjectedJet.C180Generic.Projection
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! The original third centered jet's gradient term, for the same
constant cometric on the ambient torus and on each reciprocal span.
The coordinate multiplier is checked against the ordinary derivative
on the covering Euclidean coordinate. Fourier orthogonality, not
orthogonality of the three lines in the kinetic metric, cancels it. -/

@[expose] public section

noncomputable section
open Finset AddMonoidAlgebra Complex Submodule
open scoped ComplexConjugate

namespace C180.Generic
open C180.Anchor
open C180.Bank hiding Lattice physical

open Classical in
theorem derivative_single {d : ℕ} (j : Fin d) (k : Lattice d) (c : ℂ) :
    derivativePoly j (single k c) = single k (c * derivWeight j k) := by
  simp [derivativePoly, coeff_single, smul_single, smul_eq_mul]

open Classical in
theorem derivative_coeff {d : ℕ} (P : FourierPoly (Lattice d)) (j : Fin d) (k : Lattice d) :
    (derivativePoly j P).coeff k = P.coeff k * derivWeight j k := by
  classical
  induction P using AddMonoidAlgebra.induction_on with
  | of a =>
      rw [show AddMonoidAlgebra.of ℂ (Lattice d) (Multiplicative.ofAdd a) = single a 1 from rfl,
        derivative_single]
      simp only [coeff_single, Finsupp.single_apply]
      by_cases e : a = k
      · subst a; simp
      · have h : k ≠ a := fun hka => e hka.symm
        simp [h]
  | add P Q p q => simp [map_add, p, q, add_mul]
  | smul c P p => simp [map_smul, p, smul_eq_mul, mul_assoc]

open Classical in
theorem monomial_coordinate_derivative {d : ℕ} (j : Fin d) (k : Lattice d)
    (x : Space d) :
    HasDerivAt (fun t : ℝ => monomial k (fun i => (Function.update x j t i : AddCircle (1 : ℝ))))
      (derivWeight j k * monomial k (fun i => (x i : AddCircle (1 : ℝ)))) (x j) := by
  classical
  let a : ℂ :=
    ∏ i ∈ (Finset.univ.erase j), AddCircle.fourier (k i) (x i : AddCircle (1 : ℝ))
  have form (t : ℝ) :
      monomial k (fun i => (Function.update x j t i : AddCircle (1 : ℝ))) =
        a * AddCircle.fourier (k j) (t : AddCircle (1 : ℝ)) := by
    change (∏ i : Fin d, AddCircle.fourier (k i)
      (Function.update x j t i : AddCircle (1 : ℝ))) = _
    rw [←prod_erase_mul _ _ (mem_univ j), Function.update_self]
    congr 1
    apply prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (ne_of_mem_erase hi)]
  simp_rw [form]
  have atbase := form (x j)
  rw [Function.update_eq_self] at atbase
  rw [atbase]
  simpa only [derivWeight, Complex.ofReal_one, div_one, mul_left_comm] using
    (AddCircle.hasDerivAt_fourier 1 (k j) (x j)).const_mul a

open Classical in
theorem multiplier_coordinate_derivative {d : ℕ} (j : Fin d)
    (P : FourierPoly (Lattice d)) (x : Space d) :
    HasDerivAt (fun t : ℝ => torusMultiplier P (fun i => (Function.update x j t i : AddCircle
      (1 : ℝ))))
      (torusMultiplier (derivativePoly j P) (fun i => (x i : AddCircle (1 : ℝ)))) (x j) := by
  classical
  induction P using AddMonoidAlgebra.induction_on with
  | of k =>
      rw [show AddMonoidAlgebra.of ℂ (Lattice d) (Multiplicative.ofAdd k) = single k 1 from rfl,
        derivative_single]
      simp only [torusMultiplier, physical_single, AddMonoidHom.id_apply, one_mul, one_smul]
      exact monomial_coordinate_derivative j k x
  | add P Q p q =>
      simpa only [map_add, add_apply, Pi.add_apply] using p.fun_add q
  | smul c P p =>
      simpa only [map_smul, smul_apply, smul_eq_mul] using p.const_mul c

open Classical in
/-- Every nonzero Fourier coefficient lies in the specified subspace. -/
def supportedIn {d : ℕ} (P : FourierPoly (Lattice d)) (E : Submodule ℝ (Space d)) : Prop :=
  ∀ k, P.coeff k ≠ 0 → physical k ∈ E

open Classical in
theorem tone_supports_ray {d : ℕ} (k : Lattice d) (z : ℂ) :
    supportedIn (tone k z) (ray k) := by
  intro m hm
  by_cases e : m = k
  · exact e.symm ▸ physical_on_ray k
  by_cases ne : m = -k
  · have he : physical (-k) = -physical k := by ext j; simp [physical]
    rw [ne, he]
    exact (ray k).neg_mem (physical_on_ray k)
  exact (hm (by simp [tone, coeff_single, Ne.symm e, Ne.symm ne])).elim

open Classical in
theorem payload_supports_ray {d : ℕ} {S : Finset (Lattice d)} (h : Lattice d) (z : S → ℂ) :
    supportedIn (payloadLine h z) (ray h) := by
  classical
  intro k hk
  by_contra out
  apply hk
  unfold payloadLine
  rw [coeff_sum, sum_apply]
  apply sum_eq_zero
  intro l hl
  have lr := (mem_filter.mp hl).2
  exact not_not.mp fun ne => out (ray_le_from_point lr (tone_supports_ray _ _ _ ne))

open Classical in
theorem mean_cross_derivative_zero {d : ℕ} {P Q : FourierPoly (Lattice d)}
    {E F : Submodule ℝ (Space d)} (p : supportedIn P E) (q : supportedIn Q F)
    (sep : ∀ k : Lattice d, k ≠ 0 → physical k ∈ E → physical k ∉ F) (i j : Fin d) :
    meanTerm (derivativePoly i P * derivativePoly j Q) = 0 := by
  classical
  by_contra ne
  have hz : (0 : Lattice d) ∈ (derivativePoly i P * derivativePoly j Q).coeff.support :=
    Finsupp.mem_support_iff.mpr ne
  obtain ⟨⟨k, l⟩, h, hkl⟩ := mem_image.mp (support_coeff_mul_subset _ _ hz)
  have hl := mem_product.mp h
  have pk := Finsupp.mem_support_iff.mp hl.1
  have ql := Finsupp.mem_support_iff.mp hl.2
  rw [derivative_coeff] at pk ql
  have k0 : k ≠ 0 := by
    rintro rfl
    exact pk (by simp [derivWeight])
  change k + l = 0 at hkl
  have lneg : l = -k := eq_neg_of_add_eq_zero_right hkl
  have lin : physical l ∈ F := q l (left_ne_zero_of_mul ql)
  have kphys : physical k = -physical l := by
    rw [lneg]
    ext c
    simp [physical]
  exact sep k k0 (p k (left_ne_zero_of_mul pk)) (kphys ▸ F.neg_mem lin)

open Classical in
theorem distinct_real_rays_separate {d : ℕ} {a b : Lattice d}
    (out : physical b ∉ ray a) :
    ∀ k : Lattice d, k ≠ 0 → physical k ∈ ray a → physical k ∉ ray b := by
  intro k k0 ka kb
  exact out (ray_le_from_point ka (reverse_ray k0 kb))

open Classical in
theorem crossGradient_add_left {d : ℕ} (K : Fin d → Fin d → ℝ)
    (P Q T : FourierPoly (Lattice d)) :
    crossGradient K (P + Q) T = crossGradient K P T + crossGradient K Q T := by
  simp only [crossGradient, map_add, add_mul, mul_add, sum_add_distrib]

open Classical in
theorem crossGradient_add_right {d : ℕ} (K : Fin d → Fin d → ℝ)
    (P Q T : FourierPoly (Lattice d)) :
    crossGradient K P (Q + T) = crossGradient K P Q + crossGradient K P T := by
  simp only [crossGradient, map_add, mul_add, sum_add_distrib]

open Classical in
theorem crossGradient_disjoint {d : ℕ} (K : Fin d → Fin d → ℝ) {P Q : FourierPoly (Lattice d)}
    {a b : Lattice d} (p : supportedIn P (ray a)) (q : supportedIn Q (ray b))
    (sep : physical b ∉ ray a) : crossGradient K P Q = 0 := by
  unfold crossGradient
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  rw [←map_mul]
  change (K i j : ℂ) * average (C180.Bank.physical (AddMonoidHom.id (Lattice d)) _) = _
  rw [physical_mean _ (fun _ _ e => e),
    mean_cross_derivative_zero p q (distinct_real_rays_separate sep), mul_zero]

open Classical in
theorem row_gradient_additive {d : ℕ} {S R : Finset (Lattice d)} {rows : Finset (Row d)}
    (K : Fin d → Fin d → ℝ) (s : signedLabels S) (bank : ValidBank S R rows)
    (h : S) (a : Lattice d) (j : (h.val, a) ∈ rows) (z : S → ℂ) (c : R → ℂ) :
    let g := bank.actual _ j
    let P := payloadLine h.val z
    let U := referenceTone ⟨a, g.2.1⟩ c
    let W := referenceTone ⟨a + h.val, g.2.2.1⟩ c
    crossGradient K (P + U + W) (P + U + W) =
      crossGradient K P P + crossGradient K U U + crossGradient K W W := by
  intro g P U W
  have ps : supportedIn P (ray h.val) := payload_supports_ray _ _
  have us : supportedIn U (ray a) := tone_supports_ray _ _
  have ws : supportedIn W (ray (a + h.val)) := tone_supports_ray _ _
  have h0 : h.val ≠ 0 := fun e => s.1 (e ▸ h.property)
  have ab : a + h.val ≠ a := fun e => h0 (add_left_cancel (e.trans (add_zero _).symm))
  have abOut := bank.distinctRays a g.2.1 (a + h.val) g.2.2.1 ab
  have baOut := bank.distinctRays (a + h.val) g.2.2.1 a g.2.1 ab.symm
  have ahOut := bank.offPayload a g.2.1 h.val h.property
  have bhOut := bank.offPayload (a + h.val) g.2.2.1 h.val h.property
  have haOut : physical h.val ∉ ray a := fun e => ahOut (reverse_ray h0 e)
  have hbOut : physical h.val ∉ ray (a + h.val) := fun e => bhOut (reverse_ray h0 e)
  simp only [crossGradient_add_left, crossGradient_add_right,
    crossGradient_disjoint K ps us ahOut, crossGradient_disjoint K us ps haOut,
    crossGradient_disjoint K ps ws bhOut, crossGradient_disjoint K ws ps hbOut,
    crossGradient_disjoint K us ws abOut, crossGradient_disjoint K ws us baOut, zero_add, add_zero]

end C180.Generic
