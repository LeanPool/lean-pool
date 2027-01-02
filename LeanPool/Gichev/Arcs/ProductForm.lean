/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Arcs.Normal

/-!
# Multiplication in a moving quotient
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.ELK
open MvPolynomial Finset Module Filter Topology Division

open Matrix in
theorem moving_solve {U W A : Type} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    (M N : U →ₗ[ℝ] W) (out : U →ₗ[ℝ] A) (hs : Function.Surjective M) :
    ∃ (c : ℝ → ℝ) (P : ℝ → W →ₗ[ℝ] U), c 0 = 1 ∧ Continuous c ∧
      (∀ w, Continuous fun t => out (P t w)) ∧ ∀ t w, (M + t • N) (P t w) = c t • w := by
  classical
  obtain ⟨S, hS⟩ := M.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  let e := (Module.finBasis ℝ W).equivFun
  let F := (e.toLinearMap.comp (N.comp S)).comp e.symm.toLinearMap
  let D (t : ℝ) := 1 + t • F.toMatrix'
  let r := S.comp e.symm.toLinearMap
  let P (t : ℝ) := (r.comp (D t).adjugate.toLin').comp e.toLinearMap
  have hc : Continuous D := continuous_const.add (continuous_id.smul continuous_const)
  have he (t : ℝ) (x : W) : e ((M + t • N) (S x)) = (D t).mulVec (e x) := by
    have hu : M (S x) = x := LinearMap.congr_fun hS x
    simp [D, Matrix.add_mulVec, Matrix.smul_mulVec, LinearMap.toMatrix'_mulVec, F, hu]
  refine ⟨fun t => (D t).det, P, by simp [D], hc.matrix_det, fun w => ?_, fun t w => ?_⟩
  · exact (out.comp r).continuous_of_finiteDimensional.comp
      (hc.matrix_adjugate.matrix_mulVec (continuous_const (y := e w)))
  · apply e.injective
    change e ((M + t • N) (S (e.symm ((D t).adjugate.mulVec (e w))))) = _
    rw [he, e.apply_symm_apply, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
      Matrix.smul_mulVec, Matrix.one_mulVec, map_smul]

variable {n k m : ℕ} {f g h p : Form} {a b : ℝ}

variable {F G : Form}

/-- Continuous reduction of degree-`2m` products along the deformation, up to a common scale. -/
structure ProductData (B : Lift n m f g) (h F G : Form) where
  /-- The scalar multiplier on the product, normalized to one at the central fiber. -/
  scale : ℝ → ℝ
  /-- The coordinates of the scaled product after removing the factor `h^m` modulo the deformed
  ideal. -/
  reduce : ℝ → Form →ₗ[ℝ] (SpaceA n)
  atZero : scale 0 = 1
  cont : Continuous scale
  continuous : ∀ p : Form, Continuous fun t => reduce t p
  relation : ∀ t (p : Form), p.IsHomogeneous (m + m) →
    scale t • p - h ^ m * B.give (reduce t p) ∈ relations (deformation f F t) (deformation g G t)

theorem product_exists (d : SectionData n f g a b) (hm : m = n - 1 + (n - 1))
    (B : Lift n m f g) (hF : F.IsHomogeneous n) (hG : G.IsHomogeneous n) :
    Nonempty (ProductData B (Plane a b) F G) := by
  let h := Plane a b
  let V := SpaceA n × Slice.Pair n (m + m)
  let T : SpaceA n →ₗ[ℝ] slice (m + m) :=
    ((LinearMap.mulLeft ℝ (h ^ m)).comp B.give).codRestrict _
      (fun x => (powers (plane_degree a b) m).mul (B.degree x))
  let M : V →ₗ[ℝ] slice (m + m) := T.coprod (Slice.mult (m + m) d.hf d.hg)
  let N : V →ₗ[ℝ] slice (m + m) := (Slice.mult (m + m) hF hG).comp (LinearMap.snd _ _ _)
  have hs : Function.Surjective M := by
    intro w
    obtain ⟨z, hz, he⟩ := normal d hm B m (p := w.val) w.property
    have hw : w.val - h ^ m * B.give (B.red z) ∈ relations f g := by
      apply eq_class.mp
      rw [he, map_mul, map_mul, B.represent hz]
    obtain ⟨a', ha⟩ := (rel_low d.hf d.hg
      (show (w.val - h ^ m * B.give (B.red z)).IsHomogeneous (m + m) from
        IsHomogeneous.sub w.property ((powers (plane_degree a b) m).mul (B.degree _)))).mp hw
    refine ⟨(B.red z, a'), Subtype.ext ?_⟩
    change h ^ m * B.give (B.red z) + (Slice.mult (m + m) d.hf d.hg a').val = _
    rw [ha]
    simp
  obtain ⟨c, P, hc, cc, cp, hP⟩ := moving_solve M N (LinearMap.fst _ _ _) hs
  refine ⟨⟨c, fun t => (LinearMap.fst _ _ _).comp ((P t).comp (project (m + m))),
    hc, cc, fun p => cp _, fun t p hp => ?_⟩⟩
  let y := P t (project (m + m) p)
  let u := y.2.1.val
  let v := y.2.2.val
  have hh := congrArg Subtype.val (hP t (project (m + m) p))
  change h ^ m * B.give y.1 + (u * f + v * g) + t • (u * F + v * G) =
    c t • (project (m + m) p).val at hh
  rw [project_eq hp, smul_eq_C_mul, smul_eq_C_mul] at hh
  refine Ideal.mem_span_pair.mpr ⟨u, v, ?_⟩
  change u * (f + C t * F) + v * (g + C t * G) = c t • p - h ^ m * B.give y.1
  rw [smul_eq_C_mul]
  linear_combination hh

variable {B : Lift n m f g}
theorem ProductData.central (K : ProductData B h F G)
    {q : Form} (hq : q.IsHomogeneous (m + m)) :
    rho f g (h ^ m * B.give (K.reduce 0 q)) = rho f g q := by
  have H := K.relation 0 q hq
  rw [K.atZero, one_smul, deformation_zero, deformation_zero] at H
  exact (eq_class.mpr H).symm

theorem ProductData.unique (K : ProductData B h F G) (hr : Regular f g h)
    {q r : Form} (hq : q.IsHomogeneous (m + m)) (hr' : r.IsHomogeneous m)
    (he : rho f g q = rho f g (h ^ m * r)) : K.reduce 0 q = B.red r := by
  have hu := regular_power hr m ((K.central hq).trans he)
  exact (B.section_eq _).symm.trans ((B.equiv (B.degree _) hr').mpr hu)

end ForgetDB.Harmonics.Signed.Gichev.ELK
