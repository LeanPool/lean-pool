/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Signed.Centers
public import LeanPool.Gichev.Angular.Invariant

/-! # Choosing the line at infinity

A product of nonzero linear forms is nonzero somewhere on the sphere.
Taking this point as the pole puts every real intersection in the affine chart.
The rotation induces an explicit equivalence on common zeros. -/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed
open MvPolynomial Finset Angular.Cartesian

variable {f g : Form}

theorem pole_exists (f g : Form) [Finite (SphereZero f g)] :
    ∃ u : Sphere, ∀ z : SphereZero f g, inner ℝ u.val z.val.val ≠ 0 := by
  let : Fintype (SphereZero f g) := Fintype.ofFinite _
  let l (z : SphereZero f g) : Form := ∑ i, C (z.val.val i) * X i
  have he (z : SphereZero f g) (u : Sphere) : value (l z) u = inner ℝ u.val z.val.val := by
    rw [value, PiLp.inner_apply]
    simp only [l, map_sum, map_mul, eval_C, eval_X, Real.inner_apply]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have hn (z : SphereZero f g) : l z ≠ 0 := by
    intro hz
    have hu := he z z.val
    rw [hz, real_inner_self_eq_norm_sq] at hu
    simp [value] at hu
  have hh (z : SphereZero f g) : (l z).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ (fun i _ => (isHomogeneous_X ℝ i).C_mul _)
  obtain ⟨u, hu⟩ := on_sphere_ne_zero
    (IsHomogeneous.prod univ l (fun _ => 1) (fun z _ => hh z))
    (prod_ne_zero_iff.mpr fun z _ => hn z)
  rw [value, map_prod] at hu
  exact ⟨u, fun z => by rw [← he]; exact prod_ne_zero_iff.mp hu z (mem_univ _)⟩

/-- The orthogonal coordinate change to the frame chosen at `u`. -/
def axesRotation (T : Law.Frames) (u : Sphere) := (frameBasis _ (T.ortho u)).repr

theorem rotated_value (T : Law.Frames) (u z : Sphere) (f : Form) :
    value (Law.inFrame T u f) z = value f (move (axesRotation T u).symm z) := by
  let B := frameBasis _ (T.ortho u)
  have he := B.sum_repr_symm z.val
  rw [show ⇑B = T.axis u from frameBasis_eq _ _] at he
  rw [value, value, Law.inFrame, eval_subst]
  congr 2
  funext i
  change eval (coords z.val) (∑ j, C (T.axis u j i) * X j) = B.repr.symm z.val i
  rw [← he, map_sum, Fin.sum_univ_three, Fin.sum_univ_three]
  simp [coords, PiLp.add_apply, PiLp.smul_apply, mul_comm]

/-- The bijection sending common zeros in the rotated frame back to the original sphere. -/
def rotateZeros (T : Law.Frames) (u : Sphere) (f g : Form) :
    SphereZero (Law.inFrame T u f) (Law.inFrame T u g) ≃ SphereZero f g where
  toFun z := ⟨move (axesRotation T u).symm z.val, by
    rw [← rotated_value, ← rotated_value]; exact z.property⟩
  invFun z := ⟨move (axesRotation T u) z.val, by
    have he : move (axesRotation T u).symm (move (axesRotation T u) z.val) = z.val :=
      Subtype.ext ((axesRotation T u).symm_apply_apply _)
    rw [rotated_value, rotated_value, he]
    exact z.property⟩
  left_inv z := Subtype.ext (Subtype.ext ((axesRotation T u).apply_symm_apply _))
  right_inv z := Subtype.ext (Subtype.ext ((axesRotation T u).symm_apply_apply _))

theorem rotate_finite (T : Law.Frames) (u : Sphere) [Finite (SphereZero f g)] :
    Finite (SphereZero (Law.inFrame T u f) (Law.inFrame T u g)) :=
  Finite.of_equiv _ (rotateZeros T u f g).symm

theorem avoid_infinity (T : Law.Frames) (f g : Form) [Finite (SphereZero f g)] :
    ∃ u : Sphere, NoRealInfinity (Law.inFrame T u f) (Law.inFrame T u g) := by
  obtain ⟨u, hu⟩ := pole_exists f g
  refine ⟨u, fun z => ?_⟩
  let B := frameBasis _ (T.ortho u)
  have he := B.repr_apply_apply (B.repr.symm z.val.val) 2
  rw [B.repr.apply_symm_apply, show ⇑B = T.axis u from frameBasis_eq _ _, T.north] at he
  change z.val.val 2 ≠ 0
  rw [he]
  exact hu (rotateZeros T u f g z)

open Filter Topology

/-- Starting with the hypotheses of the signed bound, choose orthonormal
coordinates with no real common zero at infinity. Every sufficiently
small positive radius works for all centers simultaneously. -/
theorem charts {n : ℕ} (T : Law.Frames) (hn : 0 < n) (hf : Harmonic n f)
    (hg : Harmonic n g) [Finite (SphereZero f g)] :
    ∃ u : Sphere,
      let F := Law.inFrame T u f
      let G := Law.inFrame T u g
      Harmonic n F ∧ Harmonic n G ∧ NoRealInfinity F G ∧ Finite (AffineZero F G) ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ D : Chart (AffineZero F G) n F G,
        D.center = Subtype.val ∧ D.radius = (fun _ => r) ∧
        ∀ p, ∀ E : Rows n F G (D.center p), D.moment p = average E.det := by
  obtain ⟨u, hu⟩ := avoid_infinity T f g
  have hF := frame_harmonic T u hf
  have hG := frame_harmonic T u hg
  let : Finite (SphereZero (Law.inFrame T u f) (Law.inFrame T u g)) := rotate_finite T u
  refine ⟨u, hF, hG, hu, finite_affine hF.1 hG.1, ?_⟩
  filter_upwards [chart_exists hF.1 hG.1] with r hr
  obtain ⟨D, h₁, h₂, _⟩ := hr
  exact ⟨D, h₁, h₂, fun p E => (D.rows p).independent E hF hG hn⟩

end ForgetDB.Harmonics.Signed
