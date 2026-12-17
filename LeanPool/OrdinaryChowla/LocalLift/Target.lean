/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Direct.Projection
public import LeanPool.OrdinaryChowla.Transport.Rational
public import LeanPool.OrdinaryChowla.Progressions.Estimates.PetalComparisonTree

/-! # The actual projected filtration as a transport target

The range of the projected orbit homomorphism is characterized by
the images of the individual layers. We never replace one of these
images by the intersection with an ambient layer.
-/

@[expose] public section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct
namespace Chowla.LocalLift

open Transport (deg)
open Direct (projectOrbit)

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s t : ℕ}
  (F : NilpotentLieFiltration L s) (B : NilpotentLieFiltration M t)
  (π : L →ₗ⁅ℚ⁆ M) (hf : ∀ j, ∀ x ∈ F.layer j, π x ∈ B.layer j)

/-- Filtered target given by the images of the layers under projection. -/
def target : Transport.Target B where
  space j := (F.layer j).map π.toLinearMap
  le := by
    rintro j _ ⟨x, hx, rfl⟩
    exact hf j x hx
  mono _ _ h := Submodule.map_mono (F.antitone h)
  bracket := by
    rintro i j _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨⁅x, y⁆, F.lie_mem hx hy, π.map_lie ..⟩

/-- Build a polynomial trajectory with a given coefficient at each
index, provided zero is used off the given finite support. -/
theorem build {V : Type*} [LieRing V] [LieAlgebra ℚ V] {f : NilpotentLieFiltration V s}
    (S : Finset (Unit →₀ ℕ)) (v : (Unit →₀ ℕ) → V)
    (h : ∀ a, v a ∈ f.layer (deg a)) (hs : ∀ a, v a ≠ 0 → a ∈ S) :
    ∃ u : Transport.Orbit f, ∀ a, coefficients u.log a = v a := by
  let x : VectorPolynomial Unit ℚ V := coefficients.symm (Finsupp.onFinset S v hs)
  have he : ∀ a, coefficients x a = v a := by
    intro a
    rw [show coefficients x = _ from coefficients.apply_symm_apply _, Finsupp.onFinset_apply]
  have hx : f.Adapted (fun _ : Unit => 1) x :=
    (f.adapted_iff_coefficients _ _).mpr fun a => by rw [he]; exact h a
  exact ⟨NilpotentLieFiltration.polynomialOrbitOfLog x hx, he⟩

theorem lift_coefficients
    (y : Transport.Orbit B.realification)
    (P : (Unit →₀ ℕ) → (ℝ ⊗[ℚ] L) → Prop) (hP : ∀ a, P a 0)
    (h : ∀ a, ∃ v ∈ F.realification.layer (deg a),
      realificationLieHom π v = coefficients y.log a ∧ P a v) :
    ∃ x, projectOrbit F B π hf x = y ∧ ∀ a, P a (coefficients x.log a) := by
  classical
  have hi (a : Unit →₀ ℕ) : ∃ v ∈ F.realification.layer (deg a),
      realificationLieHom π v = coefficients y.log a ∧ P a v ∧
      (v ≠ 0 → a ∈ (coefficients y.log).support) := by
    by_cases ha : coefficients y.log a = 0
    · exact ⟨0, Submodule.zero_mem _, (map_zero _).trans ha.symm, hP a,
        fun hn => (hn rfl).elim⟩
    obtain ⟨v, hv, hv', hh⟩ := h a
    exact ⟨v, hv, hv', hh, fun _ => Finsupp.mem_support_iff.mpr ha⟩
  choose v hv he hp hs using hi
  obtain ⟨x, hx⟩ := build _ v hv hs
  refine ⟨x, ?_, fun a => (hx a).symm ▸ hp a⟩
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  change (projectOrbit F B π hf x).log = y.log
  apply coefficients.injective
  ext a
  rw [Direct.projectOrbit_log, coefficients_map, hx]
  exact he a

theorem mem_target (y : Transport.Orbit B.realification) :
    y ∈ (target F B π hf).real.group ↔
      ∀ a, ∃ v ∈ F.realification.layer (deg a),
        realificationLieHom π v = coefficients y.log a := by
  rw [Transport.Target.mem_group]
  apply forall_congr'
  intro a
  change coefficients y.log a ∈ ((F.layer (deg a)).map π.toLinearMap).baseChange ℝ ↔ _
  rw [realification_map]
  rfl

theorem projection_range :
    (projectOrbit F B π hf).range = (target F B π hf).real.group := by
  ext y
  rw [mem_target]
  constructor
  · rintro ⟨x, rfl⟩ a
    refine ⟨coefficients x.log a,
      (F.realification.adapted_iff_coefficients _ _).mp x.adapted a, ?_⟩
    rw [Direct.projectOrbit_log, coefficients_map]
    rfl
  · intro h
    obtain ⟨x, hx, _⟩ := lift_coefficients F B π hf y (fun _ _ => True) (fun _ => trivial)
      (fun a => by obtain ⟨u, hu, he⟩ := h a; exact ⟨u, hu, he, trivial⟩)
    exact ⟨x, hx⟩

theorem projection_surjective
    (hs : ∀ j, (F.layer j).map π.toLinearMap = B.layer j) :
    Function.Surjective (projectOrbit F B π hf) := by
  intro y
  change y ∈ (projectOrbit F B π hf).range
  rw [projection_range, Transport.Target.mem_group]
  intro a
  change coefficients y.log a ∈ ((F.layer (deg a)).map π.toLinearMap).baseChange ℝ
  rw [hs]
  exact (B.realification.adapted_iff_coefficients _ _).mp y.adapted a

end Chowla.LocalLift
