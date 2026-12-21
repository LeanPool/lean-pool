/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LocalLift.Factor
public import LeanPool.OrdinaryChowla.LocalLift.Native
public import LeanPool.OrdinaryChowla.LocalLift.Target
public import LeanPool.OrdinaryChowla.StepDrop.Statement
public import LeanPool.OrdinaryChowla.Transport.Products

/-! # From the subgroup criterion to local factors

Membership of the middle polynomial in a rational subgroup is used
coefficient by coefficient. On the restricted subgroup the image of
each layer is exactly the intersection with the original layer.
-/

@[expose] public section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open Real (exp)
open scoped TensorProduct
namespace Chowla.Minimax
open LocalLift
open Transport (Quality deg wrap)
variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e k : ℕ} {p H u : ℝ}
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M}

theorem subgroup_layers (F : NilpotentLieFiltration L s) (K : LieSubalgebra ℚ L) :
    ∀ j, ∀ x ∈ (F.restrictLieSubalgebra K).layer j, K.incl x ∈ F.layer j :=
  fun _ _ hx => hx

/-- Embed a polynomial orbit of the subgroup in the ambient orbit group. -/
abbrev subgroupOrbit (F : NilpotentLieFiltration L s) (K : LieSubalgebra ℚ L) :=
  Direct.projectOrbit (F.restrictLieSubalgebra K) F K.incl (subgroup_layers F K)

theorem inside_range {K : LieSubalgebra ℚ L}
    (y : Transport.Orbit D.filtration.realification)
    (hy : StepDrop.Inside D K (wrap D.filtration y)) :
    y ∈ (subgroupOrbit D.filtration K).range := by
  have hl (j : ℕ) :
      ((D.filtration.restrictLieSubalgebra K).layer j).map K.incl.toLinearMap =
        D.filtration.layer j ⊓ K.toSubmodule := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨hv, v.property⟩
    · rintro ⟨hx, hx'⟩
      exact ⟨⟨x, hx'⟩, hx, rfl⟩
  rw [subgroupOrbit, projection_range (D.filtration.restrictLieSubalgebra K) D.filtration
    K.incl (subgroup_layers D.filtration K), Transport.Target.mem_group]
  intro a
  change coefficients y.log a ∈ (((D.filtration.restrictLieSubalgebra K).layer
    (deg a)).map K.incl.toLinearMap).baseChange ℝ
  rw [hl, realification_inf]
  exact ⟨(D.filtration.realification.adapted_iff_coefficients _ _).mp y.adapted a, hy a⟩

theorem split_quality {K : LieSubalgebra ℚ L} (hH : 0 < H)
    {x : Transport.Orbit D.filtration.realification}
    (hs : StepDrop.Split D (wrap D.filtration x) K H u) :
    ∃ a y r, Quality D.filtration D.basis H ⌈exp u⌉₊ a r ∧
      a * subgroupOrbit D.filtration K y * r = x := by
  obtain ⟨a, y, r, m, he, ha, hm, hm', hr, hy⟩ := hs
  let W := wrap D.filtration
  obtain ⟨z, hz⟩ := inside_range (D:=D) (K:=K) (W.symm y) hy
  refine ⟨W.symm a, z, W.symm r, ⟨?_, m, hm, Nat.cast_le.mp (hm'.trans (Nat.le_ceil _)),
    Transport.wrapped_grid.mpr hr⟩, ?_⟩
  · exact (Transport.wrapped_slow hH).mpr
      (D.filtration.polynomialSlowBound_mono D.basis StepDrop.wt
        (fun _ => H) (fun _ => hH) (Nat.le_ceil _) a ha)
  · rw [hz, ← map_mul, ← map_mul, he]
    exact W.symm_apply_apply x

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem factors_of_split (A : Data D B π k p) {N Q r : ℕ} (hH : 0 < H)
    {K : LieSubalgebra ℚ L} {b : Fin r} {x : Transport.Orbit D.filtration.realification}
    {g : Transport.Orbit B.filtration.realification}
    (hs : StepDrop.Split D (D.filtration.realification.polynomialOrbitCoordinates
      StepDrop.wt x) K H u)
    (hx : A.orbit.π x = Transport.progression B.filtration.realification r b g)
    (F : ℕ → D.Space → ℂ) :
    (A.orbit.factors (Transport.progression B.filtration.realification) g N Q
      (subgroupOrbit D.filtration K) (Quality D.filtration D.basis H ⌈exp u⌉₊))
        r b F (A.orbit.read x) := by
  obtain ⟨a, y, z, hq, he⟩ := split_quality (D:=D) (x:=x) hH hs
  exact ⟨a, y, z, hq, (congrArg A.orbit.π he).trans hx, congrArg A.orbit.read he⟩

end Chowla.Minimax
