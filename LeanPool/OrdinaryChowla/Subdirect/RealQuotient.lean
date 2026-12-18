/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Subdirect.Quotient
public import LeanPool.OrdinaryChowla.Subdirect.RealForm
public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.FilteredAdjointFirstBracket
public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.LinearBCHAbelian

/-! # Real BCH laws in horizontal and scalar coordinates -/

@[expose] public section
noncomputable section

open scoped TensorProduct
open OAI.Erdos3

namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

theorem lieBCH_quadratic_mod (hs : 2 ≤ s) (x y : L) :
    lieBCH s x y - (x + y + (1 / 2 : ℚ) • ⁅x, y⁆) ∈ layer L 2 := by
  let I := layer L 2
  have h₂ : LieModule.lowerCentralSeries ℚ (L ⧸ I) (L ⧸ I) 2 = ⊥ := by
    rw [← LieIdeal.lowerCentralSeries_map_eq 2 (lieQuotientMap_surjective I),
      LieIdeal.map_eq_bot_iff]
    exact fun z hz => (lieQuotientMap_eq_zero I z).mpr hz
  apply (lieQuotientMap_eq_zero I _).mp
  rw [map_sub, map_lieBCH, lieBCH_eq_quadratic_of_step_two hs h₂,
    map_add, map_add, map_smul, LieHom.map_lie, sub_self]

theorem linearMap_quadratic {V : Type*} [AddCommGroup V] [Module ℚ V]
    (f : L →ₗ[ℚ] V) (hf : ∀ x y z : L, f ⁅x, ⁅y, z⁆⁆ = 0)
    (hs : 2 ≤ s) (x y : L) :
    f (lieBCH s x y) = f x + f y + (1 / 2 : ℚ) • f ⁅x, y⁆ := by
  have h : (layer L 2).toSubmodule ≤ LinearMap.ker f := by
    refine layer_le (n := 1) ?_
    intro a b hb
    have hu : comm L ≤ LinearMap.ker (f.comp (LieAlgebra.ad ℚ L a)) :=
      comm_le (fun y z => hf a y z)
    exact hu hb
  have he := LinearMap.mem_ker.mp (h (lieBCH_quadratic_mod hs x y))
  rwa [map_sub, sub_eq_zero, map_add, map_add, map_smul] at he

end Chowla.Subdirect

namespace Chowla.Subdirect.Frame

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s m : ℕ} (F : Frame L m)

/-- Realification of the projection to horizontal coordinates. -/
def realHorizontal : (ℝ ⊗[ℚ] L) →ₗ[ℝ] (Fin F.k → ℝ) :=
  LinearMap.pi fun i => realForm ((LinearMap.proj i).comp F.horizontal)

/-- Realification of the scaled central coordinate. -/
def realScalar : (ℝ ⊗[ℚ] L) →ₗ[ℝ] ℝ := realForm F.scalar

@[simp] theorem realHorizontal_tmul (r : ℝ) (x : L) :
    F.realHorizontal (r ⊗ₜ[ℚ] x) = r • fun i => (F.horizontal x i : ℝ) := by
  funext i
  exact realForm_tmul _ _ _

@[simp] theorem realScalar_tmul (r : ℝ) (x : L) :
    F.realScalar (r ⊗ₜ[ℚ] x) = r * F.scalar x :=
  realForm_tmul _ _ _

theorem realHorizontal_bracket (x y : ℝ ⊗[ℚ] L) : F.realHorizontal ⁅x, y⁆ = 0 := by
  funext i
  exact realForm_lie (χ := (LinearMap.proj i).comp F.horizontal)
    (fun a b => congrFun (F.horizontal_bracket a b) i) x y

theorem realScalar_bracket (x y : ℝ ⊗[ℚ] L) :
    F.realScalar ⁅x, y⁆ =
      2 * F.bracket.apply (F.realHorizontal x) (F.realHorizontal y) := by
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
    induction y using TensorProduct.inductionOn with
    | tmul t y =>
      rw [LieAlgebra.ExtendScalars.bracket_tmul, F.realScalar_tmul, F.scalar_bracket,
        F.realHorizontal_tmul, F.realHorizontal_tmul,
        F.bracket.smul_left, F.bracket.smul_right]
      unfold Chowla.PrimeTwist.Spectrum.Bracket.apply
      push_cast
      ring
    | add x y hx hy =>
      rw [lie_add, map_add, map_add, F.bracket.add_right, hx, hy, mul_add]
  | add x y hx hy =>
    rw [add_lie, map_add, map_add, F.bracket.add_left, hx, hy, mul_add]

theorem realHorizontal_BCH (hs : 1 ≤ s) (x y : ℝ ⊗[ℚ] L) :
    F.realHorizontal (lieBCH s x y) = F.realHorizontal x + F.realHorizontal y :=
  linearMap_lieBCH_eq_add (F.realHorizontal.restrictScalars ℚ)
    F.realHorizontal_bracket hs x y

theorem realScalar_BCH (hs : 2 ≤ s) (x y : ℝ ⊗[ℚ] L) :
    F.realScalar (lieBCH s x y) = F.realScalar x + F.realScalar y +
      F.bracket.apply (F.realHorizontal x) (F.realHorizontal y) := by
  have hz (a b c : ℝ ⊗[ℚ] L) : F.realScalar ⁅a, ⁅b, c⁆⁆ = 0 := by
    rw [F.realScalar_bracket, F.realHorizontal_bracket]
    simp [Chowla.PrimeTwist.Spectrum.Bracket.apply]
  refine (linearMap_quadratic (F.realScalar.restrictScalars ℚ) hz hs x y).trans ?_
  simp only [LinearMap.restrictScalars_apply, F.realScalar_bracket, Rat.smul_def]
  push_cast
  ring

/-- The real quotient remains onto the entire product. -/
theorem real_surjective : Function.Surjective (F.realHorizontal.prod F.realScalar) := by
  classical
  rintro ⟨x, t⟩
  choose u hu using F.quotient_surjective
  let v (i : Fin F.k) := u (Pi.single i 1, 0)
  let z := u (0, 1)
  have hv (i) : F.horizontal (v i) = Pi.single i 1 :=
    congrArg Prod.fst (hu (Pi.single i 1, 0))
  have hw (i) : F.scalar (v i) = 0 := congrArg Prod.snd (hu (Pi.single i 1, 0))
  have hz : F.horizontal z = 0 := congrArg Prod.fst (hu (0, 1))
  have ht : F.scalar z = 1 := congrArg Prod.snd (hu (0, 1))
  refine ⟨(∑ i, x i ⊗ₜ[ℚ] v i) + t ⊗ₜ[ℚ] z, Prod.ext ?_ ?_⟩
  · change F.realHorizontal _ = x
    funext j
    simp [map_sum, hv, hz, Finset.sum_apply, Pi.single_apply, apply_ite ((↑) : ℚ → ℝ), mul_ite]
  · change F.realScalar _ = t
    simp [map_sum, hw, ht]

end Chowla.Subdirect.Frame
