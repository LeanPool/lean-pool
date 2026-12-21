/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import LeanPool.BinaryMovieApproximation.A62U12.ZJPhaseFlux

/-! Prefix projections with possibly DIFFERENT uniformization rates.  The only
projection inputs are equalities on the original initial rows and on the
original generator acting on pulled-back tests. No occupations are assumed. -/

@[expose] public section
noncomputable section
namespace A62U12.Palm
variable {X Y : Type*} [Fintype X] [Fintype Y]
/-- Real-linear map associated to the killed-clock operator on observables. -/
def Clock.lin (C : Clock X) : (X → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun := C.res
  map_add' v w := by
    funext i; simp only [Clock.res,act,Pi.add_apply,mul_add,Finset.sum_add_distrib]; ring
  map_smul' c v := by
    funext i; simp only [Clock.res,act,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    have hh : (∑ j, C.K i j * (c * v j)) = c*∑ j, C.K i j*v j := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    rw [hh]; ring
theorem Clock.uniqueness (C : Clock X) (v w : X → ℝ) (eq : C.res v = C.res w) : v = w := by
  classical
  funext x
  let P : Clock X := { C with a := fun j => if j=x then 1 else 0,
                              unitStart := by simp, startNonneg := by intro j; split <;> norm_num }
  have eq' : P.res v = P.res w := eq
  have h := P.green_pair v
  rw [eq',P.green_pair] at h
  simpa [P,ite_mul] using h.symm

theorem Clock.surjective_res (C : Clock X) : Function.Surjective C.res :=
  (LinearMap.injective_iff_surjective (f:=C.lin)).mp (fun v w h => C.uniqueness v w h)

theorem projected_green (F : Clock X) (P : Clock Y) (pr : X → Y)
    (ha : ∀ v : Y → ℝ, (∑ x, F.a x * v (pr x)) = ∑ i, P.a i * v i)
    (hg : ∀ v : Y → ℝ, ∀ x, F.res (v ∘ pr) x = P.res v (pr x)) (v : Y → ℝ) :
    (∑ x, F.g x * v (pr x)) = ∑ i, P.g i * v i := by
  obtain ⟨u,rfl⟩ := P.surjective_res v
  simp only [← hg]
  exact (F.green_pair (u ∘ pr)).trans ((ha u).trans (P.green_pair u).symm)

/-- Lift all physical branch potentials to the virtual product. The readout
partition and generator projections force their sum to be the constant 1.
Hence the sum of actual prefix occupations has unit mass, not just the
sum of terminal weights. -/
theorem partition_occupation {B : Type*} [Fintype B] {Y : B → Type*} [∀ b, Fintype (Y b)]
    (F : Clock X) (D : (b : B) → Branch (Y b)) (pr : (b : B) → X → Y b)
    (ha : ∀ b (v : Y b → ℝ), (∑ x, F.a x * v (pr b x)) = ∑ i, (D b).a i * v i)
    (hg : ∀ b (v : Y b → ℝ) x, F.res (v ∘ pr b) x = (D b).toClock.res v (pr b x))
    (partition : ∀ x, ∑ b, (D b).b (pr b x) = 1) :
    (∑ b, ∑ i, (D b).occ i) = 1 := by
  let f (b : B) : X → ℝ := (D b).h ∘ pr b
  have sumH : (∑ b, f b) = fun _ => 1 := by
    apply F.uniqueness
    change F.lin (∑ b, f b) = F.res (fun _ => 1)
    rw [map_sum]; funext x
    simp only [Finset.sum_apply]
    change (∑ b, F.res ((D b).h ∘ pr b) x) = _
    calc
      _ = ∑ b, (D b).b (pr b x) := Finset.sum_congr rfl (fun b _ => (hg b (D b).h x).trans
        ((D b).harmonic _))
      _ = 1 := partition x
      _ = _ := by simp only [Clock.res,act,mul_one,F.stochastic]; ring
  have sumHx (x : X) : ∑ b, (D b).h (pr b x) = 1 := by
    simpa [f,Finset.sum_apply] using congrFun sumH x
  calc
    _ = ∑ b, ∑ x, F.g x * (D b).h (pr b x) := by
      apply Finset.sum_congr rfl; intro b _
      exact (projected_green F (D b).toClock (pr b) (ha b) (hg b) (D b).h).symm
    _ = ∑ x, F.g x := by rw [Finset.sum_comm]; simp only [← Finset.mul_sum,sumHx,mul_one]
    _ = 1 := (green_law F.K F.a F.stochastic F.nonneg F.unitStart F.startNonneg F.rateNonneg).1
end A62U12.Palm
