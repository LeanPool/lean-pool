/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanStressEnergyDerivation. -/
module

public import LeanPool.C19Core.Extensions.CoarseGraining.AreaLongWave

/-! # Centered longitudinal momentum and kinetic stress -/

@[expose] public section
namespace StressEnergy.Momentum

open LeanDirac C19Core.CoarseGraining
open scoped BigOperators

noncomputable section

variable {V S : Type*} [AddCommGroup V] [Module ℝ V]

/-- Two-step spatial difference before division by twice the site spacing. -/
def span (q : S → V) (left right : S) : V := q right - q left

/-- Signed momentum readout in native lattice units, multiplied by the time step
and lattice spacing. The two layers are weighted equally in the spatial difference. -/
def layerMomentum (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (p q : S → V) (left i right : S) : ℝ :=
  -B (q i - p i) (span p left right + span q left right) / 4

/-- Momentum flux from the two kinetic time links at one spatial interface. -/
def kineticFlux (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (p q r : S → V) (i j : S) : ℝ :=
  (B (r i - q i) (r j - q j) + B (q i - p i) (q j - p j)) / 4

/-- Flux of a spatially quadratic bond channel, with the squared time step retained. -/
def springFlux (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (k tau : ℝ) (q : S → V) (i j : S) : ℝ :=
  tau * k / 2 * B (q j - q i) (q j - q i)

/-- The exact centered product rule for the measured momentum. Its right side
is the force kick contracted against a spatial difference of the middle layer. -/
theorem centered_momentum (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (symm : ∀ x y, B x y = B y x) (p q r : S → V) (left i right : S) :
    layerMomentum B q r left i right - layerMomentum B p q left i right +
        (kineticFlux B p q r i right - kineticFlux B p q r left i) =
      -B (r i - (2 : ℝ) • q i + p i) (span q left right) / 2 := by
  unfold layerMomentum kineticFlux
  rw [symm (r left - q left) (r i - q i), symm (q left - p left) (q i - p i)]
  simp only [span, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Contracting the symmetric second difference with the centered first difference
yields a difference of quadratic bond stresses. -/
theorem spring_contraction (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (symm : ∀ x y, B x y = B y x) (x l r : V) :
    B ((r - x) + (l - x)) (r - l) = B (r - x) (r - x) - B (x - l) (x - l) := by
  rw [show r - l = (r - x) + (x - l) by abel,
    show l - x = -(x - l) by abel]
  simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply]
  rw [symm (r - x) (x - l)]
  ring

/-- A quadratic wave channel has an exact centered flux law with a separately
specified source. There is no time-discretization remainder for this pairing. -/
theorem quadratic_channel_balance (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (symm : ∀ x y, B x y = B y x) (k tau : ℝ) (p q r : S → V) (left i right : S)
    (source : V)
    (update : r i - (2 : ℝ) • q i + p i =
      tau • (k • ((q right - q i) + (q left - q i)) + source)) :
    layerMomentum B q r left i right - layerMomentum B p q left i right +
        ((kineticFlux B p q r i right + springFlux B k tau q i right) -
          (kineticFlux B p q r left i + springFlux B k tau q left i)) =
      -tau * B source (span q left right) / 2 := by
  have h := centered_momentum B symm p q r left i right
  rw [update] at h
  simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul] at h
  have sp := spring_contraction B symm (q i) (q left) (q right)
  rw [← show span q left right = q right - q left by rfl] at sp
  simp only [map_add, LinearMap.add_apply] at sp
  rw [sp] at h
  unfold springFlux
  linarith

theorem real_pair_comm (a b : C3) : c3RealPair a b = c3RealPair b a := by
  unfold c3RealPair
  apply Finset.sum_congr rfl
  intro j _
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem real_pair_smul_left (a : ℝ) (u v : C3) :
    c3RealPair (a • u) v = a * c3RealPair u v := by
  have heq : a • u = c3ScaleReal a u := by
    funext j
    simp only [Pi.smul_apply, c3ScaleReal, Complex.real_smul]
  rw [heq, realPair_scale_left]

/-- The real pairing of the native complex components, as a bilinear map. -/
def vectorPair : C3 →ₗ[ℝ] C3 →ₗ[ℝ] ℝ where
  toFun u := {
    toFun := c3RealPair u
    map_add' := realPair_add_right u
    map_smul' := fun a v => by
      change c3RealPair u (a • v) = a * c3RealPair u v
      rw [real_pair_comm u, real_pair_smul_left, real_pair_comm v u] }
  map_add' u v := by
    apply LinearMap.ext
    intro w
    change c3RealPair (u + v) w = c3RealPair u w + c3RealPair v w
    rw [real_pair_comm (u + v), realPair_add_right,
      real_pair_comm w u, real_pair_comm w v]
  map_smul' a u := by
    apply LinearMap.ext
    intro w
    exact real_pair_smul_left a u w

theorem vectorPair_comm (u v : C3) : vectorPair u v = vectorPair v u := real_pair_comm u v

/-- Measure two fields with explicit weights, using the native kinetic normalization
when both weights are one. -/
def sitePair (psiWeight chiWeight : ℝ) : SiteVector →ₗ[ℝ] SiteVector →ₗ[ℝ] ℝ where
  toFun u := psiWeight • (vectorPair u.1).comp (LinearMap.fst ℝ C3 C3) +
    chiWeight • (vectorPair u.2).comp (LinearMap.snd ℝ C3 C3)
  map_add' u v := by
    apply LinearMap.ext
    intro w
    change psiWeight * vectorPair (u.1 + v.1) w.1 + chiWeight * vectorPair (u.2 + v.2) w.2 =
      (psiWeight * vectorPair u.1 w.1 + chiWeight * vectorPair u.2 w.2) +
        (psiWeight * vectorPair v.1 w.1 + chiWeight * vectorPair v.2 w.2)
    simp only [map_add, LinearMap.add_apply]
    ring
  map_smul' a u := by
    apply LinearMap.ext
    intro w
    change psiWeight * vectorPair (a • u.1) w.1 + chiWeight * vectorPair (a • u.2) w.2 =
      a * (psiWeight * vectorPair u.1 w.1 + chiWeight * vectorPair u.2 w.2)
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring

theorem sitePair_apply (a b : ℝ) (x y : SiteVector) :
    sitePair a b x y = a * c3RealPair x.1 y.1 + b * c3RealPair x.2 y.2 := rfl

theorem sitePair_comm (a b : ℝ) (x y : SiteVector) : sitePair a b x y = sitePair a b y x := by
  simp only [sitePair_apply, real_pair_comm x.1 y.1, real_pair_comm x.2 y.2]

end
end StressEnergy.Momentum
