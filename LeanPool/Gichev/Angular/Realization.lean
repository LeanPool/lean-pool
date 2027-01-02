/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Angular.Choices

/-! Every normalized coefficient vector lifts to a homogeneous harmonic
polynomial. This is the converse of the Cartesian expansion theorem. -/

@[expose] public section
noncomputable section
open Real Finset
namespace ForgetDB.Harmonics.Angular
variable {n : ℕ}

theorem Polar.ext_value {P Q : Polar n}
    (h : ∀ z ∈ Set.Icc (-1 : ℝ) 1, ∀ t, P.value z t = Q.value z t) : P = Q := by
  have he : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, ∀ t, (P.add (Q.mul (-1))).value z t = 0 := by
    intro z hz t
    rw [value_add, value_mul, h z (Set.Ioo_subset_Icc_self hz) t]
    ring
  obtain ⟨hz, hc, hs⟩ := Polar.unique _ he
  simp only [Polar.add, Polar.mul, map_neg, map_one, neg_one_mul, ← sub_eq_add_neg,
    sub_eq_zero] at hz hc hs
  exact (Polar.mk.injEq P.zonal P.co P.si Q.zonal Q.co Q.si).mpr ⟨hz, funext hc, funext hs⟩

namespace Expansion
open Polynomial

/-- The radial polynomials of a harmonic expansion in the normalized Rodrigues basis. -/
def polar (F : Expansion n) : Polar n :=
  ⟨C F.zonal * base n 0, fun i => C (F.modes i).a * q i, fun i => C (F.modes i).b * q i⟩

theorem polar_value (F : Expansion n) (h t : ℝ) : F.polar.value h t = F.value h t := by
  unfold Polar.value Expansion.value harmonic wave
  rw [polar, eval_mul, eval_C]
  congr 1
  refine sum_congr rfl fun _ _ => ?_
  simp only [Polar.coeff, Polar.amp, mode, amplitude, radialPart, eval_mul, eval_C]
  ring

theorem polar_lap (F : Expansion n) (h t : ℝ) : F.polar.lap.value h t = 0 := by
  simp [polar, Polar.lap, q, residual_linear, residual_base, Polar.value, wave, Polar.coeff, mode]

end Expansion

namespace Cartesian
open MvPolynomial

/-- Homogeneity and the specified values on the unit sphere force the
Laplacian to vanish, including for degrees zero and one. -/
theorem harmonic_of_expansion {p : R} {F : Expansion n} (hp : p.IsHomogeneous n)
    (he : ∀ h ∈ Set.Icc (-1 : ℝ) 1, ∀ t, eval (point h t) p = F.value h t) :
    Signed.Harmonic n p := by
  obtain ⟨P, hP⟩ := polar_exists hp
  have hq : P = F.polar := by
    apply Polar.ext_value
    intro h hh t
    rw [F.polar_value, ← he h hh t, (hP h hh t).1]
  have hl : (lap p).IsHomogeneous (n - 1 - 1) :=
    IsHomogeneous.sum _ _ _ (fun _ _ => hp.pderiv.pderiv)
  refine ⟨hp, ext_sphere hl (isHomogeneous_zero _ _ _) ?_⟩
  intro h hh t
  change eval (point h t) (lap p) = eval (point h t) 0
  rw [(hP h hh t).2, hq, F.polar_lap, map_zero]

theorem realize (F : Expansion n) :
    ∃ p : R, Signed.Harmonic n p ∧
      ∀ h ∈ Set.Icc (-1 : ℝ) 1, ∀ t, eval (point h t) p = F.value h t := by
  obtain ⟨Z, hz, ez⟩ := lift_base n 0
  let L (i : Fin n) := lift_base (n - (i.val + 1)) (i.val + 1)
  let Q (i : Fin n) := Classical.choose (L i)
  let p := C F.zonal * Z + ∑ i, Q i * solid (i.val + 1) (F.modes i)
  have hp : p.IsHomogeneous n := by
    refine (hz.C_mul _).add (IsHomogeneous.sum _ _ _ ?_)
    intro i _
    have hd := (show (Q i).IsHomogeneous (n - (i.val + 1)) from
      (Classical.choose_spec (L i)).1).mul (solid_degree (i.val + 1) (F.modes i))
    rw [Nat.sub_add_cancel i.isLt] at hd
    exact hd
  have he (h : ℝ) (hh : h ∈ Set.Icc (-1 : ℝ) 1) (t : ℝ) :
      eval (point h t) p = F.value h t := by
    unfold p
    rw [map_add, map_mul, eval_C, ez h hh t, map_sum,
      Expansion.value, harmonic, wave]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have eq : eval (point h t) (Q i) = (q i).eval h :=
      (Classical.choose_spec (L i)).2 h hh t
    rw [map_mul, eq, solid_eval, amplitude, radialPart]
    ring
  exact ⟨p, harmonic_of_expansion hp he, he⟩

end Cartesian
end ForgetDB.Harmonics.Angular
