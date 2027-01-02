/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.Blend
public import LeanPool.Gichev.Extension.EvalSite
public import LeanPool.Gichev.Extension.EnoughForms

/-!
# Regular intersections for pairs of real harmonic forms
-/

@[expose] public section

noncomputable section
namespace SplitRoots.Joint
open Filter Topology Finset
open ForgetDB.Harmonics ForgetDB.Harmonics.Signed
open ForgetDB.Harmonics.Angular Cartesian

open ForgetDB.Harmonics.Signed.Gichev

variable {ι : Type} [Finite ι] {d : ι → ℕ} {p q : ι → Form} {f : ι → V}
    {n : ℕ} {a : V} {u : Form}

/-- The forms have exactly `n` spherical common zeros, all transverse. -/
def GoodPair (n : ℕ) (u v : Form) :=
  Finite (SphereZero u v) ∧ Nat.card (SphereZero u v) = n ∧
    ∀ z : SphereZero u v, TransverseAt u v z.val

lemma realized (h : Realizes n u a) (z : Sphere) : value u z = ambient a z.val := by
  have E : EuclideanSpace.equiv (Fin 3) ℝ z.val = ![z.val 0, z.val 1, z.val 2] := by
    funext i;fin_cases i <;> rfl
  rw [value, E]
  exact h.2 _ _ _ (unit_coordinates z)

lemma smooth_ambient (h : Nice a) : Differentiable ℝ (ambient a) := by
  have proj (i : Fin 3) : ContDiff ℝ 1 (fun z : Space => z i) :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff
  have c : ContDiff ℝ 1 (fun z : Space => (z 0, z 1, z 2)) :=
    (proj 0).prodMk ((proj 1).prodMk (proj 2))
  have C := ContDiff.comp h c
  exact C.differentiable one_ne_zero

omit [Finite ι] in
lemma good_pairs (B : Basic d p f) {i j : ι} (h : i ≠ j) :
    GoodPair (minimum (d i) (d j)) (p i) (p j) := by
  obtain ⟨S, hc, he, hr⟩ := B.count i j h
  have a := realized (B.reps i)
  have b := realized (B.reps j)
  obtain ⟨fin, card⟩ := sites a b he
  refine ⟨fin, card.trans hc, fun z =>
    tr_at (smooth_ambient (B.nice i)) (smooth_ambient (B.nice j)) a b z.val (hr (triple z.val) ?_)⟩
  exact (he _).mpr ⟨unit_coordinates _, (a _).symm.trans z.property.1,
    (b _).symm.trans z.property.2⟩

/-- The subspace of ternary forms vanishing at a chosen point of the sphere. -/
def atPoint (z : Sphere) : Submodule ℝ Form :=
  LinearMap.ker (MvPolynomial.aeval (EuclideanSpace.equiv (Fin 3) ℝ z.val)).toLinearMap

lemma vanish_iff (z : Sphere) (p : Form) : p ∈ atPoint z ↔ value p z = 0 := by
  rw [atPoint, LinearMap.mem_ker, AlgHom.toLinearMap_apply, MvPolynomial.aeval_eq_eval]
  rfl

end SplitRoots.Joint
end
