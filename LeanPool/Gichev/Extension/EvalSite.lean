/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Angular.Basis
public import LeanPool.Gichev.Extension.Latitude
public import LeanPool.Gichev.Extension.UnitSystem

/-!
# A harmonic avoiding a prescribed point
-/

@[expose] public section

noncomputable section
namespace SplitRoots.Joint
open Filter Topology Finset
open ForgetDB.Harmonics ForgetDB.Harmonics.Signed
open ForgetDB.Harmonics.Angular Cartesian

lemma avoid_site (n : ℕ) (hn : 0 < n) (p : Pt) (hu : Unit3 p.1 p.2.1 p.2.2) :
    ∃ P, Harmonic n P ∧ read (eval3 P) p ≠ 0 := by
  obtain ⟨z, hz⟩ := triples hu
  obtain ⟨h, hh, t, ht⟩ := covers z
  have point_id : ![p.1, p.2.1, p.2.2] = Cartesian.point h t := by
    rcases p with ⟨x, y, u⟩
    simp only [triple, Prod.mk.injEq] at hz
    obtain ⟨rfl, rfl, rfl⟩ := hz
    rw [←ht]
    funext i;fin_cases i <;> rfl
  by_contra! hno
  have v0 (j : Index n) : basisValue h t j = 0 := by
    have H := hno _ (basis_harmonic j)
    rw [read, eval3, point_id, basis_value _ hh, synthesis] at H
    simpa [unitVector, ite_mul] using H
  have z0 : (L n).eval h = 0 := v0 none
  let i : Fin n := ⟨n - 1, by omega⟩
  have nn : i.val + 1 = n := by simp [i, Nat.sub_add_cancel hn]
  have pos : 0 < radius h := Real.sqrt_pos.mpr
    (lt_of_le_of_ne (by nlinarith [hh.1, hh.2]) (Ne.symm (interior z0)))
  have nz : amplitude 1 h i ≠ 0 := mul_ne_zero (pow_ne_zero _ pos.ne')
    (Gichev.Spectrum.AngularMode.top_poly i nn h)
  have cos := (mul_eq_zero.mp (show amplitude 1 h i * Real.cos ((↑(i.val + 1 : ℕ) : ℝ) * t) = 0 from
    v0 (some (i, true)))).resolve_left nz
  have sin := (mul_eq_zero.mp (show amplitude 1 h i * Real.sin ((↑(i.val + 1 : ℕ) : ℝ) * t) = 0 from
    v0 (some (i, false)))).resolve_left nz
  have bad := Real.sin_sq_add_cos_sq ((↑(i.val + 1 : ℕ) : ℝ) * t)
  rw [cos, sin] at bad
  norm_num at bad

end SplitRoots.Joint
end
