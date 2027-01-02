/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Three.Grid

/-!
# First nonzero coefficients along a nodal ray
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Finset Filter Topology unitInterval Real

/-- The first nonzero angular coefficient on the ray at angle `x` occurs at order `p`. -/
def First (M : ℕ → ℝ → ℝ) (x : ℝ) (p : ℕ) :=
  M p x ≠ 0 ∧ ∀ i < p, M i x = 0

/-- The index is zero or its absolute value divides `g`. -/
def Allowed (g : ℕ) (D : ℤ) := D = 0 ∨ D.natAbs ∣ g

variable {V : ℝ → ℝ} {M : ℕ → ℝ → ℝ} {k l q : ℕ} {D : ℤ}

lemma opp {x y a : ℝ} (p : 0 < x * a) (r : 0 < y * (-a)) : x * y < 0 := by
  rcases mul_pos_iff.mp p with ⟨h1, h2⟩|⟨h1, h2⟩ <;>
    rcases mul_pos_iff.mp r with ⟨h3, h4⟩|⟨h3, h4⟩
  · linarith
  · exact mul_neg_of_pos_of_neg h1 h3
  · exact mul_neg_of_neg_of_pos h1 h3
  · linarith

/-- All components before the final surviving order vanish on the reference ray.
Their sine coefficients may have either sign or vanish. -/
theorem anchored (hk : k > 0) (hl : l < q) (v : Loop V)
    (c : ℕ → ℝ) (cl : c l ≠ 0) (early : ∀ i < q, ∀ x, M i x = c i * sn i x)
    (u : ℝ) (late : ∀ x, sn k x = 0 → (∀ i < q, M i x = 0) → 0 < V x * rot q u x)
    (sign : ∀ x, sn k x = 0 → ∀ i < q, First M x i → 0 < V x * M i x)
    (hw : Winds (w (sn k) V) D) : Allowed (k.gcd l) D := by
  obtain ⟨d, hp, hk', hd, H⟩ := lattice hk c q
  have B (x) (hx : sn k x = 0) :
      sn d x = 0 ↔ ∀ i < q, M i x = 0 := by
    rw [H x hx]
    exact forall_congr' (fun i => forall_congr' fun hi => by rw [early i hi])
  classical
  have out (x) (hx : sn k x = 0) (hs : sn d x ≠ 0) : V x * V (2 * π - x) < 0 := by
    have ex : ∃ i, i < q ∧ M i x ≠ 0 := by
      by_contra! h
      exact hs ((B x hx).mpr h)
    let i := Nat.find ex
    have hi : i < q ∧ M i x ≠ 0 := Nat.find_spec ex
    have eq (j) (hj : j < q) : M j (2 * π - x) = -M j x := by
      rw [early j hj, early j hj, sn_mirror, mul_neg]
    have first : First M x i :=
      ⟨hi.2, fun j hj => Classical.byContradiction fun h => Nat.find_min ex hj ⟨hj.trans hi.1, h⟩⟩
    have second : First M (2 * π - x) i :=
      ⟨by rw [eq i hi.1];exact neg_ne_zero.mpr hi.2,
       fun j hj => by rw [eq j (hj.trans hi.1), first.2 j hj, neg_zero]⟩
    have p := sign (2 * π - x) (by rw [sn_mirror, hx, neg_zero]) i hi.1 second
    rw [eq i hi.1] at p
    exact opp (sign x hx i hi.1 first) p
  have inc (x) (hx : sn d x = 0) :
      0 < V x * (cos (k * x) * cos (d * x) * rot (q + k + d) u x) := by
    have z := multiple hk' hx
    rw [phase_adjust hk' q u hx]
    exact late x z ((B x z).mp hx)
  have reduced := (reflect hk hk' v (rot_loop (q + k + d) u) out inc).mp hw
  rcases turns hp (by omega) reduced with h|h
  · exact Or.inl h
  right
  rw [h]
  exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd hk' (hd l hl cl))

end ForgetDB.Harmonics.Signed.Gichev.Spectrum
