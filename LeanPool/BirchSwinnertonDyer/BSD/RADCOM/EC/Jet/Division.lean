/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Jet.Natural

/-!
# Division by point sections

Vanishing jets are equivalent to divisibility by powers of point sections,
including simultaneously at any finite set of disjoint points.

All over local base. This reduces to the single-point Cartier divisor
sequence at H⁰, here isolated as the task `OAI.NumberTheory.BSD.RADCOM.JetDivision`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open AG

variable {A : Type} [CommRing A]

namespace AG.Space
variable {X : Space A}

/-- Cancellable section (on sections of any line). -/
structure Monic (X : Space A) (s : X.Fn) : Prop where
  isSection : ∃ L : Line X, s ∈ L.sects
  eq_zero {L : Line X} {t : X.Fn} : t ∈ L.sects → s*t=0 → t=0

namespace Monic

variable {s t : X.Fn}

theorem cancel (h : X.Monic s) {L : Line X} {a b : X.Fn}
    (ha : a ∈ L.sects) (hb : b ∈ L.sects) (e : s * a = s * b) : a = b := by
  rw [← sub_eq_zero]
  apply h.eq_zero (L.sects.sub_mem ha hb)
  rw [mul_sub,e,sub_self]

theorem one : X.Monic 1 :=
  ⟨⟨_, Line.one_mem⟩, fun _ e => by simpa using e⟩

theorem mul (hs : X.Monic s) (ht : X.Monic t) : X.Monic (s*t) := by
  obtain ⟨_,hs'⟩ := hs.isSection
  obtain ⟨_,ht'⟩ := ht.isSection
  exact ⟨⟨_, Line.mul_mem hs' ht'⟩, fun hu e =>
    ht.eq_zero hu (hs.eq_zero (Line.mul_mem ht' hu) (by rwa [← mul_assoc]))⟩

theorem pow (hs : X.Monic s) (n : ℕ) : X.Monic (s^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul hs

theorem prod {ι : Type*} (S : Finset ι) {f : ι → X.Fn}
    (h : ∀ i ∈ S, X.Monic (f i)) : X.Monic (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact h.1.mul (ih h.2)

end Monic
end AG.Space

/-- Over local rings, the point section is monic and sections vanishing at `P` are divisible by it.
-/
class JetDivision : Prop where
  monic : ∀ {E : Curve} {A : Type} [CommRing A] [IsLocalRing A] [E.Smooth A]
    (P : E.Proj A), (E.X A).Monic (E.zAt P)
  divide : ∀ {E : Curve} {A : Type} [CommRing A] [IsLocalRing A] [E.Smooth A]
    (P : E.Proj A) {L : Line (E.X A)} {s}, s ∈ L.sects → @s (LR.self A) P = 0 →
      ∃ t ∈ (L-E.thetaAt P).sects, s = E.zAt P * t

namespace Curve

open IsLocalRing

variable [IsLocalRing A] {E : Curve} [E.Smooth A]
  {P Q : E.Proj A} {r : ℕ} {L : Line (E.X A)} {s : (E.X A).Fn}

theorem zAt_self_apply : E.zAt P (R := LR.self A) Q = (Q-P).z := by
  rw [zAt_apply]
  change (_ - P.map (RingHom.id A)).z = _
  rw [Proj.map_id]

theorem isUnit_z_sub :
    IsUnit (Q-P).z ↔ Q.map (residue A) ≠ P.map (residue A) := by
  have := E.smooth_map (residue A)
  rw [← residue_ne_zero_iff_isUnit, Proj.map_z, Proj.factor_eq_one_of_local]
  simp [sub_eq_zero]

theorem isUnit_jet_zAt :
    IsUnit (E.jet Q 0 (E.zAt P)) ↔ Q.map (residue A) ≠ P.map (residue A) := by
  rw [(associated_jet_zero Q (E.zAt_mem P)).isUnit_iff, zAt_self_apply, isUnit_z_sub]

theorem isUnit_jet_zAt_pow (hne : Q.map (residue A) ≠ P.map (residue A)) (r : ℕ) :
    IsUnit (E.jet Q 0 (E.zAt P^r)) := by
  have h := (van_zero_order (P := Q) (s := E.zAt P)).jet_pow r
  rw [zero_mul] at h
  rw [h]
  exact (isUnit_jet_zAt.mpr hne).pow r

end Curve
end OAI.NumberTheory.BSD.RADCOM
