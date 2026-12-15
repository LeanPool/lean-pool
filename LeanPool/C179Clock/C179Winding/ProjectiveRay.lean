/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Fold.Model
import LeanPool.C179Clock.C179Fold.CompleteGate

/-! # Projective Ray

Support for the physical clock synchronization theorem. -/

@[expose] public section
noncomputable section
namespace C179Winding.ProjectiveRay
open A62U5.Deck Matrix UpperHalfPlane
open scoped UpperHalfPlane MatrixGroups
/-- Two-by-two matrices over the entry type. -/
abbrev Mat2 (F : Type*) := Matrix (Fin 2) (Fin 2) F
/-- The numerator of the port-distance cosh in the projective-ray variables. -/
def topQ {A : Type*} [CommRing A] (a b c d x h y k : A) : A :=
  (a*y+b-x*(c*y+d))^2 + k^2*(a-x*c)^2 + h^2*((c*y+d)^2+(c*k)^2)

theorem actual_port_ratio (g : GL (Fin 2) ℝ) (hn : |g.det.val| = 1) (u v : ℍ) :
    Real.cosh (dist u (g • v)) =
      topQ (g 0 0) (g 0 1) (g 1 0) (g 1 1) u.re u.im v.re v.im / (2*u.im*v.im) :=
  A62U5.Verify.actual_port_ratio g hn u v

/-- View a real two-by-two matrix as a complex matrix by coercing each entry. -/
def complexify : Mat2 ℝ →ₗ[ℝ] Mat2 ℂ where
  toFun G i j := (G i j : ℂ)
  map_add' G H := by ext i j; exact Complex.ofReal_add _ _
  map_smul' r G := by ext i j; exact Complex.ofReal_mul _ _

@[simp] theorem complexify_apply (G : Mat2 ℝ) (i j : Fin 2) : complexify G i j = (G i j : ℂ) := rfl
theorem discr_pos (a d : ℝ) (hd : d ^ 2 = 1)
    (noRoot : ∀ z : ℂ, Complex.normSq z=1 → z^2-(a:ℂ)*z+(d:ℂ)≠0) :
    0<a^2-4*d :=
  A62U5.MatrixJoin.discr_pos a d hd noRoot

theorem unit_root_trace {t d : ℝ} (hd : |d| = 1) {z : ℂ} (hz : Complex.normSq z = 1)
    (hp : z ^ 2 - (t : ℂ) * z + (d : ℂ) = 0) : |t^2-4*d|+t^2=4 :=
  A62U5.Deck.unit_root_trace hd hz hp

/-- At a root of unit modulus there is no strictly positive uniform
lower bound on the hyperbolic displacement of the matrix. -/
theorem not_gap_of_unit_root (g : RGL) (hn : |g.det.val| = 1) {z : ℂ} (hz : Complex.normSq z = 1)
    (hroot : (complexify g.val - z • (1 : Mat2 ℂ)).det = 0)
    {ε : ℝ} (hε : 0 < ε) (hg : ∀ w : ℍ, ε ≤ dist w (g • w)) : False :=
  A62U5.Deck.not_gap_of_unit_root g hn hz hroot hε hg

/-- The trace coefficient is tr(g)^2-1. No eigenbasis, axis, or distinctness
premise enters this recurrence, which even holds for parabolic or elliptic g. -/
theorem powers_fourpoint (g : RGL) (hg : g.det.val = 1) (u v : ℍ) (k : ℕ) :
    Real.cosh (dist u (g^(k+3) • v))-Real.cosh (dist u (g^k • v)) =
    (g.val.trace^2-1)*(Real.cosh (dist u (g^(k+2) • v))-Real.cosh (dist u (g^(k+1) • v))) :=
  A62U5.Deck.powers_fourpoint g hg u v k

local instance : Fact (Even (Fintype.card (Fin 2))) := ⟨by decide⟩

/-- An arbitrary positive PGL guest, not assumed normalized and not necessarily
fixed before the host ports. -/
theorem guest_trace (g : PGL(2,ℝ)) (hg : ProjGenLinGroup.signDet g=1) :
    ∃ τ : ℝ, ∀ u v : ℍ, ∀ k : ℕ,
    Real.cosh (dist u (g^(k+3) • v))-Real.cosh (dist u (g^k • v)) =
      τ*(Real.cosh (dist u (g^(k+2) • v))-Real.cosh (dist u (g^(k+1) • v))) :=
  A62U5.Deck.guest_trace g hg

end C179Winding.ProjectiveRay
