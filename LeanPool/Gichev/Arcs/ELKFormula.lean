/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Arcs.GlobalIndex

/-!
# A global signature formula for plane intersections
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.ELK
open MvPolynomial Finset Module Filter Topology Division
variable {n k m : ℕ} {f g h p : Form} {a b : ℝ}
variable {F G : Form} {P : Type} [Fintype P] (D : Chart P n f g)

theorem sign_opposite (x : ℝ) : sgn (-x) = -sgn x := by
  rcases lt_trichotomy x 0 with h | h | h
  · simp [sgn, h, h.not_gt]
  · simp [h, sgn]
  · simp [sgn, h, h.not_gt]

/-- Global signature formula for a plane intersection in a regular projective
chart. The signed terms use the determinants of the two divided-difference rows. -/
theorem elk_formula [DecidableEq P]
    (hn : 0 < n) (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n)
    (hF : F.IsHomogeneous n) (hG : G.IsHomogeneous n) (near : Nearby D F G)
    (R : Motion n (top n) f g F G) (B : Lift n (top n) f g) (hR : B.red = R.reduce 0)
    (K : ProductData B h F G) (L : Dual ℝ (SpaceA n))
    (hL : ∀ i, weights D B L i ≠ 0) (hnd : Function.Injective (form K L)) :
    HasSignature (form K L) (degreeSum (weights D B L) D.degree) := by
  obtain ⟨s, r, t, hd, hs, hp, hm⟩ := signature_exists (form_symm K L) hnd
  have ha := bound_central D hn hf hg hF hG near R B hR K L hL hp
  have he : form K (-L) = -(form K L) := by ext; rfl
  have hz : ∀ i, weights D B (-L) i ≠ 0 := fun i => neg_ne_zero.mpr (hL i)
  have hc := bound_central D hn hf hg hF hG near R B hR K (-L) hz (k:=t) (he.symm ▸ hm)
  have hb : degreeSum (weights D B (-L)) D.degree = -degreeSum (weights D B L) D.degree := by
    unfold degreeSum weights
    simp only [LinearMap.neg_apply, sign_opposite, neg_mul, sum_neg_distrib]
  rw [hb] at hc
  exact ⟨r, t, hd, by omega, hp, hm⟩

end ForgetDB.Harmonics.Signed.Gichev.ELK
