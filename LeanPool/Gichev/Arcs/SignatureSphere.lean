/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Arcs.SignatureBound
public import LeanPool.Gichev.Arcs.GichevAudit
public import LeanPool.Gichev.Arcs.PoleDegree

/-!
# The gcd bound on the sphere via signatures
-/

@[expose] public section

/- A stronger inequality directly on the original sphere.
One zero contributes the gcd of the two tangent-line counts. -/
noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev
open Finset Filter Topology Angular.Cartesian
variable {n : ℕ} {f g : Form}

private def centralGCD (z : SphereZero f g) : ℕ :=
  Nat.gcd (orderAt (pointOf z.val) f) (orderAt (pointOf z.val) g)

private theorem lower_central_gcd {P : Type} [Fintype P]
    (hf : Harmonic n f) (hg : Harmonic n g) (hi : NoRealInfinity f g)
    (hfn : f ≠ 0) (hgn : g ≠ 0)
    (D : Chart P n f g) (hc : (n : ℤ) ≤ count D.moment D.degree) :
    2 * n ≤ ∑ᶠ z : SphereZero f g, centralGCD z := by
  let e := D.liftEquiv hf.1 hg.1 hi
  let : Fintype (SphereZero f g) := Fintype.ofEquiv _ e
  let q := fun i => Nat.gcd (orderAt (D.center i) f) (orderAt (D.center i) g)
  have hb (i : P) (j : Bool) : centralGCD (e (i, j)) = q i := by
    change Nat.gcd (orderAt (pointOf (liftPoint (D.center i) j)) f)
      (orderAt (pointOf (liftPoint (D.center i) j)) g) = _
    rw [pointOf_lift]
  have hs := lift_sum e (fun i => (q i : ℤ)) (fun z => (centralGCD z : ℤ))
    (fun i j => by rw [hb])
  have hl : (n : ℤ) ≤ ∑ i, (q i : ℤ) := (hc.trans (count_le D.moment D.degree)).trans
    (Finset.sum_le_sum fun i _ => degree_gcd D i hf hg hfn hgn)
  have hh : 2 * (n : ℤ) ≤ ∑ z : SphereZero f g, (centralGCD z : ℤ) := by
    rw [hs]; omega
  rw [finsum_eq_sum_of_fintype]
  exact_mod_cast hh

/-- The greatest-common-divisor weight suffices even for singular pairs. -/
theorem sphere_gcd_signature (hn : 0 < n) (hf : Harmonic n f) (hg : Harmonic n g)
    [Finite (SphereZero f g)] :
    2 * n ≤ ∑ᶠ z : SphereZero f g,
      Nat.gcd (Nat.card (nodalLines f z.val)) (Nat.card (nodalLines g z.val)) := by
  obtain ⟨hfn, hgn, _⟩ := harmonic_coprime hf hg hn
  have hlines (z : SphereZero f g) :
      Nat.gcd (Nat.card (nodalLines f z.val)) (Nat.card (nodalLines g z.val)) =
        Nat.gcd (localOrder f z.val) (localOrder g z.val) := by
    rw [(line_count hf hfn z.property.1).2, (line_count hg hgn z.property.2).2,
        (branches_order hf hfn z.property.1).2, (branches_order hg hgn z.property.2).2]
  simp only [hlines]
  obtain ⟨u, hF, hG, hi, hfin, he⟩ := charts frames hn hf hg
  let : Fintype (AffineZero (Law.inFrame frames u f) (Law.inFrame frames u g)) := Fintype.ofFinite _
  obtain ⟨_, D, _, _, _⟩ := he.exists
  have hc := ELK.via_signature D hn hF hG hi
  rw [← finsum_comp_equiv (rotateZeros frames u f g)]
  have heq (z : SphereZero (Law.inFrame frames u f) (Law.inFrame frames u g)) :
      Nat.gcd (localOrder f (rotateZeros frames u f g z).val)
        (localOrder g (rotateZeros frames u f g z).val) = centralGCD z := by
    change Nat.gcd (localOrder f (move (axesRotation frames u).symm z.val))
      (localOrder g (move (axesRotation frames u).symm z.val)) = _
    rw [local_rotate _ _ _ hf hfn, local_rotate _ _ _ hg hgn,
      local_eq hF (frame_ne _ _ hfn) (hi z), local_eq hG (frame_ne _ _ hgn) (hi z)]
    rfl
  simp only [heq]
  exact lower_central_gcd hF hG hi (frame_ne _ _ hfn) (frame_ne _ _ hgn) D hc

end ForgetDB.Harmonics.Signed.Gichev
