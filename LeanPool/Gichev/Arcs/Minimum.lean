/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Arcs.GichevAudit

/-!
# A common-zero bound using the smaller branch count
-/

@[expose] public section

/- A stronger inequality directly on the original sphere.
One zero contributes only the smaller number of tangent lines. -/
noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev
open Finset Filter Topology Angular.Cartesian
variable {n : ℕ} {f g : Form}

private def chartMin (z : SphereZero f g) : ℕ :=
  min (orderAt (pointOf z.val) f) (orderAt (pointOf z.val) g)

private theorem lower_chart_min {P : Type} [Fintype P]
    (hf : Harmonic n f) (hg : Harmonic n g) (hi : NoRealInfinity f g)
    (D : Chart P n f g) (hc : Chain D) :
    2 * n ≤ ∑ᶠ z : SphereZero f g, chartMin z := by
  let e := D.liftEquiv hf.1 hg.1 hi
  let : Fintype (SphereZero f g) := Fintype.ofEquiv _ e
  let q := fun i => min (orderAt (D.center i) f) (orderAt (D.center i) g)
  have hb (i : P) (j : Bool) : chartMin (e (i, j)) = q i := by
    change min (orderAt (pointOf (liftPoint (D.center i) j)) f)
      (orderAt (pointOf (liftPoint (D.center i) j)) g) = _
    rw [pointOf_lift]
  have hs := lift_sum e (fun i => (q i : ℤ)) (fun z => (chartMin z : ℤ))
    (fun i j => by rw [hb])
  have hl : (n : ℤ) ≤ ∑ i, (q i : ℤ) := (hc.1.trans hc.2.1).trans hc.2.2.1
  have hh : 2 * (n : ℤ) ≤ ∑ z : SphereZero f g, (chartMin z : ℤ) := by
    rw [hs]; omega
  rw [finsum_eq_sum_of_fintype]
  exact_mod_cast hh

/-- The minimum weight suffices even for singular pairs. -/
theorem sphere_minimum (hn : 0 < n) (hf : Harmonic n f) (hg : Harmonic n g)
    [Finite (SphereZero f g)] :
    2 * n ≤ ∑ᶠ z : SphereZero f g,
      min (Nat.card (nodalLines f z.val)) (Nat.card (nodalLines g z.val)) := by
  obtain ⟨hfn, hgn, _⟩ := harmonic_coprime hf hg hn
  have hlines (z : SphereZero f g) :
      min (Nat.card (nodalLines f z.val)) (Nat.card (nodalLines g z.val)) =
        min (localOrder f z.val) (localOrder g z.val) := by
    rw [(line_count hf hfn z.property.1).2, (line_count hg hgn z.property.2).2,
        (branches_order hf hfn z.property.1).2, (branches_order hg hgn z.property.2).2]
  simp only [hlines]
  obtain ⟨u, hF, hG, hi, hfin, he⟩ := theorem_six hn hf hg
  obtain ⟨ft, D, _, _, _, hc⟩ := he.exists
  rw [← finsum_comp_equiv (rotateZeros frames u f g)]
  have heq (z : SphereZero (Law.inFrame frames u f) (Law.inFrame frames u g)) :
      min (localOrder f (rotateZeros frames u f g z).val)
        (localOrder g (rotateZeros frames u f g z).val) = chartMin z := by
    change min (localOrder f (move (axesRotation frames u).symm z.val))
      (localOrder g (move (axesRotation frames u).symm z.val)) = _
    rw [local_rotate _ _ _ hf hfn, local_rotate _ _ _ hg hgn,
      local_eq hF (frame_ne _ _ hfn) (hi z), local_eq hG (frame_ne _ _ hgn) (hi z)]
    rfl
  simp only [heq]
  exact lower_chart_min hF hG hi D hc

end ForgetDB.Harmonics.Signed.Gichev
end
