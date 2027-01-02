/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Signed.Avoid
public import LeanPool.Gichev.Signed.Nearby

/-!
# Signed bounds for ternary forms given local and quotient data

The harmonic reduction constructs the moving quotient from the forms.
The remaining geometric inputs are the existence of nearby simple roots
with the local degree formula, and the angular zero counts.
-/

@[expose] public section

open Finset MvPolynomial
noncomputable section
namespace ForgetDB.Harmonics.Signed

variable {P : Type} [Fintype P] [DecidableEq P] {n : ℕ} {f g : Form}

/-- Product of the two vanishing orders on the selected affine chart. -/
def multiplicity (z : SphereZero f g) : ℕ :=
  orderAt (pointOf z.val) f * orderAt (pointOf z.val) g

/-- All numerical inequalities of the signed bound, conditional on
the chart, quotient reduction, regular fibers and angular zero counts.
The degrees and moments are functions of the given polynomials. -/
theorem signed_forms (hf : f.IsHomogeneous n) (hg : g.IsHomogeneous n)
    (hinf : NoRealInfinity f g) (D : Chart P n f g) (R : Reduction D)
    (hreg : R.HasRegularFibers)
    (hz : ∀ i, AngularZeros (D.boundary i) (orderAt (D.center i) f) (orderAt (D.center i) g)) :
    let k := fun i => orderAt (D.center i) f
    let l := fun i => orderAt (D.center i) g
    (n : ℤ) ≤ count D.moment D.degree ∧
    count D.moment D.degree ≤ ∑ i, |D.degree i| ∧
    (∑ i, |D.degree i|) ≤ ∑ i, ((min (k i) (l i) : ℕ) : ℤ) ∧
    (∑ i, ((min (k i) (l i) : ℕ) : ℤ)) ≤ ∑ i, (k i : ℤ) * l i ∧
    2 * n ≤ ∑ᶠ z : SphereZero f g, multiplicity z := by
  intro k l
  let e := D.liftEquiv hf hg hinf
  let : Fintype (SphereZero f g) := Fintype.ofEquiv _ e
  have hm : D.moment = fun i => R.L (R.B 0 (D.center i)) := by
    funext i
    rw [R.agrees, R.integral _ (D.rows i).homogeneous]
    rfl
  have hb (i : P) (j : Bool) : multiplicity (e (i, j)) = k i * l i := by
    change orderAt (pointOf (liftPoint (D.center i) j)) f *
      orderAt (pointOf (liftPoint (D.center i) j)) g = _
    rw [pointOf_lift]
  rw [hm, finsum_eq_sum_of_fintype]
  exact signed_of_geometry n D.center D.boundary R.L R.square R.B (jacobian f g)
    (R.presentation hreg) k l hz e multiplicity hb

omit [DecidableEq P] in
private theorem signed_chain (hf : Harmonic n f) (hg : Harmonic n g)
    (hinf : NoRealInfinity f g) (D : Chart P n f g)
    (hlo : (n : ℤ) ≤ count D.moment D.degree)
    (hz : ∀ i, AngularZeros (D.boundary i) (orderAt (D.center i) f) (orderAt (D.center i) g)) :
    let k := fun i => orderAt (D.center i) f
    let l := fun i => orderAt (D.center i) g
    (n : ℤ) ≤ count D.moment D.degree ∧
    count D.moment D.degree ≤ ∑ i, |D.degree i| ∧
    (∑ i, |D.degree i|) ≤ ∑ i, ((min (k i) (l i) : ℕ) : ℤ) ∧
    (∑ i, ((min (k i) (l i) : ℕ) : ℤ)) ≤ ∑ i, (k i : ℤ) * l i ∧
    2 * n ≤ ∑ᶠ z : SphereZero f g, multiplicity z := by
  intro k l
  have hdeg (i : P) := (D.boundary i).degree_le_orders (k i) (l i) _ _
    (hz i).re_zero (hz i).im_zero (hz i).first_card (hz i).second_card
  obtain ⟨h₁, h₂, h₃⟩ := upper_chain D.moment D.degree k l
    (fun i => (hdeg i).1) (fun i => (hdeg i).2)
  refine ⟨hlo, h₁, h₂, h₃, ?_⟩
  let e := D.liftEquiv hf.1 hg.1 hinf
  let : Fintype (SphereZero f g) := Fintype.ofEquiv _ e
  have hb (i : P) (j : Bool) : multiplicity (e (i, j)) = k i * l i := by
    change orderAt (pointOf (liftPoint (D.center i) j)) f *
      orderAt (pointOf (liftPoint (D.center i) j)) g = _
    rw [pointOf_lift]
  have hsum := lift_sum e (fun i => (k i : ℤ) * l i) (fun z => (multiplicity z : ℤ))
    (fun i j => by rw [hb]; push_cast; rfl)
  have hc : (n : ℤ) ≤ ∑ i, (k i : ℤ) * l i := ((hlo.trans h₁).trans h₂).trans h₃
  have hh : 2 * (n : ℤ) ≤ ∑ z : SphereZero f g, (multiplicity z : ℤ) := by rw [hsum]; omega
  rw [finsum_eq_sum_of_fintype]
  exact_mod_cast hh

/-- The harmonic version obtains the functional and independent
determinants from harmonicity, finite intersections and the kernel. -/
theorem signed_harmonics (hn : 0 < n) (hf : Harmonic n f) (hg : Harmonic n g)
    (hinf : NoRealInfinity f g) (D : Chart P n f g) (R : Interpolation D)
    (hreg : R.HasRegularFibers)
    (hz : ∀ i, AngularZeros (D.boundary i) (orderAt (D.center i) f) (orderAt (D.center i) g)) :
    let k := fun i => orderAt (D.center i) f
    let l := fun i => orderAt (D.center i) g
    (n : ℤ) ≤ count D.moment D.degree ∧
    count D.moment D.degree ≤ ∑ i, |D.degree i| ∧
    (∑ i, |D.degree i|) ≤ ∑ i, ((min (k i) (l i) : ℕ) : ℤ) ∧
    (∑ i, ((min (k i) (l i) : ℕ) : ℤ)) ≤ ∑ i, (k i : ℤ) * l i ∧
    2 * n ≤ ∑ᶠ z : SphereZero f g, multiplicity z := by
  exact signed_chain hf hg hinf D (R.lower hn hf hg hinf hreg) hz

/-- Only geometric input is required. The nearby zeros can come from
a deformation of all coefficients along any fixed homogeneous directions. -/
theorem signed_simple {F G : Form} (hn : 0 < n) (hf : Harmonic n f) (hg : Harmonic n g)
    (hinf : NoRealInfinity f g) (D : Chart P n f g)
    (hF : F.IsHomogeneous n) (hG : G.IsHomogeneous n) (h : Nearby D F G)
    (hz : ∀ i, AngularZeros (D.boundary i) (orderAt (D.center i) f) (orderAt (D.center i) g)) :
    let k := fun i => orderAt (D.center i) f
    let l := fun i => orderAt (D.center i) g
    (n : ℤ) ≤ count D.moment D.degree ∧
    count D.moment D.degree ≤ ∑ i, |D.degree i| ∧
    (∑ i, |D.degree i|) ≤ ∑ i, ((min (k i) (l i) : ℕ) : ℤ) ∧
    (∑ i, ((min (k i) (l i) : ℕ) : ℤ)) ≤ ∑ i, (k i : ℤ) * l i ∧
    2 * n ≤ ∑ᶠ z : SphereZero f g, multiplicity z := by
  exact signed_chain hf hg hinf D (h.lower hn hf hg hinf hF hG) hz

end ForgetDB.Harmonics.Signed
