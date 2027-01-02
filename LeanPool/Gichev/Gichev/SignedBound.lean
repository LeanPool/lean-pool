/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module
public import LeanPool.Gichev.Gichev.Order
public import LeanPool.Gichev.Signed
public import LeanPool.Gichev.Angular.Choices
/-!
# The signed estimate in an affine chart
-/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev
open MvPolynomial Finset Module Filter Topology Division

variable {P : Type} {n : ℕ} {f g : Form}

/-- The chain in the signed bound and the doubled count with orders on the sphere. -/
def Chain [Fintype P] (D : Chart P n f g) : Prop :=
  let k := fun i => orderAt (D.center i) f
  let l := fun i => orderAt (D.center i) g
  (n : ℤ) ≤ count D.moment D.degree ∧
  count D.moment D.degree ≤ ∑ i, |D.degree i| ∧
  (∑ i, |D.degree i|) ≤ ∑ i, ((min (k i) (l i) : ℕ) : ℤ) ∧
  (∑ i, ((min (k i) (l i) : ℕ) : ℤ)) ≤ ∑ i, (k i : ℤ) * l i ∧
  2 * n ≤ ∑ᶠ z : SphereZero f g, multiplicity z

/-- All charts containing the real common zero set, all choices of rows, and all
isolating radii. No assumption on the existence or the signs of regular fibers. -/
theorem signed_bound [Fintype P] (hn : 0 < n) (hf : Harmonic n f) (hg : Harmonic n g)
    (hi : NoRealInfinity f g) (D : Chart P n f g) : Chain D := by
  let e := D.liftEquiv hf.1 hg.1 hi
  let : Fintype (SphereZero f g) := Fintype.ofEquiv _ e
  obtain ⟨hfn, hgn, _⟩ := harmonic_coprime hf hg hn
  have hlo := signed_lower D hn hf hg hi
  unfold Chain
  intro k l
  have hdeg (i : P) := degree_order D hf.1 hg.1 hfn hgn i
  obtain ⟨h₁, h₂, h₃⟩ := upper_chain D.moment D.degree k l
    (fun i => (hdeg i).trans (Int.ofNat_le.mpr (min_le_left _ _)))
    (fun i => (hdeg i).trans (Int.ofNat_le.mpr (min_le_right _ _)))
  refine ⟨hlo, h₁, h₂, h₃, ?_⟩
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

open Angular.Cartesian (frames)

/-- The chart is constructed from the input, even if the original equator
contains common zeros. The count is independent of the chosen determinant rows. -/
theorem theorem_six (hn : 0 < n) (hf : Harmonic n f) (hg : Harmonic n g)
    [Finite (SphereZero f g)] :
    ∃ u : Sphere,
      let F := Law.inFrame frames u f
      let G := Law.inFrame frames u g
      Harmonic n F ∧ Harmonic n G ∧ NoRealInfinity F G ∧
      ∃ _ : Fintype (AffineZero F G), ∀ᶠ r in 𝓝[>] (0 : ℝ),
        ∃ D : Chart (AffineZero F G) n F G,
          D.center = Subtype.val ∧ D.radius = (fun _ => r) ∧
          (∀ p, ∀ E : Rows n F G (D.center p), D.moment p = average E.det) ∧ Chain D := by
  classical
  obtain ⟨u, hF, hG, hi, hfin, he⟩ := charts frames hn hf hg
  let : Fintype (AffineZero (Law.inFrame frames u f) (Law.inFrame frames u g)) := Fintype.ofFinite _
  refine ⟨u, hF, hG, hi, inferInstance, ?_⟩
  filter_upwards [he] with r hr
  obtain ⟨D, h₁, h₂, h₃⟩ := hr
  exact ⟨D, h₁, h₂, h₃, signed_bound hn hF hG hi D⟩

end ForgetDB.Harmonics.Signed.Gichev
