/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Gichev.Invariant

/-!
# Signed intersections of equal-degree real spherical harmonics

`theorem1` starts with positive degree, harmonicity of both ternary forms
and finiteness of the common zero set on the sphere. The signed chain
uses one representative for each antipodal pair.

`gichev` states the sphere inequality alone. `full_cover` and `circle_card`
describe the actual local branches and the small circles meeting them.
-/

@[expose] public section
noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev
open Finset Filter Topology
open Angular.Cartesian (frames)

variable {n : ℕ} {f g : Form}

/-- A geometric count and a check of the multiplicities by small real circles. -/
theorem sphere_bound (hn : 0 < n) (hf : Harmonic n f) (hg : Harmonic n g)
    [Finite (SphereZero f g)] :
    (2 * n ≤ ∑ᶠ z : SphereZero f g, branches f z.val * branches g z.val) ∧
    ∀ z : SphereZero f g,
      branches f z.val = localOrder f z.val ∧ branches g z.val = localOrder g z.val ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ),
        Nat.card (circleZeros f z.val s) = 2 * branches f z.val ∧
        Nat.card (circleZeros g z.val s) = 2 * branches g z.val := by
  obtain ⟨hfn, hgn, _⟩ := harmonic_coprime hf hg hn
  refine ⟨gichev hn hf hg, fun z => ?_⟩
  have he := (branches_order hf hfn z.property.1).2
  have he' := (branches_order hg hgn z.property.2).2
  refine ⟨he, he', ?_⟩
  rw [he, he']
  filter_upwards [circle_card hf hfn z.property.1, circle_card hg hgn z.property.2] with s h₁ h₂
  exact ⟨h₁.2, h₂.2⟩

/-- A formulation using only evaluations on the real unit sphere. For all
sufficiently small positive angular radii, every common zero has exactly
2k and 2l nodal points of the two forms on the surrounding circle,
  with a single choice of k and l. -/
theorem by_circles {n : ℕ} {f g : Form} (hn : 0 < n)
    (hf : Harmonic n f) (hg : Harmonic n g) [Finite (SphereZero f g)] :
    ∃ k l : SphereZero f g → ℕ,
      (2 * n ≤ ∑ᶠ z : SphereZero f g, k z * l z) ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z : SphereZero f g,
        (circleZeros f z.val s).Finite ∧ (circleZeros g z.val s).Finite ∧
        Nat.card (circleZeros f z.val s) = 2 * k z ∧
        Nat.card (circleZeros g z.val s) = 2 * l z := by
  obtain ⟨hfn, hgn, _⟩ := harmonic_coprime hf hg hn
  obtain ⟨hb, he⟩ := sphere_bound hn hf hg
  refine ⟨fun z => branches f z.val, fun z => branches g z.val, hb, eventually_all.mpr ?_⟩
  intro z
  filter_upwards [circle_card hf hfn z.property.1, circle_card hg hgn z.property.2,
    (he z).2.2] with s h₁ h₂ h₃
  exact ⟨h₁.1, h₂.1, h₃⟩

/-- Each projective summand agrees with the branch counts at both of its lifts. -/
theorem on_lifts {P : Type} (D : Chart P n f g) (hf : Harmonic n f) (hg : Harmonic n g)
    (hi : NoRealInfinity f g) (hfn : f ≠ 0) (hgn : g ≠ 0) (i : P) (b : Bool) :
    let z := D.liftEquiv hf.1 hg.1 hi (i, b)
    branches f z.val = orderAt (D.center i) f ∧ branches g z.val = orderAt (D.center i) g := by
  intro z
  have he : pointOf z.val = D.center i := pointOf_lift _ _
  rw [(branches_order hf hfn z.property.1).2, (branches_order hg hgn z.property.2).2,
    local_eq hf hfn (hi z), local_eq hg hgn (hi z), he]
  exact ⟨rfl, rfl⟩

/-- Signed bound. In the chosen global chart, each center admits arbitrary
independent local axes and its own transverse slice. The integers used in the
sum are certified by real argument lifts on every sufficiently small circle. -/
theorem theorem1 (hn : 0 < n) (hf : Harmonic n f) (hg : Harmonic n g)
    [Finite (SphereZero f g)] :
    (2 * n ≤ ∑ᶠ z : SphereZero f g, branches f z.val * branches g z.val) ∧
    ∃ u : Sphere,
      let F := Law.inFrame frames u f
      let G := Law.inFrame frames u g
      Harmonic n F ∧ Harmonic n G ∧ NoRealInfinity F G ∧
      ∃ (_ : Fintype (AffineZero F G)) (D : Chart (AffineZero F G) n F G),
        D.center = Subtype.val ∧
        ∀ T : AffineZero F G → Axes,
          ∀ R : ∀ i, LocalRows (T i) n F G (D.center i),
          let k i := orderAt (D.center i) F
          let l i := orderAt (D.center i) G
          let d := index D T
          let ω := fun i => (R i).moment
          (∀ i, ∀ᶠ r in 𝓝[>] (0 : ℝ), Winds (localLoop D T i r) (d i)) ∧
          (n : ℤ) ≤ count ω d ∧
          count ω d ≤ ∑ i, |d i| ∧
          (∑ i, |d i|) ≤ ∑ i, ((min (k i) (l i) : ℕ) : ℤ) ∧
          (∑ i, ((min (k i) (l i) : ℕ) : ℤ)) ≤ ∑ i, (k i : ℤ) * l i := by
  obtain ⟨u, hF, hG, hi, hfin, he⟩ := theorem_six hn hf hg
  obtain ⟨_, D, hD, _⟩ := he.exists
  refine ⟨gichev hn hf hg, u, hF, hG, hi, hfin, D, hD, fun T R => ?_⟩
  obtain ⟨hw, h₁, h₂, h₃, h₄, _⟩ := arbitrary_axes D T R hn hF hG hi
  exact ⟨hw, h₁, h₂, h₃, h₄⟩

end ForgetDB.Harmonics.Signed.Gichev
