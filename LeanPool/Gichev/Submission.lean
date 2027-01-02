/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev
meta import LeanPoolLinters.Challenge

/-!
# Counting common zeros of spherical harmonics

The exercises follow the order of the 45 targets in the source project's
Comparator configuration. The two versions of the finite gcd bound have
the same statement and use different proofs.
-/

challenge_pair

open Filter Topology ForgetDB.Harmonics ForgetDB.Harmonics.Signed
open ForgetDB.Harmonics.Signed.Gichev ForgetDB.Harmonics.Angular.Cartesian
open ForgetDB.Harmonics.Angular (Coeff)
open ForgetDB.Harmonics.Signed.Gichev.Spectrum

public theorem problem_gichev_complete :
    ∀ {n : ℕ} {f g : Form}, 0 < n → Harmonic n f → Harmonic n g →
      Infinite (SphereZero f g) ∨
      (Finite (SphereZero f g) ∧
        (∀ z : SphereZero f g,
          ((nodalLines f z.val).Finite ∧ 0 < Nat.card (nodalLines f z.val) ∧
            Nat.card (nodalLines f z.val) ≤ n) ∧
          ((nodalLines g z.val).Finite ∧ 0 < Nat.card (nodalLines g z.val) ∧
            Nat.card (nodalLines g z.val) ≤ n)) ∧
        (2 * n ≤ ∑ᶠ z : SphereZero f g, Nat.gcd
          (Nat.card (nodalLines f z.val)) (Nat.card (nodalLines g z.val))) ∧
        ((∑ᶠ z : SphereZero f g, Nat.gcd
          (Nat.card (nodalLines f z.val)) (Nat.card (nodalLines g z.val))) ≤
          ∑ᶠ z : SphereZero f g, Nat.card (nodalLines f z.val) * Nat.card (nodalLines g z.val)) ∧
        (2 * n ≤ ∑ᶠ z : SphereZero f g,
          Nat.card (nodalLines f z.val) * Nat.card (nodalLines g z.val))) :=
  ForgetDB.Harmonics.Signed.Gichev.gichev_complete

public theorem problem_sphere_gcd :
    ∀ {n : ℕ} {f g : Form}, 0 < n → Harmonic n f → Harmonic n g →
      ∀ [Finite (SphereZero f g)], 2 * n ≤ ∑ᶠ z : SphereZero f g,
        Nat.gcd (Nat.card (nodalLines f z.val)) (Nat.card (nodalLines g z.val)) :=
  ForgetDB.Harmonics.Signed.Gichev.sphere_gcd

public theorem problem_sphere_gcd_signature :
    ∀ {n : ℕ} {f g : Form}, 0 < n → Harmonic n f → Harmonic n g →
      ∀ [Finite (SphereZero f g)], 2 * n ≤ ∑ᶠ z : SphereZero f g,
        Nat.gcd (Nat.card (nodalLines f z.val)) (Nat.card (nodalLines g z.val)) :=
  ForgetDB.Harmonics.Signed.Gichev.sphere_gcd_signature

public theorem problem_sphere_coprime_count :
    ∀ {n : ℕ} {f g : Form}, 0 < n → Harmonic n f → Harmonic n g →
      ∀ [Finite (SphereZero f g)], (∀ z : SphereZero f g,
        Nat.Coprime (Nat.card (nodalLines f z.val)) (Nat.card (nodalLines g z.val))) →
        2 * n ≤ Nat.card (SphereZero f g) :=
  ForgetDB.Harmonics.Signed.Gichev.sphere_coprime_count

public theorem problem_winding_gcd :
    ∀ (F G : Signal) (k l : ℕ), Tone F k → Tone G l → 0 < k → 0 < l →
      ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ d : ℤ, Winds (tracePair F G s) d → d.natAbs ≤ Nat.gcd k l :=
  ForgetDB.Harmonics.Signed.Gichev.winding_gcd

public theorem problem_sphere_gcd_sharp :
    ∀ {n : ℕ}, 0 < n →
      ∃ f g, Harmonic n f ∧ Harmonic n g ∧ Nat.card (SphereZero f g) = 2 ∧
        (∑ᶠ z : SphereZero f g,
          Nat.gcd (Nat.card (nodalLines f z.val)) (Nat.card (nodalLines g z.val))) = 2 * n :=
  ForgetDB.Harmonics.Signed.Gichev.sphere_gcd_sharp

public theorem problem_sharp_orders :
    ∀ k l : ℕ, 0 < k → 0 < l →
      ∃ (N : ℕ) (f g : Form), 0 < N ∧ Harmonic N f ∧ Harmonic N g ∧
        onChart f 0 = 0 ∧ onChart g 0 = 0 ∧ orderAt 0 f = k ∧ orderAt 0 g = l ∧
        ∀ᶠ s in 𝓝[>] (0 : ℝ), Winds (polarTrace f g s) (-(Nat.gcd k l : ℤ)) :=
  ForgetDB.Harmonics.Signed.Gichev.sharp_orders

public theorem problem_shared_spectrum :
    ∀ {k l : ℕ} {C E : ℂ} {D : ℤ}, k > 0 → l > 0 → C ≠ 0 → E ≠ 0 → SharedRay k l C E →
      (PairRange k l C E D ↔ D = 0 ∨ D.natAbs ∣ k.gcd l) :=
  ForgetDB.Harmonics.Signed.Gichev.Spectrum.shared_spectrum

public theorem problem_separate_restriction :
    ∀ {k l : ℕ} {C E : ℂ} {D : ℤ}, k > 0 → l > 0 → C ≠ 0 → ¬SharedRay k l C E →
      PairRange k l C E D → D = 0 ∨ D.natAbs = k.gcd l :=
  ForgetDB.Harmonics.Signed.Gichev.Spectrum.separate_restriction

public theorem problem_separate_unique :
    ∀ {k l : ℕ} {C E : ℂ}, k > 0 → l > 0 → C ≠ 0 → ¬SharedRay k l C E →
      ∃! D, PairRange k l C E D :=
  ForgetDB.Harmonics.Signed.Gichev.Spectrum.separate_unique

public theorem problem_all_planar_indices :
    ∀ {k l : ℕ} {D : ℤ}, k > 0 → l > 0 →
      ((∃ C E, C ≠ 0 ∧ E ≠ 0 ∧ PairRange k l C E D) ↔ D = 0 ∨ D.natAbs ∣ k.gcd l) :=
  ForgetDB.Harmonics.Signed.Gichev.Spectrum.all_planar_indices

public theorem problem_not_circles :
    ∃ f g : Conic.Form, f.IsHomogeneous 5 ∧ g.IsHomogeneous 5 ∧ Conic.lap f = 0 ∧
      Conic.lap g = 0 ∧ LinearIndependent ℝ ![f, g] ∧
      ∀ P : Finset ((Fin 3 → ℝ) × ℝ), (∀ p ∈ P, p.1 ≠ 0) →
        ∃ z : Fin 3 → ℝ, z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 1 ∧
          MvPolynomial.eval z f = 0 ∧ MvPolynomial.eval z g = 0 ∧
          ∀ p ∈ P, p.1 0 * z 0 + p.1 1 * z 1 + p.1 2 * z 2 ≠ p.2 :=
  Conic.not_circles

public theorem problem_line_count :
    ∀ {f : Form} {z : Sphere} {n : ℕ}, Harmonic n f → f ≠ 0 → value f z = 0 →
      (nodalLines f z).Finite ∧ Nat.card (nodalLines f z) = branches f z :=
  ForgetDB.Harmonics.Signed.Gichev.line_count

public theorem problem_branches_order :
    ∀ {n : ℕ} {f : Form} {z : Sphere}, Harmonic n f → f ≠ 0 → value f z = 0 →
      (Directions f z).Finite ∧ branches f z = localOrder f z :=
  ForgetDB.Harmonics.Signed.Gichev.branches_order

public theorem problem_sphere_minimum :
    ∀ {n : ℕ} {f g : Form}, 0 < n → Harmonic n f → Harmonic n g →
      ∀ [Finite (SphereZero f g)], 2 * n ≤ ∑ᶠ z : SphereZero f g,
        min (Nat.card (nodalLines f z.val)) (Nat.card (nodalLines g z.val)) :=
  ForgetDB.Harmonics.Signed.Gichev.sphere_minimum

public theorem problem_signed_bound :
    ∀ {P : Type} {n : ℕ} {f g : Form} [Fintype P], 0 < n → Harmonic n f → Harmonic n g →
      NoRealInfinity f g → ∀ D : Signed.Chart P n f g, Chain D :=
  ForgetDB.Harmonics.Signed.Gichev.signed_bound

open ForgetDB.Harmonics.Signed.Gichev.ELK

public theorem problem_elk_formula :
    ∀ {n : ℕ} {f g h F G : Form} {P : Type} [Fintype P] (D : Signed.Chart P n f g)
      [DecidableEq P], 0 < n → f.IsHomogeneous n → g.IsHomogeneous n → F.IsHomogeneous n →
      G.IsHomogeneous n → Nearby D F G →
      ∀ (R : Motion n (top n) f g F G) (B : ELK.Lift n (top n) f g), B.red = R.reduce 0 →
        ∀ (K : ProductData B h F G) (L : Module.Dual ℝ (SpaceA n)),
          (∀ i, weights D B L i ≠ 0) → Function.Injective (form K L) →
            HasSignature (form K L) (degreeSum (weights D B L) D.degree) :=
  ForgetDB.Harmonics.Signed.Gichev.ELK.elk_formula

public theorem problem_moment_signature :
    ∀ {n : ℕ} {f g : Form} {a b : ℝ} {F G : Form} {P : Type} [Fintype P]
      (D : Signed.Chart P n f g) [DecidableEq P], 0 < n → Harmonic n f → Harmonic n g →
      SectionData n f g a b → F.IsHomogeneous n → G.IsHomogeneous n → Nearby D F G →
      ∀ (R : Motion n (top n) f g F G) (B : ELK.Lift n (top n) f g), B.red = R.reduce 0 →
        ∀ K : ProductData B (ELK.Plane a b) F G, ∃ V : Module.Dual ℝ (SpaceA n),
          HasSignature (form K V) (count D.moment D.degree) ∧
            Positive (form K V) (n * (n + 1) / 2) :=
  ForgetDB.Harmonics.Signed.Gichev.ELK.moment_signature

public theorem problem_two_zeros_iff :
    ∀ {n : ℕ} {f g : Form}, 0 < n → Harmonic n f → Harmonic n g →
      (Nat.card (SphereZero f g) = 2 ↔
        ∃ (p : Sphere) (a b : Coeff), Angular.det a b ≠ 0 ∧
          Law.inFrame frames p f = solid n a ∧ Law.inFrame frames p g = solid n b) :=
  ForgetDB.Harmonics.Signed.Gichev.two_zeros_iff

public theorem problem_sphere_two_distinct :
    ∀ n : ℕ, 0 < n →
      (∀ p q, Harmonic n p → Harmonic n q → (2 : ℕ∞) ≤ ENat.card (SphereZero p q)) ∧
      ∃ p q, Harmonic n p ∧ Harmonic n q ∧ ENat.card (SphereZero p q) = 2 :=
  sphere_two_distinct

open SplitRoots SplitRoots.Joint

public theorem problem_sphere_table :
    ∀ n m : ℕ, 0 < n → Achieves n m (minimum n m) ∧
      ∀ p q, Harmonic n p → Harmonic m q → ∀ [Finite (SphereZero p q)],
        (∀ z : SphereZero p q, TransverseAt p q z.val) →
          minimum n m ≤ Nat.card (SphereZero p q) :=
  SplitRoots.sphere_table

open Extremal

public theorem problem_sphere_min :
    ∀ j n : ℕ, 0 < n →
      (Even n → ∃ p, Harm j n p ∧ ∀ x, ¬Extremal.Roots p x) ∧
      (Odd n → (∀ p, Harm j n p →
        ∃ x, x ≠ -x ∧ Extremal.Roots p x ∧ Extremal.Roots p (-x)) ∧
        ∃ p, Harm j n p ∧ (∀ x, Extremal.Roots p x ↔ x = axisPt j ∨ x = -axisPt j) ∧
          ∀ x, Extremal.Roots p x → Extremal.Simple p x) :=
  Extremal.sphere_min

public theorem problem_odd_zero :
    ∀ {m : ℕ} [NeZero m] (f : OddZero.V (m + 1) → OddZero.V m), Continuous f →
      (∀ x, f (-x) = -f x) → ∃ x, x ≠ 0 ∧ f x = 0 :=
  OddZero.odd_zero

public theorem problem_crossing :
    ∀ {k : ℕ} {V : ℝ → ℝ} {D : ℤ}, 0 < k → Loop V → Winds (w (sn k) V) D →
      (D : ℝ) * 2 = -∑ j ∈ Finset.range (2 * k),
        (-1 : ℝ) ^ j * Spectrum.sgn (V (Spectrum.ray k j)) :=
  ForgetDB.Harmonics.Signed.Gichev.Spectrum.crossing

public theorem problem_all_intermediate :
    ∀ {k l : ℕ} {B : ℝ} {D : ℤ}, k > 0 → l > 0 → B ≠ 0 → D.natAbs ≤ k.gcd l →
      ∃ P : Prescribe.Bin,
        (∀ x, Tendsto (fun r : ℝ => Prescribe.corrected l B P (rayPt r x) / r ^ l)
          (𝓝[>] 0) (𝓝 (B * sn l x))) ∧
        LocalDegree (couple (piece k 1) (Prescribe.corrected l B P)) D :=
  ForgetDB.Harmonics.Signed.Gichev.Spectrum.Prescribe.all_intermediate

public theorem problem_equality_signs :
    ∀ {n : ℕ} {f g : Form} {P : Type}, Fintype P → 0 < n → Harmonic n f → Harmonic n g →
      NoRealInfinity f g → ∀ D : Signed.Chart P n f g,
        (∑ᶠ z : SphereZero f g,
          Nat.gcd (Nat.card (nodalLines f z.val)) (Nat.card (nodalLines g z.val))) = 2 * n →
          ∀ i, |D.degree i| = (Nat.gcd (orderAt (D.center i) f) (orderAt (D.center i) g) : ℤ) ∧
            0 < D.moment i * D.degree i :=
  ForgetDB.Harmonics.Signed.Gichev.equality_signs

open Conic.Five
open Niven (Q)

public theorem problem_circles_iff :
    ∀ n : ℕ, (∀ f g : Conic.Form, f.IsHomogeneous n → g.IsHomogeneous n →
      Conic.lap f = 0 → Conic.lap g = 0 → LinearIndependent ℝ ![f, g] →
        Conic.Circular (Conic.zeroSet f g)) ↔ n ≤ 4 :=
  Conic.circles_iff

public theorem problem_quintic_isolated :
    ∃ f g : Conic.Form, f.IsHomogeneous 5 ∧ g.IsHomogeneous 5 ∧ Conic.lap f = 0 ∧
      Conic.lap g = 0 ∧ LinearIndependent ℝ ![f, g] ∧
      (Conic.isolated (Conic.zeroSet f g)).ncard = 14 ∧
      ∀ P : Finset ((Fin 3 → ℝ) × ℝ), (∀ p ∈ P, p.1 ≠ 0) →
        ∃ z ∈ Conic.zeroSet f g, ∀ p ∈ P, p.1 0 * z 0 + p.1 1 * z 1 + p.1 2 * z 2 ≠ p.2 :=
  Conic.quintic_isolated

public theorem problem_necessary :
    ∀ {w f g : Conic.Form}, w.IsHomogeneous 2 → w ≠ 0 →
      f.IsHomogeneous 5 → g.IsHomogeneous 5 → Conic.lap f = 0 → Conic.lap g = 0 →
      LinearIndependent ℝ ![f, g] → w ∣ f → w ∣ g →
      ∃ (e : Conic.Frame) (a b c : ℝ), Orthonormal ℝ e ∧ Conic.rotate e w = Q a b c ∧
        (Conic.Simple a b c → ∃ r, (r = plus ∨ r = minus) ∧
          (Ratio a b c r ∨ Ratio a c b r ∨ Ratio b c a r)) :=
  Conic.Five.necessary

public theorem problem_basis :
    ∀ r : ℝ, r = plus ∨ r = minus →
      let a := A₀ r
      let b := B₀ r
      Conic.Simple a b 1 ∧ 0 < a ∧ b < 0 ∧
      LinearIndependent ℝ ![Conic.U a b, Conic.V a b] ∧
      Conic.lap (Conic.U a b) = 0 ∧ Conic.lap (Conic.V a b) = 0 ∧
      (Conic.U a b).IsHomogeneous 5 ∧ (Conic.V a b).IsHomogeneous 5 ∧
      Q a b 1 ∣ Conic.U a b ∧ Q a b 1 ∣ Conic.V a b ∧
      ∀ p : Conic.Form, p.IsHomogeneous 5 → Conic.lap p = 0 → Q a b 1 ∣ p →
        ∃ s t : ℝ, p = s • Conic.U a b + t • Conic.V a b :=
  Conic.Five.basis

public theorem problem_distinct :
    ∀ {e : Conic.Frame}, Orthonormal ℝ e → ∀ t : ℝ,
      Conic.rotate e (Q (A₀ plus) (B₀ plus) 1) ≠ MvPolynomial.C t * Q (A₀ minus) (B₀ minus) 1 :=
  Conic.Five.distinct

public theorem problem_separated_sign :
    ∀ {k l : ℕ} {u b : ℝ} {D : ℤ} {C : ℂ} {U V : ℂ → ℝ}, k > 0 → l > 0 → Separate k l C →
      Leading U k 1 → Leading V l C → LocalDegree (couple U V) D → b > 0 →
      (∀ x, piece l C (phase x) = b * rot l u x) →
      let g := k.gcd l
      let a := k / g
      let c := l / g
      (D : ℝ) = if a % 2 = 1 ∧ c % 2 = 1
        then -(g : ℝ) * (-1 : ℝ) ^ ((a - 1) / 2) * Spectrum.sgn (Real.cos (a * u))
        else 0 :=
  ForgetDB.Harmonics.Signed.Gichev.Spectrum.separated_sign

public theorem problem_mode_spectrum :
    ∀ {k l : ℕ} {C E : ℂ}, k > 0 → l > 0 → C ≠ 0 → E ≠ 0 →
      ∀ᶠ n in atTop, ∀ D : ℤ, AngularMode.Occurs n k l C E D ↔ PairRange k l C E D :=
  ForgetDB.Harmonics.Signed.Gichev.Spectrum.AngularMode.mode_spectrum

open ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface

public theorem problem_elliptic_jet_index :
    ∀ {u v : Surface.Plane} {k l : ℕ} {L K : Operator}, 0 < k → 0 < l →
      Surface.Smooth u → Surface.Smooth v → JetOrder u k → JetOrder v l →
      L.Regular → K.Regular → L.Common K → L.Solves u → K.Solves v → Isolated (couple u v) →
      u 0 = 0 ∧ v 0 = 0 ∧ ∃! D : ℤ, LocalDegree (couple u v) D ∧ D.natAbs ≤ Nat.gcd k l :=
  ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface.elliptic_jet_index

public theorem problem_eigen_index :
    ∀ {S : Type*} [TopologicalSpace S] {o : S} {k l : ℕ} {u v : S → ℝ} {μ ν : ℝ}
      {a : Surface.Chart o}, a.metric.Regular → 0 < k → 0 < l →
      Surface.Smooth (a.pull u) → Surface.Smooth (a.pull v) → a.Order u k → a.Order v l →
      a.Eigen u μ → a.Eigen v ν → Punctured o u v →
      u o = 0 ∧ v o = 0 ∧ ∃! D : ℤ, a.Index u v D ∧ D.natAbs ≤ Nat.gcd k l :=
  ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface.Chart.eigen_index

public theorem problem_surface_shared :
    ∀ {S : Type*} [TopologicalSpace S] {o : S} {k l : ℕ} {D : ℤ} {a b : Surface.Chart o} {c e : ℂ},
      a.IsothermalFor b → 0 < k → 0 < l → c ≠ 0 → e ≠ 0 → SharedRay k l c e →
      (a.RangeAt b k l c e D ↔ D = 0 ∨ D.natAbs ∣ k.gcd l) :=
  ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface.Chart.surface_shared

public theorem problem_surface_separated :
    ∀ {S : Type*} [TopologicalSpace S] {o : S} {k l : ℕ} {a b : Surface.Chart o} {c e : ℂ},
      a.IsothermalFor b → 0 < k → 0 < l → c ≠ 0 → e ≠ 0 → ¬SharedRay k l c e →
      (∃! D, a.RangeAt b k l c e D) ∧
      ∀ D, a.RangeAt b k l c e D → D = 0 ∨ D.natAbs = k.gcd l :=
  ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface.Chart.surface_separated

public theorem problem_surface_polynomials :
    ∀ {S : Type*} [TopologicalSpace S] {o : S} {k l : ℕ} {D : ℤ} {a b : Surface.Chart o} {c e : ℂ},
      a.IsothermalFor b → 0 < k → 0 < l → c ≠ 0 → e ≠ 0 → a.RangeAt b k l c e D →
      ∃ u v : S → ℝ, b.PolynomialGerm u ∧ b.PolynomialGerm v ∧
        a.Initial b u k c ∧ a.Initial b v l e ∧
        u o = 0 ∧ v o = 0 ∧ Punctured o u v ∧ a.Index u v D :=
  ForgetDB.Harmonics.Signed.Gichev.Spectrum.Surface.Chart.surface_polynomials

public theorem problem_projective_gcd :
    ∀ {n : ℕ} {f g : Form}, 0 < n → Even n → Harmonic n f → Harmonic n g →
      ∀ [Finite (Projective.Zeros f g)], n ≤ ∑ᶠ p : Projective.Zeros f g, Projective.weight p :=
  ForgetDB.Harmonics.Signed.Gichev.Projective.projective_gcd

public theorem problem_one_iff :
    ∀ {n : ℕ} {f g : Form}, 0 < n → Even n → Harmonic n f → Harmonic n g →
      (Nat.card (Projective.Zeros f g) = 1 ↔
        ∃ (p : Sphere) (a b : Coeff), Angular.det a b ≠ 0 ∧
          Law.inFrame frames p f = solid n a ∧ Law.inFrame frames p g = solid n b) :=
  ForgetDB.Harmonics.Signed.Gichev.Projective.one_iff

public theorem problem_gcd_six_example :
    let u : ℂ → ℝ := fun z => (z ^ 12).im
    let v : ℂ → ℝ := fun z => (z ^ 18).im + (z ^ 21).im + (z ^ 24).re
    Leading u 12 1 ∧ Leading v 18 1 ∧ LocalDegree (couple u v) (-3) ∧ ¬Planar 12 18 1 4 :=
  ForgetDB.Harmonics.Signed.Gichev.Spectrum.gcd_six_example

public theorem problem_two_indices :
    LocalDegree (couple EllipticExample.cubic EllipticExample.quintic) 3 ∧
      LocalDegree (couple EllipticExample.cubic EllipticExample.skew) (-3) :=
  ForgetDB.Harmonics.Signed.Gichev.Spectrum.EllipticExample.two_indices

public theorem problem_full_list :
    ∀ {ι : Type} [Finite ι] (d : ι → ℕ), (∀ i, 0 < d i) →
      ∃ p : ι → Form, (∀ i, Harmonic (d i) (p i)) ∧ (∀ i, RegularNodal (p i)) ∧
        (∀ i j, i ≠ j → GoodPair (minimum (d i) (d j)) (p i) (p j)) ∧
        (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
          ∀ z, value (p i) z = 0 → value (p j) z = 0 → value (p k) z ≠ 0) ∧
        (∀ n, {i | d i = n}.ncard ≤ 2 * n + 1 → LinearIndepOn ℝ p {i | d i = n}) ∧
        (∀ n, {i | d i = n}.ncard = 2 * n + 1 →
          ∀ q, Harmonic n q → q ∈ Submodule.span ℝ (p '' {i | d i = n})) :=
  SplitRoots.Joint.full_list

public theorem problem_sphere_table_complex :
    ∀ n m : ℕ, 0 < n → 0 < m →
      (∃ p q, Harmonic n p ∧ Harmonic m q ∧ (complexPair p q).Finite ∧
        LinearIndependent ℝ ![p, q] ∧ GoodPair (minimum n m) p q) ∧
      ∀ p q, Harmonic n p → Harmonic m q → (complexPair p q).Finite →
        (∀ z : SphereZero p q, TransverseAt p q z.val) →
          minimum n m ≤ Nat.card (SphereZero p q) :=
  SplitRoots.Joint.sphere_table_complex

public theorem problem_sphere_min_complex :
    ∀ j n : ℕ, 0 < n →
      (Even n → ∃ p, Harm j n p ∧ (Cx.quadric p).Finite ∧
        LinearIndependent ℝ (fun i => Cx.restrict (p i)) ∧ ∀ x, ¬Extremal.Roots p x) ∧
      (Odd n → (∀ p, Harm j n p →
        ∃ x, x ≠ -x ∧ Extremal.Roots p x ∧ Extremal.Roots p (-x)) ∧
        ∃ p, Harm j n p ∧ (Cx.quadric p).Finite ∧
          LinearIndependent ℝ (fun i => Cx.restrict (p i)) ∧
          (∃ y, y ≠ -y ∧ ∀ x, Extremal.Roots p x ↔ x = y ∨ x = -y) ∧
          ∀ x, Extremal.Roots p x → Extremal.Simple p x) :=
  Extremal.Cx.sphere_min_complex
