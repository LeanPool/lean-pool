/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Recovered.C179.ClockSieve
public import LeanPool.C179Clock.C179Recovered.RadicalCell

/-! # Rational Rate

Support for the physical clock synchronization theorem. -/

@[expose] public section
namespace C179
open Polynomial IntermediateField
open scoped IntermediateField
variable {K : Type*} [Field K]
/-- Four complementary Kummer extensions, each fixing all other *twelve*
underlying root cells, not an independent extension for every quartet entry. -/
structure PrivateRoot (W : Cell → K) (z : K) (q : ℕ) (i : Rows) where
  /-- The subfield over which the chosen cell root is isolated. -/
  base : Subfield K
  /-- The radicand for the chosen cell, represented in its base subfield. -/
  rad : base
  power : W (piv i)^q = (rad : K)
  phase : z ∈ base
  others : ∀ k, k ≠ piv i → W k ∈ base
  generates : (base : Type _)⟮W (piv i)⟯ = ⊤
theorem private_root_rotations (W : Cell → K) {z : K} {m q : ℕ} (hq : 1 < q)
    (cop : m.Coprime q) (prim : IsPrimitiveRoot z q)
    (D : ∀ i, PrivateRoot W z q i)
    (irr : ∀ i, Irreducible (X ^ q - C (D i).rad)) :
    PivotRotations (fun k => W k^m) (z^m) := by
  have hq0 : q ≠ 0 := Nat.ne_zero_of_lt hq
  refine ⟨pow_ne_zero _ (prim.ne_zero hq0),?_,?_⟩
  · intro he
    exact (Nat.ne_of_gt hq) (Nat.eq_one_of_dvd_coprimes cop ((prim.pow_eq_one_iff_dvd m).mp he)
      (dvd_refl q))
  · intro i
    let d := D i
    obtain ⟨σ,hσ⟩ := A62U5.RoundTwo.binomial_automorphism hq0 d.rad (W (piv i)) z d.power
      prim.pow_eq_one (irr i) d.generates
    have fixed (x : K) (h : x ∈ d.base) : σ x = x := σ.commutes (⟨x,h⟩ : d.base)
    refine ⟨σ.toRingEquiv,?_,?_,?_⟩
    · change σ (z^m)=z^m;rw [map_pow,fixed z d.phase]
    · change σ (W (piv i)^m) = z^m * W (piv i)^m;rw [map_pow,hσ,mul_pow]
    · intro k hk;change σ (W k^m)=W k^m;rw [map_pow,fixed _ (d.others k hk)]
/-- Twelve physical samples reject every shifted rational branch with this
proper denominator, from four private irreducibility certificates. -/
theorem rational_no_trace (W : Cell → K) {z : K} {m q : ℕ} (hq : 1 < q)
    (hm : 0 < m) (cop : m.Coprime q) (prim : IsPrimitiveRoot z q)
    (D : ∀ i, PrivateRoot W z q i) (irr : ∀ i, Irreducible (X ^ q - C (D i).rad))
    (ι : K →+* ℂ) (a : Cell → ℝ) (ha : StrictMono a)
    (evalW : ∀ i, ι (W i) = ((Real.exp (a i / q) : ℝ) : ℂ)) (h τ : ℝ) :
    ¬ fourRowTrace (fun i => Real.cosh (((m:ℝ)/q)*a i+h)) τ := by
  apply excludes_shifted_trace
  apply exp_pivots_nonsingular (fun i => W i^m) (z^m) (private_root_rotations W hq cop prim D irr)
    ι _ (by positivity) a ha
  intro i
  simp only [map_pow,evalW,←Complex.ofReal_pow,Complex.ofReal_inj,←Real.exp_natCast_mul]
  congr 1;ring
end C179
