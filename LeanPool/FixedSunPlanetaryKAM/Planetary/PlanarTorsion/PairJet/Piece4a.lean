/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/

/- Adapted for Lean Pool from scottnarmstrong/KAM-dev at b6af80d73f92. -/
module

public import LeanPool.FixedSunPlanetaryKAM.Planetary.PlanarTorsion.PairJet.Rot
public import LeanPool.FixedSunPlanetaryKAM.Planetary.PlanarTorsion.PairJet.Reduction

/-!
# Planar quartic torsion: Fourier expansion and torus average of pieces of the pair jet

Blueprint P, Part 11b (`stepP:p11b:pj-bin`, `stepP:p11b:pj-avg`): the pieces q44a, q413, q422 of
the binomial expansion are expanded as finite Fourier sums (`p11cPJLN_*` neutral terms, `p11cPJLC_*` charged
terms) and averaged over the torus; only the neutral terms contribute.
See `PairJet.Rot` for the table regeneration procedure.
-/

@[expose] public noncomputable section
open Set MeasureTheory Real Function Filter
open scoped Topology
namespace KAM.Planetary
open KAM.Planetary.OrbitJet

/-- Block 0 of the charge-zero Fourier monomials in the `q44a` pair-jet contribution. -/
def p11cPJLNQ44aBlock0 (α ζ1 ζb1 ζ2 ζb2 : ℂ) : List PJTerm :=
  let ζ1Pow2 : ℂ := ζ1 ^ 2
  let ζb1Pow2 : ℂ := ζb1 ^ 2
  let ζb2Pow2 : ℂ := ζb2 ^ 2
  let ζ2Pow2 : ℂ := ζ2 ^ 2
  [
    ⟨(1/64 : ℂ) * α * ζ1Pow2 * ζb1Pow2, 2, 2, 0, 0, 1, 0, 3⟩,
    ⟨(1/64 : ℂ) * α * ζ1Pow2 * ζb1Pow2, 2, 2, 0, 0, 0, 1, 3⟩,
    ⟨(3/16 : ℂ) * α * ζ1Pow2 * ζb1 * ζb2, 2, 1, 0, 1, 0, 1, 3⟩,
    ⟨(-1/64 : ℂ) * α * ζ1Pow2 * ζb2Pow2, 2, 0, 0, 2, 1, 0, 3⟩,
    ⟨(-9/64 : ℂ) * α * ζ1Pow2 * ζb2Pow2, 2, 0, 0, 2, 0, 1, 3⟩,
    ⟨(3/16 : ℂ) * α * ζ1 * ζb1Pow2 * ζ2, 1, 2, 1, 0, 1, 0, 3⟩,
    ⟨(-1/4 : ℂ) * α * ζ1 * ζb1 * ζ2 * ζb2, 1, 1, 1, 1, 1, 0, 3⟩,
    ⟨(-1/4 : ℂ) * α * ζ1 * ζb1 * ζ2 * ζb2, 1, 1, 1, 1, 0, 1, 3⟩,
    ⟨(3/16 : ℂ) * α * ζ1 * ζ2 * ζb2Pow2, 1, 0, 1, 2, 0, 1, 3⟩,
    ⟨(-9/64 : ℂ) * α * ζb1Pow2 * ζ2Pow2, 0, 2, 2, 0, 1, 0, 3⟩,
    ⟨(-1/64 : ℂ) * α * ζb1Pow2 * ζ2Pow2, 0, 2, 2, 0, 0, 1, 3⟩,
    ⟨(3/16 : ℂ) * α * ζb1 * ζ2Pow2 * ζb2, 0, 1, 2, 1, 1, 0, 3⟩,
    ⟨(1/64 : ℂ) * α * ζ2Pow2 * ζb2Pow2, 0, 0, 2, 2, 1, 0, 3⟩,
    ⟨(1/64 : ℂ) * α * ζ2Pow2 * ζb2Pow2, 0, 0, 2, 2, 0, 1, 3⟩]

/-- The charge-zero Fourier monomials in the `q44a` pair-jet contribution. -/
def p11cPJLNQ44a (α ζ1 ζb1 ζ2 ζb2 : ℂ) : List PJTerm :=
  p11cPJLNQ44aBlock0 α ζ1 ζb1 ζ2 ζb2

/-- Block 0 of the nonzero-charge Fourier monomials in the `q44a` pair-jet contribution. -/
def p11cPJLCQ44aBlock0 (α ζ1 ζb1 ζ2 ζb2 : ℂ) : List PJTerm :=
  let αPow2 : ℂ := α ^ 2
  let ζ1Pow3 : ℂ := ζ1 ^ 3
  let ζ1Pow2 : ℂ := ζ1 ^ 2
  let ζ2Pow2 : ℂ := ζ2 ^ 2
  let ζb1Pow3 : ℂ := ζb1 ^ 3
  [
    ⟨(-3/128 : ℂ) * α * ζ1 ^ 4, 4, 0, 0, 0, 1, 0, 3⟩,
    ⟨(-125/384 : ℂ) * α * ζ1 ^ 4, 4, 0, 0, 0, 0, 1, 3⟩,
    ⟨(-1/12 : ℂ) * αPow2 * ζ1 ^ 4, 4, 0, 0, 0, 0, 0, 3⟩,
    ⟨(-1/24 : ℂ) * α * ζ1Pow3 * ζb1, 3, 1, 0, 0, 1, 0, 3⟩,
    ⟨(3/8 : ℂ) * α * ζ1Pow3 * ζb1, 3, 1, 0, 0, 0, 1, 3⟩,
    ⟨(1/12 : ℂ) * αPow2 * ζ1Pow3 * ζb1, 3, 1, 0, 0, 0, 0, 3⟩,
    ⟨(-1/48 : ℂ) * α * ζ1Pow3 * ζ2, 3, 0, 1, 0, 1, 0, 3⟩,
    ⟨(1/2 : ℂ) * α * ζ1Pow3 * ζ2, 3, 0, 1, 0, 0, 1, 3⟩,
    ⟨(1/16 : ℂ) * α * ζ1Pow3 * ζb2, 3, 0, 0, 1, 1, 0, 3⟩,
    ⟨(-1/6 : ℂ) * α * ζ1Pow3 * ζb2, 3, 0, 0, 1, 0, 1, 3⟩,
    ⟨(-9/16 : ℂ) * α * ζ1Pow2 * ζb1 * ζ2, 2, 1, 1, 0, 0, 1, 3⟩,
    ⟨(-3/64 : ℂ) * α * ζ1Pow2 * ζ2Pow2, 2, 0, 2, 0, 1, 0, 3⟩,
    ⟨(-3/64 : ℂ) * α * ζ1Pow2 * ζ2Pow2, 2, 0, 2, 0, 0, 1, 3⟩,
    ⟨(1/16 : ℂ) * α * ζ1Pow2 * ζ2 * ζb2, 2, 0, 1, 1, 1, 0, 3⟩,
    ⟨(3/16 : ℂ) * α * ζ1Pow2 * ζ2 * ζb2, 2, 0, 1, 1, 0, 1, 3⟩,
    ⟨(3/8 : ℂ) * α * ζ1 * ζb1Pow3, 1, 3, 0, 0, 1, 0, 3⟩,
    ⟨(-1/24 : ℂ) * α * ζ1 * ζb1Pow3, 1, 3, 0, 0, 0, 1, 3⟩,
    ⟨(1/12 : ℂ) * αPow2 * ζ1 * ζb1Pow3, 1, 3, 0, 0, 0, 0, 3⟩,
    ⟨(-9/16 : ℂ) * α * ζ1 * ζb1 ^ 2 * ζb2, 1, 2, 0, 1, 1, 0, 3⟩,
    ⟨(3/16 : ℂ) * α * ζ1 * ζb1 * ζ2Pow2, 1, 1, 2, 0, 1, 0, 3⟩,
    ⟨(1/16 : ℂ) * α * ζ1 * ζb1 * ζ2Pow2, 1, 1, 2, 0, 0, 1, 3⟩,
    ⟨(1/16 : ℂ) * α * ζ1 * ζb1 * ζb2 ^ 2, 1, 1, 0, 2, 1, 0, 3⟩,
    ⟨(3/16 : ℂ) * α * ζ1 * ζb1 * ζb2 ^ 2, 1, 1, 0, 2, 0, 1, 3⟩,
    ⟨(1/2 : ℂ) * α * ζ1 * ζ2 ^ 3, 1, 0, 3, 0, 1, 0, 3⟩,
    ⟨(-1/48 : ℂ) * α * ζ1 * ζ2 ^ 3, 1, 0, 3, 0, 0, 1, 3⟩,
    ⟨(-9/16 : ℂ) * α * ζ1 * ζ2Pow2 * ζb2, 1, 0, 2, 1, 1, 0, 3⟩,
    ⟨(1/16 : ℂ) * α * ζ1 * ζb2 ^ 3, 1, 0, 0, 3, 1, 0, 3⟩,
    ⟨(-1/6 : ℂ) * α * ζ1 * ζb2 ^ 3, 1, 0, 0, 3, 0, 1, 3⟩,
    ⟨(-125/384 : ℂ) * α * ζb1 ^ 4, 0, 4, 0, 0, 1, 0, 3⟩,
    ⟨(-3/128 : ℂ) * α * ζb1 ^ 4, 0, 4, 0, 0, 0, 1, 3⟩,
    ⟨(-1/12 : ℂ) * αPow2 * ζb1 ^ 4, 0, 4, 0, 0, 0, 0, 3⟩,
    ⟨(-1/6 : ℂ) * α * ζb1Pow3 * ζ2, 0, 3, 1, 0, 1, 0, 3⟩,
    ⟨(1/16 : ℂ) * α * ζb1Pow3 * ζ2, 0, 3, 1, 0, 0, 1, 3⟩,
    ⟨(1/2 : ℂ) * α * ζb1Pow3 * ζb2, 0, 3, 0, 1, 1, 0, 3⟩,
    ⟨(-1/48 : ℂ) * α * ζb1Pow3 * ζb2, 0, 3, 0, 1, 0, 1, 3⟩,
    ⟨(3/16 : ℂ) * α * ζb1 ^ 2 * ζ2 * ζb2, 0, 2, 1, 1, 1, 0, 3⟩]

/-- Block 1 of the nonzero-charge Fourier monomials in the `q44a` pair-jet contribution. -/
def p11cPJLCQ44aBlock1 (α _ζ1 ζb1 ζ2 ζb2 : ℂ) : List PJTerm :=
  let ζ2Pow3 : ℂ := ζ2 ^ 3
  let ζb2Pow3 : ℂ := ζb2 ^ 3
  [
    ⟨(1/16 : ℂ) * α * ζb1 ^ 2 * ζ2 * ζb2, 0, 2, 1, 1, 0, 1, 3⟩,
    ⟨(-3/64 : ℂ) * α * ζb1 ^ 2 * ζb2 ^ 2, 0, 2, 0, 2, 1, 0, 3⟩,
    ⟨(-3/64 : ℂ) * α * ζb1 ^ 2 * ζb2 ^ 2, 0, 2, 0, 2, 0, 1, 3⟩,
    ⟨(-1/6 : ℂ) * α * ζb1 * ζ2Pow3, 0, 1, 3, 0, 1, 0, 3⟩,
    ⟨(1/16 : ℂ) * α * ζb1 * ζ2Pow3, 0, 1, 3, 0, 0, 1, 3⟩,
    ⟨(-9/16 : ℂ) * α * ζb1 * ζ2 * ζb2 ^ 2, 0, 1, 1, 2, 0, 1, 3⟩,
    ⟨(-1/48 : ℂ) * α * ζb1 * ζb2Pow3, 0, 1, 0, 3, 1, 0, 3⟩,
    ⟨(1/2 : ℂ) * α * ζb1 * ζb2Pow3, 0, 1, 0, 3, 0, 1, 3⟩,
    ⟨(-125/384 : ℂ) * α * ζ2 ^ 4, 0, 0, 4, 0, 1, 0, 3⟩,
    ⟨(-3/128 : ℂ) * α * ζ2 ^ 4, 0, 0, 4, 0, 0, 1, 3⟩,
    ⟨(-1/12 : ℂ) * ζ2 ^ 4, 0, 0, 4, 0, 0, 0, 3⟩,
    ⟨(3/8 : ℂ) * α * ζ2Pow3 * ζb2, 0, 0, 3, 1, 1, 0, 3⟩,
    ⟨(-1/24 : ℂ) * α * ζ2Pow3 * ζb2, 0, 0, 3, 1, 0, 1, 3⟩,
    ⟨(1/12 : ℂ) * ζ2Pow3 * ζb2, 0, 0, 3, 1, 0, 0, 3⟩,
    ⟨(-1/24 : ℂ) * α * ζ2 * ζb2Pow3, 0, 0, 1, 3, 1, 0, 3⟩,
    ⟨(3/8 : ℂ) * α * ζ2 * ζb2Pow3, 0, 0, 1, 3, 0, 1, 3⟩,
    ⟨(1/12 : ℂ) * ζ2 * ζb2Pow3, 0, 0, 1, 3, 0, 0, 3⟩,
    ⟨(-3/128 : ℂ) * α * ζb2 ^ 4, 0, 0, 0, 4, 1, 0, 3⟩,
    ⟨(-125/384 : ℂ) * α * ζb2 ^ 4, 0, 0, 0, 4, 0, 1, 3⟩,
    ⟨(-1/12 : ℂ) * ζb2 ^ 4, 0, 0, 0, 4, 0, 0, 3⟩]

/-- The nonzero-charge Fourier monomials in the `q44a` pair-jet contribution. -/
def p11cPJLCQ44a (α ζ1 ζb1 ζ2 ζb2 : ℂ) : List PJTerm :=
  p11cPJLCQ44aBlock0 α ζ1 ζb1 ζ2 ζb2 ++
    p11cPJLCQ44aBlock1 α ζ1 ζb1 ζ2 ζb2

/-- Coefficient after angle averaging for quartic monomial 0 in the `q44a` pair-jet contribution. -/
def p11cPJCQ44aBlock0 (a : ℝ) : ℝ :=
  ((1/32 : ℝ) * a) * p11cLaplace (3/2 : ℝ) 1 a

/-- Coefficient after angle averaging for quartic monomial 1 in the `q44a` pair-jet contribution. -/
def p11cPJCQ44aBlock1 (a : ℝ) : ℝ :=
  ((3/16 : ℝ) * a) * p11cLaplace (3/2 : ℝ) 2 a

/-- Coefficient after angle averaging for quartic monomial 2 in the `q44a` pair-jet contribution. -/
def p11cPJCQ44aBlock2 (a : ℝ) : ℝ :=
  ((-1/64 : ℝ) * a) * p11cLaplace (3/2 : ℝ) 1 a +
        ((-9/64 : ℝ) * a) * p11cLaplace (3/2 : ℝ) 3 a

/-- Coefficient after angle averaging for quartic monomial 3 in the `q44a` pair-jet contribution. -/
def p11cPJCQ44aBlock3 (a : ℝ) : ℝ :=
  ((3/16 : ℝ) * a) * p11cLaplace (3/2 : ℝ) 2 a

/-- Coefficient after angle averaging for quartic monomial 4 in the `q44a` pair-jet contribution. -/
def p11cPJCQ44aBlock4 (a : ℝ) : ℝ :=
  ((-1/2 : ℝ) * a) * p11cLaplace (3/2 : ℝ) 1 a

/-- Coefficient after angle averaging for quartic monomial 5 in the `q44a` pair-jet contribution. -/
def p11cPJCQ44aBlock5 (a : ℝ) : ℝ :=
  ((3/16 : ℝ) * a) * p11cLaplace (3/2 : ℝ) 2 a

/-- Coefficient after angle averaging for quartic monomial 6 in the `q44a` pair-jet contribution. -/
def p11cPJCQ44aBlock6 (a : ℝ) : ℝ :=
  ((-1/64 : ℝ) * a) * p11cLaplace (3/2 : ℝ) 1 a +
        ((-9/64 : ℝ) * a) * p11cLaplace (3/2 : ℝ) 3 a

/-- Coefficient after angle averaging for quartic monomial 7 in the `q44a` pair-jet contribution. -/
def p11cPJCQ44aBlock7 (a : ℝ) : ℝ :=
  ((3/16 : ℝ) * a) * p11cLaplace (3/2 : ℝ) 2 a

/-- Coefficient after angle averaging for quartic monomial 8 in the `q44a` pair-jet contribution. -/
def p11cPJCQ44aBlock8 (a : ℝ) : ℝ :=
  ((1/32 : ℝ) * a) * p11cLaplace (3/2 : ℝ) 1 a

theorem p11cPJLN_q44a_0_ok (α ζ1 ζb1 ζ2 ζb2 : ℂ) : ∀ t ∈ p11cPJLNQ44aBlock0 α ζ1 ζb1 ζ2 ζb2,
  t.charge
    = 0 := by
  unfold p11cPJLNQ44aBlock0
  simp [PJTerm.charge]

theorem p11cPJLC_q44a_0_ok (α ζ1 ζb1 ζ2 ζb2 : ℂ) : ∀ t ∈ p11cPJLCQ44aBlock0 α ζ1 ζb1 ζ2 ζb2,
  t.charge
    ≠ 0 := by
  unfold p11cPJLCQ44aBlock0
  simp [PJTerm.charge]

theorem p11cPJLC_q44a_1_ok (α ζ1 ζb1 ζ2 ζb2 : ℂ) : ∀ t ∈ p11cPJLCQ44aBlock1 α ζ1 ζb1 ζ2 ζb2,
  t.charge
    ≠ 0 := by
  unfold p11cPJLCQ44aBlock1
  simp [PJTerm.charge]

theorem p11cPJ_q44a_neutral (α ζ1 ζb1 ζ2 ζb2 : ℂ) : ∀ t ∈ p11cPJLNQ44a α ζ1 ζb1 ζ2 ζb2, t.charge =
    0 := by
  unfold p11cPJLNQ44a
  exact p11cPJLN_q44a_0_ok _ _ _ _ _

theorem p11cPJ_q44a_charged (α ζ1 ζb1 ζ2 ζb2 : ℂ) : ∀ t ∈ p11cPJLCQ44a α ζ1 ζb1 ζ2 ζb2, t.charge ≠
    0 := by
  unfold p11cPJLCQ44a
  simp only [List.forall_mem_append]
  exact ⟨p11cPJLC_q44a_0_ok _ _ _ _ _, p11cPJLC_q44a_1_ok _ _ _ _ _⟩

theorem p11cPJ_q44a_eq (α ζ1 ζb1 ζ2 ζb2 Em0 Ep0 Em1 Ep1 S : ℂ) :
    p11cPJq44a α (ζ1 * Em0) (ζb1 * Ep0) (ζ2 * Em1) (ζb2 * Ep1) (Ep0 * Em1) (Em0 * Ep1) S =
      p11cPJsum (p11cPJLNQ44a α ζ1 ζb1 ζ2 ζb2) Em0 Ep0 Em1 Ep1 S +
        p11cPJsum (p11cPJLCQ44a α ζ1 ζb1 ζ2 ζb2) Em0 Ep0 Em1 Ep1 S := by
  simp only [p11cPJq44a, p11cPJLNQ44a, p11cPJLCQ44a, p11cPJLNQ44aBlock0, p11cPJLCQ44aBlock0,
      p11cPJLCQ44aBlock1, p11cPJN, p11cPJv, p11cPJj1, p11cPJj2, p11cPJj3, p11cPJj4, Jet5.add,
      Jet5.mul, Jet5.smul, Jet5.neg, p11cPJsum, p11cPJKa, List.map_append, List.sum_append,
      List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  ring

theorem p11cPJ_q44a_avg {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (ζ1 ζb1 ζ2 ζb2 : ℂ) :
    ∫ l in Set.pi univ (fun _ : Fin 2 => Icc (0 : ℝ) (2 * π)),
        p11cPJq44a (a : ℂ) (ζ1 * p11cPJE (-1) (l 0)) (ζb1 * p11cPJE 1 (l 0))
          (ζ2 * p11cPJE (-1) (l 1)) (ζb2 * p11cPJE 1 (l 1))
          (p11cPJE 1 (l 0) * p11cPJE (-1) (l 1)) (p11cPJE (-1) (l 0) * p11cPJE 1 (l 1))
          ((p11cPJS a (l 0 - l 1) : ℝ) : ℂ) =
      ((2 * π : ℝ) : ℂ) * ((2 * π : ℝ) : ℂ) * (
      ζ2 ^ 2 * ζb2 ^ 2 * ((p11cPJCQ44aBlock0 a : ℝ) : ℂ) +
      ζb1 * ζ2 ^ 2 * ζb2 * ((p11cPJCQ44aBlock1 a : ℝ) : ℂ) +
      ζb1 ^ 2 * ζ2 ^ 2 * ((p11cPJCQ44aBlock2 a : ℝ) : ℂ) +
      ζ1 * ζ2 * ζb2 ^ 2 * ((p11cPJCQ44aBlock3 a : ℝ) : ℂ) +
      ζ1 * ζb1 * ζ2 * ζb2 * ((p11cPJCQ44aBlock4 a : ℝ) : ℂ) +
      ζ1 * ζb1 ^ 2 * ζ2 * ((p11cPJCQ44aBlock5 a : ℝ) : ℂ) +
      ζ1 ^ 2 * ζb2 ^ 2 * ((p11cPJCQ44aBlock6 a : ℝ) : ℂ) +
      ζ1 ^ 2 * ζb1 * ζb2 * ((p11cPJCQ44aBlock7 a : ℝ) : ℂ) +
      ζ1 ^ 2 * ζb1 ^ 2 * ((p11cPJCQ44aBlock8 a : ℝ) : ℂ)) := by
  have h : ∀ l : Fin 2 → ℝ,
      p11cPJq44a (a : ℂ) (ζ1 * p11cPJE (-1) (l 0)) (ζb1 * p11cPJE 1 (l 0))
          (ζ2 * p11cPJE (-1) (l 1)) (ζb2 * p11cPJE 1 (l 1))
          (p11cPJE 1 (l 0) * p11cPJE (-1) (l 1)) (p11cPJE (-1) (l 0) * p11cPJE 1 (l 1))
          ((p11cPJS a (l 0 - l 1) : ℝ) : ℂ) =
        p11cPJat a (p11cPJLNQ44a (a : ℂ) ζ1 ζb1 ζ2 ζb2) l +
          p11cPJat a (p11cPJLCQ44a (a : ℂ) ζ1 ζb1 ζ2 ζb2) l := fun l =>
    p11cPJ_q44a_eq _ _ _ _ _ _ _ _ _ _
  simp_rw [h]
  rw [integral_add (p11cPJat_integrableOn ha _) (p11cPJat_integrableOn ha _),
    p11cPJ_sum_integral_charged ha _ (p11cPJ_q44a_charged _ _ _ _ _),
    p11cPJ_sum_integral_neutral ha _ (p11cPJ_q44a_neutral _ _ _ _ _), add_zero]
  simp only [p11cPJLNQ44a, p11cPJLNQ44aBlock0, p11cPJCQ44aBlock0, p11cPJCQ44aBlock1,
    p11cPJCQ44aBlock2,
      p11cPJCQ44aBlock3, p11cPJCQ44aBlock4, p11cPJCQ44aBlock5, p11cPJCQ44aBlock6, p11cPJCQ44aBlock7,
      p11cPJCQ44aBlock8, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, PJTerm.fourierIdx]
  norm_num [p11cPJ_laplace_neg]
  ring

theorem p11cPJ_q44a_integrable {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (ζ1 ζb1 ζ2 ζb2 : ℂ) :
    IntegrableOn (fun l : Fin 2 → ℝ =>
        p11cPJq44a (a : ℂ) (ζ1 * p11cPJE (-1) (l 0)) (ζb1 * p11cPJE 1 (l 0))
          (ζ2 * p11cPJE (-1) (l 1)) (ζb2 * p11cPJE 1 (l 1))
          (p11cPJE 1 (l 0) * p11cPJE (-1) (l 1)) (p11cPJE (-1) (l 0) * p11cPJE 1 (l 1))
          ((p11cPJS a (l 0 - l 1) : ℝ) : ℂ))
      (Set.pi univ (fun _ : Fin 2 => Icc (0 : ℝ) (2 * π))) volume := by
  have h : ∀ l : Fin 2 → ℝ,
      p11cPJq44a (a : ℂ) (ζ1 * p11cPJE (-1) (l 0)) (ζb1 * p11cPJE 1 (l 0))
          (ζ2 * p11cPJE (-1) (l 1)) (ζb2 * p11cPJE 1 (l 1))
          (p11cPJE 1 (l 0) * p11cPJE (-1) (l 1)) (p11cPJE (-1) (l 0) * p11cPJE 1 (l 1))
          ((p11cPJS a (l 0 - l 1) : ℝ) : ℂ) =
        p11cPJat a (p11cPJLNQ44a (a : ℂ) ζ1 ζb1 ζ2 ζb2) l +
          p11cPJat a (p11cPJLCQ44a (a : ℂ) ζ1 ζb1 ζ2 ζb2) l := fun l =>
    p11cPJ_q44a_eq _ _ _ _ _ _ _ _ _ _
  simp_rw [h]
  exact (p11cPJat_integrableOn ha _).add (p11cPJat_integrableOn ha _)

/-- Block 0 of the charge-zero Fourier monomials in the `q413` pair-jet contribution. -/
def p11cPJLNQ413Block0 (α ζ1 ζb1 ζ2 ζb2 : ℂ) : List PJTerm :=
  let αPow2 : ℂ := α ^ 2
  let ζ1Pow2 : ℂ := ζ1 ^ 2
  let ζb1Pow2 : ℂ := ζb1 ^ 2
  let αPow3 : ℂ := α ^ 3
  let ζb2Pow2 : ℂ := ζb2 ^ 2
  [
    ⟨(9/16 : ℂ) * αPow2 * ζ1Pow2 * ζb1Pow2, 2, 2, 0, 0, 2, 0, 5⟩,
    ⟨(-3/8 : ℂ) * αPow2 * ζ1Pow2 * ζb1Pow2, 2, 2, 0, 0, 1, 1, 5⟩,
    ⟨(-1/4 : ℂ) * αPow3 * ζ1Pow2 * ζb1Pow2, 2, 2, 0, 0, 1, 0, 5⟩,
    ⟨(9/16 : ℂ) * αPow2 * ζ1Pow2 * ζb1Pow2, 2, 2, 0, 0, 0, 2, 5⟩,
    ⟨(-1/4 : ℂ) * αPow3 * ζ1Pow2 * ζb1Pow2, 2, 2, 0, 0, 0, 1, 5⟩,
    ⟨(-1/4 : ℂ) * α ^ 4 * ζ1Pow2 * ζb1Pow2, 2, 2, 0, 0, 0, 0, 5⟩,
    ⟨(-39/32 : ℂ) * αPow2 * ζ1Pow2 * ζb1 * ζb2, 2, 1, 0, 1, 2, 0, 5⟩,
    ⟨(27/16 : ℂ) * αPow2 * ζ1Pow2 * ζb1 * ζb2, 2, 1, 0, 1, 1, 1, 5⟩,
    ⟨(3/4 : ℂ) * αPow3 * ζ1Pow2 * ζb1 * ζb2, 2, 1, 0, 1, 1, 0, 5⟩,
    ⟨(-19/32 : ℂ) * αPow2 * ζ1Pow2 * ζb1 * ζb2, 2, 1, 0, 1, 0, 2, 5⟩,
    ⟨((-3/8 : ℂ) * α + (-1/8 : ℂ) * αPow3) * ζ1Pow2 * ζb1 * ζb2, 2, 1, 0, 1, 0, 1, 5⟩,
    ⟨(-1/8 : ℂ) * αPow2 * ζ1Pow2 * ζb1 * ζb2, 2, 1, 0, 1, 0, 0, 5⟩,
    ⟨(9/16 : ℂ) * αPow2 * ζ1Pow2 * ζb2Pow2, 2, 0, 0, 2, 2, 0, 5⟩,
    ⟨(-3/4 : ℂ) * αPow2 * ζ1Pow2 * ζb2Pow2, 2, 0, 0, 2, 1, 1, 5⟩,
    ⟨((-3/16 : ℂ) * α + (-3/16 : ℂ) * αPow3) * ζ1Pow2 * ζb2Pow2, 2, 0, 0, 2, 1, 0, 5⟩,
    ⟨(3/16 : ℂ) * αPow2 * ζ1Pow2 * ζb2Pow2, 2, 0, 0, 2, 0, 2, 5⟩,
    ⟨((3/16 : ℂ) * α + (3/16 : ℂ) * αPow3) * ζ1Pow2 * ζb2Pow2, 2, 0, 0, 2, 0, 1, 5⟩,
    ⟨(-19/32 : ℂ) * αPow2 * ζ1 * ζb1Pow2 * ζ2, 1, 2, 1, 0, 2, 0, 5⟩,
    ⟨(27/16 : ℂ) * αPow2 * ζ1 * ζb1Pow2 * ζ2, 1, 2, 1, 0, 1, 1, 5⟩,
    ⟨((-3/8 : ℂ) * α + (-1/8 : ℂ) * αPow3) * ζ1 * ζb1Pow2 * ζ2, 1, 2, 1, 0, 1, 0, 5⟩,
    ⟨(-39/32 : ℂ) * αPow2 * ζ1 * ζb1Pow2 * ζ2, 1, 2, 1, 0, 0, 2, 5⟩,
    ⟨(3/4 : ℂ) * αPow3 * ζ1 * ζb1Pow2 * ζ2, 1, 2, 1, 0, 0, 1, 5⟩,
    ⟨(-1/8 : ℂ) * αPow2 * ζ1 * ζb1Pow2 * ζ2, 1, 2, 1, 0, 0, 0, 5⟩,
    ⟨(3/2 : ℂ) * αPow2 * ζ1 * ζb1 * ζ2 * ζb2, 1, 1, 1, 1, 2, 0, 5⟩,
    ⟨(-5 : ℂ) * αPow2 * ζ1 * ζb1 * ζ2 * ζb2, 1, 1, 1, 1, 1, 1, 5⟩,
    ⟨((1/2 : ℂ) * α + (1/2 : ℂ) * αPow3) * ζ1 * ζb1 * ζ2 * ζb2, 1, 1, 1, 1, 1, 0, 5⟩,
    ⟨(3/2 : ℂ) * αPow2 * ζ1 * ζb1 * ζ2 * ζb2, 1, 1, 1, 1, 0, 2, 5⟩,
    ⟨((1/2 : ℂ) * α + (1/2 : ℂ) * αPow3) * ζ1 * ζb1 * ζ2 * ζb2, 1, 1, 1, 1, 0, 1, 5⟩,
    ⟨(-39/32 : ℂ) * αPow2 * ζ1 * ζ2 * ζb2Pow2, 1, 0, 1, 2, 2, 0, 5⟩,
    ⟨(27/16 : ℂ) * αPow2 * ζ1 * ζ2 * ζb2Pow2, 1, 0, 1, 2, 1, 1, 5⟩,
    ⟨(3/4 : ℂ) * α * ζ1 * ζ2 * ζb2Pow2, 1, 0, 1, 2, 1, 0, 5⟩,
    ⟨(-19/32 : ℂ) * αPow2 * ζ1 * ζ2 * ζb2Pow2, 1, 0, 1, 2, 0, 2, 5⟩,
    ⟨((-1/8 : ℂ) * α + (-3/8 : ℂ) * αPow3) * ζ1 * ζ2 * ζb2Pow2, 1, 0, 1, 2, 0, 1, 5⟩,
    ⟨(-1/8 : ℂ) * αPow2 * ζ1 * ζ2 * ζb2Pow2, 1, 0, 1, 2, 0, 0, 5⟩,
    ⟨(3/16 : ℂ) * αPow2 * ζb1Pow2 * ζ2 ^ 2, 0, 2, 2, 0, 2, 0, 5⟩,
    ⟨(-3/4 : ℂ) * αPow2 * ζb1Pow2 * ζ2 ^ 2, 0, 2, 2, 0, 1, 1, 5⟩]

/-- Block 1 of the charge-zero Fourier monomials in the `q413` pair-jet contribution. -/
def p11cPJLNQ413Block1 (α _ζ1 ζb1 ζ2 ζb2 : ℂ) : List PJTerm :=
  let ζ2Pow2 : ℂ := ζ2 ^ 2
  let αPow2 : ℂ := α ^ 2
  let ζb2Pow2 : ℂ := ζb2 ^ 2
  [
    ⟨((3/16 : ℂ) * α + (3/16 : ℂ) * α ^ 3) * ζb1 ^ 2 * ζ2Pow2, 0, 2, 2, 0, 1, 0, 5⟩,
    ⟨(9/16 : ℂ) * αPow2 * ζb1 ^ 2 * ζ2Pow2, 0, 2, 2, 0, 0, 2, 5⟩,
    ⟨((-3/16 : ℂ) * α + (-3/16 : ℂ) * α ^ 3) * ζb1 ^ 2 * ζ2Pow2, 0, 2, 2, 0, 0, 1, 5⟩,
    ⟨(-19/32 : ℂ) * αPow2 * ζb1 * ζ2Pow2 * ζb2, 0, 1, 2, 1, 2, 0, 5⟩,
    ⟨(27/16 : ℂ) * αPow2 * ζb1 * ζ2Pow2 * ζb2, 0, 1, 2, 1, 1, 1, 5⟩,
    ⟨((-1/8 : ℂ) * α + (-3/8 : ℂ) * α ^ 3) * ζb1 * ζ2Pow2 * ζb2, 0, 1, 2, 1, 1, 0, 5⟩,
    ⟨(-39/32 : ℂ) * αPow2 * ζb1 * ζ2Pow2 * ζb2, 0, 1, 2, 1, 0, 2, 5⟩,
    ⟨(3/4 : ℂ) * α * ζb1 * ζ2Pow2 * ζb2, 0, 1, 2, 1, 0, 1, 5⟩,
    ⟨(-1/8 : ℂ) * αPow2 * ζb1 * ζ2Pow2 * ζb2, 0, 1, 2, 1, 0, 0, 5⟩,
    ⟨(9/16 : ℂ) * αPow2 * ζ2Pow2 * ζb2Pow2, 0, 0, 2, 2, 2, 0, 5⟩,
    ⟨(-3/8 : ℂ) * αPow2 * ζ2Pow2 * ζb2Pow2, 0, 0, 2, 2, 1, 1, 5⟩,
    ⟨(-1/4 : ℂ) * α * ζ2Pow2 * ζb2Pow2, 0, 0, 2, 2, 1, 0, 5⟩,
    ⟨(9/16 : ℂ) * αPow2 * ζ2Pow2 * ζb2Pow2, 0, 0, 2, 2, 0, 2, 5⟩,
    ⟨(-1/4 : ℂ) * α * ζ2Pow2 * ζb2Pow2, 0, 0, 2, 2, 0, 1, 5⟩,
    ⟨(-1/4 : ℂ) * ζ2Pow2 * ζb2Pow2, 0, 0, 2, 2, 0, 0, 5⟩]

/-- The charge-zero Fourier monomials in the `q413` pair-jet contribution. -/
def p11cPJLNQ413 (α ζ1 ζb1 ζ2 ζb2 : ℂ) : List PJTerm :=
  p11cPJLNQ413Block0 α ζ1 ζb1 ζ2 ζb2 ++
    p11cPJLNQ413Block1 α ζ1 ζb1 ζ2 ζb2

/-- Block 0 of the nonzero-charge Fourier monomials in the `q413` pair-jet contribution. -/
def p11cPJLCQ413Block0 (α ζ1 ζb1 ζ2 ζb2 : ℂ) : List PJTerm :=
  let αPow2 : ℂ := α ^ 2
  let ζ1Pow4 : ℂ := ζ1 ^ 4
  let αPow3 : ℂ := α ^ 3
  let ζ1Pow3 : ℂ := ζ1 ^ 3
  let ζ1Pow2 : ℂ := ζ1 ^ 2
  let ζ2Pow2 : ℂ := ζ2 ^ 2
  [
    ⟨(-1/16 : ℂ) * αPow2 * ζ1Pow4, 4, 0, 0, 0, 2, 0, 5⟩,
    ⟨(-23/48 : ℂ) * αPow2 * ζ1Pow4, 4, 0, 0, 0, 1, 1, 5⟩,
    ⟨(-7/48 : ℂ) * αPow3 * ζ1Pow4, 4, 0, 0, 0, 1, 0, 5⟩,
    ⟨(1/6 : ℂ) * αPow2 * ζ1Pow4, 4, 0, 0, 0, 0, 2, 5⟩,
    ⟨(19/48 : ℂ) * αPow3 * ζ1Pow4, 4, 0, 0, 0, 0, 1, 5⟩,
    ⟨(1/8 : ℂ) * α ^ 4 * ζ1Pow4, 4, 0, 0, 0, 0, 0, 5⟩,
    ⟨(1/48 : ℂ) * αPow2 * ζ1Pow3 * ζb1, 3, 1, 0, 0, 2, 0, 5⟩,
    ⟨(2/3 : ℂ) * αPow2 * ζ1Pow3 * ζb1, 3, 1, 0, 0, 1, 1, 5⟩,
    ⟨(7/24 : ℂ) * αPow3 * ζ1Pow3 * ζb1, 3, 1, 0, 0, 1, 0, 5⟩,
    ⟨(-11/16 : ℂ) * αPow2 * ζ1Pow3 * ζb1, 3, 1, 0, 0, 0, 2, 5⟩,
    ⟨(-7/24 : ℂ) * αPow3 * ζ1Pow3 * ζb1, 3, 1, 0, 0, 0, 1, 5⟩,
    ⟨(-7/96 : ℂ) * αPow2 * ζ1Pow3 * ζ2, 3, 0, 1, 0, 2, 0, 5⟩,
    ⟨(47/48 : ℂ) * αPow2 * ζ1Pow3 * ζ2, 3, 0, 1, 0, 1, 1, 5⟩,
    ⟨((1/24 : ℂ) * α + (1/8 : ℂ) * αPow3) * ζ1Pow3 * ζ2, 3, 0, 1, 0, 1, 0, 5⟩,
    ⟨(-25/32 : ℂ) * αPow2 * ζ1Pow3 * ζ2, 3, 0, 1, 0, 0, 2, 5⟩,
    ⟨((1/3 : ℂ) * α + (-3/4 : ℂ) * αPow3) * ζ1Pow3 * ζ2, 3, 0, 1, 0, 0, 1, 5⟩,
    ⟨(1/8 : ℂ) * αPow2 * ζ1Pow3 * ζ2, 3, 0, 1, 0, 0, 0, 5⟩,
    ⟨(7/32 : ℂ) * αPow2 * ζ1Pow3 * ζb2, 3, 0, 0, 1, 2, 0, 5⟩,
    ⟨(-41/48 : ℂ) * αPow2 * ζ1Pow3 * ζb2, 3, 0, 0, 1, 1, 1, 5⟩,
    ⟨((1/24 : ℂ) * α + (-3/8 : ℂ) * αPow3) * ζ1Pow3 * ζb2, 3, 0, 0, 1, 1, 0, 5⟩,
    ⟨(25/96 : ℂ) * αPow2 * ζ1Pow3 * ζb2, 3, 0, 0, 1, 0, 2, 5⟩,
    ⟨((1/3 : ℂ) * α + (1/4 : ℂ) * αPow3) * ζ1Pow3 * ζb2, 3, 0, 0, 1, 0, 1, 5⟩,
    ⟨(1/8 : ℂ) * αPow2 * ζ1Pow3 * ζb2, 3, 0, 0, 1, 0, 0, 5⟩,
    ⟨(13/32 : ℂ) * αPow2 * ζ1Pow2 * ζb1 * ζ2, 2, 1, 1, 0, 2, 0, 5⟩,
    ⟨(-29/16 : ℂ) * αPow2 * ζ1Pow2 * ζb1 * ζ2, 2, 1, 1, 0, 1, 1, 5⟩,
    ⟨(-1/4 : ℂ) * αPow3 * ζ1Pow2 * ζb1 * ζ2, 2, 1, 1, 0, 1, 0, 5⟩,
    ⟨(57/32 : ℂ) * αPow2 * ζ1Pow2 * ζb1 * ζ2, 2, 1, 1, 0, 0, 2, 5⟩,
    ⟨((-3/8 : ℂ) * α + (3/8 : ℂ) * αPow3) * ζ1Pow2 * ζb1 * ζ2, 2, 1, 1, 0, 0, 1, 5⟩,
    ⟨(-1/8 : ℂ) * αPow2 * ζ1Pow2 * ζb1 * ζ2, 2, 1, 1, 0, 0, 0, 5⟩,
    ⟨(7/8 : ℂ) * αPow2 * ζ1Pow2 * ζ2Pow2, 2, 0, 2, 0, 2, 0, 5⟩,
    ⟨(-3/4 : ℂ) * αPow2 * ζ1Pow2 * ζ2Pow2, 2, 0, 2, 0, 1, 1, 5⟩,
    ⟨((1/16 : ℂ) * α + (-9/16 : ℂ) * αPow3) * ζ1Pow2 * ζ2Pow2, 2, 0, 2, 0, 1, 0, 5⟩,
    ⟨(7/8 : ℂ) * αPow2 * ζ1Pow2 * ζ2Pow2, 2, 0, 2, 0, 0, 2, 5⟩,
    ⟨((-9/16 : ℂ) * α + (1/16 : ℂ) * αPow3) * ζ1Pow2 * ζ2Pow2, 2, 0, 2, 0, 0, 1, 5⟩,
    ⟨(-21/16 : ℂ) * αPow2 * ζ1Pow2 * ζ2 * ζb2, 2, 0, 1, 1, 2, 0, 5⟩,
    ⟨(2 : ℂ) * αPow2 * ζ1Pow2 * ζ2 * ζb2, 2, 0, 1, 1, 1, 1, 5⟩]

/-- Block 1 of the nonzero-charge Fourier monomials in the `q413` pair-jet contribution. -/
def p11cPJLCQ413Block1 (α ζ1 ζb1 ζ2 ζb2 : ℂ) : List PJTerm :=
  let αPow3 : ℂ := α ^ 3
  let αPow2 : ℂ := α ^ 2
  let ζb1Pow3 : ℂ := ζb1 ^ 3
  let ζb1Pow2 : ℂ := ζb1 ^ 2
  let ζ2Pow2 : ℂ := ζ2 ^ 2
  let ζb2Pow2 : ℂ := ζb2 ^ 2
  let ζ2Pow3 : ℂ := ζ2 ^ 3
  [
    ⟨((-1/8 : ℂ) * α + (3/4 : ℂ) * αPow3) * ζ1 ^ 2 * ζ2 * ζb2, 2, 0, 1, 1, 1, 0, 5⟩,
    ⟨(-11/16 : ℂ) * αPow2 * ζ1 ^ 2 * ζ2 * ζb2, 2, 0, 1, 1, 0, 2, 5⟩,
    ⟨((-3/8 : ℂ) * α + (-1/4 : ℂ) * αPow3) * ζ1 ^ 2 * ζ2 * ζb2, 2, 0, 1, 1, 0, 1, 5⟩,
    ⟨(-11/16 : ℂ) * αPow2 * ζ1 * ζb1Pow3, 1, 3, 0, 0, 2, 0, 5⟩,
    ⟨(2/3 : ℂ) * αPow2 * ζ1 * ζb1Pow3, 1, 3, 0, 0, 1, 1, 5⟩,
    ⟨(-7/24 : ℂ) * αPow3 * ζ1 * ζb1Pow3, 1, 3, 0, 0, 1, 0, 5⟩,
    ⟨(1/48 : ℂ) * αPow2 * ζ1 * ζb1Pow3, 1, 3, 0, 0, 0, 2, 5⟩,
    ⟨(7/24 : ℂ) * αPow3 * ζ1 * ζb1Pow3, 1, 3, 0, 0, 0, 1, 5⟩,
    ⟨(57/32 : ℂ) * αPow2 * ζ1 * ζb1Pow2 * ζb2, 1, 2, 0, 1, 2, 0, 5⟩,
    ⟨(-29/16 : ℂ) * αPow2 * ζ1 * ζb1Pow2 * ζb2, 1, 2, 0, 1, 1, 1, 5⟩,
    ⟨((-3/8 : ℂ) * α + (3/8 : ℂ) * αPow3) * ζ1 * ζb1Pow2 * ζb2, 1, 2, 0, 1, 1, 0, 5⟩,
    ⟨(13/32 : ℂ) * αPow2 * ζ1 * ζb1Pow2 * ζb2, 1, 2, 0, 1, 0, 2, 5⟩,
    ⟨(-1/4 : ℂ) * αPow3 * ζ1 * ζb1Pow2 * ζb2, 1, 2, 0, 1, 0, 1, 5⟩,
    ⟨(-1/8 : ℂ) * αPow2 * ζ1 * ζb1Pow2 * ζb2, 1, 2, 0, 1, 0, 0, 5⟩,
    ⟨(-11/16 : ℂ) * αPow2 * ζ1 * ζb1 * ζ2Pow2, 1, 1, 2, 0, 2, 0, 5⟩,
    ⟨(2 : ℂ) * αPow2 * ζ1 * ζb1 * ζ2Pow2, 1, 1, 2, 0, 1, 1, 5⟩,
    ⟨((-1/4 : ℂ) * α + (-3/8 : ℂ) * αPow3) * ζ1 * ζb1 * ζ2Pow2, 1, 1, 2, 0, 1, 0, 5⟩,
    ⟨(-21/16 : ℂ) * αPow2 * ζ1 * ζb1 * ζ2Pow2, 1, 1, 2, 0, 0, 2, 5⟩,
    ⟨((3/4 : ℂ) * α + (-1/8 : ℂ) * αPow3) * ζ1 * ζb1 * ζ2Pow2, 1, 1, 2, 0, 0, 1, 5⟩,
    ⟨(-21/16 : ℂ) * αPow2 * ζ1 * ζb1 * ζb2Pow2, 1, 1, 0, 2, 2, 0, 5⟩,
    ⟨(2 : ℂ) * αPow2 * ζ1 * ζb1 * ζb2Pow2, 1, 1, 0, 2, 1, 1, 5⟩,
    ⟨((3/4 : ℂ) * α + (-1/8 : ℂ) * αPow3) * ζ1 * ζb1 * ζb2Pow2, 1, 1, 0, 2, 1, 0, 5⟩,
    ⟨(-11/16 : ℂ) * αPow2 * ζ1 * ζb1 * ζb2Pow2, 1, 1, 0, 2, 0, 2, 5⟩,
    ⟨((-1/4 : ℂ) * α + (-3/8 : ℂ) * αPow3) * ζ1 * ζb1 * ζb2Pow2, 1, 1, 0, 2, 0, 1, 5⟩,
    ⟨(-25/32 : ℂ) * αPow2 * ζ1 * ζ2Pow3, 1, 0, 3, 0, 2, 0, 5⟩,
    ⟨(47/48 : ℂ) * αPow2 * ζ1 * ζ2Pow3, 1, 0, 3, 0, 1, 1, 5⟩,
    ⟨((-3/4 : ℂ) * α + (1/3 : ℂ) * αPow3) * ζ1 * ζ2Pow3, 1, 0, 3, 0, 1, 0, 5⟩,
    ⟨(-7/96 : ℂ) * αPow2 * ζ1 * ζ2Pow3, 1, 0, 3, 0, 0, 2, 5⟩,
    ⟨((1/8 : ℂ) * α + (1/24 : ℂ) * αPow3) * ζ1 * ζ2Pow3, 1, 0, 3, 0, 0, 1, 5⟩,
    ⟨(1/8 : ℂ) * αPow2 * ζ1 * ζ2Pow3, 1, 0, 3, 0, 0, 0, 5⟩,
    ⟨(57/32 : ℂ) * αPow2 * ζ1 * ζ2Pow2 * ζb2, 1, 0, 2, 1, 2, 0, 5⟩,
    ⟨(-29/16 : ℂ) * αPow2 * ζ1 * ζ2Pow2 * ζb2, 1, 0, 2, 1, 1, 1, 5⟩,
    ⟨((3/8 : ℂ) * α + (-3/8 : ℂ) * αPow3) * ζ1 * ζ2Pow2 * ζb2, 1, 0, 2, 1, 1, 0, 5⟩,
    ⟨(13/32 : ℂ) * αPow2 * ζ1 * ζ2Pow2 * ζb2, 1, 0, 2, 1, 0, 2, 5⟩,
    ⟨(-1/4 : ℂ) * α * ζ1 * ζ2Pow2 * ζb2, 1, 0, 2, 1, 0, 1, 5⟩,
    ⟨(-1/8 : ℂ) * αPow2 * ζ1 * ζ2Pow2 * ζb2, 1, 0, 2, 1, 0, 0, 5⟩]

/-- Block 2 of the nonzero-charge Fourier monomials in the `q413` pair-jet contribution. -/
def p11cPJLCQ413Block2 (α ζ1 ζb1 ζ2 ζb2 : ℂ) : List PJTerm :=
  let αPow2 : ℂ := α ^ 2
  let ζb2Pow3 : ℂ := ζb2 ^ 3
  let αPow3 : ℂ := α ^ 3
  let ζb1Pow4 : ℂ := ζb1 ^ 4
  let ζb1Pow3 : ℂ := ζb1 ^ 3
  let ζb1Pow2 : ℂ := ζb1 ^ 2
  let ζb2Pow2 : ℂ := ζb2 ^ 2
  [
    ⟨(7/32 : ℂ) * αPow2 * ζ1 * ζb2Pow3, 1, 0, 0, 3, 2, 0, 5⟩,
    ⟨(-41/48 : ℂ) * αPow2 * ζ1 * ζb2Pow3, 1, 0, 0, 3, 1, 1, 5⟩,
    ⟨((-3/8 : ℂ) * α + (1/24 : ℂ) * αPow3) * ζ1 * ζb2Pow3, 1, 0, 0, 3, 1, 0, 5⟩,
    ⟨(25/96 : ℂ) * αPow2 * ζ1 * ζb2Pow3, 1, 0, 0, 3, 0, 2, 5⟩,
    ⟨((1/4 : ℂ) * α + (1/3 : ℂ) * αPow3) * ζ1 * ζb2Pow3, 1, 0, 0, 3, 0, 1, 5⟩,
    ⟨(1/8 : ℂ) * αPow2 * ζ1 * ζb2Pow3, 1, 0, 0, 3, 0, 0, 5⟩,
    ⟨(1/6 : ℂ) * αPow2 * ζb1Pow4, 0, 4, 0, 0, 2, 0, 5⟩,
    ⟨(-23/48 : ℂ) * αPow2 * ζb1Pow4, 0, 4, 0, 0, 1, 1, 5⟩,
    ⟨(19/48 : ℂ) * αPow3 * ζb1Pow4, 0, 4, 0, 0, 1, 0, 5⟩,
    ⟨(-1/16 : ℂ) * αPow2 * ζb1Pow4, 0, 4, 0, 0, 0, 2, 5⟩,
    ⟨(-7/48 : ℂ) * αPow3 * ζb1Pow4, 0, 4, 0, 0, 0, 1, 5⟩,
    ⟨(1/8 : ℂ) * α ^ 4 * ζb1Pow4, 0, 4, 0, 0, 0, 0, 5⟩,
    ⟨(25/96 : ℂ) * αPow2 * ζb1Pow3 * ζ2, 0, 3, 1, 0, 2, 0, 5⟩,
    ⟨(-41/48 : ℂ) * αPow2 * ζb1Pow3 * ζ2, 0, 3, 1, 0, 1, 1, 5⟩,
    ⟨((1/3 : ℂ) * α + (1/4 : ℂ) * αPow3) * ζb1Pow3 * ζ2, 0, 3, 1, 0, 1, 0, 5⟩,
    ⟨(7/32 : ℂ) * αPow2 * ζb1Pow3 * ζ2, 0, 3, 1, 0, 0, 2, 5⟩,
    ⟨((1/24 : ℂ) * α + (-3/8 : ℂ) * αPow3) * ζb1Pow3 * ζ2, 0, 3, 1, 0, 0, 1, 5⟩,
    ⟨(1/8 : ℂ) * αPow2 * ζb1Pow3 * ζ2, 0, 3, 1, 0, 0, 0, 5⟩,
    ⟨(-25/32 : ℂ) * αPow2 * ζb1Pow3 * ζb2, 0, 3, 0, 1, 2, 0, 5⟩,
    ⟨(47/48 : ℂ) * αPow2 * ζb1Pow3 * ζb2, 0, 3, 0, 1, 1, 1, 5⟩,
    ⟨((1/3 : ℂ) * α + (-3/4 : ℂ) * αPow3) * ζb1Pow3 * ζb2, 0, 3, 0, 1, 1, 0, 5⟩,
    ⟨(-7/96 : ℂ) * αPow2 * ζb1Pow3 * ζb2, 0, 3, 0, 1, 0, 2, 5⟩,
    ⟨((1/24 : ℂ) * α + (1/8 : ℂ) * αPow3) * ζb1Pow3 * ζb2, 0, 3, 0, 1, 0, 1, 5⟩,
    ⟨(1/8 : ℂ) * αPow2 * ζb1Pow3 * ζb2, 0, 3, 0, 1, 0, 0, 5⟩,
    ⟨(-11/16 : ℂ) * αPow2 * ζb1Pow2 * ζ2 * ζb2, 0, 2, 1, 1, 2, 0, 5⟩,
    ⟨(2 : ℂ) * αPow2 * ζb1Pow2 * ζ2 * ζb2, 0, 2, 1, 1, 1, 1, 5⟩,
    ⟨((-3/8 : ℂ) * α + (-1/4 : ℂ) * αPow3) * ζb1Pow2 * ζ2 * ζb2, 0, 2, 1, 1, 1, 0, 5⟩,
    ⟨(-21/16 : ℂ) * αPow2 * ζb1Pow2 * ζ2 * ζb2, 0, 2, 1, 1, 0, 2, 5⟩,
    ⟨((-1/8 : ℂ) * α + (3/4 : ℂ) * αPow3) * ζb1Pow2 * ζ2 * ζb2, 0, 2, 1, 1, 0, 1, 5⟩,
    ⟨(7/8 : ℂ) * αPow2 * ζb1Pow2 * ζb2Pow2, 0, 2, 0, 2, 2, 0, 5⟩,
    ⟨(-3/4 : ℂ) * αPow2 * ζb1Pow2 * ζb2Pow2, 0, 2, 0, 2, 1, 1, 5⟩,
    ⟨((-9/16 : ℂ) * α + (1/16 : ℂ) * αPow3) * ζb1Pow2 * ζb2Pow2, 0, 2, 0, 2, 1, 0, 5⟩,
    ⟨(7/8 : ℂ) * αPow2 * ζb1Pow2 * ζb2Pow2, 0, 2, 0, 2, 0, 2, 5⟩,
    ⟨((1/16 : ℂ) * α + (-9/16 : ℂ) * αPow3) * ζb1Pow2 * ζb2Pow2, 0, 2, 0, 2, 0, 1, 5⟩,
    ⟨(25/96 : ℂ) * αPow2 * ζb1 * ζ2 ^ 3, 0, 1, 3, 0, 2, 0, 5⟩,
    ⟨(-41/48 : ℂ) * αPow2 * ζb1 * ζ2 ^ 3, 0, 1, 3, 0, 1, 1, 5⟩]

/-- Block 3 of the nonzero-charge Fourier monomials in the `q413` pair-jet contribution. -/
def p11cPJLCQ413Block3 (α _ζ1 ζb1 ζ2 ζb2 : ℂ) : List PJTerm :=
  let αPow3 : ℂ := α ^ 3
  let ζ2Pow3 : ℂ := ζ2 ^ 3
  let αPow2 : ℂ := α ^ 2
  let ζb2Pow2 : ℂ := ζb2 ^ 2
  let ζb2Pow3 : ℂ := ζb2 ^ 3
  let ζ2Pow4 : ℂ := ζ2 ^ 4
  let ζb2Pow4 : ℂ := ζb2 ^ 4
  [
    ⟨((1/4 : ℂ) * α + (1/3 : ℂ) * αPow3) * ζb1 * ζ2Pow3, 0, 1, 3, 0, 1, 0, 5⟩,
    ⟨(7/32 : ℂ) * αPow2 * ζb1 * ζ2Pow3, 0, 1, 3, 0, 0, 2, 5⟩,
    ⟨((-3/8 : ℂ) * α + (1/24 : ℂ) * αPow3) * ζb1 * ζ2Pow3, 0, 1, 3, 0, 0, 1, 5⟩,
    ⟨(1/8 : ℂ) * αPow2 * ζb1 * ζ2Pow3, 0, 1, 3, 0, 0, 0, 5⟩,
    ⟨(13/32 : ℂ) * αPow2 * ζb1 * ζ2 * ζb2Pow2, 0, 1, 1, 2, 2, 0, 5⟩,
    ⟨(-29/16 : ℂ) * αPow2 * ζb1 * ζ2 * ζb2Pow2, 0, 1, 1, 2, 1, 1, 5⟩,
    ⟨(-1/4 : ℂ) * α * ζb1 * ζ2 * ζb2Pow2, 0, 1, 1, 2, 1, 0, 5⟩,
    ⟨(57/32 : ℂ) * αPow2 * ζb1 * ζ2 * ζb2Pow2, 0, 1, 1, 2, 0, 2, 5⟩,
    ⟨((3/8 : ℂ) * α + (-3/8 : ℂ) * αPow3) * ζb1 * ζ2 * ζb2Pow2, 0, 1, 1, 2, 0, 1, 5⟩,
    ⟨(-1/8 : ℂ) * αPow2 * ζb1 * ζ2 * ζb2Pow2, 0, 1, 1, 2, 0, 0, 5⟩,
    ⟨(-7/96 : ℂ) * αPow2 * ζb1 * ζb2Pow3, 0, 1, 0, 3, 2, 0, 5⟩,
    ⟨(47/48 : ℂ) * αPow2 * ζb1 * ζb2Pow3, 0, 1, 0, 3, 1, 1, 5⟩,
    ⟨((1/8 : ℂ) * α + (1/24 : ℂ) * αPow3) * ζb1 * ζb2Pow3, 0, 1, 0, 3, 1, 0, 5⟩,
    ⟨(-25/32 : ℂ) * αPow2 * ζb1 * ζb2Pow3, 0, 1, 0, 3, 0, 2, 5⟩,
    ⟨((-3/4 : ℂ) * α + (1/3 : ℂ) * αPow3) * ζb1 * ζb2Pow3, 0, 1, 0, 3, 0, 1, 5⟩,
    ⟨(1/8 : ℂ) * αPow2 * ζb1 * ζb2Pow3, 0, 1, 0, 3, 0, 0, 5⟩,
    ⟨(1/6 : ℂ) * αPow2 * ζ2Pow4, 0, 0, 4, 0, 2, 0, 5⟩,
    ⟨(-23/48 : ℂ) * αPow2 * ζ2Pow4, 0, 0, 4, 0, 1, 1, 5⟩,
    ⟨(19/48 : ℂ) * α * ζ2Pow4, 0, 0, 4, 0, 1, 0, 5⟩,
    ⟨(-1/16 : ℂ) * αPow2 * ζ2Pow4, 0, 0, 4, 0, 0, 2, 5⟩,
    ⟨(-7/48 : ℂ) * α * ζ2Pow4, 0, 0, 4, 0, 0, 1, 5⟩,
    ⟨(1/8 : ℂ) * ζ2Pow4, 0, 0, 4, 0, 0, 0, 5⟩,
    ⟨(-11/16 : ℂ) * αPow2 * ζ2Pow3 * ζb2, 0, 0, 3, 1, 2, 0, 5⟩,
    ⟨(2/3 : ℂ) * αPow2 * ζ2Pow3 * ζb2, 0, 0, 3, 1, 1, 1, 5⟩,
    ⟨(-7/24 : ℂ) * α * ζ2Pow3 * ζb2, 0, 0, 3, 1, 1, 0, 5⟩,
    ⟨(1/48 : ℂ) * αPow2 * ζ2Pow3 * ζb2, 0, 0, 3, 1, 0, 2, 5⟩,
    ⟨(7/24 : ℂ) * α * ζ2Pow3 * ζb2, 0, 0, 3, 1, 0, 1, 5⟩,
    ⟨(1/48 : ℂ) * αPow2 * ζ2 * ζb2Pow3, 0, 0, 1, 3, 2, 0, 5⟩,
    ⟨(2/3 : ℂ) * αPow2 * ζ2 * ζb2Pow3, 0, 0, 1, 3, 1, 1, 5⟩,
    ⟨(7/24 : ℂ) * α * ζ2 * ζb2Pow3, 0, 0, 1, 3, 1, 0, 5⟩,
    ⟨(-11/16 : ℂ) * αPow2 * ζ2 * ζb2Pow3, 0, 0, 1, 3, 0, 2, 5⟩,
    ⟨(-7/24 : ℂ) * α * ζ2 * ζb2Pow3, 0, 0, 1, 3, 0, 1, 5⟩,
    ⟨(-1/16 : ℂ) * αPow2 * ζb2Pow4, 0, 0, 0, 4, 2, 0, 5⟩,
    ⟨(-23/48 : ℂ) * αPow2 * ζb2Pow4, 0, 0, 0, 4, 1, 1, 5⟩,
    ⟨(-7/48 : ℂ) * α * ζb2Pow4, 0, 0, 0, 4, 1, 0, 5⟩,
    ⟨(1/6 : ℂ) * αPow2 * ζb2Pow4, 0, 0, 0, 4, 0, 2, 5⟩]

/-- Block 4 of the nonzero-charge Fourier monomials in the `q413` pair-jet contribution. -/
def p11cPJLCQ413Block4 (α _ζ1 _ζb1 _ζ2 ζb2 : ℂ) : List PJTerm := [
    ⟨(19/48 : ℂ) * α * ζb2 ^ 4, 0, 0, 0, 4, 0, 1, 5⟩,
    ⟨(1/8 : ℂ) * ζb2 ^ 4, 0, 0, 0, 4, 0, 0, 5⟩]

/-- The nonzero-charge Fourier monomials in the `q413` pair-jet contribution. -/
def p11cPJLCQ413 (α ζ1 ζb1 ζ2 ζb2 : ℂ) : List PJTerm :=
  p11cPJLCQ413Block0 α ζ1 ζb1 ζ2 ζb2 ++
    p11cPJLCQ413Block1 α ζ1 ζb1 ζ2 ζb2 ++
    p11cPJLCQ413Block2 α ζ1 ζb1 ζ2 ζb2 ++
    p11cPJLCQ413Block3 α ζ1 ζb1 ζ2 ζb2 ++
    p11cPJLCQ413Block4 α ζ1 ζb1 ζ2 ζb2

/-- Coefficient after angle averaging for quartic monomial 0 in the `q413` pair-jet contribution. -/
def p11cPJCQ413Block0 (a : ℝ) : ℝ :=
  ((-1/4 : ℝ) + (-3/8 : ℝ) * a ^ 2) * p11cLaplace (5/2 : ℝ) 0 a +
        ((-1/2 : ℝ) * a) * p11cLaplace (5/2 : ℝ) 1 a +
        ((9/8 : ℝ) * a ^ 2) * p11cLaplace (5/2 : ℝ) 2 a

/-- Coefficient after angle averaging for quartic monomial 1 in the `q413` pair-jet contribution. -/
def p11cPJCQ413Block1 (a : ℝ) : ℝ :=
  ((3/4 : ℝ) * a) * p11cLaplace (5/2 : ℝ) 0 a +
        ((11/32 : ℝ) * a ^ 2) * p11cLaplace (5/2 : ℝ) 1 a +
        ((-1/8 : ℝ) * a + (-3/8 : ℝ) * a ^ 3) * p11cLaplace (5/2 : ℝ) 2 a +
        ((-19/32 : ℝ) * a ^ 2) * p11cLaplace (5/2 : ℝ) 3 a

/-- Coefficient after angle averaging for quartic monomial 2 in the `q413` pair-jet contribution. -/
def p11cPJCQ413Block2 (a : ℝ) : ℝ :=
  ((9/16 : ℝ) * a ^ 2) * p11cLaplace (5/2 : ℝ) 0 a +
        ((-3/16 : ℝ) * a + (-3/16 : ℝ) * a ^ 3) * p11cLaplace (5/2 : ℝ) 1 a +
        ((-3/4 : ℝ) * a ^ 2) * p11cLaplace (5/2 : ℝ) 2 a +
        ((3/16 : ℝ) * a + (3/16 : ℝ) * a ^ 3) * p11cLaplace (5/2 : ℝ) 3 a +
        ((3/16 : ℝ) * a ^ 2) * p11cLaplace (5/2 : ℝ) 4 a

/-- Coefficient after angle averaging for quartic monomial 3 in the `q413` pair-jet contribution. -/
def p11cPJCQ413Block3 (a : ℝ) : ℝ :=
  ((3/4 : ℝ) * a) * p11cLaplace (5/2 : ℝ) 0 a +
        ((11/32 : ℝ) * a ^ 2) * p11cLaplace (5/2 : ℝ) 1 a +
        ((-1/8 : ℝ) * a + (-3/8 : ℝ) * a ^ 3) * p11cLaplace (5/2 : ℝ) 2 a +
        ((-19/32 : ℝ) * a ^ 2) * p11cLaplace (5/2 : ℝ) 3 a

/-- Coefficient after angle averaging for quartic monomial 4 in the `q413` pair-jet contribution. -/
def p11cPJCQ413Block4 (a : ℝ) : ℝ :=
  ((-5 : ℝ) * a ^ 2) * p11cLaplace (5/2 : ℝ) 0 a +
        ((1 : ℝ) * a + (1 : ℝ) * a ^ 3) * p11cLaplace (5/2 : ℝ) 1 a +
        ((3 : ℝ) * a ^ 2) * p11cLaplace (5/2 : ℝ) 2 a

/-- Coefficient after angle averaging for quartic monomial 5 in the `q413` pair-jet contribution. -/
def p11cPJCQ413Block5 (a : ℝ) : ℝ :=
  ((3/4 : ℝ) * a ^ 3) * p11cLaplace (5/2 : ℝ) 0 a +
        ((11/32 : ℝ) * a ^ 2) * p11cLaplace (5/2 : ℝ) 1 a +
        ((-3/8 : ℝ) * a + (-1/8 : ℝ) * a ^ 3) * p11cLaplace (5/2 : ℝ) 2 a +
        ((-19/32 : ℝ) * a ^ 2) * p11cLaplace (5/2 : ℝ) 3 a

/-- Coefficient after angle averaging for quartic monomial 6 in the `q413` pair-jet contribution. -/
def p11cPJCQ413Block6 (a : ℝ) : ℝ :=
  ((9/16 : ℝ) * a ^ 2) * p11cLaplace (5/2 : ℝ) 0 a +
        ((-3/16 : ℝ) * a + (-3/16 : ℝ) * a ^ 3) * p11cLaplace (5/2 : ℝ) 1 a +
        ((-3/4 : ℝ) * a ^ 2) * p11cLaplace (5/2 : ℝ) 2 a +
        ((3/16 : ℝ) * a + (3/16 : ℝ) * a ^ 3) * p11cLaplace (5/2 : ℝ) 3 a +
        ((3/16 : ℝ) * a ^ 2) * p11cLaplace (5/2 : ℝ) 4 a

/-- Coefficient after angle averaging for quartic monomial 7 in the `q413` pair-jet contribution. -/
def p11cPJCQ413Block7 (a : ℝ) : ℝ :=
  ((3/4 : ℝ) * a ^ 3) * p11cLaplace (5/2 : ℝ) 0 a +
        ((11/32 : ℝ) * a ^ 2) * p11cLaplace (5/2 : ℝ) 1 a +
        ((-3/8 : ℝ) * a + (-1/8 : ℝ) * a ^ 3) * p11cLaplace (5/2 : ℝ) 2 a +
        ((-19/32 : ℝ) * a ^ 2) * p11cLaplace (5/2 : ℝ) 3 a

/-- Coefficient after angle averaging for quartic monomial 8 in the `q413` pair-jet contribution. -/
def p11cPJCQ413Block8 (a : ℝ) : ℝ :=
  ((-3/8 : ℝ) * a ^ 2 + (-1/4 : ℝ) * a ^ 4) * p11cLaplace (5/2 : ℝ) 0 a +
        ((-1/2 : ℝ) * a ^ 3) * p11cLaplace (5/2 : ℝ) 1 a +
        ((9/8 : ℝ) * a ^ 2) * p11cLaplace (5/2 : ℝ) 2 a

theorem p11cPJLN_q413_0_ok (α ζ1 ζb1 ζ2 ζb2 : ℂ) : ∀ t ∈ p11cPJLNQ413Block0 α ζ1 ζb1 ζ2 ζb2,
  t.charge
    = 0 := by
  unfold p11cPJLNQ413Block0
  simp [PJTerm.charge]

theorem p11cPJLN_q413_1_ok (α ζ1 ζb1 ζ2 ζb2 : ℂ) : ∀ t ∈ p11cPJLNQ413Block1 α ζ1 ζb1 ζ2 ζb2,
  t.charge
    = 0 := by
  unfold p11cPJLNQ413Block1
  simp [PJTerm.charge]

theorem p11cPJLC_q413_0_ok (α ζ1 ζb1 ζ2 ζb2 : ℂ) : ∀ t ∈ p11cPJLCQ413Block0 α ζ1 ζb1 ζ2 ζb2,
  t.charge
    ≠ 0 := by
  unfold p11cPJLCQ413Block0
  simp [PJTerm.charge]

theorem p11cPJLC_q413_1_ok (α ζ1 ζb1 ζ2 ζb2 : ℂ) : ∀ t ∈ p11cPJLCQ413Block1 α ζ1 ζb1 ζ2 ζb2,
  t.charge
    ≠ 0 := by
  unfold p11cPJLCQ413Block1
  simp [PJTerm.charge]

theorem p11cPJLC_q413_2_ok (α ζ1 ζb1 ζ2 ζb2 : ℂ) : ∀ t ∈ p11cPJLCQ413Block2 α ζ1 ζb1 ζ2 ζb2,
  t.charge
    ≠ 0 := by
  unfold p11cPJLCQ413Block2
  simp [PJTerm.charge]

theorem p11cPJLC_q413_3_ok (α ζ1 ζb1 ζ2 ζb2 : ℂ) : ∀ t ∈ p11cPJLCQ413Block3 α ζ1 ζb1 ζ2 ζb2,
  t.charge
    ≠ 0 := by
  unfold p11cPJLCQ413Block3
  simp [PJTerm.charge]

theorem p11cPJLC_q413_4_ok (α ζ1 ζb1 ζ2 ζb2 : ℂ) : ∀ t ∈ p11cPJLCQ413Block4 α ζ1 ζb1 ζ2 ζb2,
  t.charge
    ≠ 0 := by
  unfold p11cPJLCQ413Block4
  simp [PJTerm.charge]

theorem p11cPJ_q413_neutral (α ζ1 ζb1 ζ2 ζb2 : ℂ) : ∀ t ∈ p11cPJLNQ413 α ζ1 ζb1 ζ2 ζb2, t.charge =
    0 := by
  unfold p11cPJLNQ413
  simp only [List.forall_mem_append]
  exact ⟨p11cPJLN_q413_0_ok _ _ _ _ _, p11cPJLN_q413_1_ok _ _ _ _ _⟩

theorem p11cPJ_q413_charged (α ζ1 ζb1 ζ2 ζb2 : ℂ) : ∀ t ∈ p11cPJLCQ413 α ζ1 ζb1 ζ2 ζb2, t.charge ≠
    0 := by
  unfold p11cPJLCQ413
  simp only [List.forall_mem_append]
  exact ⟨⟨⟨⟨p11cPJLC_q413_0_ok _ _ _ _ _, p11cPJLC_q413_1_ok _ _ _ _ _⟩, p11cPJLC_q413_2_ok _ _ _ _
      _⟩, p11cPJLC_q413_3_ok _ _ _ _ _⟩, p11cPJLC_q413_4_ok _ _ _ _ _⟩

theorem p11cPJ_q413_eq (α ζ1 ζb1 ζ2 ζb2 Em0 Ep0 Em1 Ep1 S : ℂ) :
    p11cPJq413 α (ζ1 * Em0) (ζb1 * Ep0) (ζ2 * Em1) (ζb2 * Ep1) (Ep0 * Em1) (Em0 * Ep1) S =
      p11cPJsum (p11cPJLNQ413 α ζ1 ζb1 ζ2 ζb2) Em0 Ep0 Em1 Ep1 S +
        p11cPJsum (p11cPJLCQ413 α ζ1 ζb1 ζ2 ζb2) Em0 Ep0 Em1 Ep1 S := by
  simp only [p11cPJq413, p11cPJLNQ413, p11cPJLCQ413, p11cPJLNQ413Block0, p11cPJLNQ413Block1,
      p11cPJLCQ413Block0, p11cPJLCQ413Block1, p11cPJLCQ413Block2, p11cPJLCQ413Block3,
        p11cPJLCQ413Block4, p11cPJN,
      p11cPJv, p11cPJj1, p11cPJj2, p11cPJj3, p11cPJj4, Jet5.add, Jet5.mul, Jet5.smul, Jet5.neg,
      p11cPJsum, p11cPJKa, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  ring

theorem p11cPJ_q413_avg {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (ζ1 ζb1 ζ2 ζb2 : ℂ) :
    ∫ l in Set.pi univ (fun _ : Fin 2 => Icc (0 : ℝ) (2 * π)),
        p11cPJq413 (a : ℂ) (ζ1 * p11cPJE (-1) (l 0)) (ζb1 * p11cPJE 1 (l 0))
          (ζ2 * p11cPJE (-1) (l 1)) (ζb2 * p11cPJE 1 (l 1))
          (p11cPJE 1 (l 0) * p11cPJE (-1) (l 1)) (p11cPJE (-1) (l 0) * p11cPJE 1 (l 1))
          ((p11cPJS a (l 0 - l 1) : ℝ) : ℂ) =
      ((2 * π : ℝ) : ℂ) * ((2 * π : ℝ) : ℂ) * (
      ζ2 ^ 2 * ζb2 ^ 2 * ((p11cPJCQ413Block0 a : ℝ) : ℂ) +
      ζb1 * ζ2 ^ 2 * ζb2 * ((p11cPJCQ413Block1 a : ℝ) : ℂ) +
      ζb1 ^ 2 * ζ2 ^ 2 * ((p11cPJCQ413Block2 a : ℝ) : ℂ) +
      ζ1 * ζ2 * ζb2 ^ 2 * ((p11cPJCQ413Block3 a : ℝ) : ℂ) +
      ζ1 * ζb1 * ζ2 * ζb2 * ((p11cPJCQ413Block4 a : ℝ) : ℂ) +
      ζ1 * ζb1 ^ 2 * ζ2 * ((p11cPJCQ413Block5 a : ℝ) : ℂ) +
      ζ1 ^ 2 * ζb2 ^ 2 * ((p11cPJCQ413Block6 a : ℝ) : ℂ) +
      ζ1 ^ 2 * ζb1 * ζb2 * ((p11cPJCQ413Block7 a : ℝ) : ℂ) +
      ζ1 ^ 2 * ζb1 ^ 2 * ((p11cPJCQ413Block8 a : ℝ) : ℂ)) := by
  have h : ∀ l : Fin 2 → ℝ,
      p11cPJq413 (a : ℂ) (ζ1 * p11cPJE (-1) (l 0)) (ζb1 * p11cPJE 1 (l 0))
          (ζ2 * p11cPJE (-1) (l 1)) (ζb2 * p11cPJE 1 (l 1))
          (p11cPJE 1 (l 0) * p11cPJE (-1) (l 1)) (p11cPJE (-1) (l 0) * p11cPJE 1 (l 1))
          ((p11cPJS a (l 0 - l 1) : ℝ) : ℂ) =
        p11cPJat a (p11cPJLNQ413 (a : ℂ) ζ1 ζb1 ζ2 ζb2) l +
          p11cPJat a (p11cPJLCQ413 (a : ℂ) ζ1 ζb1 ζ2 ζb2) l := fun l =>
    p11cPJ_q413_eq _ _ _ _ _ _ _ _ _ _
  simp_rw [h]
  rw [integral_add (p11cPJat_integrableOn ha _) (p11cPJat_integrableOn ha _),
    p11cPJ_sum_integral_charged ha _ (p11cPJ_q413_charged _ _ _ _ _),
    p11cPJ_sum_integral_neutral ha _ (p11cPJ_q413_neutral _ _ _ _ _), add_zero]
  simp only [p11cPJLNQ413, p11cPJLNQ413Block0, p11cPJLNQ413Block1, p11cPJCQ413Block0,
    p11cPJCQ413Block1,
      p11cPJCQ413Block2, p11cPJCQ413Block3, p11cPJCQ413Block4, p11cPJCQ413Block5, p11cPJCQ413Block6,
      p11cPJCQ413Block7, p11cPJCQ413Block8, List.map_append, List.sum_append, List.map_cons,
        List.map_nil,
    List.sum_cons, List.sum_nil, PJTerm.fourierIdx]
  norm_num [p11cPJ_laplace_neg]
  ring

theorem p11cPJ_q413_integrable {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (ζ1 ζb1 ζ2 ζb2 : ℂ) :
    IntegrableOn (fun l : Fin 2 → ℝ =>
        p11cPJq413 (a : ℂ) (ζ1 * p11cPJE (-1) (l 0)) (ζb1 * p11cPJE 1 (l 0))
          (ζ2 * p11cPJE (-1) (l 1)) (ζb2 * p11cPJE 1 (l 1))
          (p11cPJE 1 (l 0) * p11cPJE (-1) (l 1)) (p11cPJE (-1) (l 0) * p11cPJE 1 (l 1))
          ((p11cPJS a (l 0 - l 1) : ℝ) : ℂ))
      (Set.pi univ (fun _ : Fin 2 => Icc (0 : ℝ) (2 * π))) volume := by
  have h : ∀ l : Fin 2 → ℝ,
      p11cPJq413 (a : ℂ) (ζ1 * p11cPJE (-1) (l 0)) (ζb1 * p11cPJE 1 (l 0))
          (ζ2 * p11cPJE (-1) (l 1)) (ζb2 * p11cPJE 1 (l 1))
          (p11cPJE 1 (l 0) * p11cPJE (-1) (l 1)) (p11cPJE (-1) (l 0) * p11cPJE 1 (l 1))
          ((p11cPJS a (l 0 - l 1) : ℝ) : ℂ) =
        p11cPJat a (p11cPJLNQ413 (a : ℂ) ζ1 ζb1 ζ2 ζb2) l +
          p11cPJat a (p11cPJLCQ413 (a : ℂ) ζ1 ζb1 ζ2 ζb2) l := fun l =>
    p11cPJ_q413_eq _ _ _ _ _ _ _ _ _ _
  simp_rw [h]
  exact (p11cPJat_integrableOn ha _).add (p11cPJat_integrableOn ha _)

/-- Block 0 of the charge-zero Fourier monomials in the `q422` pair-jet contribution. -/
def p11cPJLNQ422Block0 (α ζ1 ζb1 ζ2 ζb2 : ℂ) : List PJTerm :=
  let αPow2 : ℂ := α ^ 2
  let ζ1Pow2 : ℂ := ζ1 ^ 2
  let ζb1Pow2 : ℂ := ζb1 ^ 2
  let αPow3 : ℂ := α ^ 3
  let ζb2Pow2 : ℂ := ζb2 ^ 2
  [
    ⟨(11/32 : ℂ) * αPow2 * ζ1Pow2 * ζb1Pow2, 2, 2, 0, 0, 2, 0, 5⟩,
    ⟨(13/16 : ℂ) * αPow2 * ζ1Pow2 * ζb1Pow2, 2, 2, 0, 0, 1, 1, 5⟩,
    ⟨(7/4 : ℂ) * αPow3 * ζ1Pow2 * ζb1Pow2, 2, 2, 0, 0, 1, 0, 5⟩,
    ⟨(11/32 : ℂ) * αPow2 * ζ1Pow2 * ζb1Pow2, 2, 2, 0, 0, 0, 2, 5⟩,
    ⟨(7/4 : ℂ) * αPow3 * ζ1Pow2 * ζb1Pow2, 2, 2, 0, 0, 0, 1, 5⟩,
    ⟨(19/8 : ℂ) * α ^ 4 * ζ1Pow2 * ζb1Pow2, 2, 2, 0, 0, 0, 0, 5⟩,
    ⟨(-39/16 : ℂ) * αPow2 * ζ1Pow2 * ζb1 * ζb2, 2, 1, 0, 1, 2, 0, 5⟩,
    ⟨(-13/4 : ℂ) * αPow2 * ζ1Pow2 * ζb1 * ζb2, 2, 1, 0, 1, 1, 1, 5⟩,
    ⟨(-57/8 : ℂ) * αPow3 * ζ1Pow2 * ζb1 * ζb2, 2, 1, 0, 1, 1, 0, 5⟩,
    ⟨(-13/16 : ℂ) * αPow2 * ζ1Pow2 * ζb1 * ζb2, 2, 1, 0, 1, 0, 2, 5⟩,
    ⟨(-9/8 : ℂ) * αPow3 * ζ1Pow2 * ζb1 * ζb2, 2, 1, 0, 1, 0, 1, 5⟩,
    ⟨(163/32 : ℂ) * αPow2 * ζ1Pow2 * ζb2Pow2, 2, 0, 0, 2, 2, 0, 5⟩,
    ⟨(21/16 : ℂ) * αPow2 * ζ1Pow2 * ζb2Pow2, 2, 0, 0, 2, 1, 1, 5⟩,
    ⟨((1/16 : ℂ) * α + (1/16 : ℂ) * αPow3) * ζ1Pow2 * ζb2Pow2, 2, 0, 0, 2, 1, 0, 5⟩,
    ⟨(11/32 : ℂ) * αPow2 * ζ1Pow2 * ζb2Pow2, 2, 0, 0, 2, 0, 2, 5⟩,
    ⟨((3/16 : ℂ) * α + (3/16 : ℂ) * αPow3) * ζ1Pow2 * ζb2Pow2, 2, 0, 0, 2, 0, 1, 5⟩,
    ⟨(1/8 : ℂ) * αPow2 * ζ1Pow2 * ζb2Pow2, 2, 0, 0, 2, 0, 0, 5⟩,
    ⟨(-13/16 : ℂ) * αPow2 * ζ1 * ζb1Pow2 * ζ2, 1, 2, 1, 0, 2, 0, 5⟩,
    ⟨(-13/4 : ℂ) * αPow2 * ζ1 * ζb1Pow2 * ζ2, 1, 2, 1, 0, 1, 1, 5⟩,
    ⟨(-9/8 : ℂ) * αPow3 * ζ1 * ζb1Pow2 * ζ2, 1, 2, 1, 0, 1, 0, 5⟩,
    ⟨(-39/16 : ℂ) * αPow2 * ζ1 * ζb1Pow2 * ζ2, 1, 2, 1, 0, 0, 2, 5⟩,
    ⟨(-57/8 : ℂ) * αPow3 * ζ1 * ζb1Pow2 * ζ2, 1, 2, 1, 0, 0, 1, 5⟩,
    ⟨(11/4 : ℂ) * αPow2 * ζ1 * ζb1 * ζ2 * ζb2, 1, 1, 1, 1, 2, 0, 5⟩,
    ⟨(27/2 : ℂ) * αPow2 * ζ1 * ζb1 * ζ2 * ζb2, 1, 1, 1, 1, 1, 1, 5⟩,
    ⟨((3/2 : ℂ) * α + (3/2 : ℂ) * αPow3) * ζ1 * ζb1 * ζ2 * ζb2, 1, 1, 1, 1, 1, 0, 5⟩,
    ⟨(11/4 : ℂ) * αPow2 * ζ1 * ζb1 * ζ2 * ζb2, 1, 1, 1, 1, 0, 2, 5⟩,
    ⟨((3/2 : ℂ) * α + (3/2 : ℂ) * αPow3) * ζ1 * ζb1 * ζ2 * ζb2, 1, 1, 1, 1, 0, 1, 5⟩,
    ⟨(9/2 : ℂ) * αPow2 * ζ1 * ζb1 * ζ2 * ζb2, 1, 1, 1, 1, 0, 0, 5⟩,
    ⟨(-39/16 : ℂ) * αPow2 * ζ1 * ζ2 * ζb2Pow2, 1, 0, 1, 2, 2, 0, 5⟩,
    ⟨(-13/4 : ℂ) * αPow2 * ζ1 * ζ2 * ζb2Pow2, 1, 0, 1, 2, 1, 1, 5⟩,
    ⟨(-57/8 : ℂ) * α * ζ1 * ζ2 * ζb2Pow2, 1, 0, 1, 2, 1, 0, 5⟩,
    ⟨(-13/16 : ℂ) * αPow2 * ζ1 * ζ2 * ζb2Pow2, 1, 0, 1, 2, 0, 2, 5⟩,
    ⟨(-9/8 : ℂ) * α * ζ1 * ζ2 * ζb2Pow2, 1, 0, 1, 2, 0, 1, 5⟩,
    ⟨(11/32 : ℂ) * αPow2 * ζb1Pow2 * ζ2 ^ 2, 0, 2, 2, 0, 2, 0, 5⟩,
    ⟨(21/16 : ℂ) * αPow2 * ζb1Pow2 * ζ2 ^ 2, 0, 2, 2, 0, 1, 1, 5⟩,
    ⟨((3/16 : ℂ) * α + (3/16 : ℂ) * αPow3) * ζb1Pow2 * ζ2 ^ 2, 0, 2, 2, 0, 1, 0, 5⟩]

/-- Block 1 of the charge-zero Fourier monomials in the `q422` pair-jet contribution. -/
def p11cPJLNQ422Block1 (α _ζ1 ζb1 ζ2 ζb2 : ℂ) : List PJTerm :=
  let αPow2 : ℂ := α ^ 2
  let ζ2Pow2 : ℂ := ζ2 ^ 2
  let ζb2Pow2 : ℂ := ζb2 ^ 2
  [
    ⟨(163/32 : ℂ) * αPow2 * ζb1 ^ 2 * ζ2Pow2, 0, 2, 2, 0, 0, 2, 5⟩,
    ⟨((1/16 : ℂ) * α + (1/16 : ℂ) * α ^ 3) * ζb1 ^ 2 * ζ2Pow2, 0, 2, 2, 0, 0, 1, 5⟩,
    ⟨(1/8 : ℂ) * αPow2 * ζb1 ^ 2 * ζ2Pow2, 0, 2, 2, 0, 0, 0, 5⟩,
    ⟨(-13/16 : ℂ) * αPow2 * ζb1 * ζ2Pow2 * ζb2, 0, 1, 2, 1, 2, 0, 5⟩,
    ⟨(-13/4 : ℂ) * αPow2 * ζb1 * ζ2Pow2 * ζb2, 0, 1, 2, 1, 1, 1, 5⟩,
    ⟨(-9/8 : ℂ) * α * ζb1 * ζ2Pow2 * ζb2, 0, 1, 2, 1, 1, 0, 5⟩,
    ⟨(-39/16 : ℂ) * αPow2 * ζb1 * ζ2Pow2 * ζb2, 0, 1, 2, 1, 0, 2, 5⟩,
    ⟨(-57/8 : ℂ) * α * ζb1 * ζ2Pow2 * ζb2, 0, 1, 2, 1, 0, 1, 5⟩,
    ⟨(11/32 : ℂ) * αPow2 * ζ2Pow2 * ζb2Pow2, 0, 0, 2, 2, 2, 0, 5⟩,
    ⟨(13/16 : ℂ) * αPow2 * ζ2Pow2 * ζb2Pow2, 0, 0, 2, 2, 1, 1, 5⟩,
    ⟨(7/4 : ℂ) * α * ζ2Pow2 * ζb2Pow2, 0, 0, 2, 2, 1, 0, 5⟩,
    ⟨(11/32 : ℂ) * αPow2 * ζ2Pow2 * ζb2Pow2, 0, 0, 2, 2, 0, 2, 5⟩,
    ⟨(7/4 : ℂ) * α * ζ2Pow2 * ζb2Pow2, 0, 0, 2, 2, 0, 1, 5⟩,
    ⟨(19/8 : ℂ) * ζ2Pow2 * ζb2Pow2, 0, 0, 2, 2, 0, 0, 5⟩]

/-- The charge-zero Fourier monomials in the `q422` pair-jet contribution. -/
def p11cPJLNQ422 (α ζ1 ζb1 ζ2 ζb2 : ℂ) : List PJTerm :=
  p11cPJLNQ422Block0 α ζ1 ζb1 ζ2 ζb2 ++
    p11cPJLNQ422Block1 α ζ1 ζb1 ζ2 ζb2

/-- Block 0 of the nonzero-charge Fourier monomials in the `q422` pair-jet contribution. -/
def p11cPJLCQ422Block0 (α ζ1 ζb1 ζ2 ζb2 : ℂ) : List PJTerm :=
  let αPow2 : ℂ := α ^ 2
  let ζ1Pow4 : ℂ := ζ1 ^ 4
  let αPow3 : ℂ := α ^ 3
  let ζ1Pow3 : ℂ := ζ1 ^ 3
  let ζ1Pow2 : ℂ := ζ1 ^ 2
  let ζ2Pow2 : ℂ := ζ2 ^ 2
  [
    ⟨(1/64 : ℂ) * αPow2 * ζ1Pow4, 4, 0, 0, 0, 2, 0, 5⟩,
    ⟨(3/32 : ℂ) * αPow2 * ζ1Pow4, 4, 0, 0, 0, 1, 1, 5⟩,
    ⟨(1/16 : ℂ) * αPow3 * ζ1Pow4, 4, 0, 0, 0, 1, 0, 5⟩,
    ⟨(9/64 : ℂ) * αPow2 * ζ1Pow4, 4, 0, 0, 0, 0, 2, 5⟩,
    ⟨(3/16 : ℂ) * αPow3 * ζ1Pow4, 4, 0, 0, 0, 0, 1, 5⟩,
    ⟨(1/16 : ℂ) * α ^ 4 * ζ1Pow4, 4, 0, 0, 0, 0, 0, 5⟩,
    ⟨(-1/8 : ℂ) * αPow2 * ζ1Pow3 * ζb1, 3, 1, 0, 0, 2, 0, 5⟩,
    ⟨(-1/2 : ℂ) * αPow2 * ζ1Pow3 * ζb1, 3, 1, 0, 0, 1, 1, 5⟩,
    ⟨(-5/8 : ℂ) * αPow3 * ζ1Pow3 * ζb1, 3, 1, 0, 0, 1, 0, 5⟩,
    ⟨(-3/8 : ℂ) * αPow2 * ζ1Pow3 * ζb1, 3, 1, 0, 0, 0, 2, 5⟩,
    ⟨(-11/8 : ℂ) * αPow3 * ζ1Pow3 * ζb1, 3, 1, 0, 0, 0, 1, 5⟩,
    ⟨(-3/4 : ℂ) * α ^ 4 * ζ1Pow3 * ζb1, 3, 1, 0, 0, 0, 0, 5⟩,
    ⟨(-3/16 : ℂ) * αPow2 * ζ1Pow3 * ζ2, 3, 0, 1, 0, 2, 0, 5⟩,
    ⟨(-3/4 : ℂ) * αPow2 * ζ1Pow3 * ζ2, 3, 0, 1, 0, 1, 1, 5⟩,
    ⟨(-3/8 : ℂ) * αPow3 * ζ1Pow3 * ζ2, 3, 0, 1, 0, 1, 0, 5⟩,
    ⟨(-9/16 : ℂ) * αPow2 * ζ1Pow3 * ζ2, 3, 0, 1, 0, 0, 2, 5⟩,
    ⟨(-3/8 : ℂ) * αPow3 * ζ1Pow3 * ζ2, 3, 0, 1, 0, 0, 1, 5⟩,
    ⟨(9/16 : ℂ) * αPow2 * ζ1Pow3 * ζb2, 3, 0, 0, 1, 2, 0, 5⟩,
    ⟨(7/4 : ℂ) * αPow2 * ζ1Pow3 * ζb2, 3, 0, 0, 1, 1, 1, 5⟩,
    ⟨(9/8 : ℂ) * αPow3 * ζ1Pow3 * ζb2, 3, 0, 0, 1, 1, 0, 5⟩,
    ⟨(3/16 : ℂ) * αPow2 * ζ1Pow3 * ζb2, 3, 0, 0, 1, 0, 2, 5⟩,
    ⟨(1/8 : ℂ) * αPow3 * ζ1Pow3 * ζb2, 3, 0, 0, 1, 0, 1, 5⟩,
    ⟨(13/16 : ℂ) * αPow2 * ζ1Pow2 * ζb1 * ζ2, 2, 1, 1, 0, 2, 0, 5⟩,
    ⟨(9/4 : ℂ) * αPow2 * ζ1Pow2 * ζb1 * ζ2, 2, 1, 1, 0, 1, 1, 5⟩,
    ⟨(19/8 : ℂ) * αPow3 * ζ1Pow2 * ζb1 * ζ2, 2, 1, 1, 0, 1, 0, 5⟩,
    ⟨(39/16 : ℂ) * αPow2 * ζ1Pow2 * ζb1 * ζ2, 2, 1, 1, 0, 0, 2, 5⟩,
    ⟨(27/8 : ℂ) * αPow3 * ζ1Pow2 * ζb1 * ζ2, 2, 1, 1, 0, 0, 1, 5⟩,
    ⟨(21/32 : ℂ) * αPow2 * ζ1Pow2 * ζ2Pow2, 2, 0, 2, 0, 2, 0, 5⟩,
    ⟨(23/16 : ℂ) * αPow2 * ζ1Pow2 * ζ2Pow2, 2, 0, 2, 0, 1, 1, 5⟩,
    ⟨((1/16 : ℂ) * α + (3/16 : ℂ) * αPow3) * ζ1Pow2 * ζ2Pow2, 2, 0, 2, 0, 1, 0, 5⟩,
    ⟨(21/32 : ℂ) * αPow2 * ζ1Pow2 * ζ2Pow2, 2, 0, 2, 0, 0, 2, 5⟩,
    ⟨((3/16 : ℂ) * α + (1/16 : ℂ) * αPow3) * ζ1Pow2 * ζ2Pow2, 2, 0, 2, 0, 0, 1, 5⟩,
    ⟨(1/8 : ℂ) * αPow2 * ζ1Pow2 * ζ2Pow2, 2, 0, 2, 0, 0, 0, 5⟩,
    ⟨(-7/2 : ℂ) * αPow2 * ζ1Pow2 * ζ2 * ζb2, 2, 0, 1, 1, 2, 0, 5⟩,
    ⟨(-17/4 : ℂ) * αPow2 * ζ1Pow2 * ζ2 * ζb2, 2, 0, 1, 1, 1, 1, 5⟩,
    ⟨((-3/8 : ℂ) * α + (-1/4 : ℂ) * αPow3) * ζ1Pow2 * ζ2 * ζb2, 2, 0, 1, 1, 1, 0, 5⟩]

/-- Block 1 of the nonzero-charge Fourier monomials in the `q422` pair-jet contribution. -/
def p11cPJLCQ422Block1 (α ζ1 ζb1 ζ2 ζb2 : ℂ) : List PJTerm :=
  let αPow2 : ℂ := α ^ 2
  let αPow3 : ℂ := α ^ 3
  let ζb1Pow3 : ℂ := ζb1 ^ 3
  let ζb1Pow2 : ℂ := ζb1 ^ 2
  let ζ2Pow2 : ℂ := ζ2 ^ 2
  let ζb2Pow2 : ℂ := ζb2 ^ 2
  let ζ2Pow3 : ℂ := ζ2 ^ 3
  [
    ⟨(-3/4 : ℂ) * αPow2 * ζ1 ^ 2 * ζ2 * ζb2, 2, 0, 1, 1, 0, 2, 5⟩,
    ⟨((-9/8 : ℂ) * α + (-1/4 : ℂ) * αPow3) * ζ1 ^ 2 * ζ2 * ζb2, 2, 0, 1, 1, 0, 1, 5⟩,
    ⟨(-3/4 : ℂ) * αPow2 * ζ1 ^ 2 * ζ2 * ζb2, 2, 0, 1, 1, 0, 0, 5⟩,
    ⟨(-3/8 : ℂ) * αPow2 * ζ1 * ζb1Pow3, 1, 3, 0, 0, 2, 0, 5⟩,
    ⟨(-1/2 : ℂ) * αPow2 * ζ1 * ζb1Pow3, 1, 3, 0, 0, 1, 1, 5⟩,
    ⟨(-11/8 : ℂ) * αPow3 * ζ1 * ζb1Pow3, 1, 3, 0, 0, 1, 0, 5⟩,
    ⟨(-1/8 : ℂ) * αPow2 * ζ1 * ζb1Pow3, 1, 3, 0, 0, 0, 2, 5⟩,
    ⟨(-5/8 : ℂ) * αPow3 * ζ1 * ζb1Pow3, 1, 3, 0, 0, 0, 1, 5⟩,
    ⟨(-3/4 : ℂ) * α ^ 4 * ζ1 * ζb1Pow3, 1, 3, 0, 0, 0, 0, 5⟩,
    ⟨(39/16 : ℂ) * αPow2 * ζ1 * ζb1Pow2 * ζb2, 1, 2, 0, 1, 2, 0, 5⟩,
    ⟨(9/4 : ℂ) * αPow2 * ζ1 * ζb1Pow2 * ζb2, 1, 2, 0, 1, 1, 1, 5⟩,
    ⟨(27/8 : ℂ) * αPow3 * ζ1 * ζb1Pow2 * ζb2, 1, 2, 0, 1, 1, 0, 5⟩,
    ⟨(13/16 : ℂ) * αPow2 * ζ1 * ζb1Pow2 * ζb2, 1, 2, 0, 1, 0, 2, 5⟩,
    ⟨(19/8 : ℂ) * αPow3 * ζ1 * ζb1Pow2 * ζb2, 1, 2, 0, 1, 0, 1, 5⟩,
    ⟨(-3/4 : ℂ) * αPow2 * ζ1 * ζb1 * ζ2Pow2, 1, 1, 2, 0, 2, 0, 5⟩,
    ⟨(-17/4 : ℂ) * αPow2 * ζ1 * ζb1 * ζ2Pow2, 1, 1, 2, 0, 1, 1, 5⟩,
    ⟨((-1/4 : ℂ) * α + (-9/8 : ℂ) * αPow3) * ζ1 * ζb1 * ζ2Pow2, 1, 1, 2, 0, 1, 0, 5⟩,
    ⟨(-7/2 : ℂ) * αPow2 * ζ1 * ζb1 * ζ2Pow2, 1, 1, 2, 0, 0, 2, 5⟩,
    ⟨((-1/4 : ℂ) * α + (-3/8 : ℂ) * αPow3) * ζ1 * ζb1 * ζ2Pow2, 1, 1, 2, 0, 0, 1, 5⟩,
    ⟨(-3/4 : ℂ) * αPow2 * ζ1 * ζb1 * ζ2Pow2, 1, 1, 2, 0, 0, 0, 5⟩,
    ⟨(-7/2 : ℂ) * αPow2 * ζ1 * ζb1 * ζb2Pow2, 1, 1, 0, 2, 2, 0, 5⟩,
    ⟨(-17/4 : ℂ) * αPow2 * ζ1 * ζb1 * ζb2Pow2, 1, 1, 0, 2, 1, 1, 5⟩,
    ⟨((-1/4 : ℂ) * α + (-3/8 : ℂ) * αPow3) * ζ1 * ζb1 * ζb2Pow2, 1, 1, 0, 2, 1, 0, 5⟩,
    ⟨(-3/4 : ℂ) * αPow2 * ζ1 * ζb1 * ζb2Pow2, 1, 1, 0, 2, 0, 2, 5⟩,
    ⟨((-1/4 : ℂ) * α + (-9/8 : ℂ) * αPow3) * ζ1 * ζb1 * ζb2Pow2, 1, 1, 0, 2, 0, 1, 5⟩,
    ⟨(-3/4 : ℂ) * αPow2 * ζ1 * ζb1 * ζb2Pow2, 1, 1, 0, 2, 0, 0, 5⟩,
    ⟨(-9/16 : ℂ) * αPow2 * ζ1 * ζ2Pow3, 1, 0, 3, 0, 2, 0, 5⟩,
    ⟨(-3/4 : ℂ) * αPow2 * ζ1 * ζ2Pow3, 1, 0, 3, 0, 1, 1, 5⟩,
    ⟨(-3/8 : ℂ) * α * ζ1 * ζ2Pow3, 1, 0, 3, 0, 1, 0, 5⟩,
    ⟨(-3/16 : ℂ) * αPow2 * ζ1 * ζ2Pow3, 1, 0, 3, 0, 0, 2, 5⟩,
    ⟨(-3/8 : ℂ) * α * ζ1 * ζ2Pow3, 1, 0, 3, 0, 0, 1, 5⟩,
    ⟨(39/16 : ℂ) * αPow2 * ζ1 * ζ2Pow2 * ζb2, 1, 0, 2, 1, 2, 0, 5⟩,
    ⟨(9/4 : ℂ) * αPow2 * ζ1 * ζ2Pow2 * ζb2, 1, 0, 2, 1, 1, 1, 5⟩,
    ⟨(27/8 : ℂ) * α * ζ1 * ζ2Pow2 * ζb2, 1, 0, 2, 1, 1, 0, 5⟩,
    ⟨(13/16 : ℂ) * αPow2 * ζ1 * ζ2Pow2 * ζb2, 1, 0, 2, 1, 0, 2, 5⟩,
    ⟨(19/8 : ℂ) * α * ζ1 * ζ2Pow2 * ζb2, 1, 0, 2, 1, 0, 1, 5⟩]

/-- Block 2 of the nonzero-charge Fourier monomials in the `q422` pair-jet contribution. -/
def p11cPJLCQ422Block2 (α ζ1 ζb1 ζ2 ζb2 : ℂ) : List PJTerm :=
  let αPow2 : ℂ := α ^ 2
  let ζb2Pow3 : ℂ := ζb2 ^ 3
  let ζb1Pow4 : ℂ := ζb1 ^ 4
  let αPow3 : ℂ := α ^ 3
  let ζb1Pow3 : ℂ := ζb1 ^ 3
  let ζb1Pow2 : ℂ := ζb1 ^ 2
  let ζb2Pow2 : ℂ := ζb2 ^ 2
  [
    ⟨(9/16 : ℂ) * αPow2 * ζ1 * ζb2Pow3, 1, 0, 0, 3, 2, 0, 5⟩,
    ⟨(7/4 : ℂ) * αPow2 * ζ1 * ζb2Pow3, 1, 0, 0, 3, 1, 1, 5⟩,
    ⟨(9/8 : ℂ) * α * ζ1 * ζb2Pow3, 1, 0, 0, 3, 1, 0, 5⟩,
    ⟨(3/16 : ℂ) * αPow2 * ζ1 * ζb2Pow3, 1, 0, 0, 3, 0, 2, 5⟩,
    ⟨(1/8 : ℂ) * α * ζ1 * ζb2Pow3, 1, 0, 0, 3, 0, 1, 5⟩,
    ⟨(9/64 : ℂ) * αPow2 * ζb1Pow4, 0, 4, 0, 0, 2, 0, 5⟩,
    ⟨(3/32 : ℂ) * αPow2 * ζb1Pow4, 0, 4, 0, 0, 1, 1, 5⟩,
    ⟨(3/16 : ℂ) * αPow3 * ζb1Pow4, 0, 4, 0, 0, 1, 0, 5⟩,
    ⟨(1/64 : ℂ) * αPow2 * ζb1Pow4, 0, 4, 0, 0, 0, 2, 5⟩,
    ⟨(1/16 : ℂ) * αPow3 * ζb1Pow4, 0, 4, 0, 0, 0, 1, 5⟩,
    ⟨(1/16 : ℂ) * α ^ 4 * ζb1Pow4, 0, 4, 0, 0, 0, 0, 5⟩,
    ⟨(3/16 : ℂ) * αPow2 * ζb1Pow3 * ζ2, 0, 3, 1, 0, 2, 0, 5⟩,
    ⟨(7/4 : ℂ) * αPow2 * ζb1Pow3 * ζ2, 0, 3, 1, 0, 1, 1, 5⟩,
    ⟨(1/8 : ℂ) * αPow3 * ζb1Pow3 * ζ2, 0, 3, 1, 0, 1, 0, 5⟩,
    ⟨(9/16 : ℂ) * αPow2 * ζb1Pow3 * ζ2, 0, 3, 1, 0, 0, 2, 5⟩,
    ⟨(9/8 : ℂ) * αPow3 * ζb1Pow3 * ζ2, 0, 3, 1, 0, 0, 1, 5⟩,
    ⟨(-9/16 : ℂ) * αPow2 * ζb1Pow3 * ζb2, 0, 3, 0, 1, 2, 0, 5⟩,
    ⟨(-3/4 : ℂ) * αPow2 * ζb1Pow3 * ζb2, 0, 3, 0, 1, 1, 1, 5⟩,
    ⟨(-3/8 : ℂ) * αPow3 * ζb1Pow3 * ζb2, 0, 3, 0, 1, 1, 0, 5⟩,
    ⟨(-3/16 : ℂ) * αPow2 * ζb1Pow3 * ζb2, 0, 3, 0, 1, 0, 2, 5⟩,
    ⟨(-3/8 : ℂ) * αPow3 * ζb1Pow3 * ζb2, 0, 3, 0, 1, 0, 1, 5⟩,
    ⟨(-3/4 : ℂ) * αPow2 * ζb1Pow2 * ζ2 * ζb2, 0, 2, 1, 1, 2, 0, 5⟩,
    ⟨(-17/4 : ℂ) * αPow2 * ζb1Pow2 * ζ2 * ζb2, 0, 2, 1, 1, 1, 1, 5⟩,
    ⟨((-9/8 : ℂ) * α + (-1/4 : ℂ) * αPow3) * ζb1Pow2 * ζ2 * ζb2, 0, 2, 1, 1, 1, 0, 5⟩,
    ⟨(-7/2 : ℂ) * αPow2 * ζb1Pow2 * ζ2 * ζb2, 0, 2, 1, 1, 0, 2, 5⟩,
    ⟨((-3/8 : ℂ) * α + (-1/4 : ℂ) * αPow3) * ζb1Pow2 * ζ2 * ζb2, 0, 2, 1, 1, 0, 1, 5⟩,
    ⟨(-3/4 : ℂ) * αPow2 * ζb1Pow2 * ζ2 * ζb2, 0, 2, 1, 1, 0, 0, 5⟩,
    ⟨(21/32 : ℂ) * αPow2 * ζb1Pow2 * ζb2Pow2, 0, 2, 0, 2, 2, 0, 5⟩,
    ⟨(23/16 : ℂ) * αPow2 * ζb1Pow2 * ζb2Pow2, 0, 2, 0, 2, 1, 1, 5⟩,
    ⟨((3/16 : ℂ) * α + (1/16 : ℂ) * αPow3) * ζb1Pow2 * ζb2Pow2, 0, 2, 0, 2, 1, 0, 5⟩,
    ⟨(21/32 : ℂ) * αPow2 * ζb1Pow2 * ζb2Pow2, 0, 2, 0, 2, 0, 2, 5⟩,
    ⟨((1/16 : ℂ) * α + (3/16 : ℂ) * αPow3) * ζb1Pow2 * ζb2Pow2, 0, 2, 0, 2, 0, 1, 5⟩,
    ⟨(1/8 : ℂ) * αPow2 * ζb1Pow2 * ζb2Pow2, 0, 2, 0, 2, 0, 0, 5⟩,
    ⟨(3/16 : ℂ) * αPow2 * ζb1 * ζ2 ^ 3, 0, 1, 3, 0, 2, 0, 5⟩,
    ⟨(7/4 : ℂ) * αPow2 * ζb1 * ζ2 ^ 3, 0, 1, 3, 0, 1, 1, 5⟩,
    ⟨(1/8 : ℂ) * α * ζb1 * ζ2 ^ 3, 0, 1, 3, 0, 1, 0, 5⟩]

/-- Block 3 of the nonzero-charge Fourier monomials in the `q422` pair-jet contribution. -/
def p11cPJLCQ422Block3 (α _ζ1 ζb1 ζ2 ζb2 : ℂ) : List PJTerm :=
  let αPow2 : ℂ := α ^ 2
  let ζ2Pow3 : ℂ := ζ2 ^ 3
  let ζb2Pow2 : ℂ := ζb2 ^ 2
  let ζb2Pow3 : ℂ := ζb2 ^ 3
  let ζ2Pow4 : ℂ := ζ2 ^ 4
  let ζb2Pow4 : ℂ := ζb2 ^ 4
  [
    ⟨(9/16 : ℂ) * αPow2 * ζb1 * ζ2Pow3, 0, 1, 3, 0, 0, 2, 5⟩,
    ⟨(9/8 : ℂ) * α * ζb1 * ζ2Pow3, 0, 1, 3, 0, 0, 1, 5⟩,
    ⟨(13/16 : ℂ) * αPow2 * ζb1 * ζ2 * ζb2Pow2, 0, 1, 1, 2, 2, 0, 5⟩,
    ⟨(9/4 : ℂ) * αPow2 * ζb1 * ζ2 * ζb2Pow2, 0, 1, 1, 2, 1, 1, 5⟩,
    ⟨(19/8 : ℂ) * α * ζb1 * ζ2 * ζb2Pow2, 0, 1, 1, 2, 1, 0, 5⟩,
    ⟨(39/16 : ℂ) * αPow2 * ζb1 * ζ2 * ζb2Pow2, 0, 1, 1, 2, 0, 2, 5⟩,
    ⟨(27/8 : ℂ) * α * ζb1 * ζ2 * ζb2Pow2, 0, 1, 1, 2, 0, 1, 5⟩,
    ⟨(-3/16 : ℂ) * αPow2 * ζb1 * ζb2Pow3, 0, 1, 0, 3, 2, 0, 5⟩,
    ⟨(-3/4 : ℂ) * αPow2 * ζb1 * ζb2Pow3, 0, 1, 0, 3, 1, 1, 5⟩,
    ⟨(-3/8 : ℂ) * α * ζb1 * ζb2Pow3, 0, 1, 0, 3, 1, 0, 5⟩,
    ⟨(-9/16 : ℂ) * αPow2 * ζb1 * ζb2Pow3, 0, 1, 0, 3, 0, 2, 5⟩,
    ⟨(-3/8 : ℂ) * α * ζb1 * ζb2Pow3, 0, 1, 0, 3, 0, 1, 5⟩,
    ⟨(9/64 : ℂ) * αPow2 * ζ2Pow4, 0, 0, 4, 0, 2, 0, 5⟩,
    ⟨(3/32 : ℂ) * αPow2 * ζ2Pow4, 0, 0, 4, 0, 1, 1, 5⟩,
    ⟨(3/16 : ℂ) * α * ζ2Pow4, 0, 0, 4, 0, 1, 0, 5⟩,
    ⟨(1/64 : ℂ) * αPow2 * ζ2Pow4, 0, 0, 4, 0, 0, 2, 5⟩,
    ⟨(1/16 : ℂ) * α * ζ2Pow4, 0, 0, 4, 0, 0, 1, 5⟩,
    ⟨(1/16 : ℂ) * ζ2Pow4, 0, 0, 4, 0, 0, 0, 5⟩,
    ⟨(-3/8 : ℂ) * αPow2 * ζ2Pow3 * ζb2, 0, 0, 3, 1, 2, 0, 5⟩,
    ⟨(-1/2 : ℂ) * αPow2 * ζ2Pow3 * ζb2, 0, 0, 3, 1, 1, 1, 5⟩,
    ⟨(-11/8 : ℂ) * α * ζ2Pow3 * ζb2, 0, 0, 3, 1, 1, 0, 5⟩,
    ⟨(-1/8 : ℂ) * αPow2 * ζ2Pow3 * ζb2, 0, 0, 3, 1, 0, 2, 5⟩,
    ⟨(-5/8 : ℂ) * α * ζ2Pow3 * ζb2, 0, 0, 3, 1, 0, 1, 5⟩,
    ⟨(-3/4 : ℂ) * ζ2Pow3 * ζb2, 0, 0, 3, 1, 0, 0, 5⟩,
    ⟨(-1/8 : ℂ) * αPow2 * ζ2 * ζb2Pow3, 0, 0, 1, 3, 2, 0, 5⟩,
    ⟨(-1/2 : ℂ) * αPow2 * ζ2 * ζb2Pow3, 0, 0, 1, 3, 1, 1, 5⟩,
    ⟨(-5/8 : ℂ) * α * ζ2 * ζb2Pow3, 0, 0, 1, 3, 1, 0, 5⟩,
    ⟨(-3/8 : ℂ) * αPow2 * ζ2 * ζb2Pow3, 0, 0, 1, 3, 0, 2, 5⟩,
    ⟨(-11/8 : ℂ) * α * ζ2 * ζb2Pow3, 0, 0, 1, 3, 0, 1, 5⟩,
    ⟨(-3/4 : ℂ) * ζ2 * ζb2Pow3, 0, 0, 1, 3, 0, 0, 5⟩,
    ⟨(1/64 : ℂ) * αPow2 * ζb2Pow4, 0, 0, 0, 4, 2, 0, 5⟩,
    ⟨(3/32 : ℂ) * αPow2 * ζb2Pow4, 0, 0, 0, 4, 1, 1, 5⟩,
    ⟨(1/16 : ℂ) * α * ζb2Pow4, 0, 0, 0, 4, 1, 0, 5⟩,
    ⟨(9/64 : ℂ) * αPow2 * ζb2Pow4, 0, 0, 0, 4, 0, 2, 5⟩,
    ⟨(3/16 : ℂ) * α * ζb2Pow4, 0, 0, 0, 4, 0, 1, 5⟩,
    ⟨(1/16 : ℂ) * ζb2Pow4, 0, 0, 0, 4, 0, 0, 5⟩]

/-- The nonzero-charge Fourier monomials in the `q422` pair-jet contribution. -/
def p11cPJLCQ422 (α ζ1 ζb1 ζ2 ζb2 : ℂ) : List PJTerm :=
  p11cPJLCQ422Block0 α ζ1 ζb1 ζ2 ζb2 ++
    p11cPJLCQ422Block1 α ζ1 ζb1 ζ2 ζb2 ++
    p11cPJLCQ422Block2 α ζ1 ζb1 ζ2 ζb2 ++
    p11cPJLCQ422Block3 α ζ1 ζb1 ζ2 ζb2

/-- Coefficient after angle averaging for quartic monomial 0 in the `q422` pair-jet contribution. -/
def p11cPJCQ422Block0 (a : ℝ) : ℝ :=
  ((19/8 : ℝ) + (13/16 : ℝ) * a ^ 2) * p11cLaplace (5/2 : ℝ) 0 a +
        ((7/2 : ℝ) * a) * p11cLaplace (5/2 : ℝ) 1 a +
        ((11/16 : ℝ) * a ^ 2) * p11cLaplace (5/2 : ℝ) 2 a

/-- Coefficient after angle averaging for quartic monomial 1 in the `q422` pair-jet contribution. -/
def p11cPJCQ422Block1 (a : ℝ) : ℝ :=
  ((-57/8 : ℝ) * a) * p11cLaplace (5/2 : ℝ) 0 a +
        ((-91/16 : ℝ) * a ^ 2) * p11cLaplace (5/2 : ℝ) 1 a +
        ((-9/8 : ℝ) * a) * p11cLaplace (5/2 : ℝ) 2 a +
        ((-13/16 : ℝ) * a ^ 2) * p11cLaplace (5/2 : ℝ) 3 a

/-- Coefficient after angle averaging for quartic monomial 2 in the `q422` pair-jet contribution. -/
def p11cPJCQ422Block2 (a : ℝ) : ℝ :=
  ((163/32 : ℝ) * a ^ 2) * p11cLaplace (5/2 : ℝ) 0 a +
        ((1/16 : ℝ) * a + (1/16 : ℝ) * a ^ 3) * p11cLaplace (5/2 : ℝ) 1 a +
        ((23/16 : ℝ) * a ^ 2) * p11cLaplace (5/2 : ℝ) 2 a +
        ((3/16 : ℝ) * a + (3/16 : ℝ) * a ^ 3) * p11cLaplace (5/2 : ℝ) 3 a +
        ((11/32 : ℝ) * a ^ 2) * p11cLaplace (5/2 : ℝ) 4 a

/-- Coefficient after angle averaging for quartic monomial 3 in the `q422` pair-jet contribution. -/
def p11cPJCQ422Block3 (a : ℝ) : ℝ :=
  ((-57/8 : ℝ) * a) * p11cLaplace (5/2 : ℝ) 0 a +
        ((-91/16 : ℝ) * a ^ 2) * p11cLaplace (5/2 : ℝ) 1 a +
        ((-9/8 : ℝ) * a) * p11cLaplace (5/2 : ℝ) 2 a +
        ((-13/16 : ℝ) * a ^ 2) * p11cLaplace (5/2 : ℝ) 3 a

/-- Coefficient after angle averaging for quartic monomial 4 in the `q422` pair-jet contribution. -/
def p11cPJCQ422Block4 (a : ℝ) : ℝ :=
  ((18 : ℝ) * a ^ 2) * p11cLaplace (5/2 : ℝ) 0 a +
        ((3 : ℝ) * a + (3 : ℝ) * a ^ 3) * p11cLaplace (5/2 : ℝ) 1 a +
        ((11/2 : ℝ) * a ^ 2) * p11cLaplace (5/2 : ℝ) 2 a

/-- Coefficient after angle averaging for quartic monomial 5 in the `q422` pair-jet contribution. -/
def p11cPJCQ422Block5 (a : ℝ) : ℝ :=
  ((-57/8 : ℝ) * a ^ 3) * p11cLaplace (5/2 : ℝ) 0 a +
        ((-91/16 : ℝ) * a ^ 2) * p11cLaplace (5/2 : ℝ) 1 a +
        ((-9/8 : ℝ) * a ^ 3) * p11cLaplace (5/2 : ℝ) 2 a +
        ((-13/16 : ℝ) * a ^ 2) * p11cLaplace (5/2 : ℝ) 3 a

/-- Coefficient after angle averaging for quartic monomial 6 in the `q422` pair-jet contribution. -/
def p11cPJCQ422Block6 (a : ℝ) : ℝ :=
  ((163/32 : ℝ) * a ^ 2) * p11cLaplace (5/2 : ℝ) 0 a +
        ((1/16 : ℝ) * a + (1/16 : ℝ) * a ^ 3) * p11cLaplace (5/2 : ℝ) 1 a +
        ((23/16 : ℝ) * a ^ 2) * p11cLaplace (5/2 : ℝ) 2 a +
        ((3/16 : ℝ) * a + (3/16 : ℝ) * a ^ 3) * p11cLaplace (5/2 : ℝ) 3 a +
        ((11/32 : ℝ) * a ^ 2) * p11cLaplace (5/2 : ℝ) 4 a

/-- Coefficient after angle averaging for quartic monomial 7 in the `q422` pair-jet contribution. -/
def p11cPJCQ422Block7 (a : ℝ) : ℝ :=
  ((-57/8 : ℝ) * a ^ 3) * p11cLaplace (5/2 : ℝ) 0 a +
        ((-91/16 : ℝ) * a ^ 2) * p11cLaplace (5/2 : ℝ) 1 a +
        ((-9/8 : ℝ) * a ^ 3) * p11cLaplace (5/2 : ℝ) 2 a +
        ((-13/16 : ℝ) * a ^ 2) * p11cLaplace (5/2 : ℝ) 3 a

/-- Coefficient after angle averaging for quartic monomial 8 in the `q422` pair-jet contribution. -/
def p11cPJCQ422Block8 (a : ℝ) : ℝ :=
  ((13/16 : ℝ) * a ^ 2 + (19/8 : ℝ) * a ^ 4) * p11cLaplace (5/2 : ℝ) 0 a +
        ((7/2 : ℝ) * a ^ 3) * p11cLaplace (5/2 : ℝ) 1 a +
        ((11/16 : ℝ) * a ^ 2) * p11cLaplace (5/2 : ℝ) 2 a

theorem p11cPJLN_q422_0_ok (α ζ1 ζb1 ζ2 ζb2 : ℂ) : ∀ t ∈ p11cPJLNQ422Block0 α ζ1 ζb1 ζ2 ζb2,
  t.charge
    = 0 := by
  unfold p11cPJLNQ422Block0
  simp [PJTerm.charge]

theorem p11cPJLN_q422_1_ok (α ζ1 ζb1 ζ2 ζb2 : ℂ) : ∀ t ∈ p11cPJLNQ422Block1 α ζ1 ζb1 ζ2 ζb2,
  t.charge
    = 0 := by
  unfold p11cPJLNQ422Block1
  simp [PJTerm.charge]

theorem p11cPJLC_q422_0_ok (α ζ1 ζb1 ζ2 ζb2 : ℂ) : ∀ t ∈ p11cPJLCQ422Block0 α ζ1 ζb1 ζ2 ζb2,
  t.charge
    ≠ 0 := by
  unfold p11cPJLCQ422Block0
  simp [PJTerm.charge]

theorem p11cPJLC_q422_1_ok (α ζ1 ζb1 ζ2 ζb2 : ℂ) : ∀ t ∈ p11cPJLCQ422Block1 α ζ1 ζb1 ζ2 ζb2,
  t.charge
    ≠ 0 := by
  unfold p11cPJLCQ422Block1
  simp [PJTerm.charge]

theorem p11cPJLC_q422_2_ok (α ζ1 ζb1 ζ2 ζb2 : ℂ) : ∀ t ∈ p11cPJLCQ422Block2 α ζ1 ζb1 ζ2 ζb2,
  t.charge
    ≠ 0 := by
  unfold p11cPJLCQ422Block2
  simp [PJTerm.charge]

theorem p11cPJLC_q422_3_ok (α ζ1 ζb1 ζ2 ζb2 : ℂ) : ∀ t ∈ p11cPJLCQ422Block3 α ζ1 ζb1 ζ2 ζb2,
  t.charge
    ≠ 0 := by
  unfold p11cPJLCQ422Block3
  simp [PJTerm.charge]

theorem p11cPJ_q422_neutral (α ζ1 ζb1 ζ2 ζb2 : ℂ) : ∀ t ∈ p11cPJLNQ422 α ζ1 ζb1 ζ2 ζb2, t.charge =
    0 := by
  unfold p11cPJLNQ422
  simp only [List.forall_mem_append]
  exact ⟨p11cPJLN_q422_0_ok _ _ _ _ _, p11cPJLN_q422_1_ok _ _ _ _ _⟩

theorem p11cPJ_q422_charged (α ζ1 ζb1 ζ2 ζb2 : ℂ) : ∀ t ∈ p11cPJLCQ422 α ζ1 ζb1 ζ2 ζb2, t.charge ≠
    0 := by
  unfold p11cPJLCQ422
  simp only [List.forall_mem_append]
  exact ⟨⟨⟨p11cPJLC_q422_0_ok _ _ _ _ _, p11cPJLC_q422_1_ok _ _ _ _ _⟩, p11cPJLC_q422_2_ok _ _ _ _
      _⟩, p11cPJLC_q422_3_ok _ _ _ _ _⟩

theorem p11cPJ_q422_eq (α ζ1 ζb1 ζ2 ζb2 Em0 Ep0 Em1 Ep1 S : ℂ) :
    p11cPJq422 α (ζ1 * Em0) (ζb1 * Ep0) (ζ2 * Em1) (ζb2 * Ep1) (Ep0 * Em1) (Em0 * Ep1) S =
      p11cPJsum (p11cPJLNQ422 α ζ1 ζb1 ζ2 ζb2) Em0 Ep0 Em1 Ep1 S +
        p11cPJsum (p11cPJLCQ422 α ζ1 ζb1 ζ2 ζb2) Em0 Ep0 Em1 Ep1 S := by
  simp only [p11cPJq422, p11cPJLNQ422, p11cPJLCQ422, p11cPJLNQ422Block0, p11cPJLNQ422Block1,
      p11cPJLCQ422Block0, p11cPJLCQ422Block1, p11cPJLCQ422Block2, p11cPJLCQ422Block3, p11cPJN,
        p11cPJv,
      p11cPJj1, p11cPJj2, p11cPJj3, p11cPJj4, Jet5.add, Jet5.mul, Jet5.smul, Jet5.neg, p11cPJsum,
      p11cPJKa, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  ring

theorem p11cPJ_q422_avg {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (ζ1 ζb1 ζ2 ζb2 : ℂ) :
    ∫ l in Set.pi univ (fun _ : Fin 2 => Icc (0 : ℝ) (2 * π)),
        p11cPJq422 (a : ℂ) (ζ1 * p11cPJE (-1) (l 0)) (ζb1 * p11cPJE 1 (l 0))
          (ζ2 * p11cPJE (-1) (l 1)) (ζb2 * p11cPJE 1 (l 1))
          (p11cPJE 1 (l 0) * p11cPJE (-1) (l 1)) (p11cPJE (-1) (l 0) * p11cPJE 1 (l 1))
          ((p11cPJS a (l 0 - l 1) : ℝ) : ℂ) =
      ((2 * π : ℝ) : ℂ) * ((2 * π : ℝ) : ℂ) * (
      ζ2 ^ 2 * ζb2 ^ 2 * ((p11cPJCQ422Block0 a : ℝ) : ℂ) +
      ζb1 * ζ2 ^ 2 * ζb2 * ((p11cPJCQ422Block1 a : ℝ) : ℂ) +
      ζb1 ^ 2 * ζ2 ^ 2 * ((p11cPJCQ422Block2 a : ℝ) : ℂ) +
      ζ1 * ζ2 * ζb2 ^ 2 * ((p11cPJCQ422Block3 a : ℝ) : ℂ) +
      ζ1 * ζb1 * ζ2 * ζb2 * ((p11cPJCQ422Block4 a : ℝ) : ℂ) +
      ζ1 * ζb1 ^ 2 * ζ2 * ((p11cPJCQ422Block5 a : ℝ) : ℂ) +
      ζ1 ^ 2 * ζb2 ^ 2 * ((p11cPJCQ422Block6 a : ℝ) : ℂ) +
      ζ1 ^ 2 * ζb1 * ζb2 * ((p11cPJCQ422Block7 a : ℝ) : ℂ) +
      ζ1 ^ 2 * ζb1 ^ 2 * ((p11cPJCQ422Block8 a : ℝ) : ℂ)) := by
  have h : ∀ l : Fin 2 → ℝ,
      p11cPJq422 (a : ℂ) (ζ1 * p11cPJE (-1) (l 0)) (ζb1 * p11cPJE 1 (l 0))
          (ζ2 * p11cPJE (-1) (l 1)) (ζb2 * p11cPJE 1 (l 1))
          (p11cPJE 1 (l 0) * p11cPJE (-1) (l 1)) (p11cPJE (-1) (l 0) * p11cPJE 1 (l 1))
          ((p11cPJS a (l 0 - l 1) : ℝ) : ℂ) =
        p11cPJat a (p11cPJLNQ422 (a : ℂ) ζ1 ζb1 ζ2 ζb2) l +
          p11cPJat a (p11cPJLCQ422 (a : ℂ) ζ1 ζb1 ζ2 ζb2) l := fun l =>
    p11cPJ_q422_eq _ _ _ _ _ _ _ _ _ _
  simp_rw [h]
  rw [integral_add (p11cPJat_integrableOn ha _) (p11cPJat_integrableOn ha _),
    p11cPJ_sum_integral_charged ha _ (p11cPJ_q422_charged _ _ _ _ _),
    p11cPJ_sum_integral_neutral ha _ (p11cPJ_q422_neutral _ _ _ _ _), add_zero]
  simp only [p11cPJLNQ422, p11cPJLNQ422Block0, p11cPJLNQ422Block1, p11cPJCQ422Block0,
    p11cPJCQ422Block1,
      p11cPJCQ422Block2, p11cPJCQ422Block3, p11cPJCQ422Block4, p11cPJCQ422Block5, p11cPJCQ422Block6,
      p11cPJCQ422Block7, p11cPJCQ422Block8, List.map_append, List.sum_append, List.map_cons,
        List.map_nil,
    List.sum_cons, List.sum_nil, PJTerm.fourierIdx]
  norm_num [p11cPJ_laplace_neg]
  ring

theorem p11cPJ_q422_integrable {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (ζ1 ζb1 ζ2 ζb2 : ℂ) :
    IntegrableOn (fun l : Fin 2 → ℝ =>
        p11cPJq422 (a : ℂ) (ζ1 * p11cPJE (-1) (l 0)) (ζb1 * p11cPJE 1 (l 0))
          (ζ2 * p11cPJE (-1) (l 1)) (ζb2 * p11cPJE 1 (l 1))
          (p11cPJE 1 (l 0) * p11cPJE (-1) (l 1)) (p11cPJE (-1) (l 0) * p11cPJE 1 (l 1))
          ((p11cPJS a (l 0 - l 1) : ℝ) : ℂ))
      (Set.pi univ (fun _ : Fin 2 => Icc (0 : ℝ) (2 * π))) volume := by
  have h : ∀ l : Fin 2 → ℝ,
      p11cPJq422 (a : ℂ) (ζ1 * p11cPJE (-1) (l 0)) (ζb1 * p11cPJE 1 (l 0))
          (ζ2 * p11cPJE (-1) (l 1)) (ζb2 * p11cPJE 1 (l 1))
          (p11cPJE 1 (l 0) * p11cPJE (-1) (l 1)) (p11cPJE (-1) (l 0) * p11cPJE 1 (l 1))
          ((p11cPJS a (l 0 - l 1) : ℝ) : ℂ) =
        p11cPJat a (p11cPJLNQ422 (a : ℂ) ζ1 ζb1 ζ2 ζb2) l +
          p11cPJat a (p11cPJLCQ422 (a : ℂ) ζ1 ζb1 ζ2 ζb2) l := fun l =>
    p11cPJ_q422_eq _ _ _ _ _ _ _ _ _ _
  simp_rw [h]
  exact (p11cPJat_integrableOn ha _).add (p11cPJat_integrableOn ha _)


end KAM.Planetary

end
