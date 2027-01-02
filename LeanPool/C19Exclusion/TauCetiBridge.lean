/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
/-
Adapted from gpartin/LeanBellDerivation at commit
6dce4ed67688d95eb784eb740779ad33025a0b5c.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.C19Exclusion.Pairs
public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.GramForm
public import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-! # Independent exterior pairing of complete native positive-shell words

The carrier is all eight coordinates of either fixed-momentum positive-frequency
Dirac copy, not an arbitrary pair chosen in an unrelated Hilbert space. The
native two-raise operator and the nonzero ordered live record are compared with
Tau Ceti's exterior product and definite Gram pairing. The signed record keeps
its original independent order and scale; a Gram determinant is not a signed
amplitude. This is not an occupation theorem or a physical detector model.
-/

@[expose] public section

noncomputable section
namespace C19Bell.TauCetiExclusion
open LeanDirac (UniformCell2 CubicalCell8 CubicalCorner LatticeMomentum)
open SpinDimension (mode mode_injective)
open CornerPair (pair)
open SpinTest (partner)
open scoped InnerProductSpace ComplexOrder

/-- The complete eight-address native word in its ordinary Hilbert-space coordinates. -/
abbrev FullCarrier := EuclideanSpace ℂ CubicalCorner

/-- The complex linear equivalence from all eight native amplitudes to the full exterior carrier. -/
def fullRead : CubicalCell8 ≃ₗ[ℂ] FullCarrier :=
  (WithLp.linearEquiv 2 ℂ CubicalCell8).symm

/-- Retain the whole positive-shell word, including both lower-spinor components. -/
def fullMode (b : Bool) (k : LatticeMomentum) (u : UniformCell2) : FullCarrier :=
  fullRead (mode b k u)

theorem fullMode_injective (b : Bool) (k : LatticeMomentum) :
    Function.Injective (fullMode b k) :=
  fullRead.injective.comp (mode_injective b k)

theorem fullMode_nonzero (b : Bool) (k : LatticeMomentum) {u : UniformCell2}
    (hu : u ≠ 0) : fullMode b k u ≠ 0 := by
  intro h
  apply hu
  apply fullMode_injective b k
  simpa [fullMode] using h

/-- The two exterior factors are the actual complete native words, in the order u then v. -/
def fullWedge (b : Bool) (k : LatticeMomentum) (u v : UniformCell2) :
    ⋀[ℂ]^2 FullCarrier :=
  exteriorPower.ιMulti ℂ 2 ![fullMode b k u, fullMode b k v]

/-- The exact existing two-raise operator is nonzero precisely when the independent exterior
product of the complete native words is nonzero, for a nonzero first input. -/
theorem native_pair_iff_full_wedge_nonzero (b : Bool) (k : LatticeMomentum)
    {u : UniformCell2} (hu : u ≠ 0) (v : UniformCell2) :
    pair u v ≠ 0 ↔ fullWedge b k u v ≠ 0 := by
  rw [fullWedge, exteriorPower.ιMulti_ne_zero_iff,
    LinearIndependent.pair_iff' (fullMode_nonzero b k hu)]
  constructor
  · intro h z hz
    apply h
    apply (CornerPair.dirac_iff b k hu v).2
    refine ⟨z, fullRead.injective ?_⟩
    simpa [fullMode] using hz.symm
  · intro h hz
    obtain ⟨z, hz⟩ := (CornerPair.dirac_iff b k hu v).1 hz
    apply h z
    simpa [fullMode] using (congrArg fullRead hz).symm

/-- Tau Ceti's independent sesquilinear exterior Gram pairing on those full words. -/
def fullGram (b : Bool) (k : LatticeMomentum) (u v : UniformCell2) : ℂ :=
  (innerₛₗ ℂ : FullCarrier →ₗ⋆[ℂ] FullCarrier →ₗ[ℂ] ℂ).sesqExteriorPower 2
    (fullWedge b k u v) (fullWedge b k u v)

/-- The comparison uses the independent theorem identifying the Gram pairing with an actual
2 by 2 determinant of the pair's full Hilbert-space inner products. -/
theorem fullGram_eq_det (b : Bool) (k : LatticeMomentum) (u v : UniformCell2) :
    fullGram b k u v =
      (Matrix.of fun i j : Fin 2 =>
        inner ℂ (![fullMode b k u, fullMode b k v] i)
          (![fullMode b k u, fullMode b k v] j)).det := by
  unfold fullGram fullWedge
  rw [LinearMap.sesqExteriorPower_ιMulti_ιMulti]
  rfl

/-- The native operator vanishes if and only if the independent Gram determinant vanishes. -/
theorem native_pair_zero_iff_fullGram_zero (b : Bool) (k : LatticeMomentum)
    {u : UniformCell2} (hu : u ≠ 0) (v : UniformCell2) :
    pair u v = 0 ↔ fullGram b k u v = 0 := by
  rw [fullGram, exteriorPower.sesqExteriorPower_innerₛₗ_self_eq_zero_iff]
  exact not_iff_not.mp (native_pair_iff_full_wedge_nonzero b k hu v)

/-- The actual ordered readout is nonzero precisely when the independent wedge is nonzero.
This retains the native time-step coefficient, rather than treating a Gram determinant as a
signed detector amplitude. -/
theorem native_record_iff_full_wedge_nonzero {h : ℝ} (hh : 0 < h)
    (b : Bool) (k : LatticeMomentum) {u : UniformCell2} (hu : u ≠ 0)
    (v : UniformCell2) : SharedCorner.record h u v ≠ 0 ↔ fullWedge b k u v ≠ 0 := by
  rw [← native_pair_iff_full_wedge_nonzero b k hu v]
  have hn : (128 : ℂ) * (h : ℂ) ^ 6 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hh.ne'))
  simp only [ne_eq, CornerPair.zero_iff, SharedCorner.recorded, mul_eq_zero, hn, false_or]

/-- Nontrivial native positive-step control: the repeated input is dark and its actual opposite
spin gives a nonzero ordered live record and positive independent Gram pairing. This works at
any fixed native momentum and copy, rather than stipulating an exterior basis vector. -/
theorem opposite_live_gram_witness {h : ℝ} (hh : 0 < h)
    (b : Bool) (k : LatticeMomentum) {u : UniformCell2} (hu : u ≠ 0) :
    LeanEinstein.Stage1.FreelyEvolves h (SharedCorner.flow h u (partner u)) ∧
      SharedCorner.record h u u = 0 ∧
      fullGram b k u u = 0 ∧ SharedCorner.record h u (partner u) ≠ 0 ∧
      0 < fullGram b k u (partner u) := by
  have hp := SharedCorner.record_partner_ne_zero hh hu
  have hw := (native_record_iff_full_wedge_nonzero hh b k hu (partner u)).1 hp
  refine ⟨SharedCorner.live h u (partner u), SharedCorner.record_self h u, ?_, hp, ?_⟩
  · exact (native_pair_zero_iff_fullGram_zero b k hu u).1 (CornerPair.verdict b k hu).1
  · exact exteriorPower.sesqExteriorPower_innerₛₗ_self_pos hw

/-- Explicit rest-mode control at a positive native time step and one unit input. -/
theorem explicit_rest_gram_witness :
    let u : UniformCell2 := ![1, 0]
    let h : ℝ := 1 / 19
    LeanEinstein.Stage1.FreelyEvolves h (SharedCorner.flow h u (partner u)) ∧
      SharedCorner.record h u u = 0 ∧
      fullGram false (fun _ => 0) u u = 0 ∧
      SharedCorner.record h u (partner u) ≠ 0 ∧
      0 < fullGram false (fun _ => 0) u (partner u) := by
  dsimp only
  apply opposite_live_gram_witness (by norm_num : 0 < (1 / 19 : ℝ))
  intro hz
  have hz0 := congrFun hz (0 : Fin 2)
  norm_num at hz0

end C19Bell.TauCetiExclusion
