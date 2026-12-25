/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Exclusion.Modes
public import LeanPool.LatticeDiracDerivation.FinitePeriodicTangent

/-! # The two channels and the rank obstruction for one word per arm -/

@[expose] public section

noncomputable section

namespace C19Bell.SingletCoefficients
open LeanDirac (UniformCell2 CubicalCell8)

/-- First spin basis vector. -/
def up : UniformCell2 := ![1,0]
/-- Second spin basis vector. -/
def down : UniformCell2 := ![0,1]

end C19Bell.SingletCoefficients

namespace C19Bell.Crossing
open LeanEinstein.V37Substrate LeanEinstein.Stage1 C19Born
open Stage1Native Stage1Native.SharedAction
open LeanDirac (LatticeMomentum cubicLatticeCharacter c19TransportSymbol)
open scoped ComplexConjugate

local notation "e" => cubicLatticeCharacter

theorem spectral (k : LatticeMomentum) (c : ℂ) (x : Site) :
    scalarC19Laplacian infiniteGeometry (fun y => c * e k y) x =
      ((c19TransportSymbol k : ℂ)/2) * (c * e k x) := by
  rw [← LeanDirac.c19_complex_difference_is_transport_symbol,
      mul_div_cancel_left₀ _ (by norm_num : (2:ℂ) ≠ 0),
      Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  have h : infiniteGeometry.neighbor x d = LeanDirac.infiniteC19Neighbor x d := rfl
  dsimp only
  rw [h,LeanDirac.cubic_character_neighbor]
  change (LeanDirac.c19Weight d : ℂ) * _ = _
  ring

/-- Combined squared magnitudes of the two input channels. -/
def power (a b : ℂ) := Complex.normSq a + Complex.normSq b

open LeanEinstein.V37Substrate LeanEinstein.Stage1 C19Born C19Heisenberg
open LeanDirac (LatticeMomentum cubicLatticeCharacter UniformCell2 UniformTwoChannelPhase
  nativePhaseOfFrequencyAmplitudes canonicalSpectralMomentumReadout)
open Complex (I)
open SpinDimension (shell4 shell8 mode copySpace)
open SingletCoefficients (up down)

/-- Centered time difference at a given site and component. -/
def velocity (h : ℝ) (f : History) (x : Site) (i : Fin 3) :=
  ((f 2).psi x i - (f 0).psi x i) / (2*(h:ℂ))

/-- Coefficients at the origin where both characters are 1. Use only
on a field with the two separated spectral channels proved below. -/
def channel (h : ℝ) (f : History) (s : Bool) : UniformTwoChannelPhase :=
  let i : Fin 3 := if s then 0 else 1
  let v := if s then up else down
  ((f 1).psi 0 i • v,velocity h f 0 i • v)

end C19Bell.Crossing

namespace C19Bell.Crossing
open LeanDirac (CubicalCell8 CubicalCorner LatticeMomentum UniformCell2)
open SpinDimension (mode mode_injective)
open SingletCoefficients (up down)
open Whole (Table)

/-- Two by two minor of the joint table. -/
def minor (T : Table) (i j r s : CubicalCorner) :=
  T i r * T j s - T i s * T j r

theorem one_each (x y : CubicalCell8) (i j r s : CubicalCorner) :
    minor (Whole.product x y) i j r s = 0 := by
  unfold minor Whole.product
  ring

private theorem independent (c : Bool) (k : LatticeMomentum) :
    ∃ i j, mode c k up i * mode c k down j - mode c k down i * mode c k up j ≠ 0 := by
  have hu : up ≠ 0 := fun e => by simpa [up] using congrFun e 0
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (Whole.nonzero c k hu)
  change mode c k up i ≠ 0 at hi
  by_contra! none
  have eq : mode c k up i • down = mode c k down i • up := by
    apply mode_injective c k
    rw [map_smul,map_smul]
    funext j
    exact sub_eq_zero.mp (none i j)
  exact hi (by simpa [up,down] using congrFun eq 1)

/-- The opposite-spin difference, with arbitrary nonzero normalization
and phase. Momenta and Dirac copies may differ between the two arms. -/
def target (c d : Bool) (k l : LatticeMomentum) (z : ℂ) : Table :=
  fun i j => z * (mode c k up i * mode d l down j - mode c k down i * mode d l up j)

theorem two_required (c d : Bool) (k l : LatticeMomentum) {z : ℂ} (hz : z ≠ 0) :
    ∃ i j r s, minor (target c d k l z) i j r s ≠ 0 := by
  obtain ⟨i,j,L⟩ := independent c k
  obtain ⟨r,s,R⟩ := independent d l
  refine ⟨i,j,r,s,?_⟩
  convert mul_ne_zero (pow_ne_zero 2 hz) (mul_ne_zero L R) using 1
  unfold minor target
  ring

/-- This only rules out reconstructing a joint singlet as one word
per arm multiplied together, even if both readers have full memory. -/
theorem not_two_local_words {α β : Type} (L : α → CubicalCell8) (R : β → CubicalCell8)
    (p : α) (q : β) (c d : Bool) (k l : LatticeMomentum) {z : ℂ} (hz : z ≠ 0) :
    Whole.product (L p) (R q) ≠ target c d k l z := by
  obtain ⟨i,j,r,s,neq⟩ := two_required c d k l hz
  intro eq
  apply neq
  rw [← eq,one_each]

end C19Bell.Crossing
