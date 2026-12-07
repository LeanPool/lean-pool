/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C182DirectionalRank.U22P.TensorFrameJoin
public import LeanPool.C182DirectionalRank.U22P.GeometryGaps

/-! Combine the independent actual sinc transverse spaces with the exactly
clipped normal packets on a common cap. All three carriers use one common
injective target, one coefficient space of dimension >=c R^(d+2), and one
uniform full-exterior relative bound. This is aligned product geometry;
the remaining coordinate/Fredholm/probability identifications are separate. -/

@[expose] public section
noncomputable section
namespace U22P
open C182Rank MeasureTheory Set Filter
open scoped FourierTransform Topology
/-- A measurable exterior containing the region above `η` and restricted below zero. -/
def capExterior (d : ℕ) (w η S : ℝ) (B : Set (TensorSpace d × ℝ)) :=
  MeasurableSet B ∧ univ ×ˢ Ioi η ⊆ B ∧
  ∀ x ∈ B, x.2 ≤ 0 → x.2 ≤ -S ∨ x.1 ∈ transverseCubeTail w⁻¹ d
/-- The multi-indices of a tensor row with `m` coordinates and cutoff `M`. -/
abbrev rowIndex (m M : ℕ) := Fin m → Fin (M+1)
/-- All three cropped pocket fields approximate the common target in relative exterior mass. -/
def triadRowApprox (d M : ℕ) (t δ : ℝ) (ht : 0 < t) (C R : ℝ)
    (p : Fin 3 → ℝ) (H : ℝ) (B : Set (TensorSpace (d + 1) × ℝ)) (κ : ℝ) :=
  let w := t^6
  let b := t^4
  let η := C*t^12
  let u := tensorOrthonormalFamily (a:=w⁻¹) (inv_pos.mpr (pow_pos ht _)) M (M+1) (d+1)
  ∀ (X : rowIndex (d+1) M → Fin (⌊δ*R⌋₊+1) → ℂ),
  let T := productTarget u X R b η
  ∀ i, ∃ v : rowIndex (d+1) M → NormalL2,
    (∀ j, ⇑(𝓕 (v j) : NormalL2) =ᵐ[volume] (cycleBand (R*p i) (R*H)).indicator
      (𝓕 (normalField (selected (X j) (p i/(2*b)) (2*b*R*η) ⌊t^7*R⌋₊) R b (R*p i)))) ∧
    massOn ((volume : Measure (TensorSpace (d+1))).prod volume) B (fun z => rowField u (fun j =>
        ⇑(v j)) z-T z) ≤
      8*Real.exp (-κ*R)*massOn ((volume : Measure (TensorSpace (d+1))).prod volume) B T

end U22P
