/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14NativeCartesianPowerGeometry
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14ExactTupleBasisIndex
public import LeanPool.FermiWindowDepletion.C181Broader.Eq14NativeCartesianSpatialSpectrum

/-! # Eq14 Native Cartesian Power Spectrum -/

public section
noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped BigOperators InnerProductSpace

namespace C181Broader

/-- The native spatial operator on the actual positive physical power
has a complete basis indexed by every ordered tuple of original modes.
The convention is n+1 factors (so n=0 is the original operator). -/
@[expose] def HasEq14NativePowerSpectrum {d : ℕ} {I : Type*}
    (A F : Set (PhysicalSpace d)) (ell : I → ℝ) (n : ℕ)
    [IsFiniteMeasure (volume.restrict (eq10CycleBand (eq14NativePowerBody F n)))]
    [IsFiniteMeasure (volume.restrict (eq14NativePowerBody A n))] : Prop :=
  let G := (eq10PhysicalSynthesis (eq14NativePowerDim d n)).operator
    (volume.restrict (eq10CycleBand (eq14NativePowerBody F n)))
    (volume.restrict (eq14NativePowerBody A n))
  ∃ u : HilbertBasis (Fin (n + 1) → I) ℂ (Lp ℂ 2 (volume.restrict (eq14NativePowerBody A n))),
    ∀ p, G (G.adjoint (u p)) = ((∏ j : Fin (n + 1), ell (p j) : ℝ) : ℂ) • u p

private theorem eq14_reindex_spatial_modes {X Y I J : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    (G : X →L[ℂ] Y) (u : HilbertBasis I ℂ Y) (e : J ≃ I)
    (m : I → ℝ) (q : J → ℝ)
    (he : ∀ i, G (G.adjoint (u i)) = (m i : ℂ) • u i)
    (hm : ∀ j, m (e j) = q j) :
    ∃ v : HilbertBasis J ℂ Y, ∀ j, G (G.adjoint (v j)) = (q j : ℂ) • v j := by
  obtain ⟨v, hv⟩ := eq14_hilbert_basis_reindex_exact u e
  refine ⟨v, fun j => ?_⟩
  rw [hv j, ← hm j]
  exact he (e j)

private theorem eq14_spatial_tuple_append {a b : ℕ} {I : Type*} (n : ℕ)
    (A F : Set (PhysicalSpace a)) (B L : Set (PhysicalSpace b))
    [IsFiniteMeasure (volume.restrict A)] [IsFiniteMeasure (volume.restrict B)]
    [IsFiniteMeasure (volume.restrict (eq10CycleBand F))]
    [IsFiniteMeasure (volume.restrict (eq10CycleBand L))]
    [IsFiniteMeasure (volume.restrict
      (eq10CycleBand ((eq14NativePairCoordinates a b) ⁻¹' (F ×ˢ L))))]
    [IsFiniteMeasure (volume.restrict ((eq14NativePairCoordinates a b) ⁻¹' (A ×ˢ B)))]
    (u : HilbertBasis (Fin n → I) ℂ (Lp ℂ 2 (volume.restrict A)))
    (v : HilbertBasis I ℂ (Lp ℂ 2 (volume.restrict B))) (ell : I → ℝ)
    (hU :
      let G := (eq10PhysicalSynthesis a).operator (volume.restrict (eq10CycleBand F))
        (volume.restrict A)
      ∀ i, G (G.adjoint (u i)) = ((∏ j : Fin n, ell (i j) : ℝ) : ℂ) • u i)
    (hV :
      let G := (eq10PhysicalSynthesis b).operator (volume.restrict (eq10CycleBand L))
        (volume.restrict B)
      ∀ i, G (G.adjoint (v i)) = (ell i : ℂ) • v i) :
    let e := eq14NativePairCoordinates a b
    let H := e ⁻¹' (A ×ˢ B)
    let P := e ⁻¹' (F ×ˢ L)
    let G := (eq10PhysicalSynthesis (a + b)).operator
      (volume.restrict (eq10CycleBand P)) (volume.restrict H)
    ∃ c : HilbertBasis (Fin (n + 1) → I) ℂ (Lp ℂ 2 (volume.restrict H)),
      ∀ p, G (G.adjoint (c p)) = ((∏ j : Fin (n + 1), ell (p j) : ℝ) : ℂ) • c p := by
  intro e H P G
  let m (p : Fin n → I) : ℝ := ∏ j, ell (p j)
  obtain ⟨w, -, hw⟩ := eq14_native_cartesian_spatial_spectrum A F B L u v m ell hU hV
  exact eq14_reindex_spatial_modes G w (Fin.succFunEquiv I n)
    (fun p => m p.1 * ell p.2) (fun p => ∏ j, ell (p j)) hw (eq14_tuple_occupation_succ ell n)

/-- Exact n-fold product eigenvalues, with all multiplicities, obtained
by iterating the true native binary spectral theorem. The finite measure
proofs concern the literal restricted physical measures. -/
theorem eq14_native_power_spatial_spectrum {d : ℕ} {I : Type*}
    (A F : Set (PhysicalSpace d))
    [IsFiniteMeasure (volume.restrict (eq10CycleBand F))] [IsFiniteMeasure (volume.restrict A)]
    (u : HilbertBasis I ℂ (Lp ℂ 2 (volume.restrict A))) (ell : I → ℝ)
    (hF : ∀ n, IsFiniteMeasure (volume.restrict (eq10CycleBand (eq14NativePowerBody F n))))
    (hA : ∀ n, IsFiniteMeasure (volume.restrict (eq14NativePowerBody A n)))
    (he :
      let G := (eq10PhysicalSynthesis d).operator (volume.restrict (eq10CycleBand F))
        (volume.restrict A)
      ∀ i, G (G.adjoint (u i)) = (ell i : ℂ) • u i)
    (n : ℕ) : @HasEq14NativePowerSpectrum d I A F ell n (hF n) (hA n) := by
  induction n with
  | zero =>
    let G := (eq10PhysicalSynthesis d).operator (volume.restrict (eq10CycleBand F))
      (volume.restrict A)
    exact eq14_reindex_spatial_modes G u (Equiv.funUnique (Fin 1) I) ell
      (fun p => ∏ j, ell (p j)) he (fun p => (eq14_tuple_occupation_one ell p).symm)
  | succ n ih =>
    let D := eq14NativePowerDim d n
    let H := eq14NativePowerBody A n
    let P := eq14NativePowerBody F n
    let e := eq14NativePairCoordinates D d
    let : IsFiniteMeasure (volume.restrict (eq10CycleBand P)) := hF n
    let : IsFiniteMeasure (volume.restrict H) := hA n
    let : IsFiniteMeasure (volume.restrict (eq10CycleBand (e ⁻¹' (P ×ˢ F)))) := hF (n + 1)
    let : IsFiniteMeasure (volume.restrict (e ⁻¹' (H ×ˢ A))) := hA (n + 1)
    obtain ⟨v, hv⟩ := ih
    exact eq14_spatial_tuple_append (n + 1) H P A F v u ell hv he

end C181Broader
