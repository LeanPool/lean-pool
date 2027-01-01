/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanQuantumSpeedLimitDerivation. -/
module

public import LeanPool.C19QuantumSpeedLimit.FreeOrbit
public import LeanPool.C19Core.C19Fourier
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! # Quantized C19 modes and spatial overlap

The finite character argument reuses the construction in LeanDiracDerivation,
commit 6658231bc769bf31956f6f0f41c3eba37e3aa76e, directly against Mathlib.
-/

@[expose] public section

namespace C19SpeedLimit

open C19Core.CoarseGraining LeanDirac Complex BigOperators
open scoped RCLike

noncomputable section

variable (L : ℕ) [NeZero L]

/-- A real momentum representative for a periodic character. -/
def momentum (k : PeriodicCubicSite L) : LatticeMomentum :=
  fun axis => 2 * Real.pi * (k axis).val / L

/-- The finite Fourier character of the native periodic lattice. -/
def torusChar (k : PeriodicCubicSite L) : AddChar (PeriodicCubicSite L) ℂ where
  toFun x := ZMod.stdAddChar (∑ axis, k axis * x axis)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, AddChar.map_add_eq_mul]

private theorem torusChar_axis (k : PeriodicCubicSite L) (j : Fin 3) :
    torusChar L k (fun i => if i = j then 1 else 0) = ZMod.stdAddChar (k j) := by
  change ZMod.stdAddChar (∑ i : Fin 3, k i * (if i = j then 1 else 0)) = _
  congr 1
  simp [mul_ite]

theorem torusChar_bijective : Function.Bijective (torusChar L) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp⟩
  intro a b hab
  funext i
  apply ZMod.injective_stdAddChar
  simpa only [torusChar_axis] using
    congrArg (fun f : AddChar (PeriodicCubicSite L) ℂ => f (fun j => if j = i then 1 else 0)) hab

private theorem quantized_direction (k : PeriodicCubicSite L) (d : C19Neighbor) :
    ZMod.stdAddChar (∑ axis, k axis * (c19Coord axis d : ZMod L)) =
      c19Character (momentum L k) d := by
  have h : (∑ axis, k axis * (c19Coord axis d : ZMod L)) =
      ((∑ axis, ((k axis).val : ℤ) * c19Coord axis d : ℤ) : ZMod L) := by
    push_cast
    exact Finset.sum_congr rfl fun _ _ => by simp
  rw [h, ZMod.stdAddChar_coe]
  unfold c19Character c19PhaseAngle momentum
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem torusChar_neighbor (k x : PeriodicCubicSite L) (d : C19Neighbor) :
    torusChar L k (periodicC19Neighbor L x d) =
      torusChar L k x * c19Character (momentum L k) d := by
  change ZMod.stdAddChar (∑ i, k i * (x i + (c19Coord i d : ZMod L))) = _
  rw [← quantized_direction L k d]
  simp [torusChar, mul_add, Finset.sum_add_distrib, AddChar.map_add_eq_mul]

/-- Synthesize both transverse components with independent momentum weights. -/
def synthesis (a : PeriodicCubicSite L × Fin 2 → ℂ) (j : Fin 2) (x : PeriodicCubicSite L) : ℂ :=
  ∑ k, torusChar L k x * a (k, j)

private theorem wInner_sum_left {S : Type*} [Fintype S]
    (f : S → PeriodicCubicSite L → ℂ) (g : PeriodicCubicSite L → ℂ) :
    ⟪(∑ k, f k), g⟫ₙ_[ℂ] = ∑ k, ⟪f k, g⟫ₙ_[ℂ] := by
  classical
  induction (Finset.univ : Finset S) using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => simp [Finset.sum_insert hx, RCLike.wInner_add_left, ih]

private theorem wInner_sum_right {S : Type*} [Fintype S]
    (f : PeriodicCubicSite L → ℂ) (g : S → PeriodicCubicSite L → ℂ) :
    ⟪f, (∑ k, g k)⟫ₙ_[ℂ] = ∑ k, ⟪f, g k⟫ₙ_[ℂ] := by
  classical
  induction (Finset.univ : Finset S) using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => simp [Finset.sum_insert hx, RCLike.wInner_add_right, ih]

/-- Spatial averaging is the literal normalized spatial inner product.
The two families need no pointwise cancellation of their cross terms. -/
theorem synthesis_parseval (a b : PeriodicCubicSite L × Fin 2 → ℂ) (j : Fin 2) :
    ⟪synthesis L a j, synthesis L b j⟫ₙ_[ℂ] = ∑ k, star (a (k, j)) * b (k, j) := by
  classical
  have hs (c : PeriodicCubicSite L × Fin 2 → ℂ) :
      synthesis L c j = ∑ k, c (k, j) • (torusChar L k : PeriodicCubicSite L → ℂ) := by
    funext x
    simp [synthesis, Finset.sum_apply, smul_eq_mul, mul_comm]
  rw [hs a, hs b, wInner_sum_left]
  apply Finset.sum_congr rfl
  intro k _
  rw [wInner_sum_right]
  simp only [RCLike.wInner_smul_left, RCLike.wInner_smul_right,
    AddChar.wInner_cWeight_eq_boole, (torusChar_bijective L).injective.eq_iff]
  simp [mul_comm]

/-- Every finite periodic two-component matter profile has coefficients in
this synthesis, independently of any positive-frequency preparation. -/
theorem synthesis_surjective :
    Function.Surjective (synthesis L) := by
  intro f
  let B := (AddChar.complexBasis (PeriodicCubicSite L)).reindex
    (Equiv.ofBijective (torusChar L) (torusChar_bijective L)).symm
  refine ⟨fun k => B.repr (f k.2) k.1, ?_⟩
  funext j x
  have h := congrFun (B.sum_repr (f j)) x
  simpa [synthesis, Finset.sum_apply, B, AddChar.complexBasis_apply, smul_eq_mul, mul_comm] using h

/-- Squared free matter rate of every spatial Fourier label. -/
def modalRate (k : PeriodicCubicSite L) : ℝ := 361 + c19TransportSymbol (momentum L k)

omit [NeZero L] in theorem modalRate_lower (k : PeriodicCubicSite L) : 361 ≤ modalRate L k :=
  le_add_of_nonneg_right (c19_transport_symbol_nonnegative _)

end

end C19SpeedLimit
