/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteRingFermionSupport.C174HeadlineModel
import LeanPool.FiniteRingFermionSupport.C174FluxRows
import LeanPool.FiniteRingFermionSupport.C174PhysicalGram
import Mathlib.Tactic

/-!
# The physical occupation flux implies normalized Gram feasibility

The proof takes the flux of each momentum occupation in the same fixed
full-Fock target. It resolves each arbitrary jump into parity components,
then keeps its own unwrapped cyclic support.
-/

open Matrix C174Fock C174FockDensity C174Density C174Fourier C174CARSupport C174Noise
open scoped BigOperators

@[expose] public section

noncomputable section

namespace C174Headline

open C174Flux C174PhysicalGram

variable {N r : ℕ} [NeZero N]

private def part (odd : Bool) (V : Op N) : Op N :=
  if odd then oddPart (parity N) V else evenPart (parity N) V

private def siteDerivative (creation odd : Bool) (x : Fin N) (V : Op N) : Op N :=
  gradedDerivative odd (if creation then star (siteLadder x) else siteLadder x) (part odd V)

private def modalDerivative (creation odd : Bool) (m : Fin N) (V : Op N) : Op N :=
  gradedDerivative odd (if creation then cre m else ann m) (part odd V)

private theorem siteDerivative_outside (creation odd : Bool) {j x : Fin N} {V : Op N}
    (hV : V ∈ localAlgebra siteLadder (interval r j)) (hx : x ∉ interval r j) :
    siteDerivative creation odd x V = 0 := by
  obtain ⟨hea, hec, hoa, hoc⟩ := siteDerivatives_zero_outside hx hV
  cases creation <;> cases odd
  · exact hea
  · exact hoa
  · exact hec
  · exact hoc

private theorem scalar_of_all_siteDerivative_zero (V : Op N)
    (h : ∀ (creation odd : Bool) (x : Fin N), siteDerivative creation odd x V = 0) :
    ∃ z : ℂ, V = z • (1 : Op N) :=
  scalar_of_zero_siteDerivatives V (h false false) (h true false) (h false true) (h true true)

private def localDerivative {ι : Type*} (creation : Bool) (V : ι → Op N)
    (anchor : ι → Fin N) (p : ι × Bool) (s : Fin r) : Op N :=
  siteDerivative creation p.2 (siteAt (anchor p.1) s) (V p.1)

private theorem modal_weightedSquare (creation odd : Bool) (hr : r ≤ N) (f : Fin N → ℝ)
    (m j : Fin N) (V : Op N) (hV : V ∈ localAlgebra siteLadder (interval r j)) :
    (weightedSquare (density f) (modalDerivative creation odd m V)).re =
      Complex.normSq (scale N) *
        (weightedSquare (density f)
          (∑ s : Fin r, signed (!creation) (node m ^ s.val) •
            siteDerivative creation odd (siteAt j s) V)).re := by
  have h (x : Fin N) (hx : x ∉ interval r j) :=
    siteDerivative_outside creation odd hV hx
  cases creation
  · change (weightedSquare (density f) (gradedDerivative odd (ann m) (part odd V))).re = _
    rw [modalAnnDerivative_eq_cyclicSum hr odd m j (part odd V) h, weightedSquare_smul_re]
    simp [siteDerivative, Complex.normSq_eq_norm_sq]
  · change (weightedSquare (density f) (gradedDerivative odd (cre m) (part odd V))).re = _
    rw [modalCreDerivative_eq_cyclicSum hr odd m j (part odd V) h, weightedSquare_smul_re]
    simp [siteDerivative, Complex.normSq_eq_norm_sq]

private theorem modal_sum_rows {ι : Type*} [Fintype ι] (creation : Bool) (hr : r ≤ N)
    (f : Fin N → ℝ) (h0 : ∀ m, 0 < f m) (h1 : ∀ m, f m < 1)
    (V : ι → Op N) (anchor : ι → Fin N)
    (hLocal : ∀ i, V i ∈ localAlgebra siteLadder (interval r (anchor i))) (m : Fin N) :
    (∑ p : ι × Bool, (weightedSquare (density f) (modalDerivative creation p.2 m (V p.1))).re) =
      Complex.normSq (scale N) *
        rowRate (derivativeRows (!creation) (weight f) (localDerivative (r := r) creation V anchor))
          (node m) := by
  calc
    _ = ∑ p : ι × Bool, Complex.normSq (scale N) *
      (weightedSquare (density f) (∑ s : Fin r, signed (!creation) (node m ^ s.val) •
        localDerivative creation V anchor p s)).re := by
      refine Finset.sum_congr rfl fun p _ => ?_
      exact modal_weightedSquare creation p.2 hr f m (anchor p.1) (V p.1) (hLocal p.1)
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      exact (derivativeRows_sum (!creation) (weight f) (fun q => (weight_pos f h0 h1 q).le)
        (localDerivative (r := r) creation V anchor) (node m)).symm

private theorem siteDerivative_eq_zero_of_rows_zero {ι : Type*}
    (creation : Bool) (f : Fin N → ℝ) (h0 : ∀ m, 0 < f m) (h1 : ∀ m, f m < 1)
    (V : ι → Op N) (anchor : ι → Fin N)
    (hLocal : ∀ i, V i ∈ localAlgebra siteLadder (interval r (anchor i)))
    (hRows : ∀ p s, derivativeRows (!creation) (weight f)
      (localDerivative (r := r) creation V anchor) p s = 0)
    (i : ι) (odd : Bool) (x : Fin N) : siteDerivative creation odd x (V i) = 0 := by
  by_cases hx : x ∈ interval r (anchor i)
  · obtain ⟨s, rfl⟩ := hx
    ext1 p q
    by_contra hn
    exact (derivativeRows_entry_ne_zero (!creation) (weight f)
      (localDerivative (r := r) creation V anchor) (i, odd) q p s
      (weight_pos f h0 h1 q) hn) (hRows ((i, odd), q, p) s)
  · exact siteDerivative_outside creation odd (hLocal i) hx

private theorem rows_mass_pos {ι : Type*} [Fintype ι]
    (f : Fin N → ℝ) (h0 : ∀ m, 0 < f m) (h1 : ∀ m, f m < 1)
    (V : ι → Op N) (anchor : ι → Fin N)
    (hLocal : ∀ i, V i ∈ localAlgebra siteLadder (interval r (anchor i)))
    (hNoise : 0 < noiseRate V) :
    0 < rowMass (derivativeRows true (weight f) (localDerivative (r := r) false V anchor)) +
      rowMass (derivativeRows false (weight f) (localDerivative (r := r) true V anchor)) := by
  obtain ⟨i, hNonScalar⟩ := (noiseRate_pos_iff V).mp hNoise
  by_contra hn
  apply hNonScalar
  apply scalar_of_all_siteDerivative_zero
  intro c odd x
  apply siteDerivative_eq_zero_of_rows_zero c f h0 h1 V anchor hLocal
  intro p s
  by_contra hp
  have hpos := rowMass_pos_of_apply_ne_zero _ _ _ hp
  cases c
  · exact hn (add_pos_of_pos_of_nonneg hpos (rowMass_nonneg _))
  · exact hn (add_pos_of_nonneg_of_pos (rowMass_nonneg _) hpos)

omit [NeZero N] in
private theorem flux_balance {ι : Type*} [Fintype ι] (f : Fin N → ℝ)
    (h1 : ∀ m, f m < 1) (K : Op N) (V : ι → Op N)
    (hFixed : generator K V (density f) = 0) (m : Fin N) :
    (1 - f m) * ∑ p : ι × Bool,
        (weightedSquare (density f) (modalDerivative false p.2 m (V p.1))).re =
      f m * ∑ p : ι × Bool,
        (weightedSquare (density f) (modalDerivative true p.2 m (V p.1))).re := by
  have hfA := density_ann_weighted_modular f h1 m
  have hfC := density_cre_weighted_modular f h1 m
  have hFlux := lindblad_occupation_flux (density f) (ann m) (parity N) K V (f m : ℂ)
    (by rw [ann_conjTranspose]; exact ann_mul_cre_add_cre_mul_ann m)
    hfA hfC
    (by rw [ann_conjTranspose, cre_mul_ann, density_commutes_occ])
    (parity_mul_parity N) (parity_conjTranspose N)
    (parity_commutes_density f)
    (by rw [ann_conjTranspose, cre_mul_ann, parity_commutes_occ])
  change ((ann m)ᴴ * ann m * generator K V (density f)).trace = _ at hFlux
  rw [hFixed, mul_zero, Matrix.trace_zero] at hFlux
  have hRe := congrArg Complex.re hFlux
  simp only [Complex.zero_re, Complex.re_sum, Complex.sub_re, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.re_ofReal_mul, Complex.add_re] at hRe
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hRe
  apply sub_eq_zero.mp
  simpa only [Fintype.sum_prod_type, Fintype.sum_bool, modalDerivative, part,
    Bool.false_eq_true, ite_false, ite_true, ann_conjTranspose, add_comm] using hRe.symm

/-- Arbitrary individually CAR-local jumps in an exact stationary generator
produce the normalized positive Gram pair. The Hamiltonian may be global. -/
theorem gram_of_arbitraryStationary (hr : r ≤ N) (f : Fin N → ℝ)
    (h0 : ∀ m, 0 < f m) (h1 : ∀ m, f m < 1)
    (h : ArbitraryStationary r f) : GramFeasible r f := by
  classical
  obtain ⟨ι, indexed, K, V, _, hLocal, hFixed, hNoise⟩ := h
  let := indexed
  choose anchor hAnchor using hLocal
  let U := derivativeRows true (weight f) (localDerivative (r := r) false V anchor)
  let W := derivativeRows false (weight f) (localDerivative (r := r) true V anchor)
  apply gram_of_rows node f h1 U W (rows_mass_pos f h0 h1 V anchor hAnchor hNoise)
  intro m
  have hRates := flux_balance f h1 K V hFixed m
  rw [modal_sum_rows false hr f h0 h1 V anchor hAnchor,
    modal_sum_rows true hr f h0 h1 V anchor hAnchor] at hRates
  have hNZ : Complex.normSq (scale N) ≠ 0 := by
    apply mt Complex.normSq_eq_zero.mp
    intro hZero
    have hprod := scale_mul_scale N
    rw [hZero, zero_mul] at hprod
    exact (Nat.cast_ne_zero.mpr (NeZero.ne N)) (inv_eq_zero.mp hprod.symm)
  apply mul_left_cancel₀ hNZ
  calc
    _ = (1 - f m) * (Complex.normSq (scale N) * rowRate U (node m)) := by ring
    _ = f m * (Complex.normSq (scale N) * rowRate W (node m)) := hRates
    _ = _ := by ring

end C174Headline

end

end
