/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.Lieb.Frozen.NormImmanant
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Basic API for Young symmetrizers, Specht characters, and normalized immanants

This file proves basic sanity lemmas for the core declarations `youngSymmetrizer`,
`spechtChar`, and `normImmanant`, together with the PSD reduction to correlation matrices.

## Main results

* `Lieb.youngSymmetrizer_coeff_one` and `Lieb.youngSymmetrizer_ne_zero`: the coefficient of `1`
  in `youngSymmetrizer p` is `1`, so `youngSymmetrizer p ≠ 0`.
* `Lieb.spechtChar_one_eq_finrank`, `Lieb.spechtChar_one_ne_zero`, `Lieb.spechtChar_one_re_pos`,
  `Lieb.spechtChar_one_im`: `spechtChar p 1` equals the positive integer dimension of the Specht
  left ideal.
* `Lieb.spechtChar_indiscrete` and `Lieb.normImmanant_indiscrete`: for the single-row partition
  `(n)`, the Specht character is identically `1` and the normalized immanant is the permanent.
* `Lieb.spechtChar_conjugate_indiscrete` and `Lieb.normImmanant_conjugate_indiscrete`: for the
  single-column partition `(1^n)`, the Specht character is the sign character and the normalized
  immanant is the determinant.
* `Lieb.normImmanant_diagonal_mul_mul_diagonal`, `Lieb.normImmanant_eq_zero_of_row_eq_zero`,
  `Lieb.normImmanant_eq_zero_of_posSemidef_diag_eq_zero`, and `Lieb.psd_reduction_to_corr`:
  diagonal scaling, vanishing on PSD matrices with a zero diagonal entry, and reduction from a PSD
  matrix with nonzero diagonal entries to a PSD correlation matrix.
-/

open scoped ComplexOrder Matrix

public section

namespace Lieb

/-! ### Nonvanishing of the Young symmetrizer and Specht character degree -/

/-- The coefficient of the identity permutation in `youngSymmetrizer p` is `1`. -/
theorem youngSymmetrizer_coeff_one {n : ℕ} (p : Nat.Partition n) :
    (youngSymmetrizer p).coeff 1 = 1 := by
  dsimp only [youngSymmetrizer]
  set μ : YoungDiagram := YoungDiagram.ofPartition p
  set cellsLex : Finset (ℕ ×ₗ ℕ) := μ.cells.map ⟨toLex, toLex.injective⟩
  set e : Fin n ≃o cellsLex :=
    cellsLex.orderIsoOfFin ((Finset.card_map _).trans (YoungDiagram.card_ofPartition p))
  set P : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun σ => ∀ i : Fin n, (ofLex (e (σ i)).val).1 = (ofLex (e i).val).1
  set Q : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun σ => ∀ i : Fin n, (ofLex (e (σ i)).val).2 = (ofLex (e i).val).2
  have h1P : (1 : Equiv.Perm (Fin n)) ∈ P := by simp [P]
  have h1Q : (1 : Equiv.Perm (Fin n)) ∈ Q := by simp [Q]
  have hPQ : ∀ τ ∈ Q, ∀ σ ∈ P, τ * σ = 1 → τ = 1 ∧ σ = 1 := by
    intro τ hτ σ hσ hmul
    have hτ' : ∀ i : Fin n, (ofLex (e (τ i)).val).2 = (ofLex (e i).val).2 :=
      (Finset.mem_filter.mp hτ).2
    have hσ' : ∀ i : Fin n, (ofLex (e (σ i)).val).1 = (ofLex (e i).val).1 :=
      (Finset.mem_filter.mp hσ).2
    have hσ1 : σ = 1 := by
      refine Equiv.ext fun i => ?_
      have hfst : (ofLex (e (σ i)).val).1 = (ofLex (e i).val).1 := hσ' i
      have hτσi : τ (σ i) = i := by
        simpa [Equiv.Perm.mul_apply] using Equiv.Perm.congr_fun hmul i
      have hsnd : (ofLex (e (σ i)).val).2 = (ofLex (e i).val).2 := by
        simpa [hτσi] using (hτ' (σ i)).symm
      have hpair : ofLex (e (σ i)).val = ofLex (e i).val := Prod.ext hfst hsnd
      have hval : (e (σ i)).val = (e i).val := ofLex.injective hpair
      exact e.injective (Subtype.ext hval)
    subst hσ1
    exact ⟨by simpa using hmul, rfl⟩
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, MonoidAlgebra.single_mul_single, mul_one, MonoidAlgebra.coeff_sum,
    FunLike.coe_sum, Finset.sum_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
    · simp
    · intro σ _ hσ
      simp [hσ.symm]
    · intro h
      exact (h h1P).elim
  · intro τ hτ hτ1
    refine Finset.sum_eq_zero fun σ hσ => ?_
    have hne : τ * σ ≠ 1 := fun h => hτ1 (hPQ τ hτ σ hσ h).1
    simp [hne.symm]
  · intro h
    exact (h h1Q).elim

/-- The Young symmetrizer `youngSymmetrizer p` is nonzero for every partition `p`. -/
theorem youngSymmetrizer_ne_zero {n : ℕ} (p : Nat.Partition n) :
    youngSymmetrizer p ≠ 0 := by
  intro h
  have h1 := youngSymmetrizer_coeff_one p
  rw [h, MonoidAlgebra.coeff_zero] at h1
  simp at h1

/-- The value of the Specht character at the identity is the complex dimension of the Specht
left ideal `ℂ[S_n] * c_p`. -/
theorem spechtChar_one_eq_finrank {n : ℕ} (p : Nat.Partition n) :
    spechtChar p 1 =
      (Module.finrank ℂ (LinearMap.range (LinearMap.mulRight ℂ (youngSymmetrizer p))) : ℂ) := by
  simp [spechtChar]

private theorem finrank_specht_pos {n : ℕ} (p : Nat.Partition n) :
    0 < Module.finrank ℂ (LinearMap.range (LinearMap.mulRight ℂ (youngSymmetrizer p))) := by
  have hmem : youngSymmetrizer p ∈ LinearMap.range (LinearMap.mulRight ℂ (youngSymmetrizer p)) :=
    ⟨1, one_mul _⟩
  have : Nontrivial (LinearMap.range (LinearMap.mulRight ℂ (youngSymmetrizer p))) :=
    ⟨⟨⟨youngSymmetrizer p, hmem⟩, 0, fun h => youngSymmetrizer_ne_zero p (congrArg Subtype.val h)⟩⟩
  exact Module.finrank_pos

/-- The real part of `spechtChar p 1` is strictly positive. -/
theorem spechtChar_one_re_pos {n : ℕ} (p : Nat.Partition n) :
    0 < (spechtChar p 1).re := by
  rw [spechtChar_one_eq_finrank, Complex.natCast_re]
  exact Nat.cast_pos.mpr (finrank_specht_pos p)

/-- The imaginary part of `spechtChar p 1` is zero. -/
theorem spechtChar_one_im {n : ℕ} (p : Nat.Partition n) :
    (spechtChar p 1).im = 0 := by
  rw [spechtChar_one_eq_finrank, Complex.natCast_im]

/-- The Specht character evaluated at `1` is nonzero. -/
theorem spechtChar_one_ne_zero {n : ℕ} (p : Nat.Partition n) :
    spechtChar p 1 ≠ 0 := by
  rw [spechtChar_one_eq_finrank]
  exact Nat.cast_ne_zero.mpr (finrank_specht_pos p).ne'

/-! ### One-dimensional Specht modules: trivial and sign characters -/

private theorem spechtChar_eq_of_single_mul {n : ℕ} (p : Nat.Partition n)
    (χ : Equiv.Perm (Fin n) → ℂ)
    (hχ : ∀ σ : Equiv.Perm (Fin n),
      MonoidAlgebra.single σ (1 : ℂ) * youngSymmetrizer p = χ σ • youngSymmetrizer p)
    (σ : Equiv.Perm (Fin n)) :
    spechtChar p σ = χ σ := by
  dsimp only [spechtChar, Representation.character]
  set c := youngSymmetrizer p
  set V : Submodule ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin n))) :=
    LinearMap.range (LinearMap.mulRight ℂ c)
  have hV : V = Submodule.span ℂ {c} := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      change x * c ∈ Submodule.span ℂ {c}
      rw [← MonoidAlgebra.ofCoeff_coeff x]
      refine Finsupp.induction x.coeff ?_ ?_
      · simp
      · intro τ r f _ _ hf
        rw [MonoidAlgebra.ofCoeff_add, MonoidAlgebra.ofCoeff_single, add_mul]
        refine Submodule.add_mem _ ?_ hf
        have hsr : MonoidAlgebra.single τ r = r • MonoidAlgebra.single τ (1 : ℂ) := by
          simp [MonoidAlgebra.smul_single]
        rw [hsr, smul_mul_assoc, hχ τ, smul_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton c))
    · rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨1, one_mul c⟩
  have hfin : Module.finrank ℂ V = 1 := by
    rw [hV, finrank_span_singleton (youngSymmetrizer_ne_zero p)]
  have hlin : (({
      toFun := fun σ =>
        { toFun := fun v : V =>
            ⟨MonoidAlgebra.single σ (1 : ℂ) * v.val,
              v.property.elim fun x hx =>
                ⟨MonoidAlgebra.single σ (1 : ℂ) * x,
                  (mul_assoc (MonoidAlgebra.single σ (1 : ℂ)) x c).trans
                    (congrArg (MonoidAlgebra.single σ (1 : ℂ) * ·) hx)⟩⟩
          map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
          map_smul' := fun r _ => Subtype.ext (mul_smul_comm r _ _) }
      map_one' := LinearMap.ext fun v => Subtype.ext <|
        (congrArg (· * v.val)
          (MonoidAlgebra.one_def (R := ℂ) (M := Equiv.Perm (Fin n))).symm).trans
          (one_mul v.val)
      map_mul' := fun σ τ => LinearMap.ext fun v => Subtype.ext <|
        (congrArg (· * v.val)
          ((congrArg (MonoidAlgebra.single (σ * τ)) (one_mul (1 : ℂ)).symm).trans
            (MonoidAlgebra.single_mul_single σ τ (1 : ℂ) 1).symm)).trans
          (mul_assoc _ _ _) } : Representation ℂ (Equiv.Perm (Fin n)) V) σ) =
      χ σ • LinearMap.id := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    have hv : v.val ∈ Submodule.span ℂ {c} := hV ▸ v.property
    rcases Submodule.mem_span_singleton.mp hv with ⟨r, hr⟩
    change MonoidAlgebra.single σ (1 : ℂ) * v.val = (χ σ • v).val
    rw [← hr, mul_smul_comm, hχ σ, smul_comm, hr]
    rfl
  rw [hlin, map_smul, LinearMap.trace_id, hfin]
  simp

private theorem ofPartition_indiscrete_fst_eq_zero {n : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ (YoungDiagram.ofPartition (Nat.Partition.indiscrete n)).cells) :
    x.1 = 0 := by
  have hx' : x ∈ YoungDiagram.ofPartition (Nat.Partition.indiscrete n) := hx
  rw [YoungDiagram.ofPartition, YoungDiagram.mem_ofRowLens] at hx'
  obtain ⟨hlt, _⟩ := hx'
  have hlen : ((Nat.Partition.indiscrete n).parts.sort (· ≥ ·)).length ≤ 1 := by
    rw [Multiset.length_sort]
    exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans_eq (Multiset.card_singleton n)
  exact Nat.lt_one_iff.mp (hlt.trans_le hlen)

private theorem youngSymmetrizer_indiscrete (n : ℕ) :
    youngSymmetrizer (Nat.Partition.indiscrete n) =
      ∑ τ : Equiv.Perm (Fin n), MonoidAlgebra.single τ (1 : ℂ) := by
  dsimp only [youngSymmetrizer]
  set μ : YoungDiagram := YoungDiagram.ofPartition (Nat.Partition.indiscrete n)
  set cellsLex : Finset (ℕ ×ₗ ℕ) := μ.cells.map ⟨toLex, toLex.injective⟩
  set e : Fin n ≃o cellsLex :=
    cellsLex.orderIsoOfFin ((Finset.card_map _).trans (YoungDiagram.card_ofPartition _))
  have hfst : ∀ i : Fin n, (ofLex (e i).val).1 = 0 := by
    intro i
    have hmem : (e i).val ∈ cellsLex := (e i).property
    rw [Finset.mem_map] at hmem
    rcases hmem with ⟨x, hx, hxe⟩
    have hx0 : x.1 = 0 := ofPartition_indiscrete_fst_eq_zero hx
    simpa [← hxe] using hx0
  have hP : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
      ∀ i : Fin n, (ofLex (e (σ i)).val).1 = (ofLex (e i).val).1) = Finset.univ := by
    ext σ
    simp [hfst]
  have hQ : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
      ∀ i : Fin n, (ofLex (e (σ i)).val).2 = (ofLex (e i).val).2) = {1} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      refine Equiv.ext fun i => ?_
      have hpair : ofLex (e (σ i)).val = ofLex (e i).val :=
        Prod.ext ((hfst (σ i)).trans (hfst i).symm) (h i)
      exact e.injective (Subtype.ext (ofLex.injective hpair))
    · rintro rfl i
      rfl
  rw [hP, hQ, Finset.sum_singleton]
  simp only [map_one, Units.val_one, Int.cast_one]
  rw [← MonoidAlgebra.one_def, one_mul]

/-- The Specht character of the trivial (single-row) partition `Nat.Partition.indiscrete n` is
identically `1`. -/
theorem spechtChar_indiscrete (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    spechtChar (Nat.Partition.indiscrete n) σ = 1 := by
  refine spechtChar_eq_of_single_mul (Nat.Partition.indiscrete n) (fun _ => 1) (fun τ => ?_) σ
  rw [youngSymmetrizer_indiscrete n, one_smul, Finset.mul_sum]
  simp only [MonoidAlgebra.single_mul_single, one_mul]
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun _ => rfl

/-- The normalized immanant for `Nat.Partition.indiscrete n` is the permanent. -/
theorem normImmanant_indiscrete (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    normImmanant (Nat.Partition.indiscrete n) A = A.permanent := by
  rw [normImmanant]
  simp only [spechtChar_indiscrete, inv_one, one_mul]
  rw [← Matrix.permanent_transpose, Matrix.permanent]
  rfl

private theorem youngSymmetrizer_conjugate_indiscrete (n : ℕ) :
    youngSymmetrizer (Nat.Partition.indiscrete n).conjugate =
      ∑ τ : Equiv.Perm (Fin n), MonoidAlgebra.single τ ((Equiv.Perm.sign τ : ℤ) : ℂ) := by
  dsimp only [youngSymmetrizer]
  set μ : YoungDiagram := YoungDiagram.ofPartition (Nat.Partition.indiscrete n).conjugate
  set cellsLex : Finset (ℕ ×ₗ ℕ) := μ.cells.map ⟨toLex, toLex.injective⟩
  set e : Fin n ≃o cellsLex :=
    cellsLex.orderIsoOfFin ((Finset.card_map _).trans (YoungDiagram.card_ofPartition _))
  have hμ : μ = (YoungDiagram.ofPartition (Nat.Partition.indiscrete n)).transpose := by
    simp [μ, Nat.Partition.conjugate]
  have hsnd : ∀ i : Fin n, (ofLex (e i).val).2 = 0 := by
    intro i
    have hmem : (e i).val ∈ cellsLex := (e i).property
    rw [Finset.mem_map] at hmem
    rcases hmem with ⟨x, hx, hxe⟩
    have hx' : x ∈ (YoungDiagram.ofPartition (Nat.Partition.indiscrete n)).transpose := by
      simpa [hμ] using hx
    have hswap : x.swap ∈ (YoungDiagram.ofPartition (Nat.Partition.indiscrete n)).cells :=
      YoungDiagram.mem_transpose.mp hx'
    have hx0 : x.2 = 0 := ofPartition_indiscrete_fst_eq_zero hswap
    simpa [← hxe] using hx0
  have hQ : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
      ∀ i : Fin n, (ofLex (e (σ i)).val).2 = (ofLex (e i).val).2) = Finset.univ := by
    ext σ
    simp [hsnd]
  have hP : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
      ∀ i : Fin n, (ofLex (e (σ i)).val).1 = (ofLex (e i).val).1) = {1} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      refine Equiv.ext fun i => ?_
      have hpair : ofLex (e (σ i)).val = ofLex (e i).val :=
        Prod.ext (h i) ((hsnd (σ i)).trans (hsnd i).symm)
      exact e.injective (Subtype.ext (ofLex.injective hpair))
    · rintro rfl i
      rfl
  rw [hP, hQ, Finset.sum_singleton, ← MonoidAlgebra.one_def, mul_one]

/-- The Specht character of the sign (single-column) partition
`(Nat.Partition.indiscrete n).conjugate` is the sign character. -/
theorem spechtChar_conjugate_indiscrete (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    spechtChar (Nat.Partition.indiscrete n).conjugate σ = ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
  refine spechtChar_eq_of_single_mul (Nat.Partition.indiscrete n).conjugate
    (fun τ => ((Equiv.Perm.sign τ : ℤ) : ℂ)) (fun τ => ?_) σ
  rw [youngSymmetrizer_conjugate_indiscrete n, Finset.mul_sum, Finset.smul_sum]
  simp only [MonoidAlgebra.single_mul_single, one_mul]
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun ρ => ?_
  have hsq : ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  dsimp only [Equiv.coe_mulLeft]
  rw [MonoidAlgebra.smul_single, smul_eq_mul, map_mul, Units.val_mul, Int.cast_mul, ← mul_assoc,
    hsq, one_mul]

/-- The normalized immanant for `(Nat.Partition.indiscrete n).conjugate` is the determinant. -/
theorem normImmanant_conjugate_indiscrete (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    normImmanant (Nat.Partition.indiscrete n).conjugate A = A.det := by
  rw [normImmanant, ← Matrix.det_transpose, Matrix.det_apply]
  simp only [spechtChar_conjugate_indiscrete, map_one, Units.val_one, Int.cast_one, inv_one,
    one_mul, Units.smul_def, zsmul_eq_mul, Matrix.transpose_apply]

/-! ### Diagonal scaling and PSD reduction to correlation matrices -/

/-- Left multiplication by a diagonal matrix scales `normImmanant p A` by `∏ i, d i`. -/
theorem normImmanant_diagonal_mul {n : ℕ} (p : Nat.Partition n) (d : Fin n → ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    normImmanant p (Matrix.diagonal d * A) = (∏ i : Fin n, d i) * normImmanant p A := by
  unfold normImmanant
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      spechtChar p σ * ∏ i : Fin n, (Matrix.diagonal d * A) i (σ i) =
        (∏ i : Fin n, d i) * (spechtChar p σ * ∏ i : Fin n, A i (σ i)) := by
    intro σ
    simp only [Matrix.diagonal_mul, Finset.prod_mul_distrib]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- Right multiplication by a diagonal matrix scales `normImmanant p A` by `∏ i, d i`. -/
theorem normImmanant_mul_diagonal {n : ℕ} (p : Nat.Partition n)
    (A : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ) :
    normImmanant p (A * Matrix.diagonal d) = (∏ i : Fin n, d i) * normImmanant p A := by
  unfold normImmanant
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      spechtChar p σ * ∏ i : Fin n, (A * Matrix.diagonal d) i (σ i) =
        (∏ i : Fin n, d i) * (spechtChar p σ * ∏ i : Fin n, A i (σ i)) := by
    intro σ
    simp only [Matrix.mul_diagonal, Finset.prod_mul_distrib, Equiv.prod_comp σ d]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- Congruence by a diagonal matrix scales `normImmanant p A` by `∏ i, d i * star (d i)`. -/
theorem normImmanant_diagonal_mul_mul_diagonal {n : ℕ} (p : Nat.Partition n) (d : Fin n → ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    normImmanant p (Matrix.diagonal d * A * Matrix.diagonal (star d)) =
      (∏ i : Fin n, d i * star (d i)) * normImmanant p A := by
  rw [normImmanant_mul_diagonal, normImmanant_diagonal_mul, ← mul_assoc, ← Finset.prod_mul_distrib]
  simp only [Pi.star_apply, mul_comm]

/-- Left multiplication by a diagonal matrix scales `A.permanent` by `∏ i, d i`. -/
theorem permanent_diagonal_mul {n : ℕ} (d : Fin n → ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (Matrix.diagonal d * A).permanent = (∏ i : Fin n, d i) * A.permanent := by
  simpa [normImmanant_indiscrete] using
    normImmanant_diagonal_mul (Nat.Partition.indiscrete n) d A

/-- Right multiplication by a diagonal matrix scales `A.permanent` by `∏ i, d i`. -/
theorem permanent_mul_diagonal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ) :
    (A * Matrix.diagonal d).permanent = (∏ i : Fin n, d i) * A.permanent := by
  simpa [normImmanant_indiscrete] using
    normImmanant_mul_diagonal (Nat.Partition.indiscrete n) A d

/-- Congruence by a diagonal matrix scales `A.permanent` by `∏ i, d i * star (d i)`. -/
theorem permanent_diagonal_mul_mul_diagonal {n : ℕ} (d : Fin n → ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (Matrix.diagonal d * A * Matrix.diagonal (star d)).permanent =
      (∏ i : Fin n, d i * star (d i)) * A.permanent := by
  simpa [normImmanant_indiscrete] using
    normImmanant_diagonal_mul_mul_diagonal (Nat.Partition.indiscrete n) d A

/-- If a row of `A` vanishes identically, then `normImmanant p A = 0`. -/
theorem normImmanant_eq_zero_of_row_eq_zero {n : ℕ} (p : Nat.Partition n)
    {A : Matrix (Fin n) (Fin n) ℂ} {i : Fin n} (hi : ∀ j : Fin n, A i j = 0) :
    normImmanant p A = 0 := by
  unfold normImmanant
  have hprod : ∀ σ : Equiv.Perm (Fin n), (∏ k : Fin n, A k (σ k)) = 0 := fun σ =>
    Finset.prod_eq_zero (Finset.mem_univ i) (hi (σ i))
  simp [hprod]

/-- If a row of `A` vanishes identically, then `A.permanent = 0`. -/
theorem permanent_eq_zero_of_row_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} {i : Fin n}
    (hi : ∀ j : Fin n, A i j = 0) :
    A.permanent = 0 := by
  simpa [normImmanant_indiscrete] using
    normImmanant_eq_zero_of_row_eq_zero (Nat.Partition.indiscrete n) hi

/-- In a positive semidefinite complex matrix, a zero diagonal entry forces the entire column to
vanish. -/
theorem posSemidef_col_eq_zero_of_diag_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) {i : Fin n} (hi : A i i = 0) :
    ∀ j : Fin n, A j i = 0 := by
  have hquad : star (Pi.single i (1 : ℂ)) ⬝ᵥ A *ᵥ Pi.single i (1 : ℂ) = 0 := by
    simp [Matrix.mulVec_single, hi]
  have hmul : A *ᵥ Pi.single i (1 : ℂ) = 0 := hA.dotProduct_mulVec_zero_iff.mp hquad
  intro j
  simpa [Matrix.mulVec_single] using congrFun hmul j

/-- In a positive semidefinite complex matrix, a zero diagonal entry forces the entire row to
vanish. -/
theorem posSemidef_row_eq_zero_of_diag_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) {i : Fin n} (hi : A i i = 0) :
    ∀ j : Fin n, A i j = 0 := by
  intro j
  have hcol : A j i = 0 := posSemidef_col_eq_zero_of_diag_eq_zero hA hi j
  have hherm : star (A j i) = A i j := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.isHermitian.eq i) j
  rw [← hherm, hcol, star_zero]

/-- If a positive semidefinite complex matrix has a zero diagonal entry, then every normalized
immanant vanishes. -/
theorem normImmanant_eq_zero_of_posSemidef_diag_eq_zero {n : ℕ} (p : Nat.Partition n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) {i : Fin n} (hi : A i i = 0) :
    normImmanant p A = 0 :=
  normImmanant_eq_zero_of_row_eq_zero p (posSemidef_row_eq_zero_of_diag_eq_zero hA hi)

/-- If a positive semidefinite complex matrix has a zero diagonal entry, then its permanent
vanishes. -/
theorem permanent_eq_zero_of_posSemidef_diag_eq_zero {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) {i : Fin n} (hi : A i i = 0) :
    A.permanent = 0 :=
  permanent_eq_zero_of_row_eq_zero (posSemidef_row_eq_zero_of_diag_eq_zero hA hi)

/-- Reduction of a positive semidefinite matrix with nonzero diagonal entries to a positive
semidefinite correlation matrix. -/
theorem psd_reduction_to_corr {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosSemidef) (hdiag : ∀ i : Fin n, A i i ≠ 0) :
    ∃ (B : Matrix (Fin n) (Fin n) ℂ) (c : ℝ),
      B.PosSemidef ∧ (∀ i : Fin n, B i i = 1) ∧ 0 < c ∧
        (∀ p : Nat.Partition n, normImmanant p A = (c : ℂ) * normImmanant p B) ∧
        A.permanent = (c : ℂ) * B.permanent := by
  have hre_pos : ∀ i : Fin n, 0 < (A i i).re := by
    intro i
    have hnn : 0 ≤ A i i := hA.diag_nonneg
    have hre_nn : 0 ≤ (A i i).re := (Complex.nonneg_iff.mp hnn).1
    have him : (A i i).im = 0 := (Complex.nonneg_iff.mp hnn).2.symm
    refine lt_of_le_of_ne hre_nn ?_
    intro hzero
    exact hdiag i (Complex.ext hzero.symm him)
  have hdiag_eq : ∀ i : Fin n, A i i = ((A i i).re : ℂ) := fun i =>
    Complex.eq_re_of_ofReal_le (r := 0) (by simpa using hA.diag_nonneg (i := i))
  let r : Fin n → ℝ := fun i => Real.sqrt (A i i).re
  have hr_pos : ∀ i : Fin n, 0 < r i := fun i => Real.sqrt_pos.mpr (hre_pos i)
  have hr_ne : ∀ i : Fin n, r i ≠ 0 := fun i => (hr_pos i).ne'
  have hr_sq : ∀ i : Fin n, r i * r i = (A i i).re := fun i =>
    Real.mul_self_sqrt (hre_pos i).le
  let d : Fin n → ℂ := fun i => (r i : ℂ)
  let dInv : Fin n → ℂ := fun i => (((r i)⁻¹ : ℝ) : ℂ)
  let B : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal dInv * A * Matrix.diagonal (star dInv)
  let c : ℝ := ∏ i : Fin n, (A i i).re
  have hB_psd : B.PosSemidef := by
    have hstar : Matrix.diagonal (star dInv) = (Matrix.diagonal dInv)ᴴ := by
      simp [Matrix.diagonal_conjTranspose]
    have hBeq : B = Matrix.diagonal dInv * A * (Matrix.diagonal dInv)ᴴ :=
      congrArg (Matrix.diagonal dInv * A * ·) hstar
    rw [hBeq]
    exact hA.mul_mul_conjTranspose_same (Matrix.diagonal dInv)
  have hB_diag : ∀ i : Fin n, B i i = 1 := by
    intro i
    simp only [B, Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.star_apply, dInv,
      Complex.star_def, Complex.conj_ofReal]
    rw [hdiag_eq i, ← hr_sq i]
    push_cast
    have hri : (r i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr_ne i)
    field_simp [hri]
  have hc_pos : 0 < c := Finset.prod_pos fun i _ => hre_pos i
  have hA_eq : Matrix.diagonal d * B * Matrix.diagonal (star d) = A := by
    have hdd : Matrix.diagonal d * Matrix.diagonal dInv = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      have hfun : (fun i => d i * dInv i) = fun _ => (1 : ℂ) := by
        ext i
        have hri : (r i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr_ne i)
        simp [d, dInv, mul_inv_cancel₀ hri]
      rw [hfun, Matrix.diagonal_one]
    have hdd_star : Matrix.diagonal (star dInv) * Matrix.diagonal (star d) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      have hfun : (fun i => star dInv i * star d i) = fun _ => (1 : ℂ) := by
        ext i
        have hri : (r i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr_ne i)
        simp [d, dInv, inv_mul_cancel₀ hri]
      rw [hfun, Matrix.diagonal_one]
    calc
      Matrix.diagonal d * B * Matrix.diagonal (star d)
          = (Matrix.diagonal d * Matrix.diagonal dInv) * A *
              (Matrix.diagonal (star dInv) * Matrix.diagonal (star d)) := by
            simp only [B, Matrix.mul_assoc]
      _ = A := by rw [hdd, hdd_star, Matrix.one_mul, Matrix.mul_one]
  have hprod_d : (∏ i : Fin n, d i * star (d i)) = (c : ℂ) := by
    simp only [c]
    push_cast
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [d, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, hr_sq i]
  have himm : ∀ p : Nat.Partition n, normImmanant p A = (c : ℂ) * normImmanant p B := by
    intro p
    rw [← hA_eq, normImmanant_diagonal_mul_mul_diagonal, hprod_d]
  refine ⟨B, c, hB_psd, hB_diag, hc_pos, himm, ?_⟩
  simpa [normImmanant_indiscrete] using himm (Nat.Partition.indiscrete n)

end Lieb
