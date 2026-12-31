/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.Transfer.Irreducible.Periodic
public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.CanonicalForm.Periodic.CyclicSectors.CyclicSectorDecomposition
public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.Transfer.Irreducible.UnitaryGauge
public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.Transfer.Spectrum.MPVOverlapTrace

/-!
# Periodic overlap dichotomy: cyclic-sector setup

This module contains the cyclic-sector setup used throughout the periodic
overlap argument, together with the non-repetition input from Lemma bdcf
of arXiv:1708.00029.

## Main declarations

* `IsCyclicSectorDecomp`
* `exists_cyclic_sector_decomp_with_letter_and_isometry_after_blocking_of_isPeriodic`
* `primitive_and_irreducible_sectorBlocks_of_cyclicDecomp`
* `exists_offDiag_eigenvector_of_gaugePhase_cast_left`

## References

* De las Cuevas, Cirac, Schuch, Perez-Garcia,
  *Irreducible forms of Matrix Product States: Theory and Applications*,
  arXiv:1708.00029, Appendix A.

## The period of a tensor is at most its bond dimension

A tensor of period \(m\) has \(m\) nonzero cyclic sectors resolving the identity on its
\(D\)-dimensional bond space. The sector dimensions sum to \(D\), so \(m\le D\).
This sharpens the dimension count on the transfer operator's matrix space, which gives
only \(m\le D^2\).

### Main result

* `MPSTensor.IsPeriodic.period_le_bondDim` — the linear bound on the period.

### References

* arXiv:1708.00029, Lemma `lem:bdcf`, for the cyclic-sector decomposition.
* arXiv:quant-ph/0608197, Theorem 5, for the cyclic projections and the vanishing of the
  periodic vector at lengths not divisible by the period.
-/

@[expose] public section

open MPTensor

section

open scoped Matrix BigOperators ComplexOrder InnerProductSpace
open Filter Matrix

namespace MPSTensor

variable {α : Type*} [Fintype α] {D : ℕ}

/-- The blocks form a **cyclic sector decomposition** of the blocked tensor
$A^{[m]}$, witnessed by orthogonal projections $P_k$ that are fixed by the
blocked adjoint transfer map and therefore commute with every blocked letter at
the **same** index:
$P_k (A^{[m]})^i = (A^{[m]})^i P_k$.

The projections arise from the peripheral spectrum of the original (unblocked)
transfer map, with the shifted relation
$\mathcal E^\dagger(P_{k+1}) = P_k$.  In the
off-diagonal convention of arXiv:1708.00029, Appendix A, the displayed blocks
satisfy $A^i = \sum_u P_u A^i P_{u+1}$ and the same adjoint transfer map is
written $\mathcal E^*$, with source labels satisfying
$\mathcal E^*(P_u) = P_{u+1}$.  The two
conventions agree after inverse cyclic reindexing: $P_k$ corresponds to the
source projection with index $-k$ modulo the period.  After blocking by the
period $m$, the blocked transfer map $\mathcal E^m$ fixes every $P_k$, so
$P_k (A^{[m]})^i = (A^{[m]})^i P_k$ for every blocked letter.

The per-sector trace relation
$V^{(N)}(C_k)_\sigma = \operatorname{tr}(P_k (A^{[m]})^\sigma)$
ties each compressed sector block $C_k$ back to the projection $P_k$.

The decomposition also carries per-sector $*$-algebra isomorphisms $\varphi_k$
from the compressed matrix algebra to the corner $P_k M_D(\mathbb C) P_k$,
which are multiplicative and
adjoint-preserving, together with the intertwining identity relating the
compressed adjoint transfer map to the sector adjoint transfer map on the
corner of $P_k$.
These isomorphisms identify the corner dynamics with the compressed matrix
algebras, so irreducibility and primitivity may be transferred through the
corner representation.  The underlying linear maps are isometries for the
canonical inner products; the support isometries record this property where
needed. -/
def IsCyclicSectorDecompWith {m : ℕ} [NeZero m] (A : MPTensor α (Fin D))
    {dim : Fin m → ℕ}
    (blocks : (k : Fin m) → MPTensor (Fin m → α) (Fin (dim k)))
    (P : Fin m → Matrix (Fin D) (Fin D) ℂ)
    (φ : (k : Fin m) →
      Matrix (Fin (dim k)) (Fin (dim k)) ℂ ≃ₗ[ℂ] cornerSubmodule (P k)) : Prop :=
  (∀ k, IsOrthogonalProjection (P k)) ∧
    (∑ k : Fin m, P k = 1) ∧
    (∀ k, Kraus.transferMap (ι := α) (n := Fin D) (fun i => (A i)ᴴ) (P (k + 1)) = P k) ∧
    (∀ k (i : Fin m → α),
      P k * (Kraus.block A m) i = (Kraus.block A m) i * P k) ∧
    (∀ k (N : ℕ) (σ : Fin N → (Fin m → α)),
      mpv (blocks k) σ = (P k * Kraus.evalWord (Kraus.block A m) (List.ofFn σ)).trace) ∧
    (∀ k (X : Matrix (Fin (dim k)) (Fin (dim k)) ℂ),
      (φ k (Kraus.transferMap (ι := (Fin m → α)) (n := Fin (dim k))
          (fun i => (blocks k i)ᴴ) X)).val =
        Kraus.transferMap (ι := (Fin m → α)) (n := Fin D)
          (fun i => (P k * Kraus.block A m i)ᴴ) ((φ k X).val)) ∧
    (∀ k (X Y : Matrix (Fin (dim k)) (Fin (dim k)) ℂ),
      (φ k (X * Y)).val = (φ k X).val * (φ k Y).val) ∧
    (∀ k (X : Matrix (Fin (dim k)) (Fin (dim k)) ℂ),
      (φ k Xᴴ).val = ((φ k X).val)ᴴ)

/-- A cyclic-sector decomposition with existentially quantified projectors and
corner identifications. Use `IsCyclicSectorDecompWith` when the particular
projectors and corner maps are part of the surrounding statement. -/
def IsCyclicSectorDecomp {m : ℕ} [NeZero m] (A : MPTensor α (Fin D))
    {dim : Fin m → ℕ}
    (blocks : (k : Fin m) → MPTensor (Fin m → α) (Fin (dim k))) : Prop :=
  ∃ (P : Fin m → Matrix (Fin D) (Fin D) ℂ)
    (φ : (k : Fin m) →
      Matrix (Fin (dim k)) (Fin (dim k)) ℂ ≃ₗ[ℂ] cornerSubmodule (P k)),
    IsCyclicSectorDecompWith A blocks P φ

/-- The single-site off-diagonal grading carried by a cyclic sector decomposition:
each one-site tensor matrix carries the cyclic projection index `k` to `k + 1`,
P_{k+1} · A^i = A^i · P_k.  This is the single-site shift for tensor matrices in
arXiv:1708.00029, eq:Aoffdiag, in inverse-indexed form; the later eq:Auprop only defines the
sector letters \(A_u^i = P_u A^i P_{u+1}\).  The relation used here is obtained
from the cyclic relation 𝓔^*(P_{k+1}) = P_k stored in `IsCyclicSectorDecomp`. -/
theorem IsCyclicSectorDecomp.offDiag_shift {m : ℕ} [NeZero m]
    {A : MPTensor α (Fin D)} (hP : IsPeriodic m A) {dim : Fin m → ℕ}
    {blocks : (k : Fin m) → MPTensor (Fin m → α) (Fin (dim k))}
    (hCyclic : IsCyclicSectorDecomp A blocks)
    (k : Fin m) (i : α) :
    ∃ P : Fin m → Matrix (Fin D) (Fin D) ℂ,
      (∀ l, IsOrthogonalProjection (P l)) ∧ (∑ l : Fin m, P l = 1) ∧
        P (k + 1) * A i = A i * P k := by
  obtain ⟨P, _φ, hPproj, hPsum, hShift, _⟩ := hCyclic
  exact ⟨P, hPproj, hPsum,
    offDiag_shift_of_adjoint_cyclic_shift A hP.leftCanonical hPproj hShift k i⟩

/-- The off-diagonal reconstruction A^i = ∑_u P_{u+1} · A^i · P_u carried by a
cyclic sector decomposition (arXiv:1708.00029, eq:Aoffdiag), graded by the cyclic
projections stored in `IsCyclicSectorDecomp`. -/
theorem IsCyclicSectorDecomp.eq_sum_offDiag {m : ℕ} [NeZero m]
    {A : MPTensor α (Fin D)} (hP : IsPeriodic m A) {dim : Fin m → ℕ}
    {blocks : (k : Fin m) → MPTensor (Fin m → α) (Fin (dim k))}
    (hCyclic : IsCyclicSectorDecomp A blocks)
    (i : α) :
    ∃ P : Fin m → Matrix (Fin D) (Fin D) ℂ,
      (∀ l, IsOrthogonalProjection (P l)) ∧ (∑ l : Fin m, P l = 1) ∧
        A i = ∑ u : Fin m, P (u + 1) * A i * P u := by
  obtain ⟨P, _φ, hPproj, hPsum, hShift, _⟩ := hCyclic
  exact ⟨P, hPproj, hPsum,
    eq_sum_offDiag_of_adjoint_cyclic_shift A hP.leftCanonical hPproj hPsum hShift i⟩

/-- The next cyclic index modulo a positive period. -/
def cyclicNextOfPos {m : ℕ} (hm : 0 < m) (k : Fin m) : Fin m :=
  ⟨(k.val + 1) % m, Nat.mod_lt _ hm⟩

/-- A periodic tensor of period `m`, after blocking by `m`, admits a cyclic-sector
decomposition with support isometries, whose compression maps send each sector
letter to the corresponding ambient corner.

Source: arXiv:1708.00029, Lemma bdcf, lines 404--423, and eq. Cu. This theorem
records the existence of the cyclic projectors and corner blocks
C_u = P_u A^{(m)}. The blocks are left-canonical, reproduce the blocked tensor's
MPV family, satisfy the cyclic-sector relations, have nonzero bond dimensions,
and obey the corner-letter identity. The normality and non-repetition
conclusions of Lemma bdcf are stated separately below, for example in
`sectorBlocked_isNormal_of_isPeriodic` and
`not_gaugePhaseEquiv_of_orthogonal_cyclicSector_traces`. -/
theorem exists_cyclic_sector_decomp_with_letter_and_isometry_after_blocking_of_isPeriodic
    (A : MPTensor α (Fin D)) {m : ℕ}
    (hP : IsPeriodic m A) :
    ∃ (dim : Fin m → ℕ) (blocks : (k : Fin m) → MPTensor (Fin m → α) (Fin (dim k)))
      (P : Fin m → MatrixAlg D)
      (φ : (k : Fin m) →
        Matrix (Fin (dim k)) (Fin (dim k)) ℂ ≃ₗ[ℂ] cornerSubmodule (P k))
      (V : (k : Fin m) → Matrix (Fin D) (Fin (dim k)) ℂ),
      (∀ k, ∑ i : (Fin m → α), (blocks k i)ᴴ * blocks k i = 1) ∧
      SameMPV₂ (Kraus.block A m) (toTensorFromBlocks (μ := fun _ => 1) blocks) ∧
      (∀ k, IsOrthogonalProjection (P k)) ∧
      (∑ k : Fin m, P k = 1) ∧
      (∀ k,
        Kraus.transferMap (ι := α) (n := Fin D) (fun i => (A i)ᴴ)
          (P (cyclicNextOfPos hP.period_pos k)) = P k) ∧
      (∀ k (i : Fin m → α),
        P k * (Kraus.block A m) i = (Kraus.block A m) i * P k) ∧
      (∀ k (N : ℕ) (σ : Fin N → (Fin m → α)),
        mpv (blocks k) σ = (P k * Kraus.evalWord (Kraus.block A m) (List.ofFn σ)).trace) ∧
      (∀ k (X : Matrix (Fin (dim k)) (Fin (dim k)) ℂ),
        (φ k (Kraus.transferMap (ι := (Fin m → α)) (n := Fin (dim k))
            (fun i => (blocks k i)ᴴ) X)).val =
          Kraus.transferMap (ι := (Fin m → α)) (n := Fin D)
            (fun i => (P k * Kraus.block A m i)ᴴ) ((φ k X).val)) ∧
      (∀ k (X Y : Matrix (Fin (dim k)) (Fin (dim k)) ℂ),
        (φ k (X * Y)).val = (φ k X).val * (φ k Y).val) ∧
      (∀ k (X : Matrix (Fin (dim k)) (Fin (dim k)) ℂ),
        (φ k Xᴴ).val = ((φ k X).val)ᴴ) ∧
      (∀ k, dim k ≠ 0) ∧
      (∀ k (i : Fin m → α),
        (φ k (blocks k i)).val = P k * (Kraus.block A m) i * P k) ∧
      (∀ k, (V k)ᴴ * V k = 1) ∧
      (∀ k, V k * (V k)ᴴ = P k) ∧
      (∀ k (X : Matrix (Fin (dim k)) (Fin (dim k)) ℂ),
        (φ k X).val = V k * X * (V k)ᴴ) := by
  have : NeZero D := ⟨hP.bondDim_ne_zero⟩
  let : NeZero m := ⟨Nat.ne_of_gt hP.period_pos⟩
  obtain ⟨K, h_unitalK, hIrrK, ρ, hρ_pd, h_adjfix, rfl⟩ :=
    conjTranspose_kraus_setup A hP.leftCanonical hP.irreducible
  obtain ⟨ω, hωprim⟩ := hP.primitiveRoot
  have hM : (1 : Matrix (Fin D) (Fin D) ℂ).PosDef := Matrix.PosDef.one
  let : NormedAddCommGroup (Matrix (Fin D) (Fin D) ℂ) :=
    Matrix.toMatrixNormedAddCommGroup (Fin D) (n := Fin D) (𝕜 := ℂ) 1 hM
  let : SeminormedAddCommGroup (Matrix (Fin D) (Fin D) ℂ) :=
    Matrix.toMatrixSeminormedAddCommGroup (Fin D) (n := Fin D) (𝕜 := ℂ) 1 hM.posSemidef
  let : InnerProductSpace ℂ (Matrix (Fin D) (Fin D) ℂ) :=
    Matrix.toMatrixInnerProductSpace (Fin D) (n := Fin D) (𝕜 := ℂ) 1 hM.posSemidef
  have hAdj :
      Kraus.transferMap (ι := α) (n := Fin D) (fun i => (A i)ᴴ) =
        (Kraus.transferMap (ι := α) (n := Fin D) A).adjoint := by
    simpa using Kraus.mapLM_conjTranspose_eq_adjoint (K := A)
  have hperiph_roots :
      peripheralEigenvalues (Kraus.transferMap (ι := α) (n := Fin D) (fun i => (A i)ᴴ)) =
        {μ : ℂ | μ ^ m = 1} := by
    ext μ
    constructor
    · intro hμ
      have hEigAdj :
          Module.End.HasEigenvalue ((Kraus.transferMap (ι := α) (n := Fin D) A).adjoint) μ := by
        simpa [hAdj] using hμ.1
      have hEig :
          Module.End.HasEigenvalue (Kraus.transferMap (ι := α) (n := Fin D) A) (star μ) :=
        (Module.End.hasEigenvalue_adjoint_iff
          (E := Kraus.transferMap (ι := α) (n := Fin D) A) (μ := star μ)).2 <| by
            simpa [star_star] using hEigAdj
      have hNorm : ‖star μ‖ = 1 := by
        simpa [norm_star] using hμ.2
      have hStarMem :
          star μ ∈ peripheralEigenvalues (Kraus.transferMap (ι := α) (n := Fin D) A) :=
        ⟨hEig, hNorm⟩
      have hpowStar : (star μ) ^ m = 1 := by
        simpa [hP.peripheral_eq] using hStarMem
      have hpow : μ ^ m = 1 := by
        have := congrArg star hpowStar
        simpa using this
      exact hpow
    · intro hμ
      have hpowStar : (star μ) ^ m = 1 := by
        have := congrArg star hμ
        simpa using this
      have hStarMem :
          star μ ∈ peripheralEigenvalues (Kraus.transferMap (ι := α) (n := Fin D) A) := by
        simpa [hP.peripheral_eq] using hpowStar
      have hEigAdj :
          Module.End.HasEigenvalue ((Kraus.transferMap (ι := α) (n := Fin D) A).adjoint) μ := by
          simpa [star_star] using
            (Module.End.hasEigenvalue_adjoint_iff
              (E := Kraus.transferMap (ι := α) (n := Fin D) A) (μ := star μ)).1 hStarMem.1
      have hNorm : ‖μ‖ = 1 := by
        simpa [norm_star] using hStarMem.2
      exact ⟨by simpa [hAdj] using hEigAdj, hNorm⟩
  have hperiph_range :
      peripheralEigenvalues (Kraus.transferMap (ι := α) (n := Fin D) (fun i => (A i)ᴴ)) =
        Set.range (fun j : Fin m => ω ^ (j : ℕ)) := by
    ext μ
    constructor
    · intro hμ
      have hpow : μ ^ m = 1 := by
        simpa [hperiph_roots] using hμ
      obtain ⟨i, hi, hωi⟩ := hωprim.eq_pow_of_pow_eq_one hpow
      exact ⟨⟨i, hi⟩, by simpa using hωi⟩
    · rintro ⟨j, rfl⟩
      have hpow : (ω ^ (j : ℕ)) ^ m = 1 := by
        calc
          (ω ^ (j : ℕ)) ^ m = ω ^ ((j : ℕ) * m) := by rw [pow_mul]
          _ = ω ^ (m * (j : ℕ)) := by rw [Nat.mul_comm]
          _ = (ω ^ m) ^ (j : ℕ) := by rw [pow_mul]
          _ = 1 := by simp [hωprim.pow_eq_one]
      simpa [hperiph_roots] using hpow
  obtain ⟨dim, blocks, P, φ, V, hLC, hMPV, hPproj, hPsum, hCyclic, hComm, hTrace,
    hIntertwine, hMul, hStar, hLetter, hV_iso, hV_range, hEmbed, hNondeg⟩ :=
    exists_cyclic_sector_decomp_after_blocking_with_letter_and_isometry
      A hP.leftCanonical hP.irreducible ρ hρ_pd h_adjfix hIrrK hωprim hperiph_range
  have hCyclic' :
      ∀ k,
        Kraus.transferMap (ι := α) (n := Fin D) (fun i => (A i)ᴴ)
          (P (cyclicNextOfPos hP.period_pos k)) = P k := by
    intro k
    simpa [cyclicNextOfPos, Fin.add_def] using hCyclic k
  exact ⟨dim, blocks, P, φ, V, hLC, hMPV, hPproj, hPsum, hCyclic', hComm, hTrace,
    hIntertwine, hMul, hStar, hNondeg, hLetter, hV_iso, hV_range, hEmbed⟩

/-- A periodic tensor of period `m`, after blocking by `m`, admits a cyclic-sector
decomposition whose compression maps send each sector letter to the
corresponding ambient corner.

This is the projection of
`exists_cyclic_sector_decomp_with_letter_and_isometry_after_blocking_of_isPeriodic`
that forgets the support isometries. -/
theorem exists_cyclic_sector_decomp_with_letter_after_blocking_of_isPeriodic
    (A : MPTensor α (Fin D)) {m : ℕ}
    (hP : IsPeriodic m A) :
    ∃ (dim : Fin m → ℕ) (blocks : (k : Fin m) → MPTensor (Fin m → α) (Fin (dim k)))
      (P : Fin m → MatrixAlg D)
      (φ : (k : Fin m) →
        Matrix (Fin (dim k)) (Fin (dim k)) ℂ ≃ₗ[ℂ] cornerSubmodule (P k)),
      (∀ k, ∑ i : (Fin m → α), (blocks k i)ᴴ * blocks k i = 1) ∧
      SameMPV₂ (Kraus.block A m) (toTensorFromBlocks (μ := fun _ => 1) blocks) ∧
      (∀ k, IsOrthogonalProjection (P k)) ∧
      (∑ k : Fin m, P k = 1) ∧
      (∀ k,
        Kraus.transferMap (ι := α) (n := Fin D) (fun i => (A i)ᴴ)
          (P (cyclicNextOfPos hP.period_pos k)) = P k) ∧
      (∀ k (i : Fin m → α),
        P k * (Kraus.block A m) i = (Kraus.block A m) i * P k) ∧
      (∀ k (N : ℕ) (σ : Fin N → (Fin m → α)),
        mpv (blocks k) σ = (P k * Kraus.evalWord (Kraus.block A m) (List.ofFn σ)).trace) ∧
      (∀ k (X : Matrix (Fin (dim k)) (Fin (dim k)) ℂ),
        (φ k (Kraus.transferMap (ι := (Fin m → α)) (n := Fin (dim k))
            (fun i => (blocks k i)ᴴ) X)).val =
          Kraus.transferMap (ι := (Fin m → α)) (n := Fin D)
            (fun i => (P k * Kraus.block A m i)ᴴ) ((φ k X).val)) ∧
      (∀ k (X Y : Matrix (Fin (dim k)) (Fin (dim k)) ℂ),
        (φ k (X * Y)).val = (φ k X).val * (φ k Y).val) ∧
      (∀ k (X : Matrix (Fin (dim k)) (Fin (dim k)) ℂ),
        (φ k Xᴴ).val = ((φ k X).val)ᴴ) ∧
      (∀ k, dim k ≠ 0) ∧
      ∀ k (i : Fin m → α),
        (φ k (blocks k i)).val = P k * (Kraus.block A m) i * P k := by
  obtain ⟨dim, blocks, P, φ, _V, hLC, hMPV, hPproj, hPsum, hCyclic, hComm, hTrace,
    hIntertwine, hMul, hStar, hNondeg, hLetter, _hV_iso, _hV_range, _hEmbed⟩ :=
    exists_cyclic_sector_decomp_with_letter_and_isometry_after_blocking_of_isPeriodic A hP
  exact ⟨dim, blocks, P, φ, hLC, hMPV, hPproj, hPsum, hCyclic, hComm, hTrace,
    hIntertwine, hMul, hStar, hNondeg, hLetter⟩

/-- A periodic tensor of period `m`, after blocking by `m`, admits a cyclic
sector decomposition.

Source: arXiv:1708.00029, Lemma bdcf, lines 404--423. This theorem is the
projection of
`exists_cyclic_sector_decomp_with_letter_after_blocking_of_isPeriodic` that
forgets the explicit corner-letter identity. -/
theorem exists_cyclic_sector_decomp_after_blocking_of_isPeriodic
    (A : MPTensor α (Fin D)) {m : ℕ} [NeZero m]
    (hP : IsPeriodic m A) :
    ∃ (dim : Fin m → ℕ) (blocks : (k : Fin m) → MPTensor (Fin m → α) (Fin (dim k))),
      (∀ k, ∑ i : (Fin m → α), (blocks k i)ᴴ * blocks k i = 1) ∧
      SameMPV₂ (Kraus.block A m) (toTensorFromBlocks (μ := fun _ => 1) blocks) ∧
      IsCyclicSectorDecomp A blocks ∧
      (∀ k, dim k ≠ 0) := by
  obtain ⟨dim, blocks, P, φ, hLC, hMPV, hPproj, hPsum, hCyclic, hComm, hTrace,
    hIntertwine, hMul, hStar, hNondeg, _hLetter⟩ :=
    exists_cyclic_sector_decomp_with_letter_after_blocking_of_isPeriodic A hP
  have hCyclic' :
      ∀ k, Kraus.transferMap (ι := α) (n := Fin D) (fun i => (A i)ᴴ) (P (k + 1)) = P k := by
    intro k
    simpa [cyclicNextOfPos, Fin.add_def] using hCyclic k
  exact ⟨dim, blocks, hLC, hMPV,
    ⟨P, φ, hPproj, hPsum, hCyclic', hComm, hTrace, hIntertwine, hMul, hStar⟩,
    hNondeg⟩

/-- Corner primitivity and irreducibility for a cyclic sector.

This isolates the channel-level input behind
`primitive_and_irreducible_sectorBlocks_of_cyclicDecomp`: on each cyclic corner,
the `m`-step adjoint transfer map is primitive and irreducible. The later
compression identification converts these corner statements into the
corresponding statements for the compressed sector tensor. -/
private lemma cornerRestriction_primitive_and_irreducible_of_cyclicDecomp
    (A : MPTensor α (Fin D)) {m : ℕ} [NeZero m]
    (hP : IsPeriodic m A)
    {dim : Fin m → ℕ}
    (blocks :
      (k : Fin m) → MPTensor (Fin m → α) (Fin (dim k)))
    (_hBlocks_lc :
      ∀ k, ∑ i : (Fin m → α),
        (blocks k i)ᴴ * blocks k i = 1)
    (_hBlocks_mpv :
      SameMPV₂ (Kraus.block A m)
        (toTensorFromBlocks (μ := fun _ => 1) blocks))
    {P : Fin m → MatrixAlg D}
    (hPproj : ∀ k, IsOrthogonalProjection (P k))
    (hPsum : ∑ k : Fin m, P k = 1)
    (hCyclic :
      ∀ k, Kraus.transferMap (ι := α) (n := Fin D) (fun i => (A i)ᴴ) (P (k + 1)) = P k)
    (_hComm :
      ∀ k (i : Fin m → α),
        P k * (Kraus.block A m) i = (Kraus.block A m) i * P k)
    (_hTrace :
      ∀ k (N : ℕ) (σ : Fin N → (Fin m → α)),
        mpv (blocks k) σ = (P k * Kraus.evalWord (Kraus.block A m) (List.ofFn σ)).trace)
    (u : Fin m) (_hNonzero : dim u ≠ 0) :
    ∃ hInv :
        PreservesCorner (P u)
          ((Kraus.transferMap (ι := α) (n := Fin D) (fun i => (A i)ᴴ)) ^ m),
      _root_.IsPrimitive
        (cornerRestriction (P u)
          ((Kraus.transferMap (ι := α) (n := Fin D) (fun i => (A i)ᴴ)) ^ m) hInv) ∧
      IsIrreducibleOnCorner (P u)
        ((Kraus.transferMap (ι := α) (n := Fin D) (fun i => (A i)ᴴ)) ^ m) := by
  have : NeZero D := ⟨hP.bondDim_ne_zero⟩
  let T : MatrixEnd D := Kraus.transferMap (ι := α) (n := Fin D) (fun i => (A i)ᴴ)
  have hTP : ∑ i : α, (A i)ᴴ * A i = 1 := hP.leftCanonical
  have hMulLeft := cyclic_projection_mul_left (A := A) (m := m) hTP P hPproj hCyclic
  have hMulRight := cyclic_projection_mul_right (A := A) (m := m) hTP P hPproj hCyclic
  obtain ⟨ω, hωprim⟩ := hP.primitiveRoot
  have hM : (1 : MatrixAlg D).PosDef := Matrix.PosDef.one
  let : NormedAddCommGroup (MatrixAlg D) :=
    Matrix.toMatrixNormedAddCommGroup (Fin D) (n := Fin D) (𝕜 := ℂ) 1 hM
  let : SeminormedAddCommGroup (MatrixAlg D) :=
    Matrix.toMatrixSeminormedAddCommGroup (Fin D) (n := Fin D) (𝕜 := ℂ) 1 hM.posSemidef
  let : InnerProductSpace ℂ (MatrixAlg D) :=
    Matrix.toMatrixInnerProductSpace (Fin D) (n := Fin D) (𝕜 := ℂ) 1 hM.posSemidef
  have hAdj :
      T = (Kraus.transferMap (ι := α) (n := Fin D) A).adjoint := by
    simpa [T] using Kraus.mapLM_conjTranspose_eq_adjoint (K := A)
  have hperiph_roots : peripheralEigenvalues T = {μ : ℂ | μ ^ m = 1} := by
    ext μ
    constructor
    · intro hμ
      have hEigAdj :
          Module.End.HasEigenvalue ((Kraus.transferMap (ι := α) (n := Fin D) A).adjoint) μ := by
        simpa [hAdj] using hμ.1
      have hEig :
          Module.End.HasEigenvalue (Kraus.transferMap (ι := α) (n := Fin D) A) (star μ) :=
        (Module.End.hasEigenvalue_adjoint_iff
          (E := Kraus.transferMap (ι := α) (n := Fin D) A) (μ := star μ)).2 <| by
            simpa [star_star] using hEigAdj
      have hNorm : ‖star μ‖ = 1 := by
        simpa [norm_star] using hμ.2
      have hStarMem :
          star μ ∈ peripheralEigenvalues (Kraus.transferMap (ι := α) (n := Fin D) A) :=
        ⟨hEig, hNorm⟩
      have hpowStar : (star μ) ^ m = 1 := by
        simpa [hP.peripheral_eq] using hStarMem
      have hpow : μ ^ m = 1 := by
        have := congrArg star hpowStar
        simpa using this
      exact hpow
    · intro hμ
      have hpowStar : (star μ) ^ m = 1 := by
        have := congrArg star hμ
        simpa using this
      have hStarMem :
          star μ ∈ peripheralEigenvalues (Kraus.transferMap (ι := α) (n := Fin D) A) := by
        simpa [hP.peripheral_eq] using hpowStar
      have hEigAdj :
          Module.End.HasEigenvalue ((Kraus.transferMap (ι := α) (n := Fin D) A).adjoint) μ := by
        simpa [star_star] using
          (Module.End.hasEigenvalue_adjoint_iff
            (E := Kraus.transferMap (ι := α) (n := Fin D) A) (μ := star μ)).1 hStarMem.1
      have hNorm : ‖μ‖ = 1 := by
        simpa [norm_star] using hStarMem.2
      exact ⟨by simpa [hAdj] using hEigAdj, hNorm⟩
  have hperiph_range : peripheralEigenvalues T = Set.range (fun j : Fin m => ω ^ (j : ℕ)) := by
    ext μ
    constructor
    · intro hμ
      have hpow : μ ^ m = 1 := by
        simpa [hperiph_roots] using hμ
      obtain ⟨i, hi, hωi⟩ := hωprim.eq_pow_of_pow_eq_one hpow
      exact ⟨⟨i, hi⟩, by simpa using hωi⟩
    · rintro ⟨j, rfl⟩
      have hpow : (ω ^ (j : ℕ)) ^ m = 1 := by
        calc
          (ω ^ (j : ℕ)) ^ m = ω ^ ((j : ℕ) * m) := by rw [pow_mul]
          _ = ω ^ (m * (j : ℕ)) := by rw [Nat.mul_comm]
          _ = (ω ^ m) ^ (j : ℕ) := by rw [pow_mul]
          _ = 1 := by simp [hωprim.pow_eq_one]
      simpa [hperiph_roots] using hpow
  have hPne : ∀ k, P k ≠ 0 :=
    cyclic_projection_ne_zero_of_sum_one (T := T) hPsum (by simpa [T] using hCyclic)
  let hInv : PreservesCorner (P u) (T ^ m) :=
    preserves_corner_pow_of_cyclic_decomp (T := T) P hPproj hPsum
      (by simpa [T] using hCyclic) hMulLeft hMulRight u
  have hCornerPrim :
      _root_.IsPrimitive (cornerRestriction (P u) (T ^ m) hInv) :=
    isPrimitive_restriction_of_cyclic_decomp (T := T)
      hωprim hperiph_range P hPproj hPsum (by simpa [T] using hCyclic)
      hMulLeft hMulRight hPne u
  have hIrr : IsIrreducibleMap T := by
    simpa [T] using
      Kraus.isIrreducibleMap_mapLM_conjTranspose A
        (Kraus.isIrreducibleMap_mapLM_of_isIrreducibleFamily A hP.irreducible)
  have hLift :=
    hLift_cyclicDecomp_mps
      (A := A) (m := m) hIrr hP.leftCanonical P hPproj hPsum hCyclic hMulLeft hMulRight
  have hCornerIrr : IsIrreducibleOnCorner (P u) (T ^ m) :=
    isIrreducible_restriction_of_cyclic_decomp (T := T)
      hIrr P hPproj hPsum (by simpa [T] using hCyclic) (by simpa [T] using hLift) u
  exact ⟨hInv, by simpa [T] using hCornerPrim, by simpa [T] using hCornerIrr⟩

/-- **Per-sector compressed-block comparison theorem.**

For a cyclic sector decomposition with per-sector ∗-algebra compression
equivalences φ k from the compressed matrix algebra to the corner of P k,
which are multiplicative, adjoint-preserving, and intertwine the compressed
adjoint transfer map with the restriction of the ambient adjoint transfer map
to that corner: primitivity and irreducibility on the corner of P u for the
ambient m-step adjoint transfer map transport along φ u to primitivity and
irreducibility of the compressed block `blocks u`. -/
private lemma compressedSector_adjointTransferMap_cornerBridge_of_cyclicDecomp
    (A : MPTensor α (Fin D)) {m : ℕ}
    {dim : Fin m → ℕ}
    (blocks :
      (k : Fin m) → MPTensor (Fin m → α) (Fin (dim k)))
    {P : Fin m → MatrixAlg D}
    {φ : (k : Fin m) →
      Matrix (Fin (dim k)) (Fin (dim k)) ℂ ≃ₗ[ℂ] cornerSubmodule (P k)}
    (hPproj : ∀ k, IsOrthogonalProjection (P k))
    (hIntertwine :
      ∀ k (X : Matrix (Fin (dim k)) (Fin (dim k)) ℂ),
        (φ k (Kraus.transferMap (ι := (Fin m → α)) (n := Fin (dim k))
            (fun i => (blocks k i)ᴴ) X)).val =
          Kraus.transferMap (ι := (Fin m → α)) (n := Fin D)
            (fun i => (P k * Kraus.block A m i)ᴴ) ((φ k X).val))
    (hMul :
      ∀ k (X Y : Matrix (Fin (dim k)) (Fin (dim k)) ℂ),
        (φ k (X * Y)).val = (φ k X).val * (φ k Y).val)
    (hStar :
      ∀ k (X : Matrix (Fin (dim k)) (Fin (dim k)) ℂ),
        (φ k Xᴴ).val = ((φ k X).val)ᴴ)
    (u : Fin m) (hNonzero : dim u ≠ 0)
    (hInv :
      PreservesCorner (P u)
        ((Kraus.transferMap (ι := α) (n := Fin D) (fun i => (A i)ᴴ)) ^ m))
    (hCornerPrim :
      _root_.IsPrimitive
        (cornerRestriction (P u)
          ((Kraus.transferMap (ι := α) (n := Fin D) (fun i => (A i)ᴴ)) ^ m) hInv))
    (hCornerIrr :
      IsIrreducibleOnCorner (P u)
        ((Kraus.transferMap (ι := α) (n := Fin D) (fun i => (A i)ᴴ)) ^ m)) :
    _root_.IsPrimitive
      (Kraus.transferMap (ι := (Fin m → α)) (n := Fin (dim u))
        (fun i => (blocks u i)ᴴ)) ∧
      IsIrreducibleMap
        (Kraus.transferMap (ι := (Fin m → α)) (n := Fin (dim u))
          (fun i => (blocks u i)ᴴ)) := by
  have : NeZero (dim u) := ⟨hNonzero⟩
  let T : MatrixEnd D :=
    (Kraus.transferMap (ι := α) (n := Fin D) (fun i => (A i)ᴴ)) ^ m
  have hT :
      Kraus.transferMap (ι := (Fin m → α)) (n := Fin D)
          (fun i => (Kraus.block A m i)ᴴ) =
        T := by
    ext X : 1
    exact transferMap_adjoint_blocked_eq_pow A m X
  exact
    compressedTensor_adjointTransferMap_cornerBridge
      (B := Kraus.block A m) (C := blocks u) (P := P u) (T := T) (φ := φ u)
      hT (hPproj u) (hIntertwine u) (hMul u) (hStar u)
      hInv hCornerPrim hCornerIrr

private lemma adjointTransferMap_primitive_and_irreducible_sectorBlock_of_cyclicDecomp
    (A : MPTensor α (Fin D)) {m : ℕ} [NeZero m]
    (hP : IsPeriodic m A)
    {dim : Fin m → ℕ}
    (blocks :
      (k : Fin m) → MPTensor (Fin m → α) (Fin (dim k)))
    (hBlocks_lc :
      ∀ k, ∑ i : (Fin m → α),
        (blocks k i)ᴴ * blocks k i = 1)
    (hBlocks_mpv :
      SameMPV₂ (Kraus.block A m)
        (toTensorFromBlocks (μ := fun _ => 1) blocks))
    (hCyclic : IsCyclicSectorDecomp A blocks)
    (u : Fin m) (hNonzero : dim u ≠ 0) :
    _root_.IsPrimitive
        (Kraus.transferMap (ι := (Fin m → α)) (n := Fin (dim u))
          (fun i => (blocks u i)ᴴ))
      ∧ IsIrreducibleMap
        (Kraus.transferMap (ι := (Fin m → α)) (n := Fin (dim u))
          (fun i => (blocks u i)ᴴ)) := by
  obtain ⟨P, φ, hPproj, hPsum, hCyclicP, hComm, hTrace, hIntertwine, hMul, hStar⟩ := hCyclic
  obtain ⟨hInv, hCornerPrim, hCornerIrr⟩ :=
    cornerRestriction_primitive_and_irreducible_of_cyclicDecomp
      A hP blocks hBlocks_lc hBlocks_mpv hPproj hPsum hCyclicP hComm hTrace u hNonzero
  exact
    compressedSector_adjointTransferMap_cornerBridge_of_cyclicDecomp
      A blocks (φ := φ) hPproj hIntertwine hMul hStar u hNonzero
      hInv hCornerPrim hCornerIrr

/-- **Structural step** for Case 3 of the source proposition
`equal-or-orthogonal-generalized` (arXiv:1708.00029):
each nonzero compressed sector block `blocks u` arising from a cyclic sector
decomposition of a periodic irreducible tensor has both a primitive transfer
map and is tensor-irreducible.

The proof first establishes primitivity and irreducibility for the m-step
adjoint transfer map restricted to the corner P_u, using the
cyclic-decomposition spectral argument. It then transports these corner-level
properties to the compressed block C_u through the compression equivalence
φ_u; irreducibility of the adjoint transfer map then gives
irreducibility of the ordinary transfer map.

This lemma is invoked by the Case 2 and Case 3 arguments of the periodic
overlap dichotomy. -/
lemma primitive_and_irreducible_sectorBlocks_of_cyclicDecomp
    (A : MPTensor α (Fin D)) {m : ℕ} [NeZero m]
    (hP : IsPeriodic m A)
    {dim : Fin m → ℕ}
    (blocks :
      (k : Fin m) → MPTensor (Fin m → α) (Fin (dim k)))
    (hBlocks_lc :
      ∀ k, ∑ i : (Fin m → α),
        (blocks k i)ᴴ * blocks k i = 1)
    (hBlocks_mpv :
      SameMPV₂ (Kraus.block A m)
        (toTensorFromBlocks (μ := fun _ => 1) blocks))
    (hCyclic : IsCyclicSectorDecomp A blocks)
    (u : Fin m) (hNonzero : dim u ≠ 0) :
    _root_.IsPrimitive
        (Kraus.transferMap (ι := (Fin m → α)) (n := Fin (dim u)) (blocks u))
      ∧ Kraus.IsIrreducibleFamily (blocks u) := by
  obtain ⟨hPrimAdj, hIrrAdj⟩ :=
    adjointTransferMap_primitive_and_irreducible_sectorBlock_of_cyclicDecomp
      A hP blocks hBlocks_lc hBlocks_mpv hCyclic u hNonzero
  have : NeZero (dim u) := ⟨hNonzero⟩
  have hM : (1 : Matrix (Fin (dim u)) (Fin (dim u)) ℂ).PosDef := by
    classical
    simpa only using (Matrix.PosDef.one (n := Fin (dim u)) (R := ℂ))
  let : NormedAddCommGroup (Matrix (Fin (dim u)) (Fin (dim u)) ℂ) :=
    Matrix.toMatrixNormedAddCommGroup (Fin (dim u)) (n := Fin (dim u)) (𝕜 := ℂ) 1 hM
  let : SeminormedAddCommGroup (Matrix (Fin (dim u)) (Fin (dim u)) ℂ) :=
    Matrix.toMatrixSeminormedAddCommGroup (Fin (dim u)) (n := Fin (dim u)) (𝕜 := ℂ) 1 hM.posSemidef
  let : InnerProductSpace ℂ (Matrix (Fin (dim u)) (Fin (dim u)) ℂ) :=
    Matrix.toMatrixInnerProductSpace (Fin (dim u)) (n := Fin (dim u)) (𝕜 := ℂ) 1 hM.posSemidef
  have hAdj :
      Kraus.transferMap (ι := (Fin m → α)) (n := Fin (dim u)) (fun i => (blocks u i)ᴴ) =
        (Kraus.transferMap (blocks u)).adjoint := by
    simpa only using
      (Kraus.mapLM_conjTranspose_eq_adjoint (K := blocks u))
  have hPrimAdj' :
      _root_.IsPrimitive
        ((Kraus.transferMap (blocks u)).adjoint) := by
    simpa only [hAdj] using hPrimAdj
  refine ⟨(IsPrimitive.adjoint_iff
    (E := Kraus.transferMap (blocks u))).1 hPrimAdj', ?_⟩
  exact Kraus.isIrreducibleFamily_of_isIrreducibleMap_mapLM (blocks u)
    ((Kraus.isIrreducibleMap_mapLM_conjTranspose_iff (blocks u)).mp hIrrAdj)

/-! ## Self-overlap (first paragraph of Appendix A) -/

/-- The self-overlap of a blocked tensor at length `N` is the self-overlap of
the original tensor at length `N * L`. -/
theorem mpvOverlap_block_self_eq
    (A : MPTensor α (Fin D)) (L N : ℕ) :
    mpvOverlap (α := (Fin L → α)) (Kraus.block A L)
        (Kraus.block A L) N =
      mpvOverlap (α := α) A A (N * L) := by
  rw [← trace_mixedMapLM_pow_eq_mpvOverlap
      (A := Kraus.block A L)
      (B := Kraus.block A L) N]
  rw [← trace_mixedMapLM_pow_eq_mpvOverlap (A := A) (B := A) (N * L)]
  simp [Kraus.mixedMapLM_self, Kraus.transferMap_block, pow_mul, Nat.mul_comm]

/-- A same-dimension gauge-phase equivalence between two compressed sector blocks
produces a nonzero off-diagonal eigenvector of the ambient blocked transfer map.

Source: arXiv:1708.00029, Lemma bdcf, lines 409--421.  The paper phrases this
step using a corner partial isometry.  For the spectral contradiction below, the
load-bearing datum is the resulting nonzero (u, v)-corner eigenvector of the
period transfer map.  We obtain that eigenvector as the product ρXᴴ, where ρ is
a positive fixed point of the first compressed transfer map and X is the gauge
matrix.  The rectangular support isometries then embed this coordinate
eigenvector into the two ambient corners. -/
private lemma exists_offDiag_eigenvector_of_gaugePhase_same_dim
    {β : Type*} [Fintype β] {D₀ : ℕ} [NeZero D₀]
    (C : MPTensor β (Fin D)) (Au Av : MPTensor β (Fin D₀))
    (hAu_left : IsLeftCanonical Au) (hAv_left : IsLeftCanonical Av)
    (hAv_irr : Kraus.IsIrreducibleFamily Av)
    {Pu Pv : MatrixAlg D}
    (hComm_u : ∀ i : β, Pu * C i = C i * Pu)
    (hComm_v : ∀ i : β, Pv * C i = C i * Pv)
    {Vu Vv : Matrix (Fin D) (Fin D₀) ℂ}
    (hVu_iso : Vuᴴ * Vu = 1) (hVv_iso : Vvᴴ * Vv = 1)
    (hVu_range : Vu * Vuᴴ = Pu) (hVv_range : Vv * Vvᴴ = Pv)
    (hLetter_u : ∀ i : β, Vu * Au i * Vuᴴ = Pu * C i * Pu)
    (hLetter_v : ∀ i : β, Vv * Av i * Vvᴴ = Pv * C i * Pv)
    (hGPE : GaugePhaseEquiv Au Av) :
    ∃ (U : MatrixAlg D) (ζ : ℂ), ‖ζ‖ = 1 ∧ U ≠ 0 ∧
      U = Pu * U * Pv ∧ Kraus.transferMap (ι := β) (n := Fin D) C U = ζ • U := by
  classical
  obtain ⟨X, η, hη_ne, hAv_eq⟩ := hGPE
  have hη_norm : ‖η‖ = 1 :=
    gaugePhase_scalar_norm_eq_one_of_leftCanonical_irreducible
      hAu_left hAv_left hAv_irr hη_ne hAv_eq
  obtain ⟨ρ, _hρ_psd, hρ_ne, hρ_fix⟩ :=
    Kraus.exists_posSemidef_fixedPoint Au hAu_left (NeZero.pos D₀)
  let Y : Matrix (Fin D₀) (Fin D₀) ℂ := ρ * X.valᴴ
  have hright_unit : X.valᴴ * X⁻¹.valᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, Units.inv_mul]
    simp
  have hright : X.valᴴ * (X.val)⁻¹ᴴ = 1 := by
    simpa [Units.val_inv_eq_inv_val] using hright_unit
  have hY_ne : Y ≠ 0 := by
    intro hY_zero
    apply hρ_ne
    have hcancel :=
      congr_arg (fun Z : Matrix (Fin D₀) (Fin D₀) ℂ => Z * X⁻¹.valᴴ) hY_zero
    simpa [Y, Matrix.mul_assoc, hright] using hcancel
  have hρ_sum : (∑ i : β, Au i * ρ * (Au i)ᴴ) = ρ := by
    simpa [Kraus.transferMap_apply] using hρ_fix
  have hMixed : Kraus.mixedMapLM Au Av Y = (star η) • Y := by
    calc
      Kraus.mixedMapLM Au Av Y =
          ∑ i : β, Au i * (ρ * X.valᴴ) * (Av i)ᴴ := by
        simp [Kraus.mixedMapLM_apply, Y]
      _ = ∑ i : β, (star η) • (Au i * ρ * (Au i)ᴴ * X.valᴴ) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [hAv_eq i]
        simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
          Matrix.mul_smul]
        congr 1
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc X.valᴴ X⁻¹.valᴴ ((Au i)ᴴ * X.valᴴ), hright_unit]
        simp
      _ = (star η) • ((∑ i : β, Au i * ρ * (Au i)ᴴ) * X.valᴴ) := by
        rw [← Finset.smul_sum]
        congr 1
        simp [Finset.sum_mul, Matrix.mul_assoc]
      _ = (star η) • Y := by
        rw [hρ_sum]
  have hPuVu : Pu * Vu = Vu := by
    calc
      Pu * Vu = (Vu * Vuᴴ) * Vu := by rw [hVu_range]
      _ = Vu * (Vuᴴ * Vu) := by simp [Matrix.mul_assoc]
      _ = Vu := by rw [hVu_iso, Matrix.mul_one]
  have hPvVv : Pv * Vv = Vv := by
    calc
      Pv * Vv = (Vv * Vvᴴ) * Vv := by rw [hVv_range]
      _ = Vv * (Vvᴴ * Vv) := by simp [Matrix.mul_assoc]
      _ = Vv := by rw [hVv_iso, Matrix.mul_one]
  have hC_Vu : ∀ i : β, C i * Vu = Vu * Au i := by
    intro i
    calc
      C i * Vu = C i * (Pu * Vu) := by rw [hPuVu]
      _ = (C i * Pu) * Vu := by simp [Matrix.mul_assoc]
      _ = (Pu * C i) * Vu := by rw [hComm_u i]
      _ = (Pu * C i) * (Pu * Vu) := by rw [hPuVu]
      _ = (Pu * C i * Pu) * Vu := by simp [Matrix.mul_assoc]
      _ = (Vu * Au i * Vuᴴ) * Vu := by rw [← hLetter_u i]
      _ = Vu * Au i := by simp [Matrix.mul_assoc, hVu_iso]
  have hC_Vv : ∀ i : β, C i * Vv = Vv * Av i := by
    intro i
    calc
      C i * Vv = C i * (Pv * Vv) := by rw [hPvVv]
      _ = (C i * Pv) * Vv := by simp [Matrix.mul_assoc]
      _ = (Pv * C i) * Vv := by rw [hComm_v i]
      _ = (Pv * C i) * (Pv * Vv) := by rw [hPvVv]
      _ = (Pv * C i * Pv) * Vv := by simp [Matrix.mul_assoc]
      _ = (Vv * Av i * Vvᴴ) * Vv := by rw [← hLetter_v i]
      _ = Vv * Av i := by simp [Matrix.mul_assoc, hVv_iso]
  let U : MatrixAlg D := Vu * Y * Vvᴴ
  have hU_cancel : Vuᴴ * U * Vv = Y := by
    calc
      Vuᴴ * U * Vv = (Vuᴴ * Vu) * Y * (Vvᴴ * Vv) := by
        simp [U, Matrix.mul_assoc]
      _ = Y := by simp [hVu_iso, hVv_iso]
  have hU_ne : U ≠ 0 := by
    intro hU_zero
    apply hY_ne
    have hcancel :=
      congr_arg (fun Z : MatrixAlg D => Vuᴴ * Z * Vv) hU_zero
    simpa [hU_cancel] using hcancel
  have hSupp : U = Pu * U * Pv := by
    have hPuUPv : Pu * U * Pv = U := by
      calc
        Pu * U * Pv = (Vu * Vuᴴ) * (Vu * Y * Vvᴴ) * (Vv * Vvᴴ) := by
          rw [hVu_range, hVv_range]
        _ = Vu * ((Vuᴴ * Vu) * Y * (Vvᴴ * Vv)) * Vvᴴ := by
          simp [Matrix.mul_assoc]
        _ = U := by
          rw [hVu_iso, hVv_iso]
          simp [U, Matrix.mul_assoc]
    exact hPuUPv.symm
  have hEig : Kraus.transferMap (ι := β) (n := Fin D) C U = (star η) • U := by
    calc
      Kraus.transferMap (ι := β) (n := Fin D) C U =
          ∑ i : β, C i * (Vu * Y * Vvᴴ) * (C i)ᴴ := by
        simp [U]
      _ = ∑ i : β, Vu * (Au i * Y * (Av i)ᴴ) * Vvᴴ := by
        refine Finset.sum_congr rfl ?_
        intro i _
        have hright_i : Vvᴴ * (C i)ᴴ = (Av i)ᴴ * Vvᴴ := by
          have hct := congrArg Matrix.conjTranspose (hC_Vv i)
          simpa [Matrix.conjTranspose_mul] using hct
        calc
          C i * (Vu * Y * Vvᴴ) * (C i)ᴴ =
              (C i * Vu) * Y * (Vvᴴ * (C i)ᴴ) := by
            simp [Matrix.mul_assoc]
          _ = (Vu * Au i) * Y * ((Av i)ᴴ * Vvᴴ) := by
            rw [hC_Vu i, hright_i]
          _ = Vu * (Au i * Y * (Av i)ᴴ) * Vvᴴ := by
            simp [Matrix.mul_assoc]
      _ = Vu * (∑ i : β, Au i * Y * (Av i)ᴴ) * Vvᴴ := by
        rw [← Matrix.sum_mul, ← Matrix.mul_sum]
      _ = Vu * Kraus.mixedMapLM Au Av Y * Vvᴴ := by
        simp [Kraus.mixedMapLM_apply]
      _ = (star η) • U := by
        rw [hMixed]
        simp [U, Matrix.mul_assoc]
  exact ⟨U, star η, by simpa [norm_star] using hη_norm, hU_ne, hSupp, hEig⟩

/-- Variant of `exists_offDiag_eigenvector_of_gaugePhase_same_dim` where the right
bond dimension need not equal the left a priori.

Source: arXiv:1708.00029, Lemma bdcf, lines 409--421.  The equality of compressed
bond dimensions is eliminated here, where the right dimension is a variable. -/
lemma exists_offDiag_eigenvector_of_gaugePhase_cast_left
    {β : Type*} [Fintype β] {Du Dv : ℕ} [NeZero Du]
    (hdim : Dv = Du)
    (C : MPTensor β (Fin D)) (Au : MPTensor β (Fin Du)) (Av : MPTensor β (Fin Dv))
    (hAu_left : IsLeftCanonical Au) (hAv_left : IsLeftCanonical Av)
    (hAv_irr : Kraus.IsIrreducibleFamily Av)
    {Pu Pv : MatrixAlg D}
    (hComm_u : ∀ i : β, Pu * C i = C i * Pu)
    (hComm_v : ∀ i : β, Pv * C i = C i * Pv)
    {Vu : Matrix (Fin D) (Fin Du) ℂ} {Vv : Matrix (Fin D) (Fin Dv) ℂ}
    (hVu_iso : Vuᴴ * Vu = 1) (hVv_iso : Vvᴴ * Vv = 1)
    (hVu_range : Vu * Vuᴴ = Pu) (hVv_range : Vv * Vvᴴ = Pv)
    (hLetter_u : ∀ i : β, Vu * Au i * Vuᴴ = Pu * C i * Pu)
    (hLetter_v : ∀ i : β, Vv * Av i * Vvᴴ = Pv * C i * Pv)
    (hGPE : GaugePhaseEquiv (cast (congr_arg (fun n ↦ MPTensor β (Fin n)) hdim.symm) Au) Av) :
    ∃ (U : MatrixAlg D) (ζ : ℂ), ‖ζ‖ = 1 ∧ U ≠ 0 ∧
      U = Pu * U * Pv ∧ Kraus.transferMap (ι := β) (n := Fin D) C U = ζ • U := by
  cases hdim
  exact
    exists_offDiag_eigenvector_of_gaugePhase_same_dim
      C Au Av hAu_left hAv_left hAv_irr hComm_u hComm_v
      hVu_iso hVv_iso hVu_range hVv_range hLetter_u hLetter_v
      (by simpa using hGPE)

end MPSTensor

end

section

open scoped Matrix BigOperators

namespace MPSTensor

variable {α : Type*} [Fintype α] {D : ℕ}

/-- The period is bounded by the bond dimension. The nonzero cyclic sectors resolve the
identity, so their positive dimensions sum to the bond dimension.

Source: arXiv:1708.00029, Lemma `lem:bdcf`, and the cyclic projections in
arXiv:quant-ph/0608197, Theorem 5. -/
theorem IsPeriodic.period_le_bondDim {m : ℕ} {A : MPTensor α (Fin D)}
    (hA : IsPeriodic m A) : m ≤ D := by
  obtain ⟨dim, _, P, _, V, _, _, _, hsum, _, _, _, _, _, _, hdim, _, hV, hP, _⟩ :=
    exists_cyclic_sector_decomp_with_letter_and_isometry_after_blocking_of_isPeriodic A hA
  have htrace (k : Fin m) : Matrix.trace (P k) = (dim k : ℂ) := by
    simpa only [hP k, hV k, Matrix.trace_one, Fintype.card_fin] using
      Matrix.trace_mul_comm (V k) (V k)ᴴ
  have hsumdim : ∑ k, dim k = D := Nat.cast_injective (by
    simpa only [Nat.cast_sum, Matrix.trace_sum, htrace, Matrix.trace_one, Fintype.card_fin]
      using congrArg Matrix.trace hsum : (↑(∑ k, dim k) : ℂ) = (D : ℂ))
  calc
    m = ∑ _k : Fin m, 1 := by simp
    _ ≤ ∑ k, dim k := Finset.sum_le_sum fun k _ ↦ Nat.pos_of_ne_zero (hdim k)
    _ = D := hsumdim

end MPSTensor

end
