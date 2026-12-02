/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TNLean contributors
-/
module  -- Adapted for Lean Pool from upstream.

public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Channel.Peripheral.Spectrum.Spectrum
public import LeanPool.MatrixProductStateFundamentalTheorem.QICLean.Kraus.BlockingTransfer
public import LeanPool.MatrixProductStateFundamentalTheorem.TNLean.MPS.Tensor.DirectSum.BlockAssembly

/-!
# Periodic MPS definitions

This file introduces the basic periodic MPS predicates and equivalence relations
used by the periodic form theory (arXiv:1708.00029, Section 2.1).

The predicate `IsSpectrallyPeriodic` describes irreducible spectral-radius-one
blocks before trace-preserving normalization, whereas `IsPeriodic` also includes
left-canonical normalization.

It also contains the following results.

* `MPSTensor.IsPeriodic.physDim_ne_zero`: positive physical dimension of a normalized periodic
  tensor.
-/

@[expose] public section

open MPTensor

section Periodic

open scoped Matrix BigOperators Matrix.Norms.Operator Kraus

namespace MPSTensor

variable {d D : ℕ} {α : Type*} [Fintype α]

/-- `IsSpectrallyPeriodic m A` records a periodic irreducible block before
trace-preserving normalization: its transfer map is irreducible, has spectral
radius one, and has unit-circle eigenvalues exactly the `m`-th roots of unity.

Unlike `IsPeriodic`, this predicate does not assume that `A` is left-canonical.
The source passes from this spectral form to trace-preserving form by a pure
similarity transformation.

Source: arXiv:1708.00029, lines 248--261 and 313--332. -/
structure IsSpectrallyPeriodic (m : ℕ) (A : MPTensor α (Fin D)) : Prop where
  /-- The transfer map has no nontrivial invariant projection, as required for
  each irreducible-form block in arXiv:1708.00029, lines 248--261. -/
  irreducible : Kraus.IsIrreducibleFamily A
  /-- The transfer map has spectral radius one, following the rescaling in
  arXiv:1708.00029, lines 248--255 and the definition at lines 260--261. -/
  spectral_radius_one :
    spectralRadius ℂ
      ((Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ))
        (Kraus.transferMap (ι := α) (n := Fin D) A)) = 1
  /-- The period is positive, as in the periodic-block description of
  arXiv:1708.00029, lines 257--258. -/
  period_pos : 0 < m
  /-- The unit-circle eigenvalues are exactly the `m`-th roots of unity, as in
  arXiv:1708.00029, lines 257--258. -/
  peripheral_eq :
    peripheralEigenvalues (Kraus.transferMap (ι := α) (n := Fin D) A) = {μ : ℂ | μ ^ m = 1}

/-- A spectrally periodic block has nonzero bond dimension.

At bond dimension zero its transfer operator acts on the zero-dimensional
matrix space and therefore has spectral radius zero, contradicting the
spectral-radius-one normalization of arXiv:1708.00029, lines 248--261. -/
theorem IsSpectrallyPeriodic.bondDim_ne_zero {m : ℕ} {A : MPTensor α (Fin D)}
    (hA : IsSpectrallyPeriodic m A) : D ≠ 0 :=
  matrix_dim_ne_zero_of_spectralRadius_eq_one
    ((Module.End.toContinuousLinearMap (Matrix (Fin D) (Fin D) ℂ))
      (Kraus.transferMap (ι := α) (n := Fin D) A))
    hA.spectral_radius_one

/-- `IsPeriodic m A` bundles irreducibility, left-canonical normalization,
peripheral spectrum equal to the `m`-th roots of unity, and positivity of `m`.

This is the periodic analogue of the primitivity conditions in arXiv:1708.00029,
Section 2.1. -/
structure IsPeriodic (m : ℕ) (A : MPTensor α (Fin D)) : Prop where
  /-- No nontrivial invariant projection. -/
  irreducible : Kraus.IsIrreducibleFamily A
  /-- Left-canonical normalization. -/
  leftCanonical : IsLeftCanonical A
  /-- Period is positive. -/
  period_pos : 0 < m
  /-- Peripheral eigenvalues are exactly `m`-th roots of unity. -/
  peripheral_eq :
    peripheralEigenvalues (Kraus.transferMap (ι := α) (n := Fin D) A) = {μ : ℂ | μ ^ m = 1}

/-- A positive period has a primitive root in `ℂ`; this is a consequence of
the period, not an additional periodicity hypothesis.

Existence of this root is automatic over `ℂ` and is therefore not part of the
periodicity hypotheses in arXiv:1708.00029, Section 2.1. -/
theorem IsPeriodic.primitiveRoot {m : ℕ} {A : MPTensor α (Fin D)}
    (hA : IsPeriodic m A) : ∃ ω : ℂ, IsPrimitiveRoot ω m :=
  ⟨Complex.exp (2 * Real.pi * Complex.I / m),
    Complex.isPrimitiveRoot_exp m (Nat.ne_of_gt hA.period_pos)⟩

/-- A periodic tensor has nonzero bond dimension.

Indeed, its prescribed peripheral spectrum contains `1`, whereas an endomorphism
of the zero-dimensional matrix space has no eigenvalue.

Source: arXiv:1708.00029, lines 248--258. -/
theorem IsPeriodic.bondDim_ne_zero {m : ℕ} {A : MPTensor α (Fin D)}
    (hA : IsPeriodic m A) : D ≠ 0 := by
  intro hD
  subst D
  have hOne :
      (1 : ℂ) ∈ peripheralEigenvalues (Kraus.transferMap (ι := α) (n := Fin 0) A) := by
    rw [hA.peripheral_eq]
    simp
  exact hOne.1 (Subsingleton.elim _ _)

/-- Repeated blocks: gauge equivalence up to a unit-modulus phase. -/
def RepeatedBlocks (A B : MPTensor α (Fin D)) : Prop :=
  ∃ (ξ : ℂ) (Y : GL (Fin D) ℂ), ‖ξ‖ = 1 ∧
    ∀ i : α,
      A i = ξ • ((Y : Matrix (Fin D) (Fin D) ℂ) * B i *
        (((Y⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)))

/-- Equivalent blocks: pure gauge equivalence (phase fixed to `1`). -/
def EquivalentBlocks (A B : MPTensor α (Fin D)) : Prop :=
  ∃ Y : GL (Fin D) ℂ,
    ∀ i : α,
      A i = (Y : Matrix (Fin D) (Fin D) ℂ) * B i *
        (((Y⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ))

/-- An MPV-equivalent scalar-weight representation by normalized periodic blocks.

The `sameMPV` field records equality of matrix-product-vector families with the
scalar-weight direct-sum tensor, not literal equality of the underlying
tensors. This equality includes the empty word, so it forces equality of the
corresponding bond-dimension traces. By contrast, the representative in
arXiv:1708.00029, lines 266--271 is compared at positive physical lengths and
may have smaller bond dimension.
Moreover, the local `IsPeriodic` predicate includes left-canonical normalization,
whereas the periodic blocks in the irreducible form of arXiv:1708.00029,
lines 238--275, are required only to have irreducible transfer maps of spectral
radius one. The source obtains trace-preserving normalization by a
block-diagonal similarity at lines 313--332; that reduction is not part of this
structure.

**Scope restriction (length, representation, and normalization):** this
structure is a normalized MPV-level representation of the source irreducible
form and imposes the additional empty-word equality. Documented in
`docs/paper-gaps/dccsp17_periodic_overlap_route_alignment.tex`. -/
structure IsIrreducibleForm (A : MPTensor α (Fin D)) where
  /-- Number of blocks. -/
  r : ℕ
  /-- Bond dimensions of the blocks. -/
  dim : Fin r → ℕ
  /-- Block tensors. -/
  blocks : (k : Fin r) → MPTensor α (Fin (dim k))
  /-- Complex weights, written as positive real scalars. -/
  μ : Fin r → ℂ
  /-- Every block is periodic with period `period k`. -/
  period : Fin r → ℕ
  /-- Periodicity of each block. -/
  periodic : ∀ k, IsPeriodic (period k) (blocks k)
  /-- Weights are strictly positive real scalars (embedded in `ℂ`).
  arXiv:1708.00029, lines 252--261, convention \(\mu_j>0\). -/
  weight_pos : ∀ k, 0 < (μ k).re ∧ (μ k).im = 0
  /-- The scalar-weight direct-sum tensor generates the same MPV family,
  including at the empty word. -/
  sameMPV : SameMPV₂ A (toTensorFromBlocks (μ := μ) blocks)

/-- `ℤ_m`-gauge equivalence for periodic tensors. -/
def ZGaugeEquiv (m : ℕ) (A B : MPSTensor d D) : Prop :=
  ∃ (Y : GL (Fin D) ℂ) (Z : Matrix (Fin D) (Fin D) ℂ),
    Z ^ m = 1 ∧
    (∀ i : Fin d, Z * A i = A i * Z) ∧
    (∀ i : Fin d,
      Z * A i =
        (Y : Matrix (Fin D) (Fin D) ℂ) * B i *
          (((Y⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) )

/-- For period `1`, periodicity is equivalent to irreducible + left-canonical + primitive. -/
theorem IsPeriodic.one_iff_primitive (A : MPTensor α (Fin D)) :
    IsPeriodic 1 A ↔
      Kraus.IsIrreducibleFamily A ∧
      IsLeftCanonical A ∧
      IsPrimitive (Kraus.transferMap (ι := α) (n := Fin D) A) := by
  constructor
  · intro h
    refine ⟨h.irreducible, h.leftCanonical, ?_⟩
    rw [IsPrimitive]
    calc
      peripheralEigenvalues (Kraus.transferMap (ι := α) (n := Fin D) A)
          = {μ : ℂ | μ ^ 1 = 1} := h.peripheral_eq
      _ = ({1} : Set ℂ) := by
        ext μ
        simp
  · intro h
    rcases h with ⟨hIrr, hLC, hPrim⟩
    refine ⟨hIrr, hLC, by decide, ?_⟩
    rw [IsPrimitive] at hPrim
    calc
      peripheralEigenvalues (Kraus.transferMap (ι := α) (n := Fin D) A)
          = ({1} : Set ℂ) := hPrim
      _ = {μ : ℂ | μ ^ 1 = 1} := by
        ext μ
        simp

omit [Fintype α] in
/-- Every equivalent block pair is a repeated block pair. -/
theorem EquivalentBlocks.to_repeatedBlocks {A B : MPTensor α (Fin D)}
    (h : EquivalentBlocks A B) :
    RepeatedBlocks A B := by
  rcases h with ⟨Y, hY⟩
  refine ⟨1, Y, by simp, ?_⟩
  intro i
  simp [hY i]

omit [Fintype α] in
/-- `EquivalentBlocks` is equivalent to ordinary `GaugeEquiv`. -/
theorem equivalentBlocks_iff_gaugeEquiv {A B : MPTensor α (Fin D)} :
    EquivalentBlocks A B ↔ GaugeEquiv A B := by
  constructor
  · intro h
    rcases h with ⟨Y, hY⟩
    refine ⟨Y⁻¹, ?_⟩
    intro i
    have hYi := hY i
    apply_fun (fun M =>
      (((Y⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) * M *
        (Y : Matrix (Fin D) (Fin D) ℂ))) at hYi
    simpa [Matrix.mul_assoc] using hYi.symm
  · intro h
    rcases h with ⟨X, hX⟩
    refine ⟨X⁻¹, ?_⟩
    intro i
    have hXi := hX i
    apply_fun (fun M =>
      (((X⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) * M *
        (X : Matrix (Fin D) (Fin D) ℂ))) at hXi
    simpa [Matrix.mul_assoc] using hXi.symm

omit [Fintype α] in
/-- Symmetry of repeated blocks. -/
theorem RepeatedBlocks.symm {A B : MPTensor α (Fin D)}
    (h : RepeatedBlocks A B) : RepeatedBlocks B A := by
  rcases h with ⟨ξ, Y, hξ, hY⟩
  have hξ_ne : ξ ≠ 0 := Complex.ne_zero_of_norm_eq_one hξ
  refine ⟨ξ⁻¹, Y⁻¹, by simp [norm_inv, hξ], ?_⟩
  intro i
  have hYi := hY i
  apply_fun fun M => (ξ⁻¹ : ℂ) •
      (((Y⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) * M *
        (Y : Matrix (Fin D) (Fin D) ℂ)) at hYi
  simp [Matrix.mul_assoc, hξ_ne] at hYi
  simpa [Matrix.mul_assoc] using hYi.symm

omit [Fintype α] in
/-- Transitivity of repeated blocks. -/
theorem RepeatedBlocks.trans {A B C : MPTensor α (Fin D)}
    (hAB : RepeatedBlocks A B) (hBC : RepeatedBlocks B C) :
    RepeatedBlocks A C := by
  rcases hAB with ⟨ξ, Y, hξ, hAB⟩
  rcases hBC with ⟨ζ, Z, hζ, hBC⟩
  refine ⟨ξ * ζ, Y * Z, by simp [hξ, hζ], ?_⟩
  intro i
  rw [hAB i, hBC i]
  simp [Matrix.mul_assoc, smul_smul]

/-- Period-1 `ℤ`-gauge equivalence reduces to ordinary gauge equivalence. -/
theorem ZGaugeEquiv.of_period_one {A B : MPSTensor d D}
    (h : ZGaugeEquiv 1 A B) : GaugeEquiv A B := by
  rcases h with ⟨Y, Z, hpow, _hcomm, hrel⟩
  have hZ1 : Z = 1 := by simpa using hpow
  refine ⟨Y⁻¹, ?_⟩
  intro i
  have hAi : A i = (Y : Matrix (Fin D) (Fin D) ℂ) * B i *
      (((Y⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) := by
    simpa [hZ1] using hrel i
  have := congrArg (fun M =>
    (((Y⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) * M *
      (Y : Matrix (Fin D) (Fin D) ℂ))) hAi
  simpa [Matrix.mul_assoc] using this.symm

private lemma evalWord_leftMul_of_commute
    {A : MPSTensor d D} {Z : Matrix (Fin D) (Fin D) ℂ}
    (hcomm : ∀ i : Fin d, Z * A i = A i * Z) :
    ∀ w : List (Fin d),
      Kraus.evalWord (fun i => Z * A i) w = Z ^ w.length * Kraus.evalWord A w
  | [] => by simp [Kraus.evalWord]
  | i :: w => by
      have hCommZi : Commute Z (A i) := by
        exact hcomm i
      have hCommPow : A i * Z ^ w.length = Z ^ w.length * A i :=
        (hCommZi.symm.pow_right w.length).eq
      calc
        Kraus.evalWord (fun j => Z * A j) (i :: w)
            = (Z * A i) * Kraus.evalWord (fun j => Z * A j) w := by
                simp [Kraus.evalWord]
        _ = (Z * A i) * (Z ^ w.length * Kraus.evalWord A w) := by
              rw [evalWord_leftMul_of_commute hcomm w]
        _ = Z * (A i * Z ^ w.length) * Kraus.evalWord A w := by
              simp [Matrix.mul_assoc]
        _ = Z * (Z ^ w.length * A i) * Kraus.evalWord A w := by
              rw [hCommPow]
        _ = (Z * Z ^ w.length) * (A i * Kraus.evalWord A w) := by
              simp [Matrix.mul_assoc]
        _ = Z ^ (w.length + 1) * Kraus.evalWord A (i :: w) := by
              simp [Kraus.evalWord, pow_succ', Matrix.mul_assoc]

/-- Blocking a `ℤ_m`-gauge equivalence by a full period kills the `Z`-phase and
produces an ordinary gauge equivalence. -/
theorem ZGaugeEquiv.block_gaugeEquiv {m : ℕ} {A B : MPSTensor d D}
    (h : ZGaugeEquiv m A B) :
    GaugeEquiv (Kraus.block A m) (Kraus.block B m) := by
  classical
  rcases h with ⟨Y, Z, hpow, hcomm, hrel⟩
  refine ⟨Y⁻¹, ?_⟩
  intro i
  have hWord :
      Kraus.evalWord A (List.ofFn i) =
        (Y : Matrix (Fin D) (Fin D) ℂ) * Kraus.evalWord B (List.ofFn i) *
          (((Y⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) := by
    calc
      Kraus.evalWord A (List.ofFn i)
          = Z ^ (List.ofFn i).length * Kraus.evalWord A (List.ofFn i) := by
              simp [hpow]
      _ = Kraus.evalWord (fun j => Z * A j) (List.ofFn i) :=
            (evalWord_leftMul_of_commute hcomm (List.ofFn i)).symm
      _ = (Y : Matrix (Fin D) (Fin D) ℂ) * Kraus.evalWord B (List.ofFn i) *
            (((Y⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ)) := by
            simpa using
              (evalWord_gauge (A := B) (B := fun j => Z * A j) Y
                (by intro j; simpa using hrel j) (List.ofFn i))
  have := congrArg (fun M =>
    (((Y⁻¹ : GL (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ) * M *
      (Y : Matrix (Fin D) (Fin D) ℂ))) hWord
  simpa [Kraus.block_apply, Matrix.mul_assoc] using
    this.symm

/-- Full-period blocking turns a `ℤ_m`-gauge equivalence into MPV equality. -/
theorem ZGaugeEquiv.block_sameMPV {m : ℕ} {A B : MPSTensor d D}
    (h : ZGaugeEquiv m A B) :
    SameMPV (Kraus.block A m) (Kraus.block B m) :=
  GaugeEquiv.sameMPV (ZGaugeEquiv.block_gaugeEquiv h)

/-- A positive period is determined by its set of complex roots of unity.

The unit-circle spectrum of a periodic block is exactly the set of roots of
unity whose order is the period (arXiv:1708.00029, lines 257--258), so two
periodic blocks with a common peripheral spectrum have a common period. -/
theorem period_eq_of_setOf_pow_eq_one {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : {μ : ℂ | μ ^ m = 1} = {μ : ℂ | μ ^ n = 1}) : m = n := by
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω m :=
    ⟨Complex.exp (2 * Real.pi * Complex.I / m), Complex.isPrimitiveRoot_exp m hm.ne'⟩
  obtain ⟨η, hη⟩ : ∃ η : ℂ, IsPrimitiveRoot η n :=
    ⟨Complex.exp (2 * Real.pi * Complex.I / n), Complex.isPrimitiveRoot_exp n hn.ne'⟩
  have hωn : ω ^ n = 1 := by
    have hmem : ω ∈ ({μ : ℂ | μ ^ m = 1} : Set ℂ) := hω.pow_eq_one
    rw [h] at hmem
    exact hmem
  have hηm : η ^ m = 1 := by
    have hmem : η ∈ ({μ : ℂ | μ ^ n = 1} : Set ℂ) := hη.pow_eq_one
    rw [← h] at hmem
    exact hmem
  exact Nat.dvd_antisymm (hω.dvd_of_pow_eq_one _ hωn) (hη.dvd_of_pow_eq_one _ hηm)

/-- Periodic blocks with the same peripheral transfer spectrum have equal periods.

The repeated-block premise records the intended application, but the common
peripheral spectrum is the sufficient hypothesis. -/
theorem IsPeriodic.period_eq_of_repeatedBlocks
    {m n : ℕ} {A B : MPTensor α (Fin D)}
    (hA : IsPeriodic m A) (hB : IsPeriodic n B)
    (_hRep : RepeatedBlocks A B)
    (hSpec : peripheralEigenvalues (Kraus.transferMap (ι := α) (n := Fin D) A) =
      peripheralEigenvalues (Kraus.transferMap (ι := α) (n := Fin D) B)) :
    m = n :=
  period_eq_of_setOf_pow_eq_one hA.period_pos hB.period_pos
    (by rw [← hA.peripheral_eq, ← hB.peripheral_eq]; exact hSpec)

/-- Spectrally periodic blocks with a common peripheral transfer spectrum have
equal periods.

This is the spectral content of the last clause of arXiv:1708.00029,
proposition `equal-or-orthogonal-generalized`, lines 602--604: blocks related
by the repeated-block condition can only have the same period. -/
theorem IsSpectrallyPeriodic.period_eq_of_peripheralEigenvalues_eq
    {m n : ℕ} {A B : MPTensor α (Fin D)}
    (hA : IsSpectrallyPeriodic m A) (hB : IsSpectrallyPeriodic n B)
    (hSpec : peripheralEigenvalues (Kraus.transferMap (ι := α) (n := Fin D) A) =
      peripheralEigenvalues (Kraus.transferMap (ι := α) (n := Fin D) B)) :
    m = n :=
  period_eq_of_setOf_pow_eq_one hA.period_pos hB.period_pos
    (by rw [← hA.peripheral_eq, ← hB.peripheral_eq]; exact hSpec)

/-! ### Relabelling the physical alphabet -/

section ReindexPhysical

variable {α' : Type*} [Fintype α']

/-- A bijective relabelling of the physical alphabet preserves periodicity, with the same
period: irreducibility, left-canonical normalization and the transfer map are unchanged.

Source: arXiv:1708.00029, Section 2.1. -/
theorem IsPeriodic.reindexPhysical {m : ℕ} {A : MPTensor α (Fin D)} (hA : IsPeriodic m A)
    (e : α' ≃ α) : IsPeriodic m (Kraus.reindexPhysical e A) where
  irreducible := (Kraus.isIrreducibleFamily_reindexPhysical_equiv e A).2 hA.irreducible
  leftCanonical := (Kraus.isTP_reindexPhysical_iff e A).2 hA.leftCanonical
  period_pos := hA.period_pos
  peripheral_eq := by
    rw [Kraus.transferMap_reindexPhysical_equiv]
    exact hA.peripheral_eq

/-- Periodicity is invariant under a bijective relabelling of the physical alphabet.

Source: arXiv:1708.00029, Section 2.1. -/
theorem isPeriodic_reindexPhysical_iff {m : ℕ} (e : α' ≃ α) (A : MPTensor α (Fin D)) :
    IsPeriodic m (Kraus.reindexPhysical e A) ↔ IsPeriodic m A := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.reindexPhysical e⟩
  have hback : Kraus.reindexPhysical e.symm (Kraus.reindexPhysical e A) = A := by
    funext i
    simp [Kraus.reindexPhysical]
  simpa only [hback] using h.reindexPhysical e.symm

omit [Fintype α] [Fintype α'] in
/-- Relabelling both tensors by the same bijection of the physical alphabet preserves repeated
blocks. -/
theorem RepeatedBlocks.reindexPhysical {A B : MPTensor α (Fin D)} (h : RepeatedBlocks A B)
    (e : α' ≃ α) : RepeatedBlocks (Kraus.reindexPhysical e A) (Kraus.reindexPhysical e B) := by
  obtain ⟨ξ, Y, hξ, hY⟩ := h
  exact ⟨ξ, Y, hξ, fun i ↦ hY (e i)⟩

omit [Fintype α] [Fintype α'] in
/-- Repeated blocks are invariant under relabelling both tensors by the same bijection of the
physical alphabet. -/
theorem repeatedBlocks_reindexPhysical_iff [Finite α] [Finite α'] (e : α' ≃ α)
    (A B : MPTensor α (Fin D)) :
    RepeatedBlocks (Kraus.reindexPhysical e A) (Kraus.reindexPhysical e B) ↔
      RepeatedBlocks A B := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite α'
  refine ⟨fun ⟨ξ, Y, hξ, hY⟩ ↦ ⟨ξ, Y, hξ, fun i ↦ ?_⟩, fun h ↦ h.reindexPhysical e⟩
  simpa [Kraus.reindexPhysical] using hY (e.symm i)

end ReindexPhysical

end MPSTensor

end Periodic

section PeriodicPhysicalDimension

/-!
## Positive physical dimension of a normalized periodic tensor

The prescribed peripheral spectrum makes the bond space nonzero. The
left-canonical normalization then excludes an empty physical alphabet.

Source: arXiv:1708.00029, Section 2.1.
-/

namespace MPSTensor

variable {d D : ℕ}

/-- A normalized periodic tensor has nonzero physical dimension. An empty
physical alphabet would make the left-canonical sum zero, whereas its bond
dimension is nonzero.

Source: arXiv:1708.00029, Section 2.1, left-canonical normalization. -/
theorem IsPeriodic.physDim_ne_zero {m : ℕ} {A : MPSTensor d D}
    (hA : IsPeriodic m A) : d ≠ 0 := by
  let : NeZero D := ⟨hA.bondDim_ne_zero⟩
  exact hA.leftCanonical.physDim_ne_zero

end MPSTensor

end PeriodicPhysicalDimension
