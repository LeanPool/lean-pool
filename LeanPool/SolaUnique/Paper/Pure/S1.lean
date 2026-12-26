/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Pure.Separation.Neighborhoods
public import LeanPool.SolaUnique.Paper.Prelim.Centered
public import LeanPool.SolaUnique.Frozen.Definitions
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.ContinuousMap.Basic

/-!
# Separated measures and adapted sequences (`S1`)

Subsection "Uniqueness of the limit for separated data": "Throughout
this subsection `b = A + E` is a centered field with recession rate in `Ω`, and
`λ̂ = λ̂¹ - λ̂² + λ̂³ - λ̂⁴` is a separated measure, i.e., `λ̂ⁱ` are nonnegative measures carried by
pairwise disjoint compact sets `Kⁱ ⊂ 𝓜`, the measures `λ̂¹, λ̂²` do not charge polar sets, and
`λ̂³, λ̂⁴` are carried by polar sets; in the Neumann problem it is `λ̂(Ω̄) = 0`. Let `δ₀` and `𝒩ⁱ`
be as in Lemma `lem:separation`. A sequence `{f̂_j} ⊂ L^∞(Ω)` of functions with compact support in
`Ω` is adapted to `λ̂` if
(S1) `sup_j ‖f̂_j‖_{L¹(Ω)} < ∞`, and `∫_Ω f̂_j dx = 0` in the Neumann problem;
(S2) `σᵢ f̂_j ≥ 0` holds on `𝒩ⁱ` for all `i, j`, and for every `δ > 0` there exists `j_δ` such that
`f̂_j = 0` outside `⋃ᵢ {dist(·, Kⁱ) < δ}` for `j ≥ j_δ`;
(S3) `∫_{𝒩ⁱ} φ σᵢ f̂_j dx → ∫_𝓜 φ dλ̂ⁱ` for every `φ ∈ C(Ω̄)` and every `i`."

Indices `0, 1, 2, 3 : Fin 4` stand for the paper's `1, 2, 3, 4`; `σ₁ = σ₃ = 1`, `σ₂ = σ₄ = -1`
is `separationSign`. Measures on `𝓜 = P.carrier Ω` are measures on the subtype, the
pieces `λ̂ⁱ` are `FiniteMeasure`s, and polar sets, "carried" and "do not charge" are read as in
the frozen `IsCapacitaryDecomposition`. `𝒩ⁱ` is `separationNbhd`, with `dist(x, ∅) = ∞`, and the
distances in (S2) are the same Euclidean infima in `[0, ∞]`. `Ω` is bounded (standing
assumption). The functions `f̂_j` are ambient functions read on `Ω`. Since an element of `L^∞(Ω)` is
a class of functions, "compact support in `Ω`", the sign condition and "`f̂_j = 0` outside" are
almost-everywhere statements in `Ω`, so that the definition does not depend on the representative.
`‖f̂_j‖_{L¹(Ω)}` is `eLpNorm … 1`, which is not truncated. In (S3), `φ ∈ C(Ω̄)` is a continuous
function on the subtype `↥Ω̄`, read at points of `𝒩ⁱ ∩ Ω` (the Lebesgue integral over `𝒩ⁱ` of a
function on `Ω`) and at points of `𝓜 ⊆ Ω̄`.
-/

@[expose] public section

open Filter MeasureTheory Topology

namespace PLaplace.Paper

/-- The signs `σ₁ = σ₃ = 1`, `σ₂ = σ₄ = -1`, for the indices `0, 1, 2, 3`. -/
def separationSign (i : Fin 4) : ℝ :=
  if i = 0 ∨ i = 2 then 1 else -1

/-- The carrier `𝓜` lies in `Ω̄`. -/
theorem carrier_subset_closure {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ)) :
    P.carrier Ω ⊆ closure (Ω : Set (Fin n → ℝ)) := by
  cases P
  · exact subset_closure
  · exact subset_rfl

/-- `S1`: the separated measure `λ̂ = λ̂¹ - λ̂² + λ̂³ - λ̂⁴` of its pieces,
as a finite signed measure on `𝓜`. -/
noncomputable def separatedCombination {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (lam : Fin 4 → FiniteMeasure ↥(P.carrier Ω)) :
    SignedMeasure ↥(P.carrier Ω) :=
  ∑ i, separationSign i • ((lam i : Measure ↥(P.carrier Ω)).toSignedMeasure)

/-- `S1`: `λ̂ = λ̂¹ - λ̂² + λ̂³ - λ̂⁴` is separated: the nonnegative pieces
`λ̂ⁱ` are carried by pairwise disjoint compact sets `Kⁱ ⊂ 𝓜`, `λ̂¹, λ̂²` do not charge polar sets,
`λ̂³, λ̂⁴` are carried by polar sets, and `λ̂(Ω̄) = 0` in the Neumann problem. -/
structure IsSeparatedMeasure {n : ℕ} (p : ℝ) (hp : 2 < p) (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (_hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (K : Fin 4 → Set ↥(P.carrier Ω)) (lam : Fin 4 → FiniteMeasure ↥(P.carrier Ω)) : Prop where
  /-- The sets `Kⁱ` are compact. -/
  compact : ∀ i, IsCompact (K i)
  /-- The sets `Kⁱ` are pairwise disjoint. -/
  disjoint : Pairwise (Function.onFun Disjoint K)
  /-- `λ̂ⁱ` is carried by `Kⁱ`. -/
  carried : ∀ i, (lam i : Measure ↥(P.carrier Ω)) (K i)ᶜ = 0
  /-- `λ̂¹, λ̂²` do not charge polar sets. -/
  diffuse : letI : Fact (1 ≤ p) := ⟨by linarith⟩
    ∀ i : Fin 4, (i = 0 ∨ i = 1) → ∀ E : Set ↥(P.carrier Ω), MeasurableSet E →
      IsPolar p (Subtype.val '' E) → (lam i : Measure ↥(P.carrier Ω)) E = 0
  /-- `λ̂³, λ̂⁴` are carried by polar sets. -/
  concentrated : letI : Fact (1 ≤ p) := ⟨by linarith⟩
    ∀ i : Fin 4, (i = 2 ∨ i = 3) → ∃ E : Set ↥(P.carrier Ω), MeasurableSet E ∧
      IsPolar p (Subtype.val '' E) ∧ (lam i : Measure ↥(P.carrier Ω)) Eᶜ = 0
  /-- `λ̂(Ω̄) = 0` in the Neumann problem. -/
  neumann : P = .neumann → separatedCombination P Ω lam Set.univ = 0

open Classical in
/-- `S1`: the sequence `f̂` is adapted to the separated measure `λ̂`:
each `f̂_j ∈ L^∞(Ω)` has compact support in `Ω`, and (S1), (S2), (S3) hold. -/
structure IsAdaptedSequence {n : ℕ} (p : ℝ) (hp : 2 < p) (hpn : p < n) (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (_hb : IsCenteredFieldWithRecessionRate Ω p hp hpn b)
    (K : Fin 4 → Set ↥(P.carrier Ω)) (lam : Fin 4 → FiniteMeasure ↥(P.carrier Ω))
    (hsep : IsSeparatedMeasure p hp P Ω hΩb K lam) (f : ℕ → (Fin n → ℝ) → ℝ) : Prop where
  /-- `f̂_j ∈ L^∞(Ω)`. -/
  memLp : ∀ j, MemLp (f j) ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))
  /-- `f̂_j` has compact support in `Ω`. -/
  compactSupport : ∀ j, ∃ C : Set (Fin n → ℝ), IsCompact C ∧ C ⊆ Ω ∧
    ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), x ∉ C → f j x = 0
  /-- (S1): `sup_j ‖f̂_j‖_{L¹(Ω)} < ∞`, … -/
  bounded : (⨆ j, eLpNorm (f j) 1 (volume.restrict (Ω : Set (Fin n → ℝ)))) < ⊤
  /-- (S1): … and `∫_Ω f̂_j dx = 0` in the Neumann problem. -/
  zeroMean : P = .neumann → ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), f j x = 0
  /-- (S2): `σᵢ f̂_j ≥ 0` on `𝒩ⁱ`, for all `i, j`, … -/
  sign : ∀ i j, ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
    x ∈ Subtype.val '' separationNbhd P Ω K hsep.compact hsep.disjoint i →
      0 ≤ separationSign i * f j x
  /-- (S2): … and for every `δ > 0` there is `j_δ` with `f̂_j = 0` outside
  `⋃ᵢ {dist(·, Kⁱ) < δ}` for `j ≥ j_δ`. -/
  support : ∀ δ : ℝ, 0 < δ → ∃ jδ : ℕ, ∀ j, jδ ≤ j →
    ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)),
      (∀ i, ENNReal.ofReal δ ≤ ⨅ y ∈ K i, ENNReal.ofReal (len (x - (y : Fin n → ℝ)))) →
        f j x = 0
  /-- (S3): `∫_{𝒩ⁱ} φ σᵢ f̂_j dx → ∫_𝓜 φ dλ̂ⁱ` for every `φ ∈ C(Ω̄)` and every `i`. -/
  convergence : ∀ (i : Fin 4) (φ : C(↥(closure (Ω : Set (Fin n → ℝ))), ℝ)),
    Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)) ∩
        Subtype.val '' separationNbhd P Ω K hsep.compact hsep.disjoint i,
        (if hx : x ∈ closure (Ω : Set (Fin n → ℝ)) then φ ⟨x, hx⟩ else 0) *
          (separationSign i * f j x))
      atTop
      (𝓝 (∫ y, φ ⟨y, carrier_subset_closure P Ω y.property⟩ ∂(lam i : Measure ↥(P.carrier Ω))))

end PLaplace.Paper

end
