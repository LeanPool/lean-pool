/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Solution.SatisfiesEnergyEquation
public import LeanPool.SolaUnique.Frozen.Sobolev.MemSobolev
public import LeanPool.SolaUnique.Paper.Ratio.UVS
public import LeanPool.SolaUnique.Paper.Intro.Datasol.SignedData
public import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents
public import LeanPool.SolaUnique.Paper.Pure.S1
public import LeanPool.SolaUnique.Paper.Pure.BPsi
public import LeanPool.SolaUnique.Paper.Flux.L1
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

public import LeanPool.SolaUnique.Paper.Pure.Patch.Interior
public import LeanPool.SolaUnique.Paper.Pure.Patch.Boundary

/-!
# Local structure (`lem:patch`)

Lemma `lem:patch`, in the setting of Subsection
`ssec:separated`: `b = A + E` centered with recession rate, `λ̂` separated
(`IsSeparatedMeasure`, pieces `λ̂ⁱ` on the compact sets `Kⁱ`). "With `ι ∈ {1, …, I}`, let
`{f̂_j^ι}_j` be sequences adapted to `λ̂`, and let `Û_j^ι` be the energy solutions to (eq:pure-eq)
with data `f̂_j^ι dx`, with traces bounded in `T_g` in the Dirichlet problem and with zero mean in
the
Neumann problem. Assume that `Û_j^ι → û^ι` in `W^{1,s}(Ω)` for all `1 ≤ s < s*`. Let `O_β` be a
patch of the adapted cover. (i) If `O_β` is an interior patch, assumptions (L) hold with `Q := O_β`,
the field `b`, `v_{ι,j} := Û_j^ι`, `m_{ι,j} := f̂_j^ι dx ⌞ O_β`, `v_ι := û^ι`, `m := λ̂ ⌞ O_β`.
(ii) If `O_β ⊂ 𝒰_a` is a boundary patch, assumptions (L) hold with `Q := (O_β)_{Ψ_a}`, the field
`b_{Ψ_a}`, `v_{ι,j} := (Û_j^ι)_{Ψ_a}`, `m_{ι,j} := (f̂_j^ι dx)_{Ψ_a}`, `v_ι := (û^ι)_{Ψ_a}`,
`m := λ̂_{Ψ_a}`. In both cases: if `O_β` is of type `i`, then `σᵢ m_{ι,j} ≥ 0` in `Q` for all `j`,
and `σᵢ m ≥ 0` does not charge polar sets if `i ∈ {1, 2}` and is carried by a polar set if
`i ∈ {3, 4}`; if `O_β` is source-free, then `m = 0` and `m_{ι,j} = 0` in `Q` for all large `j`."

Readings.
* A patch is described by the properties (a), (b) of `lem_cover` that the proof uses, for every
  set with these properties (not only those of one chosen cover): an interior patch is an open
  Euclidean ball `B(x₀, r)` with `closure ⊂ Ω`; a boundary patch (Neumann problem only) is
  `O = B(x₀, r) ∩ Ω̄` with `x₀ ∈ ∂Ω` and `closure B(x₀, r) ⊂ 𝒰` for a boundary chart `(𝒰, Ψ)`. The
  fold patch property `IsFoldPatch Ω Ψ O` (which such an `O` has) is the argument of the folds of
  `eq:BPsi`. A patch of type `i` is one with `O ⊆ 𝒩ⁱ`; a source-free patch is disjoint from
  `{dist(·, ⋃ᵢ Kⁱ) ≤ δ₁/6}`, with `δ₁` as in `lem_cover`.
* (L) is `SatisfiesLocalFluxAssumptions` on an open `Q` (for (ii), every `Opens` whose carrier is
  the folded patch `O_Ψ`). Its measures are `Radon.LocalSigned Q` (Jordan pairs): the statement is
  made for the Jordan pairs whose parts are the restrictions to `Q` of the Jordan parts of the
  finite signed measures `f̂_j^ι dx ⌞ Ω` (respectively their folds) and `λ̂` (pushed to `ℝⁿ`,
  respectively folded). Since (L) only asserts that some limit measure exists, the identification
  `m_{ι,j} → m` vaguely in `Q` with the named `m` is stated as an extra clause in the form of (L2).
  The functions `v_{ι,j}` are the values `Û_j^ι` (respectively their folds `foldFunction`); the
  limits
  `v_ι` of (L3) are then determined a.e. by the assumed convergence.
* The sign `σᵢ m ≥ 0` is the vanishing of the Jordan part of the opposite sign; "does not charge
  polar sets" and "carried by a polar set" are read for the other part, as in `IsSeparatedMeasure`.
  "For all large `j`" is uniform in the finitely many `ι`.
* The data `f̂ dx` on `𝓜` and the energy solutions are as in `prop_separated`; "traces bounded in
  `T_g`" is boundedness of the set of the traces.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped CompactlySupported

namespace PLaplace.Paper

/-- `lem:patch`: assumptions (L) on interior patches and on folded boundary
patches, and the sign / source-free structure of the local data. -/
theorem lem_patch {k : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin (k + 1) → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin (k + 1) → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin (k + 1) → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < ((k + 1 : ℕ) : ℝ))
    (b : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ))
    (hb : IsCenteredFieldWithRecessionRate Ω p hp hpn b)
    (K : Fin 4 → Set ↥(P.carrier Ω)) (lam : Fin 4 → FiniteMeasure ↥(P.carrier Ω))
    (hsep : IsSeparatedMeasure p hp P Ω hΩb K lam)
    (I : ℕ) (hI : 1 ≤ I)
    (f : Fin I → ℕ → (Fin (k + 1) → ℝ) → ℝ)
    (hf : ∀ ι, IsAdaptedSequence p hp hpn P Ω hΩb b hb K lam hsep (f ι))
    (U : Fin I → ℕ → SobolevSpace Ω p)
    (hU : ∀ ι j, SatisfiesEnergyEquation P Ω hΩb hΩL p b
      ((volume.comap (Subtype.val : ↥(P.carrier Ω) → (Fin (k + 1) → ℝ))).withDensityᵥ
        (fun x => f ι j (x : Fin (k + 1) → ℝ))) 0 (U ι j))
    (hbdry : match P with
      | .dirichlet => ∀ ι, Bornology.IsBounded (Set.range fun j =>
          (Submodule.Quotient.mk (U ι j) : TraceSpace Ω hΩb hΩL p))
      | .neumann => ∀ ι j, ∫ x in (Ω : Set (Fin (k + 1) → ℝ)), (U ι j).value x = 0)
    (u : Fin I → (Fin (k + 1) → ℝ) → ℝ) (G : Fin I → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ))
    (hconv : ∀ ι, ∀ (s : ℝ) (hs : 1 ≤ s), s < sStar (k + 1) p hp hpn →
      MemSobolev Ω s hs (u ι) (G ι) ∧
      Tendsto (fun j => eLpNorm (fun x => (U ι j).value x - u ι x) (ENNReal.ofReal s)
        (volume.restrict (Ω : Set (Fin (k + 1) → ℝ)))) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (fun x => WithLp.ofLp ((U ι j).grad x) - G ι x) (ENNReal.ofReal s)
        (volume.restrict (Ω : Set (Fin (k + 1) → ℝ)))) atTop (𝓝 0)) :
    -- `δ₁` and `dist(·, ⋃ᵢ Kⁱ)`, as in `lem_cover`
    let distK : (Fin (k + 1) → ℝ) → ENNReal := fun x =>
      ⨅ (i : Fin 4) (y ∈ K i), ENNReal.ofReal (len (x - (y : Fin (k + 1) → ℝ)))
    let δ₁ : ℝ :=
      (min (separationGap P Ω K hsep.compact hsep.disjoint)
        (min 1 (match P with
          | .dirichlet => ⨅ (i : Fin 4) (y ∈ K i) (z ∈ frontier (Ω : Set (Fin (k + 1) → ℝ))),
              ENNReal.ofReal (len ((y : Fin (k + 1) → ℝ) - z))
          | .neumann => ⊤))).toReal
    -- the Jordan pair `μ` on `Q` is the restriction to `Q` of the Jordan parts of `ζ`
    let Represents : (Q : TopologicalSpace.Opens (Fin (k + 1) → ℝ)) →
        SignedMeasure (Fin (k + 1) → ℝ) → Radon.LocalSigned Q → Prop := fun Q ζ μ =>
      μ.pos = (ζ.toJordanDecomposition.posPart : Measure (Fin (k + 1) → ℝ)).comap
          (Subtype.val : Q → (Fin (k + 1) → ℝ)) ∧
        μ.neg = (ζ.toJordanDecomposition.negPart : Measure (Fin (k + 1) → ℝ)).comap
          (Subtype.val : Q → (Fin (k + 1) → ℝ))
    -- (L2) with the named limit `m`
    let VagueTo : (Q : TopologicalSpace.Opens (Fin (k + 1) → ℝ)) →
        (Fin I → ℕ → Radon.LocalSigned Q) → Radon.LocalSigned Q → Prop := fun Q mSeq m =>
      ∀ (ι : Fin I) (φ : C_c(Q, ℝ)),
        Tendsto (fun j => (∫ x, φ x ∂(mSeq ι j).pos) - ∫ x, φ x ∂(mSeq ι j).neg)
          atTop (𝓝 ((∫ x, φ x ∂m.pos) - ∫ x, φ x ∂m.neg))
    -- the sign structure on a patch `O` of type `i`, and on a source-free patch
    let TypeClaims : Set (Fin (k + 1) → ℝ) → (Q : TopologicalSpace.Opens (Fin (k + 1) → ℝ)) →
        (Fin I → ℕ → Radon.LocalSigned Q) → Radon.LocalSigned Q → Prop := fun O Q mSeq m =>
      (∀ i : Fin 4, O ⊆ Subtype.val '' separationNbhd P Ω K hsep.compact hsep.disjoint i →
        (∀ ι j, (if i = 0 ∨ i = 2 then (mSeq ι j).neg else (mSeq ι j).pos) = 0) ∧
        (if i = 0 ∨ i = 2 then m.neg else m.pos) = 0 ∧
        ((i = 0 ∨ i = 1) → ∀ E : Set Q, MeasurableSet E →
          IsPolar p (Subtype.val '' E) → (if i = 0 ∨ i = 2 then m.pos else m.neg) E = 0) ∧
        ((i = 2 ∨ i = 3) → ∃ E : Set Q, MeasurableSet E ∧
          IsPolar p (Subtype.val '' E) ∧ (if i = 0 ∨ i = 2 then m.pos else m.neg) Eᶜ = 0)) ∧
      (Disjoint O {x | distK x ≤ ENNReal.ofReal (δ₁ / 6)} →
        m.pos = 0 ∧ m.neg = 0 ∧
        ∀ᶠ j in atTop, ∀ ι, (mSeq ι j).pos = 0 ∧ (mSeq ι j).neg = 0)
    -- the separated measure `λ̂` on `ℝⁿ`, and on `Ω̄`
    let lamHat : SignedMeasure (Fin (k + 1) → ℝ) :=
      (separatedCombination P Ω lam).map Subtype.val
    let lamHatBar : SignedMeasure ↥(closure (Ω : Set (Fin (k + 1) → ℝ))) :=
      (separatedCombination P Ω lam).map (Set.inclusion (carrier_subset_closure P Ω))
    -- (i) interior patches
    (∀ (x₀ : Fin (k + 1) → ℝ) (r : ℝ), 0 < r →
      closure (euclidBall x₀ r : Set (Fin (k + 1) → ℝ)) ⊆ (Ω : Set (Fin (k + 1) → ℝ)) →
      let Q := euclidBall x₀ r
      ∀ (mSeq : Fin I → ℕ → Radon.LocalSigned Q) (m : Radon.LocalSigned Q),
        (∀ ι j, Represents Q
          ((volume.restrict (Ω : Set (Fin (k + 1) → ℝ))).withDensityᵥ (f ι j)) (mSeq ι j)) →
        Represents Q lamHat m →
        SatisfiesLocalFluxAssumptions Q p hp hpn b I hI mSeq
            (fun ι j x => (U ι j).value x) ∧
          VagueTo Q mSeq m ∧
          -- `v_ι := û^ι`, with the gradient `Dû^ι`
          (∀ ι, IsLocalFluxLimit Q p hp hpn (fun j x => (U ι j).value x) (u ι) (G ι)) ∧
          TypeClaims (Q : Set (Fin (k + 1) → ℝ)) Q mSeq m) ∧
    -- (ii) boundary patches (Neumann problem)
    (P = Problem.neumann →
      ∀ (x₀ : Fin (k + 1) → ℝ) (r : ℝ), 0 < r → x₀ ∈ frontier (Ω : Set (Fin (k + 1) → ℝ)) →
      ∀ Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ),
        IsBoundaryChart Ω Ψ →
        closure (euclidBall x₀ r : Set (Fin (k + 1) → ℝ)) ⊆ Ψ.target →
        let O := (euclidBall x₀ r : Set (Fin (k + 1) → ℝ)) ∩ closure (Ω : Set (Fin (k + 1) → ℝ))
        ∀ (hO : IsFoldPatch Ω Ψ O) (Q : TopologicalSpace.Opens (Fin (k + 1) → ℝ)),
          (Q : Set (Fin (k + 1) → ℝ)) = foldedPatch Ω Ψ O hO →
        ∀ (mSeq : Fin I → ℕ → Radon.LocalSigned Q) (m : Radon.LocalSigned Q),
          (∀ ι j, Represents Q (foldMeasure Ω Ψ O hO
            (((volume.restrict (Ω : Set (Fin (k + 1) → ℝ))).comap
              (Subtype.val : ↥(closure (Ω : Set (Fin (k + 1) → ℝ))) → (Fin (k + 1) →
                  ℝ))).withDensityᵥ
                (fun x => f ι j (x : Fin (k + 1) → ℝ)))) (mSeq ι j)) →
          Represents Q (foldMeasure Ω Ψ O hO lamHatBar) m →
          SatisfiesLocalFluxAssumptions Q p hp hpn (foldField Ω Ψ hO.1 b) I hI mSeq
              (fun ι j => foldFunction Ω Ψ O hO (fun x => (U ι j).value x)) ∧
            VagueTo Q mSeq m ∧
            -- `v_ι := (û^ι)_Ψ`, with its weak gradient
            (∀ ι, ∃ GΨ : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ),
              IsLocalFluxLimit Q p hp hpn
                (fun j => foldFunction Ω Ψ O hO (fun x => (U ι j).value x))
                (foldFunction Ω Ψ O hO (u ι)) GΨ) ∧
            TypeClaims O Q mSeq m) := by
  exact ⟨lem_patch.interior P Ω hΩb hΩc hΩL p hp hpn b hb K lam hsep I hI f hf U hU hbdry
    u G hconv, lem_patch.boundary P Ω hΩb hΩc hΩL p hp hpn b hb K lam hsep I hI f hf U hU hbdry
    u G hconv⟩

end PLaplace.Paper

end
