/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Pure.S1
public import LeanPool.SolaUnique.Paper.Pure.Separation.Neighborhoods
import LeanPool.SolaUnique.Paper.Pure.Separation.Step4
public import LeanPool.SolaUnique.Frozen.Measure.IsCapacitaryDecomposition
public import LeanPool.SolaUnique.Frozen.Measure.IsStrictlyConvergent
public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

/-! # Pure: Separation -/

public section

open Filter MeasureTheory Topology

namespace PLaplace.Paper

open Classical in
/-- `lem:separation`: separation. For a finite signed
measure `λ` on `𝓜` (with `λ(Ω̄) = 0` in the Neumann problem) and `ε > 0` there are pairwise
disjoint compact `K¹, …, K⁴ ⊂ 𝓜` and a Borel `d : 𝓜 → [0, 1]`, depending only on `λ` and `ε`,
such that the sets `𝒩ⁱ` of (eq:Ni) are relatively open in `𝓜` and pairwise disjoint, and:
(sp1) `λ̂ := d λ` satisfies `‖λ - λ̂‖ ≤ 2ε`, `λ̂(Ω̄) = 0` (Neumann), and
`λ̂ = λ̂¹ - λ̂² + λ̂³ - λ̂⁴` with `λ̂ⁱ ≥ 0` carried by `Kⁱ`, `λ̂¹, λ̂²` not charging polar sets and
`λ̂³, λ̂⁴` carried by polar sets; thus `λ̂_d = λ̂¹ - λ̂²`, `λ̂_c⁺ = λ̂³`, `λ̂_c⁻ = λ̂⁴`;
(sp2) for `f_j ∈ L^∞(Ω)` with compact support in `Ω`, `∫_Ω f_j dx = 0` (Neumann) and
`f_j dx → λ` strictly on `𝓜`, there are `f̂_j ∈ L^∞(Ω)` with compact support in `Ω` such that
(a) `0 ≤ f̂_j^± ≤ f_j^±`, `limsup_j ‖f_j - f̂_j‖_{L¹(Ω)} ≤ 2ε`, `∫_Ω f̂_j dx = 0` (Neumann);
(b) `σᵢ f̂_j ≥ 0` on `𝒩ⁱ` for all `i, j`, and for every `δ > 0` there is `j_δ` such that `f̂_j`
vanishes outside `⋃ᵢ {dist(·, Kⁱ) < δ}` for `j ≥ j_δ`;
(c) `∫_{𝒩ⁱ} φ σᵢ f̂_j dx → ∫_𝓜 φ dλ̂ⁱ` for every `φ ∈ C(Ω̄)` and every `i`; in particular
`f̂_j dx → λ̂` strictly on `𝓜`.
Indices `0, 1, 2, 3 : Fin 4` stand for `1, 2, 3, 4`. The pieces with their properties are the
separated measure `IsSeparatedMeasure` of `S1`, and `𝒩ⁱ` is `separationNbhd`. `d λ` is
`d λ⁺ - d λ⁻` for the Jordan decomposition. Sign, support and pointwise bounds of the `L^∞`
classes are almost-everywhere statements in `Ω`, as in `S1`. -/
theorem lem_separation {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) (hp : 2 < p) (hpn : p < n) (P : Problem)
    (lam : SignedMeasure ↥(P.carrier Ω)) (hbal : P = .neumann → lam Set.univ = 0)
    (ε : ℝ) (hε : 0 < ε) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    let μΩ := volume.restrict (Ω : Set (Fin n → ℝ))
    -- the measure `f dx` on `𝓜`
    let dens (f : (Fin n → ℝ) → ℝ) : SignedMeasure ↥(P.carrier Ω) :=
      (volume.comap (Subtype.val : ↥(P.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
        (fun x => f (x : Fin n → ℝ))
    ∃ (K : Fin 4 → Set ↥(P.carrier Ω)) (d : ↥(P.carrier Ω) → ℝ)
      (lamHat : Fin 4 → FiniteMeasure ↥(P.carrier Ω))
      (hsep : IsSeparatedMeasure p hp P Ω hΩb K lamHat),
      let N := separationNbhd P Ω K hsep.compact hsep.disjoint
      -- `λ̂ = d λ`
      let lamD : SignedMeasure ↥(P.carrier Ω) :=
        lam.toJordanDecomposition.posPart.withDensityᵥ d -
          lam.toJordanDecomposition.negPart.withDensityᵥ d
      -- `d` is Borel with values in `[0, 1]`
      (Measurable d ∧ ∀ x, d x ∈ Set.Icc (0 : ℝ) 1) ∧
      -- the `𝒩ⁱ` are relatively open and pairwise disjoint
      ((∀ i, IsOpen (N i)) ∧ Pairwise (Function.onFun Disjoint N)) ∧
      -- (sp1)
      (SignedMeasure.totalVariation (lam - lamD) Set.univ ≤ ENNReal.ofReal (2 * ε) ∧
        (P = .neumann → lamD Set.univ = 0) ∧
        separatedCombination P Ω lamHat = lamD ∧
        IsCapacitaryDecomposition p P Ω hΩb lamD
          ((lamHat 0 : Measure ↥(P.carrier Ω)).toSignedMeasure -
            (lamHat 1 : Measure ↥(P.carrier Ω)).toSignedMeasure)
          (lamHat 2) (lamHat 3)) ∧
      -- (sp2)
      ∀ f : ℕ → (Fin n → ℝ) → ℝ,
        (∀ j, MemLp (f j) ⊤ μΩ) →
        (∀ j, ∃ C : Set (Fin n → ℝ), IsCompact C ∧ C ⊆ Ω ∧ ∀ᵐ x ∂μΩ, x ∉ C → f j x = 0) →
        (P = .neumann → ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), f j x = 0) →
        IsStrictlyConvergent P Ω hΩb (fun j => dens (f j)) lam →
        ∃ fHat : ℕ → (Fin n → ℝ) → ℝ,
          (∀ j, MemLp (fHat j) ⊤ μΩ) ∧
          (∀ j, ∃ C : Set (Fin n → ℝ), IsCompact C ∧ C ⊆ Ω ∧
            ∀ᵐ x ∂μΩ, x ∉ C → fHat j x = 0) ∧
          -- (a)
          ((∀ j, ∀ᵐ x ∂μΩ,
              (0 ≤ max (fHat j x) 0 ∧ max (fHat j x) 0 ≤ max (f j x) 0) ∧
              (0 ≤ max (-fHat j x) 0 ∧ max (-fHat j x) 0 ≤ max (-f j x) 0)) ∧
            atTop.limsup (fun j => eLpNorm (f j - fHat j) 1 μΩ) ≤ ENNReal.ofReal (2 * ε) ∧
            (P = .neumann → ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), fHat j x = 0)) ∧
          -- (b)
          ((∀ i j, ∀ᵐ x ∂μΩ, x ∈ Subtype.val '' N i → 0 ≤ separationSign i * fHat j x) ∧
            ∀ δ : ℝ, 0 < δ → ∃ jδ : ℕ, ∀ j, jδ ≤ j →
              ∀ᵐ x ∂μΩ,
                (∀ i, ENNReal.ofReal δ ≤ ⨅ y ∈ K i, ENNReal.ofReal (len (x - (y : Fin n → ℝ)))) →
                  fHat j x = 0) ∧
          -- (c)
          ((∀ (φ : C(↥(closure (Ω : Set (Fin n → ℝ))), ℝ)) (i : Fin 4),
              Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)) ∩ Subtype.val '' N i,
                  (if hx : x ∈ closure (Ω : Set (Fin n → ℝ)) then φ ⟨x, hx⟩ else 0) *
                    (separationSign i * fHat j x))
                atTop
                (𝓝 (∫ y, φ ⟨y, carrier_subset_closure P Ω y.2⟩
                  ∂(lamHat i : Measure ↥(P.carrier Ω))))) ∧
            IsStrictlyConvergent P Ω hΩb (fun j => dens (fHat j)) lamD) := by
  classical
  let : Fact (1 ≤ p) := ⟨by linarith⟩
  dsimp only
  obtain ⟨lamd, lamp, lamm, hdec, C, K, hC, hCd, _, _, _, hK, hKd, hKC, hParts, hCar,
    _, hC₂, hC₃⟩ := lem_separation.step1 P Ω hΩb hΩc hΩL p hp hpn lam ε hε
  have hRest := fun i => (hParts i).1
  obtain ⟨d, A, _, _, hd, hdm, hComb, _, hWeight, hSep, _, _, hDec, hTVle, hTV, _, _⟩ :=
    lem_separation.step2 P Ω hΩb hΩc hΩL p hp hpn lam lamd lamp lamm hdec hbal ε hε
      C K hC hCd hK hKd (fun i => (hKC i).1) hC₂ hC₃ hCar (fun i => (hKC i).2) hRest
  have hNb := (separationNbhd_spec P Ω K hSep.compact hSep.disjoint).2
  have hLe : ENNReal.ofReal ε ≤ ENNReal.ofReal (2 * ε) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨K, d, A, hSep, ⟨hdm, hd⟩, hNb, ⟨hTVle.trans hLe, ?_, hComb, hDec⟩, ?_⟩
  · intro hP
    rw [← hComb]
    exact hSep.neumann hP
  · intro f hf hfSupp hfMean hfStrict
    let pieces : Fin 4 → FiniteMeasure ↥(P.carrier Ω) :=
      ![⟨lamd.toJordanDecomposition.posPart, inferInstance⟩,
        ⟨lamd.toJordanDecomposition.negPart, inferInstance⟩, lamp, lamm]
    obtain ⟨r, fHat, hrLp, hr, hDisj, hShrink, hWeak, hSum, hfHat, hfHatSupp, hDom, hMean,
      hOn, hSign, hSupp, hLoss, _⟩ :=
        lem_separation.step3 P Ω hΩb hΩL K hK hKd lam pieces f hRest hf hfSupp hfMean hfStrict
    let lamD : SignedMeasure ↥(P.carrier Ω) :=
      lam.toJordanDecomposition.posPart.withDensityᵥ d -
        lam.toJordanDecomposition.negPart.withDensityᵥ d
    obtain ⟨hNeighborhood, hStrict, hLossLim, hLossBound⟩ :=
      lem_separation.step4 P Ω hΩb hΩL p hp K pieces A hSep lam lamD ε hε f fHat r hRest
        hWeight hComb hTV hTVle hf hfHat hfStrict hrLp (fun j i x => (hr j i x).1)
        hDisj hWeak hSum hOn hSupp hLoss
    refine ⟨fHat, hfHat, hfHatSupp, ⟨fun j => Eventually.of_forall (hDom j),
      hLossLim.limsup_eq.trans_le hLossBound, hMean⟩, ⟨fun i j => Eventually.of_forall (hSign j i),
      ?_⟩, hNeighborhood, hStrict⟩
    intro δ hδ
    obtain ⟨jδ, hjδ⟩ := hShrink δ hδ
    refine ⟨jδ, fun j hj => Eventually.of_forall fun x hx => ?_⟩
    rw [hSum j x]
    exact Finset.sum_eq_zero fun i _ => by
      rw [hjδ j hj i x (hx i), mul_zero, mul_zero]

end PLaplace.Paper

end
