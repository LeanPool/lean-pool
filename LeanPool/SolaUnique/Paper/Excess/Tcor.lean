/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Excess.THyp
public import LeanPool.SolaUnique.Frozen.Basic.Dot
public import LeanPool.SolaUnique.Frozen.Solution.IsAbsoluteRenormalizedDirichletSolution
public import LeanPool.SolaUnique.Frozen.Solution.IsAbsoluteRenormalizedNeumannSolution
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceGrad
public import Mathlib.MeasureTheory.VectorMeasure.Integral

import LeanPool.SolaUnique.Paper.Excess.Tcor.Regularity
import LeanPool.SolaUnique.Paper.Excess.Tcor.CompactValue
import LeanPool.SolaUnique.Paper.Excess.Tcor.BandLimit
import LeanPool.SolaUnique.Paper.Prelim.CapDec.Construction

/-!
# Renormalized formulation under (T) (`Tcor`)

Corollary `Tcor`, in the setting of Section 7:
under Assumption (T) (`HasUniformTruncationFluxBound`), with `μ` the measure of `(eq:T-mu)`,
`ū` is an absolute renormalized solution for `(a, μ, 0)` (Definition `defsol`), with zero trace
in the Dirichlet problem.

`μ` is fixed before the corollary by `(eq:T-mu)`: `∫_Ω a(x, Dū)·Dφ = ∫_𝓜 φ dμ` for every
admissible `φ` (`P.IsSmoothTest Ω`), which determines it. `Dū` is a field `G` with
`DT_k ū = 1_{|ū| < k} G` for every `k > 0` (`lem_trunc`, (ts1)), which determines it a.e. on `Ω`.
The load is `0`, and in the Dirichlet problem the trace is `0` in the trace space.
-/

public section

open MeasureTheory

namespace PLaplace.Paper

/-- `Tcor`: under (T), `ū` is an absolute renormalized solution for
`(a, μ, 0)`, with zero trace in the Dirichlet problem. -/
theorem Tcor {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ha : IsCaratheodory Ω a) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (ha0 : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), a x 0 = 0)
    (u : (Fin n → ℝ) → ℝ)
    -- Assumption (T)
    (_hT : HasUniformTruncationFluxBound P Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth ha0 u)
    -- `Dū` (lem:trunc, (ts1))
    (G : (Fin n → ℝ) → (Fin n → ℝ))
    (_hG : ∀ (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω p),
      w.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun x => trunc k hk (u x)) →
      (fun x => WithLp.ofLp (w.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
        fun x => if |u x| < k then G x else 0)
    -- `μ`, the measure of (eq:T-mu)
    (μ : SignedMeasure ↥(P.carrier Ω))
    (_hμ : ∀ φ : (Fin n → ℝ) → ℝ, P.IsSmoothTest Ω φ →
      μ.Integrable (fun x => φ (x : Fin n → ℝ)) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), dot (a x (G x)) (fun i => fderiv ℝ φ x (Pi.single i 1)) =
        ∫ᵛ x, φ (x : Fin n → ℝ) ∂<•μ) :
    match P, μ with
    | .dirichlet, μ => IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn a μ 0 0 u
    | .neumann, μ => IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn a μ 0 u := by
  obtain ⟨hum, hSob, hTrunc, ⟨ut, hutb, hut⟩, hTrace⟩ :=
    Tcor.regularity P Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth ha0 u _hT G _hG μ _hμ
  obtain ⟨E, _, _, _, hdec, _⟩ := cap_dec.construction P Ω hΩb hΩc hΩL p hp hpn μ
  let μd : SignedMeasure ↥(P.carrier Ω) := μ.restrict Eᶜ
  let μc : SignedMeasure ↥(P.carrier Ω) := μ.restrict E
  let μp : FiniteMeasure ↥(P.carrier Ω) := ⟨μc.toJordanDecomposition.posPart, inferInstance⟩
  let μm : FiniteMeasure ↥(P.carrier Ω) := ⟨μc.toJordanDecomposition.negPart, inferInstance⟩
  have hR4 := Tcor.compact_value P Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth ha0
    u _hT G _hG ut hutb hut μ _hμ μd μp μm hdec
  have hR5 := Tcor.band_limit P Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth ha0
    u _hT G _hG ut hutb hut μ _hμ μd μp μm hdec
  have hCommon : SatisfiesAbsoluteRenormalizedConditions P Ω hΩb hΩL p hp hpn a μ 0 u := by
    refine ⟨hum, G, ut, μd, μp, μm, hdec, hSob, hTrunc, hut, ?_, ?_, ?_⟩
    · intro f hf hSupp η hη v hv ηt hηt
      simpa only [zero_apply, add_zero] using
        hR4 f hf hSupp η hη v hv ηt hηt
    · simpa only [one_mul, ite_true] using (hR5 1 (Or.inl rfl)).2
    · simpa only [neg_mul, one_mul, ite_eq_right (by norm_num : (-1 : ℝ) ≠ 1)] using (hR5 (-1)
        (Or.inr rfl)).2
  cases P with
  | dirichlet => exact ⟨hCommon, hTrace rfl⟩
  | neumann => exact hCommon

end PLaplace.Paper

end
