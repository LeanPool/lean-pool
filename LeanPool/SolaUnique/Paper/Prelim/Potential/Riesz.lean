/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Prelim.SsecSuperharmonic
public import LeanPool.SolaUnique.Library.Positive.RieszMeasure.Defs
public import LeanPool.SolaUnique.Library.Common.EuclideanBalls
public import LeanPool.SolaUnique.Frozen.Definitions
public import Mathlib.MeasureTheory.Function.EssSup
import LeanPool.SolaUnique.Paper.Prelim.Fieldlem
import LeanPool.SolaUnique.Paper.Prelim.Potential.CapPrecise
import LeanPool.SolaUnique.Library.Positive.RieszMeasure.Measure
import LeanPool.SolaUnique.Library.Positive.UpperTruncation.Envelope
import LeanPool.SolaUnique.Library.Positive.UpperTruncation.FixedPoint
import LeanPool.SolaUnique.Paper.Prelim.Potential.Conversions

/-!
# Riesz measure and the upper caps of a superharmonic function (`thm:potential#riesz`)

Part (p-b) of Proposition `thm:potential`:
"Let `u` be `b`-superharmonic in `Q`. Then `u(x) = ess liminf_{y→x} u(y)` holds for every `x ∈ Q`;
for every `k ∈ ℝ` the function `min{u, k}` belongs to `W^{1,p}_loc(Q)` and is a weak supersolution
in `Q`; `u ∈ W^{1,s}_loc(Q)` for every `1 ≤ s < s*`; and there exists a unique nonnegative Radon
measure `μ = μ[u]` on `Q`, the Riesz measure of `u`, such that `∫_Q b(x,Du)·Dφ dx = ∫_Q φ dμ`
holds for all `φ ∈ C_c^∞(Q)`. Moreover, for every `k ∈ ℝ` the function `min{u, k}` coincides
quasi everywhere in `Q` with its quasi continuous representative."

The clause (p-b) of `thm_potential`, word for word, for a centered field `b` in `Q`
(`IsCenteredField`; the constants `ν, Λ` are not used by this clause). As there:
`ess liminf_{y→x} u(y) = lim_{r→0} ess inf_{B_r(x)} u`; `u` is finite a.e. in `Q`, and
`u ∈ W^{1,s}_loc(Q)` with one weak gradient for all `s`; the Riesz measure is
`Positive.IsRieszMeasure` (a regular locally finite measure on `Q` with the identity for the
smooth tests); the last sentence is for every quasi continuous representative on `Q`.
-/

@[expose] public section

open MeasureTheory Filter Topology

open scoped ContDiff

namespace PLaplace.Paper

/-- `thm:potential#riesz`: for `b`-superharmonic `u` in `Q`, the pointwise
identity `u = ess liminf u`, the upper caps are weak supersolutions, `u ∈ W^{1,s}_loc(Q)` for
`1 ≤ s < s*`, the Riesz measure exists and is unique, and the upper caps agree quasi everywhere
with their quasi continuous representatives. -/
theorem thm_potential.riesz {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) (hp : 2 < p) (hpn : p < n) (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (hbc : IsCenteredField Q p hp hpn b) (u : (Fin n → ℝ) → EReal)
    (hu : IsSuperharmonic Q p hp hpn b hbc u) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    (∀ x ∈ (Q : Set (Fin n → ℝ)),
      Tendsto (fun r => essInf u (volume.restrict (euclidBall x r : Set (Fin n → ℝ))))
        (𝓝[>] 0) (𝓝 (u x))) ∧
    (∀ k : ℝ,
      IsLocalWeakSolution Q p hp hpn b hbc (fun x => (min (u x) (k : EReal)).toReal) .gt) ∧
    (∀ᵐ x ∂volume.restrict (Q : Set (Fin n → ℝ)), u x ≠ ⊤) ∧
    (∃ G : (Fin n → ℝ) → (Fin n → ℝ), ∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn →
      MemSobolevLoc Q s hs (fun x => (u x).toReal) G) ∧
    (∃! μ : Measure Q, Positive.IsRieszMeasure Q b u μ) ∧
    (∀ (k : ℝ) (f : (Fin n → ℝ) → ℝ), IsQuasiContinuousOn p (Q : Set (Fin n → ℝ)) f →
      f =ᵐ[volume.restrict (Q : Set (Fin n → ℝ))]
        (fun x => (min (u x) (k : EReal)).toReal) →
      QuasiEverywhereOn p (Q : Set (Fin n → ℝ))
        (fun x => f x = (min (u x) (k : EReal)).toReal)) := by
  let : Fact (1 ≤ p) := ⟨by linarith⟩
  obtain ⟨ν, Λ, hb⟩ := hbc
  obtain ⟨hνΛ, hstr, hmono⟩ := centered_structure hb
  have hsuper := positive_superharmonic hνΛ hstr hmono hu
  have huLower := Positive.eq_lowerRep_of_bSuper ⟨hp, hpn⟩ hνΛ hstr hmono hsuper
  obtain ⟨hfin, -⟩ := Positive.finiteAE_locLp_of_bSuper ⟨hp, hpn⟩ hνΛ hstr hmono hsuper
  obtain ⟨G, hG, -⟩ := Positive.exists_weakGradient_upperCaps ⟨hp, hpn⟩ hνΛ hstr hmono hsuper
  refine ⟨?_, ?_, hfin.mono (fun _ hx => hx.2), ⟨G, hG⟩,
    Positive.existsUnique_rieszMeasure ⟨hp, hpn⟩ hνΛ hstr hmono hsuper,
    thm_potential.cap_precise Q p hp hpn b ⟨ν, Λ, hb⟩ u hu⟩
  · intro x hx
    have hlim := Positive.tendsto_ballInf_lowerRep Q u hx
    have he := huLower hx
    change u x = ⨆ r : {r : ℝ // 0 < r},
      essInf u (volume.restrict ((Q : Set (Fin n → ℝ)) ∩ euclidBall x r.val)) at he
    rw [← he] at hlim
    refine hlim.congr' ?_
    obtain ⟨δ, hδ, hB⟩ := Metric.isOpen_iff.mp Q.isOpen x hx
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    have hsub : (euclidBall x r : Set (Fin n → ℝ)) ⊆ Q :=
      (euclidBall_subset_ball x r).trans ((Metric.ball_subset_ball hr.2.le).trans hB)
    rw [Set.inter_eq_right.mpr hsub]
  · intro k
    obtain ⟨H, _, hH, hT⟩ := Positive.super_upperCap_of_bSuper ⟨hp, hpn⟩ hνΛ hstr hmono hsuper k
    exact ⟨H, hH, fun φ hφ hc hs h0 => (hT φ hφ hc hs h0).2⟩

end PLaplace.Paper

end
