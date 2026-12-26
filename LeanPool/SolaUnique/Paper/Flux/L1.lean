/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Common.Sobolev.SmoothTests
public import LeanPool.SolaUnique.Library.Measure.LocalSigned.Defs
public import LeanPool.SolaUnique.Library.Measure.LocalSigned.Opens
public import LeanPool.SolaUnique.Library.Sobolev.ACL.Defs
public import LeanPool.SolaUnique.Paper.Excess.Sosilem.BallEnergy
public import LeanPool.SolaUnique.Paper.Prelim.Centered
public import Mathlib.Topology.ContinuousMap.CompactlySupported

/-! # Flux: L1 -/

@[expose] public section

open Filter MeasureTheory Topology
open scoped CompactlySupported ENNReal

namespace PLaplace.Paper

/-- `L1`: standing assumptions (L) for Sections 3 and 4.

The two Jordan parts of each datum restrict to finite measures on every interior ball.
Their difference is tested by the frozen Dirichlet energy-measure condition in (L1).
The witnesses `G` and `H` are weak gradients of the approximants and limits. In (L3),
the gradient of the truncation at height `k` is represented by `G` on `{|v| < k}` and
zero elsewhere, as in the truncation chain rule. -/
def SatisfiesLocalFluxAssumptions {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) (hp : 2 < p) (hpn : p < n)
    (b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (I : ℕ) (_hI : 1 ≤ I)
    (mSeq : Fin I → ℕ → Radon.LocalSigned Q) (vSeq : Fin I → ℕ → (Fin n → ℝ) → ℝ) : Prop :=
  let hp1 : 1 ≤ p := le_of_lt (one_lt_two.trans hp)
  letI : Fact (1 ≤ p) := ⟨hp1⟩
  IsCenteredField Q p hp hpn b ∧
  ∃ G : Fin I → ℕ → (Fin n → ℝ) → (Fin n → ℝ),
    (∀ i j, MemSobolevLoc Q p hp1 (vSeq i j) (G i j)) ∧
    -- (L1)
    (∀ i j, (∀ (x₀ : Fin n → ℝ) (r : ℝ) (hr : 0 < r)
        (hBQ : closure (euclidBall x₀ r : Set (Fin n → ℝ)) ⊆ Q),
      let B := euclidBall x₀ r
      let hle : B ≤ Q := subset_closure.trans hBQ
      let incl : B → Q := Set.inclusion hle
      let finiteRestriction (μ : Measure Q) [IsLocallyFiniteMeasure μ] :
          IsFiniteMeasure (μ.comap incl) := by
        have hK : IsCompact ((Subtype.val : Q → Fin n → ℝ) ⁻¹' closure (B : Set (Fin n → ℝ))) := by
          rw [Subtype.isCompact_iff, Set.image_preimage_eq_of_subset
            (fun x hx => ⟨⟨x, hBQ hx⟩, rfl⟩)]
          exact (Metric.isBounded_ball.subset (euclidBall_subset_ball x₀ r)).isCompact_closure
        refine ⟨?_⟩
        rw [(TopologicalSpace.Opens.isOpenEmbedding_of_le hle).measurableEmbedding.comap_apply]
        exact (measure_mono (by
          rintro _ ⟨y, _, rfl⟩
          exact subset_closure y.property)).trans_lt (hK.measure_lt_top (μ := μ))
      letI := (mSeq i j).pos_lf
      letI := (mSeq i j).neg_lf
      letI := finiteRestriction (mSeq i j).pos
      letI := finiteRestriction (mSeq i j).neg
      IsBallEnergyMeasure x₀ r hr p
        (((mSeq i j).pos.comap incl).toSignedMeasure -
          ((mSeq i j).neg.comap incl).toSignedMeasure)) ∧
      ∀ φ : (Fin n → ℝ) → ℝ, Problem.dirichlet.IsSmoothTest Q φ →
        IntegrableOn (fun x => dot (b x (G i j x)) (WithLp.ofLp (smoothGradient φ x))) Q ∧
        (∫ x in (Q : Set (Fin n → ℝ)),
          dot (b x (G i j x)) (WithLp.ofLp (smoothGradient φ x))) =
          (∫ x : Q, φ x ∂(mSeq i j).pos) - ∫ x : Q, φ x ∂(mSeq i j).neg) ∧
    -- (L2)
    (∃ m : Radon.LocalSigned Q, ∀ (i : Fin I) (φ : C_c(Q, ℝ)),
      Tendsto (fun j => (∫ x, φ x ∂(mSeq i j).pos) - ∫ x, φ x ∂(mSeq i j).neg)
        atTop (𝓝 ((∫ x, φ x ∂m.pos) - ∫ x, φ x ∂m.neg))) ∧
    -- (L3)
    (∃ (v : Fin I → (Fin n → ℝ) → ℝ) (H : Fin I → (Fin n → ℝ) → (Fin n → ℝ)),
      ∀ i, (∀ (s : ℝ) (hs : 1 ≤ s), s < sStar n p hp hpn →
        MemSobolevLoc Q s hs (v i) (H i) ∧
        ∀ V : TopologicalSpace.Opens (Fin n → ℝ),
          IsCompact (closure (V : Set (Fin n → ℝ))) → closure (V : Set (Fin n → ℝ)) ⊆ Q →
          let μ := volume.restrict (V : Set (Fin n → ℝ))
          Tendsto (fun j => eLpNorm (vSeq i j - v i) (ENNReal.ofReal s) μ) atTop (𝓝 0) ∧
          Tendsto (fun j => eLpNorm (fun x => len (G i j x - H i x)) (ENNReal.ofReal s) μ)
            atTop (𝓝 0)) ∧
        ∀ (k : ℝ), 0 < k → ∀ (x₀ : Fin n → ℝ) (r : ℝ), 0 < r →
          closure (euclidBall x₀ r : Set (Fin n → ℝ)) ⊆ Q →
          (⨆ j : ℕ, ∫⁻ x in (euclidBall x₀ r : Set (Fin n → ℝ)),
            ENNReal.ofReal (len (if |vSeq i j x| < k then G i j x else 0) ^ p)) < ⊤)

end PLaplace.Paper

end
