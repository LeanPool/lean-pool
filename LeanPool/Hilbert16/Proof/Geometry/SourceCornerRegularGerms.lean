/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostNominalSaddleChartData

/-! # Regular passage germs before identifying their moving centers
Source: manuscript §2.4, lines 253–274; PROOF_ROUTE Section 2 items 4–5.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16
open HostSourceFamily HostSectionGaps HostCyclicPassage

/-- Smooth finite-time passage germs on the original physical sections and the
supplied chart faces. The nominal scalar maps vanish and have nonzero slopes.
Moving branch-center identities and slope signs are separate obligations.
Source: manuscript §2.4, lines 269–274. DAG: D_SourceCornerRegularGerms.
All maps are data; no field is defined by a postponed proof. -/
structure SourceCornerRegularGerms {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ}
    (D₀ : HostSectionGaps.Data d T) (k : Edge s)
    (C : HostNominalSaddleChartData D₀ k) (u v : ℝ) where
  /-- Parameter neighborhood on which the local data hold. -/
  W : Set (Parameters s)
  /-- Stable coordinate rate in the factorized saddle field. -/
  A : Set (Parameters s × ℝ)
  /-- Unstable coordinate rate in the factorized saddle field. -/
  B : Set (Parameters s × ℝ)
  /-- Data for the section or branch where the trajectory enters. -/
  incoming : Parameters s → ℝ → ℝ
  /-- Data for the section or branch where the trajectory exits. -/
  outgoing : Parameters s → ℝ → ℝ
  /-- Slope parameter of the incoming regular transition germ. -/
  a : Parameters s → ℝ → ℝ
  /-- Positive rate lower bound used by the chart construction. -/
  c : Parameters s → ℝ → ℝ
  open_W : IsOpen W
  zero_W : (0 : Parameters s) ∈ W
  sub_W : W ⊆ C.W
  open_A : IsOpen A
  zero_A : (0, 0) ∈ A
  open_B : IsOpen B
  zero_B : (0, 0) ∈ B
  incoming_smooth : ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ incoming z.1 z.2) A
  outgoing_smooth : ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ outgoing z.1 z.2) B
  a_smooth : ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ a z.1 z.2) A
  c_smooth : ContDiffOn ℝ ∞ (fun z : Parameters s × ℝ ↦ c z.1 z.2) B
  incoming_zero : incoming 0 0 = 0
  outgoing_zero : outgoing 0 0 = 0
  incoming_regular : deriv (incoming 0) 0 ≠ 0
  outgoing_regular : deriv (outgoing 0) 0 ≠ 0
  incoming_path : ∀ p ∈ W, ∀ x, (p, x) ∈ A →
    x ∈ centeredInterval D₀ p (previous k) ∧ 0 < a p x ∧
    ∃ α : ℝ → Hilbert16Target.Plane,
      IsIntegralCurveOn α (fun _ ↦ parameterField d T p) (Icc 0 (a p x)) ∧
      α 0 = centeredParametrization D₀ p (previous k) x ∧
      α (a p x) = C.H p (u, incoming p x)
  outgoing_path : ∀ p ∈ W, ∀ y, (p, y) ∈ B →
    outgoing p y ∈ centeredInterval D₀ p k ∧ 0 < c p y ∧
    ∃ γ : ℝ → Hilbert16Target.Plane,
      IsIntegralCurveOn γ (fun _ ↦ parameterField d T p) (Icc 0 (c p y)) ∧
      γ 0 = C.H p (y, v) ∧
      γ (c p y) = centeredParametrization D₀ p k (outgoing p y)

end Hilbert16
