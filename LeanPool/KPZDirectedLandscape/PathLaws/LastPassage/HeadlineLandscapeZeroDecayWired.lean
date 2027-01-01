/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HeadlineLandscapeZeroDecay
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HeadlineLandscapeNearbyModulusWired
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HeadlineSheetOnePointTail

/-! # Headline landscape zero decay wired -/

@[expose] public section
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory
open PathLaws PathLaws.BrownianBridgeGibbs PathLaws.DL
noncomputable section
local notation "Sheet" => C(ℝ × ℝ, ℝ)
local notation "X" => {p : Fin 4 → ℝ // p 2 < p 3}
local notation "Field" => C(X, ℝ)
local notation "δ[" p "]" => (p.1 3 - p.1 2)
local notation "Center[" g "," p "]" => (g p + (p.1 0 - p.1 1)^2 / δ[p])
local macro "paddedLaw" : term =>
  `(fun n : ℕ => (rescaledBrownianMelonLaw ⟨n + 1, Nat.succ_pos n⟩).map
    (fun f i => if h : i < n + 1 then f ⟨i, h⟩ else 0))

namespace PathLaws.DL

/-- DOV `P:zero-decay`, from the one point tail, nearby modulus, and
compact edge tail estimates. -/
theorem continuumDyadicExtension_zero_decay
    (L : ProbabilityMeasure LineEnsemble) (hL : Tendsto paddedLaw atTop (𝓝 L))
    (σ : ProbabilityMeasure Sheet) (hσ : IsAirySheetLaw L σ)
    (P : ProbabilityMeasure DyadicLandscape) (hP : IsDyadicLandscapeLaw σ P)
    (G : DyadicLandscape → Field) (hG : Measurable G)
    (hAgree : ∀ᵐ f ∂P.toMeasure, (∀ I : DyadicInterval, continuumLandscapeSlab I.val.1.val
        I.val.2.val I.property
      (G f) = (f) I))
    (hEdges : ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ B : CompactModulusDyadicBox,
      ∃ (K : ℤ) (hK : ∀ j, compactEdgeBaseExponent B j ≤ (compactEdgePower j : ℤ) * K),
        Real.sqrt B.H ≤ (2 : ℝ) ^ K ∧ (2 : ℝ) ^ K ≤ 4 * Real.sqrt B.b ∧
        ∃ A : DyadicLandscape → ℝ, Measurable A ∧ (∀ f, 0 ≤ A f) ∧
          (∀ᵐ f ∂P.toMeasure, ∀ (i : Fin 4) (n : ℕ) (e : compactEdgeFamily B K i n),
            compactEdgeIncrement B K hK i n e f ≤
              A f * (compactEdgeMesh B K i e.val.1 n) ^
                (if e.val.1.val < 2 then (1 : ℝ) / 2 else (1 : ℝ) / 3) *
              ((n : ℝ) + 1) ^
                (1 / (if e.val.1.val < 2 then (2 : ℝ) else (3 : ℝ) / 2))) ∧
          ∀ m : ℝ, 0 < m → P.toMeasure.real {f | m < A f} ≤
            C * B.b ^ 10 * B.ε⁻¹ ^ 6 * Real.exp (-D * m ^ ((3 : ℝ) / 2))) :
    ∃ A a : ℝ, 0 < A ∧ 0 < a ∧
      ∀ b : ℝ, 2 ≤ b → ∃ H : Field → ℝ, Measurable H ∧ (∀ g, 0 ≤ H g) ∧
        (∀ m : ℝ, 0 < m → (P.map G).toMeasure.real {g | m < H g} ≤
          A * b ^ 12 * Real.exp (-a * m ^ ((3 : ℝ) / 2))) ∧
        (∀ᵐ g ∂(P.map G).toMeasure, ∀ p : X, ‖p.val‖ ≤ b →
          |Center[g,p]| ≤ H g * δ[p] ^ ((1 : ℝ) / 3) *
            (Real.log (4 * b / δ[p])) ^ ((4 : ℝ) / 3)) := by
  exact continuumDyadicExtension_zero_decay_of_deps
    airySheet_actual_scaled_one_point_tail continuum_modulus_nearby_of_edges
    L hL σ hσ P hP G hG hAgree hEdges

end PathLaws.DL

end
