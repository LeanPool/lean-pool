/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.ExactPowerFlows
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import LeanPool.Hilbert16.Proof.FinitePathRegularity.ChartExtension
public import LeanPool.Hilbert16.Proof.FinitePathRegularity.ConjugateNeighborhood
public import LeanPool.Hilbert16.Proof.FinitePathRegularity.LocalInverseTube

/-! # Common legal neighborhoods of finite paths and their transitions

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §1.1, lines 53–68,
and §3.3, lines 330–355. Node `C07_FinitePathLegalNeighborhood`.
The chart and regularity predicates are expanded in this statement to avoid importing
its consumer `Paper.FinitePathRegularity`. No new chart or flow definition is introduced.
-/

@[expose] public section

namespace Hilbert16.FinitePathRegularity
open Set

/-- All prefixes, reverse prefixes and transitions have one analytic legal neighborhood.

Source: §1.1, lines 53–68; §3.3, lines 330–355; proof-route §3, item 3.

Proof: Extend each supplied word's legal compact interval to an open legal interval.
Intersect it with the chart source. Both the word and the chart are analytic there,
and agree on the nonempty interior of the original interval. The real analytic
identity theorem extends their equality throughout this connected intersection.
Do the same for each inverse representation on the image compact interval. The
image is a nondegenerate compact interval because the chart is continuous and has
positive derivative. This applies to every used label and to χ.

Each source step is the supplied forward chart word, the two exact flow atoms, and
its inverse chart word. At zero parameter the flow is identity; all its internal
bases are positive. Construct the finite inventory of every prefix, reverse prefix,
transition, reversed transition and both round trips. Their zero-time inner chart
inputs are in the extended chart intervals, and every atom prefix is positive on
J. Retain all these strict domain conditions as finitely many continuous inequalities.
The uniform legal tube theorem and compactness provide a common parameter interval
and spatial neighborhood satisfying every condition. Since J is an interval, shrink
the spatial neighborhood to a positive open interval U containing J, also inside
χ.target with χ.symm(U) in all the used chart sources. Induction on the atoms gives
joint analyticity, and induction on the chart composition gives agreement with the
specified expressions throughout all round trips.

Cancel the exact flows with their sign-reversed flows and cancel the genuine chart
pairs. Reversal cancels each path and each transition in both orders. The second
halves of the round trips provide legality and representation equality on the actual
moving images, with no assertion that an image lies in U. Finally a legal atom has
positive spatial derivative c*ν*x^(ν-1); multiply along the finite word, including
derivative one for an empty word. Analyticity gives continuity, so the positive
derivative criterion on the convex interval U gives strict monotonicity.

Only finitely many labels occur, even if the label type is infinite. Empty paths
retain the χ.symm/χ round trip. The exact power-flow lemmas apply for every natural
m, including zero. No net-zero increment or compact self-map assumption is used.
-/
theorem finite_path_legal_neighborhood {ι : Type*} (m : ℕ) (c : List (ι × ℝ))
    (B : ι → OpenPartialHomeomorph ℝ ℝ) (χ : OpenPartialHomeomorph ℝ ℝ)
    (W G : ι → PositiveWord) (X Xinv : PositiveWord)
    (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (hB : ∀ s ∈ c,
      Icc a b ⊆ (B s.1).source ∧ (B s.1).source ⊆ Ioi 0 ∧ (B s.1).target ⊆ Ioi 0 ∧
      OrdConnected (B s.1).source ∧ OrdConnected (B s.1).target ∧
      AnalyticOnNhd ℝ (fun x ↦ B s.1 x) (B s.1).source ∧
      AnalyticOnNhd ℝ (fun y ↦ (B s.1).symm y) (B s.1).target ∧
      (∀ x ∈ (B s.1).source, 0 < deriv (fun y ↦ B s.1 y) x) ∧
      (W s.1).LegalOn (Icc a b) ∧ (G s.1).LegalOn (B s.1 '' Icc a b) ∧
      EqOn (W s.1).eval (fun x ↦ B s.1 x) (Icc a b) ∧
      EqOn (G s.1).eval (fun y ↦ (B s.1).symm y) (B s.1 '' Icc a b))
    (hχ : Icc a b ⊆ χ.source ∧ χ.source ⊆ Ioi 0 ∧ χ.target ⊆ Ioi 0 ∧
      OrdConnected χ.source ∧ OrdConnected χ.target ∧
      AnalyticOnNhd ℝ (fun x ↦ χ x) χ.source ∧
      AnalyticOnNhd ℝ (fun y ↦ χ.symm y) χ.target ∧
      (∀ x ∈ χ.source, 0 < deriv (fun y ↦ χ y) x) ∧
      X.LegalOn (Icc a b) ∧ Xinv.LegalOn (χ '' Icc a b) ∧
      EqOn X.eval (fun x ↦ χ x) (Icc a b) ∧
      EqOn Xinv.eval (fun y ↦ χ.symm y) (χ '' Icc a b)) :
    let J : Set ℝ := χ '' Icc a b
    let step : ℝ → (ι × ℝ) → ℝ → ℝ := fun η s x ↦
      (B s.1).symm ((ExactPowerFlows.word m (-s.2) η).eval (B s.1 x))
    let run : ℝ → List (ι × ℝ) → ℝ → ℝ := fun η path x ↦
      path.foldl (fun y s ↦ step η s y) x
    let E : ℕ → ℝ → ℝ → ℝ := fun j η z ↦ χ (run η (c.take j) (χ.symm z))
    let Einv : ℕ → ℝ → ℝ → ℝ := fun j η z ↦
      χ (run η (ExactPowerFlows.reverseIncrements (c.take j)) (χ.symm z))
    let EW : ℕ → ℝ → PositiveWord := fun j η ↦
      Xinv ++ ExactPowerFlows.conjugateSequence m W G (c.take j) η ++ X
    let EWInv : ℕ → ℝ → PositiveWord := fun j η ↦
      Xinv ++ ExactPowerFlows.conjugateSequence m W G
        (ExactPowerFlows.reverseIncrements (c.take j)) η ++ X
    let Regular := fun (f g : ℝ → ℝ → ℝ) (W G : ℝ → PositiveWord)
      (ε : ℝ) (U : Set ℝ) ↦
        AnalyticOnNhd ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2) (Ioo (-ε) ε ×ˢ U) ∧
        AnalyticOnNhd ℝ (fun p : ℝ × ℝ ↦ g p.1 p.2) (Ioo (-ε) ε ×ˢ U) ∧
        ∀ η : ℝ, |η| < ε →
          (W η).LegalOn U ∧ (G η).LegalOn U ∧
          EqOn (W η).eval (f η) U ∧ EqOn (G η).eval (g η) U ∧
          (W η).LegalOn (g η '' U) ∧ (G η).LegalOn (f η '' U) ∧
          EqOn (W η).eval (f η) (g η '' U) ∧ EqOn (G η).eval (g η) (f η '' U) ∧
          StrictMonoOn (f η) U ∧ StrictMonoOn (g η) U ∧
          (∀ z ∈ U, 0 < deriv (f η) z ∧ 0 < deriv (g η) z) ∧
          (∀ z ∈ U, g η (f η z) = z ∧ f η (g η z) = z)
    ∃ ε : ℝ, 0 < ε ∧ ∃ U : Set ℝ,
      IsOpen U ∧ OrdConnected U ∧ J ⊆ U ∧ U ⊆ Ioi 0 ∧ U ⊆ χ.target ∧
      (∀ s ∈ c, χ.symm '' U ⊆ (B s.1).source) ∧
      (∀ j : ℕ, j ≤ c.length → Regular (E j) (Einv j) (EW j) (EWInv j) ε U) ∧
      (∀ j k : ℕ, j ≤ c.length → k ≤ c.length →
        Regular
          (fun η z ↦ E j η (Einv k η z)) (fun η z ↦ E k η (Einv j η z))
          (fun η ↦ EWInv k η ++ EW j η) (fun η ↦ EWInv j η ++ EW k η) ε U) := by
  apply finite_path_local_inverse_tube m c B χ W G X Xinv a b ha hab
  · intro s hs
    obtain ⟨hI, _, hTp, hSc, hTc, hBa, hGa, _, hW, hG, heW, heG⟩ := hB s hs
    obtain ⟨V, hVo, hIV, hVS, hWV, hGV, heWV, heGV⟩ :=
      chart_word_extension (B s.1) (W s.1) (G s.1) a b hab hI hSc hTc
        hBa hGa hW hG heW heG
    refine ⟨hI, ?_, ?_⟩
    · intro δ x hx
      dsimp only
      rw [ExactPowerFlows.word_zero m (-δ) (B s.1 x)
        (hTp ((B s.1).map_source (hI hx))), (B s.1).left_inv (hI hx)]
    · intro δ
      obtain ⟨S, hSo, hSzero, hSgood⟩ :=
        chart_conjugate_neighborhood m (B s.1) (W s.1) (G s.1) V hVo hVS hTp
          hBa hGa hWV hGV heWV heGV δ
      exact ⟨S, hSo, fun x hx ↦ hSzero x (hIV hx), fun q hq ↦ (hSgood q hq).2.2⟩
  · obtain ⟨hI, _, hTp, hSc, hTc, hBa, hGa, _, hX, hXi, heX, heXi⟩ := hχ
    exact ⟨hI, hTp, hBa, hGa,
      chart_word_extension χ X Xinv a b hab hI hSc hTc hBa hGa hX hXi heX heXi⟩

end Hilbert16.FinitePathRegularity
