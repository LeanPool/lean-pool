/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.ExactPowerFlows
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! # A supplied analytic chart and its exact conjugate power flow

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.3, lines 330–355.
-/

@[expose] public section

namespace Hilbert16.FinitePathRegularity

open Set PositiveWord ExactPowerFlows

/-- One conjugate flow has an analytic legal neighborhood and an exact inverse on its image.

Source: §3.3, lines 330–334. Proof: require the input to be in the supplied open set U,
the raw flow radicand to be positive, and its output to belong to B(U). All conditions
are open by analytic continuity. At zero time the raw flow is identity. The word and
chart representations agree on this domain. The opposite raw flow returns B(x), so
the opposite conjugate is legal at the moving output and returns x. This construction
works for every natural m, including zero, and does not assert invariance of a compact.
-/
theorem chart_conjugate_neighborhood (m : ℕ) (B : OpenPartialHomeomorph ℝ ℝ)
    (W G : PositiveWord) (U : Set ℝ) (hU : IsOpen U) (hUS : U ⊆ B.source)
    (hTpos : B.target ⊆ Ioi 0)
    (hBa : AnalyticOnNhd ℝ (fun x ↦ B x) B.source)
    (hGa : AnalyticOnNhd ℝ (fun x ↦ B.symm x) B.target)
    (hW : W.LegalOn U) (hG : G.LegalOn (B '' U))
    (heW : EqOn W.eval (fun x ↦ B x) U)
    (heG : EqOn G.eval (fun x ↦ B.symm x) (B '' U)) (δ : ℝ) :
    let f := fun η δ x ↦ B.symm ((word m (-δ) η).eval (B x))
    ∃ S : Set (ℝ × ℝ), IsOpen S ∧ (∀ x ∈ U, (0, x) ∈ S) ∧
      ∀ q ∈ S, q.2 ∈ U ∧ f q.1 δ q.2 ∈ U ∧
        AnalyticAt ℝ (fun r : ℝ × ℝ ↦ f r.1 δ r.2) q ∧
        (conjugateWord m W G δ q.1).LegalOn {q.2} ∧
        (conjugateWord m W G δ q.1).eval q.2 = f q.1 δ q.2 ∧
        (conjugateWord m W G (-δ) q.1).LegalOn {f q.1 δ q.2} ∧
        (conjugateWord m W G (-δ) q.1).eval (f q.1 δ q.2) =
          f q.1 (-δ) (f q.1 δ q.2) ∧
        f q.1 (-δ) (f q.1 δ q.2) = q.2 := by
  dsimp only
  let T : ℝ × ℝ → ℝ × ℝ := fun q ↦ (q.1, B q.2)
  let D : Set (ℝ × ℝ) := {q | q.2 ∈ U} ∩ T ⁻¹' {q | q.2 ∈ domain m (-δ) q.1}
  let F : ℝ × ℝ → ℝ := fun q ↦ (word m (-δ) q.1).eval (B q.2)
  have hTa : AnalyticOnNhd ℝ T {q | q.2 ∈ U} := fun q hq ↦
    analyticAt_fst.prod ((hBa q.2 (hUS hq)).comp_of_eq analyticAt_snd rfl)
  have hDo : IsOpen D := hTa.continuousOn.isOpen_inter_preimage
    (hU.preimage continuous_snd) (word_domain_open m (-δ))
  have hFa : AnalyticOnNhd ℝ F D := fun q hq ↦
    (word_analytic m (-δ) (T q) hq.2).comp_of_eq (hTa q hq.1) rfl
  have hVo : IsOpen (B '' U) := B.isOpen_image_of_subset_source hU hUS
  have hVT : B '' U ⊆ B.target := by
    rintro y ⟨x, hx, rfl⟩
    exact B.map_source (hUS hx)
  have hcancel (y : ℝ) (hy : y ∈ B '' U) : B.symm y ∈ U ∧ B (B.symm y) = y := by
    rcases hy with ⟨x, hx, rfl⟩
    rw [B.left_inv (hUS hx)]
    exact ⟨hx, rfl⟩
  have hrep (η d x : ℝ) (hx : x ∈ U)
      (hraw : B x ∈ domain m (-d) η) (hy : (word m (-d) η).eval (B x) ∈ B '' U) :
      (conjugateWord m W G d η).LegalOn {x} ∧
      (conjugateWord m W G d η).eval x = B.symm ((word m (-d) η).eval (B x)) := by
    constructor
    · apply ((hW.mono (singleton_subset_iff.mpr hx)).append ?_).append ?_
      · rw [image_singleton, heW hx]
        exact (word_legalOn m (-d) η _).mpr (singleton_subset_iff.mpr hraw)
      · rw [image_singleton, eval_append, heW hx]
        exact hG.mono (singleton_subset_iff.mpr hy)
    · simp only [conjugateWord, eval_append, heW hx]
      exact heG hy
  refine ⟨D ∩ F ⁻¹' (B '' U), hFa.continuousOn.isOpen_inter_preimage hDo hVo, ?_, ?_⟩
  · intro x hx
    have hp : 0 < B x := hTpos (B.map_source (hUS hx))
    refine ⟨⟨hx, ?_⟩, ?_⟩
    · exact ⟨hp, by simpa [T] using pow_pos hp (m + 1)⟩
    · change (word m (-δ) 0).eval (B x) ∈ B '' U
      rw [word_zero m (-δ) (B x) hp]
      exact ⟨x, hx, rfl⟩
  · intro q hq
    have hx := hq.1.1
    have hy : F q ∈ B '' U := hq.2
    have hc := hcancel (F q) hy
    have hi := word_inverse m (-δ) q.1 (B q.2) hq.1.2
    have hinv : (word m (-(-δ)) q.1).eval (B (B.symm (F q))) = B q.2 := by
      rw [hc.2]
      exact hi.2
    have hr := hrep q.1 δ q.2 hx hq.1.2 hy
    have hri := hrep q.1 (-δ) (B.symm (F q)) hc.1
      (by rw [hc.2]; exact hi.1)
      (by rw [hinv]; exact ⟨q.2, hx, rfl⟩)
    refine ⟨hx, hc.1, ?_, hr.1, hr.2, hri.1, hri.2, ?_⟩
    · exact (hGa (F q) (hVT hy)).comp_of_eq (hFa q hq.1) rfl
    · change B.symm ((word m (-(-δ)) q.1).eval (B (B.symm (F q)))) = q.2
      rw [hinv, B.left_inv (hUS hx)]

end Hilbert16.FinitePathRegularity
