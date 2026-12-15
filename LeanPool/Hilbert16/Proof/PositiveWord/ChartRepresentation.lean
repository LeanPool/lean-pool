/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.FinitePathRegularity
public import LeanPool.Hilbert16.Proof.PositiveWord.InverseCharts
public import LeanPool.Hilbert16.Proof.PositiveWord.InverseChartOn

/-! # Chart Representation -/

@[expose] public section

namespace Hilbert16.PositiveWord

open Set

/-- Source: §1.1, lines 61–78 and §3.3, lines 330–355. Supplied legal inverse
words give the chart representation used by finite-path regularity, with global
word-evaluator identities. Proof: extend the compact inverse identities using
`inverse_word_charts`, package the resulting open interval with `inverse_chart_on`,
and restrict legality to the original compact interval and its image. -/
theorem exists_chart_representation (W G : PositiveWord) (a b : ℝ)
    (ha : 0 < a) (hab : a < b) (hW : W.LegalOn (Icc a b))
    (hG : G.LegalOn (W.eval '' Icc a b))
    (hInv : ∀ x ∈ Icc a b, G.eval (W.eval x) = x) :
    ∃ e : OpenPartialHomeomorph ℝ ℝ,
      FinitePathRegularity.ChartRepresentation e W G (Icc a b) ∧
      (fun x ↦ e x) = W.eval ∧ (fun y ↦ e.symm y) = G.eval := by
  obtain ⟨U, V, hU, hUord, hIU, hUpos, _, hVord, hVpos, hUV,
    hWU, hGV, hWa, hGa, _, _, hleft, _, _⟩ :=
    inverse_word_charts W G a b ha hab hW hG hInv
  obtain ⟨e, hes, het, he, hei, _, _, _, _⟩ :=
    inverse_chart_on W G U hU hWU (hUV ▸ hGV) (fun x hx ↦ (hleft x hx).1)
  have hef : (fun x ↦ e x) = W.eval := funext he
  have heif : (fun y ↦ e.symm y) = G.eval := funext hei
  refine ⟨e, ?_, hef, heif⟩
  unfold FinitePathRegularity.ChartRepresentation
  change (e : ℝ → ℝ) = W.eval at hef
  simp only [hes, het, hUV, hef, heif]
  exact ⟨hIU, hUpos, hVpos, hUord, hVord, hWa, hGa,
    fun x hx ↦ (hleft x hx).2, hW, hG, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

end Hilbert16.PositiveWord
