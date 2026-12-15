/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.PositiveWord.InverseExponentProduct
public import LeanPool.Hilbert16.Proof.PositiveWord.LegalDomain
public import Mathlib.Topology.Order.DenselyOrdered
public import LeanPool.Hilbert16.Proof.PositiveWord.OpenNeighborhood

/-! # Analytic charts for supplied short inverse words

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §1.1 lines 61–78
and §3.3 lines 330–334. Node C05_InverseWordCharts.
-/

@[expose] public section

namespace Hilbert16.PositiveWord

/-- Supplied inverse words extend to positive open analytic inverse charts.
Proof: extend the inverse identity to the maximal legal domain of the round trip
using `inverse_exponent_product`. That domain is an open interval by
`word_legal_domain`. Prefix legality supplies legality and analyticity of both
words on the domain and its image. Positive derivatives follow from the open
legal neighborhood theorem. The image is an interval by continuity. It is open:
around every source point take a closed subinterval of the open domain; strict
increase and the intermediate value theorem put an open interval around its image
inside the full image. The extended inverse identities then give both bijections.
No short inverse representation is replaced by segmentwise inverses. -/
theorem inverse_word_charts (W G : PositiveWord) (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (hW : W.LegalOn (Set.Icc a b)) (hG : G.LegalOn (W.eval '' Set.Icc a b))
    (hInv : ∀ x ∈ Set.Icc a b, G.eval (W.eval x) = x) :
    ∃ U V : Set ℝ,
      IsOpen U ∧ Set.OrdConnected U ∧ Set.Icc a b ⊆ U ∧ U ⊆ Set.Ioi 0 ∧
      IsOpen V ∧ Set.OrdConnected V ∧ V ⊆ Set.Ioi 0 ∧ W.eval '' U = V ∧
      W.LegalOn U ∧ G.LegalOn V ∧
      AnalyticOnNhd ℝ W.eval U ∧ AnalyticOnNhd ℝ G.eval V ∧
      Set.BijOn W.eval U V ∧ Set.BijOn G.eval V U ∧
      (∀ x ∈ U, G.eval (W.eval x) = x ∧ 0 < deriv W.eval x) ∧
      (∀ y ∈ V, W.eval (G.eval y) = y) ∧
      G.exponentProduct * W.exponentProduct = 1 := by
  let D : Set ℝ := {x | (W ++ G).LegalOn {x}}
  obtain ⟨hprod, _, hDopen, hDpos, hDleg, hleft, hmaps, hrev, hright, _⟩ :=
    inverse_exponent_product W G (Set.Ioo a b) (Set.nonempty_Ioo.mpr hab)
      isOpen_Ioo Set.ordConnected_Ioo (fun x hx ↦ ha.trans hx.1)
      (hW.mono Set.Ioo_subset_Icc_self)
      (hG.mono (Set.image_mono Set.Ioo_subset_Icc_self))
      (fun x hx ↦ hInv x (Set.Ioo_subset_Icc_self hx))
  have hID : Set.Icc a b ⊆ D := by
    intro x hx y hy k hk
    have hy' : y = x := hy
    subst y
    exact (hW.append hG) x hx k hk
  have hWD : W.LegalOn D := by
    intro x hx k hk
    simpa only [prefixEval, List.take_append_of_le_length hk] using
      hDleg x hx k (by simp only [List.length_append]; omega)
  have hGV : G.LegalOn (W.eval '' D) := by
    intro y hy k hk
    simpa only [prefixEval, List.take_append_of_le_length hk] using
      hrev y hy k (by simp only [List.length_append]; omega)
  have hWDsub : D ⊆ {x | W.LegalOn {x}} := by
    intro x hx
    exact hWD.mono (Set.singleton_subset_iff.mpr hx)
  have hGVsub : W.eval '' D ⊆ {x | G.LegalOn {x}} := by
    intro x hx
    exact hGV.mono (Set.singleton_subset_iff.mpr hx)
  obtain ⟨_, _, _, _, hDord, hDconn, _, _, _, _, _⟩ := word_legal_domain (W ++ G)
  obtain ⟨_, _, _, _, _, _, _, _, hWa, hWmono, _⟩ := word_legal_domain W
  obtain ⟨_, _, _, _, _, _, _, _, hGa, _, _⟩ := word_legal_domain G
  have hWaD := hWa.mono hWDsub
  have hGaV := hGa.mono hGVsub
  have hmono := hWmono.mono hWDsub
  have hcont := hWaD.continuousOn
  have hopen : IsOpen (W.eval '' D) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨l, r, _, hlrnhds, hlr⟩ :=
      exists_Icc_mem_subset_of_mem_nhds (hDopen.mem_nhds hx)
    obtain ⟨hlx, hxr⟩ := Icc_mem_nhds_iff.mp hlrnhds
    have hlD : l ∈ D := hlr ⟨le_rfl, le_of_lt (hlx.trans hxr)⟩
    have hrD : r ∈ D := hlr ⟨le_of_lt (hlx.trans hxr), le_rfl⟩
    apply Filter.mem_of_superset
      (Ioo_mem_nhds (hmono hlD hx hlx) (hmono hx hrD hxr))
    intro z hz
    obtain ⟨t, ht, htz⟩ := intermediate_value_Ioo (le_of_lt (hlx.trans hxr))
      (hcont.mono hlr) hz
    exact ⟨t, hlr (Set.Ioo_subset_Icc_self ht), htz⟩
  have hVpos : W.eval '' D ⊆ Set.Ioi 0 := by
    rintro y ⟨x, hx, rfl⟩
    change 0 < W.eval x
    simpa only [prefixEval, List.take_length] using hWD x hx W.length le_rfl
  obtain ⟨O, _, hDO, _, _, _, hder⟩ := exists_open_legal_neighborhood W D hWD
  have hbW : Set.BijOn W.eval D (W.eval '' D) :=
    ⟨fun x hx ↦ ⟨x, hx, rfl⟩, hmono.injOn, fun y hy ↦ hy⟩
  have hbG : Set.BijOn G.eval (W.eval '' D) D := by
    refine ⟨hmaps, ?_, ?_⟩
    · intro x hx y hy he
      calc x = W.eval (G.eval x) := (hright hx).symm
           _ = W.eval (G.eval y) := congrArg W.eval he
           _ = y := hright hy
    · intro x hx
      exact ⟨W.eval x, ⟨x, hx, rfl⟩, hleft hx⟩
  exact ⟨D, W.eval '' D, hDopen, hDord, hID, hDpos, hopen,
    (hDconn.image W.eval hcont).ordConnected, hVpos, rfl, hWD, hGV,
    hWaD, hGaV, hbW, hbG, fun x hx ↦ ⟨hleft hx, (hder x (hDO hx)).2⟩,
    fun y hy ↦ hright hy, hprod⟩

end Hilbert16.PositiveWord
