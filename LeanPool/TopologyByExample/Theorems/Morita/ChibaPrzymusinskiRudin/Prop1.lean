/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import LeanPool.TopologyByExample.Theorems.Morita.ChibaPrzymusinskiRudin.Assembly
public import LeanPool.TopologyByExample.Theorems.Morita.MoritaP
public import LeanPool.TopologyByExample.Theorems.Morita.Paracompact
public import LeanPool.TopologyByExample.Theorems.Morita.PerfectlyNormal
public import LeanPool.TopologyByExample.Theorems.Morita.ChibaPrzymusinskiRudin.Prop1FactsClaim
public import LeanPool.TopologyByExample.Theorems.Morita.ChibaPrzymusinskiRudin.Prop1Base

/-!
# Proposition 1 of Chiba–Przymusiński–Rudin and Morita's conjectures M(b), M(c)

This file proves the dichotomy `CprDichotomy`: a normal `T₁` space `X` whose product with every
normal `T₁` space `Y` with all products `Y × M` (`M` metrizable) normal is itself normal, is
either metrizable, or has an increasing `ω₁`-sequence of sets `A α` and a point in the closure of
their union but in the closure of none of them.

This follows the proof of Proposition 1 of K. Chiba, T. C. Przymusiński and M. E. Rudin, *Normality
of product spaces and Morita's conjectures*, Topology Appl. 22 (1986), 19–32, and is assembled from
lemmas proved in the neighbouring files. The paper assumes only that the product with a Bing-type
space is normal and obtains perfect paracompactness from its Theorem 2; here paracompactness and
perfect normality come from the full hypothesis class (`Paracompact`, `PerfectlyNormal`), and the
first part of the paper's proof (`exists_prop1Facts`) uses only that the product of `X` with the
modified Bing space over the point–open-set pairs of `X` is normal (that space is a test space). If
`X` has the property that closures commute with increasing `ω₁`-unions, the facts of the first part
of the proof of Proposition 1 provide the data of the base construction of its second part, so `X`
is metrizable; otherwise the failure of that property is the second alternative. A finite `X` is
discrete, hence metrizable.

Combined with Morita's theorem on P-spaces (`moritaPTheorem`) and with Balogh's spaces
(`BaloghSpaces`: Z. Balogh, *Nonshrinking open covers and K. Morita's duality conjectures*,
Topology Appl. 115 (2001), 333–341), this gives Morita's conjectures M(b) and M(c). These are
published results; nothing here is claimed to be new.

## Main results

* `TopologyByExample.Morita.cprDichotomy`
* `TopologyByExample.Morita.moritaConjectureB_of_baloghSpaces`
* `TopologyByExample.Morita.moritaConjectureC_of_baloghSpaces`

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open Set TopologicalSpace

namespace TopologyByExample.Morita

open Prop1Facts BingCPR

/-- In a perfectly normal space every open set is a countable union of closed sets. -/
theorem exists_closed_iUnion_of_isOpen {X : Type*} [TopologicalSpace X] [PerfectlyNormalSpace X]
    (U : Set X) (hU : IsOpen U) :
    ∃ C : ℕ → Set X, (∀ n, IsClosed (C n)) ∧ ⋃ n, C n = U := by
  obtain ⟨f, hf, hfU⟩ := isGδ_iff_eq_iInter_nat.1 hU.isClosed_compl.isGδ
  refine ⟨fun n ↦ (f n)ᶜ, fun n ↦ (hf n).isClosed_compl, ?_⟩
  rw [← compl_iInter, ← hfU, compl_compl]

/-- **Dichotomy from CPR Proposition 1.** A normal `T₁` space in the hypothesis class of M(b)
is either metrizable or has an increasing `ω₁`-sequence of sets and a point in the closure of
their union but in the closure of none of them. -/
theorem cprDichotomy : CprDichotomy := by
  intro X _ hN hT hX
  by_cases hstar : Prop1Facts.Star X
  · left
    by_cases hfin : Finite X
    · exact DiscreteTopology.metrizableSpace
    have : Infinite X := not_finite_iff_infinite.1 hfin
    have : Infinite (Pair X) :=
      Infinite.of_injective (fun x : X ↦ (⟨(x, univ), mem_univ x, isOpen_univ⟩ : Pair X))
        fun x y h ↦ congrArg (fun q : Pair X ↦ q.val.1) h
    have hXH : NormalSpace (X × BingCPR (Pair X)) :=
      hX (BingCPR (Pair X)) inferInstance inferInstance fun M _ _ ↦
        normalSpace_prod_metrizable M
    have : ParacompactSpace X := paracompactSpace_of_moritaB_hyp hX
    have : PerfectlyNormalSpace X := perfectlyNormalSpace_of_moritaB_hyp hX
    have : RegularSpace X := inferInstance
    obtain ⟨V, sig, hVo, -, h3, h4, hC⟩ := exists_prop1Facts hXH
    exact metrizableSpace_of_cprBaseData exists_closed_iUnion_of_isOpen
      { size := fun σ ↦ σ.domFinset.card
        V := V
        isOpen_V := hVo
        finite_le := Prop1Facts.finite_le
        sig := sig
        isMinSig_sig := fun x U hU hx ↦ ⟨(h3 x U hx hU).1, (h3 x U hx hU).2.2⟩
        V_sig_subset := fun x U hU hx ↦ subset_closure.trans (h3 x U hx hU).2.1
        not_mem_closure := h4
        countable := hC hstar }
  · right
    simp only [Prop1Facts.Star, not_forall, exists_prop, not_subset] at hstar
    obtain ⟨A, hA, y, hy, hy'⟩ := hstar
    exact ⟨A, hA, y, hy, fun α h ↦ hy' (mem_iUnion.2 ⟨α, h⟩)⟩

/-- **Morita's conjecture M(b)**, from Balogh's spaces: Morita's theorem on P-spaces and CPR
Proposition 1 supply the other two ingredients. -/
theorem moritaConjectureB_of_baloghSpaces (hB : BaloghSpaces) :
    OpenProblems.SetTheoreticFlagship.MoritaConjectureB :=
  moritaConjectureB_of moritaPTheorem hB cprDichotomy

/-- **Morita's conjecture M(c)**, from Balogh's spaces. -/
theorem moritaConjectureC_of_baloghSpaces (hB : BaloghSpaces) :
    OpenProblems.SetTheoreticFlagship.MoritaConjectureC :=
  moritaConjectureC_of moritaPTheorem hB cprDichotomy

end TopologyByExample.Morita
