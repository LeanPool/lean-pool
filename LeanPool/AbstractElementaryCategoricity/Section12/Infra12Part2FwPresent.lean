/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part2FwPresentTransport
public import LeanPool.AbstractElementaryCategoricity.Section11.Proposition116
public import LeanPool.AbstractElementaryCategoricity.Section11.Results
public import LeanPool.AbstractElementaryCategoricity.Section11.Infra11Part9ScRootIso

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:431-432
- step: (f2) presentation: at a sufficiently closed level every pointed system uniform at µ has a
  tiled presentation over every tiled datum at µ of one fixed pointed template (Proposition 11.6
  and Theorem 11.9(1)), and the template's initial order is below µ.
- excerpt: aec.tex 4770 "Use Proposition 11.6 and geometric categoricity to present the two systems
  by tiled presentations."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_2_act_forward` (tiled datum
  `infra_12_2_fw_datum`, presentation `infra_12_2_fw_present` with
  `infra_12_2_fw_present_transport`, unoccupied strip `infra_12_2_fw_strip`, local possibility
  `infra_12_2_fw_local`, padded placement at one test size `infra_12_2_fw_pad`, identification at
  the Lemma 12.5 bound `infra_12_2_fw_ident`, realization by Lemma 12.6 `infra_12_2_fw_realize`,
  and the assembly); no hypothesis beyond the forward step's own, except the outputs of the earlier
  steps of the same proof.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_2_fw_present (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0) {n : ℕ}
    {L : Set (Finset (Fin n))} (hL : Admissible n L) :
    ∃ Tm : PointedOrderTemplate D, ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
      ∀ μ ∈ T, #Tm.J₀ < μ ∧
        ∀ (σ : ActiveLabel L ↪ ℕ) (d : TiledOrders Tm.J₀ σ), d.IsAt μ →
        ∀ (Y : GeometricSystem K n L) (PY : Y.IsPointed D), Y.UniformAt μ →
          Nonempty (TiledPresentation Tm d PY) := by
  classical
  obtain ⟨Tm, μ0, hall, -⟩ := proposition_11_6 K D hD hD0 hls0 hL
  obtain ⟨T9, hT9, h119⟩ := theorem_11_9 K D hD hD0 hls0 hL
  obtain ⟨Tr, hTr, hroot⟩ := infra_11_9_sc_root_iso K D hD hD0 hls0 hL
  refine ⟨Tm, eligibleTail (T9 ∩ Tr) (Order.succ (μ0 ⊔ #Tm.J₀ ⊔ aleph0)),
    (hT9.inter hTr).tail _, ?_⟩
  rintro μ ⟨⟨hμ9, hμr⟩, hμt⟩
  have hlt : μ0 ⊔ #Tm.J₀ ⊔ aleph0 < μ := Order.succ_le_iff.mp hμt
  have hμ0 : μ0 ≤ μ := (le_sup_left.trans le_sup_left).trans hlt.le
  have hJ : #Tm.J₀ < μ := (le_sup_right.trans le_sup_left).trans_lt hlt
  have hω : aleph0 ≤ μ := le_sup_right.trans hlt.le
  refine ⟨hJ, fun σ d hd Y PY hYu => ?_⟩
  obtain ⟨P, PP, hPu, -, ⟨pP⟩⟩ := (hall μ hμ0 hω).1 σ d hd
  obtain ⟨e0, he0⟩ := hroot μ hμr P Y PP PY hPu hYu
  have hpc : ∀ s (hs : s ∈ L), #(P.piece s hs) = #(Y.piece s hs) := fun s hs => by
    rw [P.piece_card, Y.piece_card, hPu.2 s hs, hYu.2 s hs]
  let e : ∀ s (hs : s ∈ L), s ≠ ∅ → P.piece s hs ≃ Y.piece s hs :=
    fun s hs _ => Classical.choice (Cardinal.eq.1 (hpc s hs))
  obtain ⟨f, hfb, -, -⟩ := (h119 μ hμ9).1 P Y PP PY hPu hYu e0 he0 e
  exact infra_12_2_fw_present_transport Tm d f hfb pP

end
end AEC
