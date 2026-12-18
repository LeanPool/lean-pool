/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.TiledPresentation
public import LeanPool.AbstractElementaryCategoricity.Section11.PointedSystem
public import LeanPool.AbstractElementaryCategoricity.Section2.DirectedLimit

/-!
- result: Theorem 12.2 (Exact geometric boundary lifting)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:431-432
- step: (f2a) a tiled presentation transports along a pointed system isomorphism (bijective on
  every vertex) to the target system.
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

theorem infra_12_2_fw_present_transport {K : AbstractElementaryClass.{u}} {D : MinimalData K}
    (Tm : PointedOrderTemplate D) {n : ℕ} {L : Set (Finset (Fin n))} {σ : ActiveLabel L ↪ ℕ}
    (d : TiledOrders Tm.J₀ σ) {X Y : GeometricSystem K n L} {PX : X.IsPointed D}
    {PY : Y.IsPointed D} (f : PointedSystemMap PX PY) (hf : ∀ t, Function.Bijective (f.onVertex t))
    (pX : TiledPresentation Tm d PX) : Nonempty (TiledPresentation Tm d PY) := by
  classical
  let e : ∀ t, (X.vertex t).carrier ≃[K.τ] (Y.vertex t).carrier :=
    fun t => embeddingEquivOfSurjective (f.onVertex t) (hf t).2
  have he : ∀ t x, e t x = f.onVertex t x := fun t x => rfl
  have hsymm : ∀ t y, f.onVertex t ((e t).symm y) = y := fun t y => by
    rw [← he]; exact (e t).apply_symm_apply y
  refine ⟨{ iso := fun t => (pX.iso t).comp (e t).symm, comm := ?_, pointed := ?_ }⟩
  · intro s t hst y
    simp only [Language.Equiv.comp_apply]
    rw [← pX.comm hst]
    congr 1
    apply (hf t).1
    rw [hsymm]
    have H := congrArg (fun g => g ((e s).symm y)) (f.comm hst)
    simp only [Language.Embedding.comp_apply] at H
    rw [H, hsymm]
  · intro s a
    simp only [Language.Equiv.comp_apply]
    rw [← pX.pointed s a]
    congr 1
    apply (hf s).1
    rw [hsymm]
    have H := congrArg (fun g => g a) (f.pointed s)
    simp only [Language.Embedding.comp_apply] at H
    exact H.symm

end
end AEC
