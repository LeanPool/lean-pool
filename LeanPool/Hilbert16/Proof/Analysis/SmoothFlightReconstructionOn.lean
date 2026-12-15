/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.SmoothNonautonomousFlow
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth reconstruction of a family of finite ODE flights

Source: the local ODE regularity step in §2.4, line 280, expanded in
`coord/PROOF_ROUTE.md`, Section 2 item 5. Node: `G11C_SmoothFlightReconstructionOn`.
-/

@[expose] public section

open Set
open scoped Topology ContDiff

namespace Hilbert16

/-- Smooth reconstruction for flights confined to an open state domain.
Source: manuscript §2.4, lines 269–280, and G09D smooth ODE dependence.
Proof: apply G09D_SmoothNonautonomousFlow on the inverse image of the state domain under the
  state projection.
Pull back its initial-data neighborhood by the smooth initial-point map, and use
continuity of the duration to keep nearby flights in a common open time interval.
Choose an open interval of inputs inside these neighborhoods. Composition gives
a smooth physical-time solution. Interval uniqueness identifies every supplied
closed flight with this solution, including endpoints. No regularity of the given
path assignment is assumed, and no extension of the field outside its state domain
is needed. This extends the method of G13_SmoothFlightReconstruction to open domains.
-/
theorem smoothFlightReconstructionOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S : Set E) (hS : IsOpen S) (F : E → E) (hF : ContDiffOn ℝ ∞ F S)
    (U : Set ℝ) (hU : IsOpen U) (ι : ℝ → E) (hι : ContDiffOn ℝ ∞ ι U)
    (τ : ℝ → ℝ) (hτ : ContinuousOn τ U) (htime : ∀ x ∈ U, 0 < τ x)
    (path : ℝ → ℝ → E)
    (hode : ∀ x ∈ U, IsIntegralCurveOn (path x) (fun _ ↦ F) (Icc 0 (τ x)))
    (hstate : ∀ x ∈ U, MapsTo (path x) (Icc 0 (τ x)) S)
    (hstart : ∀ x ∈ U, path x 0 = ι x) (a : ℝ) (ha : a ∈ U) :
    ∃ (V L : Set ℝ) (P : ℝ → ℝ → E),
      IsOpen V ∧ OrdConnected V ∧ a ∈ V ∧ V ⊆ U ∧
      IsOpen L ∧ OrdConnected L ∧
      (∀ x ∈ V, Icc 0 (τ x) ⊆ L) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ P z.1 z.2) (V ×ˢ L) ∧
      (∀ x ∈ V, ∀ t ∈ L, P x t ∈ S ∧ HasDerivAt (P x) (F (P x t)) t) ∧
      (∀ x ∈ V, ∀ t ∈ Icc 0 (τ x), P x t = path x t) := by
  have hT := htime a ha
  obtain ⟨ε, W, Φ, hε, hW, haW, _, hΦ, _, hΦstate, hΦode, _, huniq⟩ :=
    smoothNonautonomousFlow (Q := ℝ) {z : ℝ × ℝ × E | z.2.2 ∈ S}
      (fun _ _ x ↦ F x) (hS.preimage (continuous_snd.snd))
      (hF.comp (contDiffOn_snd.snd) (fun _ hz ↦ hz)) 0 (τ a) 0 0 (path a) hT.le
      ⟨le_rfl, hT.le⟩ (hode a ha).continuousOn
      (fun t ht ↦ (hode a ha t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      (fun t ht ↦ hstate a ha ht)
  let J := Ioo (0 - ε) (τ a + ε)
  let d : ℝ → ℝ × ℝ × E := fun x ↦ (0, 0, ι x)
  have hd : ContDiffOn ℝ ∞ d U := contDiffOn_const.prodMk (contDiffOn_const.prodMk hι)
  have hdW : ∀ᶠ x in 𝓝 a, d x ∈ W :=
    (hd.continuousOn.continuousAt (hU.mem_nhds ha)).eventually
      (hW.mem_nhds (by simpa [d, hstart a ha] using haW))
  have htau : ∀ᶠ x in 𝓝 a, τ x < τ a + ε :=
    (hτ.continuousAt (hU.mem_nhds ha)).eventually
      (isOpen_Iio.mem_nhds (lt_add_of_pos_right (τ a) hε))
  obtain ⟨l, r, har, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (Filter.inter_mem (hU.mem_nhds ha) (Filter.inter_mem hdW htau))
  let V := Ioo l r
  have hVU : V ⊆ U := fun x hx ↦ (hsub hx).1
  have hxW : ∀ x ∈ V, d x ∈ W := fun x hx ↦ (hsub hx).2.1
  have hflight : ∀ x ∈ V, Icc 0 (τ x) ⊆ J := by
    intro x hx t ht
    exact ⟨by linarith [ht.1], ht.2.trans_lt (hsub hx).2.2⟩
  refine ⟨V, J, (fun x t ↦ Φ (d x) t), isOpen_Ioo, inferInstance,
    har, hVU, isOpen_Ioo, inferInstance, hflight, ?_, ?_, ?_⟩
  · apply hΦ.comp
      (((hd.mono hVU).comp (s := V ×ˢ J) contDiffOn_fst (fun _ hz ↦ hz.1)).prodMk contDiffOn_snd)
    exact fun z hz ↦ ⟨hxW z.1 hz.1, hz.2⟩
  · exact fun x hx t ht ↦ ⟨hΦstate (d x) (hxW x hx) t ht,
      hΦode (d x) (hxW x hx) t ht⟩
  · intro x hx t ht
    symm
    apply huniq (d x) (hxW x hx) (Icc 0 (τ x)) inferInstance
      ⟨le_rfl, (htime x (hVU hx)).le⟩ (path x) (hode x (hVU hx)).continuousOn
      (fun s hs ↦ (hode x (hVU hx) s (interior_subset hs)).hasDerivAt
        (mem_interior_iff_mem_nhds.mp hs))
      (fun t ht ↦ hstate x (hVU hx) ht) (hstart x (hVU hx)) t ⟨ht, hflight x hx ht⟩

end Hilbert16
