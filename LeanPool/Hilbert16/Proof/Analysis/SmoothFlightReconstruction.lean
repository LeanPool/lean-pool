/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.SmoothODEDependence
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth reconstruction of a family of finite ODE flights

Source: the local ODE regularity step in §2.4, line 280, expanded in
`coord/PROOF_ROUTE.md`, Section 2 item 5. Node: `G13_SmoothFlightReconstruction`.
-/

@[expose] public section

open Set
open scoped Topology ContDiff

namespace Hilbert16

/-- Individual solutions with smoothly varying initial points and continuous positive
flight times agree locally with one jointly smooth flow on an open flight domain.

Source: §2.4, line 280 and G09D smooth finite-time ODE dependence. Apply G09D along the
reference closed flight with a dummy real parameter and initial time zero. Pull back its
open initial-data neighborhood by the smooth initial-point map. Continuity of the duration
keeps every nearby flight below the common extended time endpoint. Choose an open interval
inside these two neighborhoods and the original input domain. Compose the smooth flow
with the initial-point map. The comparison clause of G09D on each closed flight identifies
this reconstruction with the supplied path, including its endpoints. No regularity of the
supplied path assignment away from its individual closed flights is used.
-/
theorem smoothFlightReconstruction
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : E → E) (hF : ContDiff ℝ ∞ F)
    (U : Set ℝ) (hU : IsOpen U) (ι : ℝ → E) (hι : ContDiffOn ℝ ∞ ι U)
    (τ : ℝ → ℝ) (hτ : ContinuousOn τ U) (htime : ∀ x ∈ U, 0 < τ x)
    (path : ℝ → ℝ → E)
    (hode : ∀ x ∈ U, IsIntegralCurveOn (path x) (fun _ ↦ F) (Icc 0 (τ x)))
    (hstart : ∀ x ∈ U, path x 0 = ι x) (a : ℝ) (ha : a ∈ U) :
    ∃ (V : Set ℝ) (η : ℝ → ℝ → E) (Ω : Set (ℝ × ℝ)),
      IsOpen V ∧ OrdConnected V ∧ a ∈ V ∧ V ⊆ U ∧ IsOpen Ω ∧
      (∀ x ∈ V, ∀ t ∈ Icc 0 (τ x), (t, x) ∈ Ω) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ η z.1 z.2) Ω ∧
      (∀ z ∈ Ω, HasDerivAt (fun t ↦ η t z.2) (F (η z.1 z.2)) z.1) ∧
      (∀ x ∈ V, ∀ t ∈ Icc 0 (τ x), η t x = path x t) := by
  have hT := htime a ha
  obtain ⟨ε, W, Φ, hε, hW, haW, _, hΦ, _, _, hΦode, _, huniq, _⟩ :=
    smoothODEDependence (Q := ℝ) Set.univ (fun _ _ x ↦ F x) isOpen_univ
      (hF.comp (contDiff_snd.snd)).contDiffOn 0 (τ a) 0 0 (path a) hT.le
      ⟨le_rfl, hT.le⟩ (hode a ha).continuousOn
      (fun t ht ↦ (hode a ha t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      (fun _ _ ↦ Set.mem_univ _)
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
  refine ⟨V, (fun t x ↦ Φ (d x) t), J ×ˢ V, isOpen_Ioo, inferInstance,
    har, hVU, isOpen_Ioo.prod isOpen_Ioo, ?_, ?_, ?_, ?_⟩
  · exact fun x hx t ht ↦ ⟨hflight x hx ht, hx⟩
  · apply hΦ.comp
      (((hd.mono hVU).comp (s := J ×ˢ V) contDiffOn_snd (fun _ hz ↦ hz.2)).prodMk contDiffOn_fst)
    exact fun z hz ↦ ⟨hxW z.2 hz.2, hz.1⟩
  · exact fun z hz ↦ hΦode (d z.2) (hxW z.2 hz.2) z.1 hz.1
  · intro x hx t ht
    symm
    apply huniq (d x) (hxW x hx) (Icc 0 (τ x)) inferInstance
      ⟨le_rfl, (htime x (hVU hx)).le⟩ (path x) (hode x (hVU hx)).continuousOn
      (fun s hs ↦ (hode x (hVU hx) s (interior_subset hs)).hasDerivAt
        (mem_interior_iff_mem_nhds.mp hs))
      (fun _ _ ↦ Set.mem_univ _) (hstart x (hVU hx)) t ⟨ht, hflight x hx ht⟩

end Hilbert16
