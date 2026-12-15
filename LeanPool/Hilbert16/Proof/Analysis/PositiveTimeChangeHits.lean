/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Constructions

/-!
# Transport of a selected hit through a parameter-dependent clock

Source: `Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 239–249;
G06A_PositiveTimeChange, proof step 8. Only the already selected old hit is assumed.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16

/-- A smooth local clock and inverse transport a selected unique hit to a new window.
Source: G06A_PositiveTimeChange, step 8. Compose a smooth forward-clock extension
with (q,r(q)); the actual hit time agrees with that composition as a germ. A
continuous inverse-clock extension near the reference new time takes a product
neighborhood into the old window. Choose an open interval inside its time factor.
Continuity keeps the selected time in it. All hits there pull back to the old
window, where uniqueness identifies them; the two inverse identities give the
exact hit-point equality. This argument also applies at a half-line endpoint. -/
theorem positiveTimeChangeHits
    {Q E : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (W : Set Q) (J : Set ℝ) (eta : Q → ℝ → E) (theta psi : Q → ℝ → ℝ)
    (hmap : ∀ q ∈ W, MapsTo (theta q) J J ∧ MapsTo (psi q) J J)
    (hleft : ∀ q ∈ W, ∀ s ∈ J, psi q (theta q s) = s)
    (hright : ∀ q ∈ W, ∀ t ∈ J, theta q (psi q t) = t)
    (hext : ∀ q ∈ W, ∀ t ∈ J,
      ∃ (O : Set (Q × ℝ)) (f g : Q × ℝ → ℝ),
        IsOpen O ∧ (q, t) ∈ O ∧ ContDiffOn ℝ ∞ f O ∧ ContDiffOn ℝ ∞ g O ∧
        EqOn f (fun qt ↦ theta qt.1 qt.2) (O ∩ (W ×ˢ J)) ∧
        EqOn g (fun qt ↦ psi qt.1 qt.2) (O ∩ (W ×ˢ J)))
    (q₀ : Q) (hq₀ : q₀ ∈ W) (S : Set E) (r : Q → ℝ) (a b : ℝ)
    (hr : ContDiffAt ℝ ∞ r q₀) (hrab : r q₀ ∈ Ioo a b) (hrJ : r q₀ ∈ J)
    (hselected : ∀ᶠ q in 𝓝 q₀,
      q ∈ W ∧ r q ∈ Ioo a b ∧ r q ∈ J ∧ eta q (r q) ∈ S ∧
      ∀ s ∈ Ioo a b ∩ J, eta q s ∈ S → s = r q) :
    ContDiffAt ℝ ∞ (fun q ↦ theta q (r q)) q₀ ∧
    ∃ c d : ℝ, theta q₀ (r q₀) ∈ Ioo c d ∧
      ∀ᶠ q in 𝓝 q₀,
        theta q (r q) ∈ Ioo c d ∩ J ∧
        MapsTo (psi q) (Ioo c d ∩ J) (Ioo a b ∩ J) ∧
        eta q (psi q (theta q (r q))) = eta q (r q) ∧
        ∀ t ∈ Ioo c d ∩ J, (eta q (psi q t) ∈ S ↔ t = theta q (r q)) := by
  obtain ⟨O, f, g, hO, hbase, hf, _, hef, _⟩ := hext q₀ hq₀ (r q₀) hrJ
  have hpair : ContDiffAt ℝ ∞ (fun q ↦ (q, r q)) q₀ := contDiffAt_id.prodMk hr
  have htime : ContDiffAt ℝ ∞ (fun q ↦ theta q (r q)) q₀ := by
    apply ((hf.contDiffAt (hO.mem_nhds hbase)).comp q₀ hpair).congr_of_eventuallyEq
    filter_upwards [hselected, hpair.continuousAt.preimage_mem_nhds (hO.mem_nhds hbase)]
      with q hq hqO
    exact (hef ⟨hqO, hq.1, hq.2.2.1⟩).symm
  refine ⟨htime, ?_⟩
  let t₀ := theta q₀ (r q₀)
  have ht₀ : t₀ ∈ J := (hmap q₀ hq₀).1 hrJ
  obtain ⟨P, _, k, hP, hPbase, _, hk, _, hek⟩ := hext q₀ hq₀ t₀ ht₀
  have hkbase : k (q₀, t₀) = r q₀ := by
    rw [hek ⟨hPbase, hq₀, ht₀⟩]
    exact hleft q₀ hq₀ _ hrJ
  have hN : P ∩ k ⁻¹' Ioo a b ∈ 𝓝 (q₀, t₀) := by
    apply inter_mem (hP.mem_nhds hPbase)
    apply (hk.contDiffAt (hP.mem_nhds hPbase)).continuousAt.preimage_mem_nhds
    exact isOpen_Ioo.mem_nhds (hkbase.symm ▸ hrab)
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp hN
  obtain ⟨c, d, htcd, hcd⟩ := mem_nhds_iff_exists_Ioo_subset.mp hB
  refine ⟨c, d, htcd, ?_⟩
  filter_upwards [hselected, hA, htime.continuousAt.preimage_mem_nhds
    (isOpen_Ioo.mem_nhds htcd)] with q hq hqA hqt
  have hm : MapsTo (psi q) (Ioo c d ∩ J) (Ioo a b ∩ J) := by
    intro t ht
    have hp : (q, t) ∈ P ∩ k ⁻¹' Ioo a b :=
      hAB (show (q, t) ∈ A ×ˢ B from ⟨hqA, hcd ht.1⟩)
    have hkeq : k (q, t) = psi q t := hek ⟨hp.1, hq.1, ht.2⟩
    have hpab : k (q, t) ∈ Ioo a b := hp.2
    exact ⟨hkeq ▸ hpab, (hmap q hq.1).2 ht.2⟩
  refine ⟨⟨hqt, (hmap q hq.1).1 hq.2.2.1⟩, hm,
    congrArg (eta q) (hleft q hq.1 _ hq.2.2.1), ?_⟩
  intro t ht
  constructor
  · intro hhit
    have heq := hq.2.2.2.2 (psi q t) (hm ht) hhit
    rw [← hright q hq.1 t ht.2, heq]
  · rintro rfl
    simpa only [hleft q hq.1 _ hq.2.2.1] using hq.2.2.2.1

end Hilbert16
