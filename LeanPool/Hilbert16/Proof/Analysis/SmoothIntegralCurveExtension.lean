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

/-!
# Local smooth extensions of supplied integral curves

Source: the finite-time smooth-dependence step in
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 265–274.
-/

@[expose] public section

open Set
open scoped Topology ContDiff

namespace Hilbert16

/-- A family of actual integral curves on an interval containing zero has local jointly
smooth extensions if its initial points and vector field are smooth.

Source: the finite-time smooth-dependence step in §2.4, lines 265–274, expanded here.
Proof: apply smoothODEDependence on the compact interval joining zero to the chosen
time. Compose the smooth flow with the supplied smooth initial points. The inverse
image of its open initial-data domain gives an open parameter neighborhood. Uniqueness
on the original interval identifies the constructed flow with every supplied curve
where both are defined. The open flow interval extends beyond both endpoints of the
compact reference interval, including when that interval is the singleton zero.
No regularity of the supplied curves outside their original interval is needed. -/
theorem smoothIntegralCurveExtension
    {Q E : Type*}
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (W : Set Q) (U : Set E) (J : Set ℝ)
    (hW : IsOpen W) (hU : IsOpen U) (hJ : OrdConnected J) (hzero : (0 : ℝ) ∈ J)
    (V : Q → E → E)
    (hV : ContDiffOn ℝ ∞ (fun qz : Q × E ↦ V qz.1 qz.2) (W ×ˢ U))
    (x : Q → ℝ → E)
    (hx : ∀ q ∈ W, IsIntegralCurveOn (x q) (fun _ ↦ V q) J)
    (hxU : ∀ q ∈ W, MapsTo (x q) J U)
    (hx0 : ContDiffOn ℝ ∞ (fun q ↦ x q 0) W) :
    ∀ q ∈ W, ∀ t ∈ J,
      ∃ (O : Set (Q × ℝ)) (y : Q × ℝ → E),
        IsOpen O ∧ (q, t) ∈ O ∧ O ⊆ W ×ˢ univ ∧
        ContDiffOn ℝ ∞ y O ∧ EqOn y (fun qt ↦ x qt.1 qt.2) (O ∩ (W ×ˢ J)) := by
  intro q hq t ht
  let a := min 0 t
  let b := max 0 t
  have hab : a ≤ b := (min_le_left _ _).trans (le_max_left _ _)
  have hz : (0 : ℝ) ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  have ht' : t ∈ Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
  have hseg : Icc a b ⊆ J := hJ.uIcc_subset hzero ht
  let Ω : Set (Q × ℝ × E) := {z | z.1 ∈ W ∧ z.2.2 ∈ U}
  have hΩ : IsOpen Ω :=
    (hW.preimage continuous_fst).inter (hU.preimage continuous_snd.snd)
  have hF : ContDiffOn ℝ ∞ (fun z : Q × ℝ × E ↦ V z.1 z.2.2) Ω :=
    hV.comp (contDiffOn_fst.prodMk contDiffOn_snd.snd) (fun _ hz ↦ hz)
  obtain ⟨ε, A, Φ, hε, hA, hbase, _, hΦ, _, _, _, _, huniq, _⟩ :=
    smoothODEDependence Ω (fun p _ z ↦ V p z) hΩ hF a b 0 q (x q) hab hz
      ((hx q hq).continuousOn.mono hseg)
      (fun s hs ↦ (hx q hq s (hseg ⟨hs.1.le, hs.2.le⟩)).hasDerivAt
        (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs)
          (Ioo_subset_Icc_self.trans hseg)))
      (fun s hs ↦ ⟨hq, hxU q hq (hseg hs)⟩)
  let K := Ioo (a - ε) (b + ε)
  let d : Q → Q × ℝ × E := fun p ↦ (p, 0, x p 0)
  have hd : ContDiffOn ℝ ∞ d W :=
    contDiffOn_id.prodMk (contDiffOn_const.prodMk hx0)
  let B := W ∩ d ⁻¹' A
  have hB : IsOpen B := hd.continuousOn.isOpen_inter_preimage hW hA
  have hqB : q ∈ B := ⟨hq, hbase⟩
  have htK : t ∈ K :=
    ⟨(sub_lt_self a hε).trans_le ht'.1, ht'.2.trans_lt (lt_add_of_pos_right b hε)⟩
  let y : Q × ℝ → E := fun z ↦ Φ (d z.1) z.2
  have hy : ContDiffOn ℝ ∞ y (B ×ˢ K) :=
    hΦ.comp ((hd.comp (s := B ×ˢ K) contDiffOn_fst (fun _ hz ↦ hz.1.1)).prodMk contDiffOn_snd)
      (fun _ hz ↦ ⟨hz.1.2, hz.2⟩)
  refine ⟨B ×ˢ K, y, hB.prod isOpen_Ioo, ⟨hqB, htK⟩,
    (fun _ hz ↦ ⟨hz.1.1, mem_univ _⟩), hy, ?_⟩
  intro z hz
  exact (huniq (d z.1) hz.1.1.2 J hJ hzero (x z.1)
    (hx z.1 hz.2.1).continuousOn
    (fun s hs ↦ (hx z.1 hz.2.1 s (interior_subset hs)).hasDerivAt
      (mem_interior_iff_mem_nhds.mp hs))
    (fun s hs ↦ ⟨hz.2.1, hxU z.1 hz.2.1 hs⟩) rfl z.2 ⟨hz.2.2, hz.1.2⟩).symm

end Hilbert16
