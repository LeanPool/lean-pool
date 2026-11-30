/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Analysis.SmoothNonautonomousFlow
public import LeanPool.Hilbert16.Proof.Analysis.TransverseSeparatrixSections

/-! # Smoothness of selected first exits through a horizontal level
Source: manuscript §2.4, lines 265–274; PROOF_ROUTE Section 2 item 4.
-/

@[expose] public section

open Set Filter
open scoped ContDiff Topology

namespace Hilbert16

/-- A selected first exit of a smooth planar field with positive vertical velocity is
smooth jointly with its flight time. The selector itself need not initially be continuous.

Source: manuscript §2.4, lines 265–274, expanded finite-time regularity argument.
DAG: G11_SmoothMonotoneFirstExit.
Proof: fix one supplied trajectory. Smooth finite-time ODE dependence gives a flow near
its initial data on an open extension of its closed time interval. Compose with the smooth
initial state. The transverse implicit function theorem for the second coordinate minus
the exit level gives a smooth positive local hit time and a smooth endpoint. The flow's
second coordinate is strictly increasing. ODE uniqueness identifies any supplied path
with this flow on their common interval. If the supplied exit were earlier, strict
increase would give two different values at the same level; if it were later, the local
hit would violate the supplied first-exit inequality. Thus the selectors equal the local
smooth functions. Their smooth germs at every point give smoothness on the open domain.
No uniform bound on the selected times or compactness of the input domain is needed. -/
theorem smoothMonotoneFirstExit
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (U : Set Q) (Ω : Set (Q × (ℝ × ℝ))) (X : Q → (ℝ × ℝ) → ℝ × ℝ)
    (hU : IsOpen U) (hΩ : IsOpen Ω)
    (hX : ContDiffOn ℝ ∞ (fun z : Q × (ℝ × ℝ) ↦ X z.1 z.2) Ω)
    (hpos : ∀ p z, (p, z) ∈ Ω → 0 < (X p z).2)
    (init hit : Q → ℝ × ℝ) (τ : Q → ℝ) (v : ℝ)
    (hi : ContDiffOn ℝ ∞ init U)
    (hpath : ∀ p ∈ U, ∃ γ : ℝ → ℝ × ℝ,
      0 < τ p ∧ γ 0 = init p ∧ γ (τ p) = hit p ∧ (hit p).2 = v ∧
      (∀ t ∈ Icc 0 (τ p), HasDerivAt γ (X p (γ t)) t) ∧
      (∀ t ∈ Icc 0 (τ p), (p, γ t) ∈ Ω) ∧
      (∀ t ∈ Ico 0 (τ p), (γ t).2 < v)) :
    ContDiffOn ℝ ∞ hit U ∧ ContDiffOn ℝ ∞ τ U := by
  have : CompleteSpace Q := FiniteDimensional.completeSpace ℝ Q
  suffices hlocal : ∀ p ∈ U, ContDiffAt ℝ ∞ hit p ∧ ContDiffAt ℝ ∞ τ p by
    exact ⟨hU.contDiffOn_iff.mpr (fun p hp ↦ (hlocal p hp).1),
      hU.contDiffOn_iff.mpr (fun p hp ↦ (hlocal p hp).2)⟩
  intro p hp
  obtain ⟨γ, hτ, hstart, hend, hlevel, hode, hmem, hbefore⟩ := hpath p hp
  let Ω' : Set (Q × ℝ × (ℝ × ℝ)) := {z | (z.1, z.2.2) ∈ Ω}
  have hΩ' : IsOpen Ω' := hΩ.preimage (continuous_fst.prodMk continuous_snd.snd)
  have hX' : ContDiffOn ℝ ∞
      (fun z : Q × ℝ × (ℝ × ℝ) ↦ X z.1 z.2.2) Ω' :=
    hX.comp (contDiffOn_fst.prodMk contDiffOn_snd.snd) (fun _ hz ↦ hz)
  obtain ⟨ε, W, Φ, hε, hW, hpW, _, hΦ, hinit, hmaps, hΦode, href, huniq⟩ :=
    smoothNonautonomousFlow Ω' (fun q _ z ↦ X q z) hΩ' hX'
      0 (τ p) 0 p γ hτ.le ⟨le_rfl, hτ.le⟩
      (fun t ht ↦ (hode t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hode t (Ioo_subset_Icc_self ht)) hmem
  let J := Ioo (0 - ε) (τ p + ε)
  let data : Q → Q × ℝ × (ℝ × ℝ) := fun q ↦ (q, 0, init q)
  let A := U ∩ data ⁻¹' W
  have hdata : ContDiffOn ℝ ∞ data U :=
    contDiffOn_id.prodMk (contDiffOn_const.prodMk hi)
  have hA : IsOpen A := hdata.continuousOn.isOpen_inter_preimage hU hW
  have hpA : p ∈ A := ⟨hp, by
    change (p, 0, init p) ∈ W
    simpa only [hstart] using hpW⟩
  let c : Q → ℝ → ℝ × ℝ := fun q t ↦ Φ (data q) t
  have hc : ContDiffOn ℝ ∞ (fun z : Q × ℝ ↦ c z.1 z.2) (A ×ˢ J) :=
    hΦ.comp (((hdata.mono inter_subset_left).comp (s := A ×ˢ J) contDiffOn_fst
      (fun _ hz ↦ hz.1)).prodMk contDiffOn_snd) (fun _ hz ↦ ⟨hz.1.2, hz.2⟩)
  have hT : τ p ∈ J := ⟨by linarith, by linarith⟩
  have hzero : (0 : ℝ) ∈ J := ⟨by linarith, by linarith⟩
  have hcbase : c p (τ p) = hit p := by
    dsimp [c, data]
    rw [← hstart, href _ ⟨hτ.le, le_rfl⟩, hend]
  have hct (q) (hq : q ∈ A) (t) (ht : t ∈ J) :
      HasDerivAt (c q) (X q (c q t)) t := hΦode _ hq.2 t ht
  have hcm (q) (hq : q ∈ A) (t) (ht : t ∈ J) :
      (q, c q t) ∈ Ω := hmaps _ hq.2 t ht
  obtain ⟨V, δ, a, hV, hpV, hVA, ha⟩ := transverseSeparatrixSections
    (ι := Unit) A p hA hpA (fun _ ↦ c) (fun _ _ z ↦ z.2 - v)
    (fun _ ↦ τ p) (fun _ ↦ A ×ˢ J) (fun _ ↦ univ)
    (fun _ ↦ hA.prod isOpen_Ioo) (fun _ ↦ isOpen_univ) (fun _ ↦ hc)
    (fun _ ↦ contDiffOn_snd.snd.sub contDiffOn_const)
    (fun _ ↦ ⟨hpA, hT⟩) (fun _ ↦ mem_univ _)
    (fun _ ↦ by rw [hcbase, hlevel, sub_self])
    (fun _ ↦ by
      rw [(hct p hpA _ hT).deriv]
      have hd := (hasFDerivAt_snd (𝕜 := ℝ) (p := c p (τ p))).sub_const v
      rw [hd.fderiv]
      exact (hpos p _ (hcm p hpA _ hT)).ne')
  obtain ⟨hδ, habase, has, hcas, hamem, hpatch⟩ := ha ()
  let B := V ∩ (a ()) ⁻¹' Ioi 0
  have hB : IsOpen B := has.continuousOn.isOpen_inter_preimage hV isOpen_Ioi
  have hpB : p ∈ B := ⟨hpV, by
    change 0 < a () p
    rw [habase]
    exact hτ⟩
  have heq (q) (hq : q ∈ B) : τ q = a () q ∧ hit q = c q (a () q) := by
    have hqA := hVA hq.1
    have hroot := hpatch q hq.1 _ (hamem q hq.1)
    have hat : a () q ∈ J := hroot.1.2
    have hlev : (c q (a () q)).2 = v := sub_eq_zero.mp (hroot.2.2.mpr rfl)
    obtain ⟨y, hτq, hy0, hyend, hyl, hyode, hym, hybefore⟩ := hpath q hqA.1
    have hcompare (t) (ht : t ∈ Icc 0 (τ q)) (htJ : t ∈ J) : y t = c q t :=
      huniq (data q) hqA.2 (Icc 0 (τ q)) ordConnected_Icc ⟨le_rfl, hτq.le⟩ y
        (fun t ht ↦ (hyode t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ hyode t (interior_subset ht)) hym hy0 t ⟨ht, htJ⟩
    have hmono : StrictMonoOn (fun t ↦ (c q t).2) J :=
      strictMonoOn_of_deriv_pos (convex_Ioo _ _)
        (fun t ht ↦ (hct q hqA t ht).hasFDerivAt.snd.hasDerivAt.continuousAt.continuousWithinAt)
        (fun t ht ↦ by
          rw [(hct q hqA t (interior_subset ht)).hasFDerivAt.snd.hasDerivAt.deriv]
          simpa using hpos q _ (hcm q hqA t (interior_subset ht)))
    have htEq : τ q = a () q := by
      rcases lt_trichotomy (τ q) (a () q) with hlt | he | hgt
      · have hτJ : τ q ∈ J := ⟨hzero.1.trans hτq, hlt.trans hat.2⟩
        have he := hcompare (τ q) ⟨hτq.le, le_rfl⟩ hτJ
        have hh : (c q (τ q)).2 < (c q (a () q)).2 := hmono hτJ hat hlt
        rw [← he, hyend, hyl, hlev] at hh
        exact (lt_irrefl _ hh).elim
      · exact he
      · have he := hcompare (a () q) ⟨le_of_lt hq.2, hgt.le⟩ hat
        have hh := hybefore _ ⟨le_of_lt hq.2, hgt⟩
        rw [he, hlev] at hh
        exact (lt_irrefl _ hh).elim
    refine ⟨htEq, ?_⟩
    rw [← hyend, htEq]
    exact hcompare _ ⟨le_of_lt hq.2, htEq.ge⟩ hat
  constructor
  · apply ((hcas.mono inter_subset_left).contDiffAt (hB.mem_nhds hpB)).congr_of_eventuallyEq
    filter_upwards [hB.mem_nhds hpB] with q hq
    exact (heq q hq).2
  · apply ((has.mono inter_subset_left).contDiffAt (hB.mem_nhds hpB)).congr_of_eventuallyEq
    filter_upwards [hB.mem_nhds hpB] with q hq
    exact (heq q hq).1

end Hilbert16
