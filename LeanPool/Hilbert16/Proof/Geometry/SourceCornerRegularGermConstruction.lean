/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SourceCornerRegularGerms
public import LeanPool.Hilbert16.Proof.Geometry.SourceCenteredSectionPatch
public import LeanPool.Hilbert16.Proof.Geometry.HostSourceSmoothness
public import LeanPool.Hilbert16.Proof.Analysis.PlaneRegularPassageGerm
public import LeanPool.Hilbert16.Proof.Geometry.NominalSaddleChartSections

/-! # Finite regular continuation for the supplied nominal chart
Source: manuscript §2.4, lines 253–274.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16
open HostSourceFamily HostSectionGaps HostCyclicPassage

/-- Continue the nominal regular legs without asserting moving branch centers or
an orientation sign.

Source: manuscript §2.4, lines 253–274; PROOF_ROUTE Section 2 items 4–5.
DAG: G11_SourceCornerRegularGerms.
Proof to be formalized:
Apply sourceCenteredSectionPatch to the preceding and current physical sections.
Intersect their parameter neighborhoods with C.W. Shrink the scalar interval to
lie in the chart square at both fixed faces. The faces p,x ↦ H(p,(u,x)) and
p,y ↦ H(p,(y,v)) are jointly smooth by C.valid, and injective by the chart inverse.
The smooth chart and inverse have inverse state derivatives. The face tangent and
the field are independent because the conjugated normal components are -u*A and
v*B, both nonzero. The physical section determinants are nonzero by the patch lemma.

Transport to pair coordinates by ContinuousLinearEquiv.finTwoArrow. Compose the
reference paths with that equivalence and use parameterField_contDiff for the
field on the full plane. Apply localPassage to each reference path, with the moving
centered physical section and the fixed chart face as its two sections. Both
reference endpoints have scalar zero, since the supplied stable centers vanish
at zero. Its two open partial homeomorphisms supply the scalar maps; the flight
functions supply a and c. The localPassage time windows are strictly positive,
and its open time extension contains each closed flight interval. Compose paths
with the inverse plane equivalence to obtain the original-field integral curves.
The scalar maps are zero at the nominal input and have nonzero derivatives by
localPassage. Shrink the outgoing domain by continuity so its output remains in
the current centered interval. Intersect the two parameter neighborhoods, keeping
the open map domains and restricting their trajectory assertions to the common W.
No supplied branch identity or positive derivative is used in this construction.
-/
theorem sourceCornerRegularGerms {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (_hT : 0 < T) (D₀ : HostSectionGaps.Data d T)
    (_hglobal : ∀ j, (D₀.localData j).domain = univ)
    (hsmooth : ∀ j, ContDiffOn ℝ ∞ (D₀.localData j).unstableCoordinate D₀.parameters ∧
      ContDiffOn ℝ ∞ (D₀.localData j).stableCoordinate D₀.parameters)
    (k : Edge s)
    (C : HostNominalSaddleChartData D₀ k)
    (u v : ℝ) (hu : u ∈ Ioo 0 C.radius) (hv : v ∈ Ioo 0 C.radius)
    (hinpath : ∃ (L : ℝ) (α : ℝ → Hilbert16Target.Plane), 0 < L ∧
      α 0 = centeredParametrization D₀ 0 (previous k) 0 ∧
      α L = C.H 0 (u, 0) ∧ Function.Injective α ∧
      (∀ t, HasDerivAt α (parameterField d T 0 (α t)) t) ∧
      (∀ t, parameterField d T 0 (α t) ≠ 0))
    (houtpath : ∃ (L : ℝ) (γ : ℝ → Hilbert16Target.Plane), 0 < L ∧
      γ 0 = C.H 0 (0, v) ∧ γ L = centeredParametrization D₀ 0 k 0 ∧
      Function.Injective γ ∧
      (∀ t, HasDerivAt γ (parameterField d T 0 (γ t)) t) ∧
      (∀ t, parameterField d T 0 (γ t) ≠ 0)) :
    Nonempty (SourceCornerRegularGerms D₀ k C u v) := by
  obtain ⟨Ui, ri, hUi, h0Ui, hUiD, hri, hci, hsi, hii, hti⟩ :=
    sourceCenteredSectionPatch D₀ (previous k) (hsmooth (previous k)).2
  obtain ⟨Uo, ro, hUo, h0Uo, hUoD, hro, hco, hso, hio, hto⟩ :=
    sourceCenteredSectionPatch D₀ k (hsmooth k).2
  obtain ⟨hfi, hfo, hfii, hfoi, hfti, hfto⟩ := nominalSaddleChartSections C u v hu hv
  let U := C.W ∩ Ui ∩ Uo
  let r := min C.radius (min ri ro)
  have hU : IsOpen U := (C.valid.1.inter hUi).inter hUo
  have h0U : (0 : Parameters s) ∈ U := ⟨⟨C.valid.2.1, h0Ui⟩, h0Uo⟩
  have hr : 0 < r := lt_min C.valid.2.2.2.1 (lt_min hri hro)
  have hrC : r ≤ C.radius := min_le_left _ _
  have hri' : r ≤ ri := (min_le_right _ _).trans (min_le_left _ _)
  have hro' : r ≤ ro := (min_le_right _ _).trans (min_le_right _ _)
  have hsmall {R : ℝ} (hR : r ≤ R) : Ioo (-r) r ⊆ Ioo (-R) R := by
    intro x hx
    exact ⟨lt_of_le_of_lt (neg_le_neg hR) hx.1, hx.2.trans_le hR⟩
  have hz : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_neg_of_pos hr, hr⟩
  have hsubi : U ×ˢ Ioo (-r) r ⊆ Ui ×ˢ Ioo (-ri) ri :=
    fun z hz ↦ ⟨hz.1.1.2, hsmall hri' hz.2⟩
  have hsubo : U ×ˢ Ioo (-r) r ⊆ Uo ×ˢ Ioo (-ro) ro :=
    fun z hz ↦ ⟨hz.1.2, hsmall hro' hz.2⟩
  have hsubC : U ×ˢ Ioo (-r) r ⊆ C.W ×ˢ Ioo (-C.radius) C.radius :=
    fun z hz ↦ ⟨hz.1.1.1, hsmall hrC hz.2⟩
  obtain ⟨A, incoming, a, hA, h0A, hAU, hIs, has, hI0, hId, hIp⟩ :=
    planeRegularPassageGerm U 0 (parameterField d T) hU h0U
      (parameterField_contDiff d T) r hr
      (fun p x ↦ centeredParametrization D₀ p (previous k) x)
      (fun p x ↦ C.H p (u, x)) (hsi.mono hsubi) (hfi.mono hsubC)
      (fun p hp ↦ (hii p hp.1.2).mono (hsmall hri'))
      (fun p hp ↦ (hfii p hp.1.1).mono (hsmall hrC))
      (hti 0 h0Ui 0 (hsmall hri' hz)) (hfti 0 C.valid.2.1) hinpath
  obtain ⟨B, outgoing, c, hB, h0B, hBU, hOs, hcs, hO0, hOd, hOp⟩ :=
    planeRegularPassageGerm U 0 (parameterField d T) hU h0U
      (parameterField_contDiff d T) r hr
      (fun p y ↦ C.H p (y, v)) (fun p y ↦ centeredParametrization D₀ p k y)
      (hfo.mono hsubC) (hso.mono hsubo)
      (fun p hp ↦ (hfoi p hp.1.1).mono (hsmall hrC))
      (fun p hp ↦ (hio p hp.2).mono (hsmall hro'))
      (hfto 0 C.valid.2.1) (hto 0 h0Uo 0 (hsmall hro' hz)) houtpath
  refine ⟨⟨U, A, B, incoming, outgoing, a, c, hU, h0U, (fun p hp ↦ hp.1.1),
    hA, h0A, hB, h0B, hIs, hOs, has, hcs, hI0, hO0, hId, hOd, ?_, ?_⟩⟩
  · intro p hp x hx
    obtain ⟨_, hapos, hpath⟩ := hIp p x hx
    exact ⟨hci p hp.1.2 (hsmall hri' (hAU hx).2), hapos, hpath⟩
  · intro p hp y hy
    obtain ⟨hout, hcpos, hpath⟩ := hOp p y hy
    exact ⟨hco p hp.2 (hsmall hro' hout), hcpos, hpath⟩

end Hilbert16
