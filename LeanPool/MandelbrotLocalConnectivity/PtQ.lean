/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CoverB

/-! # Bushes in the normal form: two rings in series

Package B6 of `notes-review/PartB-blueprint.md`, the referee's M2 (`PartB-referee.md`). `Y ⊆ X`
are full continua with annular covers of heights `h`, `h'`. Let `U` be the component at `Y` of the
intersection of the two
disks bounded by lines in the covers. Then the annulus `U ∖ Y` has height `≥ 1 / (1/s + 1/s')`,
for `s < h/2`, `s' < h'/2`: a curve from `Y` to `∂U` crosses one of the two rings. The inequality
is that of the
library's widths of curve families, `Pw.pw`. -/

public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real ComplexConjugate ENNReal
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts

noncomputable section
namespace MLC.Pt

/-- a curve in the image of a low strip lifts to this strip -/
lemma low_lift {K Y : Set ℂ} {P : ℂ → ℂ} {h s : ℝ} (A : AC K Y P h) (hs : s < h / 2)
    {a b : ℝ} (hab : a < b) {c : ℝ → ℂ} (hc : ContinuousOn c (Ioo a b))
    (hm : ∀ t ∈ Ioo a b, c t ∈ P '' S s) :
    ∃ g : ℝ → ℂ, ContinuousOn g (Ioo a b) ∧ ∀ t ∈ Ioo a b, g t ∈ S s ∧ P (g t) = c t :=
  by
  have hh := A.h_pos
  have hsh : S s ⊆ S h := S_mono (by linarith)
  have hs2 : S s ⊆ S (h / 2) := S_mono hs.le
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  obtain ⟨w, hw, hw'⟩ := hm _ hmid
  set C : Set ℂ := ofReal '' Ioo a b with hC
  have hCc : Convex ℝ C := (convex_Ioo a b).linear_image ofRealCLM.toLinearMap
  have hre : ∀ {x : ℂ}, x ∈ C → x.re ∈ Ioo a b := by rintro _ ⟨t, ht, rfl⟩; simpa using ht
  have hin : ∀ {t : ℝ}, t ∈ Ioo a b → (t : ℂ) ∈ C := fun ht => mem_image_of_mem _ ht
  obtain ⟨G, g1, g2, g3, g4⟩ :=
    A.lift C hCc (fun x => c x.re) (hc.comp continuous_re.continuousOn fun x hx => hre hx)
      (fun x hx => by
        obtain ⟨z, hz, e⟩ := hm _ (hre hx); change c x.re ∈ Y; rw [← e]
        exact A.maps (hsh hz))
      _ (hin hmid) w (hsh hw) (by simpa using hw')
  have hg : ContinuousOn (fun t : ℝ => G t) (Ioo a b) :=
    g1.comp continuous_ofReal.continuousOn fun t ht => hin ht
  refine
    ⟨fun t => G t, hg, fun t ht =>
      ⟨⟨(g2 (hin ht)).1, ?_⟩, by have := g3 _ (hin ht); simpa using this⟩⟩
      -- the height stays below `s`
  have key : ∀ t ∈ Ioo a b, (G t).im ≤ s → (G t).im < s := fun t ht hle =>
    by
    obtain ⟨z, hz, e⟩ := hm t ht
    have h1 : P (G t) = P z := by have := g3 _ (hin ht); rw [this, e]; simp
    obtain ⟨n, hn⟩ :=
      A.inj_half (z := G t) (w := z) ⟨(g2 (hin ht)).1, hle.trans_lt hs⟩ (hs2 hz) h1
    have hIm : (G t).im = z.im := by
      simpa only [add_im, intCast_im, add_zero] using congrArg im hn.symm
    rw [hIm]
    exact hz.2
  by_contra! hge
  have hcim : ContinuousOn (fun t : ℝ => (G t).im) (Ioo a b) :=
    continuous_im.comp_continuousOn hg
  have h0 : (G ((a + b) / 2 : ℝ)).im ≤ s := by rw [g4]; exact hw.2.le
  obtain ⟨τ, hτ, e⟩ := isPreconnected_Ioo.intermediate_value hmid ht hcim ⟨h0, hge⟩
  have e' : (G τ).im = s := e
  exact absurd (key τ hτ e'.le) (by rw [e']; exact lt_irrefl s)

end MLC.Pt
