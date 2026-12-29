/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SurfacePairB
public import LeanPool.MandelbrotLocalConnectivity.CoverB

/-! # The covers at time `m` from annular covers of plane domains

`acov_of_AC`: an annular cover `P` of the plane domain `w (V \ A)`, in the sense of
`CoverFacts.AC`, `w` a homeomorphism of the plane, gives the topological annular cover `w⁻¹ ∘ P`
of `V \ A`. `w` is to straighten the structure pulled
back by `F^[n]`; `tcov_of_AC` adds the holomorphy, for `F^[n] ∘ w⁻¹` holomorphic. With `w = id`,
`CoverFacts.exists_AC` shows that `ACov` is satisfiable. -/

public section

open Set Filter Topology Complex Metric Function

noncomputable section
namespace MLC.Surf
open Funnel (S isOpen_S S_mono)

theorem acov_of_AC {V A B : Set ℂ} {P : ℂ → ℂ} {h : ℝ} (w : ℂ ≃ₜ ℂ) (hV : IsOpen (V \ A))
    (hBA : B ⊆ A) (C : CoverFacts.AC (w '' B) (w '' (V \ A)) P h) :
    ACov V A B (fun z => w.symm (P z)) h :=
  by
  have hm : MapsTo (fun z => w.symm (P z)) (S h) (V \ A) := fun z hz =>
    by
    obtain ⟨u, h1, h2⟩ := C.maps hz
    change w.symm (P z) ∈ _
    rw [← h2, w.symm_apply_apply]; exact h1
  have himg : ∀ {O : Set ℂ}, IsOpen O → IsOpen (w '' O) := fun hO => w.isOpenMap _ hO
  refine
    ⟨C.h_pos, w.symm.continuous.comp_continuousOn C.diff.continuousOn, hm, ?_, fun z hz =>
      by simp only [C.period z hz], fun O hO hB => ?_, ?_, fun t ht => ?_⟩
  · have h1 := C.covering (himg hV)
    let e : ↥(w '' (V \ A)) ≃ₜ ↥(V \ A) := (w.image (V \ A)).symm
    have h2 : hm.restrict = e ∘ C.maps.restrict :=
      funext fun z => by
        apply (w.image (V \ A)).injective
        rw [comp_apply, Homeomorph.apply_symm_apply]
        exact Subtype.ext (w.apply_symm_apply _)
    rw [h2]; exact (IsCoveringMap.homeomorph_comp_iff e).2 h1
  · obtain ⟨ε, h1, h2⟩ := C.low _ (himg hO) (image_mono hB)
    refine ⟨ε, h1, fun z hz hd => ?_⟩
    obtain ⟨u, h3, h4⟩ := h2 z hz hd
    show w.symm (P z) ∈ _
    rw [← h4, w.symm_apply_apply]; exact h3
  · obtain ⟨ε, h1, h2⟩ := C.inj
    exact ⟨ε, h1, fun z hz z' hz' h3 h4 h5 => h2 z hz z' hz' h3 h4 (w.symm.injective h5)⟩
  · obtain ⟨O, h1, h2, h3⟩ := C.onto t ht
    refine
      ⟨w ⁻¹' O, h1.preimage w.continuous, fun b hb => h2 ⟨b, hb, rfl⟩, fun u hu hu' => ?_⟩
    have hK : w u ∉ w '' B := fun h4 =>
      by
      obtain ⟨b, h5, h6⟩ := h4
      exact hu'.2 (hBA (w.injective h6 ▸ h5))
    obtain ⟨z, h4, h5, h6⟩ := h3 _ hu hK
    exact ⟨z, h4, h5, by show w.symm (P z) = u; rw [h6, w.symm_apply_apply]⟩

variable {F : ℂ → ℂ} {x₀ : ℂ} {p : ℕ} {K : ZMod p → Set ℂ} {n : ℕ} {R : Frame F x₀ K n} {U : Set ℂ}

/--
**`TCov` from `CoverFacts.AC`**: `w` straightens the structure pulled back by `F^[n]` on `U_N \
A_m`.
-/
theorem tcov_of_AC {m : ℕ} {Y : R.Disk} {P : ℂ → ℂ} {h : ℝ} (w : ℂ ≃ₜ ℂ)
    (hV : IsOpen (F^[n] ⁻¹' U \ Tn F K m))
    (hw : DifferentiableOn ℂ (fun u => F^[n] (w.symm u)) (w '' (F^[n] ⁻¹' U \ Tn F K m)))
    (C : CoverFacts.AC (w '' (Y.val.2 ∩ Tn F K m)) (w '' (F^[n] ⁻¹' U \ Tn F K m)) P h) :
    TCov R U m Y (fun z => w.symm (P z)) h :=
  ⟨acov_of_AC w hV inter_subset_right C, hw.comp C.diff C.maps⟩

end MLC.Surf
