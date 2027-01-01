/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SurfaceTCovA
public import LeanPool.MandelbrotLocalConnectivity.CoverFacts
public import LeanPool.MandelbrotLocalConnectivity.SurfacePairD

/-! # The annular covers of `U_N \ A_m` for the structure pulled back by `F^[n]`

See [Jas26a, Sections 2.2, 3.1].

`w` is a homeomorphism of the plane for which `F^[n] ∘ w⁻¹` is holomorphic on `w (U_N)`. Then `w
(U_N)` is a bounded connected open set and the holes go to disjoint non-degenerate full continua,
so `CoverFacts.exists_family` gives the
annular covers in the image, and `tcov_of_AC` carries them back. The same `w` serves all times `m`
and all holes. -/

public section

open Set Filter Topology Complex Metric Function

noncomputable section
namespace MLC.Surf
open AlignActual (Hole Ct)

variable {F : ℂ → ℂ} {x₀ : ℂ} {p : ℕ} {K : ZMod p → Set ℂ} {n : ℕ} [NeZero p]
  {R : Frame F x₀ K n} {U : Set ℂ}

lemma compl_image (w : ℂ ≃ₜ ℂ) (s : Set ℂ) : (w '' s)ᶜ = w '' sᶜ :=
  (image_compl_eq w.bijective).symm

/--
**The annular covers exist at all holes of `A_m`**, for a given straightening `w`. `hU1`:
`PlaneUnif`, ACCEPTED (uniformization theorem). `hE`: `ExtRiemann`, ACCEPTED (Riemann mapping
theorem).
-/
theorem exists_tcov (hU1 : CoverFacts.PlaneUnif) (hE : Annul.ExtRiemann) (hUo : IsOpen U)
    (hUc : IsConnected U) (hKU : ∀ i, K i ⊆ U) (hKn : ∀ i, (K i).Nontrivial)
    (hKf : ∀ i, IsPreconnected (K i)ᶜ) (hsub : F ⁻¹' U ⊆ U)
    (hb : IsCompact (closure (F ⁻¹' U))) (hn : 1 ≤ n) (w : ℂ ≃ₜ ℂ)
    (hw : DifferentiableOn ℂ (fun u => F^[n] (w.symm u)) (w '' (F^[n] ⁻¹' U))) {m : ℕ}
    (hm : m ≤ n) :
    ∃ (G : R.Disk → ℂ → ℂ) (h' : R.Disk → ℝ), ∀ Y ∈ Ct R m, TCov R U m Y (G Y) (h' Y) :=
  by
  have hg : Continuous F^[n] := R.dbl.cont.iterate n
  have hVo : IsOpen (F^[n] ⁻¹' U) := hUo.preimage hg
  have hsur : Surjective F^[n] := R.dbl.surj.iterate n
  have hVc : IsConnected (F^[n] ⁻¹' U) :=
    ⟨hUc.nonempty.preimage hsur, conn_UN R hUc.isPreconnected hKU n⟩
  have : Finite R.Disk := finite_disk R
  obtain ⟨N, ⟨e⟩⟩ :=
    Finite.exists_equiv_fin
      (Ct R m)
        -- the holes, numbered
  let B : ℕ → Set ℂ := fun i =>
    if hi : i < N then w '' ((e.symm ⟨i, hi⟩).val.val.2 ∩ Tn F K m) else ∅
  have hB : ∀ i (hi : i < N), B i = w '' ((e.symm ⟨i, hi⟩).val.val.2 ∩ Tn F K m) := fun i hi =>
    dite_eq_left hi
  have hB' : ∀ i (hi : i < N), B i = w '' ((e.symm ⟨i, hi⟩).val.val.2 ∩ Tn F K n) := fun i hi =>
    by rw [hB i hi, hole_eq hm (e.symm ⟨i, hi⟩).property]
  have hTU : Tn F K n ⊆ F^[n] ⁻¹' U := fun z hz => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hz
    exact hKU j hj
  obtain ⟨P, h, H⟩ :=
    CoverFacts.exists_family hU1 hE (O := w '' (F^[n] ⁻¹' U)) (p := N) (K := B)
      (w.isOpenMap _ hVo) (hVc.image _ w.continuous.continuousOn)
      ((hb.image w.continuous).isBounded.subset (image_mono (bdd_UN hsub hn)))
      (fun i hi => by rw [hB' i hi]; exact (hole_compact _).image w.continuous)
      (fun i hi => by rw [hB' i hi]; exact (hole_conn _).image _ w.continuous.continuousOn)
      (fun i hi => by
        rw [hB' i hi, compl_image]
        exact (hole_full hKf _).image _ w.continuous.continuousOn)
      (fun i hi => by rw [hB' i hi]; exact (hole_nontrivial hKn _).image w.injective)
      (fun i hi j hj hij => by
        rw [hB i hi, hB j hj]
        refine (disjoint_image_iff w.injective).2 (hole_disj (fun h => hij ?_) _ _)
        exact congrArg Fin.val (e.symm.injective (Subtype.ext h)))
      (fun i hi => by rw [hB' i hi]; exact image_mono (inter_subset_right.trans hTU))
        -- the union of the holes
  have hun : ⋃ j ∈ Iio N, B j = w '' Tn F K m :=
    by
    refine Subset.antisymm (iUnion₂_subset fun j hj => ?_) ?_
    · rw [hB j hj]; exact image_mono inter_subset_right
    · rintro _ ⟨z, hz, rfl⟩
      rw [← hole_union (R := R) hm] at hz
      obtain ⟨Y, h1, h2⟩ := mem_iUnion₂.1 hz
      refine mem_iUnion₂.2 ⟨e ⟨Y, h1⟩, (e ⟨Y, h1⟩).isLt, ?_⟩
      rw [hB _ (e ⟨Y, h1⟩).isLt]
      refine ⟨z, ?_, rfl⟩
      rw [show (⟨(e ⟨Y, h1⟩ : ℕ), (e ⟨Y, h1⟩).isLt⟩ : Fin N) = e ⟨Y, h1⟩ from rfl,
        e.symm_apply_apply];
      exact h2
  have hset : w '' (F^[n] ⁻¹' U) \ ⋃ j ∈ Iio N, B j = w '' (F^[n] ⁻¹' U \ Tn F K m) := by
    rw [hun, image_sdiff w.injective]
  have hTc : IsClosed (Tn F K m) := (isClosed_un R.cyc).preimage (R.dbl.cont.iterate m)
  have key : ∀ Y : R.Disk, ∃ (G : ℂ → ℂ) (h' : ℝ), Y ∈ Ct R m → TCov R U m Y G h' :=
    fun Y => by
    by_cases hY : Y ∈ Ct R m
    · have h1 := H (e ⟨Y, hY⟩) (e ⟨Y, hY⟩).isLt
      rw [hset, hB _ (e ⟨Y, hY⟩).isLt,
        show (⟨(e ⟨Y, hY⟩ : ℕ), (e ⟨Y, hY⟩).isLt⟩ : Fin N) = e ⟨Y, hY⟩ from rfl,
        e.symm_apply_apply] at h1
      exact
        ⟨_, _, fun _ => tcov_of_AC w (hVo.sdiff hTc) (hw.mono (image_mono sdiff_subset)) h1⟩
    · exact ⟨id, 0, fun h => absurd h hY⟩
  choose G h' hG using key
  exact ⟨G, h', hG⟩

end MLC.Surf
