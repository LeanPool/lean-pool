/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.Geometry

/-! Finite selection of local all-line barriers by compactness. -/

@[expose] public section

namespace OpaqueSets

open Set Metric

/-- If the interiors of regions cover an all-line barrier of a compact target,
and each region has its own barrier, finitely many of those barriers suffice.
Both the initial and the resulting opacity quantify over every affine line. -/
theorem finite_local_barriers {d : ℕ} {ι : Type*} {K B : Set (Space d)}
    (hK : IsCompact K) (hb : BlocksLines K B) (U F : ι → Set (Space d))
    (ho : ∀ i, IsOpen (U i)) (hcover : B ⊆ ⋃ i, U i)
    (hlocal : ∀ i, BlocksLines (U i) (F i)) :
    ∃ I : Finset ι, BlocksLines K (⋃ i ∈ I, F i) := by
  classical
  let hits (i : ι) : Set (Space d × Space d) :=
    ⋃ t : ℝ, (fun q : Space d × Space d => q.1 + t • q.2) ⁻¹' U i
  have hops (i : ι) : IsOpen (hits i) :=
    isOpen_iUnion fun t => (ho i).preimage (continuous_fst.add (continuous_snd.const_smul t))
  have hc := hK.prod (isCompact_sphere (0 : Space d) 1)
  have cover : K ×ˢ sphere (0 : Space d) 1 ⊆ ⋃ i, hits i := by
    rintro ⟨x, u⟩ ⟨hx, hu⟩
    have hn : ‖u‖ = 1 := by simpa [mem_sphere] using hu
    have hu0 : u ≠ 0 := fun h => by simp [h] at hn
    obtain ⟨t, ht⟩ := hb x hx u hu0
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover ht)
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨t, hi⟩⟩
  obtain ⟨I, hI⟩ := hc.elim_finite_subcover hits hops cover
  refine ⟨I, ?_⟩
  intro x hx v hv
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hv
  have hunit : u ∈ sphere (0 : Space d) 1 := by simpa [mem_sphere] using hu
  obtain ⟨i, hiI, hishit⟩ := mem_iUnion₂.mp
    (hI (show (x, u) ∈ K ×ˢ sphere 0 1 from ⟨hx, hunit⟩))
  change (x, u) ∈ ⋃ t : ℝ, (fun q : Space d × Space d => q.1 + t • q.2) ⁻¹' U i at hishit
  obtain ⟨t, hut⟩ := mem_iUnion.mp hishit
  change x + t • u ∈ U i at hut
  obtain ⟨s, hs⟩ := hlocal i _ hut v hv
  refine ⟨t * ‖v‖⁻¹ + s, mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hiI,?_⟩⟩⟩
  simpa only [u, smul_smul, add_smul, add_assoc] using hs

end OpaqueSets
