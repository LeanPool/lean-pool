/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.DenseGeneralPosition
public import LeanPool.TopologyByExample.Theorems.PlaneClosedCover
public import LeanPool.TopologyByExample.Spaces.RadialPlane

/-!
# Failure of countable metacompactness in the radial plane

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
open Set Function
namespace TopologyByExample.RadialPlane

/-- A sequence with no three collinear meets every line in finitely many points. -/
theorem finite_line_preimage_general_position (u : ℕ → ℝ × ℝ)
    (hu : ∀ i j k, i ≠ j → j ≠ k → k ≠ i → planeDet (u i) (u j) (u k) ≠ 0)
    (p v : ℝ × ℝ) (hv : v ≠ 0) :
    (line p v ⁻¹' (ofPlane '' range u)).Finite := by
  by_contra h
  let f := Set.Infinite.natEmbedding (line p v ⁻¹' (ofPlane '' range u)) h
  have hf (n : ℕ) : ∃ i, u i = p + (f n).val • v := by
    obtain ⟨q, ⟨i, rfl⟩, hq⟩ := (f n).property
    exact ⟨i, ofPlane_injective hq⟩
  choose idx hidx using hf
  have hi : Injective idx := by
    intro i j hij
    apply f.injective
    apply Subtype.ext
    apply smul_left_injective ℝ hv
    apply add_left_cancel (a := p)
    rw [← hidx i, ← hidx j, hij]
  have hz := hu (idx 0) (idx 1) (idx 2)
    (hi.ne (by decide)) (hi.ne (by decide)) (hi.ne (by decide))
  apply hz
  rw [hidx, hidx, hidx]
  simp only [planeDet, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring

/-- The radial plane is not countably metacompact. -/
theorem not_countablyMetacompactSpace : ¬ CountablyMetacompactSpace RadialPlane := by
  obtain ⟨u, hui, hud, hu⟩ := exists_dense_sequence_general_position
  have hui' : Injective u := fun i j h ↦ hui (congrArg Prod.fst h)
  let F (n : ℕ) : Set RadialPlane := ofPlane '' (u '' Ici n)
  have hFc : ∀ n, IsClosed (F n) := by
    intro n
    apply isClosed_of_finite_line
    intro p v hv
    apply (finite_line_preimage_general_position u hu p v hv).subset
    exact preimage_mono (image_mono (image_subset_range _ _))
  have hFm : Antitone F := fun _ _ hij ↦ image_mono (image_mono (Ici_subset_Ici.mpr hij))
  have hF : ⋂ n, F n = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨q, ⟨i, _, rfl⟩, hqi⟩ := mem_iInter.mp hx 0
    obtain ⟨r, ⟨j, hj, rfl⟩, hqj⟩ := mem_iInter.mp hx (i + 1)
    have hij := hui' (ofPlane_injective (hqi.trans hqj.symm))
    change i + 1 ≤ j at hj
    omega
  have hd : ∀ n, Dense (ofPlane ⁻¹' F n) := by
    intro n
    apply (hud.sdiff_finite ((finite_lt_nat n).image u)).mono
    rintro q ⟨⟨i, rfl⟩, hi⟩
    refine ⟨u i, ⟨i, ?_, rfl⟩, rfl⟩
    change n ≤ i
    by_contra hin
    exact hi ⟨i, lt_of_not_ge hin, rfl⟩
  exact not_countablyMetacompactSpace_of_plane_dense_closed_sets ofPlane
    continuous_horizontal continuous_vertical F hFc hFm hF hd

end TopologyByExample.RadialPlane
