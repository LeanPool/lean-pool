/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.PatchLimit

/-! # Closedness on an arbitrary open set, by compact exhaustion -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)

variable {f g χ : X → ℝ} {M Δ : ℝ} {U : Set X}
variable {v : ℕ → X → ℝ} {w : X → ℝ} {B : ℝ}

theorem patch_lower (o : IsOpen U) (hf : ∀ n, D.LocalDomain U (v n)) (p : 0 ≤ M)
    (b : ∀ n, ∀ x ∈ U, |v n x| ≤ M) (l : ∀ x ∈ U, Tendsto (fun n => v n x) atTop (𝓝 (w x)))
    (r : 0 ≤ B) (i : ∀ n, h.patchEnergy d U (v n) ≤ ENNReal.ofReal B) :
    D.LocalDomain U w ∧ h.patchEnergy d U w ≤ ENNReal.ofReal B := by
  constructor
  · intro x hx
    obtain ⟨V,hV,k,u,e,_⟩ := h.patch_limit d o hf p b l r i isCompact_singleton
      (singleton_subset_iff.mpr hx)
    exact ⟨V,hV,k (mem_singleton x),u,e⟩
  let : LocallyCompactSpace U := o.locallyCompactSpace
  let K := fun n => (Subtype.val : U → X) '' compactCovering U n
  have eq : ⋃ n, K n = U := by
    unfold K
    rw [← image_iUnion,iUnion_compactCovering,image_univ,Subtype.range_coe]
  have m : Monotone K := fun _ _ h => image_mono (compactCovering_subset _ h)
  unfold patchEnergy
  rw [← eq,setLIntegral_iUnion_of_directed _ m.directed_le]
  apply iSup_le
  intro n
  obtain ⟨V,_,s,_,_,e⟩ := h.patch_limit d o hf p b l r i
    ((isCompact_compactCovering U n).image continuous_subtype_val)
    (show K n ⊆ U from fun _ ⟨x,_,he⟩ => he ▸ x.property)
  exact (lintegral_mono_set s).trans e

theorem patch_closed (o : IsOpen U) (hf : ∀ n, D.LocalDomain U (v n))
    (b : ∃ C, ∀ n, ∀ x ∈ U, |v n x| ≤ C)
    (l : ∀ x ∈ U, Tendsto (fun n => v n x) atTop (𝓝 (w x)))
    (i : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ m,
      h.patchEnergy d U (fun x => v n x - v m x) ≤ ENNReal.ofReal ε) :
    D.LocalDomain U w ∧ Tendsto (fun n => h.patchEnergy d U (fun x => w x - v n x))
      atTop (𝓝 0) := by
  obtain ⟨C,c⟩ := b
  have a (ε : ℝ) (he : 0 < ε) : ∀ᶠ m in atTop,
      D.LocalDomain U (fun x => w x - v m x) ∧
        h.patchEnergy d U (fun x => w x - v m x) ≤ ENNReal.ofReal ε := by
    obtain ⟨N,j⟩ := i ε he
    filter_upwards [eventually_ge_atTop N] with m hm
    refine h.patch_lower d (v := fun n x => v (m+n) x - v m x) o ?_
      (show 0 ≤ 2*|C| by positivity) ?_ ?_ he.le (fun n => j m hm (m+n) (by omega))
    · intro n
      simpa only [one_mul,neg_one_mul,sub_eq_add_neg] using (hf (m+n)).linear (hf m) 1 (-1)
    · intro n x hx
      exact (abs_sub _ _).trans (by linarith [c (m+n) x hx,c m x hx,le_abs_self C])
    intro x hx
    exact ((l x hx).comp (tendsto_atTop_mono (fun n => Nat.le_add_left n m) tendsto_id)).sub_const _
  constructor
  · obtain ⟨m,j,_⟩ := (a 1 one_pos).exists
    simpa using j.linear (hf m) 1 1
  apply ENNReal.tendsto_nhds_zero.mpr
  intro δ hδ
  obtain ⟨ε,_,he,k⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ
  exact (a ε (ENNReal.ofReal_pos.mp he)).mono fun _ q => q.2.trans k.le

end
end LiYau.FormData.IsDirichlet
