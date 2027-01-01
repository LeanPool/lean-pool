/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.ClassicalOn
public import LeanPool.LiYau.Form.ClassSlice
public import LeanPool.LiYau.Form.Caloric

/-! # Smooth spatial patches of every regular weak solution -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff NNReal
namespace LiYau.FormData
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}

variable {I : Set ℝ} {U V : Set X} {v vt : ℝ → X → ℝ}
omit [MeasurableSpace X] in
lemma compact_lipschitz [LocallyCompactSpace X] (kV : IsCompact (closure V)) (ho : IsOpen U)
  (hs : closure V ⊆ U) :
    ∃ (χ : X → ℝ) (k : ℝ≥0), LipschitzWith k χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U
      ∧ ∀ x ∈ V, χ x = 1 := by
  obtain ⟨W,o,j,i,k⟩ := exists_open_between_and_isCompact_closure kV ho hs
  suffices v : ∃ (χ : X → ℝ) (k : ℝ≥0), LipschitzWith k χ ∧ tsupport χ ⊆ W ∧ ∀ x ∈ V, χ x = 1 by
    obtain ⟨χ,l,b,u,e⟩ := v
    have g := u.trans subset_closure
    exact ⟨χ,l,b,k.of_isClosed_subset (isClosed_tsupport χ) g,g.trans i,e⟩
  rcases V.eq_empty_or_nonempty with rfl|hn
  · exact ⟨fun _ => 0,0,LipschitzWith.const _,by simp,by simp⟩
  obtain ⟨d,hd,h⟩ := kV.exists_cthickening_subset_open o j
  let χ := fun z => max (1 - infDist z (closure V) / d) 0
  refine ⟨χ,Real.toNNReal (1/d),?_,?_,fun x hx => by
    simp [χ,infDist_zero_of_mem (subset_closure hx)]⟩
  · apply LipschitzWith.max_const
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have hl := (lipschitz_infDist_pt (closure V)).dist_le_mul y x
    rw [Real.dist_eq,NNReal.coe_one,one_mul,dist_comm] at hl
    rw [Real.dist_eq,Real.coe_toNNReal _ (by positivity),
      show (1 - infDist x (closure V) / d) - (1 - infDist y (closure V) / d) =
        (infDist y (closure V) - infDist x (closure V)) / d by ring,
      abs_div,abs_of_pos hd,show 1/d * dist x y = dist x y / d by ring]
    exact div_le_div_of_nonneg_right hl hd.le
  · refine (closure_mono ?_).trans ((closure_thickening_subset_cthickening d (closure V)).trans h)
    intro x hx
    rw [mem_thickening_iff_infDist_lt hn.closure]
    by_contra! hle
    exact hx (max_eq_right (sub_nonpos.mpr ((one_le_div hd).mpr hle)))


theorem RegularOn.classical [BorelSpace X] [LocallyCompactSpace X] (h : D.RegularOn I U v vt)
    (hd : D.IsDirichlet) (hi : IsOpen I) (ho : IsOpen U) : D.ClassicalOn I U v vt := by
  refine ⟨h.2.1,?_⟩
  intro V hv kv hs
  obtain ⟨χ,k,hl,hk,hs',h1⟩ := compact_lipschitz kv ho hs
  obtain ⟨g,hg,he⟩ := h.2.2 χ k hl hk hs'
  have hm : ∀ t ∈ I, D.Matches V (g t) (v t) := by
    intro t ht
    unfold Matches
    filter_upwards [ae_restrict_of_ae (he t ht),ae_restrict_mem hv.measurableSet] with x hx hV
    rw [hx,h1 x hV,one_mul]
  exact ⟨g,hg,hm,fun t ht => h.1.slice_identity hd.locality hi hv kv hs hg hm t ht⟩

end
end LiYau.FormData
