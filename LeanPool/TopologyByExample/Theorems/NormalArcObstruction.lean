/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.UrysohnsLemma
public import LeanPool.TopologyByExample.Theorems.ArcConnectedness

/-!
# Normal connected locally arc-connected spaces are arc connected

This file proves that every normal, connected, locally arc-connected space is arc connected,
without assuming any lower separation axiom (`T₀`, `T₁`, `T₂`, or regularity):

* `TopologyByExample.arcConnectedSpace_of_normal_preconnected_locallyArcConnected`:
  every normal, connected, locally arc-connected space is arc connected.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology unitInterval

namespace TopologyByExample

variable {X : Type*} [TopologicalSpace X]

/-- Two points in `X` are arc-related if they are equal or joined by an injective path. -/
private def ArcRel (x y : X) : Prop :=
  x = y ∨ ∃ p : Path x y, Function.Injective p

private theorem arcRel_refl (x : X) : ArcRel x x := Or.inl rfl

/-- If the closures of two points meet in a locally arc-connected space, the points are
arc-related. -/
private theorem arcRel_of_closure_inter_nonempty [LocallyArcConnectedSpace X] {x y : X}
    (hne : (closure ({x} : Set X) ∩ closure ({y} : Set X)).Nonempty) : ArcRel x y := by
  by_cases hxy : x = y
  · exact Or.inl hxy
  · obtain ⟨z, hzx, hzy⟩ := hne
    obtain ⟨V, hV, hzV, -, hArc⟩ :=
      LocallyArcConnectedSpace.exists_open z univ isOpen_univ trivial
    have hxV : x ∈ V := by
      obtain ⟨w, hwV, hwx⟩ := mem_closure_iff.mp hzx V hV hzV
      rwa [mem_singleton_iff.mp hwx] at hwV
    have hyV : y ∈ V := by
      obtain ⟨w, hwV, hwy⟩ := mem_closure_iff.mp hzy V hV hzV
      rwa [mem_singleton_iff.mp hwy] at hwV
    obtain ⟨p, hp⟩ := hArc.exists_injective_path ⟨x, hxV⟩ ⟨y, hyV⟩
      (fun h ↦ hxy (congrArg Subtype.val h))
    exact Or.inr ⟨p.map continuous_subtype_val, Subtype.val_injective.comp hp⟩

/-- In a normal space, the set of parameter pairs `(t, s)` whose point closures meet along two
continuous paths is closed in `I × I`. -/
private theorem isClosed_closureInter_pairs [NormalSpace X]
    {x w w' : X} (α : Path x w) (β : Path w w') :
    IsClosed {q : I × I | (closure ({α q.1} : Set X) ∩ closure ({β q.2} : Set X)).Nonempty} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  rintro ⟨t, s⟩ hts
  have hdis : Disjoint (closure ({α t} : Set X)) (closure ({β s} : Set X)) := by
    rw [Set.disjoint_iff_inter_eq_empty]
    exact Set.not_nonempty_iff_eq_empty.mp hts
  obtain ⟨f, hf0, hf1, -⟩ :=
    exists_continuous_zero_one_of_isClosed isClosed_closure isClosed_closure hdis
  let U : Set X := f ⁻¹' Iio (1 / 3 : ℝ)
  let W : Set X := f ⁻¹' Ioi (2 / 3 : ℝ)
  have hU : IsOpen U := isOpen_Iio.preimage f.continuous
  have hW : IsOpen W := isOpen_Ioi.preimage f.continuous
  refine ⟨(α ⁻¹' U) ×ˢ (β ⁻¹' W), ?_, (hU.preimage α.continuous).prod (hW.preimage β.continuous),
    ?_, ?_⟩
  · rintro ⟨t', s'⟩ ⟨ht', hs'⟩ ⟨z, hz1, hz2⟩
    have hcl1 : closure ({α t'} : Set X) ⊆ f ⁻¹' Iic (1 / 3 : ℝ) :=
      closure_minimal (singleton_subset_iff.mpr (le_of_lt ht')) (isClosed_Iic.preimage f.continuous)
    have hcl2 : closure ({β s'} : Set X) ⊆ f ⁻¹' Ici (2 / 3 : ℝ) :=
      closure_minimal (singleton_subset_iff.mpr (le_of_lt hs')) (isClosed_Ici.preimage f.continuous)
    have h1 : f z ≤ 1 / 3 := hcl1 hz1
    have h2 : 2 / 3 ≤ f z := hcl2 hz2
    linarith
  · change f (α t) < 1 / 3
    rw [hf0 (subset_closure rfl)]
    norm_num
  · change 2 / 3 < f (β s)
    rw [hf1 (subset_closure rfl)]
    norm_num

/-- Splicing two injective paths in a normal space when the start point of the first avoids the
closures along the second and the end point of the second avoids the closures along the first. -/
private theorem exists_injective_path_splice [NormalSpace X]
    {x w w' : X} (α : Path x w) (hα : Function.Injective α)
    (β : Path w w') (hβ : Function.Injective β)
    (hstart : ∀ s : I, ¬(closure ({x} : Set X) ∩ closure ({β s} : Set X)).Nonempty)
    (hend : ∀ t : I, ¬(closure ({α t} : Set X) ∩ closure ({w'} : Set X)).Nonempty) :
    ∃ γ : Path x w', Function.Injective γ := by
  classical
  let F : Set (I × I) := {q | (closure ({α q.1} : Set X) ∩ closure ({β q.2} : Set X)).Nonempty}
  have hF_closed : IsClosed F := isClosed_closureInter_pairs α β
  have hF_compact : IsCompact F := hF_closed.isCompact
  have h10 : ((1 : I), (0 : I)) ∈ F := ⟨w, subset_closure (by simp), subset_closure (by simp)⟩
  let S₁ : Set I := Prod.fst '' F
  have hS₁_ne : S₁.Nonempty := ⟨1, ((1 : I), (0 : I)), h10, rfl⟩
  have hS₁_compact : IsCompact S₁ := hF_compact.image continuous_fst
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ := hS₁_compact.exists_isMinOn hS₁_ne continuousOn_id
  have ht₀_pos : (0 : ℝ) < t₀.val := by
    by_contra hle
    have ht₀_zero : t₀ = 0 := Subtype.ext (le_antisymm (not_lt.mp hle) t₀.property.1)
    obtain ⟨⟨t', s'⟩, hts'F, ht'eq⟩ := ht₀_mem
    have : t' = 0 := ht'eq.trans ht₀_zero
    subst this
    exact hstart s' (by simpa [F] using hts'F)
  let S₂ : Set I := {s : I | (t₀, s) ∈ F}
  have hS₂_ne : S₂.Nonempty := by
    obtain ⟨⟨t', s'⟩, hts'F, ht'eq⟩ := ht₀_mem
    dsimp at ht'eq
    subst ht'eq
    exact ⟨s', hts'F⟩
  have hS₂_closed : IsClosed S₂ :=
    hF_closed.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨s₀, hs₀_mem, hs₀_max⟩ := hS₂_closed.isCompact.exists_isMaxOn hS₂_ne continuousOn_id
  have hs₀_lt : s₀.val < 1 := by
    by_contra hge
    have hs₀_one : s₀ = 1 := Subtype.ext (le_antisymm s₀.property.2 (not_lt.mp hge))
    exact hend t₀ (by simpa [F, S₂, hs₀_one] using hs₀_mem)
  obtain ⟨z, hzα, hzβ⟩ := hs₀_mem
  have h_left_mem : ∀ u : I, u.val < 1 / 2 → 2 * u.val * t₀.val ∈ Icc (0 : ℝ) 1 := by
    intro u hu
    constructor
    · nlinarith [u.property.1, t₀.property.1]
    · nlinarith [u.property.2, t₀.property.2]
  have h_right_mem :
      ∀ u : I, 1 / 2 < u.val → s₀.val + (2 * u.val - 1) * (1 - s₀.val) ∈ Icc (0 : ℝ) 1 := by
    intro u hu
    constructor
    · nlinarith [s₀.property.1, s₀.property.2]
    · nlinarith [u.property.2, s₀.property.2]
  let g : I → X := fun u ↦
    if h1 : u.val < 1 / 2 then α ⟨2 * u.val * t₀.val, h_left_mem u h1⟩
    else if h2 : 1 / 2 < u.val then β ⟨s₀.val + (2 * u.val - 1) * (1 - s₀.val), h_right_mem u h2⟩
    else z
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro u
    by_cases h1 : u.val < 1 / 2
    · have hopen : IsOpen {v : I | v.val < 1 / 2} := isOpen_Iio.preimage continuous_subtype_val
      have hcont_left : Continuous (fun v : I ↦
          α (Set.projIcc (0 : ℝ) 1 zero_le_one (2 * v.val * t₀.val))) :=
        α.continuous.comp (continuous_projIcc.comp
          ((continuous_const.mul continuous_subtype_val).mul continuous_const))
      refine hcont_left.continuousAt.congr ?_
      filter_upwards [hopen.mem_nhds h1] with v hv
      simp only [g, dite_eq_left hv]
      congr 1
      exact Set.projIcc_of_mem zero_le_one (h_left_mem v hv)
    · by_cases h2 : 1 / 2 < u.val
      · have hopen : IsOpen {v : I | 1 / 2 < v.val} := isOpen_Ioi.preimage continuous_subtype_val
        have hcont_right : Continuous (fun v : I ↦
            β (Set.projIcc (0 : ℝ) 1 zero_le_one (s₀.val + (2 * v.val - 1) * (1 - s₀.val)))) :=
          β.continuous.comp (continuous_projIcc.comp
            (continuous_const.add (((continuous_const.mul continuous_subtype_val).sub
              continuous_const).mul continuous_const)))
        refine hcont_right.continuousAt.congr ?_
        filter_upwards [hopen.mem_nhds h2] with v hv
        have hnot1 : ¬v.val < 1 / 2 := not_lt.mpr hv.le
        simp only [g, dite_eq_right hnot1, dite_eq_left hv]
        congr 1
        exact Set.projIcc_of_mem zero_le_one (h_right_mem v hv)
      · have hu_eq : u.val = 1 / 2 := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
        have hgu : g u = z := by
          dsimp only [g]
          rw [dite_eq_right h1, dite_eq_right h2]
        rw [ContinuousAt, hgu, nhds_basis_opens z |>.tendsto_right_iff]
        intro W ⟨hzW, hWo⟩
        have hαt₀ : α t₀ ∈ W := by
          obtain ⟨w₁, hw₁W, hw₁⟩ := mem_closure_iff.mp hzα W hWo hzW
          rwa [mem_singleton_iff.mp hw₁] at hw₁W
        have hβs₀ : β s₀ ∈ W := by
          obtain ⟨w₁, hw₁W, hw₁⟩ := mem_closure_iff.mp hzβ W hWo hzW
          rwa [mem_singleton_iff.mp hw₁] at hw₁W
        obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp (hWo.preimage α.continuous) t₀ hαt₀
        obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.isOpen_iff.mp (hWo.preimage β.continuous) s₀ hβs₀
        let ε : ℝ := min (δ₁ / 2) (δ₂ / 2)
        have hε : 0 < ε := lt_min (half_pos hδ₁) (half_pos hδ₂)
        filter_upwards [Metric.ball_mem_nhds u hε] with v hv
        have hdist : |v.val - 1 / 2| < ε := by
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, hu_eq] at hv
          exact hv
        by_cases hv1 : v.val < 1 / 2
        · simp only [g, dite_eq_left hv1]
          apply hball₁
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
          have h1' : |2 * v.val * t₀.val - t₀.val| = 2 * |v.val - 1 / 2| * t₀.val := by
            have : 2 * v.val * t₀.val - t₀.val = 2 * (v.val - 1 / 2) * t₀.val := by ring
            rw [this, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_pos ht₀_pos]
          rw [h1']
          have hlt : |v.val - 1 / 2| < δ₁ / 2 := lt_of_lt_of_le hdist (min_le_left _ _)
          nlinarith [t₀.property.2, abs_nonneg (v.val - 1 / 2)]
        · by_cases hv2 : 1 / 2 < v.val
          · simp only [g, dite_eq_right hv1, dite_eq_left hv2]
            apply hball₂
            rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
            have h2' : |s₀.val + (2 * v.val - 1) * (1 - s₀.val) - s₀.val| =
                2 * |v.val - 1 / 2| * (1 - s₀.val) := by
              have : s₀.val + (2 * v.val - 1) * (1 - s₀.val) - s₀.val =
                  2 * (v.val - 1 / 2) * (1 - s₀.val) := by ring
              rw [this, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                abs_of_pos (sub_pos.mpr hs₀_lt)]
            rw [h2']
            have hlt : |v.val - 1 / 2| < δ₂ / 2 := lt_of_lt_of_le hdist (min_le_right _ _)
            nlinarith [s₀.property.1, abs_nonneg (v.val - 1 / 2)]
          · simp only [g, dite_eq_right hv1, dite_eq_right hv2]
            exact hzW
  have hg_inj : Function.Injective g := by
    intro u₁ u₂ heq
    by_cases h1 : u₁.val < 1 / 2 <;> by_cases h2 : u₂.val < 1 / 2
    · simp only [g, dite_eq_left h1, dite_eq_left h2] at heq
      have harg := congrArg Subtype.val (hα heq)
      exact Subtype.ext (by nlinarith [ht₀_pos])
    · by_cases h2' : 1 / 2 < u₂.val
      · simp only [g, dite_eq_left h1, dite_eq_right h2, dite_eq_left h2'] at heq
        let t₁ : I := ⟨2 * u₁.val * t₀.val, h_left_mem u₁ h1⟩
        let s₂ : I := ⟨s₀.val + (2 * u₂.val - 1) * (1 - s₀.val), h_right_mem u₂ h2'⟩
        have hmem : (t₁, s₂) ∈ F :=
          ⟨α t₁, subset_closure rfl, subset_closure (mem_singleton_iff.mpr heq)⟩
        have hmin := ht₀_min ⟨(t₁, s₂), hmem, rfl⟩
        have hlt : t₁.val < t₀.val := by nlinarith [ht₀_pos]
        exact absurd (lt_of_lt_of_le hlt hmin) (lt_irrefl _)
      · simp only [g, dite_eq_left h1, dite_eq_right h2, dite_eq_right h2'] at heq
        let t₁ : I := ⟨2 * u₁.val * t₀.val, h_left_mem u₁ h1⟩
        have hmem : (t₁, s₀) ∈ F :=
          ⟨z, subset_closure (mem_singleton_iff.mpr heq.symm), hzβ⟩
        have hmin := ht₀_min ⟨(t₁, s₀), hmem, rfl⟩
        have hlt : t₁.val < t₀.val := by nlinarith [ht₀_pos]
        exact absurd (lt_of_lt_of_le hlt hmin) (lt_irrefl _)
    · by_cases h1' : 1 / 2 < u₁.val
      · simp only [g, dite_eq_right h1, dite_eq_left h1', dite_eq_left h2] at heq
        let t₂ : I := ⟨2 * u₂.val * t₀.val, h_left_mem u₂ h2⟩
        let s₁ : I := ⟨s₀.val + (2 * u₁.val - 1) * (1 - s₀.val), h_right_mem u₁ h1'⟩
        have hmem : (t₂, s₁) ∈ F :=
          ⟨α t₂, subset_closure rfl, subset_closure (mem_singleton_iff.mpr heq.symm)⟩
        have hmin := ht₀_min ⟨(t₂, s₁), hmem, rfl⟩
        have hlt : t₂.val < t₀.val := by nlinarith [ht₀_pos]
        exact absurd (lt_of_lt_of_le hlt hmin) (lt_irrefl _)
      · simp only [g, dite_eq_right h1, dite_eq_right h1', dite_eq_left h2] at heq
        let t₂ : I := ⟨2 * u₂.val * t₀.val, h_left_mem u₂ h2⟩
        have hmem : (t₂, s₀) ∈ F :=
          ⟨z, subset_closure (mem_singleton_iff.mpr heq), hzβ⟩
        have hmin := ht₀_min ⟨(t₂, s₀), hmem, rfl⟩
        have hlt : t₂.val < t₀.val := by nlinarith [ht₀_pos]
        exact absurd (lt_of_lt_of_le hlt hmin) (lt_irrefl _)
    · by_cases h1' : 1 / 2 < u₁.val <;> by_cases h2' : 1 / 2 < u₂.val
      · simp only [g, dite_eq_right h1, dite_eq_left h1', dite_eq_right h2, dite_eq_left h2'] at heq
        have harg := congrArg Subtype.val (hβ heq)
        exact Subtype.ext (by nlinarith [hs₀_lt])
      · simp only [g, dite_eq_right h1, dite_eq_left h1', dite_eq_right h2,
          dite_eq_right h2'] at heq
        let s₁ : I := ⟨s₀.val + (2 * u₁.val - 1) * (1 - s₀.val), h_right_mem u₁ h1'⟩
        have hmem : s₁ ∈ S₂ := ⟨z, hzα, subset_closure (mem_singleton_iff.mpr heq.symm)⟩
        have hmax := hs₀_max hmem
        have hgt : s₀.val < s₁.val := by nlinarith [hs₀_lt]
        exact absurd (lt_of_lt_of_le hgt hmax) (lt_irrefl _)
      · simp only [g, dite_eq_right h1, dite_eq_right h1', dite_eq_right h2,
          dite_eq_left h2'] at heq
        let s₂ : I := ⟨s₀.val + (2 * u₂.val - 1) * (1 - s₀.val), h_right_mem u₂ h2'⟩
        have hmem : s₂ ∈ S₂ := ⟨z, hzα, subset_closure (mem_singleton_iff.mpr heq)⟩
        have hmax := hs₀_max hmem
        have hgt : s₀.val < s₂.val := by nlinarith [hs₀_lt]
        exact absurd (lt_of_lt_of_le hgt hmax) (lt_irrefl _)
      · have hu₁ : u₁.val = 1 / 2 := le_antisymm (not_lt.mp h1') (not_lt.mp h1)
        have hu₂ : u₂.val = 1 / 2 := le_antisymm (not_lt.mp h2') (not_lt.mp h2)
        exact Subtype.ext (hu₁.trans hu₂.symm)
  refine ⟨⟨⟨g, hg_cont⟩, ?_, ?_⟩, hg_inj⟩
  · have h0 : (0 : I).val < 1 / 2 := by norm_num
    simp only [g, dite_eq_left h0]
    convert α.source using 2
    exact Subtype.ext (by simp)
  · have h1n : ¬(1 : I).val < 1 / 2 := by norm_num
    have h1p : 1 / 2 < (1 : I).val := by norm_num
    simp only [g, dite_eq_right h1n, dite_eq_left h1p]
    convert β.target using 2
    exact Subtype.ext (by simp; ring)

/-- In a normal locally arc-connected space, `ArcRel` is transitive. -/
private theorem arcRel_trans [NormalSpace X] [LocallyArcConnectedSpace X] {x w w' : X}
    (hxw : ArcRel x w) (hww' : ArcRel w w') : ArcRel x w' := by
  by_cases hxw' : x = w'
  · exact Or.inl hxw'
  rcases hxw with rfl | ⟨α, hα⟩
  · exact hww'
  rcases hww' with rfl | ⟨β, hβ⟩
  · exact Or.inr ⟨α, hα⟩
  by_cases hcl : (closure ({x} : Set X) ∩ closure ({w'} : Set X)).Nonempty
  · exact arcRel_of_closure_inter_nonempty hcl
  have hdis : Disjoint (closure ({x} : Set X)) (closure ({w'} : Set X)) := by
    rw [Set.disjoint_iff_inter_eq_empty]
    exact Set.not_nonempty_iff_eq_empty.mp hcl
  obtain ⟨f, hf0, hf1, -⟩ :=
    exists_continuous_zero_one_of_isClosed isClosed_closure isClosed_closure hdis
  let S₀ : Set I := {s : I | (closure ({x} : Set X) ∩ closure ({β s} : Set X)).Nonempty}
  have hS₀_closed : IsClosed S₀ := by
    have hpre := (isClosed_closureInter_pairs α β).preimage
      (continuous_const (y := (0 : I)) |>.prodMk continuous_id)
    have heq : (fun s : I ↦ ((0 : I), s)) ⁻¹'
        {q : I × I | (closure ({α q.1} : Set X) ∩ closure ({β q.2} : Set X)).Nonempty} = S₀ := by
      ext s
      simp [S₀]
    exact heq ▸ hpre
  by_cases hS₀_ne : S₀.Nonempty
  · obtain ⟨s₀, hs₀_mem, hs₀_max⟩ := hS₀_closed.isCompact.exists_isMaxOn hS₀_ne continuousOn_id
    have hs₀_lt : s₀.val < 1 := by
      by_contra hge
      have hs₀_one : s₀ = 1 := Subtype.ext (le_antisymm s₀.property.2 (not_lt.mp hge))
      exact hcl (by simpa [S₀, hs₀_one] using hs₀_mem)
    obtain ⟨z₀, hz₀x, hz₀β⟩ := hs₀_mem
    have hUx_open : IsOpen (f ⁻¹' Iio (1 / 3 : ℝ)) := isOpen_Iio.preimage f.continuous
    have hz₀_in : z₀ ∈ f ⁻¹' Iio (1 / 3 : ℝ) := by
      change f z₀ < 1 / 3
      rw [hf0 hz₀x]
      norm_num
    obtain ⟨V₀, hV₀o, hz₀V₀, hV₀sub, hV₀arc⟩ :=
      LocallyArcConnectedSpace.exists_open z₀ (f ⁻¹' Iio (1 / 3 : ℝ)) hUx_open hz₀_in
    have hxV₀ : x ∈ V₀ := by
      obtain ⟨u, huV₀, hux⟩ := mem_closure_iff.mp hz₀x V₀ hV₀o hz₀V₀
      rwa [mem_singleton_iff.mp hux] at huV₀
    have hβs₀V₀ : β s₀ ∈ V₀ := by
      obtain ⟨u, huV₀, huβ⟩ := mem_closure_iff.mp hz₀β V₀ hV₀o hz₀V₀
      rwa [mem_singleton_iff.mp huβ] at huV₀
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hV₀o.preimage β.continuous) s₀ hβs₀V₀
    let s₂_val : ℝ := min ((s₀.val + 1) / 2) (s₀.val + δ / 2)
    have hs₂_gt : s₀.val < s₂_val := lt_min (by linarith) (by linarith)
    have hs₂_lt : s₂_val < 1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    let s₂ : I := ⟨s₂_val, ⟨le_trans s₀.property.1 hs₂_gt.le, hs₂_lt.le⟩⟩
    have hβs₂V₀ : β s₂ ∈ V₀ := by
      apply hball
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have hle : s₂_val - s₀.val ≤ δ / 2 := by
        have := min_le_right ((s₀.val + 1) / 2) (s₀.val + δ / 2)
        linarith
      rw [abs_of_pos (sub_pos.mpr hs₂_gt)]
      linarith
    have hx_ne_βs₂ : x ≠ β s₂ := by
      intro heq
      have hmem : s₂ ∈ S₀ :=
        ⟨x, subset_closure rfl, subset_closure (mem_singleton_iff.mpr heq)⟩
      exact absurd (lt_of_lt_of_le hs₂_gt (hs₀_max hmem)) (lt_irrefl _)
    obtain ⟨η_sub, hη_inj⟩ := hV₀arc.exists_injective_path ⟨x, hxV₀⟩ ⟨β s₂, hβs₂V₀⟩
      (fun h ↦ hx_ne_βs₂ (congrArg Subtype.val h))
    let η : Path x (β s₂) := η_sub.map continuous_subtype_val
    have hη : Function.Injective η := Subtype.val_injective.comp hη_inj
    have hβ_tail_mem : ∀ u : I, s₂.val + u.val * (1 - s₂.val) ∈ Icc (0 : ℝ) 1 := fun u ↦
      ⟨by nlinarith [s₂.property.1, u.property.1, hs₂_lt],
       by nlinarith [u.property.2, hs₂_lt]⟩
    let β_tail : Path (β s₂) w' :=
      { toFun := fun u ↦ β ⟨s₂.val + u.val * (1 - s₂.val), hβ_tail_mem u⟩
        continuous_toFun := β.continuous.comp
          ((continuous_const.add (continuous_subtype_val.mul continuous_const)).subtype_mk _)
        source' := by convert rfl using 2; exact Subtype.ext (by simp)
        target' := by convert β.target using 2; exact Subtype.ext (by simp) }
    have hβ_tail : Function.Injective β_tail := fun u₁ u₂ heq ↦ by
      have harg := congrArg Subtype.val (hβ heq)
      exact Subtype.ext (by nlinarith [hs₂_lt])
    have hstart : ∀ u : I, ¬(closure ({x} : Set X) ∩ closure ({β_tail u} : Set X)).Nonempty := by
      intro u hne
      let s' : I := ⟨s₂.val + u.val * (1 - s₂.val), hβ_tail_mem u⟩
      have hmem : s' ∈ S₀ := hne
      have hgt : s₀.val < s'.val := by nlinarith [hs₂_gt, u.property.1, hs₂_lt]
      exact absurd (lt_of_lt_of_le hgt (hs₀_max hmem)) (lt_irrefl _)
    have hend : ∀ t : I, ¬(closure ({η t} : Set X) ∩ closure ({w'} : Set X)).Nonempty := by
      intro t ⟨z, hz1, hz2⟩
      have hη_in : η t ∈ f ⁻¹' Iio (1 / 3 : ℝ) := hV₀sub (η_sub t).property
      have hcl1 : closure ({η t} : Set X) ⊆ f ⁻¹' Iic (1 / 3 : ℝ) :=
        closure_minimal (singleton_subset_iff.mpr (le_of_lt hη_in))
          (isClosed_Iic.preimage f.continuous)
      have h1 : f z ≤ 1 / 3 := hcl1 hz1
      have h2 : f z = 1 := hf1 hz2
      linarith
    exact Or.inr (exists_injective_path_splice η hη β_tail hβ_tail hstart hend)
  · have hstart₀ : ∀ s : I, ¬(closure ({x} : Set X) ∩ closure ({β s} : Set X)).Nonempty :=
      fun s hs ↦ hS₀_ne ⟨s, hs⟩
    let T₁ : Set I := {t : I | (closure ({α t} : Set X) ∩ closure ({w'} : Set X)).Nonempty}
    have hT₁_closed : IsClosed T₁ := by
      have hpre := (isClosed_closureInter_pairs α β).preimage
        (continuous_id.prodMk (continuous_const (y := (1 : I))))
      have heq : (fun t : I ↦ (t, (1 : I))) ⁻¹'
          {q : I × I | (closure ({α q.1} : Set X) ∩ closure ({β q.2} : Set X)).Nonempty} = T₁ := by
        ext t
        simp [T₁]
      exact heq ▸ hpre
    by_cases hT₁_ne : T₁.Nonempty
    · obtain ⟨t₁, ht₁_mem, ht₁_min⟩ := hT₁_closed.isCompact.exists_isMinOn hT₁_ne continuousOn_id
      have ht₁_pos : (0 : ℝ) < t₁.val := by
        by_contra hle
        have ht₁_zero : t₁ = 0 := Subtype.ext (le_antisymm (not_lt.mp hle) t₁.property.1)
        exact hcl (by simpa [T₁, ht₁_zero] using ht₁_mem)
      obtain ⟨z₁, hz₁α, hz₁w'⟩ := ht₁_mem
      have hUw'_open : IsOpen (f ⁻¹' Ioi (2 / 3 : ℝ)) := isOpen_Ioi.preimage f.continuous
      have hz₁_in : z₁ ∈ f ⁻¹' Ioi (2 / 3 : ℝ) := by
        change 2 / 3 < f z₁
        rw [hf1 hz₁w']
        norm_num
      obtain ⟨V₁, hV₁o, hz₁V₁, hV₁sub, hV₁arc⟩ :=
        LocallyArcConnectedSpace.exists_open z₁ (f ⁻¹' Ioi (2 / 3 : ℝ)) hUw'_open hz₁_in
      have hw'V₁ : w' ∈ V₁ := by
        obtain ⟨u, huV₁, huw'⟩ := mem_closure_iff.mp hz₁w' V₁ hV₁o hz₁V₁
        rwa [mem_singleton_iff.mp huw'] at huV₁
      have hαt₁V₁ : α t₁ ∈ V₁ := by
        obtain ⟨u, huV₁, huα⟩ := mem_closure_iff.mp hz₁α V₁ hV₁o hz₁V₁
        rwa [mem_singleton_iff.mp huα] at huV₁
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hV₁o.preimage α.continuous) t₁ hαt₁V₁
      let t₂_val : ℝ := max (t₁.val / 2) (t₁.val - δ / 2)
      have ht₂_pos : 0 < t₂_val := lt_of_lt_of_le (half_pos ht₁_pos) (le_max_left _ _)
      have ht₂_lt : t₂_val < t₁.val := max_lt (by linarith) (by linarith)
      let t₂ : I := ⟨t₂_val, ⟨ht₂_pos.le, le_trans ht₂_lt.le t₁.property.2⟩⟩
      have hαt₂V₁ : α t₂ ∈ V₁ := by
        apply hball
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        have hle : t₁.val - t₂_val ≤ δ / 2 := by
          have := le_max_right (t₁.val / 2) (t₁.val - δ / 2)
          linarith
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr ht₂_lt)]
        linarith
      have hαt₂_ne_w' : α t₂ ≠ w' := by
        intro heq
        have hmem : t₂ ∈ T₁ :=
          ⟨w', subset_closure (mem_singleton_iff.mpr heq.symm), subset_closure rfl⟩
        exact absurd (lt_of_lt_of_le ht₂_lt (ht₁_min hmem)) (lt_irrefl _)
      obtain ⟨β₁_sub, hβ₁_inj⟩ := hV₁arc.exists_injective_path ⟨α t₂, hαt₂V₁⟩ ⟨w', hw'V₁⟩
        (fun h ↦ hαt₂_ne_w' (congrArg Subtype.val h))
      let β₁ : Path (α t₂) w' := β₁_sub.map continuous_subtype_val
      have hβ₁ : Function.Injective β₁ := Subtype.val_injective.comp hβ₁_inj
      have hα_init_mem : ∀ u : I, u.val * t₂.val ∈ Icc (0 : ℝ) 1 := fun u ↦
        ⟨by nlinarith [u.property.1, ht₂_pos],
         by nlinarith [u.property.2, t₂.property.2]⟩
      let α_init : Path x (α t₂) :=
        { toFun := fun u ↦ α ⟨u.val * t₂.val, hα_init_mem u⟩
          continuous_toFun := α.continuous.comp
            ((continuous_subtype_val.mul continuous_const).subtype_mk _)
          source' := by convert α.source using 2; exact Subtype.ext (by simp)
          target' := by convert rfl using 2; exact Subtype.ext (by simp) }
      have hα_init : Function.Injective α_init := fun u₁ u₂ heq ↦ by
        have harg := congrArg Subtype.val (hα heq)
        exact Subtype.ext (by nlinarith [ht₂_pos])
      have hstart : ∀ s : I, ¬(closure ({x} : Set X) ∩ closure ({β₁ s} : Set X)).Nonempty := by
        intro s ⟨z, hz1, hz2⟩
        have hβ₁_in : β₁ s ∈ f ⁻¹' Ioi (2 / 3 : ℝ) := hV₁sub (β₁_sub s).property
        have hcl2 : closure ({β₁ s} : Set X) ⊆ f ⁻¹' Ici (2 / 3 : ℝ) :=
          closure_minimal (singleton_subset_iff.mpr (le_of_lt hβ₁_in))
            (isClosed_Ici.preimage f.continuous)
        have h1 : f z = 0 := hf0 hz1
        have h2 : 2 / 3 ≤ f z := hcl2 hz2
        linarith
      have hend : ∀ u : I, ¬(closure ({α_init u} : Set X) ∩ closure ({w'} : Set X)).Nonempty := by
        intro u hne
        let t' : I := ⟨u.val * t₂.val, hα_init_mem u⟩
        have hmem : t' ∈ T₁ := hne
        have hlt : t'.val < t₁.val := by nlinarith [u.property.2, ht₂_lt, ht₂_pos]
        exact absurd (lt_of_lt_of_le hlt (ht₁_min hmem)) (lt_irrefl _)
      exact Or.inr (exists_injective_path_splice α_init hα_init β₁ hβ₁ hstart hend)
    · have hend₀ : ∀ t : I, ¬(closure ({α t} : Set X) ∩ closure ({w'} : Set X)).Nonempty :=
        fun t ht ↦ hT₁_ne ⟨t, ht⟩
      exact Or.inr (exists_injective_path_splice α hα β hβ hstart₀ hend₀)

/-- Every normal, connected, locally arc-connected space is arc connected. -/
theorem arcConnectedSpace_of_normal_preconnected_locallyArcConnected
    [NormalSpace X] [PreconnectedSpace X] [LocallyArcConnectedSpace X] :
    ArcConnectedSpace X := by
  refine ⟨fun x y hxy ↦ ?_⟩
  let C : Set X := {z : X | ArcRel x z}
  have hC_open : IsOpen C := by
    rw [isOpen_iff_forall_mem_open]
    intro z hz
    obtain ⟨V, hV, hzV, -, hArc⟩ :=
      LocallyArcConnectedSpace.exists_open z univ isOpen_univ trivial
    refine ⟨V, fun w hw ↦ ?_, hV, hzV⟩
    by_cases hzw : z = w
    · exact hzw ▸ hz
    · obtain ⟨p, hp⟩ := hArc.exists_injective_path ⟨z, hzV⟩ ⟨w, hw⟩
        (fun h ↦ hzw (congrArg Subtype.val h))
      exact arcRel_trans hz (Or.inr ⟨p.map continuous_subtype_val, Subtype.val_injective.comp hp⟩)
  have hCc_open : IsOpen Cᶜ := by
    rw [isOpen_iff_forall_mem_open]
    intro z hz
    obtain ⟨V, hV, hzV, -, hArc⟩ :=
      LocallyArcConnectedSpace.exists_open z univ isOpen_univ trivial
    refine ⟨V, fun w hw hxw ↦ hz ?_, hV, hzV⟩
    by_cases hzw : z = w
    · exact hzw ▸ hxw
    · obtain ⟨p, hp⟩ := hArc.exists_injective_path ⟨w, hw⟩ ⟨z, hzV⟩
        (fun h ↦ hzw (congrArg Subtype.val h).symm)
      exact arcRel_trans hxw (Or.inr ⟨p.map continuous_subtype_val, Subtype.val_injective.comp hp⟩)
  have hC_clopen : IsClopen C := ⟨isOpen_compl_iff.mp hCc_open, hC_open⟩
  have hC_univ : C = univ := hC_clopen.eq_univ ⟨x, arcRel_refl x⟩
  have hyC : y ∈ C := hC_univ.symm ▸ mem_univ y
  exact hyC.resolve_left hxy

end TopologyByExample
