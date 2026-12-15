/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.HomeomorphContinuousMap
public import LeanPool.TopologyByExample.Spaces.OmegaOne
public import LeanPool.TopologyByExample.Theorems.CWComplexExclusions
public import LeanPool.TopologyByExample.Theorems.HomeomorphismGroupProperties
public import LeanPool.TopologyByExample.Theorems.PolishSpacesExamples

/-!
# CW-stars: countable and uncountable wedges of unit intervals

For any index type `ι`, `CWStar ι` is the CW-wedge `⋁_{i : ι} [0, 1]` of copies of the unit
interval joined at `0`, with the weak (inductive-limit) topology induced by the spoke inclusions
`spoke i : I → CWStar ι`.

We instantiate two landmark spaces for the connected CW-complexes study:
* `CountableStar := CWStar ℕ`: connected, contractible, 1-dimensional, separable,
  non-locally-compact CW-complex with the fixed-point property, finitely many orbits, and a
  compact-open topological homeomorphism group.
* `UncountableStar := CWStar OmegaOne`: the same profile except non-separable (`¬SeparableSpace`).

This file was written by Gemini (Google's AI model) working under the direction of David R. MacIver,
who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace Function Metric
open scoped unitInterval

namespace TopologyByExample

/-- The CW-star with spokes indexed by `ι`: `center` is the central wedge point and
`pt i r` (`r ∈ (0, 1]`) is the point at distance `r` along spoke `i`. -/
inductive CWStar (ι : Type*) : Type _
  | center : CWStar ι
  | pt (i : ι) (r : Ioc (0 : ℝ) 1) : CWStar ι

/-- The countable CW-star `⋁_{n : ℕ} [0, 1]`. -/
abbrev CountableStar : Type := CWStar ℕ

/-- The uncountable CW-star `⋁_{α : ω₁} [0, 1]`. -/
abbrev UncountableStar : Type := CWStar OmegaOne

namespace CWStar

variable {ι : Type*}

/-- The point at parameter `t ∈ [0, 1]` along spoke `i`. -/
def spoke (i : ι) (t : I) : CWStar ι :=
  if h : t.val = 0 then center
  else pt i ⟨t.val, lt_of_le_of_ne t.property.1 (Ne.symm h), t.property.2⟩

lemma spoke_zero (i : ι) : spoke i 0 = center := by
  simp [spoke]

lemma spoke_of_pos (i : ι) {t : I} (ht : 0 < t.val) :
    spoke i t = pt i ⟨t.val, ht, t.property.2⟩ := by
  simp [spoke, ht.ne']

lemma spoke_injective (i : ι) : Injective (spoke i) := by
  intro t₁ t₂ h
  by_cases h1 : t₁.val = 0 <;> by_cases h2 : t₂.val = 0
  · exact Subtype.ext (h1.trans h2.symm)
  · simp [spoke, h1, h2] at h
  · simp [spoke, h1, h2] at h
  · simp only [spoke, h1, h2, ↓reduceDIte, pt.injEq, Subtype.mk.injEq] at h
    exact Subtype.ext h.2

/-- The tip `(i, 1)` of spoke `i`. -/
def tip (i : ι) : CWStar ι := spoke i 1

lemma tip_eq (i : ι) : tip i = pt i ⟨1, zero_lt_one, le_rfl⟩ := by
  simp [tip, spoke]

/-- The CW (weak) topology on `CWStar ι` coinduced by all spoke inclusions `spoke i`. -/
instance instTopologicalSpace : TopologicalSpace (CWStar ι) :=
  ⨆ i : ι, TopologicalSpace.coinduced (spoke i) inferInstance

lemma isOpen_iff (U : Set (CWStar ι)) :
    IsOpen U ↔ ∀ i : ι, IsOpen (spoke i ⁻¹' U) := by
  simp [isOpen_iSup_iff, isOpen_coinduced]

lemma isClosed_iff (F : Set (CWStar ι)) :
    IsClosed F ↔ ∀ i : ι, IsClosed (spoke i ⁻¹' F) := by
  simp only [← isOpen_compl_iff, isOpen_iff, preimage_compl]

lemma continuous_spoke (i : ι) : Continuous (spoke i) := by
  rw [continuous_def]
  intro U hU
  exact (isOpen_iff U).mp hU i

lemma continuous_iff {Z : Type*} [TopologicalSpace Z] (f : CWStar ι → Z) :
    Continuous f ↔ ∀ i : ι, Continuous (f ∘ spoke i) := by
  constructor
  · intro hf i; exact hf.comp (continuous_spoke i)
  · intro hf
    rw [continuous_def]
    intro U hU
    rw [isOpen_iff]
    intro i
    exact (hf i).isOpen_preimage U hU

/-- Retraction of `CWStar ι` onto spoke `i₀`, collapsing all other spokes to `0`. -/
def retract (i₀ : ι) : CWStar ι → I
  | center => 0
  | pt i r =>
    letI := Classical.decEq ι
    if i = i₀ then ⟨r.val, r.property.1.le, r.property.2⟩ else 0

lemma retract_spoke_self (i₀ : ι) (t : I) : retract i₀ (spoke i₀ t) = t := by
  classical
  by_cases ht : t.val = 0
  · simp only [spoke, ht, ↓reduceDIte, retract]; exact Subtype.ext ht.symm
  · simp [spoke, ht, retract]

lemma retract_spoke_ne {i₀ i : ι} (h : i ≠ i₀) (t : I) : retract i₀ (spoke i t) = 0 := by
  classical
  by_cases ht : t.val = 0
  · simp [spoke, ht, retract]
  · simp [spoke, ht, retract, h]

lemma continuous_retract (i₀ : ι) : Continuous (retract i₀) := by
  classical
  rw [continuous_iff]
  intro i
  by_cases hi : i = i₀
  · subst hi
    have : retract i ∘ spoke i = id := funext (retract_spoke_self i)
    rw [this]; exact continuous_id
  · have : retract i₀ ∘ spoke i = fun _ ↦ 0 := funext (retract_spoke_ne hi)
    rw [this]; exact continuous_const

/-- `CWStar ι` is Hausdorff: separated by `retract i`. -/
instance : T2Space (CWStar ι) := by
  classical
  refine T2Space.of_injective_continuous (f := fun x : CWStar ι ↦ fun i : ι ↦ retract i x) ?_
    (continuous_pi continuous_retract)
  intro x y hxy
  cases x with
  | center =>
    cases y with
    | center => rfl
    | pt j s =>
      have h1 := congrArg Subtype.val (congrFun hxy j)
      simp only [retract, ↓reduceIte, Set.Icc.coe_zero] at h1
      exact (s.property.1.ne' h1.symm).elim
  | pt i r =>
    cases y with
    | center =>
      have h1 := congrArg Subtype.val (congrFun hxy i)
      simp only [retract, ↓reduceIte, Set.Icc.coe_zero] at h1
      exact (r.property.1.ne' h1).elim
    | pt j s =>
      by_cases hij : i = j
      · subst hij
        have h1 := congrArg Subtype.val (congrFun hxy i)
        simp only [retract, ↓reduceIte] at h1
        exact congrArg (pt i) (Subtype.ext h1)
      · have h1 := congrArg Subtype.val (congrFun hxy i)
        simp only [retract, ↓reduceIte, Ne.symm hij, Set.Icc.coe_zero] at h1
        exact (r.property.1.ne' h1).elim

/-- The open spoke `{pt i r | r ∈ (0, 1]}` is open in `CWStar ι`. -/
lemma isOpen_openSpoke (i : ι) : IsOpen {x : CWStar ι | ∃ r, x = pt i r} := by
  classical
  rw [isOpen_iff]
  intro j
  by_cases hj : j = i
  · subst hj
    have heq : spoke j ⁻¹' {x : CWStar ι | ∃ r, x = pt j r} = {t : I | 0 < t.val} := by
      ext t
      simp only [mem_preimage, mem_ofPred_eq]
      constructor
      · rintro ⟨r, hr⟩
        by_contra hle
        have h0 : t.val = 0 := le_antisymm (not_lt.mp hle) t.property.1
        simp [spoke, h0] at hr
      · intro ht
        exact ⟨⟨t.val, ht, t.property.2⟩, spoke_of_pos j ht⟩
    rw [heq]
    exact isOpen_Ioi.preimage continuous_subtype_val
  · have heq : spoke j ⁻¹' {x : CWStar ι | ∃ r, x = pt i r} = ∅ := by
      ext t
      simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists]
      intro r hr
      by_cases ht : t.val = 0
      · simp [spoke, ht] at hr
      · simp [spoke, ht, hj] at hr
    rw [heq]; exact isOpen_empty

/-- Star neighbourhood around `center` with per-spoke radii `δ : ι → ℝ`. -/
def starNbhd (δ : ι → ℝ) : Set (CWStar ι) :=
  {x | match x with | center => True | pt i r => r.val < δ i}

lemma isOpen_starNbhd {δ : ι → ℝ} (hδ : ∀ i, 0 < δ i) : IsOpen (starNbhd δ) := by
  rw [isOpen_iff]
  intro i
  have heq : spoke i ⁻¹' starNbhd δ = {t : I | t.val < δ i} := by
    ext t
    simp only [mem_preimage, starNbhd, mem_ofPred_eq]
    by_cases ht : t.val = 0
    · simp [spoke, ht, hδ i]
    · simp [spoke, ht]
  rw [heq]
  exact isOpen_Iio.preimage continuous_subtype_val

lemma exists_starNbhd_subset {U : Set (CWStar ι)} (hUo : IsOpen U) (hc : center ∈ U) :
    ∃ δ : ι → ℝ, (∀ i, 0 < δ i) ∧ starNbhd δ ⊆ U := by
  have h1 : ∀ i : ι, ∃ d : ℝ, 0 < d ∧ ∀ t : I, t.val < d → spoke i t ∈ U := fun i ↦ by
    have hopen : IsOpen (spoke i ⁻¹' U) := (isOpen_iff U).mp hUo i
    have h0 : (0 : I) ∈ spoke i ⁻¹' U := by simpa [spoke_zero] using hc
    obtain ⟨d, hdpos, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
    refine ⟨d, hdpos, fun t ht ↦ hball ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    change |t.val - 0| < d
    rw [sub_zero, abs_of_nonneg t.property.1]
    exact ht
  choose δ hδpos hδsub using h1
  refine ⟨δ, hδpos, fun x hx ↦ ?_⟩
  cases x with
  | center => exact hc
  | pt i r =>
    have hp : r.val < δ i := hx
    have hsp : spoke i ⟨r.val, r.property.1.le, r.property.2⟩ = pt i r :=
      spoke_of_pos i r.property.1
    rw [← hsp]
    exact hδsub i _ hp

/-! ### Contractibility, H-space, and Fixed-Point Property -/

/-- Radial scaling of `CWStar ι` by `s ∈ [0, 1]`. -/
def scale (s : I) : CWStar ι → CWStar ι
  | center => center
  | pt i r => spoke i ⟨s.val * r.val,
      mul_nonneg s.property.1 r.property.1.le,
      (mul_le_of_le_one_left r.property.1.le s.property.2).trans r.property.2⟩

lemma scale_spoke (s : I) (i : ι) (t : I) :
    scale s (spoke i t) = spoke i ⟨s.val * t.val,
      mul_nonneg s.property.1 t.property.1,
      (mul_le_of_le_one_left t.property.1 s.property.2).trans t.property.2⟩ := by
  by_cases ht : t.val = 0
  · simp [spoke, ht, scale]
  · simp [spoke, ht, scale]

lemma continuous_scale : Continuous (fun p : I × CWStar ι ↦ scale p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s₀, x₀⟩
  rw [ContinuousAt, tendsto_def]
  intro U hU
  obtain ⟨W, hWU, hWo, hmem⟩ := mem_nhds_iff.mp hU
  cases x₀ with
  | center =>
    have hc : center ∈ W := hmem
    obtain ⟨δ, hδpos, hsub⟩ := exists_starNbhd_subset hWo hc
    refine Filter.mem_of_superset
      (prod_mem_nhds Filter.univ_mem ((isOpen_starNbhd hδpos).mem_nhds trivial)) ?_
    rintro ⟨s, x⟩ ⟨_, hx⟩
    apply hWU; apply hsub
    cases x with
    | center => trivial
    | pt i r =>
      have hp : r.val < δ i := hx
      by_cases hs : s.val = 0
      · simp [scale, spoke, hs, starNbhd]
      · have hpos : 0 < s.val * r.val :=
          mul_pos (lt_of_le_of_ne s.property.1 (Ne.symm hs)) r.property.1
        simp only [scale, spoke, hpos.ne', ↓reduceDIte, starNbhd]
        exact lt_of_le_of_lt (mul_le_of_le_one_left r.property.1.le s.property.2) hp
  | pt i r =>
    have hcont_i : Continuous (fun q : I × I ↦ scale q.1 (spoke i q.2)) := by
      have hfun : (fun q : I × I ↦ scale q.1 (spoke i q.2)) =
          fun q ↦ spoke i ⟨q.1.val * q.2.val,
            mul_nonneg q.1.property.1 q.2.property.1,
            (mul_le_of_le_one_left q.2.property.1 q.1.property.2).trans q.2.property.2⟩ := by
        funext q; exact scale_spoke q.1 i q.2
      rw [hfun]
      exact (continuous_spoke i).comp
        (((continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
    let rI : I := ⟨r.val, r.property.1.le, r.property.2⟩
    have hopen : IsOpen ((fun q : I × I ↦ scale q.1 (spoke i q.2)) ⁻¹' W) :=
      hWo.preimage hcont_i
    have hmem' : (s₀, rI) ∈ (fun q : I × I ↦ scale q.1 (spoke i q.2)) ⁻¹' W := by
      have hsp : spoke i rI = pt i r := spoke_of_pos i r.property.1
      change scale s₀ (spoke i rI) ∈ W
      rw [hsp]; exact hmem
    rw [isOpen_prod_iff] at hopen
    obtain ⟨A, B, hAo, hBo, hs₀A, hrB, hAB⟩ := hopen s₀ rI hmem'
    let V : Set (CWStar ι) :=
      {x : CWStar ι | ∃ t, x = pt i t} ∩ (retract i ⁻¹' B)
    have hVo : IsOpen V := (isOpen_openSpoke i).inter (hBo.preimage (continuous_retract i))
    have hx₀V : pt i r ∈ V := by
      refine ⟨⟨r, rfl⟩, ?_⟩
      change retract i (pt i r) ∈ B
      have hret : retract i (pt i r) = rI := by classical simp [retract, rI]
      rw [hret]; exact hrB
    refine Filter.mem_of_superset (prod_mem_nhds (hAo.mem_nhds hs₀A) (hVo.mem_nhds hx₀V)) ?_
    rintro ⟨s, x⟩ ⟨hs, ⟨t, rfl⟩, htB⟩
    have ht_eq : retract i (pt i t) = ⟨t.val, t.property.1.le, t.property.2⟩ := by
      classical simp [retract]
    change retract i (pt i t) ∈ B at htB
    rw [ht_eq] at htB
    have hsp : spoke i ⟨t.val, t.property.1.le, t.property.2⟩ = pt i t :=
      spoke_of_pos i t.property.1
    apply hWU
    have := hAB (Set.mk_mem_prod hs htB)
    change scale s (spoke i ⟨t.val, t.property.1.le, t.property.2⟩) ∈ W at this
    rwa [hsp] at this

/-- `CWStar ι` is contractible (by radial contraction to `center`). -/
theorem contractibleSpace : ContractibleSpace (CWStar ι) :=
  ⟨⟨{
    toFun := ContinuousMap.const (CWStar ι) ()
    invFun := ContinuousMap.const Unit center
    left_inv := ⟨{
      toContinuousMap := ⟨fun p ↦ scale p.1 p.2, continuous_scale⟩
      map_zero_left := fun x ↦ by cases x <;> simp [scale, spoke]
      map_one_left := fun x ↦ by
        cases x with
        | center => rfl
        | pt i r => simp [scale, spoke, r.property.1.ne']
    }⟩
    right_inv := ⟨ContinuousMap.Homotopy.refl _⟩
  }⟩⟩

/-- `CWStar ι` admits an H-space structure (strong contraction fixing `center`). -/
theorem admitsHSpaceStructure : AdmitsHSpaceStructure (CWStar ι) :=
  CWComplexes.admitsHSpaceStructure_of_strongContractible center {
    toContinuousMap := ⟨fun p ↦ scale p.1 p.2, continuous_scale⟩
    map_zero_left := fun x ↦ by cases x <;> simp [scale, spoke]
    map_one_left := fun x ↦ by
      cases x with
      | center => rfl
      | pt i r => simp [scale, spoke, r.property.1.ne']
    prop' := fun _ x hx ↦ by rw [mem_singleton_iff] at hx; subst hx; rfl
  }

/-- Every `CWStar ι` has the fixed-point property! -/
theorem fixedPointProperty : FixedPointProperty (CWStar ι) := by
  refine ⟨fun f hf ↦ ?_⟩
  cases hfc : f center with
  | center => exact ⟨center, hfc⟩
  | pt i₀ r₀ =>
    let g : I → I := fun t ↦ retract i₀ (f (spoke i₀ t))
    have hg : Continuous g := (continuous_retract i₀).comp (hf.comp (continuous_spoke i₀))
    have h0 : (0 : ℝ) ≤ (g 0 : ℝ) - (0 : ℝ) := by simp [(g 0).property.1]
    have h1 : (g 1 : ℝ) - (1 : ℝ) ≤ 0 := by linarith [(g 1).property.2]
    have hcont : Continuous (fun t : I ↦ (g t : ℝ) - (t : ℝ)) :=
      (continuous_subtype_val.comp hg).sub continuous_subtype_val
    have hmem : (0 : ℝ) ∈ Icc ((g 1 : ℝ) - (1 : ℝ)) ((g 0 : ℝ) - (0 : ℝ)) := ⟨h1, h0⟩
    obtain ⟨t₀, _, ht₀⟩ := intermediate_value_Icc' (zero_le_one' I) hcont.continuousOn hmem
    have hfix_g : g t₀ = t₀ := Subtype.ext (sub_eq_zero.mp ht₀)
    refine ⟨spoke i₀ t₀, ?_⟩
    cases hfx : f (spoke i₀ t₀) with
    | center =>
      have ht0 : t₀ = 0 := by rw [← hfix_g]; simp [g, hfx, retract]
      subst ht0
      rw [spoke_zero, hfc] at hfx
      cases hfx
    | pt j s =>
      by_cases hji : j = i₀
      · subst hji
        have hs_eq : (⟨s.val, s.property.1.le, s.property.2⟩ : I) = t₀ := by
          rw [← hfix_g]; classical simp [g, hfx, retract]
        rw [← hs_eq, spoke_of_pos j s.property.1]
      · have ht0 : t₀ = 0 := by
          rw [← hfix_g]; classical simp [g, hfx, retract, hji]
        subst ht0
        rw [spoke_zero, hfc] at hfx
        exact (hji (pt.inj hfx.symm).1).elim

/-! ### CW-complex structure -/

private def StarCell (ι : Type*) : ℕ → Type _
  | 0 => Option ι
  | 1 => ι
  | _ + 2 => PEmpty

private def starMap0 : Option ι → PartialEquiv (Fin 0 → ℝ) (CWStar ι)
  | none =>
    { toFun := fun _ ↦ center
      invFun := fun _ ↦ Fin.elim0
      source := Metric.ball 0 1
      target := {center}
      map_source' := fun _ _ ↦ rfl
      map_target' := fun _ _ ↦ by
        rw [Subsingleton.elim (Fin.elim0 : Fin 0 → ℝ) 0]
        exact Metric.mem_ball_self zero_lt_one
      left_inv' := fun v _ ↦ by ext i; exact i.elim0
      right_inv' := fun x hx ↦ hx.symm }
  | some i =>
    { toFun := fun _ ↦ tip i
      invFun := fun _ ↦ Fin.elim0
      source := Metric.ball 0 1
      target := {tip i}
      map_source' := fun _ _ ↦ rfl
      map_target' := fun _ _ ↦ by
        rw [Subsingleton.elim (Fin.elim0 : Fin 0 → ℝ) 0]
        exact Metric.mem_ball_self zero_lt_one
      left_inv' := fun v _ ↦ by ext i; exact i.elim0
      right_inv' := fun x hx ↦ hx.symm }

private def starTo1 (i : ι) (v : Fin 1 → ℝ) : CWStar ι :=
  spoke i (Set.projIcc (0 : ℝ) 1 zero_le_one ((v 0 + 1) / 2))

private def starInv1 (i : ι) (x : CWStar ι) : Fin 1 → ℝ :=
  fun _ ↦ 2 * (retract i x : ℝ) - 1

private def starMap1 (i : ι) : PartialEquiv (Fin 1 → ℝ) (CWStar ι) where
  toFun := starTo1 i
  invFun := starInv1 i
  source := Metric.ball 0 1
  target := {x | ∃ r : Ioc (0 : ℝ) 1, r.val < 1 ∧ x = pt i r}
  map_source' := fun v hv ↦ by
    have hv0 : |v 0| < 1 := by
      have := Metric.mem_ball.mp hv
      rw [dist_zero_right] at this
      exact lt_of_le_of_lt (norm_le_pi_norm v 0) this
    rcases abs_lt.mp hv0 with ⟨h1, h2⟩
    have hmem : (v 0 + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hpos : 0 < (v 0 + 1) / 2 := by linarith
    have hlt1 : (v 0 + 1) / 2 < 1 := by linarith
    refine ⟨⟨(v 0 + 1) / 2, hpos, hlt1.le⟩, hlt1, ?_⟩
    simp only [starTo1, Set.projIcc_of_mem zero_le_one hmem]
    exact spoke_of_pos i (t := ⟨(v 0 + 1) / 2, hmem⟩) hpos
  map_target' := fun x ⟨r, hr1, hxr⟩ ↦ by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one]
    intro j
    have hret : (retract i x : ℝ) = r.val := by rw [hxr]; simp [retract]
    change |2 * (retract i x : ℝ) - 1| < 1
    rw [hret]
    exact abs_lt.mpr ⟨by linarith [r.property.1], by linarith⟩
  left_inv' := fun v hv ↦ by
    ext j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    have hv0 : |v 0| < 1 := by
      have := Metric.mem_ball.mp hv
      rw [dist_zero_right] at this
      exact lt_of_le_of_lt (norm_le_pi_norm v 0) this
    rcases abs_lt.mp hv0 with ⟨h1, h2⟩
    have hmem : (v 0 + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    change 2 * (retract i (starTo1 i v) : ℝ) - 1 = v 0
    simp only [starTo1, retract_spoke_self, Set.projIcc_of_mem zero_le_one hmem]
    ring
  right_inv' := fun x ⟨r, _, hxr⟩ ↦ by
    have hret : (retract i x : ℝ) = r.val := by rw [hxr]; simp [retract]
    have heq : (starInv1 i x 0 + 1) / 2 = r.val := by
      change (2 * (retract i x : ℝ) - 1 + 1) / 2 = r.val
      rw [hret]; ring
    have hmem : r.val ∈ Icc (0 : ℝ) 1 := ⟨r.property.1.le, r.property.2⟩
    change starTo1 i (starInv1 i x) = x
    rw [starTo1, heq, Set.projIcc_of_mem zero_le_one hmem, hxr]
    exact spoke_of_pos i (t := ⟨r.val, hmem⟩) r.property.1

private def starMapCell : (n : ℕ) → StarCell ι n → PartialEquiv (Fin n → ℝ) (CWStar ι)
  | 0 => starMap0
  | 1 => starMap1
  | _ + 2 => fun c ↦ c.elim

private lemma starClosed1 (i : ι) : starMap1 i '' Metric.closedBall 0 1 = range (spoke i) := by
  ext x
  constructor
  · rintro ⟨v, _, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨t, rfl⟩
    refine ⟨fun _ ↦ 2 * t.val - 1, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro _
      exact abs_le.mpr ⟨by linarith [t.property.1], by linarith [t.property.2]⟩
    · change starTo1 i (fun _ ↦ 2 * t.val - 1) = spoke i t
      have heq : ((2 * t.val - 1) + 1) / 2 = t.val := by ring
      have hmem : t.val ∈ Icc (0 : ℝ) 1 := t.property
      simp only [starTo1, heq, Set.projIcc_of_mem zero_le_one hmem]

/-- `CWStar ι` is a CW-complex with 0-cells `{center}` and `{tip i}`, and 1-cells the open spokes
`spoke i '' (0, 1)`. -/
theorem cwComplexSpace : CWComplexSpace (CWStar ι) := by
  classical
  refine ⟨inferInstance, ⟨Topology.CWComplex.mk
    (cell := StarCell ι)
    (map := starMapCell)
    (source_eq := fun n c ↦ by cases n with
      | zero => cases c <;> rfl
      | succ n => cases n with | zero => rfl | succ n => exact c.elim)
    (continuousOn := fun n c ↦ by cases n with
      | zero => cases c <;> exact continuousOn_const
      | succ n => cases n with
        | zero =>
          exact ((continuous_spoke c).comp (continuous_projIcc.comp
            (((continuous_apply 0).add continuous_const).div_const 2))).continuousOn
        | succ n => exact c.elim)
    (continuousOn_symm := fun n c ↦ by cases n with
      | zero => cases c <;> exact continuousOn_const
      | succ n => cases n with
        | zero =>
          exact (continuous_pi fun _ ↦ (continuous_const.mul
            (continuous_subtype_val.comp (continuous_retract c))).sub continuous_const).continuousOn
        | succ n => exact c.elim)
    (pairwiseDisjoint' := by
      rintro ⟨n₁, c₁⟩ _ ⟨n₂, c₂⟩ _ hne
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      rintro x ⟨v₁, hv₁, rfl⟩ ⟨v₂, hv₂, hx₂⟩
      cases n₁ with
      | zero =>
        cases n₂ with
        | zero =>
          cases c₁ with
          | none =>
            cases c₂ with
            | none => exact hne rfl
            | some j =>
              have hEq : tip j = center := hx₂
              rw [tip_eq] at hEq; cases hEq
          | some i =>
            cases c₂ with
            | none =>
              have hEq : center = tip i := hx₂
              rw [tip_eq] at hEq; cases hEq
            | some j =>
              have hEq : tip j = tip i := hx₂
              rw [tip_eq, tip_eq] at hEq
              exact hne (by rw [(pt.inj hEq).1])
        | succ n₂ =>
          cases n₂ with
          | zero =>
            obtain ⟨r, hr1, hr⟩ := (starMap1 c₂).map_source hv₂
            have hEq : starMap1 c₂ v₂ = starMap0 c₁ v₁ := hx₂
            rw [hr] at hEq
            cases c₁ with
            | none => cases hEq
            | some i =>
              change pt c₂ r = tip i at hEq
              rw [tip_eq] at hEq
              have hval : r.val = 1 := congrArg Subtype.val (pt.inj hEq).2
              linarith
          | succ _ => exact c₂.elim
      | succ n₁ =>
        cases n₁ with
        | zero =>
          obtain ⟨r₁, hr₁1, hr₁⟩ := (starMap1 c₁).map_source hv₁
          cases n₂ with
          | zero =>
            have hEq : starMap0 c₂ v₂ = starMap1 c₁ v₁ := hx₂
            rw [hr₁] at hEq
            cases c₂ with
            | none => cases hEq
            | some j =>
              change tip j = pt c₁ r₁ at hEq
              rw [tip_eq] at hEq
              have hval : 1 = r₁.val := congrArg Subtype.val (pt.inj hEq).2
              linarith
          | succ n₂ =>
            cases n₂ with
            | zero =>
              obtain ⟨r₂, _, hr₂⟩ := (starMap1 c₂).map_source hv₂
              have hEq : starMap1 c₂ v₂ = starMap1 c₁ v₁ := hx₂
              rw [hr₁, hr₂] at hEq
              exact hne (by rw [(pt.inj hEq).1])
            | succ _ => exact c₂.elim
        | succ _ => exact c₁.elim)
    (mapsTo' := fun n c ↦ by
      cases n with
      | zero =>
        refine ⟨fun _ ↦ ∅, fun v hv ↦ ?_⟩
        have hv0 : v = 0 := Subsingleton.elim v 0
        subst hv0
        simp [Pi.norm_def] at hv
      | succ n =>
        cases n with
        | zero =>
          let J : (m : ℕ) → Finset (StarCell ι m)
            | 0 => {none, some c}
            | _ + 1 => ∅
          refine ⟨J, fun v hv ↦ ?_⟩
          have hnorm : ‖v‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv
          have hv0 : |v 0| = 1 := by
            have hle1 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 0
            have hle2 : ‖v‖ ≤ |v 0| := (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j ↦ by
              have hj : j = 0 := Fin.ext (by omega)
              rw [hj]; simp [Real.norm_eq_abs]
            linarith [le_antisymm hle2 hle1]
          rcases abs_eq zero_le_one |>.mp hv0 with hpos | hneg
          · refine Set.mem_iUnion₂.mpr ⟨0, zero_lt_one,
              Set.mem_iUnion₂.mpr ⟨some c,
                Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩⟩
            refine ⟨Fin.elim0, ?_, ?_⟩
            · rw [Subsingleton.elim (Fin.elim0 : Fin 0 → ℝ) 0]
              exact Metric.mem_closedBall_self zero_le_one
            · change tip c = starTo1 c v
              have h1 : (v 0 + 1) / 2 = 1 := by linarith
              simp [starTo1, h1, tip]
          · refine Set.mem_iUnion₂.mpr ⟨0, zero_lt_one,
              Set.mem_iUnion₂.mpr ⟨none, Finset.mem_insert_self _ _, ?_⟩⟩
            refine ⟨Fin.elim0, ?_, ?_⟩
            · rw [Subsingleton.elim (Fin.elim0 : Fin 0 → ℝ) 0]
              exact Metric.mem_closedBall_self zero_le_one
            · change center = starTo1 c v
              have h0 : (v 0 + 1) / 2 = 0 := by linarith
              simp [starTo1, h0, spoke_zero]
        | succ _ => exact c.elim)
    (closed' := fun A _ hA ↦ by
      rw [isClosed_iff]
      intro i
      have h1 : IsClosed (A ∩ range (spoke i)) := by
        rw [← starClosed1 i]; exact hA 1 i
      have heq : spoke i ⁻¹' A = spoke i ⁻¹' (A ∩ range (spoke i)) := by ext t; simp
      rw [heq]
      exact h1.preimage (continuous_spoke i))
    (union' := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      cases x with
      | center =>
        refine ⟨0, none, Fin.elim0, ?_, rfl⟩
        rw [Subsingleton.elim (Fin.elim0 : Fin 0 → ℝ) 0]
        exact Metric.mem_closedBall_self zero_le_one
      | pt i r =>
        refine ⟨1, i, fun _ ↦ 2 * r.val - 1, ?_, ?_⟩
        · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
          intro _
          exact abs_le.mpr ⟨by linarith [r.property.1], by linarith [r.property.2]⟩
        · change starTo1 i (fun _ ↦ 2 * r.val - 1) = pt i r
          have heq : ((2 * r.val - 1) + 1) / 2 = r.val := by ring
          have hmem : r.val ∈ Icc (0 : ℝ) 1 := ⟨r.property.1.le, r.property.2⟩
          simp only [starTo1, heq, Set.projIcc_of_mem zero_le_one hmem]
          exact spoke_of_pos i (t := ⟨r.val, hmem⟩) r.property.1)⟩⟩

/-! ### Covering dimension ≤ 1 -/

/-- Helper for `coveringDimLe_one`: refine a finite open cover on a single spoke `i` away from
`center`, keeping non-`j₀` sets above `4/5 * δ' i`. -/
private lemma spoke_dim_refinement {m : ℕ} (U : Fin m → Set (CWStar ι))
    (hUo : ∀ j, IsOpen (U j)) (hcov : (⋃ j, U j) = univ) (j₀ : Fin m)
    {δ δ' : ι → ℝ} (hδsub : starNbhd δ ⊆ U j₀)
    (hδ'pos : ∀ i, 0 < δ' i) (hδ'lt : ∀ i, δ' i < δ i) (hδ'le : ∀ i, δ' i ≤ 1 / 2)
    (i : ι) :
    ∃ V : Fin m → Set (Ioc (0 : ℝ) 1),
      (∀ j, IsOpen (V j)) ∧
      (∀ j, (fun r : Ioc (0 : ℝ) 1 ↦ pt i r) '' V j ⊆ U j) ∧
      (∀ r : Ioc (0 : ℝ) 1, (4 / 5 : ℝ) * δ' i ≤ r.val → ∃ j, r ∈ V j) ∧
      (∀ r : Ioc (0 : ℝ) 1, {j : Fin m | r ∈ V j}.ncard ≤ 2) ∧
      (∀ j (r : Ioc (0 : ℝ) 1), j ≠ j₀ → r ∈ V j → (4 / 5 : ℝ) * δ' i < r.val) ∧
      (∀ j (r : Ioc (0 : ℝ) 1), r ∈ V j → (3 / 4 : ℝ) * δ' i < r.val) := by
  classical
  let a : ℝ := (3 / 4 : ℝ) * δ' i
  let b : ℝ := (4 / 5 : ℝ) * δ' i
  have ha0 : 0 < a := by dsimp only [a]; linarith [hδ'pos i]
  have hab : a < b := by dsimp only [a, b]; linarith [hδ'pos i]
  have hb1 : b < 1 := by dsimp only [b]; linarith [hδ'le i]
  have ha1 : a < 1 := lt_trans hab hb1
  let emb : I → Ioc (0 : ℝ) 1 := fun t ↦
    ⟨a + (1 - a) * t.val, by nlinarith [t.property.1], by nlinarith [t.property.2]⟩
  have hemb : Continuous emb :=
    (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _
  let f : I → CWStar ι := fun t ↦ pt i (emb t)
  have hf : Continuous f := by
    have hfun : f = fun t ↦ spoke i ⟨(emb t).val, (emb t).property.1.le, (emb t).property.2⟩ := by
      funext t
      exact (spoke_of_pos i (t := ⟨(emb t).val, (emb t).property.1.le, (emb t).property.2⟩)
        (emb t).property.1).symm
    rw [hfun]
    exact (continuous_spoke i).comp ((continuous_subtype_val.comp hemb).subtype_mk _)
  let U' (j : Fin m) : Set I :=
    if j = j₀ then f ⁻¹' U j else (f ⁻¹' U j) ∩ {t : I | b < (emb t).val}
  have hU'o : ∀ j, IsOpen (U' j) := fun j ↦ by
    dsimp only [U']
    split_ifs
    · exact (hUo j).preimage hf
    · exact ((hUo j).preimage hf).inter (isOpen_Ioi.preimage (continuous_subtype_val.comp hemb))
  have hU'cov : (⋃ j, U' j) = univ := eq_univ_of_forall fun t ↦ by
    by_cases htb : (emb t).val ≤ b
    · refine mem_iUnion.mpr ⟨j₀, ?_⟩
      simp only [U', ↓reduceIte, mem_preimage]
      apply hδsub
      change (emb t).val < δ i
      dsimp only [b] at htb
      linarith [hδ'lt i, hδ'pos i]
    · obtain ⟨j, hj⟩ := mem_iUnion.mp (hcov.symm ▸ mem_univ (f t))
      refine mem_iUnion.mpr ⟨j, ?_⟩
      dsimp only [U']
      split_ifs
      · exact hj
      · exact ⟨hj, not_le.mp htb⟩
  obtain ⟨W, hWo, hWsub, hWcov, hWord⟩ :=
    PolishSpaces.unitInterval_dimAtMostOne.out m U' hU'o hU'cov
  let invI : Ioc (0 : ℝ) 1 → I := fun r ↦ Set.projIcc 0 1 zero_le_one ((r.val - a) / (1 - a))
  have hinvI : Continuous invI :=
    continuous_projIcc.comp ((continuous_subtype_val.sub continuous_const).div_const _)
  have hemb_inv : ∀ r : Ioc (0 : ℝ) 1, a ≤ r.val → emb (invI r) = r := fun r hr ↦ by
    apply Subtype.ext
    have hmem : (r.val - a) / (1 - a) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).mpr (by linarith [r.property.2])⟩
    change a + (1 - a) * (Set.projIcc 0 1 zero_le_one ((r.val - a) / (1 - a)) : ℝ) = r.val
    rw [Set.projIcc_of_mem zero_le_one hmem]
    have hne : 1 - a ≠ 0 := by linarith
    field_simp; ring
  let V (j : Fin m) : Set (Ioc (0 : ℝ) 1) := {r | a < r.val} ∩ (invI ⁻¹' W j)
  refine ⟨V, fun j ↦ (isOpen_Ioi.preimage continuous_subtype_val).inter ((hWo j).preimage hinvI),
    ?_, ?_, ?_, ?_, fun j r hr ↦ hr.1⟩
  · rintro j _ ⟨r, ⟨hrgt, hrW⟩, rfl⟩
    have hf_eq : f (invI r) = pt i r := by simp [f, hemb_inv r hrgt.le]
    have hmem := hWsub j hrW
    dsimp only [U'] at hmem
    split_ifs at hmem
    · simpa [hf_eq] using hmem
    · simpa [hf_eq] using hmem.1
  · intro r hr
    have hrgt : a < r.val := lt_of_lt_of_le hab hr
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hWcov.symm ▸ mem_univ (invI r))
    exact ⟨j, hrgt, hj⟩
  · intro r
    refine le_trans (Set.ncard_le_ncard (fun j hj ↦ hj.2) (Set.toFinite _)) (hWord (invI r))
  · intro j r hne ⟨hrgt, hrW⟩
    have hmem := hWsub j hrW
    simp only [U', hne, ↓reduceIte, mem_inter_iff, mem_ofPred_eq] at hmem
    rw [hemb_inv r hrgt.le] at hmem
    exact hmem.2

/-- `CWStar ι` has covering dimension at most 1 (a 1-dimensional CW-complex). -/
theorem coveringDimLe_one : CoveringDimLe (CWStar ι) 1 := by
  classical
  intro m U hUo hcov
  have hc : center ∈ ⋃ j, U j := hcov.symm ▸ mem_univ _
  obtain ⟨j₀, hj₀⟩ := mem_iUnion.mp hc
  obtain ⟨δ, hδpos, hδsub⟩ := exists_starNbhd_subset (hUo j₀) hj₀
  let δ' (i : ι) : ℝ := min (δ i / 2) (1 / 2)
  have hδ'pos : ∀ i, 0 < δ' i := fun i ↦ lt_min (half_pos (hδpos i)) (by norm_num)
  have hδ'lt : ∀ i, δ' i < δ i := fun i ↦ lt_of_le_of_lt (min_le_left _ _) (half_lt_self (hδpos i))
  have hδ'le : ∀ i, δ' i ≤ 1 / 2 := fun i ↦ min_le_right _ _
  choose Vf hVfo hVfsub hVfcov hVford hVfne hVfgt using
    spoke_dim_refinement U hUo hcov j₀ hδsub hδ'pos hδ'lt hδ'le
  let W (j : Fin m) : Set (CWStar ι) :=
    (if j = j₀ then starNbhd (fun i ↦ (4 / 5 : ℝ) * δ' i) else ∅) ∪
      ⋃ i : ι, (fun r : Ioc (0 : ℝ) 1 ↦ pt i r) '' Vf i j
  have hWo : ∀ j, IsOpen (W j) := fun j ↦ by
    refine IsOpen.union ?_ ?_
    · split_ifs
      · exact isOpen_starNbhd fun i ↦ by linarith [hδ'pos i]
      · exact isOpen_empty
    · rw [isOpen_iff]
      intro i
      let g : I → Ioc (0 : ℝ) 1 := fun t ↦
        ⟨max t.val ((3 / 4 : ℝ) * δ' i), lt_of_lt_of_le (by linarith [hδ'pos i]) (le_max_right _ _),
          max_le t.property.2 (by linarith [hδ'le i])⟩
      have hg : Continuous g := (continuous_subtype_val.max continuous_const).subtype_mk _
      have heq : spoke i ⁻¹' (⋃ k : ι, (fun r : Ioc (0 : ℝ) 1 ↦ pt k r) '' Vf k j) =
          {t : I | (3 / 4 : ℝ) * δ' i < t.val} ∩ (g ⁻¹' Vf i j) := by
        ext t
        simp only [mem_preimage, mem_iUnion, mem_image, mem_inter_iff, mem_ofPred_eq]
        constructor
        · rintro ⟨k, r, hr, hsp⟩
          by_cases ht : t.val = 0
          · simp [spoke, ht] at hsp
          · simp only [spoke, ht, ↓reduceDIte, pt.injEq] at hsp
            rcases hsp with ⟨rfl, hr_eq⟩
            have hgt : (3 / 4 : ℝ) * δ' k < t.val := (congrArg Subtype.val hr_eq) ▸ hVfgt k j r hr
            refine ⟨hgt, ?_⟩
            have hg_eq : g t = r :=
              Subtype.ext ((max_eq_left hgt.le).trans (congrArg Subtype.val hr_eq).symm)
            rwa [hg_eq]
        · rintro ⟨hgt, hmem⟩
          have hpos : 0 < t.val := lt_trans (by linarith [hδ'pos i]) hgt
          have hg_eq : g t = ⟨t.val, hpos, t.property.2⟩ := Subtype.ext (max_eq_left hgt.le)
          rw [hg_eq] at hmem
          exact ⟨i, ⟨t.val, hpos, t.property.2⟩, hmem, (spoke_of_pos i hpos).symm⟩
      rw [heq]
      exact (isOpen_Ioi.preimage continuous_subtype_val).inter ((hVfo i j).preimage hg)
  refine ⟨W, hWo, ?_, eq_univ_of_forall fun x ↦ ?_, ?_⟩
  · intro j x hx
    rcases hx with hx1 | hx2
    · by_cases hj : j = j₀
      · subst hj
        simp only [↓reduceIte] at hx1
        apply hδsub
        cases x with
        | center => trivial
        | pt i r =>
          have hp : r.val < (4 / 5 : ℝ) * δ' i := hx1
          change r.val < δ i
          linarith [hδ'lt i, hδ'pos i]
      · simp [hj] at hx1
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx2
      obtain ⟨r, hr, rfl⟩ := hi
      exact hVfsub i j ⟨r, hr, rfl⟩
  · cases x with
    | center => exact mem_iUnion.mpr ⟨j₀, Or.inl (by simp [starNbhd])⟩
    | pt i r =>
      by_cases hlt : r.val < (4 / 5 : ℝ) * δ' i
      · exact mem_iUnion.mpr ⟨j₀, Or.inl (by simp [starNbhd, hlt])⟩
      · obtain ⟨j, hj⟩ := hVfcov i r (not_lt.mp hlt)
        exact mem_iUnion.mpr ⟨j, Or.inr (mem_iUnion.mpr ⟨i, r, hj, rfl⟩)⟩
  · intro x
    cases x with
    | center =>
      have hsub : {j : Fin m | center ∈ W j} ⊆ {j₀} := fun j hj ↦ by
        simp only [mem_ofPred_eq, mem_singleton_iff] at hj ⊢
        by_contra hne
        rcases hj with h1 | h2
        · simp [hne] at h1
        · obtain ⟨i, hi⟩ := mem_iUnion.mp h2
          obtain ⟨r, _, hEq⟩ := hi
          cases hEq
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
    | pt i r =>
      by_cases hle : r.val ≤ (4 / 5 : ℝ) * δ' i
      · have hsub : {j : Fin m | pt i r ∈ W j} ⊆ {j₀} := fun j hj ↦ by
          simp only [mem_ofPred_eq, mem_singleton_iff] at hj ⊢
          by_contra hne
          rcases hj with h1 | h2
          · simp [hne] at h1
          · obtain ⟨k, hk⟩ := mem_iUnion.mp h2
            obtain ⟨s, hs, hEq⟩ := hk
            rcases pt.inj hEq with ⟨rfl, rfl⟩
            exact not_lt_of_ge hle (hVfne k j s hne hs)
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
      · have hsub : {j : Fin m | pt i r ∈ W j} ⊆ {j : Fin m | r ∈ Vf i j} := fun j hj ↦ by
          rcases hj with h1 | h2
          · exfalso
            split_ifs at h1
            · exact hle (le_of_lt h1)
            · exact h1
          · obtain ⟨k, hk⟩ := mem_iUnion.mp h2
            obtain ⟨s, hs, hEq⟩ := hk
            rcases pt.inj hEq with ⟨rfl, rfl⟩
            exact hs
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hVford i r)

/-! ### Nonempty, nontrivial, compact subsets, non-local-compactness, orbits, and Homeo group -/

/-- `CWStar ι` has covering dimension at most 1 (as a `DimAtMostOneSpace` instance). -/
theorem dimAtMostOneSpace : DimAtMostOneSpace (CWStar ι) :=
  ⟨coveringDimLe_one⟩

/-- `CWStar ι` is nonempty. -/
theorem nonempty : Nonempty (CWStar ι) := ⟨center⟩

/-- `CWStar ι` is nontrivial whenever `ι` is nonempty. -/
theorem nontrivial [Nonempty ι] : Nontrivial (CWStar ι) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨⟨center, tip i, fun h ↦ by rw [tip_eq] at h; cases h⟩⟩

/-- `CWStar ι` is not a subsingleton whenever `ι` is nonempty. -/
theorem not_subsingleton [Nonempty ι] : ¬Subsingleton (CWStar ι) :=
  not_subsingleton_iff_nontrivial.mpr nontrivial

/-- Every compact subset of `CWStar ι` meets only finitely many open spokes. -/
theorem isCompact_finite_spokes {K : Set (CWStar ι)} (hK : IsCompact K) :
    {i : ι | ∃ r : Ioc (0 : ℝ) 1, pt i r ∈ K}.Finite := by
  classical
  let S : Set ι := {i : ι | ∃ r : Ioc (0 : ℝ) 1, pt i r ∈ K}
  have hex : ∀ i : S, ∃ r : Ioc (0 : ℝ) 1, pt i.val r ∈ K := fun i ↦ i.property
  choose rf hrf using hex
  let D : Set (CWStar ι) := range fun i : S ↦ pt i.val (rf i)
  have hD_closed : ∀ T : Set (CWStar ι), T ⊆ D → IsClosed T := fun T hT ↦ by
    rw [isClosed_iff]
    intro i
    have hsub : (spoke i ⁻¹' T).Subsingleton := fun t₁ ht₁ t₂ ht₂ ↦ by
      obtain ⟨j₁, hj₁⟩ := hT ht₁
      obtain ⟨j₂, hj₂⟩ := hT ht₂
      have h1 : t₁.val ≠ 0 := fun h ↦ by simp [spoke, h] at hj₁
      have h2 : t₂.val ≠ 0 := fun h ↦ by simp [spoke, h] at hj₂
      simp only [spoke, h1, h2, ↓reduceDIte, pt.injEq] at hj₁ hj₂
      have hji : j₁ = j₂ := Subtype.ext (hj₁.1.trans hj₂.1.symm)
      subst hji
      exact Subtype.ext ((congrArg Subtype.val hj₁.2).symm.trans (congrArg Subtype.val hj₂.2))
    exact hsub.finite.isClosed
  have hD_cmp : IsCompact D := hK.of_isClosed_subset (hD_closed D subset_rfl)
    (range_subset_iff.mpr hrf)
  have hcov : D ⊆ ⋃ i : S, (D \ {pt i.val (rf i)})ᶜ := fun y hy ↦ by
    obtain ⟨i, rfl⟩ := hy
    exact mem_iUnion.mpr ⟨i, fun h ↦ h.2 rfl⟩
  obtain ⟨F, hF⟩ := hD_cmp.elim_finite_subcover (fun i : S ↦ (D \ {pt i.val (rf i)})ᶜ)
    (fun i ↦ (hD_closed _ sdiff_subset).isOpen_compl) hcov
  have hS_eq : (Set.univ : Set S) ⊆ (F : Set S) := fun i _ ↦ by
    have hmem := hF (mem_range_self i)
    simp only [mem_iUnion] at hmem
    obtain ⟨j, hjF, hnot⟩ := hmem
    have heq : pt i.val (rf i) = pt j.val (rf j) := by
      by_contra hne; exact hnot ⟨mem_range_self i, hne⟩
    have hij : i = j := Subtype.ext (pt.inj heq).1
    exact hij ▸ hjF
  have hfinS : (Set.univ : Set S).Finite := F.finite_toSet.subset hS_eq
  have : Finite S := Set.finite_univ_iff.mp hfinS
  exact Set.toFinite S

/-- When `ι` is infinite, `CWStar ι` is not locally compact at `center`. -/
theorem not_locallyCompactSpace [Infinite ι] : ¬LocallyCompactSpace (CWStar ι) := by
  intro hlc
  obtain ⟨K, hKcmp, hKmem⟩ := exists_compact_mem_nhds (center : CWStar ι)
  obtain ⟨U, hUK, hUo, hcU⟩ := _root_.mem_nhds_iff.mp hKmem
  obtain ⟨δ, hδpos, hδsub⟩ := exists_starNbhd_subset hUo hcU
  obtain ⟨i, hi⟩ := (isCompact_finite_spokes hKcmp).exists_notMem
  apply hi
  let r : Ioc (0 : ℝ) 1 :=
    ⟨min (δ i / 2) 1, lt_min (half_pos (hδpos i)) zero_lt_one, min_le_right _ _⟩
  refine ⟨r, hUK (hδsub ?_)⟩
  change r.val < δ i
  exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self (hδpos i))

/-- Permuting spokes induces an autohomeomorphism of `CWStar ι`. -/
def permHomeo (e : ι ≃ ι) : CWStar ι ≃ₜ CWStar ι where
  toFun
    | center => center
    | pt i r => pt (e i) r
  invFun
    | center => center
    | pt i r => pt (e.symm i) r
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp
  continuous_toFun := by
    rw [continuous_iff]
    intro i
    have hfun : (fun t : I ↦ match spoke i t with | center => center | pt j r => pt (e j) r) =
        spoke (e i) := by
      funext t; by_cases ht : t.val = 0 <;> simp [spoke, ht]
    change Continuous (fun t : I ↦ match spoke i t with | center => center | pt j r => pt (e j) r)
    rw [hfun]; exact continuous_spoke (e i)
  continuous_invFun := by
    rw [continuous_iff]
    intro i
    have hfun : (fun t : I ↦ match spoke i t with
        | center => center | pt j r => pt (e.symm j) r) = spoke (e.symm i) := by
      funext t; by_cases ht : t.val = 0 <;> simp [spoke, ht]
    change Continuous (fun t : I ↦ match spoke i t with
        | center => center | pt j r => pt (e.symm j) r)
    rw [hfun]; exact continuous_spoke (e.symm i)

/-- Re-parametrizing every spoke by the same endpoint-fixing homeomorphism of `I`. -/
def radialHomeo (φ : I ≃ₜ I) (h0 : φ 0 = 0) : CWStar ι ≃ₜ CWStar ι where
  toFun
    | center => center
    | pt i r => spoke i (φ ⟨r.val, r.property.1.le, r.property.2⟩)
  invFun
    | center => center
    | pt i r => spoke i (φ.symm ⟨r.val, r.property.1.le, r.property.2⟩)
  left_inv x := by
    cases x with
    | center => rfl
    | pt i r =>
      let rI : I := ⟨r.val, r.property.1.le, r.property.2⟩
      have hpos : 0 < (φ rI).val := by
        have hne : φ rI ≠ 0 := fun h ↦ by
          have : rI = 0 := φ.injective (h.trans h0.symm)
          exact r.property.1.ne' (congrArg Subtype.val this)
        exact lt_of_le_of_ne (φ rI).property.1 (Ne.symm fun h ↦ hne (Subtype.ext h))
      dsimp only
      rw [spoke_of_pos i (t := φ rI) hpos]
      dsimp only
      have hsub : (⟨(φ rI).val, hpos.le, (φ rI).property.2⟩ : I) = φ rI := Subtype.ext rfl
      rw [hsub, φ.symm_apply_apply]
      exact spoke_of_pos i (t := rI) r.property.1
  right_inv x := by
    cases x with
    | center => rfl
    | pt i r =>
      let rI : I := ⟨r.val, r.property.1.le, r.property.2⟩
      have h0' : φ.symm 0 = 0 := φ.symm_apply_eq.mpr h0.symm
      have hpos : 0 < (φ.symm rI).val := by
        have hne : φ.symm rI ≠ 0 := fun h ↦ by
          have : rI = 0 := φ.symm.injective (h.trans h0'.symm)
          exact r.property.1.ne' (congrArg Subtype.val this)
        exact lt_of_le_of_ne (φ.symm rI).property.1 (Ne.symm fun h ↦ hne (Subtype.ext h))
      dsimp only
      rw [spoke_of_pos i (t := φ.symm rI) hpos]
      dsimp only
      have hsub : (⟨(φ.symm rI).val, hpos.le, (φ.symm rI).property.2⟩ : I) = φ.symm rI :=
        Subtype.ext rfl
      rw [hsub, φ.apply_symm_apply]
      exact spoke_of_pos i (t := rI) r.property.1
  continuous_toFun := by
    rw [continuous_iff]
    intro i
    have hfun : (fun t : I ↦ match spoke i t with
        | center => center | pt j r => spoke j (φ ⟨r.val, r.property.1.le, r.property.2⟩)) =
        fun t ↦ spoke i (φ t) := by
      funext t
      by_cases ht : t.val = 0
      · have ht0 : t = 0 := Subtype.ext ht
        subst ht0; simp [spoke, h0]
      · simp [spoke, ht]
    change Continuous (fun t : I ↦ match spoke i t with
        | center => center | pt j r => spoke j (φ ⟨r.val, r.property.1.le, r.property.2⟩))
    rw [hfun]; exact (continuous_spoke i).comp φ.continuous
  continuous_invFun := by
    have h0' : φ.symm 0 = 0 := φ.symm_apply_eq.mpr h0.symm
    rw [continuous_iff]
    intro i
    have hfun : (fun t : I ↦ match spoke i t with
        | center => center | pt j r => spoke j (φ.symm ⟨r.val, r.property.1.le, r.property.2⟩)) =
        fun t ↦ spoke i (φ.symm t) := by
      funext t
      by_cases ht : t.val = 0
      · have ht0 : t = 0 := Subtype.ext ht
        subst ht0; simp [spoke, h0']
      · simp [spoke, ht]
    change Continuous (fun t : I ↦ match spoke i t with
        | center => center | pt j r => spoke j (φ.symm ⟨r.val, r.property.1.le, r.property.2⟩))
    rw [hfun]; exact (continuous_spoke i).comp φ.symm.continuous

private def intervalStretchVal (r t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then 2 * r * t else r + 2 * (1 - r) * (t - 1 / 2)

private def intervalStretchInvVal (r s : ℝ) : ℝ :=
  if s ≤ r then s / (2 * r) else 1 / 2 + (s - r) / (2 * (1 - r))

/-- Piecewise-linear homeomorphism of `I` fixing `0` and `1`, sending `1/2 ↦ r` (`0 < r < 1`). -/
private def intervalStretch (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) : I ≃ₜ I where
  toFun t := ⟨intervalStretchVal r t.val, by
    unfold intervalStretchVal; split_ifs
    · nlinarith [t.property.1]
    · nlinarith [t.property.2], by
    unfold intervalStretchVal; split_ifs
    · nlinarith [t.property.1]
    · nlinarith [t.property.2]⟩
  invFun s := ⟨intervalStretchInvVal r s.val, by
    unfold intervalStretchInvVal; split_ifs
    · exact div_nonneg s.property.1 (by linarith)
    · have : 0 ≤ (s.val - r) / (2 * (1 - r)) := div_nonneg (by linarith) (by linarith)
      linarith, by
    unfold intervalStretchInvVal; split_ifs
    · exact (div_le_one (by linarith)).mpr (by linarith)
    · have : (s.val - r) / (2 * (1 - r)) ≤ 1 / 2 :=
        (div_le_div_iff₀ (by linarith) zero_lt_two).mpr (by linarith [s.property.2])
      linarith⟩
  left_inv t := by
    apply Subtype.ext
    change intervalStretchInvVal r (intervalStretchVal r t.val) = t.val
    unfold intervalStretchVal intervalStretchInvVal
    by_cases ht : t.val ≤ 1 / 2
    · simp only [ht, ↓reduceIte]
      have hle : 2 * r * t.val ≤ r := by nlinarith
      simp only [hle, ↓reduceIte]; field_simp
    · simp only [ht, ↓reduceIte]
      have hgt : ¬(r + 2 * (1 - r) * (t.val - 1 / 2) ≤ r) := by nlinarith
      simp only [hgt, ↓reduceIte]; field_simp; ring
  right_inv s := by
    apply Subtype.ext
    change intervalStretchVal r (intervalStretchInvVal r s.val) = s.val
    unfold intervalStretchVal intervalStretchInvVal
    by_cases hs : s.val ≤ r
    · simp only [hs, ↓reduceIte]
      have hle : s.val / (2 * r) ≤ 1 / 2 :=
        (div_le_div_iff₀ (by linarith) zero_lt_two).mpr (by linarith)
      simp only [hle, ↓reduceIte]; field_simp
    · simp only [hs, ↓reduceIte]
      have hgt : ¬(1 / 2 + (s.val - r) / (2 * (1 - r)) ≤ 1 / 2) := by
        have : 0 < (s.val - r) / (2 * (1 - r)) := div_pos (by linarith) (by linarith)
        linarith
      simp only [hgt, ↓reduceIte]; field_simp; ring
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    unfold intervalStretchVal
    exact Continuous.if_le (by fun_prop) (by fun_prop) continuous_subtype_val continuous_const
      fun t ht ↦ by rw [ht]; ring
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    unfold intervalStretchInvVal
    exact Continuous.if_le (by fun_prop) (by fun_prop) continuous_subtype_val continuous_const
      fun s hs ↦ by have hrne : r ≠ 0 := hr0.ne'; rw [hs]; field_simp; ring

/-- `CWStar ι` has finitely many homeomorphism orbits (at most 3: center, tips, and open spoke
interiors). -/
theorem finitelyManyOrbitsSpace : FinitelyManyOrbitsSpace (CWStar ι) := by
  classical
  by_cases hemp : IsEmpty ι
  · refine finitelyManyOrbitsSpace_iff_exists_finite_set.mpr
      ⟨{center}, Set.finite_singleton center, fun x ↦ ?_⟩
    cases x with
    | center => exact ⟨center, rfl, ⟨Homeomorph.refl _, rfl⟩⟩
    | pt i _ => exact hemp.elim i
  · rw [not_isEmpty_iff] at hemp
    obtain ⟨i₀⟩ := hemp
    let mid : CWStar ι := pt i₀ ⟨1 / 2, by norm_num, by norm_num⟩
    refine finitelyManyOrbitsSpace_iff_exists_finite_set.mpr
      ⟨{center, tip i₀, mid}, by simp, fun x ↦ ?_⟩
    cases x with
    | center => exact ⟨center, by simp, ⟨Homeomorph.refl _, rfl⟩⟩
    | pt i r =>
      by_cases hr1 : r.val = 1
      · refine ⟨tip i₀, by simp, ⟨permHomeo (Equiv.swap i₀ i), ?_⟩⟩
        rw [tip_eq]
        change pt (Equiv.swap i₀ i i₀) ⟨1, zero_lt_one, le_rfl⟩ = pt i r
        have hr_eq : (⟨1, zero_lt_one, le_rfl⟩ : Ioc (0 : ℝ) 1) = r := Subtype.ext hr1.symm
        rw [Equiv.swap_apply_left, hr_eq]
      · have hrlt1 : r.val < 1 := lt_of_le_of_ne r.property.2 hr1
        let φ := intervalStretch r.val r.property.1 hrlt1
        have hφ0 : φ 0 = 0 := Subtype.ext (by simp [φ, intervalStretch, intervalStretchVal])
        let h : CWStar ι ≃ₜ CWStar ι := (radialHomeo φ hφ0).trans (permHomeo (Equiv.swap i₀ i))
        refine ⟨mid, by simp, ⟨h, ?_⟩⟩
        have hφmid : φ ⟨1 / 2, by norm_num, by norm_num⟩ = ⟨r.val, r.property.1.le, r.property.2⟩ :=
          Subtype.ext (by simp [φ, intervalStretch, intervalStretchVal]; ring)
        change permHomeo (Equiv.swap i₀ i) (radialHomeo φ hφ0 mid) = pt i r
        change permHomeo (Equiv.swap i₀ i) (spoke i₀ (φ ⟨1 / 2, by norm_num, by norm_num⟩)) = pt i r
        rw [hφmid, spoke_of_pos i₀ (t := ⟨r.val, r.property.1.le, r.property.2⟩) r.property.1]
        simp [permHomeo]

/-- When `ι` is infinite, `CWStar ι` is not homogeneous. -/
theorem not_homogeneousSpace [Infinite ι] : ¬HomogeneousSpace (CWStar ι) := by
  intro hhom
  have := cwComplexSpace (ι := ι)
  have : FiniteDimensionalSpace (CWStar ι) := ⟨1, coveringDimLe_one⟩
  exact not_locallyCompactSpace
    (CWComplexes.cw_finiteDimensional_homogeneous_locallyCompact (X := CWStar ι))

/-- Every autohomeomorphism of `CWStar ι` (with `Infinite ι`) fixes `center`. -/
private lemma homeo_fixes_center [Infinite ι] (h : CWStar ι ≃ₜ CWStar ι) :
    h center = center := by
  by_contra hne
  cases hx : h center with
  | center => exact hne hx
  | pt i r =>
    have hK_nhds : range (spoke i) ∈ 𝓝 (pt i r) := by
      refine Filter.mem_of_superset ((isOpen_openSpoke i).mem_nhds ⟨r, rfl⟩) ?_
      rintro _ ⟨s, rfl⟩
      exact ⟨⟨s.val, s.property.1.le, s.property.2⟩, spoke_of_pos i s.property.1⟩
    have hK_cmp : IsCompact (range (spoke i)) := isCompact_range (continuous_spoke i)
    have hpre_nhds : h ⁻¹' range (spoke i) ∈ 𝓝 (center : CWStar ι) := by
      have := h.continuous.continuousAt (x := center)
      rw [ContinuousAt, hx] at this
      exact this hK_nhds
    have hpre_cmp : IsCompact (h ⁻¹' range (spoke i)) := by
      have heq : h ⁻¹' range (spoke i) = h.symm '' range (spoke i) := by
        ext x
        constructor
        · intro hx; exact ⟨h x, hx, h.symm_apply_apply x⟩
        · rintro ⟨y, hy, rfl⟩; simpa using hy
      rw [heq]
      exact hK_cmp.image h.symm.continuous
    obtain ⟨U, hUK, hUo, hcU⟩ := _root_.mem_nhds_iff.mp hpre_nhds
    obtain ⟨δ, hδpos, hδsub⟩ := exists_starNbhd_subset hUo hcU
    obtain ⟨j, hj⟩ := (isCompact_finite_spokes hpre_cmp).exists_notMem
    apply hj
    let s : Ioc (0 : ℝ) 1 :=
      ⟨min (δ j / 2) 1, lt_min (half_pos (hδpos j)) zero_lt_one, min_le_right _ _⟩
    refine ⟨s, hUK (hδsub ?_)⟩
    change s.val < δ j
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self (hδpos j))

/-- Helper: every open spoke `{pt i r}` is connected. -/
private lemma isConnected_openSpoke (i : ι) :
    IsConnected {x : CWStar ι | ∃ r, x = pt i r} := by
  have heq : {x : CWStar ι | ∃ r, x = pt i r} =
      (fun t : ℝ ↦ if h : 0 < t ∧ t ≤ 1 then pt i ⟨t, h.1, h.2⟩ else center) '' Ioc 0 1 := by
    ext x
    simp only [mem_ofPred_eq, mem_image, mem_Ioc]
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨r.val, r.property,
        by rw [dite_eq_left (⟨r.property.1, r.property.2⟩ : 0 < r.val ∧ r.val ≤ 1)]⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, by rw [dite_eq_left (⟨ht.1, ht.2⟩ : 0 < t ∧ t ≤ 1)]⟩
  have hcontOn : ContinuousOn
      (fun t : ℝ ↦ if h : 0 < t ∧ t ≤ 1 then pt i ⟨t, h.1, h.2⟩ else center) (Ioc 0 1) := by
    have hcont : Continuous (fun t : ℝ ↦ spoke i (Set.projIcc 0 1 zero_le_one t)) :=
      (continuous_spoke i).comp continuous_projIcc
    refine hcont.continuousOn.congr fun t ht ↦ ?_
    rw [dite_eq_left (⟨ht.1, ht.2⟩ : 0 < t ∧ t ≤ 1)]
    dsimp only
    have hmem : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    rw [Set.projIcc_of_mem zero_le_one hmem]
    exact (spoke_of_pos i (t := ⟨t, hmem⟩) ht.1).symm
  rw [heq]
  have hconn : IsConnected (Ioc (0 : ℝ) 1) := ⟨⟨1, zero_lt_one, le_rfl⟩, isPreconnected_Ioc⟩
  exact hconn.image _ hcontOn

/-- Helper: if a homeomorphism sends `tip i` into open spoke `j`, then it maps `range (spoke i)`
into `range (spoke j)`. -/
private lemma homeo_image_spoke_subset [Infinite ι] (h : CWStar ι ≃ₜ CWStar ι) {i j : ι}
    {r₀ : Ioc (0 : ℝ) 1} (htip : h (tip i) = pt j r₀) :
    h '' range (spoke i) ⊆ range (spoke j) := by
  rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
  by_cases ht : t.val = 0
  · have ht0 : t = 0 := Subtype.ext ht
    subst ht0; rw [spoke_zero, homeo_fixes_center h]; exact ⟨0, spoke_zero j⟩
  · let S : Set (CWStar ι) := {x | ∃ r, x = pt i r}
    have himg : IsConnected (h '' S) := (isConnected_openSpoke i).image h h.continuous.continuousOn
    let Uj : Set (CWStar ι) := {x | ∃ r, x = pt j r}
    let Vj : Set (CWStar ι) := ⋃ k ∈ ({j}ᶜ : Set ι), {x | ∃ r, x = pt k r}
    have hUjo : IsOpen Uj := isOpen_openSpoke j
    have hVjo : IsOpen Vj := isOpen_biUnion fun k _ ↦ isOpen_openSpoke k
    have hcov : h '' S ⊆ Uj ∪ Vj := by
      rintro _ ⟨x, hxS, rfl⟩
      have hne : h x ≠ center := fun hc ↦ by
        have hx0 : x = center := h.injective (hc.trans (homeo_fixes_center h).symm)
        rcases hxS with ⟨r, rfl⟩; cases hx0
      cases hhx : h x with
      | center => exact (hne hhx).elim
      | pt k s =>
        by_cases hkj : k = j
        · subst hkj; exact Or.inl ⟨s, rfl⟩
        · exact Or.inr (mem_biUnion (show k ∈ ({j}ᶜ : Set ι) from hkj) ⟨s, rfl⟩)
    have hdisj : Disjoint Uj Vj := by
      rw [Set.disjoint_left]
      rintro _ ⟨r₁, rfl⟩ hv
      obtain ⟨k, hkj, r₂, hEq⟩ := mem_iUnion₂.mp hv
      exact hkj (pt.inj hEq.symm).1
    have hmeetU : (h '' S ∩ Uj).Nonempty :=
      ⟨h (tip i), ⟨tip i, ⟨⟨1, zero_lt_one, le_rfl⟩, tip_eq i⟩, rfl⟩, ⟨r₀, htip⟩⟩
    have hsubU : h '' S ⊆ Uj := by
      by_contra hnot
      obtain ⟨y, hyS, hyU⟩ := Set.not_subset.mp hnot
      have hyV : y ∈ Vj := (hcov hyS).resolve_left hyU
      obtain ⟨z, _, hzU, hzV⟩ := himg.isPreconnected Uj Vj hUjo hVjo hcov hmeetU ⟨y, hyS, hyV⟩
      exact Set.disjoint_left.mp hdisj hzU hzV
    have htpos : 0 < t.val := lt_of_le_of_ne t.property.1 (Ne.symm ht)
    have hmemS : spoke i t ∈ S := ⟨⟨t.val, htpos, t.property.2⟩, spoke_of_pos i htpos⟩
    obtain ⟨r, hr⟩ := hsubU ⟨spoke i t, hmemS, rfl⟩
    exact ⟨⟨r.val, r.property.1.le, r.property.2⟩, (spoke_of_pos j r.property.1).trans hr.symm⟩

/-- Every autohomeomorphism of `CWStar ι` (`Infinite ι`) maps each spoke `i` bijectively onto a
unique spoke `j`. -/
private lemma homeo_maps_spoke [Infinite ι] (h : CWStar ι ≃ₜ CWStar ι) (i : ι) :
    ∃ j : ι, h '' range (spoke i) = range (spoke j) := by
  have htip_ne : h (tip i) ≠ center := fun hc ↦ by
    have := h.injective (hc.trans (homeo_fixes_center h).symm)
    rw [tip_eq] at this; cases this
  cases htip_eq : h (tip i) with
  | center => exact (htip_ne htip_eq).elim
  | pt j r₀ =>
    refine ⟨j, subset_antisymm (homeo_image_spoke_subset h htip_eq) ?_⟩
    have htipj_ne : h.symm (tip j) ≠ center := fun hc ↦ by
      have := h.symm.injective (hc.trans (homeo_fixes_center h.symm).symm)
      rw [tip_eq] at this; cases this
    cases hsym_eq : h.symm (tip j) with
    | center => exact (htipj_ne hsym_eq).elim
    | pt k s₀ =>
      have hsub_back : h.symm '' range (spoke j) ⊆ range (spoke k) :=
        homeo_image_spoke_subset h.symm hsym_eq
      have hki : k = i := by
        have hmem : tip i ∈ range (spoke k) := by
          have : h.symm (pt j r₀) ∈ h.symm '' range (spoke j) :=
            ⟨pt j r₀, ⟨⟨r₀.val, r₀.property.1.le, r₀.property.2⟩,
              spoke_of_pos j r₀.property.1⟩, rfl⟩
          rw [← htip_eq, h.symm_apply_apply] at this
          exact hsub_back this
        obtain ⟨t, ht⟩ := hmem
        have ht0 : t.val ≠ 0 := fun h0 ↦ by
          rw [spoke, dite_eq_left h0, tip_eq] at ht; cases ht
        have htpos : 0 < t.val := lt_of_le_of_ne t.property.1 (Ne.symm ht0)
        rw [spoke_of_pos k htpos, tip_eq] at ht
        exact (pt.inj ht).1
      subst hki
      intro y hy
      exact ⟨h.symm y, hsub_back ⟨y, hy, rfl⟩, h.apply_symm_apply y⟩

/-- Helper for `compactOpenHomeoGroup`: locking a finite set of spokes `F` in an open neighbourhood
of `h₀` in `Homeo(CWStar ι)`. -/
private lemma exists_spoke_lock_nhd [Infinite ι] (F : Finset ι) (h₀ : CWStar ι ≃ₜ CWStar ι) :
    let : TopologicalSpace (CWStar ι ≃ₜ CWStar ι) := compactOpenHomeoTopology (CWStar ι)
    ∃ N : Set (CWStar ι ≃ₜ CWStar ι), IsOpen N ∧ h₀ ∈ N ∧
      ∀ h ∈ N, ∀ i ∈ F, h '' range (spoke i) = h₀ '' range (spoke i) := by
  classical
  let : TopologicalSpace (CWStar ι ≃ₜ CWStar ι) := compactOpenHomeoTopology (CWStar ι)
  choose perm hperm using fun i ↦ homeo_maps_spoke h₀ i
  let N : Set (CWStar ι ≃ₜ CWStar ι) :=
    ⋂ i ∈ F, Homeomorph.asContinuousMap ⁻¹'
      {f : C(CWStar ι, CWStar ι) | MapsTo f {tip i} {x | ∃ r, x = pt (perm i) r}}
  refine ⟨N, isOpen_biInter_finset fun i _ ↦
    (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_singleton (isOpen_openSpoke (perm i))).preimage
      continuous_induced_dom, ?_, ?_⟩
  · refine mem_biInter fun i _ ↦ ?_
    change MapsTo h₀ {tip i} {x | ∃ r, x = pt (perm i) r}
    rintro _ rfl
    have hmem : h₀ (tip i) ∈ range (spoke (perm i)) := hperm i ▸ ⟨tip i, ⟨1, rfl⟩, rfl⟩
    obtain ⟨t, ht⟩ := hmem
    have hne : h₀ (tip i) ≠ center := fun hc ↦ by
      have := h₀.injective (hc.trans (homeo_fixes_center h₀).symm)
      rw [tip_eq] at this; cases this
    have ht0 : t.val ≠ 0 := fun h0 ↦ hne (ht.symm.trans (by simp [spoke, h0]))
    have htpos : 0 < t.val := lt_of_le_of_ne t.property.1 (Ne.symm ht0)
    exact ⟨⟨t.val, htpos, t.property.2⟩, ht.symm.trans (spoke_of_pos (perm i) htpos)⟩
  · intro h hhN i hiF
    obtain ⟨j, hj⟩ := homeo_maps_spoke h i
    have htip_in : h (tip i) ∈ {x | ∃ r, x = pt (perm i) r} :=
      (Set.mem_iInter₂.mp hhN i hiF) (mem_singleton (tip i))
    have htip_j : h (tip i) ∈ range (spoke j) := hj ▸ ⟨tip i, ⟨1, rfl⟩, rfl⟩
    obtain ⟨r, hr⟩ := htip_in
    obtain ⟨t, ht⟩ := htip_j
    have ht0 : t.val ≠ 0 := fun h0 ↦ by
      have := ht.trans hr; simp [spoke, h0] at this
    have htpos : 0 < t.val := lt_of_le_of_ne t.property.1 (Ne.symm ht0)
    rw [spoke_of_pos j htpos] at ht
    have hjperm : j = perm i := (pt.inj (ht.trans hr)).1
    rw [hj, hjperm, ← hperm i]

/-- For any infinite `ι`, `Homeo(CWStar ι)` with the compact-open topology is a topological
group. -/
theorem compactOpenHomeoGroup [Infinite ι] : CompactOpenHomeoGroup (CWStar ι) := by
  classical
  let : TopologicalSpace (CWStar ι ≃ₜ CWStar ι) := compactOpenHomeoTopology (CWStar ι)
  constructor
  · rw [continuous_induced_rng, ContinuousMap.compactOpen_eq, continuous_generateFrom_iff]
    rintro _ ⟨K, hK, U, hU, rfl⟩
    rw [isOpen_iff_mem_nhds]
    rintro ⟨f₀, g₀⟩ hfg₀
    let F : Finset ι := (isCompact_finite_spokes hK).toFinset
    let SF : Set (CWStar ι) := {center} ∪ ⋃ i ∈ F, range (spoke i)
    have hKsub : K ⊆ SF := fun x hx ↦ by
      cases x with
      | center => exact Or.inl rfl
      | pt i r =>
        right
        refine mem_biUnion ((Finite.mem_toFinset _).mpr ⟨r, hx⟩) ?_
        exact ⟨⟨r.val, r.property.1.le, r.property.2⟩, spoke_of_pos i r.property.1⟩
    have hSF_cmp : IsCompact SF :=
      isCompact_singleton.union (F.finite_toSet.isCompact_biUnion fun i _ ↦
        isCompact_range (continuous_spoke i))
    obtain ⟨Nf, hNfo, hf₀Nf, hfLock⟩ := exists_spoke_lock_nhd F f₀
    let L : Set (CWStar ι) := f₀ '' SF
    have hLcmp : IsCompact L := hSF_cmp.image f₀.continuous
    have hK1 : IsCompact (f₀ '' K) := hK.image f₀.continuous
    have hK1_sub : f₀ '' K ⊆ g₀ ⁻¹' U := by rintro _ ⟨x, hx, rfl⟩; exact hfg₀ hx
    have hK2 : IsCompact (L \ g₀ ⁻¹' U) := hLcmp.diff (hU.preimage g₀.continuous)
    have hdisj : Disjoint (f₀ '' K) (L \ g₀ ⁻¹' U) :=
      Set.disjoint_left.mpr fun _ hy1 hy2 ↦ hy2.2 (hK1_sub hy1)
    obtain ⟨V, W, hVo, hWo, hf₀KV, hsubW, hVW⟩ := SeparatedNhds.of_isCompact_isCompact hK1 hK2 hdisj
    let K₂ : Set (CWStar ι) := L \ W
    have hK₂cmp : IsCompact K₂ := hLcmp.diff hWo
    have hVLK₂ : V ∩ L ⊆ K₂ := fun _ ⟨hyV, hyL⟩ ↦
      ⟨hyL, fun hyW ↦ Set.disjoint_left.mp hVW hyV hyW⟩
    have hg₀K₂U : MapsTo g₀ K₂ U := fun y ⟨hyL, hyW⟩ ↦ by
      by_contra hnotU; exact hyW (hsubW ⟨hyL, hnotU⟩)
    let Af : Set (CWStar ι ≃ₜ CWStar ι) :=
      Nf ∩ (Homeomorph.asContinuousMap ⁻¹' {f : C(CWStar ι, CWStar ι) | MapsTo f K V})
    let Bg : Set (CWStar ι ≃ₜ CWStar ι) :=
      Homeomorph.asContinuousMap ⁻¹' {g : C(CWStar ι, CWStar ι) | MapsTo g K₂ U}
    have hAfo : IsOpen Af := hNfo.inter
      ((ContinuousMap.isOpen_setOfPred_mapsTo hK hVo).preimage continuous_induced_dom)
    have hBgo : IsOpen Bg :=
      (ContinuousMap.isOpen_setOfPred_mapsTo hK₂cmp hU).preimage continuous_induced_dom
    refine Filter.mem_of_superset
      (prod_mem_nhds (hAfo.mem_nhds ⟨hf₀Nf, fun x hx ↦ hf₀KV ⟨x, hx, rfl⟩⟩)
        (hBgo.mem_nhds hg₀K₂U)) ?_
    rintro ⟨f, g⟩ ⟨⟨hfNf, hfKV⟩, hgK₂U⟩ x hxK
    have hfxL : f x ∈ L := by
      rcases hKsub hxK with rfl | hmem
      · rw [homeo_fixes_center f]; exact ⟨center, Or.inl rfl, homeo_fixes_center f₀⟩
      · obtain ⟨i, hiF, hxi⟩ := mem_iUnion₂.mp hmem
        have hmem_img : f x ∈ f₀ '' range (spoke i) := by
          rw [← hfLock f hfNf i hiF]; exact ⟨x, hxi, rfl⟩
        obtain ⟨y, hy, hyf⟩ := hmem_img
        exact ⟨y, Or.inr (mem_biUnion hiF hy), hyf⟩
    exact hgK₂U (hVLK₂ ⟨hfKV hxK, hfxL⟩)
  · rw [continuous_induced_rng, ContinuousMap.compactOpen_eq, continuous_generateFrom_iff]
    rintro _ ⟨K, hK, U, hU, rfl⟩
    rw [isOpen_iff_mem_nhds]
    intro f₀ hf₀KU
    have hK'cmp : IsCompact (f₀.symm '' K) := hK.image f₀.symm.continuous
    let F : Finset ι := (isCompact_finite_spokes hK'cmp).toFinset
    let SF : Set (CWStar ι) := {center} ∪ ⋃ i ∈ F, range (spoke i)
    have hSF_cmp : IsCompact SF :=
      isCompact_singleton.union (F.finite_toSet.isCompact_biUnion fun i _ ↦
        isCompact_range (continuous_spoke i))
    have hK'sub : f₀.symm '' K ⊆ SF := fun y hy ↦ by
      cases y with
      | center => exact Or.inl rfl
      | pt i r =>
        right
        refine mem_biUnion ((Finite.mem_toFinset _).mpr ⟨r, hy⟩) ?_
        exact ⟨⟨r.val, r.property.1.le, r.property.2⟩, spoke_of_pos i r.property.1⟩
    obtain ⟨Nf, hNfo, hf₀Nf, hfLock⟩ := exists_spoke_lock_nhd F f₀
    let Kbad : Set (CWStar ι) := SF \ U
    have hKbad_cmp : IsCompact Kbad := hSF_cmp.diff hU
    have hf₀_bad : MapsTo f₀ Kbad Kᶜ := fun y ⟨_, hyU⟩ hfyK ↦ by
      have : f₀.symm (f₀ y) ∈ U := hf₀KU hfyK
      rw [f₀.symm_apply_apply] at this
      exact hyU this
    let A : Set (CWStar ι ≃ₜ CWStar ι) :=
      Nf ∩ (Homeomorph.asContinuousMap ⁻¹' {f : C(CWStar ι, CWStar ι) | MapsTo f Kbad Kᶜ})
    have hAo : IsOpen A := hNfo.inter
      ((ContinuousMap.isOpen_setOfPred_mapsTo hKbad_cmp hK.isClosed.isOpen_compl).preimage
        continuous_induced_dom)
    refine Filter.mem_of_superset (hAo.mem_nhds ⟨hf₀Nf, hf₀_bad⟩) ?_
    rintro f ⟨hfNf, hfbad⟩ x hxK
    have hx_img : x ∈ f '' SF := by
      have hx0 : x ∈ f₀ '' SF := ⟨f₀.symm x, hK'sub ⟨x, hxK, rfl⟩, f₀.apply_symm_apply x⟩
      obtain ⟨y, hySF, rfl⟩ := hx0
      rcases hySF with rfl | hmem
      · rw [homeo_fixes_center f₀]; exact ⟨center, Or.inl rfl, homeo_fixes_center f⟩
      · obtain ⟨i, hiF, hyi⟩ := mem_iUnion₂.mp hmem
        have : f₀ y ∈ f '' range (spoke i) := by
          rw [hfLock f hfNf i hiF]; exact ⟨y, hyi, rfl⟩
        obtain ⟨z, hzi, hfz⟩ := this
        exact ⟨z, Or.inr (mem_biUnion hiF hzi), hfz⟩
    obtain ⟨y, hySF, hfy⟩ := hx_img
    have hsym : f.symm x = y := by rw [← hfy, f.symm_apply_apply]
    change f.symm x ∈ U
    rw [hsym]
    by_contra hyU
    exact hfbad ⟨hySF, hyU⟩ (hfy ▸ hxK)

/-! ### Separability of `CountableStar` and non-separability of `UncountableStar` -/

/-- `CountableStar` is separable (rational points along each of the countably many spokes). -/
theorem separableSpace_countableStar : SeparableSpace CountableStar := by
  let f : ℕ × {q : ℚ // (0 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 1} → CountableStar :=
    fun p ↦ spoke p.1 ⟨(p.2.val : ℝ), p.2.property.1, p.2.property.2⟩
  refine ⟨range f, countable_range f, ?_⟩
  rw [dense_iff_inter_open]
  intro U hUo ⟨x, hx⟩
  cases x with
  | center =>
    refine ⟨f (0, ⟨0, by norm_num, by norm_num⟩), ?_, ⟨_, rfl⟩⟩
    simpa [f, spoke_zero] using hx
  | pt n r =>
    have hopen : IsOpen (spoke n ⁻¹' U) := (isOpen_iff U).mp hUo n
    let rI : I := ⟨r.val, r.property.1.le, r.property.2⟩
    have hmem : rI ∈ spoke n ⁻¹' U := by
      change spoke n rI ∈ U
      rw [spoke_of_pos n r.property.1]; exact hx
    obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hopen rI hmem
    have hlo : max (0 : ℝ) (r.val - ε / 2) < r.val := max_lt r.property.1 (by linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlo
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := le_trans (le_max_left _ _) hq1.le
    have hq_le1 : (q : ℝ) ≤ 1 := hq2.le.trans r.property.2
    refine ⟨f (n, ⟨q, hq0, hq_le1⟩), hball ?_, ⟨_, rfl⟩⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    have h1 : r.val - ε / 2 < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq1
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- `UncountableStar` is not separable: it has `ω₁` pairwise disjoint nonempty open spokes. -/
theorem not_separableSpace_uncountableStar : ¬SeparableSpace UncountableStar := by
  intro hsep
  obtain ⟨D, hDcnt, hDdense⟩ := hsep
  have hpick : ∀ α : OmegaOne, ∃ x ∈ D, ∃ r : Ioc (0 : ℝ) 1, x = pt α r := fun α ↦ by
    have hne : ({x : UncountableStar | ∃ r, x = pt α r}).Nonempty :=
      ⟨tip α, ⟨⟨1, zero_lt_one, le_rfl⟩, tip_eq α⟩⟩
    obtain ⟨x, hxU, hxD⟩ := hDdense.inter_open_nonempty _ (isOpen_openSpoke α) hne
    exact ⟨x, hxD, hxU⟩
  choose g hgD hgU using hpick
  have hinj : Injective g := fun α β h ↦ by
    obtain ⟨r₁, hr₁⟩ := hgU α
    obtain ⟨r₂, hr₂⟩ := hgU β
    exact (pt.inj (hr₁.symm.trans (h.trans hr₂))).1
  have hcnt : Countable OmegaOne := by
    have : Countable D := hDcnt.to_subtype
    exact Function.Injective.countable (f := fun α ↦ (⟨g α, hgD α⟩ : D))
      fun α β h ↦ hinj (congrArg Subtype.val h)
  exact (not_countable_iff.mpr (inferInstance : Uncountable OmegaOne)) hcnt

end CWStar

end TopologyByExample
