/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Rigidity.Complete
public import LeanPool.KalaiD5.Rigidity.Stress

/-!
# Sliding the base of a cone

Let `v ∉ Y`, let `B₀` be a framework on the finite set `Y`, and slide each `y ∈ Y` along the ray
from `v` to `w_y = v + t_y (y - v)` with `t_y > 0`, the `w_y` pairwise distinct. If the cone
`B₀ ∪ {{v, y}}` has rowspace `Eq(Y ∪ {v})`, then so has the slid cone, with rowspace
`Eq({v} ∪ {w_y})`. Inside the proofs the slid point is written `lineMap v y (t y)`.

A natural proof compares stress spaces. Here the same substitution is used on loads instead:
the linear map `slideLoad` sends a load `F` on `Y ∪ {v}` to the load `w_y ↦ F(y) / t_y` on the slid
points, with the balancing force `-∑ F(y) / t_y` at `v`. It sends each row `ρ_e` of the cone to a
combination of rows of the slid cone (`slideLoad_barRow_mem`; this is the stress substitution
`ω ↦ ω'` read on generators), it is injective on `Eq(Y ∪ {v})`
(`eq_zero_of_slideLoad_eq_zero`), and `Eq(Y ∪ {v})`, `Eq(N)` have the same dimension, since the
two point sets have the same size and the same vector span (`finrank_eqLoads_slide`). So the image
of `Row(B^) = Eq(Y ∪ {v})` has the dimension of `Eq(N)` and lies in `Row(B^slid) ≤ Eq(N)`. No
topology is used.
-/

@[expose] public section

open AffineMap Module Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The load transfer of the slide-rigidity lemma: `F ↦ ∑_{y ∈ S} t_y⁻¹ (δ_{w_y} - δ_v) F(y)`. It
sends a load on `S ∪ {v}` to the load `w_y ↦ F(y) / t_y`, balanced at `v`. -/
private noncomputable def slideLoad (v : E) (t : E → ℝ) (S : Finset E) :
    (E →₀ E) →ₗ[ℝ] (E →₀ E) :=
  ∑ y ∈ S, ((t y)⁻¹ • (Finsupp.lsingle (lineMap v y (t y)) - Finsupp.lsingle v)) ∘ₗ
    Finsupp.lapply y

/-- `slideLoad` as an explicit sum over `S`. -/
private theorem slideLoad_apply (v : E) (t : E → ℝ) (S : Finset E) (F : E →₀ E) :
    slideLoad v t S F = ∑ y ∈ S, (t y)⁻¹ •
      (Finsupp.single (lineMap v y (t y)) (F y) - Finsupp.single v (F y)) := by
  simp [slideLoad, LinearMap.sum_apply]

variable {v : E} {t : E → ℝ} {S : Finset E}

/-- A slid point `w_y` with `y ≠ v` and `t_y ≠ 0` differs from `v`. -/
private theorem lineMap_ne_left {y : E} (hy : y ≠ v) (ht : t y ≠ 0) :
    lineMap v y (t y) ≠ v := fun h =>
  (lineMap_eq_left_iff.1 h).elim (fun h' => hy h'.symm) ht

/-- `slideLoad` ignores loads at points outside `S`. -/
private theorem slideLoad_single_of_notMem {x : E} (hx : x ∉ S) (u : E) :
    slideLoad v t S (Finsupp.single x u) = 0 := by
  rw [slideLoad_apply]
  refine Finset.sum_eq_zero fun y hy => ?_
  have : x ≠ y := fun h => hx (h ▸ hy)
  simp [this]

/-- `slideLoad` of a load `u` at `x ∈ S`: `t_x⁻¹ u` at `w_x`, balanced by `-t_x⁻¹ u` at `v`. -/
private theorem slideLoad_single_of_mem {x : E} (hx : x ∈ S) (u : E) :
    slideLoad v t S (Finsupp.single x u) =
      (t x)⁻¹ • (Finsupp.single (lineMap v x (t x)) u - Finsupp.single v u) := by
  rw [slideLoad_apply, Finset.sum_eq_single x]
  · simp
  · intro y _ hyx
    simp [Ne.symm hyx]
  · intro h
    exact absurd hx h

/-- `slideLoad` sends the cone row `ρ_{v,y}` to `t_y⁻² ρ_{v,w_y}`. -/
private theorem slideLoad_barRow_cone (hvS : v ∉ S) {y : E} (hy : y ∈ S) (hty : t y ≠ 0) :
    slideLoad v t S (barRow s(v, y)) =
      ((t y)⁻¹ * (t y)⁻¹) • barRow s(v, lineMap v y (t y)) := by
  rw [barRow_mk, map_add, slideLoad_single_of_notMem hvS, slideLoad_single_of_mem hy, zero_add,
    barRow_mk]
  have hw : lineMap v y (t y) - v = t y • (y - v) := lineMap_vsub_left v y (t y)
  have hw' : v - lineMap v y (t y) = -(t y • (y - v)) := by rw [← neg_sub, hw]
  have e1 : ((t y)⁻¹ * (t y)⁻¹) • (t y • (y - v)) = (t y)⁻¹ • (y - v) := by
    rw [smul_smul]
    congr 1
    field_simp
  rw [hw, hw', smul_add, Finsupp.smul_single, Finsupp.smul_single, smul_neg, e1,
    Finsupp.single_neg, smul_sub, Finsupp.smul_single, Finsupp.smul_single]
  abel

/-- `slideLoad` sends the row `ρ_{x,y}` of a base bar to a combination of the rows `ρ_{w_x,w_y}`,
`ρ_{v,w_x}`, `ρ_{v,w_y}` of the slid cone: the stress substitution of the slide-rigidity lemma read
on generators. -/
private theorem slideLoad_barRow_pair {x y : E} (hx : x ∈ S) (hy : y ∈ S)
    (htx : t x ≠ 0) (hty : t y ≠ 0) (hxv : lineMap v x (t x) ≠ v) (hyv : lineMap v y (t y) ≠ v)
    (hxy : lineMap v x (t x) ≠ lineMap v y (t y)) :
    slideLoad v t S (barRow s(x, y)) =
      ((t x)⁻¹ * (t y)⁻¹) • barRow s(lineMap v x (t x), lineMap v y (t y)) +
      (((t x)⁻¹ * (t x)⁻¹) - (t x)⁻¹ * (t y)⁻¹) • barRow s(v, lineMap v x (t x)) +
      (((t y)⁻¹ * (t y)⁻¹) - (t x)⁻¹ * (t y)⁻¹) • barRow s(v, lineMap v y (t y)) := by
  have hwx : lineMap v x (t x) = v + t x • (x - v) := by rw [lineMap_apply_module', add_comm]
  have hwy : lineMap v y (t y) = v + t y • (y - v) := by rw [lineMap_apply_module', add_comm]
  rw [barRow_mk, map_add, slideLoad_single_of_mem hx, slideLoad_single_of_mem hy, barRow_mk,
    barRow_mk, barRow_mk]
  generalize lineMap v x (t x) = wx at *
  generalize lineMap v y (t y) = wy at *
  ext z
  by_cases hzx : z = wx
  · rw [hzx]
    simp only [Finsupp.single_sub, Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_sub,
      Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Finsupp.single_eq_same, ne_eq, hxv,
      not_false_eq_true, Finsupp.single_eq_of_ne, sub_self, sub_zero, hxy, smul_zero, add_zero,
      smul_add, zero_add]
    subst hwx hwy
    match_scalars <;> field_simp <;> ring
  by_cases hzy : z = wy
  · rw [hzy]
    simp only [Finsupp.single_sub, Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_sub,
      Pi.add_apply, Pi.smul_apply, Pi.sub_apply, ne_eq, hxy.symm, not_false_eq_true,
      Finsupp.single_eq_of_ne, sub_self, hyv, smul_zero, Finsupp.single_eq_same, sub_zero,
      zero_add, smul_add, add_zero]
    subst hwx hwy
    match_scalars <;> field_simp <;> ring
  by_cases hzv : z = v
  · rw [hzv]
    simp only [Finsupp.single_sub, Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_sub,
      Pi.add_apply, Pi.smul_apply, Pi.sub_apply, ne_eq, hxv.symm, not_false_eq_true,
      Finsupp.single_eq_of_ne, sub_self, Finsupp.single_eq_same, zero_sub, neg_sub, hyv.symm,
      smul_add, smul_zero, add_zero, zero_add]
    subst hwx hwy
    match_scalars <;> field_simp <;> ring
  simp [Ne.symm hzx, Ne.symm hzy, Ne.symm hzv]

/-- The value of `slideLoad F` at the slid point `w_{y₀}` is `F(y₀) / t_{y₀}`. -/
private theorem slideLoad_apply_lineMap (hinj : Set.InjOn (fun y => lineMap v y (t y)) S)
    (hne : ∀ y ∈ S, lineMap v y (t y) ≠ v) {y₀ : E} (hy₀ : y₀ ∈ S) (F : E →₀ E) :
    slideLoad v t S F (lineMap v y₀ (t y₀)) = (t y₀)⁻¹ • F y₀ := by
  rw [slideLoad_apply, Finsupp.finsetSum_apply, Finset.sum_eq_single y₀]
  · simp [(hne y₀ hy₀).symm]
  · intro y hy hyy₀
    have h1 : lineMap v y₀ (t y₀) ≠ lineMap v y (t y) := fun h => hyy₀ (hinj hy hy₀ h.symm)
    simp [h1, (hne y₀ hy₀).symm]
  · intro h
    exact absurd hy₀ h

/-- `slideLoad` is injective on the loads in `Eq(S ∪ {v})`: the loads at the points of `S` are
read off at the slid points, and the load at `v` is then fixed by the zero total force. -/
private theorem eq_zero_of_slideLoad_eq_zero (hinj : Set.InjOn (fun y => lineMap v y (t y)) S)
    (hne : ∀ y ∈ S, lineMap v y (t y) ≠ v) (ht : ∀ y ∈ S, t y ≠ 0) {F : E →₀ E}
    (hF : F ∈ eqLoads (insert v (S : Set E))) (h : slideLoad v t S F = 0) : F = 0 := by
  classical
  have hy : ∀ y ∈ S, F y = 0 := fun y hy => by
    have h1 := slideLoad_apply_lineMap hinj hne hy F
    rw [h, Finsupp.zero_apply] at h1
    rwa [eq_comm, smul_eq_zero, or_iff_right (inv_ne_zero (ht y hy))] at h1
  have hFeq : F = Finsupp.single v (F v) := by
    ext z
    by_cases hz : z = v
    · subst hz
      simp
    · rw [Finsupp.single_apply, ite_eq_right_iff.2 fun h' => absurd h'.symm hz]
      by_contra hFz
      have hzS := (Finsupp.mem_support_iff.2 hFz)
      rcases (mem_eqLoads_iff.1 hF).1 hzS with h' | h'
      · exact hz h'
      · exact hFz (hy z (Finset.mem_coe.1 h'))
  have hsum := (mem_eqLoads_iff.1 hF).2.2.1
  rw [hFeq, Finsupp.sum_single_index rfl] at hsum
  rw [hFeq, hsum, Finsupp.single_zero]

/-- The vector span of the slid points together with `v` is the vector span of `Y ∪ {v}`. -/
private theorem vectorSpan_insert_lineMap {Y : Set E} (ht : ∀ y ∈ Y, t y ≠ 0) :
    vectorSpan ℝ (insert v ((fun y => lineMap v y (t y)) '' Y)) = vectorSpan ℝ (insert v Y) := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ (mem_insert v _),
    vectorSpan_eq_span_vsub_set_right ℝ (mem_insert v _)]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨w, hw', rfl⟩
    rcases hw' with rfl | ⟨y, hy, rfl⟩
    · simp
    · change lineMap v y (t y) -ᵥ v ∈ _
      rw [lineMap_vsub_left]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, mem_insert_of_mem _ hy, rfl⟩)
  · rintro _ ⟨y, hy, rfl⟩
    rcases hy with rfl | hy
    · simp
    · have : y -ᵥ v = (t y)⁻¹ • (lineMap v y (t y) -ᵥ v) := by
        rw [lineMap_vsub_left, smul_smul, inv_mul_cancel₀ (ht y hy), one_smul]
      change y -ᵥ v ∈ _
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨lineMap v y (t y), mem_insert_of_mem _ ⟨y, hy, rfl⟩, rfl⟩)

/-- `Eq(Y ∪ {v})` and `Eq({v} ∪ {w_y})` have the same dimension: the two point sets have the same
number of points and the same vector span (the slide-rigidity lemma, last two bullets). -/
private theorem finrank_eqLoads_slide {Y : Set E} (hY : Y.Finite) (hvY : v ∉ Y)
    (ht : ∀ y ∈ Y, 0 < t y) (hinj : Set.InjOn (fun y => lineMap v y (t y)) Y) :
    finrank ℝ (eqLoads (insert v ((fun y => lineMap v y (t y)) '' Y))) =
      finrank ℝ (eqLoads (insert v Y)) := by
  have hvN : v ∉ (fun y => lineMap v y (t y)) '' Y := by
    rintro ⟨y, hy, hyv⟩
    exact lineMap_ne_left (fun h => hvY (by rwa [h] at hy)) (ht y hy).ne' hyv
  have hcard : ((fun y => lineMap v y (t y)) '' Y).ncard = Y.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_image_of_injOn hinj
  have h1 := finrank_eqLoads_add_choose (hY.insert v)
  have h2 := finrank_eqLoads_add_choose ((hY.image (fun y => lineMap v y (t y))).insert v)
  rw [vectorSpan_insert_lineMap (fun y hy => (ht y hy).ne'), Set.ncard_insert_of_notMem hvN
    (hY.image _), hcard] at h2
  rw [Set.ncard_insert_of_notMem hvY hY] at h1
  linarith

/-- `slideLoad` maps every row of the cone `B₀ ∪ {{v, y}}` into the rowspace of the slid cone. -/
private theorem slideLoad_barRow_mem {Y : Set E} {B₀ : Set (Sym2 E)}
    (hB₀ : ∀ e ∈ B₀, ∀ z ∈ e, z ∈ Y) (hvY : v ∉ Y) (ht : ∀ y ∈ Y, 0 < t y)
    (hinj : Set.InjOn (fun y => lineMap v y (t y)) Y) (S : Finset E) (hS : (S : Set E) = Y)
    {e : Sym2 E} (he : e ∈ B₀ ∪ {e | ∃ y ∈ Y, e = s(v, y)}) :
    slideLoad v t S (barRow e) ∈ rowspace (Sym2.map (fun y => lineMap v y (t y)) '' B₀ ∪
      {e | ∃ y ∈ Y, e = s(v, lineMap v y (t y))}) := by
  have hne : ∀ y ∈ Y, lineMap v y (t y) ≠ v := fun y hy =>
    lineMap_ne_left (fun h => hvY (by rwa [h] at hy)) (ht y hy).ne'
  have hvS : v ∉ S := by
    rw [← Finset.mem_coe, hS]
    exact hvY
  have hconeMem : ∀ y ∈ Y, barRow s(v, lineMap v y (t y)) ∈
      rowspace (Sym2.map (fun y => lineMap v y (t y)) '' B₀ ∪
        {e | ∃ y ∈ Y, e = s(v, lineMap v y (t y))}) := fun y hy =>
    Submodule.subset_span ⟨_, Or.inr ⟨y, hy, rfl⟩, rfl⟩
  rcases he with he | ⟨y, hy, rfl⟩
  · induction e using Sym2.ind with
    | h x y =>
      have hx : x ∈ Y := hB₀ _ he x (Sym2.mem_mk_left x y)
      have hy : y ∈ Y := hB₀ _ he y (Sym2.mem_mk_right x y)
      by_cases hxy : x = y
      · subst hxy
        rw [barRow_self, map_zero]
        exact zero_mem _
      rw [slideLoad_barRow_pair (by rwa [← hS] at hx) (by rwa [← hS] at hy)
        (ht x hx).ne' (ht y hy).ne' (hne x hx) (hne y hy) (fun h => hxy (hinj hx hy h))]
      refine add_mem (add_mem (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ (hconeMem x hx)))
        (Submodule.smul_mem _ _ (hconeMem y hy))
      exact Submodule.subset_span ⟨_, Or.inl ⟨s(x, y), he, Sym2.map_mk _ x y⟩, rfl⟩
  · rw [slideLoad_barRow_cone hvS (by rwa [← hS] at hy) (ht y hy).ne']
    exact Submodule.smul_mem _ _ (hconeMem y hy)

/-- Sliding the base of a rigid cone along the rays from the apex `v` keeps it
rigid. If `B₀` is a framework on the finite set `Y ∌ v` with `Row(B₀ ∪ {{v, y}}) = Eq(Y ∪ {v})`,
`t_y > 0`, and the points `w_y = v + t_y (y - v)` are pairwise distinct, then the slid framework
`{{w_y, w_{y'}} : {y, y'} ∈ B₀} ∪ {{v, w_y}}` has rowspace `Eq({v} ∪ {w_y})`. -/
theorem rowspace_slide_eq_eqLoads {v : E} {Y : Set E} (hY : Y.Finite) (hvY : v ∉ Y)
    {B₀ : Set (Sym2 E)} (hB₀ : ∀ e ∈ B₀, ∀ z ∈ e, z ∈ Y) {t : E → ℝ} (ht : ∀ y ∈ Y, 0 < t y)
    (hinj : Set.InjOn (fun y => v + t y • (y - v)) Y)
    (h : rowspace (B₀ ∪ {e | ∃ y ∈ Y, e = s(v, y)}) = eqLoads (insert v Y)) :
    rowspace (Sym2.map (fun y => v + t y • (y - v)) '' B₀ ∪
        {e | ∃ y ∈ Y, e = s(v, v + t y • (y - v))}) =
      eqLoads (insert v ((fun y => v + t y • (y - v)) '' Y)) := by
  classical
  have hw : ∀ y, v + t y • (y - v) = lineMap v y (t y) := fun y => by
    rw [lineMap_apply_module', add_comm]
  simp only [hw] at hinj ⊢
  have hne : ∀ y ∈ Y, lineMap v y (t y) ≠ v := fun y hy =>
    lineMap_ne_left (fun h => hvY (by rwa [h] at hy)) (ht y hy).ne'
  have : FiniteDimensional ℝ (eqLoads (insert v Y)) := finiteDimensional_eqLoads (hY.insert v)
  have : FiniteDimensional ℝ (eqLoads (insert v ((fun y => lineMap v y (t y)) '' Y))) :=
    finiteDimensional_eqLoads ((hY.image _).insert v)
  set S := hY.toFinset with hSdef
  have hS : (S : Set E) = Y := hY.coe_toFinset
  have hinjS : Set.InjOn (fun y => lineMap v y (t y)) S := by rwa [hS]
  have hneS : ∀ y ∈ S, lineMap v y (t y) ≠ v := fun y hy => hne y (by rwa [← hS])
  have htS : ∀ y ∈ S, t y ≠ 0 := fun y hy => (ht y (by rwa [← hS])).ne'
  have hle : rowspace (Sym2.map (fun y => lineMap v y (t y)) '' B₀ ∪
      {e | ∃ y ∈ Y, e = s(v, lineMap v y (t y))}) ≤
        eqLoads (insert v ((fun y => lineMap v y (t y)) '' Y)) := by
    refine rowspace_le_eqLoads ?_
    rintro e (⟨e', he', rfl⟩ | ⟨y, hy, rfl⟩) z hz
    · induction e' using Sym2.ind with
      | h x y =>
        rw [Sym2.map_mk, Sym2.mem_iff] at hz
        rcases hz with rfl | rfl
        · exact mem_insert_of_mem _ ⟨x, hB₀ _ he' x (Sym2.mem_mk_left x y), rfl⟩
        · exact mem_insert_of_mem _ ⟨y, hB₀ _ he' y (Sym2.mem_mk_right x y), rfl⟩
    · rcases Sym2.mem_iff.1 hz with rfl | rfl
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ ⟨y, hy, rfl⟩
  have hmap : (eqLoads (insert v Y)).map (slideLoad v t S) ≤
      rowspace (Sym2.map (fun y => lineMap v y (t y)) '' B₀ ∪
        {e | ∃ y ∈ Y, e = s(v, lineMap v y (t y))}) := by
    rw [← h, rowspace, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨e, he, rfl⟩, rfl⟩
    exact slideLoad_barRow_mem hB₀ hvY ht hinj S hS he
  have hinjΛ : Function.Injective ((slideLoad v t S).domRestrict (eqLoads (insert v Y))) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro F hF
    have hF' : (F : E →₀ E) ∈ eqLoads (insert v (S : Set E)) := by rw [hS]; exact F.2
    exact Subtype.ext (eq_zero_of_slideLoad_eq_zero hinjS hneS htS hF' hF)
  have hfin : finrank ℝ ((eqLoads (insert v Y)).map (slideLoad v t S)) =
      finrank ℝ (eqLoads (insert v Y)) := by
    rw [← LinearMap.range_domRestrict]
    exact LinearMap.finrank_range_of_inj hinjΛ
  have hEq : (eqLoads (insert v Y)).map (slideLoad v t S) =
      eqLoads (insert v ((fun y => lineMap v y (t y)) '' Y)) :=
    Submodule.eq_of_le_of_finrank_le (hmap.trans hle)
      (by rw [hfin, finrank_eqLoads_slide hY hvY ht hinj])
  exact le_antisymm hle (hEq ▸ hmap)

end KalaiD5
