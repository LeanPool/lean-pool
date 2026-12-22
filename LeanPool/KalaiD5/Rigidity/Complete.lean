/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import LeanPool.KalaiD5.Rigidity.Stress

/-!
# Complete frameworks are rigid; cone rows are independent modulo protected rows

The rowspace of the complete framework on a finite `X` is the space `Eq(X)` of equilibrium loads,
and `dim Eq(X) = k n - C(k+1, 2)` for `k = dim W_X`, `n = |X|`. The proof is an induction on `X`
that adds one point `x` at a time, rather than by the choice of an affine basis: a
load `f ∈ Eq(insert x X')` is reduced by a *cone load* `∑ l_y ρ_{y,x}` to a load in `Eq(X')`
(`exists_cone_decomp`). If `x ∈ aff X'` the cone loads realise every value `f x ∈ W_X` and the
dimension grows by `k`; if `x ∉ aff X'` (and `X' ≠ ∅`) the cone rows are independent modulo
`Row(K_{X'}) = Eq(X')` by `linearIndependent_barRow_cone`, so the dimension grows by `|X'|`. Both
counts agree with the formula for `kn - C(k+1, 2)`.

Everything here is general linear algebra over an arbitrary real vector space, with no polytopes.
-/

@[expose] public section

open Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### Cone rows are independent modulo protected rows -/

/-- If `x₀ ∈ X'` and `x ∉ aff X'`, then `x - x₀ ∉ W_{X'}`. -/
private theorem sub_notMem_vectorSpan_of_notMem_affineSpan {X' : Set E} {x x₀ : E}
    (hx₀ : x₀ ∈ X') (hA : x ∉ affineSpan ℝ X') : x - x₀ ∉ vectorSpan ℝ X' := by
  intro h
  rw [← direction_affineSpan] at h
  exact hA ((AffineSubspace.vsub_right_mem_direction_iff_mem (subset_affineSpan ℝ X' hx₀) x).1 h)

/-- Loads of the rowspace of a framework `B` all of whose bars meeting `Y` lie inside `Y` take
values in `vectorSpan ℝ Y` at the points of `Y`. -/
private theorem rowspace_apply_mem_vectorSpan {Y : Set E} {B : Set (Sym2 E)}
    (hB : ∀ e ∈ B, ∀ z ∈ e, z ∈ Y → ∀ z' ∈ e, z' ∈ Y) {r : E →₀ E} (hr : r ∈ rowspace B)
    {y : E} (hy : y ∈ Y) : r y ∈ vectorSpan ℝ Y := by
  classical
  have hle : rowspace B ≤ ⨅ y ∈ Y, (vectorSpan ℝ Y).comap (Finsupp.lapply y) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨e, he, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_iInf, Submodule.mem_comap, Finsupp.lapply_apply]
    intro y hy
    induction e using Sym2.ind with
    | h a b =>
      rw [barRow_mk, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
      have hab : a ∈ Y ↔ b ∈ Y :=
        ⟨fun h => hB _ he a (Sym2.mem_mk_left a b) h b (Sym2.mem_mk_right a b),
          fun h => hB _ he b (Sym2.mem_mk_right a b) h a (Sym2.mem_mk_left a b)⟩
      split_ifs with h1 h2 h2
      · subst h1; subst h2; simp
      · subst h1
        simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hy (hab.1 hy)
      · subst h2
        simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hy (hab.2 hy)
      · simp
  have := hle hr
  simp only [Submodule.mem_iInf, Submodule.mem_comap, Finsupp.lapply_apply] at this
  exact this y hy

omit [Module ℝ E] in
open scoped Classical in
/-- The value at `z ≠ w` of the row of the bar `s(y, w)`. -/
private theorem barRow_apply_of_ne {y w z : E} (hz : z ≠ w) :
    barRow s(y, w) z = if y = z then y - w else 0 := by
  have h : ¬ w = z := fun h => hz h.symm
  rw [barRow_mk, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
  simp only [h, ite_false, add_zero]

/-- The rows `ρ_{y,w}`, `y ∈ Y`, are linearly independent modulo `Row(B)` when `w ∉ aff Y` and
every bar of `B` meeting `Y` lies inside `Y`. -/
theorem linearIndependent_barRow_cone {Y : Set E} {w : E} (hw : w ∉ affineSpan ℝ Y)
    {B : Set (Sym2 E)} (hB : ∀ e ∈ B, ∀ z ∈ e, z ∈ Y → ∀ z' ∈ e, z' ∈ Y) :
    LinearIndependent ℝ (fun y : Y => (rowspace B).mkQ (barRow s((y : E), w))) := by
  classical
  rw [linearIndependent_iff]
  intro l hl
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hl
  have hmem : (∑ y ∈ l.support, l y • barRow s((y : E), w)) ∈ rowspace B := by
    rw [← Submodule.ker_mkQ (rowspace B), LinearMap.mem_ker, map_sum]
    simpa only [map_smul] using hl
  ext y0
  have hy0 := rowspace_apply_mem_vectorSpan hB hmem y0.2
  have hne : (y0 : E) ≠ w := fun h => hw (h ▸ subset_affineSpan ℝ Y y0.2)
  have hval : (∑ y ∈ l.support, l y • barRow s((y : E), w)) y0 = l y0 • ((y0 : E) - w) := by
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.smul_apply, barRow_apply_of_ne hne, smul_ite, smul_zero]
    have : ∀ y : Y, (y : E) = y0 ↔ y = y0 := fun y => Subtype.ext_iff.symm
    simp only [this, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [Finsupp.notMem_support_iff.1 h]; simp
  rw [hval] at hy0
  by_contra hl0
  have hl0' : l y0 ≠ 0 := hl0
  have h1 : (y0 : E) - w ∈ vectorSpan ℝ Y := by
    have := Submodule.smul_mem _ (l y0)⁻¹ hy0
    rwa [smul_smul, inv_mul_cancel₀ hl0', one_smul] at this
  exact sub_notMem_vectorSpan_of_notMem_affineSpan y0.2 hw (by simpa using neg_mem h1)

/-! ### Cone loads -/

/-- The cone load `∑ l_y ρ_{y,x}` with apex `x` and coefficients `l`. -/
noncomputable def coneLoad (x : E) (l : E →₀ ℝ) : E →₀ E :=
  l.sum fun y a => a • barRow s(y, x)

omit [Module ℝ E] in
/-- The row of a degenerate bar is zero. -/
theorem barRow_self (x : E) : barRow s(x, x) = 0 := by
  rw [barRow_mk, sub_self, Finsupp.single_zero, add_zero]

open scoped Classical in
/-- The value of a cone load: `l z • (z - x)` away from the apex, plus `∑ l_y (x - y)` at it. -/
theorem coneLoad_apply (x : E) (l : E →₀ ℝ) (z : E) :
    coneLoad x l z =
      l z • (z - x) + if z = x then l.sum (fun y a => a • (x - y)) else 0 := by
  unfold coneLoad
  rw [Finsupp.sum, Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply, barRow_mk, Finsupp.add_apply, Finsupp.single_apply, smul_add,
    Finset.sum_add_distrib]
  congr 1
  · simp only [smul_ite, smul_zero, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [Finsupp.notMem_support_iff.1 h]
      simp
  · by_cases hz : z = x
    · subst hz
      simp [Finsupp.sum]
    · simp [hz, Ne.symm hz]

/-- The rows `ρ_{y,x}`, `y ∈ X'`, span a cone load whose coefficients are supported on
`insert x X'` (the coefficient at `x` multiplies the zero row). -/
theorem coneLoad_mem_span {X' : Set E} {x : E} {l : E →₀ ℝ} (hl : ↑l.support ⊆ insert x X') :
    coneLoad x l ∈ Submodule.span ℝ (Set.range fun y : X' => barRow s((y : E), x)) := by
  refine Submodule.sum_mem _ fun y hy => Submodule.smul_mem _ _ ?_
  rcases hl hy with rfl | h
  · rw [barRow_self]
    exact zero_mem _
  · exact Submodule.subset_span ⟨⟨y, h⟩, rfl⟩

/-- A cone load over `X'` with apex `x ∉ X'` lies in the rowspace of the complete framework on
`insert x X'`. -/
theorem span_cone_le_rowspace {X' : Set E} {x : E} (hx : x ∉ X') :
    Submodule.span ℝ (Set.range fun y : X' => barRow s((y : E), x)) ≤
      rowspace (completeBars (insert x X')) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨y, rfl⟩
  refine Submodule.subset_span ⟨s((y : E), x), ⟨y, Or.inr y.2, x, Set.mem_insert _ _, ?_, rfl⟩, rfl⟩
  exact fun h => hx (h ▸ y.2)

omit [AddCommGroup E] [Module ℝ E] in
/-- Every point of a bar of the complete framework on `X` lies in `X`. -/
theorem mem_of_mem_completeBars {X : Set E} {e : Sym2 E} (he : e ∈ completeBars X) {z : E}
    (hz : z ∈ e) : z ∈ X := by
  obtain ⟨a, ha, b, hb, -, rfl⟩ := he
  rcases Sym2.mem_iff.1 hz with rfl | rfl <;> assumption

omit [AddCommGroup E] [Module ℝ E] in
/-- The complete framework is monotone in the vertex set. -/
theorem completeBars_mono {X Y : Set E} (h : X ⊆ Y) : completeBars X ⊆ completeBars Y := by
  rintro _ ⟨a, ha, b, hb, hab, rfl⟩
  exact ⟨a, h ha, b, h hb, hab, rfl⟩

/-- The rowspace is monotone in the framework. -/
theorem rowspace_mono {B B' : Set (Sym2 E)} (h : B ⊆ B') : rowspace B ≤ rowspace B' :=
  Submodule.span_mono (Set.image_mono h)

/-- The rowspace of the complete framework on `X` lies in `Eq(X)`. -/
theorem rowspace_completeBars_le (X : Set E) : rowspace (completeBars X) ≤ eqLoads X :=
  rowspace_le_eqLoads fun _ he _ hz => mem_of_mem_completeBars he hz

/-- `Eq(X)` is monotone in `X`. -/
theorem eqLoads_mono {X Y : Set E} (h : X ⊆ Y) : eqLoads X ≤ eqLoads Y := by
  intro f hf
  rw [mem_eqLoads_iff] at hf ⊢
  obtain ⟨hs, hv, hforce, hmom⟩ := hf
  exact ⟨hs.trans h, fun x => vectorSpan_mono ℝ h (hv x), hforce, hmom⟩

/-- A load of `Eq(insert x X')` that vanishes at `x` and takes values in `W_{X'}` is in
`Eq(X')`. -/
theorem mem_eqLoads_of_apply_eq_zero {X' : Set E} {x : E} {f : E →₀ E}
    (hf : f ∈ eqLoads (insert x X')) (h0 : f x = 0) (hv : ∀ z, f z ∈ vectorSpan ℝ X') :
    f ∈ eqLoads X' := by
  rw [mem_eqLoads_iff] at hf ⊢
  obtain ⟨hs, -, hforce, hmom⟩ := hf
  refine ⟨fun z hz => ?_, hv, hforce, hmom⟩
  rcases hs hz with rfl | h
  · exact absurd h0 (Finsupp.mem_support_iff.1 hz)
  · exact h

/-- There are no equilibrium loads on the empty set. -/
theorem eqLoads_singleton (x : E) : eqLoads ({x} : Set E) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun f hf => ?_
  ext z
  have := (mem_eqLoads_iff.1 hf).2.1 z
  rw [vectorSpan_singleton] at this
  simpa using this

/-- There are no equilibrium loads on the empty set. -/
theorem eqLoads_empty : eqLoads (∅ : Set E) = ⊥ :=
  eq_bot_iff.2 ((eqLoads_mono (Set.empty_subset {0})).trans (eqLoads_singleton 0).le)

/-! ### Reduction of an equilibrium load by a cone load -/

/-- A cone load over `X'` with apex `x ∉ X'` is an equilibrium load on `insert x X'`. -/
theorem coneLoad_mem_eqLoads {X' : Set E} {x : E} (hx : x ∉ X') {l : E →₀ ℝ}
    (hl : ↑l.support ⊆ insert x X') : coneLoad x l ∈ eqLoads (insert x X') :=
  rowspace_completeBars_le _ (span_cone_le_rowspace hx (coneLoad_mem_span hl))

/-- Every `v ∈ W_{insert x X'}` is the value at the apex `x` of a cone load. -/
theorem exists_coneLoad_apply_self {X' : Set E} {x v : E}
    (hv : v ∈ vectorSpan ℝ (insert x X')) :
    ∃ l : E →₀ ℝ, ↑l.support ⊆ insert x X' ∧ coneLoad x l x = v := by
  classical
  have hv' : v ∈ Submodule.span ℝ ((fun y => x -ᵥ y) '' insert x X') := by
    rwa [← vectorSpan_eq_span_vsub_set_left ℝ (Set.mem_insert x X')]
  obtain ⟨l, hl, hlx⟩ := (Finsupp.mem_span_image_iff_linearCombination ℝ).1 hv'
  rw [Finsupp.mem_supported] at hl
  rw [Finsupp.linearCombination_apply] at hlx
  refine ⟨l, hl, ?_⟩
  rw [coneLoad_apply]
  simpa only [↓reduceIte, sub_self, smul_zero, zero_add, vsub_eq_sub] using hlx

/-- For `x₀ ∈ X'`, `W_{insert x X'} = ℝ (x - x₀) ⊔ W_{X'}`. -/
private theorem vectorSpan_insert_eq_sup {X' : Set E} {x x₀ : E} (hx₀ : x₀ ∈ X') :
    vectorSpan ℝ (insert x X') = Submodule.span ℝ {x - x₀} ⊔ vectorSpan ℝ X' := by
  rw [← direction_affineSpan, ← affineSpan_insert_affineSpan,
    AffineSubspace.direction_affineSpan_insert (subset_affineSpan ℝ X' hx₀), direction_affineSpan,
    vsub_eq_sub]

/-- The case `x ∈ aff X'` of `exists_cone_decomp`. -/
private theorem exists_cone_decomp_of_mem_affineSpan {X' : Set E} {x : E} (hx : x ∉ X')
    (hA : x ∈ affineSpan ℝ X') {f : E →₀ E} (hf : f ∈ eqLoads (insert x X')) :
    ∃ l : E →₀ ℝ, ↑l.support ⊆ insert x X' ∧ f - coneLoad x l ∈ eqLoads X' := by
  classical
  have hvec : vectorSpan ℝ (insert x X') = vectorSpan ℝ X' := vectorSpan_insert_eq_vectorSpan hA
  have hv : ∀ z, f z ∈ vectorSpan ℝ X' := fun z => hvec ▸ (mem_eqLoads_iff.1 hf).2.1 z
  obtain ⟨l, hl, hlx⟩ := exists_coneLoad_apply_self ((mem_eqLoads_iff.1 hf).2.1 x)
  have h0 : (f - coneLoad x l) x = 0 := by rw [Finsupp.sub_apply, hlx, sub_self]
  refine ⟨l, hl, mem_eqLoads_of_apply_eq_zero (sub_mem hf (coneLoad_mem_eqLoads hx hl)) h0 ?_⟩
  intro z
  by_cases hz : z = x
  · rw [hz, h0]
    exact zero_mem _
  · rw [Finsupp.sub_apply, coneLoad_apply]
    simp only [hz, ↓reduceIte, add_zero]
    refine sub_mem (hv z) ?_
    rcases eq_or_ne (l z) 0 with hlz | hlz
    · simp [hlz]
    · have hzX : z ∈ X' := (hl (Finsupp.mem_support_iff.2 hlz)).resolve_left hz
      rw [← neg_sub]
      exact Submodule.smul_mem _ _ (neg_mem
        (vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan hA (subset_affineSpan ℝ X' hzX)))

/-- The case `x ∉ aff X'`, `X'` nonempty, of `exists_cone_decomp`. A functional `ψ` with
`ψ|_{W_{X'}} = 0` and `ψ(x - x₀) = 1` fixes the coefficients `l_y = -ψ(f y)`; then `ψ` kills the
reduced load away from `x`, force balance kills it at `x`, and the moment condition against `ψ`
gives vanishing at `x`. -/
private theorem exists_cone_decomp_of_notMem_affineSpan {X' : Set E} {x x₀ : E} (hx : x ∉ X')
    (hx₀ : x₀ ∈ X') (hB : x ∉ affineSpan ℝ X') {f : E →₀ E} (hf : f ∈ eqLoads (insert x X')) :
    ∃ l : E →₀ ℝ, ↑l.support ⊆ insert x X' ∧ f - coneLoad x l ∈ eqLoads X' := by
  classical
  obtain ⟨ψ', hψ'ne, hψ'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (sub_notMem_vectorSpan_of_notMem_affineSpan hx₀ hB) inferInstance
  have hψ'W : ∀ u ∈ vectorSpan ℝ X', ψ' u = 0 := fun u hu =>
    (Submodule.mem_bot ℝ).1 (hψ' ▸ Submodule.mem_map_of_mem hu)
  set ψ : Dual ℝ E := (ψ' (x - x₀))⁻¹ • ψ' with hψdef
  have hψW : ∀ u ∈ vectorSpan ℝ X', ψ u = 0 := fun u hu => by
    rw [hψdef, LinearMap.smul_apply, hψ'W u hu, smul_zero]
  have hψv : ψ (x - x₀) = 1 := by
    rw [hψdef, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hψ'ne]
  have hψd : ∀ y ∈ X', ψ (y - x) = -1 := by
    intro y hy
    have hyx₀ : y - x₀ ∈ vectorSpan ℝ X' := by
      simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hy hx₀
    have : y - x = (y - x₀) - (x - x₀) := by abel
    rw [this, map_sub, hψv, hψW _ hyx₀, zero_sub]
  let l : E →₀ ℝ := -(Finsupp.mapRange ψ ψ.map_zero f)
  have hlapp : ∀ z, l z = -ψ (f z) := fun z => by simp [l]
  have hfs := (mem_eqLoads_iff.1 hf).1
  have hl : ↑l.support ⊆ insert x X' := fun z hz => hfs <|
    Finsupp.support_mapRange (by simpa only [l, Finsupp.support_neg, Finset.mem_coe] using hz)
  refine ⟨l, hl, ?_⟩
  set g := f - coneLoad x l with hg
  have hgE : g ∈ eqLoads (insert x X') := sub_mem hf (coneLoad_mem_eqLoads hx hl)
  have hga : ∀ z, z ≠ x → ψ (g z) = 0 := by
    intro z hz
    rw [hg, Finsupp.sub_apply, coneLoad_apply]
    simp only [hz, ↓reduceIte, add_zero]
    rw [map_sub, map_smul, hlapp, smul_eq_mul]
    by_cases hzX : z ∈ X'
    · rw [hψd z hzX]
      ring
    · have : f z = 0 := by
        by_contra hne
        rcases hfs (Finsupp.mem_support_iff.2 hne) with rfl | h
        · exact hz rfl
        · exact hzX h
      simp [this]
  have hforce := (mem_eqLoads_iff.1 hgE).2.2.1
  have hgx : ψ (g x) = 0 := by
    have h1 : ψ (g.sum fun _ v => v) = 0 := by rw [hforce, map_zero]
    rw [map_finsuppSum, Finsupp.sum, Finset.sum_eq_single x] at h1
    · exact h1
    · exact fun b _ hb => hga b hb
    · exact fun hxs => by rw [Finsupp.notMem_support_iff.1 hxs, map_zero]
  have hga' : ∀ z, ψ (g z) = 0 := fun z => if hz : z = x then hz ▸ hgx else hga z hz
  have hgW : ∀ z, g z ∈ vectorSpan ℝ X' := by
    intro z
    have h1 := (mem_eqLoads_iff.1 hgE).2.1 z
    rw [vectorSpan_insert_eq_sup hx₀, Submodule.mem_sup] at h1
    obtain ⟨a, ha, b, hb, hab⟩ := h1
    rw [Submodule.mem_span_singleton] at ha
    obtain ⟨t, rfl⟩ := ha
    have h2 := hga' z
    rw [← hab, map_add, map_smul, hψv, hψW b hb] at h2
    rw [← hab, show t = 0 by simpa using h2, zero_smul, zero_add]
    exact hb
  have hgx0 : g x = 0 := by
    by_contra hxs'
    have hxs : x ∈ g.support := Finsupp.mem_support_iff.2 hxs'
    have hm := (mem_eqLoads_iff.1 hgE).2.2.2
    refine hxs' ((Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun φ => ?_)
    have h := hm φ ψ
    have hterm : ∀ z ∈ g.support, φ z * ψ (g z) - ψ z * φ (g z) =
        -((ψ x - 1) * φ (g z)) - if z = x then φ (g z) else 0 := by
      intro z hz
      rw [hga' z, mul_zero, zero_sub]
      by_cases hzx : z = x
      · subst hzx
        simp only [↓reduceIte]
        ring
      · have hzX : z ∈ X' := ((mem_eqLoads_iff.1 hgE).1 hz).resolve_left hzx
        have : ψ z = ψ x - 1 := by linarith [map_sub ψ z x ▸ hψd z hzX]
        simp [hzx, this]
    have hsumφ : ∑ z ∈ g.support, φ (g z) = 0 := by
      simpa [Finsupp.sum, map_finsuppSum] using congrArg φ hforce
    rw [Finsupp.sum, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum, Finset.sum_ite_eq', hsumφ] at h
    simpa [hxs] using h
  exact mem_eqLoads_of_apply_eq_zero hgE hgx0 hgW

/-- Reduction of an equilibrium load on `insert x X'` by a cone load with apex `x ∉ X'`: for
every `f ∈ Eq(insert x X')` there are coefficients `l` supported on `insert x X'` such that
`f - ∑ l_y ρ_{y,x} ∈ Eq(X')`. -/
theorem exists_cone_decomp {X' : Set E} {x : E} (hx : x ∉ X') {f : E →₀ E}
    (hf : f ∈ eqLoads (insert x X')) :
    ∃ l : E →₀ ℝ, ↑l.support ⊆ insert x X' ∧ f - coneLoad x l ∈ eqLoads X' := by
  by_cases hA : x ∈ affineSpan ℝ X'
  · exact exists_cone_decomp_of_mem_affineSpan hx hA hf
  · rcases X'.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact ⟨0, by simp, by simp_all [eqLoads_singleton, coneLoad]⟩
    · exact exists_cone_decomp_of_notMem_affineSpan hx hx₀ hA hf

/-! ### The rowspace of the complete framework -/

/-- The rowspace of the complete framework on a finite `X` is the space `Eq(X)` of equilibrium
loads. -/
theorem rowspace_completeBars {X : Set E} (hX : X.Finite) :
    rowspace (completeBars X) = eqLoads X := by
  refine le_antisymm (rowspace_completeBars_le X) ?_
  induction X, hX using Set.Finite.induction_on with
  | empty => simp [eqLoads_empty]
  | @insert x X' hx hX' ih =>
    intro f hf
    obtain ⟨l, hl, hfl⟩ := exists_cone_decomp hx hf
    have h1 := rowspace_mono (completeBars_mono (Set.subset_insert x X')) (ih hfl)
    have h2 := span_cone_le_rowspace hx (coneLoad_mem_span hl)
    simpa using add_mem h1 h2

/-- `Eq(X)` is finite-dimensional for finite `X`. -/
theorem finiteDimensional_eqLoads {X : Set E} (hX : X.Finite) :
    FiniteDimensional ℝ (eqLoads X) := by
  have hB : (completeBars X).Finite :=
    (hX.image2 (fun a b => s(a, b)) hX).subset (by
      rintro _ ⟨a, ha, b, hb, -, rfl⟩
      exact ⟨a, ha, b, hb, rfl⟩)
  rw [← rowspace_completeBars hX]
  exact FiniteDimensional.span_of_finite ℝ (hB.image _)

/-! ### The dimension of `Eq(X)` -/

/-- Rank-nullity for a linear map restricted to a finite-dimensional submodule `M`. -/
private theorem finrank_eq_finrank_map_add_finrank_inf_ker {V W : Type*} [AddCommGroup V]
    [Module ℝ V] [AddCommGroup W] [Module ℝ W] (M : Submodule ℝ V) (f : V →ₗ[ℝ] W)
    [FiniteDimensional ℝ M] :
    finrank ℝ M = finrank ℝ (M.map f) + finrank ℝ ↥(M ⊓ LinearMap.ker f) := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict M)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq M, Submodule.map_comap_subtype] at h
  exact h.symm

/-- If `x ∉ aff X'` and `X'` is finite and nonempty, adding `x` raises `dim W` by one. -/
private theorem finrank_vectorSpan_insert_of_notMem {X' : Set E} {x x₀ : E} (hX' : X'.Finite)
    (hx₀ : x₀ ∈ X') (hA : x ∉ affineSpan ℝ X') :
    finrank ℝ (vectorSpan ℝ (insert x X')) = finrank ℝ (vectorSpan ℝ X') + 1 := by
  have hv0 := sub_notMem_vectorSpan_of_notMem_affineSpan hx₀ hA
  have : FiniteDimensional ℝ (vectorSpan ℝ X') := finiteDimensional_vectorSpan_of_finite ℝ hX'
  have hinf : Submodule.span ℝ {x - x₀} ⊓ vectorSpan ℝ X' = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun u hu => ?_
    obtain ⟨hu1, hu2⟩ := hu
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hu1
    by_cases ht : t = 0
    · rw [ht, zero_smul]
    · exact absurd (by simpa [smul_smul, inv_mul_cancel₀ ht] using
        Submodule.smul_mem _ t⁻¹ hu2) hv0
  have h := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ {x - x₀})
    (vectorSpan ℝ X')
  have hne : x - x₀ ≠ 0 := fun h => hv0 (by rw [h]; exact zero_mem _)
  rw [hinf, finrank_bot, finrank_span_singleton hne] at h
  rw [vectorSpan_insert_eq_sup hx₀]
  omega

/-- The number of cone rows over `X'` with apex `x ∉ aff X'`: the rows `ρ_{y,x}`, `y ∈ X'`,
span a space of dimension `|X'|` modulo `Row(K_{X'})`, which is `Eq(X')`. -/
private theorem finrank_eqLoads_insert_of_notMem {X' : Set E} {x : E} (hX' : X'.Finite)
    (hx : x ∉ X') (hA : x ∉ affineSpan ℝ X') :
    finrank ℝ (eqLoads (insert x X')) = finrank ℝ (eqLoads X') + X'.ncard := by
  classical
  have := finiteDimensional_eqLoads (hX'.insert x)
  have := hX'.fintype
  set q := (rowspace (completeBars X')).mkQ
  have hker : eqLoads (insert x X') ⊓ LinearMap.ker q = eqLoads X' := by
    rw [Submodule.ker_mkQ, rowspace_completeBars hX']
    exact inf_eq_right.2 (eqLoads_mono (Set.subset_insert x X'))
  have hspan : Submodule.span ℝ (Set.range fun y : X' => barRow s((y : E), x)) ≤
      eqLoads (insert x X') :=
    (span_cone_le_rowspace hx).trans (rowspace_completeBars_le _)
  have hmap : (eqLoads (insert x X')).map q =
      Submodule.span ℝ (Set.range fun y : X' => q (barRow s((y : E), x))) := by
    rw [Set.range_comp' q, ← Submodule.map_span]
    refine le_antisymm ?_ (Submodule.map_mono hspan)
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨l, hl, hfl⟩ := exists_cone_decomp hx hf
    refine ⟨coneLoad x l, coneLoad_mem_span hl, ?_⟩
    have : q (f - coneLoad x l) = 0 := by
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ, rowspace_completeBars hX']
      exact hfl
    rw [map_sub, sub_eq_zero] at this
    exact this.symm
  have hli := linearIndependent_barRow_cone hA (B := completeBars X') fun e he _ _ _ _ hz' =>
    mem_of_mem_completeBars he hz'
  rw [finrank_eq_finrank_map_add_finrank_inf_ker _ q, hker, hmap, finrank_span_eq_card hli,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, add_comm]

/-- If `x ∈ aff X'`, adding `x` raises `dim Eq` by `dim W_{X'}`: evaluation at `x` maps
`Eq(insert x X')` onto `W_{X'}` with kernel `Eq(X')`. -/
private theorem finrank_eqLoads_insert_of_mem_affineSpan {X' : Set E} {x : E} (hX' : X'.Finite)
    (hx : x ∉ X') (hA : x ∈ affineSpan ℝ X') :
    finrank ℝ (eqLoads (insert x X')) = finrank ℝ (vectorSpan ℝ X') + finrank ℝ (eqLoads X') := by
  have := finiteDimensional_eqLoads (hX'.insert x)
  have hvec := vectorSpan_insert_eq_vectorSpan hA
  have hker : eqLoads (insert x X') ⊓ LinearMap.ker (Finsupp.lapply x : (E →₀ E) →ₗ[ℝ] E) =
      eqLoads X' := by
    refine le_antisymm ?_ fun f hf => ⟨eqLoads_mono (Set.subset_insert x X') hf, ?_⟩
    · rintro f ⟨hf, hf0⟩
      exact mem_eqLoads_of_apply_eq_zero hf hf0 fun z => hvec ▸ (mem_eqLoads_iff.1 hf).2.1 z
    · change f x = 0
      exact Finsupp.notMem_support_iff.1 fun h => hx ((mem_eqLoads_iff.1 hf).1 h)
  have hmap : (eqLoads (insert x X')).map (Finsupp.lapply x) = vectorSpan ℝ X' := by
    refine le_antisymm ?_ fun v hv => ?_
    · rintro _ ⟨f, hf, rfl⟩
      exact hvec ▸ (mem_eqLoads_iff.1 hf).2.1 x
    · obtain ⟨l, hl, hlx⟩ := exists_coneLoad_apply_self (hvec ▸ hv)
      exact ⟨coneLoad x l, coneLoad_mem_eqLoads hx hl, hlx⟩
  rw [finrank_eq_finrank_map_add_finrank_inf_ker _ (Finsupp.lapply x), hker, hmap]

/-- `dim Eq(X) + C(k+1, 2) = k n` for finite `X` with `k = dim W_X` and `n = |X|`, that is
`dim Eq(X) = k n - C(k+1, 2)` without natural-number subtraction. -/
theorem finrank_eqLoads_add_choose {X : Set E} (hX : X.Finite) :
    finrank ℝ (eqLoads X) + (finrank ℝ (vectorSpan ℝ X) + 1).choose 2 =
      finrank ℝ (vectorSpan ℝ X) * X.ncard := by
  induction X, hX using Set.Finite.induction_on with
  | empty =>
    rw [eqLoads_empty, vectorSpan_empty]
    simp
  | @insert x X' hx hX' ih =>
    rw [Set.ncard_insert_of_notMem hx hX']
    by_cases hA : x ∈ affineSpan ℝ X'
    · rw [finrank_eqLoads_insert_of_mem_affineSpan hX' hx hA, vectorSpan_insert_eq_vectorSpan hA,
        Nat.mul_succ]
      omega
    · rcases X'.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
      · rw [insert_empty_eq, eqLoads_singleton, vectorSpan_singleton]
        simp
      · rw [finrank_eqLoads_insert_of_notMem hX' hx hA,
          finrank_vectorSpan_insert_of_notMem hX' hx₀ hA]
        have h2 : ∀ k : ℕ, (k + 1 + 1).choose 2 = (k + 1) + (k + 1).choose 2 := fun k => by
          rw [Nat.choose_succ_succ' (k + 1) 1, Nat.choose_one_right]
        rw [h2]
        nlinarith [ih]

end KalaiD5
