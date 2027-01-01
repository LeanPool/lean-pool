/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import LeanPool.KalaiD5.Rigidity.Framework

/-!
# Linear algebra of bar frameworks

Rows are equilibrium loads (`barRow_mem_eqLoads`, `rowspace_le_eqLoads`); rank-nullity for the
equilibrium map gives `dim S(B) + dim Row(B) = |B|`; the rows of the edges of an affinely
independent family are linearly independent (simplices are isostatic); and the stresses of a
subframework `B' ⊆ B` are the stresses of `B` supported on `B'`, via extension by zero. The
injectivity of extension by zero is mathlib's `Finsupp.mapDomain_injective` applied to
`Set.inclusion_injective`.

Everything here is general linear algebra, with no reference to dimension five.
-/

@[expose] public section

open Module

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### Rows are equilibrium loads -/

/-- The row of a bar with both endpoints in `X` is an equilibrium load on `X`; `x ≠ y` is not needed
since `barRow s(x, x) = 0`. -/
theorem barRow_mem_eqLoads {X : Set E} {x y : E} (hx : x ∈ X) (hy : y ∈ X) :
    barRow s(x, y) ∈ eqLoads X := by
  classical
  have hxy : x - y ∈ vectorSpan ℝ X := vsub_mem_vectorSpan ℝ hx hy
  have hyx : y - x ∈ vectorSpan ℝ X := vsub_mem_vectorSpan ℝ hy hx
  rw [barRow_mk, mem_eqLoads_iff]
  refine ⟨?_, fun z => ?_, ?_, fun φ ψ => ?_⟩
  · intro z hz
    have := Finsupp.support_add hz
    simp only [Finset.mem_union] at this
    rcases this with h | h
    · rw [Finsupp.mem_support_iff, Finsupp.single_apply] at h
      split_ifs at h with h'
      · exact h' ▸ hx
      · exact absurd rfl h
    · rw [Finsupp.mem_support_iff, Finsupp.single_apply] at h
      split_ifs at h with h'
      · exact h' ▸ hy
      · exact absurd rfl h
  · rw [add_apply, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs
    · exact add_mem hxy hyx
    · simpa using hxy
    · simpa using hyx
    · simp
  · rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
      Finsupp.sum_single_index rfl]
    abel
  · rw [Finsupp.sum_add_index' (fun _ => by simp) (fun a b c => by simp only [map_add]; ring),
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    simp only [map_sub]
    ring

/-- The rowspace of a framework with all vertices in `X` lies in the equilibrium loads on `X`. -/
theorem rowspace_le_eqLoads {B : Set (Sym2 E)} {X : Set E} (h : ∀ e ∈ B, ∀ z ∈ e, z ∈ X) :
    rowspace B ≤ eqLoads X := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨e, he, rfl⟩
  induction e using Sym2.ind with
  | mk x y =>
    exact barRow_mem_eqLoads (h _ he x (Sym2.mem_mk_left x y)) (h _ he y (Sym2.mem_mk_right x y))

/-! ### Stress rank-nullity -/

/-- Stress dimension by rank and nullity:
`dim S(B) + dim Row(B) = |B|` for a finite framework. -/
theorem finrank_stressSpace_add_finrank_rowspace {B : Set (Sym2 E)} (hB : B.Finite) :
    Module.finrank ℝ (stressSpace B) + Module.finrank ℝ (rowspace B) = B.ncard := by
  have := hB.fintype
  have h := LinearMap.finrank_range_add_finrank_ker (equilibriumMap B)
  have hc : Fintype.card B = B.ncard := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  rw [range_equilibriumMap, Module.finrank_finsupp_self, hc] at h
  rw [stressSpace]
  omega

/-! ### Simplices are isostatic -/

omit [Module ℝ E] in
/-- The row of `s(x a, x b)` evaluated at the point `x i`, for injective `x`. -/
private theorem barRow_apply_point {ι : Type*} [DecidableEq ι] {x : ι → E}
    (hx : Function.Injective x) (a b i : ι) :
    barRow s(x a, x b) (x i) =
      (if i = a then x a - x b else 0) + (if i = b then x b - x a else 0) := by
  classical
  rw [barRow_mk, add_apply, Finsupp.single_apply, Finsupp.single_apply]
  simp only [hx.eq_iff, eq_comm]

/-- The coefficient of the bar `{i, j}` in a combination of the rows of the pairs `p.1 < p.2`. -/
private theorem sum_ite_pairs {n : ℕ} (g : {p : Fin n × Fin n // p.1 < p.2} → ℝ) (i j : Fin n) :
    (∑ p, if (p.val.1 = i ∧ p.val.2 = j) ∨ (p.val.1 = j ∧ p.val.2 = i) then g p else 0) =
      if h : i < j then g ⟨(i, j), h⟩ else if h : j < i then g ⟨(j, i), h⟩ else 0 := by
  split_ifs with h1 h2
  · rw [Finset.sum_eq_single ⟨(i, j), h1⟩]
    · simp
    · rintro ⟨⟨a, b⟩, hp⟩ - hne
      dsimp only
      refine ite_eq_right_iff.2 ?_
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact (hne rfl).elim
      · exact absurd (h1.trans hp) (lt_irrefl _)
    · simp
  · rw [Finset.sum_eq_single ⟨(j, i), h2⟩]
    · simp
    · rintro ⟨⟨a, b⟩, hp⟩ - hne
      dsimp only
      refine ite_eq_right_iff.2 ?_
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact absurd (h2.trans hp) (lt_irrefl _)
      · exact (hne rfl).elim
    · simp
  · refine Finset.sum_eq_zero fun p _ => ?_
    refine ite_eq_right_iff.2 ?_
    rintro (⟨h3, h4⟩ | ⟨h3, h4⟩)
    · exact absurd (h3 ▸ h4 ▸ p.property) h1
    · exact absurd (h3 ▸ h4 ▸ p.property) h2

/-- The rows of the edges of an affinely independent family are linearly independent. -/
theorem linearIndependent_barRow_of_affineIndependent {k : ℕ} {x : Fin (k + 1) → E}
    (hx : AffineIndependent ℝ x) :
    LinearIndependent ℝ
      (fun p : {p : Fin (k + 1) × Fin (k + 1) // p.1 < p.2} => barRow s(x p.val.1, x p.val.2)) := by
  classical
  have hinj : Function.Injective x := hx.injective
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let c : Fin (k + 1) → Fin (k + 1) → ℝ := fun i j =>
    if h : i < j then g ⟨(i, j), h⟩ else if h : j < i then g ⟨(j, i), h⟩ else 0
  have hterm : ∀ (i : Fin (k + 1)) (p : {p : Fin (k + 1) × Fin (k + 1) // p.1 < p.2}),
      g p • ((if i = p.val.1 then x p.val.1 - x p.val.2 else 0) +
        (if i = p.val.2 then x p.val.2 - x p.val.1 else 0)) =
      ∑ j, (if (p.val.1 = i ∧ p.val.2 = j) ∨ (p.val.1 = j ∧ p.val.2 = i) then g p else 0) •
        (x i - x j) := by
    rintro i ⟨⟨a, b⟩, hab⟩
    simp only
    have hne : a ≠ b := hab.ne
    have : ∀ j, ((if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then g ⟨(a, b), hab⟩ else 0) • (x i - x j)) =
        (if a = i ∧ b = j then g ⟨(a, b), hab⟩ • (x i - x j) else 0) +
        (if a = j ∧ b = i then g ⟨(a, b), hab⟩ • (x i - x j) else 0) := by
      intro j
      by_cases h1 : a = i ∧ b = j
      · obtain ⟨rfl, rfl⟩ := h1
        simp [hne, hne.symm]
      · by_cases h2 : a = j ∧ b = i
        · obtain ⟨rfl, rfl⟩ := h2
          simp [hne, hne.symm]
        · simp [h1, h2]
    simp only [this, Finset.sum_add_distrib]
    have e1 : (∑ j, if a = i ∧ b = j then g ⟨(a, b), hab⟩ • (x i - x j) else 0) =
        if i = a then g ⟨(a, b), hab⟩ • (x a - x b) else 0 := by
      by_cases h : a = i
      · subst h
        simp
      · simp [h, Ne.symm h]
    have e2 : (∑ j, if a = j ∧ b = i then g ⟨(a, b), hab⟩ • (x i - x j) else 0) =
        if i = b then g ⟨(a, b), hab⟩ • (x b - x a) else 0 := by
      by_cases h : b = i
      · subst h
        simp
      · simp [h, Ne.symm h]
    rw [e1, e2, smul_add]
    simp only [smul_ite, smul_zero]
  have hsum : ∀ i, ∑ j, c i j • (x i - x j) = 0 := by
    intro i
    have h1 := congrArg (fun f : E →₀ E => f (x i)) hg
    simp only [sum_apply, smul_apply, FunLike.coe_zero, Pi.zero_apply,
      barRow_apply_point hinj, hterm] at h1
    rw [Finset.sum_comm] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_smul, sum_ite_pairs]
  have hc0 : ∀ i j, j ≠ i → c i j = 0 := by
    intro i j hji
    have h0 : ∑ l, (c i l - if l = i then ∑ m, c i m else 0) = 0 := by
      rw [Finset.sum_sub_distrib]
      simp
    have h1 : ∑ l, (c i l - if l = i then ∑ m, c i m else 0) • x l = 0 := by
      have := hsum i
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul] at this
      simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      rw [sub_eq_zero] at this ⊢
      exact this.symm
    have := hx.eq_zero_of_sum_eq_zero h0 h1 j (Finset.mem_univ _)
    simpa [hji] using this
  intro ⟨⟨a, b⟩, hab⟩
  have := hc0 a b hab.ne'
  simpa [c, hab] using this

/-! ### Extension of stresses by zero -/

/-- Extension by zero commutes with the equilibrium maps. -/
theorem equilibriumMap_comp_lmapDomain_inclusion {B B' : Set (Sym2 E)} (h : B' ⊆ B) :
    equilibriumMap B ∘ₗ Finsupp.lmapDomain ℝ ℝ (Set.inclusion h) = equilibriumMap B' := by
  refine Finsupp.lhom_ext fun e a => ?_
  simp [equilibriumMap]

/-- Extension by zero maps the stresses of `B'` onto the stresses of `B` supported on `B'`
(the definition of the stress space, last sentence). Injectivity of the extension is
`Finsupp.mapDomain_injective` with `Set.inclusion_injective`. -/
theorem map_stressSpace_inclusion {B B' : Set (Sym2 E)} (h : B' ⊆ B) :
    (stressSpace B').map (Finsupp.lmapDomain ℝ ℝ (Set.inclusion h)) =
      stressSpace B ⊓ Finsupp.supported ℝ ℝ (Set.range (Set.inclusion h)) := by
  have hsupp : Finsupp.supported ℝ ℝ (Set.range (Set.inclusion h)) =
      (Finsupp.supported ℝ ℝ (Set.univ : Set B')).map
        (Finsupp.lmapDomain ℝ ℝ (Set.inclusion h)) := by
    rw [Finsupp.lmapDomain_supported, Set.image_univ]
  have key : ∀ ω' : B' →₀ ℝ, equilibriumMap B (Finsupp.lmapDomain ℝ ℝ (Set.inclusion h) ω') =
      equilibriumMap B' ω' := fun ω' => by
    rw [← LinearMap.comp_apply, equilibriumMap_comp_lmapDomain_inclusion]
  ext ω
  constructor
  · rintro ⟨ω', hω', rfl⟩
    refine ⟨?_, ?_⟩
    · exact (key ω').trans hω'
    · rw [hsupp]
      exact ⟨ω', (Finsupp.mem_supported ℝ ω').2 (Set.subset_univ _), rfl⟩
  · rintro ⟨h1, h2⟩
    rw [hsupp] at h2
    obtain ⟨ω', -, rfl⟩ := h2
    exact ⟨ω', (key ω').symm.trans h1, rfl⟩

end KalaiD5
