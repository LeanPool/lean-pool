/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Rigidity.DehnCount
public import LeanPool.KalaiD5.Rigidity.LocalSign
public import LeanPool.KalaiD5.Rigidity.VertexDeletionStress
public import LeanPool.KalaiD5.Rigidity.VertexLink

/-!
# The local sign lemma at a non-flat vertex of a three-polytope

* `stress_equilibrium_at_vertex`: if the bars of `B` at `x` are exactly `s(x, b i)`, each once,
  then a stress `ω` of `B` satisfies `∑ i, ω s(x, b i) • (b i - x) = 0`.
* `PolytopeSet.four_le_ncard_changingCorners`: for a `3`-polytope `X` with an
  apex choice, a stress `ω` of `B_X`, a vertex `x` that is not flat for `ω` (the negation of the
  hypothesis `hflat` of `PolytopeSet.exists_apexChoice_stressSpace_ne_bot_of_flat`) and a labelling
  `c` of the bars that is `[0 < ω e]` on the stressed bars, at least four fan triangles `t ∋ x`
  have a corner at `x` whose two bars get different labels. The set counted is syntactically the
  one summed in `PolytopeSet.finsum_changingCorners_add_eight_le`.

Proof. Apply `four_le_cyclicSignChanges` to the cyclic link
`b 0, …, b (m + 2)` of `x` (`PolytopeSet.exists_cyclic_link_of_mem_extremePoints`, the vertex-link
lemma) with `r i = b i - x`, `c i = ω s(x, b i)`, `s i = c s(x, b i)` and the faces
`{i | b i ∈ C}` for the `2`-faces `C ∋ x`; then count the changing indices as changing corners via
the injection `i ↦ {x, b i, b (i + 1)}` into the fan triangles at `x`.
-/

@[expose] public section

open Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Equilibrium at a vertex.** If the bars of `B` containing `x` are the `s(x, b i)`, each once
(`b` injective, `b i ≠ x`), then for every stress `ω` of `B` we have
`∑ i, ω s(x, b i) • (b i - x) = 0`: this is the equilibrium equation of the stress at `x`. -/
theorem stress_equilibrium_at_vertex {B : Set (Sym2 E)} {ω : B →₀ ℝ}
    (hω : ω ∈ stressSpace B) {x : E} {n : ℕ} (b : Fin n → E) (hinj : Function.Injective b)
    (hbx : ∀ i, b i ≠ x) (hmem : ∀ i, s(x, b i) ∈ B)
    (hcover : ∀ e ∈ B, x ∈ e → ∃ i, e = s(x, b i)) :
    ∑ i, ω ⟨s(x, b i), hmem i⟩ • (b i - x) = 0 := by
  classical
  let φ : Fin n → B := fun i ↦ ⟨s(x, b i), hmem i⟩
  have hφ : Function.Injective φ := fun i j h ↦
    hinj (Sym2.congr_right.1 (congrArg Subtype.val h))
  have h0 := congrArg (fun f : E →₀ E ↦ f x) (LinearMap.mem_ker.1 hω)
  simp only [equilibriumMap, Finsupp.linearCombination_apply, Finsupp.sum_apply,
    smul_apply, FunLike.coe_zero, Pi.zero_apply] at h0
  have hsum : ∑ e ∈ ω.support, ω e • barRow (e : Sym2 E) x =
      ∑ i, ω (φ i) • barRow (φ i : Sym2 E) x := by
    calc ∑ e ∈ ω.support, ω e • barRow (e : Sym2 E) x
        = ∑ e ∈ ω.support ∪ Finset.univ.image φ, ω e • barRow (e : Sym2 E) x := by
          refine Finset.sum_subset (Finset.subset_union_left (s₂ := Finset.univ.image φ))
            fun e _ he ↦ ?_
          rw [Finsupp.notMem_support_iff.1 he, zero_smul]
      _ = ∑ e ∈ Finset.univ.image φ, ω e • barRow (e : Sym2 E) x := by
          refine (Finset.sum_subset (Finset.subset_union_right (s₁ := ω.support))
            fun e _ he ↦ ?_).symm
          by_cases hxe : x ∈ (e : Sym2 E)
          · obtain ⟨i, hi⟩ := hcover e e.property hxe
            exact absurd (Finset.mem_image.2 ⟨i, Finset.mem_univ _, Subtype.ext hi.symm⟩) he
          · rw [barRow_apply_of_notMem hxe, smul_zero]
      _ = ∑ i, ω (φ i) • barRow (φ i : Sym2 E) x := Finset.sum_image fun i _ j _ h ↦ hφ h
  rw [Finsupp.sum, hsum] at h0
  have hrow : ∀ i, barRow (φ i : Sym2 E) x = x - b i := fun i ↦ by
    simp only [φ, barRow_mk, add_apply, Finsupp.single_apply, ite_true, (hbx i).symm,
      ite_false, add_zero]
  simp only [hrow] at h0
  rw [← neg_eq_zero, ← h0, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← smul_neg, neg_sub]

/-- For distinct extreme points `x, y, z` of a set `P`, the directions `y - x` and `z - x` are
linearly independent: no three vertices are collinear. -/
theorem linearIndependent_pair_sub_of_mem_extremePoints {P : Set E} {x y z : E}
    (hx : x ∈ Set.extremePoints ℝ P) (hy : y ∈ Set.extremePoints ℝ P)
    (hz : z ∈ Set.extremePoints ℝ P) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    LinearIndependent ℝ ![y - x, z - x] := by
  have hind : AffineIndependent ℝ ![y, z, x] :=
    affineIndependent_iff_not_collinear_set.2
      (not_collinear_of_mem_extremePoints hy hz hx hyz hxy.symm hxz.symm)
  rw [LinearIndependent.pair_iff]
  intro α β h
  have key := affineIndependent_iff.1 hind Finset.univ ![α, β, -(α + β)]
    (by simp [Fin.sum_univ_three]) (by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rw [← h]
      simp only [smul_sub, add_smul, neg_smul]
      abel)
  exact ⟨key 0 (Finset.mem_univ _), key 1 (Finset.mem_univ _)⟩

open Classical in
/-- **The local sign lemma**. Let `X` be a polytope of dimension `3` with an
apex choice `a`, `ω` a stress of the triangulated two-skeleton `B_X`, and `x` a vertex of `X` that
is not flat for `ω` (flatness: no `2`-face `C ∋ x` contains both endpoints of every
stressed bar at `x`; this is the negation of the hypothesis `hflat` of
`PolytopeSet.exists_apexChoice_stressSpace_ne_bot_of_flat`). Let `c` label the bars so that
`c e = [0 < ω e]` for every stressed bar `e`. Then at least four fan triangles `t ∋ x` have a
corner at `x` whose two bars get different labels. -/
theorem PolytopeSet.four_le_ncard_changingCorners {X : Set E} (hX : PolytopeSet X)
    (h3 : Module.finrank ℝ (vectorSpan ℝ X) = 3) (a : ApexChoice X)
    {ω : ↥(twoSkeleton X a) →₀ ℝ} (hω : ω ∈ stressSpace (twoSkeleton X a)) {x : E}
    (hx : x ∈ Set.extremePoints ℝ X)
    (hnf : ¬ ∃ C : Face X, C.rank = 3 ∧ x ∈ (C : Set E) ∧
      ∀ e : ↥(twoSkeleton X a), ω e ≠ 0 → x ∈ (e : Sym2 E) → ∀ z ∈ (e : Sym2 E), z ∈ (C : Set E))
    (c : Sym2 E → Bool) (hc : ∀ e : ↥(twoSkeleton X a), ω e ≠ 0 → c e = decide (0 < ω e)) :
    4 ≤ {t : Finset E | t ∈ fanTriangles X a ∧ ∃ y z, y ≠ x ∧ z ≠ x ∧ t = {x, y, z} ∧
      c s(x, y) ≠ c s(x, z)}.ncard := by
  obtain ⟨m, b, hinj, hbar, hfan, huniq, Ω, hΩ⟩ :=
    hX.exists_cyclic_link_of_mem_extremePoints h3 a hx
  have hmem : ∀ i, s(x, b i) ∈ twoSkeleton X a := fun i ↦ (hbar _).2 ⟨i, rfl⟩
  have hbx : ∀ i, b i ≠ x := fun i h ↦
    not_isDiag_of_mem_twoSkeleton (hmem i) (Sym2.mk_isDiag_iff.2 h.symm)
  have hbV : ∀ i, b i ∈ Set.extremePoints ℝ X := fun i ↦
    mem_extremePoints_of_mem_twoSkeleton (hmem i) (Sym2.mem_mk_right _ _)
  have hcover : ∀ e ∈ twoSkeleton X a, x ∈ e → ∃ i, e = s(x, b i) := by
    intro e he hxe
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hxe
    obtain ⟨i, hi⟩ := (hbar y).1 he
    exact ⟨i, by rw [hi]⟩
  -- The faces through `x`, as index sets.
  let faces : Set (Set (Fin (m + 3))) :=
    {F | ∃ C : Face X, C.rank = 3 ∧ x ∈ (C : Set E) ∧ F = {i | b i ∈ (C : Set E)}}
  have hpos : ∀ i j k : Fin (m + 3), i < j → j < k →
      0 ≤ Ω ![b i - x, b j - x, b k - x] ∧ (Ω ![b i - x, b j - x, b k - x] = 0 →
        ∃ F ∈ faces, i ∈ F ∧ j ∈ F ∧ k ∈ F) := fun i j k hij hjk ↦ by
    obtain ⟨h0, h1⟩ := hΩ i j k hij hjk
    refine ⟨h0, fun h ↦ ?_⟩
    obtain ⟨C, hC, hxC, hi, hj, hk⟩ := h1 h
    exact ⟨_, ⟨C, hC, hxC, rfl⟩, hi, hj, hk⟩
  have hind : ∀ i j, i ≠ j → LinearIndependent ℝ ![b i - x, b j - x] := fun i j hij ↦
    linearIndependent_pair_sub_of_mem_extremePoints hx (hbV i) (hbV j) (hbx i).symm
      (hbx j).symm (hinj.ne hij)
  have hface : ∀ F ∈ faces, ∀ G ∈ faces, ∀ i j, i ≠ j → i ∈ F → j ∈ F → i ∈ G → j ∈ G → F = G := by
    rintro _ ⟨C, hC, hxC, rfl⟩ _ ⟨C', hC', hxC', rfl⟩ i j hij hiC hjC hiC' hjC'
    rw [Face.eq_of_three_vertices_mem hX hC hC' hx (hbV i) (hbV j) (hbx i).symm (hbx j).symm
      (hinj.ne hij) hxC hiC hjC hxC' hiC' hjC']
  have hcons : ∀ i : Fin (m + 3), ∃ F ∈ faces, i ∈ F ∧ i + 1 ∈ F := by
    intro i
    obtain ⟨C, hC, y, z, hy, hz, -, hay, haz, ht⟩ := hfan i
    have hsub : ∀ u ∈ ({x, b i, b (i + 1)} : Finset E), u ∈ (C : Set E) := by
      intro u hu
      rw [ht] at hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact (a.apex_mem C hC).1
      · exact hy
      · exact hz
    exact ⟨_, ⟨C, hC, hsub x (by simp), rfl⟩, hsub _ (by simp), hsub _ (by simp)⟩
  have hnotflat : ¬ ∃ F ∈ faces, ∀ i, ω ⟨s(x, b i), hmem i⟩ ≠ 0 → i ∈ F := by
    rintro ⟨_, ⟨C, hC, hxC, rfl⟩, hF⟩
    refine hnf ⟨C, hC, hxC, fun e he hxe z hz ↦ ?_⟩
    obtain ⟨i, hi⟩ := hcover e e.property hxe
    have hei : e = ⟨s(x, b i), hmem i⟩ := Subtype.ext hi
    rw [hei] at he
    have hbi : b i ∈ (C : Set E) := hF i he
    rw [hi, Sym2.mem_iff] at hz
    rcases hz with rfl | rfl
    · exact hxC
    · exact hbi
  have hcore := four_le_cyclicSignChanges (r := fun i ↦ b i - x)
    (c := fun i ↦ ω ⟨s(x, b i), hmem i⟩)
    (stress_equilibrium_at_vertex hω b hinj hbx hmem hcover) Ω faces hpos hind hface hcons
    hnotflat (fun i ↦ c s(x, b i)) fun i hi ↦ hc ⟨s(x, b i), hmem i⟩ hi
  -- Count the changing indices as changing corners.
  refine hcore.trans ?_
  rw [cyclicSignChanges, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun i ↦ ({x, b i, b (i + 1)} : Finset E)) ?_ ?_
    (hX.finite_fanTriangles a |>.subset ?_)
  · intro i hi
    exact ⟨hfan i, b i, b (i + 1), hbx i, hbx _, rfl, by simpa using hi⟩
  · intro i _ j _ hij
    exact (huniq _ (hfan i) (by simp)).unique rfl hij
  · exact fun t ht ↦ ht.1

end KalaiD5
