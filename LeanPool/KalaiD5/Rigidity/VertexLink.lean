/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.KalaiD5.Geometry.PolygonBoundary
public import LeanPool.KalaiD5.Rigidity.VertexBarCycle

/-!
# The cyclic link of a vertex of a three-polytope

* `exists_alternatingMap_wedge`: for a linear form `g` and an alternating bilinear form `A` on a
  real vector space `E`, the wedge `g ∧ A` is an alternating trilinear form, with
  `(g ∧ A)(u, v, w) = g u · A v w - g v · A u w + g w · A u v`.
* `PolytopeSet.exists_cyclic_link_of_mem_extremePoints`: the bars at a vertex `x` of a polytope
  `X` with three-dimensional vector span are listed cyclically as `b 0, …, b (m + 2)`; consecutive
  bars span exactly the fan triangles at `x`; and for `Ω = -(g ∧ A)` every increasing triple
  satisfies `Ω (b i - x, b j - x, b k - x) ≥ 0`, with equality only inside one 2-face through `x`.

Proof. Cut off `x` by a hyperplane `Π = {g = δ}` (`PolytopeSet.exists_cutting_functional`) and
take the cyclic bar list `b`, with the vertex figure listing `q`, the faces `C`, the form `A` and
the boundary positions `(σ, t)` of the crossing points `p j = x + τ j • (b j - x) ∈ Π`
(`PolytopeSet.exists_cyclic_barList`). As `g (p j - x) = δ - g x` for all `j`, multilinearity and
alternation give `Ω (p i - x, p j - x, p k - x) = (g x - δ) · A (p j - p i) (p k - p i)`
(`neg_wedge_sub_of_apply_eq`), and `Ω (b i - x, b j - x, b k - x)` is this number divided by
`τ i τ j τ k > 0`. Then `alt_nonneg_of_boundary_order` gives the sign. In the equality case,
`alt_eq_zero_iff_of_boundary_order` puts the three crossing points on one side
`[q s, q (s + 1)] = C s ∩ Π`. Each `b` lies on the line through `x ∈ C s` and its crossing point
`p ∈ C s`, and `b ∈ X`, so `b ∈ X ∩ aff (C s) = C s` (`IsFaceOf.eq_inter_affineSpan`).
-/

@[expose] public section

open Set

namespace KalaiD5

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-! ### The wedge of a linear form and an alternating bilinear form -/

/-- **The wedge `g ∧ A`.** For a linear form `g` and an alternating bilinear form `A` on `E`, the
map `(u, v, w) ↦ g u · A v w - g v · A u w + g w · A u v` is an alternating trilinear form. -/
theorem exists_alternatingMap_wedge (g : Module.Dual ℝ E) (A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hA : ∀ u, A u u = 0) :
    ∃ Ω : E [⋀^Fin 3]→ₗ[ℝ] ℝ, ∀ u v w, Ω ![u, v, w] = g u * A v w - g v * A u w + g w * A u v := by
  have hneg : ∀ u v, A v u = -A u v := fun u v ↦ (LinearMap.IsAlt.neg hA u v).symm
  let f : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 3 ↦ E) ℝ :=
    { toFun := fun v ↦ g (v 0) * A (v 1) (v 2) - g (v 1) * A (v 0) (v 2) + g (v 2) * A (v 0) (v 1)
      map_update_add' := by
        intro inst m i x y
        obtain rfl : inst = instDecidableEqFin 3 := Subsingleton.elim _ _
        fin_cases i <;> simp [Function.update_of_ne] <;> ring
      map_update_smul' := by
        intro inst m i c x
        obtain rfl : inst = instDecidableEqFin 3 := Subsingleton.elim _ _
        fin_cases i <;> simp [Function.update_of_ne] <;> ring }
  refine ⟨{ f with map_eq_zero_of_eq' := ?_ }, fun u v w ↦ rfl⟩
  intro v i j hij hne
  change g (v 0) * A (v 1) (v 2) - g (v 1) * A (v 0) (v 2) + g (v 2) * A (v 0) (v 1) = 0
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    ne_eq, not_true_eq_false] at hij hne ⊢
  all_goals rw [hij]; simp only [hA, hneg (v 0) (v 1), hneg (v 1) (v 2)]; ring

section Wedge

variable {g : Module.Dual ℝ E} {A : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {Ω : E [⋀^Fin 3]→ₗ[ℝ] ℝ}

/-- The wedge formula is homogeneous of degree one in each argument. -/
private lemma wedge_smul (hΩ : ∀ u v w, Ω ![u, v, w] = g u * A v w - g v * A u w + g w * A u v)
    (u v w : E) (τ τ' τ'' : ℝ) :
    Ω ![τ • u, τ' • v, τ'' • w] = τ * τ' * τ'' * Ω ![u, v, w] := by
  simp only [hΩ, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Step (6) of the proof of the vertex-link lemma: for `Ω = -(g ∧ A)` and three points `p, p', p''`
of the hyperplane `{g = δ}`, `Ω (p - x, p' - x, p'' - x) = (g x - δ) · A (p' - p) (p'' - p)`. -/
private lemma neg_wedge_sub_of_apply_eq (hA : ∀ u, A u u = 0)
    (hΩ : ∀ u v w, Ω ![u, v, w] = (-g) u * A v w - (-g) v * A u w + (-g) w * A u v)
    {δ : ℝ} (x : E) {p p' p'' : E} (hp : g p = δ) (hp' : g p' = δ) (hp'' : g p'' = δ) :
    Ω ![p - x, p' - x, p'' - x] = (g x - δ) * A (p' - p) (p'' - p) := by
  have hneg : ∀ u v, A v u = -A u v := fun u v ↦ (LinearMap.IsAlt.neg hA u v).symm
  have e₁ : p' - p = (p' - x) - (p - x) := by abel
  have e₂ : p'' - p = (p'' - x) - (p - x) := by abel
  have h₁ : g (p - x) = δ - g x := by rw [map_sub, hp]
  have h₂ : g (p' - x) = δ - g x := by rw [map_sub, hp']
  have h₃ : g (p'' - x) = δ - g x := by rw [map_sub, hp'']
  rw [hΩ, e₁, e₂]
  generalize p - x = u at *
  generalize p' - x = v at *
  generalize p'' - x = w at *
  simp only [LinearMap.neg_apply, h₁, h₂, h₃, map_sub, LinearMap.sub_apply, hA, hneg u v]
  ring

end Wedge

/-- A point `b` of `X` lies in a face `K ∋ x` of `X` as soon as some point `lineMap x b τ` with
`τ ≠ 0` does: `b` lies on the line through `x` and that point, so in `X ∩ aff K = K`. -/
private lemma mem_of_lineMap_mem {X K : Set E} (hX : PolytopeSet X) (hK : IsFaceOf K X)
    {x b : E} (hxK : x ∈ K) (hb : b ∈ X) {τ : ℝ} (hτ : τ ≠ 0)
    (h : AffineMap.lineMap x b τ ∈ K) : b ∈ K := by
  rw [hK.eq_inter_affineSpan hX]
  refine ⟨hb, ?_⟩
  have e : b = AffineMap.lineMap x (AffineMap.lineMap x b τ) τ⁻¹ := by
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right,
      smul_smul, inv_mul_cancel₀ hτ, one_smul, sub_add_cancel]
  rw [e]
  exact AffineMap.lineMap_mem _ (subset_affineSpan ℝ K hxK) (subset_affineSpan ℝ K h)

open Classical in
/-- **The vertex link.** Let `X` be a polytope with three-dimensional vector span, `a` an apex
choice and `x` a vertex of `X`. The other endpoints of the bars of the triangulated two-skeleton
at `x` are listed cyclically and without repetition as `b 0, …, b (m + 2)`; each
`{x, b i, b (i + 1)}` is a fan triangle, and every fan triangle containing `x` is one of them for
exactly one `i`. Moreover there is an alternating trilinear form `Ω` on `E` with
`Ω (b i - x, b j - x, b k - x) ≥ 0` for `i < j < k`, and equality only if `x, b i, b j, b k` lie in
a common 2-face of `X`.

Here `Ω = -(g ∧ A)`, for a functional `g` cutting off `x` at level `δ` and the alternating form `A`
that orders the vertex figure `X ∩ {g = δ}`. -/
theorem PolytopeSet.exists_cyclic_link_of_mem_extremePoints {X : Set E} (hX : PolytopeSet X)
    (h3 : Module.finrank ℝ (vectorSpan ℝ X) = 3) (a : ApexChoice X) {x : E}
    (hx : x ∈ Set.extremePoints ℝ X) :
    ∃ (m : ℕ) (b : Fin (m + 3) → E), Function.Injective b ∧
      (∀ y, s(x, y) ∈ twoSkeleton X a ↔ ∃ i, b i = y) ∧
      (∀ i, ({x, b i, b (i + 1)} : Finset E) ∈ fanTriangles X a) ∧
      (∀ t ∈ fanTriangles X a, x ∈ t → ∃! i, t = {x, b i, b (i + 1)}) ∧
      ∃ Ω : E [⋀^Fin 3]→ₗ[ℝ] ℝ, ∀ i j k : Fin (m + 3), i < j → j < k →
        0 ≤ Ω ![b i - x, b j - x, b k - x] ∧
        (Ω ![b i - x, b j - x, b k - x] = 0 → ∃ C : Face X, C.rank = 3 ∧
          x ∈ (C : Set E) ∧ b i ∈ (C : Set E) ∧ b j ∈ (C : Set E) ∧ b k ∈ (C : Set E)) := by
  -- (1)–(5) The cutting hyperplane and the cyclic bar list.
  obtain ⟨g, δ, hδ, hW⟩ := hX.exists_cutting_functional hx
  obtain ⟨m, b, hinj, hbar, hfan, huniq, n, q, C, A, σ, t, hA, hC, hpos, ht, hmono, hp⟩ :=
    hX.exists_cyclic_barList h3 a hx hδ hW
  -- (6) `Ω = -(g ∧ A)`.
  obtain ⟨Ω, hΩ⟩ := exists_alternatingMap_wedge (-g) A hA
  refine ⟨m, b, hinj, hbar, hfan, huniq, Ω, ?_⟩
  have hbv : ∀ j, b j ∈ Set.extremePoints ℝ X ∧ b j ≠ x := fun j ↦ by
    have hB := (hbar (b j)).2 ⟨j, rfl⟩
    exact ⟨mem_extremePoints_of_mem_twoSkeleton hB (Sym2.mem_mk_right _ _),
      fun h ↦ not_isDiag_of_mem_twoSkeleton hB (Sym2.mk_isDiag_iff.2 h.symm)⟩
  have hgb : ∀ j, g (b j) < δ := fun j ↦ hW _ (hbv j).1 (hbv j).2
  let τ : Fin (m + 3) → ℝ := fun j ↦ (g x - δ) / (g x - g (b j))
  let p : Fin (m + 3) → E := fun j ↦ AffineMap.lineMap (q (σ j)) (q (σ j + 1)) (t j)
  have hτ : ∀ j, 0 < τ j := fun j ↦ (cut_param_mem hδ (hgb j)).1
  have hpb : ∀ j, AffineMap.lineMap x (b j) (τ j) = p j := hp
  have hpx : ∀ j, p j - x = τ j • (b j - x) := fun j ↦ by
    rw [← hpb, AffineMap.lineMap_apply_module]
    module
  have hgp : ∀ j, g (p j) = δ := fun j ↦ by
    rw [← hpb]
    exact apply_lineMap_cut g δ (by linarith [hgb j])
  have hΩ' : ∀ u v w, Ω ![u, v, w] = (-g) u * A v w - (-g) v * A u w + (-g) w * A u v := hΩ
  -- `Ω (b i - x, b j - x, b k - x) = (τ i τ j τ k)⁻¹ (g x - δ) A (p j - p i) (p k - p i)`.
  have hkey : ∀ i j k, τ i * τ j * τ k * Ω ![b i - x, b j - x, b k - x] =
      (g x - δ) * A (p j - p i) (p k - p i) := fun i j k ↦ by
    rw [← wedge_smul hΩ', ← hpx, ← hpx, ← hpx,
      neg_wedge_sub_of_apply_eq hA hΩ' x (hgp i) (hgp j) (hgp k)]
  intro i j k hij hjk
  have hprod : 0 < τ i * τ j * τ k := mul_pos (mul_pos (hτ i) (hτ j)) (hτ k)
  have hc : 0 < g x - δ := by linarith
  have hnn := alt_nonneg_of_boundary_order A hA hpos σ t ht hmono p (fun _ ↦ rfl) hij hjk
  refine ⟨nonneg_of_mul_nonneg_right (hkey i j k ▸ mul_nonneg hc.le hnn) hprod, fun h0 ↦ ?_⟩
  -- (7) The equality case: the three crossing points lie on one side `C s ∩ Π`.
  have hA0 : A (p j - p i) (p k - p i) = 0 := by
    have := hkey i j k
    rw [h0, mul_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hc.ne'
  obtain ⟨s, hsi, hsj, hsk⟩ :=
    (KalaiD5.alt_eq_zero_iff_of_boundary_order A hA hpos σ t ht hmono p (fun _ ↦ rfl) hij hjk).1 hA0
  obtain ⟨hrk, hxC, hsec⟩ := hC s
  have hmem : ∀ l, p l ∈ segment ℝ (q s) (q (s + 1)) → b l ∈ (C s : Set E) := fun l hl ↦ by
    rw [← hsec, ← hpb] at hl
    exact mem_of_lineMap_mem hX (C s).isFaceOf hxC (hbv l).1.1 (hτ l).ne' hl.1
  exact ⟨C s, hrk, hxC, hmem i hsi, hmem j hsj, hmem k hsk⟩

end KalaiD5
