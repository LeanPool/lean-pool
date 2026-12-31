/-
Copyright (c) 2026 Caius Folkerts, The Formal Papers Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Caius Folkerts, The Formal Papers Authors
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under the Apache License, Version 2.0 (Apache-2.0).

Modified for CrossingBounds from google-deepmind/formal-papers
PaperLib.Combinatorics.StructuralDecomposition.CrossingNumber
at upstream revision a83cc06f548cf3e81555fba2de928e8d66fbe8e5.
This extract omits unrelated results and revises the imports and documentation.
The general-position construction and the crossing count are retained.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat

import LeanPool.CrossingInequalities.Preliminaries.Arc
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-!
# Drawings and the topological crossing number

A crossing incidence records an unordered pair of edges and a point common to their
interiors. Two edges may meet at several points. Placing the vertices on the unit
circle in general position gives a simple drawing of each finite graph, so the set of
crossing counts is nonempty and its infimum is attained.

## References

The PaperLib references for this material include H. Edelsbrunner, *Algorithms in
Combinatorial Geometry*, M. Ajtai, V. Chvátal, M. M. Newborn and E. Szemerédi,
*Crossing-Free Subgraphs*, and L. A. Székely, *Crossing Numbers and Hard Erdős
Problems in Discrete Geometry*. The original module also credits F. T. Leighton
for the crossing lemma.
-/

@[expose] public section

namespace SimpleGraph

open Complex Function Set
open scoped unitInterval

/-! ### Good drawings and intersecting pairs -/

section GoodDrawings

variable {V W : Type*}

/-- A **good topological drawing** of `G` in `ℂ` consists of an injective placement `ν : V → ℂ`
and injective, reversal-symmetric paths `γ h : Path (ν u) (ν v)` whose open interiors avoid all
placed vertices and are pairwise disjoint across distinct incident edges. -/
def IsGoodDrawing (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : Prop :=
  Injective ν ∧
    (∀ ⦃u v : V⦄ (h : G.Adj u v), Injective (γ h)) ∧
    (∀ ⦃u v : V⦄ (h : G.Adj u v), range (γ h.symm) = range (γ h)) ∧
    (∀ ⦃u v : V⦄ (h : G.Adj u v) (w : V), ν w ∉ γ h '' Ioo (0 : I) 1) ∧
    ∀ ⦃u v u' v' : V⦄ (h : G.Adj u v) (h' : G.Adj u' v'),
      s(u, v) ≠ s(u', v') → (∃ w : V, w ∈ s(u, v) ∧ w ∈ s(u', v')) →
        Disjoint (γ h '' Ioo (0 : I) 1) (γ h' '' Ioo (0 : I) 1)

section GoodDrawingAccessors

variable {G : SimpleGraph V} {ν : V → ℂ}
  {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}

/-- Vertex placement injectivity in a good drawing. -/
theorem IsGoodDrawing.injective_vertex (hD : G.IsGoodDrawing ν γ) : Injective ν := hD.1

/-- Edge-arc injectivity in a good drawing. -/
theorem IsGoodDrawing.injective_arc (hD : G.IsGoodDrawing ν γ) {u v : V} (h : G.Adj u v) :
    Injective (γ h) := hD.2.1 h

/-- Reversal symmetry of closed edge-arc traces in a good drawing. -/
theorem IsGoodDrawing.range_symm (hD : G.IsGoodDrawing ν γ) {u v : V} (h : G.Adj u v) :
    range (γ h.symm) = range (γ h) := hD.2.2.1 h

/-- Reversal symmetry of open edge-arc interiors in a good drawing. -/
theorem IsGoodDrawing.image_Ioo_symm (hD : G.IsGoodDrawing ν γ) {u v : V} (h : G.Adj u v) :
    γ h.symm '' Ioo (0 : I) 1 = γ h '' Ioo (0 : I) 1 := by
  rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo (hD.injective_arc h.symm),
    ← _root_.Path.range_sdiff_endpoints_eq_image_Ioo (hD.injective_arc h), hD.range_symm h,
    pair_comm]

/-- Open edge-arc interiors in a good drawing depend only on the unordered edge. -/
theorem IsGoodDrawing.image_Ioo_eq_of_mk_eq (hD : G.IsGoodDrawing ν γ)
    {u v u' v' : V} (h : G.Adj u v) (h' : G.Adj u' v') (heq : s(u, v) = s(u', v')) :
    γ h '' Ioo (0 : I) 1 = γ h' '' Ioo (0 : I) 1 := by
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact (hD.image_Ioo_symm h).symm

/-- No placed vertex lies in any open edge interior of a good drawing. -/
theorem IsGoodDrawing.vertex_notMem_image_Ioo (hD : G.IsGoodDrawing ν γ) {u v : V}
    (h : G.Adj u v) (w : V) : ν w ∉ γ h '' Ioo (0 : I) 1 := hD.2.2.2.1 h w

/-- Distinct incident edges in a good drawing have disjoint open interiors. -/
theorem IsGoodDrawing.disjoint_image_Ioo_of_incident (hD : G.IsGoodDrawing ν γ)
    {u v u' v' : V} (h : G.Adj u v) (h' : G.Adj u' v') (hne : s(u, v) ≠ s(u', v'))
    (hinc : ∃ w : V, w ∈ s(u, v) ∧ w ∈ s(u', v')) :
    Disjoint (γ h '' Ioo (0 : I) 1) (γ h' '' Ioo (0 : I) 1) := hD.2.2.2.2 h h' hne hinc

/-- Restricting a good drawing of `G` to a spanning subgraph `H ≤ G`. -/
theorem IsGoodDrawing.mono {H : SimpleGraph V} (hle : H ≤ G) (hD : G.IsGoodDrawing ν γ) :
    H.IsGoodDrawing ν (fun _ _ h ↦ γ (hle h)) :=
  ⟨hD.injective_vertex, fun _ _ h ↦ hD.injective_arc (hle h), fun _ _ h ↦ hD.range_symm (hle h),
    fun _ _ h w ↦ hD.vertex_notMem_image_Ioo (hle h) w,
    fun _ _ _ _ h h' hne hinc ↦ hD.disjoint_image_Ioo_of_incident (hle h) (hle h') hne hinc⟩

/-- Pulling a good drawing of `G` back along an injective map `f : W → V`. -/
theorem IsGoodDrawing.comap (hD : G.IsGoodDrawing ν γ) {f : W → V} (hf : Injective f) :
    (G.comap f).IsGoodDrawing (ν ∘ f) (fun _ _ h ↦ γ h) := by
  refine ⟨hD.injective_vertex.comp hf, fun _ _ h ↦ hD.injective_arc h,
    fun _ _ h ↦ hD.range_symm h, fun _ _ h w ↦ hD.vertex_notMem_image_Ioo h (f w), ?_⟩
  intro u v u' v' h h' hne ⟨w, hw₁, hw₂⟩
  refine hD.disjoint_image_Ioo_of_incident h h' (fun heq ↦ hne ?_)
    ⟨f w, by simpa using Sym2.mem_map.mpr ⟨w, hw₁, rfl⟩,
      by simpa using Sym2.mem_map.mpr ⟨w, hw₂, rfl⟩⟩
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hf h1, hf h2]
  · rw [hf h1, hf h2, Sym2.eq_swap]

end GoodDrawingAccessors

/-- Symmetric crossing relation on unordered pairs of edges of `G` in a drawing `(ν, γ)`. -/
def EdgePairCrosses (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) (p : Sym2 (Sym2 V)) : Prop :=
  ∃ (u v u' v' : V) (h : G.Adj u v) (h' : G.Adj u' v'),
    p = s(s(u, v), s(u', v')) ∧ s(u, v) ≠ s(u', v') ∧
      ((γ h '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1)).Nonempty

/-- In a good drawing of `G`, any two crossing edges have disjoint endpoint sets. -/
theorem IsGoodDrawing.disjoint_of_edgePairCrosses {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsGoodDrawing ν γ)
    {e₁ e₂ : Sym2 V} (hcross : G.EdgePairCrosses ν γ s(e₁, e₂)) (w : V) :
    ¬ (w ∈ e₁ ∧ w ∈ e₂) := by
  rintro ⟨hw₁, hw₂⟩
  obtain ⟨u, v, u', v', h, h', hp, hne, hint⟩ := hcross
  have hinc : ∃ x : V, x ∈ s(u, v) ∧ x ∈ s(u', v') := by
    rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨w, hw₁, hw₂⟩
    · exact ⟨w, hw₂, hw₁⟩
  exact Set.not_nonempty_empty
    (Set.disjoint_iff_inter_eq_empty.mp (hD.disjoint_image_Ioo_of_incident h h' hne hinc) ▸ hint)

/-- In a good drawing of `G`, the union of endpoints of any crossing edge pair has size `4`. -/
theorem IsGoodDrawing.ncard_endpoints_of_edgePairCrosses {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsGoodDrawing ν γ)
    {e₁ e₂ : Sym2 V} (hcross : G.EdgePairCrosses ν γ s(e₁, e₂)) :
    {w : V | w ∈ e₁ ∨ w ∈ e₂}.ncard = 4 := by
  classical
  have hdisj := hD.disjoint_of_edgePairCrosses hcross
  obtain ⟨u, v, u', v', h, h', hp, -, -⟩ := hcross
  have he : e₁ ∈ G.edgeSet ∧ e₂ ∈ G.edgeSet := by
    rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h, h'⟩
    · exact ⟨h', h⟩
  induction e₁ using Sym2.ind with | _ a b =>
  induction e₂ using Sym2.ind with | _ c d =>
  have hab : a ≠ b := G.ne_of_adj he.1; have hcd : c ≠ d := G.ne_of_adj he.2
  have hac : a ≠ c := fun e ↦ hdisj a ⟨Sym2.mem_mk_left a b, e ▸ Sym2.mem_mk_left c d⟩
  have had : a ≠ d := fun e ↦ hdisj a ⟨Sym2.mem_mk_left a b, e ▸ Sym2.mem_mk_right c d⟩
  have hbc : b ≠ c := fun e ↦ hdisj b ⟨Sym2.mem_mk_right a b, e ▸ Sym2.mem_mk_left c d⟩
  have hbd : b ≠ d := fun e ↦ hdisj b ⟨Sym2.mem_mk_right a b, e ▸ Sym2.mem_mk_right c d⟩
  have hset : {w : V | w ∈ s(a, b) ∨ w ∈ s(c, d)} = ({a, b, c, d} : Finset V) := by
    ext w; simp [or_assoc]
  rw [hset, Set.ncard_coe_finset]; simp [hab, hac, had, hbc, hbd, hcd]

end GoodDrawings

/-! ### Chords of the unit circle -/

section UnitCircleDrawings

variable {V : Type*}

/-- Rational stereographic parameterization $t \mapsto \frac{1 - t^2}{1 + t^2} +
\frac{2t}{1 + t^2} i$ of the unit circle $S^1 \subseteq \mathbb{C}$. -/
noncomputable def unitCirclePoint (t : ℝ) : ℂ :=
  ⟨(1 - t ^ 2) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)⟩

@[simp, grind =]
theorem unitCirclePoint_re (t : ℝ) : (unitCirclePoint t).re = (1 - t ^ 2) / (1 + t ^ 2) := rfl

@[simp, grind =]
theorem unitCirclePoint_im (t : ℝ) : (unitCirclePoint t).im = 2 * t / (1 + t ^ 2) := rfl

@[simp]
theorem norm_unitCirclePoint (t : ℝ) : ‖unitCirclePoint t‖ = 1 := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hsq : ‖unitCirclePoint t‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp only [unitCirclePoint_re, unitCirclePoint_im]
    field_simp; ring
  nlinarith [norm_nonneg (unitCirclePoint t)]

/-- The stereographic parameterization `SimpleGraph.unitCirclePoint` is injective on `ℝ`. -/
theorem unitCirclePoint_injective : Injective unitCirclePoint := by
  intro s t h
  have h0 := congrArg Complex.re h; have h1 := congrArg Complex.im h
  simp only [unitCirclePoint_re, unitCirclePoint_im] at h0 h1
  have hs : 0 < 1 + s ^ 2 := by positivity
  have ht : 0 < 1 + t ^ 2 := by positivity
  field_simp at h0 h1
  rcases mul_eq_zero.mp (show (s - t) * (s + t) = 0 by linarith) with hst | hst
  · linarith
  · have : s = -t := by linarith
    subst this; nlinarith

private lemma mem_segment_image_Ioo_iff (p q z : ℂ) :
    z ∈ _root_.Path.segment p q '' Ioo (0 : I) 1 ↔
      ∃ t ∈ Ioo (0 : ℝ) 1, (1 - t) • p + t • q = z :=
  ⟨fun ⟨t, ht, h⟩ ↦ ⟨(t : ℝ), ⟨ht.1, ht.2⟩,
      by rw [← h, _root_.Path.segment_apply, AffineMap.lineMap_apply_module]⟩,
    fun ⟨t, ht, h⟩ ↦ ⟨⟨t, ⟨ht.1.le, ht.2.le⟩⟩, ⟨ht.1, ht.2⟩,
      by rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module, h]⟩⟩

private lemma segment_image_Ioo_symm (p q : ℂ) :
    _root_.Path.segment p q '' Ioo (0 : I) 1 = _root_.Path.segment q p '' Ioo (0 : I) 1 := by
  ext z; simp only [mem_segment_image_Ioo_iff]
  refine ⟨fun ⟨t, ht, h⟩ ↦ ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩,
    fun ⟨t, ht, h⟩ ↦ ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩⟩ <;>
    rwa [sub_sub_cancel, add_comm]

private lemma segment_image_Ioo_eq_of_mk_eq {ν : V → ℂ} {u v u' v' : V}
    (heq : s(u, v) = s(u', v')) :
    _root_.Path.segment (ν u) (ν v) '' Ioo (0 : I) 1 =
      _root_.Path.segment (ν u') (ν v') '' Ioo (0 : I) 1 := by
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact segment_image_Ioo_symm (ν u) (ν v)

private lemma norm_sq_affine_comb (p q : ℂ) (t : ℝ) :
    ‖(1 - t) • p + t • q‖ ^ 2 =
      (1 - t) * ‖p‖ ^ 2 + t * ‖q‖ ^ 2 - t * (1 - t) * ‖p - q‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma norm_lt_one_of_norm_eq_one_ioo {p q : ℂ} {t : ℝ}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : p ≠ q) (ht : t ∈ Ioo (0 : ℝ) 1) :
    ‖(1 - t) • p + t • q‖ < 1 := by
  have hdiff : 0 < ‖p - q‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hpq)
  have htpos : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
  have hsq : ‖(1 - t) • p + t • q‖ ^ 2 < 1 := by rw [norm_sq_affine_comb, hp, hq]; nlinarith
  nlinarith [norm_nonneg ((1 - t) • p + t • q)]

private lemma mem_pair_of_norm_eq_one_affine_comb {p q r : ℂ} {t : ℝ}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hr : ‖r‖ = 1) (hpq : p ≠ q)
    (hr_eq : (1 - t) • p + t • q = r) : r = p ∨ r = q := by
  have hdiff : ‖p - q‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpq))
  have hsq : t * (1 - t) * ‖p - q‖ ^ 2 = 0 := by
    have h := norm_sq_affine_comb p q t; rw [hr_eq, hr, hp, hq] at h; linarith
  rcases mul_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_right hdiff) with rfl | h1
  · exact Or.inl (by simpa using hr_eq.symm)
  · exact Or.inr (by simpa [show t = 1 by linarith] using hr_eq.symm)

private lemma disjoint_segment_image_Ioo_incident {ν : V → ℂ} (hν : Injective ν)
    (hnorm : ∀ w, ‖ν w‖ = 1) {v u w : V} (hvu : v ≠ u) (hvw : v ≠ w) (huw : u ≠ w) :
    Disjoint (_root_.Path.segment (ν v) (ν u) '' Ioo (0 : I) 1)
      (_root_.Path.segment (ν v) (ν w) '' Ioo (0 : I) 1) := by
  rw [Set.disjoint_left]; intro z hz₁ hz₂
  rw [mem_segment_image_Ioo_iff] at hz₁ hz₂
  rcases hz₁ with ⟨s, hs, rfl⟩; rcases hz₂ with ⟨t, ht, heq⟩
  have hsub : s • (ν u - ν v) = t • (ν w - ν v) := by
    have h1 := congrArg (fun x ↦ x - ν v) heq
    calc s • (ν u - ν v) = (1 - s) • ν v + s • ν u - ν v := by module
      _ = (1 - t) • ν v + t • ν w - ν v := h1.symm
      _ = t • (ν w - ν v) := by module
  have hu_eq : (1 - s⁻¹ * t) • ν v + (s⁻¹ * t) • ν w = ν u := by
    have hsmul := congrArg (fun x ↦ s⁻¹ • x) hsub
    rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hs.1), one_smul, smul_smul] at hsmul
    calc (1 - s⁻¹ * t) • ν v + (s⁻¹ * t) • ν w = ν v + (s⁻¹ * t) • (ν w - ν v) := by module
      _ = ν v + (ν u - ν v) := by rw [← hsmul]
      _ = ν u := add_sub_cancel _ _
  rcases mem_pair_of_norm_eq_one_affine_comb (hnorm v) (hnorm w) (hnorm u) (hν.ne hvw) hu_eq with
    h1 | h2
  · exact hvu (hν h1).symm
  · exact huw (hν h2)

/-- Placing vertices injectively on `S¹ ⊆ ℂ` and drawing edges via `Path.segment` yields a good
topological drawing of `G`. -/
theorem isGoodDrawing_segment_of_norm_eq_one (G : SimpleGraph V) {ν : V → ℂ} (hν : Injective ν)
    (hnorm : ∀ v, ‖ν v‖ = 1) :
    G.IsGoodDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) := by
  refine ⟨hν, fun _ _ h ↦ _root_.Path.segment_injective_of_ne (hν.ne h.ne), ?_, ?_, ?_⟩
  · intro _ _ _; dsimp only; rw [← _root_.Path.segment_symm, _root_.Path.symm_range]
  · intro u v h w hmem
    rcases (mem_segment_image_Ioo_iff (ν u) (ν v) (ν w)).mp hmem with ⟨t, ht, htw⟩
    have hlt := norm_lt_one_of_norm_eq_one_ioo (hnorm u) (hnorm v) (hν.ne h.ne) ht
    rw [htw, hnorm w] at hlt; exact lt_irrefl 1 hlt
  · intro u v u' v' h h' hne ⟨w, hw₁, hw₂⟩
    obtain ⟨a, ha⟩ := Sym2.mem_iff_exists.mp hw₁; obtain ⟨b, hb⟩ := Sym2.mem_iff_exists.mp hw₂
    rw [segment_image_Ioo_eq_of_mk_eq ha, segment_image_Ioo_eq_of_mk_eq hb]
    have hwa : w ≠ a := fun hEq ↦ by subst hEq; exact h.ne (Sym2.mk_isDiag_iff.mp (by simp [ha]))
    have hwb : w ≠ b := fun hEq ↦ by subst hEq; exact h'.ne (Sym2.mk_isDiag_iff.mp (by simp [hb]))
    exact disjoint_segment_image_Ioo_incident hν hnorm hwa hwb
      fun hEq ↦ hne (ha.trans (hEq ▸ hb.symm))

end UnitCircleDrawings

/-! ### Simple drawings and the minimum crossing count -/

section SimpleDrawings

variable {V : Type*}

/-- A good drawing `(ν, γ)` of `G` in `ℂ` is a **simple (general-position) drawing** when every
pair of distinct edges meets in finitely many interior points and no three distinct edges share a
common interior crossing point. -/
def IsSimpleDrawing (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : Prop :=
  G.IsGoodDrawing ν γ ∧
    (∀ ⦃u₁ v₁ u₂ v₂ : V⦄ (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂), s(u₁, v₁) ≠ s(u₂, v₂) →
      ((γ h₁ '' Ioo (0 : I) 1) ∩ (γ h₂ '' Ioo (0 : I) 1)).Finite) ∧
    ∀ ⦃u₁ v₁ u₂ v₂ u₃ v₃ : V⦄ (h₁ : G.Adj u₁ v₁) (h₂ : G.Adj u₂ v₂) (h₃ : G.Adj u₃ v₃),
      s(u₁, v₁) ≠ s(u₂, v₂) → s(u₁, v₁) ≠ s(u₃, v₃) → s(u₂, v₂) ≠ s(u₃, v₃) →
        (γ h₁ '' Ioo (0 : I) 1) ∩ (γ h₂ '' Ioo (0 : I) 1) ∩ (γ h₃ '' Ioo (0 : I) 1) = ∅

/-- Every simple topological drawing is a good topological drawing. -/
theorem IsSimpleDrawing.isGoodDrawing {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsSimpleDrawing ν γ) :
    G.IsGoodDrawing ν γ := hD.1

/-- Number of interior crossing incidences `(p, z)` of `G` in `(ν, γ)`. -/
noncomputable def crossingCount (G : SimpleGraph V) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : ℕ :=
  {q : Sym2 (Sym2 V) × ℂ | ∃ (u v u' v' : V) (h : G.Adj u v) (h' : G.Adj u' v'),
    q.1 = s(s(u, v), s(u', v')) ∧ s(u, v) ≠ s(u', v') ∧
      q.2 ∈ (γ h '' Ioo (0 : I) 1) ∩ (γ h' '' Ioo (0 : I) 1)}.ncard

/-- **Classical topological crossing number** $\mathrm{cr}(G) \in \mathbb{N}$ of `G`, defined as
the infimum of `G.crossingCount ν γ` over all simple topological drawings `(ν, γ)` in `ℂ`. -/
noncomputable def topologicalCrossingNumber (G : SimpleGraph V) : ℕ :=
  sInf {c : ℕ | ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
    G.IsSimpleDrawing ν γ ∧ G.crossingCount ν γ = c}

/-- `G.topologicalCrossingNumber` is at most `G.crossingCount ν γ` for any simple drawing. -/
theorem IsSimpleDrawing.topologicalCrossingNumber_le {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} (hD : G.IsSimpleDrawing ν γ) :
    G.topologicalCrossingNumber ≤ G.crossingCount ν γ := Nat.sInf_le ⟨ν, γ, hD, rfl⟩

private lemma subsingleton_inter_segment_image_Ioo {ν : V → ℂ} (hν : Injective ν)
    (hnorm : ∀ w, ‖ν w‖ = 1) {u₁ v₁ u₂ v₂ : V} (huv₁ : u₁ ≠ v₁) (huv₂ : u₂ ≠ v₂)
    (hne : s(u₁, v₁) ≠ s(u₂, v₂)) :
    ((_root_.Path.segment (ν u₁) (ν v₁) '' Ioo (0 : I) 1) ∩
      (_root_.Path.segment (ν u₂) (ν v₂) '' Ioo (0 : I) 1)).Subsingleton := by
  intro x ⟨hx₁, hx₂⟩ y ⟨hy₁, hy₂⟩; by_contra hxy
  rcases (mem_segment_image_Ioo_iff (ν u₁) (ν v₁) x).mp hx₁ with ⟨a₁, -, hxa₁⟩
  rcases (mem_segment_image_Ioo_iff (ν u₁) (ν v₁) y).mp hy₁ with ⟨b₁, -, hyb₁⟩
  rcases (mem_segment_image_Ioo_iff (ν u₂) (ν v₂) x).mp hx₂ with ⟨a₂, -, hxa₂⟩
  rcases (mem_segment_image_Ioo_iff (ν u₂) (ν v₂) y).mp hy₂ with ⟨b₂, -, hyb₂⟩
  have hdiff₁ : y - x = (b₁ - a₁) • (ν v₁ - ν u₁) := by rw [← hxa₁, ← hyb₁]; module
  have hdiff₂ : y - x = (b₂ - a₂) • (ν v₂ - ν u₂) := by rw [← hxa₂, ← hyb₂]; module
  have hb₂a₂ : b₂ - a₂ ≠ 0 := fun h0 ↦ sub_ne_zero.mpr (Ne.symm hxy) (by rw [hdiff₂, h0, zero_smul])
  let c : ℝ := (b₂ - a₂)⁻¹ * (b₁ - a₁)
  have hrel : ν v₂ - ν u₂ = c • (ν v₁ - ν u₁) := by
    have hsmul := congrArg (fun z ↦ (b₂ - a₂)⁻¹ • z) (hdiff₂.symm.trans hdiff₁)
    rw [smul_smul, inv_mul_cancel₀ hb₂a₂, one_smul, smul_smul] at hsmul; exact hsmul
  have hp₂ : (1 - (a₁ - a₂ * c)) • ν u₁ + (a₁ - a₂ * c) • ν v₁ = ν u₂ := by
    have hx_eq : (1 - a₁) • ν u₁ + a₁ • ν v₁ = ν u₂ + a₂ • (c • (ν v₁ - ν u₁)) := by
      rw [← hrel]
      calc (1 - a₁) • ν u₁ + a₁ • ν v₁ = (1 - a₂) • ν u₂ + a₂ • ν v₂ := hxa₁.trans hxa₂.symm
        _ = ν u₂ + a₂ • (ν v₂ - ν u₂) := by module
    calc (1 - (a₁ - a₂ * c)) • ν u₁ + (a₁ - a₂ * c) • ν v₁ =
        ((1 - a₁) • ν u₁ + a₁ • ν v₁) - a₂ • (c • (ν v₁ - ν u₁)) := by module
      _ = ν u₂ := by rw [hx_eq, add_sub_cancel_right]
  have hq₂ : (1 - (a₁ - (a₂ - 1) * c)) • ν u₁ + (a₁ - (a₂ - 1) * c) • ν v₁ = ν v₂ := by
    calc (1 - (a₁ - (a₂ - 1) * c)) • ν u₁ + (a₁ - (a₂ - 1) * c) • ν v₁ =
        ((1 - (a₁ - a₂ * c)) • ν u₁ + (a₁ - a₂ * c) • ν v₁) + c • (ν v₁ - ν u₁) := by module
      _ = ν u₂ + (ν v₂ - ν u₂) := by rw [hp₂, ← hrel]
      _ = ν v₂ := add_sub_cancel _ _
  rcases mem_pair_of_norm_eq_one_affine_comb (hnorm u₁) (hnorm v₁) (hnorm u₂) (hν.ne huv₁) hp₂ with
    hu₂ | hu₂ <;> rcases mem_pair_of_norm_eq_one_affine_comb (hnorm u₁) (hnorm v₁) (hnorm v₂)
      (hν.ne huv₁) hq₂ with hv₂ | hv₂
  · exact huv₂ ((hν hu₂).trans (hν hv₂).symm)
  · exact hne (Sym2.eq_iff.mpr (Or.inl ⟨(hν hu₂).symm, (hν hv₂).symm⟩))
  · exact hne (Sym2.eq_iff.mpr (Or.inr ⟨(hν hv₂).symm, (hν hu₂).symm⟩))
  · exact huv₂ ((hν hu₂).trans (hν hv₂).symm)

private lemma eq_of_same_ray_unitCirclePoint {p x : ℂ} (hp : ‖p‖ = 1) (hx : ‖x‖ < 1)
    {t₁ t₂ s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Ioo (0 : ℝ) 1)
    (heq₁ : (1 - s₁) • p + s₁ • unitCirclePoint t₁ = x)
    (heq₂ : (1 - s₂) • p + s₂ • unitCirclePoint t₂ = x) : t₁ = t₂ := by
  have hpz₂ : p ≠ unitCirclePoint t₂ := fun h ↦ by
    rw [← h, ← add_smul, sub_add_cancel, one_smul] at heq₂
    rw [← heq₂, hp] at hx; exact lt_irrefl 1 hx
  have hz₁ : (1 - s₁⁻¹ * s₂) • p + (s₁⁻¹ * s₂) • unitCirclePoint t₂ = unitCirclePoint t₁ := by
    have hsub : s₁ • (unitCirclePoint t₁ - p) = s₂ • (unitCirclePoint t₂ - p) := by
      calc s₁ • (unitCirclePoint t₁ - p) = (1 - s₁) • p + s₁ • unitCirclePoint t₁ - p := by module
        _ = (1 - s₂) • p + s₂ • unitCirclePoint t₂ - p := by rw [heq₁, heq₂]
        _ = s₂ • (unitCirclePoint t₂ - p) := by module
    have hsmul := congrArg (fun z ↦ s₁⁻¹ • z) hsub
    rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hs₁.1), one_smul, smul_smul] at hsmul
    calc (1 - s₁⁻¹ * s₂) • p + (s₁⁻¹ * s₂) • unitCirclePoint t₂ =
        p + (s₁⁻¹ * s₂) • (unitCirclePoint t₂ - p) := by module
      _ = p + (unitCirclePoint t₁ - p) := by rw [← hsmul]
      _ = unitCirclePoint t₁ := add_sub_cancel _ _
  rcases mem_pair_of_norm_eq_one_affine_comb hp (norm_unitCirclePoint t₂)
      (norm_unitCirclePoint t₁) hpz₂ hz₁ with htp | htt
  · rw [htp, ← add_smul, sub_add_cancel, one_smul] at heq₁
    rw [← heq₁, hp] at hx; exact (lt_irrefl 1 hx).elim
  · exact unitCirclePoint_injective htt

private lemma fin_succ_pair_cases {n : ℕ} {a b : Fin (n + 1)} (hab : a ≠ b) :
    (∃ i : Fin n, s(a, b) = s(i.castSucc, Fin.last n)) ∨
      ∃ i j : Fin n, i ≠ j ∧ s(a, b) = s(i.castSucc, j.castSucc) := by
  rcases Fin.eq_castSucc_or_eq_last a with ⟨i, rfl⟩ | rfl <;>
    rcases Fin.eq_castSucc_or_eq_last b with ⟨j, rfl⟩ | rfl
  · exact Or.inr ⟨i, j, fun h ↦ hab (congrArg Fin.castSucc h), rfl⟩
  · exact Or.inl ⟨i, rfl⟩
  · exact Or.inl ⟨j, Sym2.eq_swap⟩
  · exact (hab rfl).elim

private def unitCircleBadRay {n : ℕ} (ν₀ : Fin n → ℂ)
    (q : Fin n × Fin n × Fin n × Fin n × Fin n) : Set ℝ :=
  {t : ℝ | q.1 ≠ q.2.1 ∧ q.2.2.1 ≠ q.2.2.2.1 ∧ s(q.1, q.2.1) ≠ s(q.2.2.1, q.2.2.2.1) ∧
    ∃ x ∈ (_root_.Path.segment (ν₀ q.1) (ν₀ q.2.1) '' Ioo (0 : I) 1) ∩
        (_root_.Path.segment (ν₀ q.2.2.1) (ν₀ q.2.2.2.1) '' Ioo (0 : I) 1),
      ∃ s ∈ Ioo (0 : ℝ) 1, (1 - s) • ν₀ q.2.2.2.2 + s • unitCirclePoint t = x}

private lemma exists_generalPosition_unitCircle :
    ∀ n : ℕ, ∃ ν : Fin n → ℂ, Injective ν ∧ (∀ i, ‖ν i‖ = 1) ∧
      ∀ ⦃u₁ v₁ u₂ v₂ u₃ v₃ : Fin n⦄, u₁ ≠ v₁ → u₂ ≠ v₂ → u₃ ≠ v₃ →
        s(u₁, v₁) ≠ s(u₂, v₂) → s(u₁, v₁) ≠ s(u₃, v₃) → s(u₂, v₂) ≠ s(u₃, v₃) →
        (_root_.Path.segment (ν u₁) (ν v₁) '' Ioo (0 : I) 1) ∩
          (_root_.Path.segment (ν u₂) (ν v₂) '' Ioo (0 : I) 1) ∩
          (_root_.Path.segment (ν u₃) (ν v₃) '' Ioo (0 : I) 1) = ∅
  | 0 => ⟨Fin.elim0, injective_of_subsingleton _, fun i ↦ i.elim0, fun u₁ ↦ u₁.elim0⟩
  | n + 1 => by
    obtain ⟨ν₀, hν₀, hnorm₀, hno3⟩ := exists_generalPosition_unitCircle n
    have hbad₁ : (⋃ i : Fin n, {t : ℝ | unitCirclePoint t = ν₀ i}).Finite :=
      Set.finite_iUnion fun i ↦ Set.Subsingleton.finite fun _ ht₁ _ ht₂ ↦
        unitCirclePoint_injective (ht₁.trans ht₂.symm)
    have hbad₂ : (⋃ q : Fin n × Fin n × Fin n × Fin n × Fin n, unitCircleBadRay ν₀ q).Finite :=
      Set.finite_iUnion fun ⟨a₁, b₁, a₂, b₂, i⟩ ↦ Set.Subsingleton.finite fun _
          ⟨hab₁, hab₂, hne, x₁, hx₁, s₁, hs₁, heq₁⟩ _ ⟨_, _, _, x₂, hx₂, _, _, heq₂⟩ ↦ by
        rcases (mem_segment_image_Ioo_iff (ν₀ a₁) (ν₀ b₁) x₁).mp hx₁.1 with ⟨r, hr, rfl⟩
        exact eq_of_same_ray_unitCirclePoint (hnorm₀ i)
          (norm_lt_one_of_norm_eq_one_ioo (hnorm₀ a₁) (hnorm₀ b₁) (hν₀.ne hab₁) hr) hs₁ heq₁
          (subsingleton_inter_segment_image_Ioo hν₀ hnorm₀ hab₁ hab₂ hne hx₁ hx₂ ▸ heq₂)
    obtain ⟨t₀, -, ht₀⟩ := (Set.infinite_univ.sdiff (hbad₁.union hbad₂)).nonempty
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at ht₀
    let ν : Fin (n + 1) → ℂ := Fin.snoc ν₀ (unitCirclePoint t₀)
    have hnorm : ∀ i, ‖ν i‖ = 1 :=
      Fin.lastCases (by simp [ν]) fun i ↦ by simpa [ν] using hnorm₀ i
    have hν : Injective ν :=
      Fin.lastCases (Fin.lastCases (fun _ ↦ rfl) fun j h ↦ (ht₀.1 j (by simpa [ν] using h)).elim)
        fun i ↦ Fin.lastCases (fun h ↦ (ht₀.1 i (by simpa [ν] using h.symm)).elim)
          fun j h ↦ congrArg Fin.castSucc (hν₀ (by simpa [ν] using h))
    have hsc : ∀ i : Fin n, ν i.castSucc = ν₀ i := fun i ↦ by simp [ν]
    have hsl : ν (Fin.last n) = unitCirclePoint t₀ := by simp [ν]
    have h2last : ∀ {a b c d : Fin (n + 1)} {i j : Fin n} {x : ℂ},
        s(a, b) ≠ s(c, d) → s(a, b) = s(i.castSucc, Fin.last n) →
        s(c, d) = s(j.castSucc, Fin.last n) →
        x ∈ _root_.Path.segment (ν a) (ν b) '' Ioo (0 : I) 1 →
        x ∈ _root_.Path.segment (ν c) (ν d) '' Ioo (0 : I) 1 → False := by
      intro a b c d i j x hne ha hb hx₁ hx₂
      rw [segment_image_Ioo_eq_of_mk_eq ha, segment_image_Ioo_symm] at hx₁
      rw [segment_image_Ioo_eq_of_mk_eq hb, segment_image_Ioo_symm] at hx₂
      have hij : i ≠ j := fun h ↦ hne (ha.trans (by rw [h]; exact hb.symm))
      exact Set.disjoint_left.mp (disjoint_segment_image_Ioo_incident hν hnorm
        (Fin.castSucc_ne_last i).symm (Fin.castSucc_ne_last j).symm
        ((Fin.castSucc_injective _).ne hij)) hx₁ hx₂
    have hmk_ne : ∀ {a₁ b₁ a₂ b₂ : Fin n},
        s(a₁.castSucc, b₁.castSucc) ≠ s(a₂.castSucc, b₂.castSucc) → s(a₁, b₁) ≠ s(a₂, b₂) :=
      fun h hEq ↦ h (by
        rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap)
    have h1last : ∀ {u₁ v₁ u₂ v₂ u₃ v₃ : Fin (n + 1)} {a₁ b₁ a₂ b₂ i : Fin n} {x : ℂ},
        a₁ ≠ b₁ → a₂ ≠ b₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
        s(u₁, v₁) = s(a₁.castSucc, b₁.castSucc) → s(u₂, v₂) = s(a₂.castSucc, b₂.castSucc) →
        s(u₃, v₃) = s(i.castSucc, Fin.last n) →
        x ∈ _root_.Path.segment (ν u₁) (ν v₁) '' Ioo (0 : I) 1 →
        x ∈ _root_.Path.segment (ν u₂) (ν v₂) '' Ioo (0 : I) 1 →
        x ∈ _root_.Path.segment (ν u₃) (ν v₃) '' Ioo (0 : I) 1 → False := by
      intro u₁ v₁ u₂ v₂ u₃ v₃ a₁ b₁ a₂ b₂ i x hab₁ hab₂ hne he₁ he₂ he₃ hx₁ hx₂ hx₃
      rw [segment_image_Ioo_eq_of_mk_eq he₁, hsc, hsc] at hx₁
      rw [segment_image_Ioo_eq_of_mk_eq he₂, hsc, hsc] at hx₂
      rw [segment_image_Ioo_eq_of_mk_eq he₃, hsc, hsl, mem_segment_image_Ioo_iff] at hx₃
      exact ht₀.2 (a₁, b₁, a₂, b₂, i) ⟨hab₁, hab₂, hmk_ne (he₁ ▸ he₂ ▸ hne), x, ⟨hx₁, hx₂⟩, hx₃⟩
    refine ⟨ν, hν, hnorm, fun u₁ v₁ u₂ v₂ u₃ v₃ huv₁ huv₂ huv₃ h12 h13 h23 ↦ ?_⟩
    rw [Set.eq_empty_iff_forall_notMem]; rintro x ⟨⟨hx₁, hx₂⟩, hx₃⟩
    rcases fin_succ_pair_cases huv₁ with ⟨i₁, he₁⟩ | ⟨a₁, b₁, hab₁, he₁⟩ <;>
      rcases fin_succ_pair_cases huv₂ with ⟨i₂, he₂⟩ | ⟨a₂, b₂, hab₂, he₂⟩ <;>
      rcases fin_succ_pair_cases huv₃ with ⟨i₃, he₃⟩ | ⟨a₃, b₃, hab₃, he₃⟩
    · exact h2last h12 he₁ he₂ hx₁ hx₂
    · exact h2last h12 he₁ he₂ hx₁ hx₂
    · exact h2last h13 he₁ he₃ hx₁ hx₃
    · exact h1last hab₂ hab₃ h23 he₂ he₃ he₁ hx₂ hx₃ hx₁
    · exact h2last h23 he₂ he₃ hx₂ hx₃
    · exact h1last hab₁ hab₃ h13 he₁ he₃ he₂ hx₁ hx₃ hx₂
    · exact h1last hab₁ hab₂ h12 he₁ he₂ he₃ hx₁ hx₂ hx₃
    · rw [segment_image_Ioo_eq_of_mk_eq he₁, hsc, hsc] at hx₁
      rw [segment_image_Ioo_eq_of_mk_eq he₂, hsc, hsc] at hx₂
      rw [segment_image_Ioo_eq_of_mk_eq he₃, hsc, hsc] at hx₃
      exact (hno3 hab₁ hab₂ hab₃ (hmk_ne (he₁ ▸ he₂ ▸ h12)) (hmk_ne (he₁ ▸ he₃ ▸ h13))
        (hmk_ne (he₂ ▸ he₃ ▸ h23))).subset ⟨⟨hx₁, hx₂⟩, hx₃⟩

/-- Every finite simple graph admits a simple (general-position) topological drawing in `ℂ`. -/
theorem exists_isSimpleDrawing [Finite V] (G : SimpleGraph V) :
    ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
      G.IsSimpleDrawing ν γ := by
  let e : V ≃ Fin (Nat.card V) := Finite.equivFin V
  obtain ⟨ν₀, hν₀, hnorm₀, hno3⟩ := exists_generalPosition_unitCircle (Nat.card V)
  let ν : V → ℂ := ν₀ ∘ e
  have hν : Injective ν := hν₀.comp e.injective
  have hnorm : ∀ v, ‖ν v‖ = 1 := fun v ↦ hnorm₀ (e v)
  refine ⟨ν, fun u v _ ↦ _root_.Path.segment (ν u) (ν v),
    G.isGoodDrawing_segment_of_norm_eq_one hν hnorm,
    fun _ _ _ _ h₁ h₂ hne ↦ (subsingleton_inter_segment_image_Ioo hν hnorm h₁.ne h₂.ne hne).finite,
    fun _ _ _ _ _ _ h₁ h₂ h₃ h12 h13 h23 ↦ ?_⟩
  have hmap : ∀ {a b c d : V}, s(a, b) ≠ s(c, d) → s(e a, e b) ≠ s(e c, e d) := fun h hEq ↦ h (by
    rcases Sym2.eq_iff.mp hEq with ⟨r1, r2⟩ | ⟨r1, r2⟩
    · rw [e.injective r1, e.injective r2]
    · rw [e.injective r1, e.injective r2, Sym2.eq_swap])
  exact hno3 (e.injective.ne h₁.ne) (e.injective.ne h₂.ne) (e.injective.ne h₃.ne)
    (hmap h12) (hmap h13) (hmap h23)

/-- Every finite simple graph admits a simple drawing attaining `G.topologicalCrossingNumber`. -/
theorem exists_isSimpleDrawing_crossingCount_eq [Finite V] (G : SimpleGraph V) :
    ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
      G.IsSimpleDrawing ν γ ∧ G.crossingCount ν γ = G.topologicalCrossingNumber := by
  obtain ⟨ν₀, γ₀, hD₀⟩ := G.exists_isSimpleDrawing
  have hne : {c : ℕ | ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
      G.IsSimpleDrawing ν γ ∧ G.crossingCount ν γ = c}.Nonempty := ⟨_, ν₀, γ₀, hD₀, rfl⟩
  exact Nat.sInf_mem hne

end SimpleDrawings

end SimpleGraph
