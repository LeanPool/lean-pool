/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Tree.Radial

/-! # Global domain representatives over compact sets under resistance -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal
namespace LiYau
noncomputable section
namespace Tree
variable {X : Type*} [MetricSpace X] {x y z u v : X} {r s : ℝ}
open FormData.IsDirichlet
variable {F : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
  [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)

variable [μ.IsOpenPosMeasure]


variable {h d} {f : X → ℝ} {S : Set X} (P : Radial h d)
include P

omit [μ.IsOpenPosMeasure] in
theorem Radial.patch_bound (k : IsCompact S) (l : D.LocalDomain S f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ y ∂μ, y ∈ S → |f y| ≤ M := by
  apply k.induction_on (p := fun W => ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ y ∂μ, y ∈ W → |f y| ≤ M)
  · exact ⟨0,le_rfl,by simp⟩
  · rintro A B i ⟨M,p,t⟩
    exact ⟨M,p,t.mono fun _ hy m => hy (i m)⟩
  · rintro A B ⟨M,p,t⟩ ⟨N,q,u⟩
    refine ⟨max M N,p.trans (le_max_left _ _),?_⟩
    filter_upwards [t,u] with y ht hu m
    exact m.elim (fun a => (ht a).trans (le_max_left _ _))
      (fun a => (hu a).trans (le_max_right _ _))
  intro x hx
  obtain ⟨V,o,m,a,e⟩ := l x hx
  let g := P.resistance.rep a
  let B := |g x|+1
  have b : {y | |g y| < B} ∈ 𝓝 x :=
    (P.resistance.cont a).abs.continuousAt (gt_mem_nhds (lt_add_one _))
  refine ⟨V ∩ {y | |g y| < B},mem_nhdsWithin_of_mem_nhds (inter_mem (o.mem_nhds m) b),
    B,by unfold B; positivity,?_⟩
  filter_upwards [e,P.resistance.ae a] with y hy he j
  rw [← hy j.1,he]
  exact le_of_lt j.2

omit [μ.IsOpenPosMeasure] in
theorem Radial.patch (k : IsCompact S) (l : D.LocalDomain S f) :
    ∃ a : F, ∀ᵐ y ∂μ, y ∈ S → D.j a y = f y := by
  obtain ⟨M,p,t⟩ := P.patch_bound k l
  let φ := fun r : ℝ => min (max r (-M)) M
  have q : LipschitzWith 1 φ := (LipschitzWith.id.max_const _).min_const _
  have z : φ 0 = 0 := by rw [show φ 0 = min (max 0 (-M)) M by rfl,
    max_eq_left (neg_nonpos.mpr p),min_eq_left p]
  have u : D.LocalDomain S (φ ∘ f) := by
    intro x hx
    obtain ⟨V,o,m,a,e⟩ := l x hx
    obtain ⟨b,hb,_⟩ := h.normal_contraction φ z q a
    refine ⟨V,o,m,b,?_⟩
    filter_upwards [hb,e] with y he hy j
    rw [he,Function.comp_apply,hy j]
    rfl
  have g : ∀ y, |(φ ∘ f) y| ≤ M := fun y => abs_le.mpr
    ⟨le_min (le_max_right _ _) ((neg_nonpos.mpr p).trans p),min_le_right _ _⟩
  obtain ⟨a,e⟩ := h.lift_compact u g k Subset.rfl
  refine ⟨a,?_⟩
  filter_upwards [t,e] with y ht he j
  obtain ⟨a,b⟩ := abs_le.mp (ht j)
  rw [he j,Function.comp_apply,show φ (f y) = _ from
    (show φ (f y) = f y by unfold φ;rw [max_eq_left a,min_eq_left b])]

end Tree
end
end LiYau
