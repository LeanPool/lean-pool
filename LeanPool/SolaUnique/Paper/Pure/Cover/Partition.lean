/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Common.EuclideanBalls
public import LeanPool.SolaUnique.Paper.Pure.BPsi
public import LeanPool.SolaUnique.Paper.Pure.Cover.SmoothPartition
public import LeanPool.SolaUnique.Frozen.Basic.ProblemCarrier

/-! # Cover: Partition -/

public section

open Set
open scoped ContDiff

namespace PLaplace.Paper

private theorem closure_euclidBall_subset_len_le {n : ℕ} (x : Fin n → ℝ) (r : ℝ) :
    closure (euclidBall x r : Set (Fin n → ℝ)) ⊆ {y | len (y - x) ≤ r} :=
  closure_minimal (fun y hy => show len (y - x) ≤ r from le_of_lt hy)
    (isClosed_le (continuous_len_sub x) continuous_const)

private theorem exists_small_euclidBall {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {x : Fin n → ℝ} (hx : x ∈ U) {s : ℝ} (hs : 0 < s) :
    ∃ r : ℝ, 0 < r ∧ r < s ∧ closure (euclidBall x r : Set (Fin n → ℝ)) ⊆ U := by
  obtain ⟨t, ht, htU⟩ := exists_euclidBall_sub hU hx
  let r := min t s / 2
  have hr : 0 < r := half_pos (lt_min ht hs)
  have hrt : r < t := (half_lt_self (lt_min ht hs)).trans_le (min_le_left _ _)
  have hrs : r < s := (half_lt_self (lt_min ht hs)).trans_le (min_le_right _ _)
  exact ⟨r, hr, hrs, fun y hy =>
    htU ((closure_euclidBall_subset_len_le x r hy).trans_lt hrt)⟩

private theorem compact_inner_set {n : ℕ}
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))) {s : ℝ} (hs : 0 < s) :
    IsCompact {x ∈ (Ω : Set (Fin n → ℝ)) |
      ENNReal.ofReal s ≤ ⨅ y ∈ frontier (Ω : Set (Fin n → ℝ)),
        ENNReal.ofReal (len (x - y))} := by
  let A : Set (Fin n → ℝ) := ⋂ y ∈ frontier (Ω : Set (Fin n → ℝ)),
    {x | ENNReal.ofReal s ≤ ENNReal.ofReal (len (x - y))}
  have hA : IsClosed A :=
    isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_le continuous_const (ENNReal.continuous_ofReal.comp (continuous_len_sub y))
  have hmem : ∀ x : Fin n → ℝ, x ∈ A ↔
      ENNReal.ofReal s ≤ ⨅ y ∈ frontier (Ω : Set (Fin n → ℝ)),
        ENNReal.ofReal (len (x - y)) := by
    intro x
    simp only [A, mem_iInter, mem_ofPred_eq, le_iInf_iff]
  have hEq : {x ∈ (Ω : Set (Fin n → ℝ)) |
      ENNReal.ofReal s ≤ ⨅ y ∈ frontier (Ω : Set (Fin n → ℝ)),
        ENNReal.ofReal (len (x - y))} = closure (Ω : Set (Fin n → ℝ)) ∩ A := by
    ext x
    constructor
    · rintro ⟨hx, hdist⟩
      exact ⟨subset_closure hx, (hmem x).2 hdist⟩
    · rintro ⟨hx, hxA⟩
      have hdist := (hmem x).1 hxA
      refine ⟨?_, hdist⟩
      by_contra hout
      have hfront : x ∈ frontier (Ω : Set (Fin n → ℝ)) := by
        rw [Ω.isOpen.frontier_eq]
        exact ⟨hx, hout⟩
      have hzero := hdist.trans (iInf₂_le x hfront)
      rw [sub_self, len_zero, ENNReal.ofReal_zero] at hzero
      exact (not_le_of_gt (ENNReal.ofReal_pos.mpr hs)) hzero
  rw [hEq]
  exact hΩb.isCompact_closure.inter_right hA

private theorem inner_ball_closure_subset {n : ℕ}
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) {δ : ℝ} (hδ : 0 < δ)
    {x : Fin n → ℝ} (hx : x ∈ (Ω : Set (Fin n → ℝ)))
    (hdist : ENNReal.ofReal (δ / 2) ≤ ⨅ y ∈ frontier (Ω : Set (Fin n → ℝ)),
      ENNReal.ofReal (len (x - y))) :
    closure (euclidBall x (δ / 24) : Set (Fin n → ℝ)) ⊆ Ω := by
  let U : Set (Fin n → ℝ) := euclidBall x (δ / 2)
  have hU : U ⊆ (Ω : Set (Fin n → ℝ)) ∪ (closure (Ω : Set (Fin n → ℝ)))ᶜ := by
    intro y hy
    by_cases hyo : y ∈ (Ω : Set (Fin n → ℝ))
    · exact Or.inl hyo
    · refine Or.inr fun hyc => ?_
      have hyf : y ∈ frontier (Ω : Set (Fin n → ℝ)) := by
        rw [Ω.isOpen.frontier_eq]
        exact ⟨hyc, hyo⟩
      have hylen : len (y - x) < δ / 2 := hy
      have hle := hdist.trans (iInf₂_le y hyf)
      rw [len_sub_comm x y] at hle
      exact (not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff (half_pos hδ)).2 hylen)) hle
  have hdisj : Disjoint (Ω : Set (Fin n → ℝ)) (closure (Ω : Set (Fin n → ℝ)))ᶜ :=
    disjoint_left.2 fun _ hy hyc => hyc (subset_closure hy)
  have hUΩ : U ⊆ Ω :=
    ((isPreconnected_ball x (half_pos hδ)).subset_or_subset Ω.isOpen
      isClosed_closure.isOpen_compl hdisj hU).resolve_right
      (fun h => h (mem_euclidBall_self x (half_pos hδ)) (subset_closure hx))
  refine fun y hy => hUΩ (show len (y - x) < δ / 2 from ?_)
  exact (closure_euclidBall_subset_len_le x (δ / 24) hy).trans_lt (by linarith)

private theorem ediam_patch_le {n : ℕ} {s : Set (Fin n → ℝ)} {x : Fin n → ℝ} {r : ℝ}
    (hs : s ⊆ euclidBall x r) :
    Metric.ediam ((WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) '' s) ≤
      ENNReal.ofReal (2 * r) := by
  apply Metric.ediam_image_le_iff.2
  intro y hy z hz
  have hy' : len (y - x) < r := hs hy
  have hz' : len (z - x) < r := hs hz
  rw [edist_dist, dist_eq_norm, ← WithLp.toLp_sub, norm_toLp_eq_len]
  apply ENNReal.ofReal_le_ofReal
  have h := len_sub_le y x z
  rw [len_sub_comm x z] at h
  linarith

/-- `lem:cover#partition`: choose a finite cover by small balls and a
smooth partition subordinate to them. The Dirichlet balls have radius `δ₁ / 24` and are
centered in `Ω₂`. The Neumann balls have radii below `δ₁ / 12`, and boundary balls are
centered on the frontier and contained, with their closures, in chart targets. -/
theorem lem_cover.partition {k : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin (k + 1) → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin (k + 1) → ℝ)))
    (_hΩL : IsLipschitzDomain (Ω : Set (Fin (k + 1) → ℝ)))
    {m : ℕ} (Ψ : Fin m → OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ))
    (_hΨ : ∀ a, IsBoundaryChart Ω (Ψ a))
    (hΨcover : frontier (Ω : Set (Fin (k + 1) → ℝ)) ⊆ ⋃ a, (Ψ a).target)
    (δ₁ : ℝ) (hδ₁ : 0 < δ₁) :
    let Ω₂ : Set (Fin (k + 1) → ℝ) := {x ∈ (Ω : Set (Fin (k + 1) → ℝ)) |
      ENNReal.ofReal (δ₁ / 2) ≤ ⨅ y ∈ frontier (Ω : Set (Fin (k + 1) → ℝ)),
        ENNReal.ofReal (len (x - y))}
    let covered : Set (Fin (k + 1) → ℝ) :=
      match P with
      | .neumann => closure (Ω : Set (Fin (k + 1) → ℝ))
      | .dirichlet => Ω₂
    ∃ (B₀ : ℕ) (O : Fin B₀ → Set (Fin (k + 1) → ℝ)) (η : Fin B₀ → (Fin (k + 1) → ℝ) → ℝ)
      (c : Fin B₀ → Fin (k + 1) → ℝ) (r : Fin B₀ → ℝ),
      (∀ β, O β ⊆ P.carrier Ω ∧ ContDiff ℝ ∞ (η β) ∧ HasCompactSupport (η β) ∧
        tsupport (η β) ⊆ (euclidBall (c β) (r β) : Set (Fin (k + 1) → ℝ)) ∧ ∀ x, 0 ≤ η β x) ∧
      (∀ β, 0 < r β ∧
        (match P with
        | .neumann => r β < δ₁ / 12
        | .dirichlet => c β ∈ Ω₂ ∧ r β = δ₁ / 24) ∧
        ((O β = (euclidBall (c β) (r β) : Set _) ∧ closure (O β) ⊆ Ω) ∨
          (P = .neumann ∧ c β ∈ frontier (Ω : Set (Fin (k + 1) → ℝ)) ∧
            O β = (euclidBall (c β) (r β) : Set _) ∩ closure (Ω : Set (Fin (k + 1) → ℝ)) ∧
            ∃ a, closure (euclidBall (c β) (r β) : Set (Fin (k + 1) → ℝ)) ⊆ (Ψ a).target))) ∧
      covered ⊆ ⋃ β, O β ∧
      (match P with
      | .neumann => ∀ x ∈ covered, ∑ β, η β x = 1
      | .dirichlet => (∀ x, ∑ β, η β x ≤ 1) ∧ ∀ x ∈ covered, ∑ β, η β x = 1) ∧
      ∀ β, Metric.ediam
        ((WithLp.toLp 2 : (Fin (k + 1) → ℝ) → EuclideanSpace ℝ (Fin (k + 1))) '' O β) <
          ENNReal.ofReal (δ₁ / 6) := by
  classical
  intro Ω₂ covered
  have hcovered : IsCompact covered := by
    cases P
    · exact compact_inner_set Ω hΩb (half_pos hδ₁)
    · exact hΩb.isCompact_closure
  have hball (x : covered) : ∃ r : ℝ, 0 < r ∧
      (match P with
      | .neumann => r < δ₁ / 12
      | .dirichlet => (x : Fin (k + 1) → ℝ) ∈ Ω₂ ∧ r = δ₁ / 24) ∧
      (closure (euclidBall (x : Fin (k + 1) → ℝ) r : Set (Fin (k + 1) → ℝ)) ⊆ Ω ∨
        P = .neumann ∧ (x : Fin (k + 1) → ℝ) ∈ frontier (Ω : Set (Fin (k + 1) → ℝ)) ∧
          ∃ a, closure (euclidBall (x : Fin (k + 1) → ℝ) r : Set (Fin (k + 1) → ℝ)) ⊆ (Ψ
              a).target) := by
    cases P with
    | dirichlet =>
      have hx : (x : Fin (k + 1) → ℝ) ∈ Ω₂ := x.property
      exact ⟨δ₁ / 24, by positivity, ⟨hx, rfl⟩, Or.inl
        (inner_ball_closure_subset Ω hδ₁ hx.1 hx.2)⟩
    | neumann =>
      by_cases hx : (x : Fin (k + 1) → ℝ) ∈ (Ω : Set (Fin (k + 1) → ℝ))
      · obtain ⟨r, hr, hsmall, hcl⟩ := exists_small_euclidBall Ω.isOpen hx
          (show 0 < δ₁ / 12 by positivity)
        exact ⟨r, hr, hsmall, Or.inl hcl⟩
      · have hfront : (x : Fin (k + 1) → ℝ) ∈ frontier (Ω : Set (Fin (k + 1) → ℝ)) := by
          rw [Ω.isOpen.frontier_eq]
          exact ⟨x.property, hx⟩
        obtain ⟨a, ha⟩ := mem_iUnion.1 (hΨcover hfront)
        obtain ⟨r, hr, hsmall, hcl⟩ := exists_small_euclidBall (Ψ a).open_target ha
          (show 0 < δ₁ / 12 by positivity)
        exact ⟨r, hr, hsmall, Or.inr ⟨rfl, hfront, a, hcl⟩⟩
  choose radius hpos hsmall hclosure using hball
  let ball (x : covered) : Set (Fin (k + 1) → ℝ) := euclidBall (x : Fin (k + 1) → ℝ) (radius x)
  obtain ⟨s, hs⟩ := hcovered.elim_finite_subcover ball
    (fun x => (euclidBall (x : Fin (k + 1) → ℝ) (radius x)).isOpen) (fun x hx =>
      mem_iUnion.2 ⟨⟨x, hx⟩, mem_euclidBall_self x (hpos ⟨x, hx⟩)⟩)
  let center (β : Fin s.card) : covered := (s.equivFin.symm β : s).val
  let U (β : Fin s.card) : Set (Fin (k + 1) → ℝ) := ball (center β)
  have hcoverU : covered ⊆ ⋃ β, U β := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hs hx)
    exact mem_iUnion.2 ⟨s.equivFin ⟨y, hy⟩, by simpa [U, center] using hxy⟩
  obtain ⟨η, hη, hsum, V, -, hV, hone⟩ := lem_cover.smooth_partition covered hcovered U
    (fun β => (euclidBall (center β : Fin (k + 1) → ℝ) (radius (center β))).isOpen) hcoverU
  let O (β : Fin s.card) := match P with
    | .neumann => U β ∩ closure (Ω : Set (Fin (k + 1) → ℝ))
    | .dirichlet => U β
  have hOsub (β : Fin s.card) : O β ⊆ U β := by
    cases P
    · exact Subset.rfl
    · exact inter_subset_left
  have hinternal {β : Fin s.card} (hcl : closure (U β) ⊆ Ω) : O β = U β := by
    cases P
    · rfl
    · exact inter_eq_left.mpr (subset_closure.trans (hcl.trans subset_closure))
  refine ⟨s.card, O, η, fun β => center β, fun β => radius (center β), ?_, ?_, ?_, ?_, ?_⟩
  · intro β
    obtain ⟨hηsmooth, hηcompact, hηsupport, hηpos⟩ := hη β
    refine ⟨?_, hηsmooth, hηcompact, hηsupport, hηpos⟩
    cases P
    · exact (hclosure (center β)).elim (fun h => subset_closure.trans h)
        (fun h => Problem.noConfusion h.1)
    · exact inter_subset_right
  · intro β
    refine ⟨hpos (center β), hsmall (center β), ?_⟩
    rcases hclosure (center β) with hcl | ⟨hP, hfront, ha⟩
    · exact Or.inl ⟨hinternal hcl, (hinternal hcl).symm ▸ hcl⟩
    · exact Or.inr ⟨hP, hfront, by subst P; rfl, ha⟩
  · intro x hx
    obtain ⟨β, hβ⟩ := mem_iUnion.1 (hcoverU hx)
    refine mem_iUnion.2 ⟨β, ?_⟩
    cases P
    · exact hβ
    · exact ⟨hβ, hx⟩
  · cases P
    · exact ⟨hsum, fun x hx => hone x (hV hx)⟩
    · exact fun x hx => hone x (hV hx)
  · intro β
    have hr : radius (center β) < δ₁ / 12 := by
      have h := hsmall (center β)
      cases P
      · change _ ∧ radius (center β) = δ₁ / 24 at h
        linarith [h.2]
      · exact h
    exact (ediam_patch_le (hOsub β)).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (show 0 < δ₁ / 6 by positivity)).2 (by linarith))

end PLaplace.Paper

end
