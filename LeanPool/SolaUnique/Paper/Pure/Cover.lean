/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Pure.BPsi
public import LeanPool.SolaUnique.Paper.Pure.Separation.Neighborhoods
public import LeanPool.SolaUnique.Paper.Pure.Cover.Partition
public import LeanPool.SolaUnique.Paper.Pure.Cover.PatchType
public import LeanPool.SolaUnique.Library.Sobolev.BallEmbedding.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Topology.Algebra.Support

/-!
# Adapted cover (`lem:cover`)

Lemma `lem:cover`, in the setting of Subsection
`ssec:separated`: compact, pairwise disjoint `K¹, …, K⁴ ⊂ 𝓜`, `δ₀` and `𝒩ⁱ` as in
Lemma `lem:separation` (`separationGap`, `separationNbhd`), and the boundary charts
`(𝒰_a, Ψ_a)` of (eq:charts). "Set `δ₁ := min{δ₀, 1}` in the Neumann problem and
`δ₁ := min{δ₀, 1, dist(⋃ᵢ Kⁱ, ∂Ω)}` in the Dirichlet problem. There exist finitely many sets
`O_1, …, O_{B₀} ⊂ 𝓜` and functions `η_1, …, η_{B₀} ∈ C_c^∞(ℝⁿ)`, `η_β ≥ 0`, with the following
properties. (a) Each `O_β` is either an interior patch, that is, an open ball such that
`closure O_β ⊂ Ω`, or, in the Neumann problem only, a boundary patch `O_β = B ∩ Ω̄`, where `B` is an
open ball centered on `∂Ω` such that `closure B ⊂ 𝒰_a` for some boundary chart `(𝒰_a, Ψ_a)`. In
both cases `supp η_β` is contained in the corresponding ball. (b) Each `O_β` is either contained in
`𝒩ⁱ` for exactly one `i` (a patch of type `i`), or it is disjoint from
`{x : dist(x, ⋃ᵢ Kⁱ) ≤ δ₁/6}` (a source-free patch). (c) In the Neumann problem `∑_β η_β = 1` on
`Ω̄`. In the Dirichlet problem `∑_β η_β ≤ 1` on `ℝⁿ` and `∑_β η_β = 1` on
`Ω₂ := {x ∈ Ω : dist(x, ∂Ω) ≥ δ₁/2}`."

* The lemma uses only the pieces `Kⁱ` (compact, pairwise disjoint, in `𝓜 = P.carrier Ω`) and the
  charts, not the measures `λ̂ⁱ`. The charts are a finite family `Ψ_a` of boundary charts
  (`IsBoundaryChart`, dimension `n = k + 1`) whose targets `𝒰_a` cover `∂Ω`, as given by
  `eq_charts`.
* Distances are Euclidean infima in `ℝ≥0∞` (`dist(x, ∅) = ∞`), as in `separationNbhd`; `δ₁` is the
  real number `min{δ₀, 1, D}` with `D = dist(⋃ᵢ Kⁱ, ∂Ω)` (Dirichlet) or `D = ∞` (Neumann), which
  lies
  in `(0, 1]` because of the `1`.
* Open balls are Euclidean (`euclidBall`); "supp" is `tsupport`. Patches are subsets of `ℝⁿ`
  contained in `𝓜`; `𝒩ⁱ ⊂ 𝓜` is read in `ℝⁿ` through `Subtype.val`. "Exactly one `i`" is `∃!`.
-/

@[expose] public section

open scoped ContDiff

namespace PLaplace.Paper

private theorem dirichlet_piece_frontier_gap_pos {n : ℕ}
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (K : Set ↥(Problem.dirichlet.carrier Ω)) (hK : IsCompact K) :
    0 < ⨅ (x ∈ K) (y ∈ frontier (Ω : Set (Fin n → ℝ))),
      ENNReal.ofReal (len ((x : Fin n → ℝ) - y)) := by
  let F := frontier (Ω : Set (Fin n → ℝ))
  have hF : IsCompact F :=
    hΩb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  rcases (K ×ˢ F).eq_empty_or_nonempty with hempty | hne
  · refine ENNReal.zero_lt_top.trans_le (le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_)
    have hxy := Set.mk_mem_prod hx hy
    rw [hempty] at hxy
    exact hxy.elim
  · have hcont : Continuous fun z : ↥(Problem.dirichlet.carrier Ω) × (Fin n → ℝ) =>
        len ((z.val : Fin n → ℝ) - z.property) :=
      continuous_len.comp ((continuous_subtypeVal.comp continuous_fst).sub continuous_snd)
    obtain ⟨z, hz, hmin⟩ := (hK.prod hF).exists_isMinOn hne hcont.continuousOn
    have hzpos : 0 < len ((z.1 : Fin n → ℝ) - z.2) := by
      refine lt_of_le_of_ne (len_nonneg _) fun hzero => ?_
      have heq := A17_eq_of_len_sub_eq_zero hzero.symm
      have hy : z.2 ∈ closure (Ω : Set (Fin n → ℝ)) \ (Ω : Set (Fin n → ℝ)) := by
        rw [← Ω.isOpen.frontier_eq]
        exact hz.2
      exact hy.2 (heq ▸ z.1.property)
    refine (ENNReal.ofReal_pos.mpr hzpos).trans_le
      (le_iInf₂ fun x hx => le_iInf₂ fun y hy => ?_)
    exact ENNReal.ofReal_le_ofReal (isMinOn_iff.mp hmin (x, y) (Set.mk_mem_prod hx hy))

/-- `lem:cover`: the adapted cover `{(O_β, η_β)}`. -/
theorem lem_cover {k : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin (k + 1) → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin (k + 1) → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin (k + 1) → ℝ)))
    {m : ℕ} (Ψ : Fin m → OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ))
    (hΨ : ∀ a, IsBoundaryChart Ω (Ψ a))
    (hΨcover : frontier (Ω : Set (Fin (k + 1) → ℝ)) ⊆ ⋃ a, (Ψ a).target)
    (K : Fin 4 → Set ↥(P.carrier Ω)) (hK : ∀ i, IsCompact (K i))
    (hdisj : Pairwise (Function.onFun Disjoint K)) :
    -- `dist(x, A)` for `A ⊆ ℝⁿ`, and `dist(x, ⋃ᵢ Kⁱ)`
    let distTo : (Fin (k + 1) → ℝ) → Set (Fin (k + 1) → ℝ) → ENNReal := fun x A =>
      ⨅ y ∈ A, ENNReal.ofReal (len (x - y))
    let distK : (Fin (k + 1) → ℝ) → ENNReal := fun x =>
      ⨅ (i : Fin 4) (y ∈ K i), ENNReal.ofReal (len (x - (y : Fin (k + 1) → ℝ)))
    let δ₁ : ℝ :=
      (min (separationGap P Ω K hK hdisj)
        (min 1 (match P with
          | .dirichlet => ⨅ (i : Fin 4) (y ∈ K i),
              distTo (y : Fin (k + 1) → ℝ) (frontier (Ω : Set (Fin (k + 1) → ℝ)))
          | .neumann => ⊤))).toReal
    ∃ (B₀ : ℕ) (O : Fin B₀ → Set (Fin (k + 1) → ℝ)) (η : Fin B₀ → (Fin (k + 1) → ℝ) → ℝ),
      (∀ β, O β ⊆ P.carrier Ω ∧ ContDiff ℝ ∞ (η β) ∧ HasCompactSupport (η β) ∧
        ∀ x, 0 ≤ η β x) ∧
      -- (a)
      (∀ β,
        (∃ (x₀ : Fin (k + 1) → ℝ) (r : ℝ), 0 < r ∧ O β = (euclidBall x₀ r : Set _) ∧
          closure (O β) ⊆ (Ω : Set (Fin (k + 1) → ℝ)) ∧
          tsupport (η β) ⊆ (euclidBall x₀ r : Set (Fin (k + 1) → ℝ))) ∨
        (P = Problem.neumann ∧
          ∃ (x₀ : Fin (k + 1) → ℝ) (r : ℝ), 0 < r ∧ x₀ ∈ frontier (Ω : Set (Fin (k + 1) → ℝ)) ∧
            O β = (euclidBall x₀ r : Set _) ∩ closure (Ω : Set (Fin (k + 1) → ℝ)) ∧
            (∃ a, closure (euclidBall x₀ r : Set (Fin (k + 1) → ℝ)) ⊆ (Ψ a).target) ∧
            tsupport (η β) ⊆ (euclidBall x₀ r : Set (Fin (k + 1) → ℝ)))) ∧
      -- (b)
      (∀ β,
        (∃! i : Fin 4, O β ⊆ Subtype.val '' separationNbhd P Ω K hK hdisj i) ∨
        Disjoint (O β) {x | distK x ≤ ENNReal.ofReal (δ₁ / 6)}) ∧
      -- (c)
      (match P with
        | .neumann => ∀ x ∈ closure (Ω : Set (Fin (k + 1) → ℝ)), ∑ β, η β x = 1
        | .dirichlet => (∀ x, ∑ β, η β x ≤ 1) ∧
            ∀ x ∈ (Ω : Set (Fin (k + 1) → ℝ)),
              ENNReal.ofReal (δ₁ / 2) ≤ distTo x (frontier (Ω : Set (Fin (k + 1) → ℝ))) →
              ∑ β, η β x = 1) := by
  intro distTo distK δ₁
  let D : ENNReal := match P with
    | .dirichlet => ⨅ (i : Fin 4) (y ∈ K i),
        distTo (y : Fin (k + 1) → ℝ) (frontier (Ω : Set (Fin (k + 1) → ℝ)))
    | .neumann => ⊤
  let G := separationGap P Ω K hK hdisj
  have hD : 0 < D := by
    cases P
    · exact A17_iInf_pos fun i => dirichlet_piece_frontier_gap_pos Ω hΩb (K i) (hK i)
    · exact ENNReal.zero_lt_top
  have hG : 0 < G := (separationNbhd_spec P Ω K hK hdisj).1
  have hδle_one : min G (min 1 D) ≤ 1 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hδfinite : min G (min 1 D) ≠ ⊤ :=
    (hδle_one.trans_lt ENNReal.one_lt_top).ne
  have hδpos : 0 < δ₁ :=
    ENNReal.toReal_pos (ne_of_gt (lt_min hG (lt_min zero_lt_one hD))) hδfinite
  have hδgap : ENNReal.ofReal δ₁ ≤ G :=
    ENNReal.ofReal_toReal_le.trans (min_le_left _ _)
  obtain ⟨B₀, O, η, c, r, hO, hpatch, -, hsum, hdiam⟩ :=
    lem_cover.partition P Ω hΩb hΩc hΩL Ψ hΨ hΨcover δ₁ hδpos
  refine ⟨B₀, O, η, ?_, ?_, ?_, ?_⟩
  · intro β
    obtain ⟨hsub, hsmooth, hcompact, -, hnonneg⟩ := hO β
    exact ⟨hsub, hsmooth, hcompact, hnonneg⟩
  · intro β
    obtain ⟨hr, -, hcase⟩ := hpatch β
    have hsupp := (hO β).2.2.2.1
    rcases hcase with ⟨hball, hcl⟩ | ⟨hP, hfront, hball, ha⟩
    · exact Or.inl ⟨c β, r β, hr, hball, hcl, hsupp⟩
    · exact Or.inr ⟨hP, c β, r β, hr, hfront, hball, ha, hsupp⟩
  · intro β
    obtain ⟨htype, hfree⟩ :=
      lem_cover.patch_type P Ω K hK hdisj δ₁ hδpos hδgap (O β) (hO β).1 (hdiam β)
    by_cases h : ∃ i : Fin 4,
        (O β ∩ {x | (⨅ y ∈ K i, ENNReal.ofReal (len (x - (y : Fin (k + 1) → ℝ)))) ≤
          ENNReal.ofReal (δ₁ / 6)}).Nonempty
    · obtain ⟨i, hi⟩ := h
      exact Or.inl ⟨i, (htype i hi).2.1, (htype i hi).2.2⟩
    · exact Or.inr (hfree h)
  · cases P
    · exact ⟨hsum.1, fun x hx hd => hsum.2 x ⟨hx, hd⟩⟩
    · exact hsum

end PLaplace.Paper

end
