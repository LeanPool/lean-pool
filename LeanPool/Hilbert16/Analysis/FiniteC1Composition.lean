/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Data.List.Range
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Topology.UniformSpace.HeineCantor
public import LeanPool.Hilbert16.Analysis.UniformVaryingComposition
public import LeanPool.Hilbert16.Analysis.UniformImageInterior
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Topology.MetricSpace.Algebra
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Finite composition in C¹ with control of intermediate domains

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–280;
`coord/PROOF_ROUTE.md`, Section 2, items 4–5. DAG node: `G11_FiniteC1Composition`.

The source passes from finitely many rescaled segment limits to the limit of every prefix.
This module states the analytic composition step, with explicit compact input intervals and
strict intermediate image margins. Geometric trajectory and first-return assertions belong
to the separate host nodes.

All functions are real functions with C¹ restrictions to specified open neighborhoods.
Their values outside the legal domains are unused. Prefixes are explicit finite folds in
traversal order, including the identity prefix. No new evaluator or regularity predicate is
defined. Uniform convergence concerns values and ordinary spatial derivatives separately.
-/

@[expose] public section

namespace Hilbert16

open Set Filter
open scoped Topology

/-- Finite compositions of convergent C¹ segments converge in C¹ on a compact legal tube.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, lines 269–280,
and the ten-step agent expansion in DAG node `G11_FiniteC1Composition`.

The segments are indexed from zero: `f k` acts from section `k` to section `k + 1`.
Only indices `k < S` are used. The prefix `F k` applies the first `k` segments, so
`F 0 = id` and `F (k + 1) = f k ∘ F k`; the perturbed prefix has the same order.
The local folds compute these maps, rather than assuming a family of prefix identities.

The compact intervals are `Icc a b` and `Icc (lower k) (upper k)`. No ordering hypothesis
on their endpoints is needed: empty intervals are allowed. The margin premise includes
the identity and final prefixes. The open C¹ neighborhoods supplied by `hparam` may vary
with the parameter. Its eventual finite conjunction is equivalent to a separate small
parameter threshold for each of the finitely many segments. No joint parameter regularity
is assumed. The two convergence hypotheses are only on the compact segment input intervals.

The conclusion records uniform convergence for each prefix and a single positive parameter
threshold with one open input neighborhood for all prefixes. Finiteness also gives a common
threshold for any prescribed convergence accuracy. `MapsTo` on that open neighborhood
certifies that each intermediate argument stays inside its own section interval. The final
conditional clause gives one positive lower bound on all these values when every section
interval is positive. The final section interval need not equal the initial one, and the
full composite need not preserve the starting compact interval.

Natural-language proof:

1. All derivatives are in the spatial variable. If `Icc a b` is empty, choose the empty
   input neighborhood; convergence, image containment and the optional positive lower bound
   are vacuous. Otherwise `a ≤ b`. The strict image margins then force each section interval
   to have nonempty interior. When `S = 0`, the sole map is the identity with derivative one.

2. Build an open exact domain containing `Icc a b` on which all exact prefixes are C¹ and
   have images in their respective section interiors. Start with the interior of section
   zero. At each step restrict the preceding domain by the inverse image of the next
   segment's open C¹ domain, compose using `HasDerivAt.comp`, and restrict by the inverse
   image of the next section interior. Continuity makes these restrictions open, and the
   given image margins keep the original compact interval inside them. After finitely many
   steps there is one such open set `V` for every prefix.

3. `IsCompact.exists_thickening_subset_open` gives `δ > 0` with the open δ-thickening of
   `Icc a b` contained in `V`. Set `J = Icc (a - δ/2) (b + δ/2)`. Then `J ⊆ V` and the
   original interval lies in its interior. Each exact image `F k '' J` is compact by
   `IsCompact.image_of_continuousOn`. Apply the thickening lemma again to obtain a fixed
   positive image buffer `η_k` inside the interior of section `k`. We carry out the
   convergence induction on `J`; no convergence outside the original section intervals
   has been assumed or is used.

4. Induct on the prefix length. The identity prefix is exact. Suppose the previous
   perturbed prefix `gσ` is C¹ near `J`, has its image in the previous section interior,
   and converges uniformly with its derivative to `g`. Intersect the previous parameter
   threshold with that for the next segment's C¹ regularity. By continuity, restrict its
   input neighborhood using the inverse image of the next segment's C¹ domain. This gives
   a genuine local C¹ composition before any derivative estimate is made. Its derivative
   is `(fσ' ∘ gσ) * gσ'` by the scalar chain rule.

5. Both `gσ(J)` and `g(J)` lie in the compact next-input interval `K`. The limiting
   segment `f` is uniformly continuous there by Heine-Cantor. Given `ε > 0`, choose `d > 0`
   so points of `K` within `d` have their `f` values within `ε/2`. Eventually the inner
   error is less than `d` throughout `J`, and the outer segment error is less than `ε/2`
   throughout `K`. Split the composite error into
   `fσ(gσ(x)) - f(gσ(x))` and `f(gσ(x)) - f(g(x))`. The triangle inequality bounds their
   sum by `ε`, uniformly on `J`. The metric characterization of `TendstoUniformlyOn`
   proves convergence of the next prefix's values.

6. The derivative `f'` is continuous on `K` because the exact segment is C¹ on an open
   neighborhood. Repeat the same two-error estimate using its uniform continuity and
   the given segment derivative convergence. It gives uniform convergence of
   `Aσ = fσ' ∘ gσ` to `A = f' ∘ g` on `J`. No second derivative or uniform continuity
   of the varying segment derivatives is required.

7. Put `Bσ = gσ'` and `B = g'`. The induction gives uniform convergence `Bσ → B`.
   Continuity on `J` supplies nonnegative constants `M_A, M_B` bounding `|A|, |B|`.
   The registered compact-bound leaf may be applied after translating `J` to a symmetric
   interval about zero. Uniform convergence with error one gives `|Bσ| ≤ M_B + 1`
   eventually. For arbitrary `ε > 0`, require both factor errors to be less than
   `ε / (2 * (M_A + M_B + 2))`. Expanding
   `Aσ * Bσ - A * B = (Aσ - A) * Bσ + A * (Bσ - B)` bounds the product error by
   `(M_B + 1) * |Aσ - A| + M_A * |Bσ - B| < ε`. Thus the exact and perturbed chain-rule
   identities give uniform convergence of the next prefix's ordinary derivative.

8. Apply value convergence with accuracy `η_k` from step 3. The next perturbed image of
   `J` lies in the prescribed section interior for all small parameters. This closes the
   induction, including domain containment. Intersect the finitely many regularity and
   image conditions and use `mem_nhdsGT_iff_exists_Ioo_subset` to obtain one positive
   threshold `ε₀`. A separate finite intersection gives simultaneous convergence at any
   requested accuracy; that accuracy threshold is allowed to vary.

9. Restrict the convergence statements to `Icc a b`. Set `U = interior J`, which contains
   that original compact interval. For every `σ ∈ Ioo 0 ε₀`, all prefixes map `U ⊆ J`
   into their respective section interiors. Each segment is C¹ there, so induction with
   the chain rule gives C¹ regularity of every prefix on this fixed `U`. Thus derivatives
   at endpoints, including a singleton input interval, are ordinary neighborhood derivatives.

10. If every section interval is positive, its lower endpoint is strictly positive in
    the nonempty case. The minimum of their finitely many lower endpoints is a positive
    bound for all prefix values on `U`, for every parameter below the same threshold.
    In the empty-input case choose `U = ∅` and any positive bound. At no point was the
    final interval required to equal the initial one or the full composite to be a self-map.

This theorem is the sole named stage-2 proof obligation in the module.
-/
theorem finite_c1_composition (S : ℕ) (a b : ℝ) (lower upper : ℕ → ℝ)
    (f : ℕ → ℝ → ℝ) (fParam : ℝ → ℕ → ℝ → ℝ)
    (hregular : ∀ k < S, ∃ V : Set ℝ,
      IsOpen V ∧ Icc (lower k) (upper k) ⊆ V ∧ ContDiffOn ℝ 1 (f k) V)
    (hparam : ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ k < S, ∃ V : Set ℝ,
      IsOpen V ∧ Icc (lower k) (upper k) ⊆ V ∧ ContDiffOn ℝ 1 (fParam σ k) V)
    (hvalue : ∀ k < S,
      TendstoUniformlyOn (fun σ ↦ fParam σ k) (f k) (𝓝[>] (0 : ℝ))
        (Icc (lower k) (upper k)))
    (hderivative : ∀ k < S,
      TendstoUniformlyOn (fun σ ↦ deriv (fParam σ k)) (deriv (f k)) (𝓝[>] (0 : ℝ))
        (Icc (lower k) (upper k))) :
    let F : ℕ → ℝ → ℝ := fun k x ↦ (List.range k).foldl (fun y j ↦ f j y) x
    let FParam : ℝ → ℕ → ℝ → ℝ := fun σ k x ↦
      (List.range k).foldl (fun y j ↦ fParam σ j y) x
    (∀ k ≤ S, MapsTo (F k) (Icc a b) (interior (Icc (lower k) (upper k)))) →
    (∀ k ≤ S,
      TendstoUniformlyOn (fun σ ↦ FParam σ k) (F k) (𝓝[>] (0 : ℝ)) (Icc a b) ∧
      TendstoUniformlyOn (fun σ ↦ deriv (FParam σ k)) (deriv (F k))
        (𝓝[>] (0 : ℝ)) (Icc a b)) ∧
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ U : Set ℝ,
      IsOpen U ∧ Icc a b ⊆ U ∧
      (∀ σ ∈ Ioo 0 ε₀, ∀ k ≤ S,
        ContDiffOn ℝ 1 (FParam σ k) U ∧
        MapsTo (FParam σ k) U (interior (Icc (lower k) (upper k)))) ∧
      ((∀ k ≤ S, Icc (lower k) (upper k) ⊆ Ioi 0) →
        ∃ m : ℝ, 0 < m ∧ ∀ σ ∈ Ioo 0 ε₀, ∀ k ≤ S, ∀ x ∈ U, m ≤ FParam σ k x) := by
  let F : ℕ → ℝ → ℝ := fun k x ↦ (List.range k).foldl (fun y j ↦ f j y) x
  let P : ℝ → ℕ → ℝ → ℝ := fun σ k x ↦
    (List.range k).foldl (fun y j ↦ fParam σ j y) x
  change (∀ k ≤ S, MapsTo (F k) (Icc a b) (interior (Icc (lower k) (upper k)))) →
    (∀ k ≤ S,
      TendstoUniformlyOn (fun σ ↦ P σ k) (F k) (𝓝[>] (0 : ℝ)) (Icc a b) ∧
      TendstoUniformlyOn (fun σ ↦ deriv (P σ k)) (deriv (F k))
        (𝓝[>] (0 : ℝ)) (Icc a b)) ∧
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ U : Set ℝ,
      IsOpen U ∧ Icc a b ⊆ U ∧
      (∀ σ ∈ Ioo 0 ε₀, ∀ k ≤ S,
        ContDiffOn ℝ 1 (P σ k) U ∧
        MapsTo (P σ k) U (interior (Icc (lower k) (upper k)))) ∧
      ((∀ k ≤ S, Icc (lower k) (upper k) ⊆ Ioi 0) →
        ∃ m : ℝ, 0 < m ∧ ∀ σ ∈ Ioo 0 ε₀, ∀ k ≤ S, ∀ x ∈ U, m ≤ P σ k x)
  intro hmargin
  have F0 : F 0 = id := rfl
  have P0 (σ : ℝ) : P σ 0 = id := rfl
  have Fs (k : ℕ) : F (k + 1) = f k ∘ F k := by
    funext x
    simp [F, List.range_succ, List.foldl_append]
  have Ps (σ : ℝ) (k : ℕ) : P σ (k + 1) = fParam σ k ∘ P σ k := by
    funext x
    simp [P, List.range_succ, List.foldl_append]
  have hdom : ∀ k ≤ S, ∃ V : Set ℝ, IsOpen V ∧ Icc a b ⊆ V ∧
      ∀ j ≤ k, ContDiffOn ℝ 1 (F j) V ∧
        MapsTo (F j) V (interior (Icc (lower j) (upper j))) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨interior (Icc (lower 0) (upper 0)), isOpen_interior,
        hmargin 0 (Nat.zero_le S), ?_⟩
      intro j hj
      have : j = 0 := Nat.eq_zero_of_le_zero hj
      subst j
      exact ⟨contDiffOn_id, fun _ hx ↦ hx⟩
    | succ k ih =>
      intro hk
      obtain ⟨V, hVo, hIV, hV⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨D, hDo, hKD, hD⟩ := hregular k (Nat.lt_of_succ_le hk)
      let W := V ∩ (F k) ⁻¹' D
      have hWo : IsOpen W := (hV k le_rfl).1.continuousOn.isOpen_inter_preimage hVo hDo
      have hIW : Icc a b ⊆ W := fun x hx ↦
        ⟨hIV hx, hKD (interior_subset (hmargin k (Nat.le_of_succ_le hk) hx))⟩
      have hFW : ContDiffOn ℝ 1 (F (k + 1)) W := by
        rw [Fs]
        exact hD.comp ((hV k le_rfl).1.mono inter_subset_left) inter_subset_right
      refine ⟨W ∩ (F (k + 1)) ⁻¹' interior (Icc (lower (k + 1)) (upper (k + 1))),
        hFW.continuousOn.isOpen_inter_preimage hWo isOpen_interior,
        (fun x hx ↦ ⟨hIW hx, hmargin (k + 1) hk hx⟩), ?_⟩
      intro j hj
      rcases Nat.eq_or_lt_of_le hj with rfl | hj
      · exact ⟨hFW.mono inter_subset_left, inter_subset_right⟩
      · exact ⟨(hV j (Nat.le_of_lt_succ hj)).1.mono
            (inter_subset_left.trans inter_subset_left),
          (hV j (Nat.le_of_lt_succ hj)).2.mono_left
            (inter_subset_left.trans inter_subset_left)⟩
  obtain ⟨V, hVo, hIV, hV⟩ := hdom S le_rfl
  obtain ⟨J, hJ, hIJ, hJV⟩ := exists_compact_between isCompact_Icc hVo hIV
  have hFJ (k : ℕ) (hk : k ≤ S) : ContinuousOn (F k) J :=
    (hV k hk).1.continuousOn.mono hJV
  have hFdJ (k : ℕ) (hk : k ≤ S) : ContinuousOn (deriv (F k)) J :=
    ((hV k hk).1.continuousOn_deriv_of_isOpen hVo le_rfl).mono hJV
  have hmapJ (k : ℕ) (hk : k ≤ S) :
      MapsTo (F k) J (interior (Icc (lower k) (upper k))) :=
    (hV k hk).2.mono_left hJV
  have hind : ∀ k ≤ S,
      TendstoUniformlyOn (fun σ ↦ P σ k) (F k) (𝓝[>] (0 : ℝ)) J ∧
      TendstoUniformlyOn (fun σ ↦ deriv (P σ k)) (deriv (F k)) (𝓝[>] (0 : ℝ)) J ∧
      ∀ᶠ σ in 𝓝[>] (0 : ℝ),
        (∀ x ∈ J, ContDiffAt ℝ 1 (P σ k) x) ∧
        MapsTo (P σ k) J (interior (Icc (lower k) (upper k))) := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine ⟨?_, ?_, Eventually.of_forall ?_⟩
      · rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        exact Eventually.of_forall fun _ x _ ↦ by simpa [P0, F0] using hε
      · rw [Metric.tendstoUniformlyOn_iff]
        intro ε hε
        exact Eventually.of_forall fun _ x _ ↦ by simpa [P0, F0] using hε
      · intro σ
        exact ⟨fun _ _ ↦ contDiffAt_id, hmapJ 0 hk⟩
    | succ k ih =>
      intro hk
      have hkS := Nat.le_of_succ_le hk
      have hklt := Nat.lt_of_succ_le hk
      obtain ⟨hv, hd, hr⟩ := ih hkS
      obtain ⟨D, hDo, hKD, hD⟩ := hregular k hklt
      have hfK := hD.continuousOn.mono hKD
      have hdfK := (hD.continuousOn_deriv_of_isOpen hDo le_rfl).mono hKD
      have hgm : MapsTo (F k) J (Icc (lower k) (upper k)) :=
        (hmapJ k hkS).mono_right interior_subset
      have hgpm : ∀ᶠ σ in 𝓝[>] (0 : ℝ), MapsTo (P σ k) J
          (Icc (lower k) (upper k)) := hr.mono fun _ h ↦ h.2.mono_right interior_subset
      have hvnext : TendstoUniformlyOn (fun σ ↦ P σ (k + 1)) (F (k + 1))
          (𝓝[>] (0 : ℝ)) J := by
        simpa only [Ps, Fs, Function.comp_def] using uniform_varying_composition
          (isCompact_Icc.uniformContinuousOn_of_continuous hfK) (hvalue k hklt) hv hgm hgpm
      have hA := uniform_varying_composition
        (isCompact_Icc.uniformContinuousOn_of_continuous hdfK)
        (hderivative k hklt) hv hgm hgpm
      have hprod := hA.tendstoLocallyUniformlyOn.mul₀ hd.tendstoLocallyUniformlyOn
        (hdfK.comp (hFJ k hkS) hgm) (hFdJ k hkS)
      have hprodU := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hJ).mp hprod
      have hdeq : EqOn (fun x ↦ deriv (f k) (F k x) * deriv (F k) x)
          (deriv (F (k + 1))) J := by
        intro x hx
        rw [Fs, deriv_comp]
        · exact (hD.contDiffAt (hDo.mem_nhds (hKD (hgm hx)))).differentiableAt one_ne_zero
        · exact ((hV k hkS).1.contDiffAt (hVo.mem_nhds (hJV hx))).differentiableAt one_ne_zero
      have hpr : ∀ᶠ σ in 𝓝[>] (0 : ℝ),
          (∀ x ∈ J, ContDiffAt ℝ 1 (P σ (k + 1)) x) ∧
          EqOn (fun x ↦ deriv (fParam σ k) (P σ k x) * deriv (P σ k) x)
            (deriv (P σ (k + 1))) J := by
        filter_upwards [hr, hparam] with σ hs hp
        obtain ⟨Dp, hDpo, hKDp, hDp⟩ := hp k hklt
        have hout (x) (hx : x ∈ J) :=
          hDp.contDiffAt (hDpo.mem_nhds (hKDp (interior_subset (hs.2 hx))))
        constructor
        · intro x hx
          rw [Ps]
          exact (hout x hx).comp x (hs.1 x hx)
        · intro x hx
          rw [Ps, deriv_comp]
          · exact (hout x hx).differentiableAt one_ne_zero
          · exact (hs.1 x hx).differentiableAt one_ne_zero
      have hdnext : TendstoUniformlyOn (fun σ ↦ deriv (P σ (k + 1)))
          (deriv (F (k + 1))) (𝓝[>] (0 : ℝ)) J :=
        (hprodU.congr_right hdeq).congr (hpr.mono fun _ h ↦ h.2)
      refine ⟨hvnext, hdnext, ?_⟩
      filter_upwards [hpr, uniform_image_interior hJ (hFJ (k + 1) hk)
        isOpen_interior (hmapJ (k + 1) hk) hvnext] with σ hσ hmσ
      exact ⟨hσ.1, hmσ⟩
  refine ⟨fun k hk ↦ ⟨(hind k hk).1.mono (hIJ.trans interior_subset),
    (hind k hk).2.1.mono (hIJ.trans interior_subset)⟩, ?_⟩
  have hall : ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ k ≤ S,
      (∀ x ∈ J, ContDiffAt ℝ 1 (P σ k) x) ∧
      MapsTo (P σ k) J (interior (Icc (lower k) (upper k))) := by
    simpa only [Finset.mem_range, Nat.lt_succ_iff] using
      (Finset.range (S + 1)).eventually_all.mpr
        (fun k hk ↦ (hind k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).2.2)
  obtain ⟨ε, hε, hevent⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hall
  refine ⟨ε, hε, interior J, isOpen_interior, hIJ, ?_, ?_⟩
  · intro σ hσ k hk
    exact ⟨fun x hx ↦ ((hevent hσ k hk).1 x (interior_subset hx)).contDiffWithinAt,
      (hevent hσ k hk).2.mono_left interior_subset⟩
  · intro hpositive
    by_cases hne : (interior J).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      have he : ε / 2 ∈ Ioo 0 ε := ⟨half_pos hε, half_lt_self hε⟩
      have hlower : ∀ k ≤ S, 0 < lower k := by
        intro k hk
        have hv := interior_subset ((hevent he k hk).2 (interior_subset hx₀))
        exact hpositive k hk ⟨le_rfl, hv.1.trans hv.2⟩
      have hn : (Finset.range (S + 1)).Nonempty :=
        ⟨0, Finset.mem_range.mpr (Nat.succ_pos S)⟩
      refine ⟨(Finset.range (S + 1)).inf' hn lower, ?_, ?_⟩
      · exact (Finset.lt_inf'_iff hn).mpr fun k hk ↦
          hlower k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
      · intro σ hσ k hk x hx
        exact (Finset.inf'_le lower (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans
          (interior_subset ((hevent hσ k hk).2 (interior_subset hx))).1
    · exact ⟨1, zero_lt_one, fun _ _ _ _ x hx ↦ (hne ⟨x, hx⟩).elim⟩

end Hilbert16
