/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.AnalyticFamily
public import LeanPool.Hilbert16.Paper.Template
public import LeanPool.Hilbert16.Proof.ChainVariation
public import LeanPool.Hilbert16.Proof.FoldingBudget
public import LeanPool.Hilbert16.Proof.OuterTransport
public import Mathlib.Data.Finset.Sort

/-!
# The three-block template compiler

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, Theorem `thm:compiler`
and equation `eq:budget`, lines 90–99; construction and proof in §3, lines 289–378.
DAG node: `C10_Compiler`.

The output is another member of the existing `AnalyticFamily` class, with its whole
parameter family, exact inverse and short base retained. Terminal closure is the separate
node `C11_TerminalClosure`. The two budgets are unchanged, and there is no third-block return.
`C07_OuterTransport` is a proof dependency still awaiting its Lean declaration. The already
stated chain-variation and folding-budget modules are imported here.
-/

@[expose] public section

namespace Hilbert16

/-- Compile an `N`-pair template with `R` distinct simple real roots into an iterable
analytic family with `R * M` distinct simple interior first-variation zeros.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, Definition `def:family`
(lines 71–78), Theorem `thm:compiler` and equation `eq:budget` (lines 90–99), and
§3.1–3.3 (lines 289–378). This is DAG node `C10_Compiler`.

The kernel parameters are named `β` to distinguish them from the natural base budget `b`;
they are the source's `b_i`. The coefficients `γ` and `α` have no sign restriction.
`z` selects at least `R` roots through an injective enumeration; it does not exclude others
or impose an ordering. The ordinary derivative is Mathlib's `deriv`. Its nonzero value
already implies differentiability, since `deriv` is zero at a nondifferentiable point.

`Nonempty (AnalyticFamily n' b' (R * M))` asserts existence of actual word-family data,
including one common positive compact interval, a positive closed parameter radius,
legal forward and exact inverse words with analytic coefficients, exponent product one,
short base and inverse-base words, and strictly increasing simple interior variation zeros.
No uniform interval or radius across successive compiler applications is required.

Proof, assembling the nine steps of the DAG node:

1. If `R * M = 0`, keep the input family's words, interval, radius and short base,
   replace its selected roots by the empty enumeration, and take `n' = n`, `b' = b`.
   Both displayed budgets dominate these values for `N ≥ 1`. Otherwise `R, M > 0`;
   in particular the input interval `I` has nonempty interior. Put `B = W_0`,
   `V = ∂ξ W_ξ|0` and `g = V / B`; legality gives `B, B' > 0` on `I`.

2. Apply `C07_OuterTransport` with the selected template and variation roots. Translate
   the template roots by an integer ℓ and choose a sufficiently small positive rational θ
   to obtain the three-frequency template ψθ with `R` simple positive roots. On disjoint
   monotonicity neighborhoods of the `M` simple zeros of `g`, fix one large `T` such that
   ψθ(Tg) has `R * M` simple interior zeros. Next freeze an integer `m ≥ 1`, with all
   source parameters `-rT/m` inside the input radius, and then the positive weight
   parameter `L`. The coordinate χ = χ_L ∘ B is increasing and sends `I` to a positive
   compact interval `J` above one. Finally freeze an integer `h ≥ 1`. Choose it large
   enough for both root persistence in C07 and the eventual domain bounds of C09.
   These are sequential finite choices, independent of the new parameter `u`.

3. Retain the actual path data from C07, including the source maps, χ, registered states
   `C_j`, and outer coefficients `c_i`. There are `Q = 2N+2` source steps, `P = 2N+1`
   registered transitions and `P+1` registered states, including both endpoints.
   The first block returns to zero in one unregistered step; the third block does not
   return. C07 provides `R * M` distinct simple interior zeros of
   `q_h(z) = Σ_i c_i C_(j_i)(z)^(-h) / (z^(-h) C_(j_i)'(z))`.
   All denominators are nonzero on the common positive neighborhood.

4. Apply `FoldingBudget.folding_budget` to these same data. Its input words are the
   supplied base and inverse and the three frozen source words and their inverses.
   Its open partial homeomorphisms represent the same registered states on a common
   neighborhood. Thus their values and derivatives give the same `q_h` near its roots.
   Interleave `Θ_(i,u)(z) = (z^(h+1)+(h+1)c_i u)^(1/(h+1))` with transitions
   `C_(j_i) ∘ C_(j_(i-1))⁻¹`, obtaining the new family `U_u`. At zero the outer flows
   are identity, so `K = U_0 = C_Q`. C09 supplies actual forward and inverse words,
   analytic coefficients, product one and legal domains. Convert its fixed `Fin size`
   representation to `PositiveWordFamily` by `List.ofFn`; evaluation is the same
   `List.ofFn` word at every parameter and its length is `size`.

5. The common-domain argument uses the finitely many strictly positive intermediate
   values at parameter zero on compact sets. Continuity supplies uniform positive
   margins and a common open parameter neighborhood. For inverse words apply this to
   each inverse prefix evaluated at `U_u(z)`, `z ∈ J`; this gives legality on the
   moving image `U_u(J)`. Choose a smaller positive closed radius within that
   neighborhood. The base and its inverse are legal on `J` and `K(J)`. Use the open
   extensions from C07/C09 for shifted source inputs; the source interval need not be
   preserved by these maps. The only new parameter dependence in the constructed
   words consists of affine outer-flow translations; composition on the positive
   domains gives joint analyticity. Restrict the supplied inverse identities to `J`.

6. Apply `ChainVariation.chain_variation` to the same registered local diffeomorphisms.
   It gives the actual first variation `V_new(z) = K'(z) z^(-h) q_h(z)` on a neighborhood
   of `J`. Equality of the word evaluations for all sufficiently small `u` identifies
   this derivative with `forward.firstVariation`. The factor `A(z) = K'(z) z^(-h)`
   is positive and differentiable. At a selected zero `p`, the product rule gives
   `V_new'(p) = A'(p) q_h(p) + A(p) q_h'(p) = A(p) q_h'(p) ≠ 0`.
   Hence these same points are distinct simple interior zeros of the new variation.
   Sort this finite set in the real order to obtain the structure's strictly increasing
   `Fin (R * M)` enumeration.

7. C09 bounds both the forward family and its exact inverse by
   `Q(2n+2) + P(2b+4) + 2(P+1) = (4N+4)n + (4N+2)b + 16N+12`.
   This counts every source step, each coordinate pair at a registered transition,
   and every outer flow. Reverse the supplied atomic blocks for the inverse budget;
   an inverse of a general translated power segment is not presumed to be one segment.
   Take `n'` equal to this upper bound; the actual word lists need no padding.

8. At `u = 0`, cancel the outer identities and intermediate coordinate pairs.
   The first block folds to identity by its zero total increment. The middle and last
   blocks leave two conjugated flows, so the short base and its inverse both have
   length at most `2(b+2) + 2(2n+2) = 4n+2b+8`; take this as `b'`.
   This base need not be identity. C09 establishes product one using the products of
   the actual flow words and reciprocal coordinate products, including the exact
   inverse representations. Equality of maps alone is not the product justification.

9. Package the common interval and radius, analytic legal forward and inverse lists,
   short base representations, exact identities, products and selected variation roots
   into `AnalyticFamily n' b' (R * M)`. This retains the parameter for another compiler
   step. No nonzero terminal parameter is chosen here.

Edge cases: `M = 0` and `R = 0` impose no roots; `n = 0` and `b = 0` are allowed.
Zero or negative coefficients only require shrinking the two-sided radius. At `N = 1`
the main bound is `8n+6b+28`; at `N = 49` it is `200n+198b+796`, with short-base
bound `4n+2b+8`.
-/
theorem compiler (n b M R N : ℕ) (hN : 1 ≤ N) (W : AnalyticFamily n b M)
    (a γ : ℝ) (α β : Fin N → ℝ) (ha : 0 < a) (hβ : ∀ i, 0 < β i)
    (z : Fin R → ℝ) (hz : Function.Injective z)
    (hzero : ∀ i, template N a γ α β (z i) = 0)
    (hsimple : ∀ i, deriv (template N a γ α β) (z i) ≠ 0) :
    ∃ n' b' : ℕ,
      n' ≤ (4 * N + 4) * n + (4 * N + 2) * b + 16 * N + 12 ∧
      b' ≤ 4 * n + 2 * b + 8 ∧ Nonempty (AnalyticFamily n' b' (R * M)) := by
  classical
  -- Retain the original family when no variation roots are requested.
  by_cases hempty : R * M = 0
  · refine ⟨n, b, ?_, ?_, ?_⟩
    · have : n ≤ (4 * N + 4) * n := Nat.le_mul_of_pos_left n (by omega)
      omega
    · omega
    · rw [hempty]
      exact ⟨{ W with
        roots := Fin.elim0
        roots_strictMono := by intro i; exact Fin.elim0 i
        roots_mem := by intro i; exact Fin.elim0 i
        variation_zero := by intro i; exact Fin.elim0 i
        variation_simple := by intro i; exact Fin.elim0 i }⟩
  have hM : 0 < M := by
    apply Nat.pos_of_ne_zero
    intro hMzero
    exact hempty (by simp [hMzero])
  have hinterval : W.lower < W.upper :=
    (W.roots_mem ⟨0, hM⟩).1.trans (W.roots_mem ⟨0, hM⟩).2
  obtain ⟨ell, _, _, theta, _, _, T, _, _, haccuracy⟩ :=
    OuterTransport.outer_transport.2 n b M N R W a γ α β hN ha hβ hinterval z hz
      (fun i ↦ ⟨hzero i, hsimple i⟩)
  obtain ⟨m, hm, _, hwords, L, hL, hmono, hJ, hcoord, h₀, hh₀, houter⟩ :=
    haccuracy 1 zero_lt_one
  let d := OuterTransport.pathData W N a γ α β ell theta T m
  let χ := FoldingBudget.coordinate d m L
  let J := Set.Icc (χ W.lower) (χ W.upper)
  have hJimage : χ '' Set.Icc W.lower W.upper = J := hJ
  have hJpos : 0 < χ W.lower :=
    lt_trans zero_lt_one (hcoord W.lower ⟨le_rfl, W.lower_le_upper⟩).1
  have hJorder : χ W.lower ≤ χ W.upper :=
    (hmono ⟨le_rfl, W.lower_le_upper⟩ ⟨W.lower_le_upper, le_rfl⟩ hinterval).le
  obtain ⟨h₁, hh₁, hfold⟩ := FoldingBudget.folding_budget d N n b m hN hm L
    W.lower W.upper hL W.lower_pos hinterval hwords
  -- The same frozen path meets both eventual thresholds.
  let h := max h₀ h₁
  obtain ⟨U₀, F₀, hpath, _, _, roots, hinj, hroots⟩ := houter h (le_max_left _ _)
  obtain ⟨U, hUopen, hJU, hUpos, F, hF, hFzero, _, ε, hε, S, hSopen, hJS,
    hSU, fw, bw, base, baseInv, hfwlen, hbwlen, hfwan, hbwan, hbaselen, hbaseInvlen,
    hbaseprod, _, hHK, hFK, hbaselegal, hbaseInvlegal, _, hbaseeq, hbaseInveq,
    hKinv, _, _, _, hfamily⟩ := hfold h (le_max_right _ _)
  have hJS' : J ⊆ S := by simpa only [← hJimage] using hJS
  have hJU₀ : J ⊆ U₀ := by simpa only [← hJimage] using hpath.image_subset
  let H := fun u x ↦ ChainVariation.interleavedPrefix h d.outer F u x (2 * N + 1)
  let V := fun x ↦ deriv (fun u ↦ H u x) 0
  let Q := ChainVariation.weightSum h (2 * N + 1) d.outer F
  let Q₀ := ChainVariation.weightSum h (2 * N + 1) d.outer F₀
  have hVroots : ∀ x ∈ U, (V x = 0 ∧ deriv V x ≠ 0) ↔
      (Q x = 0 ∧ deriv Q x ≠ 0) := by
    have hc := ChainVariation.chain_variation h (2 * N + 1)
      (hh₀.trans (le_max_left _ _)) d.outer F U
      (fun x hx ↦ show (0 : ℝ) < x from lt_trans zero_lt_one (hUpos hx))
      (fun i hi ↦ (hF i hi).1) (fun i hi ↦ (hF i hi).2.1)
      (fun i hi ↦ (hF i hi).2.2.2.2.1)
      (fun i hi ↦ (hF i hi).2.2.2.2.2.1) hFzero
    exact fun x hx ↦ (hc.2.2.2.2.2.2.1 x hx).2.2
  -- The two local realizations coincide on an open neighborhood of the whole tube.
  have hstates : ∀ i ≤ 2 * N + 1,
      Set.EqOn (fun x ↦ F i x) (fun x ↦ F₀ i x) (U ∩ U₀) := by
    intro i hi x hx
    exact ((hF i hi).2.2.2.2.2.2.1 hx.1).trans
      ((hpath.forward_eq i hi) hx.2).symm
  have hQeq : Set.EqOn Q Q₀ (U ∩ U₀) := by
    intro x hx
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ 2 * N + 1 := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi
    have he : F i x = F₀ i x := hstates i hi' hx
    rw [he, (hstates i hi').deriv (hUopen.inter hpath.open_source) hx]
  let forward : PositiveWordFamily := List.ofFn fw.segment
  let inverse : PositiveWordFamily := List.ofFn bw.segment
  have hfw : ∀ u, forward.word u = fw.word u := by
    intro u
    simp only [forward, PositiveWordFamily.word, FoldingBudget.WordFamily.word, List.map_ofFn]
    rfl
  have hbw : ∀ u, inverse.word u = bw.word u := by
    intro u
    simp only [inverse, PositiveWordFamily.word, FoldingBudget.WordFamily.word, List.map_ofFn]
    rfl
  have hforwardeq : ∀ u, |u| ≤ ε → Set.EqOn (forward.word u).eval (H u) S := by
    intro u hu
    rw [hfw]
    exact (hfamily u hu).2.2.2.2.2.1
  -- Equality near parameter zero identifies the actual word-family derivative.
  have hvariation : Set.EqOn forward.firstVariation V S := by
    intro x hx
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [isOpen_Ioo.mem_nhds (show (0 : ℝ) ∈ Set.Ioo (-ε) ε from
      ⟨neg_neg_of_pos hε, hε⟩)] with u hu
    exact hforwardeq u (abs_le.mpr ⟨hu.1.le, hu.2.le⟩) hx
  have hnewroots : ∀ i, roots i ∈ Set.Ioo (χ W.lower) (χ W.upper) ∧
      forward.firstVariation (roots i) = 0 ∧ deriv forward.firstVariation (roots i) ≠ 0 := by
    intro i
    obtain ⟨hi, hzero', hsimple'⟩ := hroots i
    have hiJ : roots i ∈ J := ⟨hi.1.le, hi.2.le⟩
    have hiS := hJS' hiJ
    have hiU := hSU hiS
    have hiU₀ := hJU₀ hiJ
    have hsimpleQ : Q (roots i) = 0 ∧ deriv Q (roots i) ≠ 0 := by
      rw [hQeq ⟨hiU, hiU₀⟩,
        hQeq.deriv (hUopen.inter hpath.open_source) ⟨hiU, hiU₀⟩]
      exact ⟨hzero', hsimple'⟩
    have hv := (hVroots (roots i) hiU).mpr hsimpleQ
    exact ⟨hi, (hvariation hiS).trans hv.1,
      by rw [hvariation.deriv hSopen hiS]; exact hv.2⟩
  -- Sort the existing simple roots without changing the family or the tube.
  let rootSet : Finset ℝ := Finset.univ.image roots
  have hcard : rootSet.card = R * M := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  let sorted : Fin (R * M) → ℝ := rootSet.orderEmbOfFin hcard
  have hsorted : ∀ i, sorted i ∈ Set.Ioo (χ W.lower) (χ W.upper) ∧
      forward.firstVariation (sorted i) = 0 ∧
      deriv forward.firstVariation (sorted i) ≠ 0 := by
    intro i
    have hi := rootSet.orderEmbOfFin_mem hcard i
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
    simpa only [hj] using hnewroots j
  refine ⟨(4 * N + 4) * n + (4 * N + 2) * b + 16 * N + 12,
    4 * n + 2 * b + 8, le_rfl, le_rfl, ⟨{
    lower := χ W.lower
    upper := χ W.upper
    lower_pos := hJpos
    lower_le_upper := hJorder
    radius := ε
    radius_pos := hε
    forward := forward
    inverse := inverse
    forward_length := ?_
    inverse_length := ?_
    forward_analytic := ?_
    inverse_analytic := ?_
    forward_legal := ?_
    inverse_legal := ?_
    inverse_left := ?_
    forward_product := ?_
    base := base
    baseInverse := baseInv
    base_length := hbaselen
    baseInverse_length := hbaseInvlen
    base_eq := ?_
    base_legal := ?_
    baseInverse_legal := ?_
    baseInverse_left := ?_
    base_product := hbaseprod
    roots := sorted
    roots_strictMono := (rootSet.orderEmbOfFin hcard).strictMono
    roots_mem := fun i ↦ (hsorted i).1
    variation_zero := fun i ↦ (hsorted i).2.1
    variation_simple := fun i ↦ (hsorted i).2.2 }⟩⟩
  · simpa [forward] using hfwlen
  · simpa [inverse] using hbwlen
  · intro s hs
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
    exact hfwan i
  · intro s hs
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
    exact hbwan i
  · intro u hu x hx k hk
    rw [hfw] at hk ⊢
    exact (hfamily u hu).2.2.1 x (hJS' hx) k hk
  · intro u hu y hy k hk
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hbw] at hk ⊢
    rw [hforwardeq u hu (hJS' hx)]
    exact (hfamily u hu).2.2.2.1 _ ⟨x, hJS' hx, rfl⟩ k hk
  · intro u hu x hx
    rw [hbw, hforwardeq u hu (hJS' hx)]
    exact (hfamily u hu).2.2.2.2.2.2.1 x (hJS' hx)
  · intro u hu
    rw [hfw]
    exact (hfamily u hu).1
  · intro x hx
    exact (hbaseeq (hJS' hx)).trans
      ((hHK (hJS' hx)).symm.trans (hforwardeq 0 (by simpa using hε.le) (hJS' hx)).symm)
  · intro x hx k hk
    exact hbaselegal x (hJS' hx) k hk
  · intro y hy k hk
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hbaseeq (hJS' hx)]
    exact hbaseInvlegal _ ⟨x, hJS' hx, rfl⟩ k hk
  · intro x hx
    rw [hbaseeq (hJS' hx), hbaseInveq ⟨x, hJS' hx, rfl⟩]
    exact hKinv x (hJS' hx)

end Hilbert16
