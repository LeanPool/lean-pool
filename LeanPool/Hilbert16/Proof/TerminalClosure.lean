/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.AnalyticFamily
public import LeanPool.Hilbert16.Proof.AnalyticFamily.Nondegenerate
public import LeanPool.Hilbert16.Proof.Analysis.FiniteSimpleZeroStability
public import LeanPool.Hilbert16.Proof.PositiveWord
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.Hilbert16.Proof.AnalyticFamily.C2Rectangle
public import LeanPool.Hilbert16.Proof.PositiveWord.OpenNeighborhood
public import LeanPool.Hilbert16.Proof.PositiveWord.InverseExponentProduct
public import LeanPool.Hilbert16.Proof.UniformFirstVariation

/-!
# Terminal closure of an analytic family

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §1.2, line 100,
and §3.3, line 379; family data in Definition `def:family`, lines 71–78.
DAG node: `C11_TerminalClosure`.

This is the corrected nondegenerate-interval version of the stored-word closure.
The compact-domain inverse equations in `AnalyticFamily` need a nonempty interior
to imply analytic local identities. The extra interval premise is automatic for
positive root counts by `AnalyticFamily.lower_lt_upper_of_pos`. It still allows
zero roots on nondegenerate intervals. The singleton counterexample in
`Paper.TerminalClosureCounterexample` explains why this premise is necessary.

The terminal word uses the stored short inverse, preserving its length budget.
All data below are existing family data or explicit expressions, with no new
definition or assumed analytic estimate. The one theorem is a stage-2 statement;
its proof is the named stage-3 obligation recorded in the DAG.
-/

@[expose] public section

namespace Hilbert16

open scoped ContDiff

private theorem image_inverse_pair {α β : Type*} (f : α → β) (g : β → α)
    (I : Set α) (J : Set β) (himage : f '' I = J) (hleft : ∀ x ∈ I, g (f x) = x) :
    g '' J = I ∧ ∀ y ∈ J, f (g y) = y := by
  subst J
  constructor
  · ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      simpa [hleft y hy] using hy
    · intro hx
      exact ⟨f x, ⟨x, hx, rfl⟩, hleft x hx⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [hleft x hx]

private theorem base_inverse_exponent_product {n b M : ℕ} (F : AnalyticFamily n b M)
    (hI : F.lower < F.upper) : F.baseInverse.exponentProduct = 1 := by
  have hinv := PositiveWord.inverse_exponent_product F.base F.baseInverse
    (Set.Ioo F.lower F.upper) (Set.nonempty_Ioo.mpr hI) isOpen_Ioo
    (convex_Ioo _ _).ordConnected
    (fun x hx ↦ F.lower_pos.trans hx.1)
    (F.base_legal.mono Set.Ioo_subset_Icc_self)
    (F.baseInverse_legal.mono (Set.image_mono Set.Ioo_subset_Icc_self))
    (fun x hx ↦ F.baseInverse_left x ⟨hx.1.le, hx.2.le⟩)
  simpa [F.base_product] using hinv.1

private theorem simple_zero_after_base_inverse {n b M : ℕ} (F : AnalyticFamily n b M)
    (J U : Set ℝ) (hU : IsOpen U) (hJU : J ⊆ U)
    (hGcd : ContDiffOn ℝ 1 F.baseInverse.eval U)
    (hGp : ∀ y ∈ U, 0 < F.baseInverse.eval y ∧ 0 < deriv F.baseInverse.eval y)
    (i : Fin M) (hi : F.roots i ∈ Set.Icc F.lower F.upper)
    (hp : F.base.eval (F.roots i) ∈ J) :
    deriv (F.forward.firstVariation ∘ F.baseInverse.eval) (F.base.eval (F.roots i)) ≠ 0 := by
  let p := F.base.eval (F.roots i)
  have hg := (hGcd.contDiffAt (hU.mem_nhds (hJU hp))).differentiableAt_one
  have hvd : DifferentiableAt ℝ F.forward.firstVariation (F.baseInverse.eval p) := by
    rw [show F.baseInverse.eval p = F.roots i from F.baseInverse_left _ hi]
    exact differentiableAt_of_deriv_ne_zero (F.variation_simple i)
  have hd := (hvd.hasDerivAt.comp p hg.hasDerivAt).deriv
  change deriv (F.forward.firstVariation ∘ F.baseInverse.eval) p = _ at hd
  rw [hd, show F.baseInverse.eval p = F.roots i from F.baseInverse_left _ hi]
  exact mul_ne_zero (F.variation_simple i) (ne_of_gt (hGp _ (hJU hp)).2)

private theorem exists_identity_neighborhood (G W : PositiveWord) (lo hi : ℝ) (hlo : 0 < lo)
    (hlt : lo < hi) (hlegal : (G ++ W).LegalOn (Set.Icc lo hi))
    (hG : G.LegalOn (Set.Icc lo hi)) (hW : W.LegalOn (G.eval '' Set.Icc lo hi))
    (hid : ∀ y ∈ Set.Icc lo hi, (G ++ W).eval y = y) :
    ∃ U : Set ℝ, IsOpen U ∧ Set.Icc lo hi ⊆ U ∧ ∀ y ∈ U, (G ++ W).eval y = y := by
  have hi := PositiveWord.inverse_exponent_product G W (Set.Ioo lo hi)
    (Set.nonempty_Ioo.mpr hlt) isOpen_Ioo (convex_Ioo _ _).ordConnected
    (fun y hy ↦ hlo.trans hy.1) (hG.mono Set.Ioo_subset_Icc_self)
    (hW.mono (Set.image_mono Set.Ioo_subset_Icc_self))
    (fun y hy ↦ by
      simpa only [PositiveWord.eval_append, id_eq] using hid y ⟨hy.1.le, hy.2.le⟩)
  refine ⟨{y | (G ++ W).LegalOn {y}}, hi.2.2.1, ?_, ?_⟩
  · intro y hy z hz k hk
    exact hlegal z (by simpa only [Set.mem_singleton_iff.mp hz] using hy) k hk
  · intro y hy
    simpa only [PositiveWord.eval_append, id_eq] using hi.2.2.2.2.2.1 hy

private theorem analyticOn_zero_append_constant {n b M : ℕ} (F : AnalyticFamily n b M) :
    (F.baseInverse.map (fun s _ ↦ s) ++ F.forward : PositiveWordFamily).AnalyticOn {0} := by
  intro s hs
  rcases List.mem_append.mp hs with hs | hs
  · obtain ⟨s, _, rfl⟩ := List.mem_map.mp hs
    exact ⟨fun _ _ ↦ analyticAt_const, fun _ _ ↦ analyticAt_const,
      fun _ _ ↦ analyticAt_const⟩
  · have h := F.forward_analytic s hs
    exact ⟨h.1.mono (by simpa using F.radius_pos.le),
      h.2.1.mono (by simpa using F.radius_pos.le),
      h.2.2.mono (by simpa using F.radius_pos.le)⟩

/-- Close the stored family on its base image, with a common small parameter for
all selected hyperbolic fixed points and uniform convergence of both derivatives.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.3, line 379
and §1.2, line 100. The nondegenerate-tube correction and its justification are
recorded in DAG node `C11_TerminalClosure`; §1.1, line 76 supplies the automatic
premise for positive root counts, in particular `367 ^ j` in §4.2, line 412.

Write `I = [lower, upper]`, `B = base.eval`, `G = baseInverse.eval`, and
`W_u = (forward.word u).eval`. The explicit list `P u` evaluates to `W_u ∘ G`;
the list `Q u` evaluates to `B ∘ W_u⁻¹`. Lists are in traversal order, so the
inverse-base list comes first in `P`, and the inverse-family list first in `Q`.
The interval `J` is stated both as `[B(lower), B(upper)]` and as the image `B(I)`.
No invariance of `I` or `J` under the terminal map is asserted or needed.

Proof, following the eight steps of the DAG node:

1. Retain the actual four lists, the radius, and the selected variation zeros.
   By `hI` the input interval has nonempty interior, including when `M = 0`.
   Positive atom derivatives and the finite chain rule give strictly positive
   derivatives of `B` and `G` on their legal domains. Thus `B` is continuous and
   strictly increasing on `I`, and its image is the stated positive interval `J`.

2. The concatenation of the base and inverse-base words is legal on `I`.
   `C09_UniformLegalTube`, applied to these constant coefficients, extends its
   legality and analyticity to a neighborhood. The identity `G(B(x)) = x` holds
   on the nonempty open interval inside `I`. `C09_InverseExponentProduct`
   extends this identity through the connected positive legal domain and gives
   `Pi(G) * Pi(B) = 1`. Since `Pi(B) = 1`, `Pi(G) = 1`. These are the original
   stored representations, not replacement inverses with different lengths.
   Near `I`, the positive derivatives and the inverse identity give inverse
   local charts `B` and `G`; in particular `B(G(y)) = y` near `J`.

3. For `y = B(x)` with `x` in `I`, the inverse-base prefixes stay positive and
   return to `x`; the forward-family prefixes then stay positive for every
   allowed parameter. This proves legality of `P u` on `J`, length at most
   `b + n = n + b`, and exponent product one. The image of `J` under `P u` is
   `W_u(I)`. On that image, the inverse-family word returns to `I`, after which
   the base word is legal. Their concatenation `Q u` has length at most `n + b`
   and satisfies both inverse identities on the indicated source and image.

4. The stored `base_eq` holds only on `I`. Nevertheless it gives
   `W_0(G(y)) = B(G(y)) = y` on `J`. Apply the analytic identity extension again,
   now to the actual zero-parameter terminal word on the nonempty interior of
   `J`, to obtain `P_0 = id` on an open neighborhood of all of `J`. This separate
   application is essential: no global equality of the two base representations
   is assumed. The coefficients of `P_u` are analytic in `u`, and its prefixes
   are positive on `J` at zero. `C09_UniformLegalTube` gives joint analyticity on
   a common parameter and spatial neighborhood. Intersect the latter with the
   identity neighborhood, and choose `r > 0` with `r < radius` so that the map
   `H(u,y) = (P u).eval y` is C² near `[-r,r] × J`.

5. Since `G` is independent of `u`, the actual parameter derivative of `H` at
   zero is `A(y) = V(G(y))`, where `V = forward.firstVariation`. It is C¹ on a
   neighborhood of `J`. The points `y_i = B(roots i)` are distinct interior
   points of `J`. Differentiating `G ∘ B = id` gives
   `G'(B(x)) * B'(x) = 1`, so `A(y_i) = 0` and
   `A'(y_i) = V'(roots i) / B'(roots i) ≠ 0`.

6. Apply `C11_UniformFirstVariation` to `H` on the compact rectangle from step 4.
   Because `H(0,y) = y` on a neighborhood, its normalized increment and its
   spatial derivative agree there with `D_u(y) = (H(u,y) - y) / u` and `D_u'`.
   The lemma gives, for each positive epsilon, one positive delta at most the
   family radius such that both displayed errors are less than epsilon for
   every `y` in `J` and every `0 < u < delta`. Each quotient is C¹ on a
   neighborhood of `J`. This is uniform C¹ convergence, including both closed
   endpoints; the value of the quotient at parameter zero is unused.

7. If `M > 0`, apply `C07_FiniteSimpleZeroStability` to `A` and the `y_i`.
   It gives disjoint closed brackets inside the interior of `J` and one positive
   tolerance. Apply step 6 with half that tolerance and take a positive
   `rho ≤ radius` small enough for its estimates. The two suprema are at most
   half the tolerance, hence strictly less than the tolerance. For every
   `0 < u < rho`, all brackets simultaneously contain simple zeros of `D_u`.
   Select one zero per bracket; disjointness makes the resulting map injective.
   If `M = 0`, take any positive `rho ≤ radius` and the empty point family;
   no minimum over an empty collection of brackets is needed.

8. At each selected zero, `u ≠ 0` gives `P_u(p_i) = p_i`. Differentiability on
   the legal neighborhood and `D_u' = (P_u' - 1) / u` show that its nonzero
   derivative implies `P_u'(p_i) ≠ 1`. All these multipliers are positive by the
   positive atom derivatives, so they are hyperbolic. The statement explicitly
   includes differentiability to avoid interpreting Mathlib's total derivative
   at a nondifferentiable point as a multiplier. One may now freeze, for example,
   `u = rho / 2`; the same word then carries every selected fixed point.

There is no lower length bound when `M = 0`, so the empty identity word is
permitted. If `M > 0`, the nonunit derivative excludes the empty word. Empty
short bases are allowed at every root count. Only the displayed nondegeneracy
premise excludes the old singleton example; no family definition or target is
changed.
-/
theorem terminal_closure {n b M : ℕ} (F : AnalyticFamily n b M)
    (hI : F.lower < F.upper) :
    let I := Set.Icc F.lower F.upper
    let lower := F.base.eval F.lower
    let upper := F.base.eval F.upper
    let J := Set.Icc lower upper
    let P : ℝ → PositiveWord := fun u ↦ F.baseInverse ++ F.forward.word u
    let Q : ℝ → PositiveWord := fun u ↦ F.inverse.word u ++ F.base
    let A : ℝ → ℝ := fun y ↦ F.forward.firstVariation (F.baseInverse.eval y)
    let D : ℝ → ℝ → ℝ := fun u y ↦ ((P u).eval y - y) / u
    0 < lower ∧ lower < upper ∧ F.base.eval '' I = J ∧
    (∀ u : ℝ, |u| ≤ F.radius →
      (P u).LegalOn J ∧ (P u).length ≤ n + b ∧ (P u).exponentProduct = 1 ∧
      (Q u).LegalOn ((P u).eval '' J) ∧ (Q u).length ≤ n + b ∧
      (∀ y ∈ J, (Q u).eval ((P u).eval y) = y) ∧
      (∀ z ∈ (P u).eval '' J, (P u).eval ((Q u).eval z) = z)) ∧
    (∃ U : Set ℝ, IsOpen U ∧ J ⊆ U ∧
      (∀ y ∈ U, (P 0).eval y = y) ∧ ContDiffOn ℝ 1 A U) ∧
    (∀ y ∈ J, deriv (fun u ↦ (P u).eval y) 0 = A y) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ ≤ F.radius ∧
      ∀ u : ℝ, 0 < u → u < δ →
        (∃ U : Set ℝ, IsOpen U ∧ J ⊆ U ∧ ContDiffOn ℝ 1 (D u) U) ∧
        ∀ y ∈ J, |D u y - A y| < ε ∧ |deriv (D u) y - deriv A y| < ε) ∧
    (∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ F.radius ∧
      ∀ u : ℝ, 0 < u → u < ρ → ∃ p : Fin M → ℝ,
        Function.Injective p ∧ ∀ i, p i ∈ Set.Ioo lower upper ∧
          (P u).eval (p i) = p i ∧ DifferentiableAt ℝ (P u).eval (p i) ∧
          deriv (P u).eval (p i) ≠ 1) := by
  classical
  dsimp only
  let I := Set.Icc F.lower F.upper
  let J := Set.Icc (F.base.eval F.lower) (F.base.eval F.upper)
  let P : ℝ → PositiveWord := fun u ↦ F.baseInverse ++ F.forward.word u
  let Q : ℝ → PositiveWord := fun u ↦ F.inverse.word u ++ F.base
  let A : ℝ → ℝ := fun y ↦ F.forward.firstVariation (F.baseInverse.eval y)
  let D : ℝ → ℝ → ℝ := fun u y ↦ ((P u).eval y - y) / u
  have hlo : F.lower ∈ I := ⟨le_rfl, hI.le⟩
  have hhi : F.upper ∈ I := ⟨hI.le, le_rfl⟩
  obtain ⟨Ub, hUb, hIUb, _, _, hBcd, hBp⟩ :=
    F.base.exists_open_legal_neighborhood I F.base_legal
  have hmono : StrictMonoOn F.base.eval I :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (hBcd.continuousOn.mono hIUb)
      (fun x hx ↦ (hBp x (hIUb (interior_subset hx))).2)
  have himage : F.base.eval '' I = J :=
    ContinuousOn.image_Icc_of_monotoneOn hI.le
      (hBcd.continuousOn.mono hIUb) hmono.monotoneOn
  have hjpos : 0 < F.base.eval F.lower := (hBp _ (hIUb hlo)).1
  have hjlt : F.base.eval F.lower < F.base.eval F.upper := hmono hlo hhi hI
  have hGJ : F.baseInverse.LegalOn J := himage ▸ F.baseInverse_legal
  have hGleft : ∀ x ∈ I, F.baseInverse.eval (F.base.eval x) = x := F.baseInverse_left
  obtain ⟨hGI, hBright⟩ := image_inverse_pair F.base.eval F.baseInverse.eval I J himage hGleft
  have hGin : ∀ y ∈ J, F.baseInverse.eval y ∈ I := fun y hy ↦ hGI ▸ ⟨y, hy, rfl⟩
  have hGprod := base_inverse_exponent_product F hI
  have hPleg (u : ℝ) (hu : |u| ≤ F.radius) : (P u).LegalOn J := by
    apply hGJ.append
    rw [hGI]
    exact F.forward_legal u hu
  have hPimage (u : ℝ) : (P u).eval '' J = (F.forward.word u).eval '' I := by
    change (fun y ↦ (F.baseInverse ++ F.forward.word u).eval y) '' J = _
    simp_rw [PositiveWord.eval_append]
    rw [← Set.image_image, hGI]
  have hwords : ∀ u : ℝ, |u| ≤ F.radius →
      (P u).LegalOn J ∧ (P u).length ≤ n + b ∧ (P u).exponentProduct = 1 ∧
      (Q u).LegalOn ((P u).eval '' J) ∧ (Q u).length ≤ n + b ∧
      (∀ y ∈ J, (Q u).eval ((P u).eval y) = y) ∧
      (∀ z ∈ (P u).eval '' J, (P u).eval ((Q u).eval z) = z) := by
    intro u hu
    have hfl := F.forward_length
    have hbl := F.base_length
    have hgl := F.baseInverse_length
    have hil := F.inverse_length
    have hlenP : (P u).length ≤ n + b := by
      dsimp [P, PositiveWordFamily.word]
      simp only [List.length_append, List.length_map]
      omega
    have hlenQ : (Q u).length ≤ n + b := by
      dsimp [Q, PositiveWordFamily.word]
      simp only [List.length_append, List.length_map]
      omega
    have hQleg : (Q u).LegalOn ((P u).eval '' J) := by
      rw [hPimage]
      apply (F.inverse_legal u hu).append
      apply F.base_legal.mono
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      simpa [F.inverse_left u hu x hx] using hx
    have hleft : ∀ y ∈ J, (Q u).eval ((P u).eval y) = y := by
      intro y hy
      simp only [Q, P, PositiveWord.eval_append]
      rw [F.inverse_left u hu _ (hGin y hy), hBright y hy]
    refine ⟨hPleg u hu, hlenP, ?_, hQleg, hlenQ, hleft, ?_⟩
    · simp only [P, PositiveWord.exponentProduct_append, hGprod, F.forward_product u hu,
        one_mul]
    · rintro z ⟨y, hy, rfl⟩
      rw [hleft y hy]
  have hzero : ∀ y ∈ J, (P 0).eval y = y := by
    intro y hy
    simp only [P, PositiveWord.eval_append]
    rw [← F.base_eq _ (hGin y hy), hBright y hy]
  have hzeroR : |(0 : ℝ)| ≤ F.radius := by simpa using F.radius_pos.le
  have hUzero : ∃ U : Set ℝ, IsOpen U ∧ J ⊆ U ∧ ∀ y ∈ U, (P 0).eval y = y :=
    exists_identity_neighborhood F.baseInverse (F.forward.word 0) _ _ hjpos hjlt
      (hPleg 0 hzeroR) hGJ (hGI.symm ▸ F.forward_legal 0 hzeroR) hzero
  have hparam : ∀ y : ℝ, deriv (fun u ↦ (P u).eval y) 0 = A y := by
    intro y
    simp only [P, A, PositiveWord.eval_append, PositiveWordFamily.firstVariation]
  let W : PositiveWordFamily := F.baseInverse.map (fun s _ ↦ s) ++ F.forward
  have hWP (u : ℝ) : W.word u = P u := by
    simp [W, P, PositiveWordFamily.word, List.map_map, Function.comp_def]
  have hWa : W.AnalyticOn {0} := analyticOn_zero_append_constant F
  obtain ⟨r, hr, hrR, Ω, hΩ, hbox, hH⟩ :=
    W.exists_contDiffOn_rectangle J isCompact_Icc hWa
      (by rw [hWP]; exact hPleg 0 hzeroR) F.radius F.radius_pos
  simp only [hWP] at hH
  have hv := uniform_first_variation (fun z : ℝ × ℝ ↦ (P z.1).eval z.2) Ω
    (F.base.eval F.lower) (F.base.eval F.upper) r hjlt.le hr hΩ hbox hH
  dsimp only at hv
  simp only [hparam] at hv
  obtain ⟨Uz, hUz, hJUz, hz⟩ := hUzero
  obtain ⟨Va, hVa, hJVa, hAcd, _⟩ := hv.1
  have hAc : ∃ U : Set ℝ, IsOpen U ∧ J ⊆ U ∧
      (∀ y ∈ U, (P 0).eval y = y) ∧ ContDiffOn ℝ 1 A U :=
    ⟨Uz ∩ Va, hUz.inter hVa, fun y hy ↦ ⟨hJUz hy, hJVa hy⟩,
      fun y hy ↦ hz y hy.1, hAcd.mono Set.inter_subset_right⟩
  have hconv : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ ≤ F.radius ∧
      ∀ u : ℝ, 0 < u → u < δ →
        (∃ U : Set ℝ, IsOpen U ∧ J ⊆ U ∧ ContDiffOn ℝ 1 (D u) U) ∧
        ∀ y ∈ J, |D u y - A y| < ε ∧ |deriv (D u) y - deriv A y| < ε := by
    intro ε hε
    obtain ⟨δ, hδ, hδr, hδspec⟩ := hv.2 ε hε
    refine ⟨δ, hδ, hδr.trans hrR, ?_⟩
    intro u hu huδ
    obtain ⟨⟨V, hV, hJV, hcd⟩, herr⟩ :=
      hδspec u (by simpa [abs_of_pos hu]) (by simpa [abs_of_pos hu])
    have heq : Set.EqOn (D u) (fun y ↦ ((P u).eval y - (P 0).eval y) / u) Uz := by
      intro y hy
      dsimp [D]
      rw [hz y hy]
    refine ⟨⟨V ∩ Uz, hV.inter hUz, fun y hy ↦ ⟨hJV hy, hJUz hy⟩, ?_⟩, ?_⟩
    · exact (hcd.mono Set.inter_subset_left).congr (fun y hy ↦ heq hy.2)
    · intro y hy
      rw [heq (hJUz hy), heq.deriv hUz (hJUz hy)]
      exact herr y hy
  obtain ⟨Ug, hUg, hJUg, _, _, hGcd, hGp⟩ :=
    F.baseInverse.exists_open_legal_neighborhood J hGJ
  let p₀ : Fin M → ℝ := fun i ↦ F.base.eval (F.roots i)
  have hrootI (i : Fin M) : F.roots i ∈ I :=
    ⟨(F.roots_mem i).1.le, (F.roots_mem i).2.le⟩
  have hp₀mem (i : Fin M) : p₀ i ∈
      Set.Ioo (F.base.eval F.lower) (F.base.eval F.upper) :=
    ⟨hmono hlo (hrootI i) (F.roots_mem i).1,
      hmono (hrootI i) hhi (F.roots_mem i).2⟩
  have hp₀J (i : Fin M) : p₀ i ∈ J := ⟨(hp₀mem i).1.le, (hp₀mem i).2.le⟩
  have hp₀inj : Function.Injective p₀ := by
    intro i j hij
    exact F.roots_strictMono.injective (hmono.injOn (hrootI i) (hrootI j) hij)
  have hp₀zero (i : Fin M) : A (p₀ i) = 0 := by
    dsimp [A, p₀]
    rw [hGleft _ (hrootI i), F.variation_zero]
  have hp₀simple (i : Fin M) : deriv A (p₀ i) ≠ 0 :=
    simple_zero_after_base_inverse F J Ug hUg hJUg hGcd hGp i (hrootI i) (hp₀J i)
  obtain ⟨l, v, ε, hε, hbr, _, hstable⟩ := finiteSimpleZeroStability
    (F.base.eval F.lower) (F.base.eval F.upper) hjlt A
    ⟨Va, hVa, hJVa, hAcd⟩ M p₀ hp₀inj hp₀mem hp₀zero hp₀simple
  obtain ⟨ρ, hρ, hρR, hρspec⟩ := hconv (ε / 2) (half_pos hε)
  refine ⟨hjpos, hjlt, himage, hwords, hAc, fun y _ ↦ hparam y, hconv,
    ρ, hρ, hρR, ?_⟩
  intro u hu huρ
  obtain ⟨hDu, herr⟩ := hρspec u hu huρ
  have hval : sSup ((fun y ↦ |D u y - A y|) '' J) < ε := by
    apply lt_of_le_of_lt (csSup_le ?_ ?_) (half_lt_self hε)
    · exact (Set.nonempty_Icc.mpr hjlt.le).image _
    · rintro _ ⟨y, hy, rfl⟩
      exact (herr y hy).1.le
  have hder : sSup ((fun y ↦ |deriv (D u) y - deriv A y|) '' J) < ε := by
    apply lt_of_le_of_lt (csSup_le ?_ ?_) (half_lt_self hε)
    · exact (Set.nonempty_Icc.mpr hjlt.le).image _
    · rintro _ ⟨y, hy, rfl⟩
      exact (herr y hy).2.le
  obtain ⟨p, hpinj, hp⟩ := hstable (D u) hDu hval hder
  have huR : |u| ≤ F.radius := by rw [abs_of_pos hu]; exact huρ.le.trans hρR
  obtain ⟨Up, hUp, hJUp, _, _, hPcd, _⟩ :=
    (P u).exists_open_legal_neighborhood J (hPleg u huR)
  refine ⟨p, hpinj, ?_⟩
  intro i
  have hpi : p i ∈ Set.Ioo (F.base.eval F.lower) (F.base.eval F.upper) :=
    ⟨(hbr i).1.trans (hp i).1.1, (hp i).1.2.trans (hbr i).2.2.2⟩
  have hpiJ : p i ∈ J := ⟨hpi.1.le, hpi.2.le⟩
  have hpd := ((hPcd _ (hJUp hpiJ)).contDiffAt
    (hUp.mem_nhds (hJUp hpiJ))).differentiableAt_one
  have hfix : (P u).eval (p i) = p i := by
    have hh := (hp i).2.1
    change ((P u).eval (p i) - p i) / u = 0 at hh
    exact sub_eq_zero.mp ((div_eq_zero_iff).mp hh |>.resolve_right (ne_of_gt hu))
  refine ⟨hpi, hfix, hpd, ?_⟩
  intro hunit
  change deriv (P u).eval (p i) = 1 at hunit
  apply (hp i).2.2.1
  have hd := ((hpd.hasDerivAt.sub (hasDerivAt_id (p i))).div_const u).deriv
  change deriv (D u) (p i) = (deriv (P u).eval (p i) - 1) / u at hd
  simpa only [hunit, sub_self, zero_div] using hd

end Hilbert16
