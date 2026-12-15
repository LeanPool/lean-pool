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
public import LeanPool.Hilbert16.Proof.FoldingBudget
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import LeanPool.Hilbert16.Proof.FrozenTemplateRealization
public import LeanPool.Hilbert16.Proof.PhaseReplacement
public import LeanPool.Hilbert16.Proof.RootMultiplication
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Outer transport and finite realization of the three-frequency template

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.1–3.3, lines 289–355.
DAG node: `C07_OuterTransport`.

All construction data are explicit. The paths, registration, coordinate and inverse formulas
are reused from `FoldingBudget`; the sum is exactly `ChainVariation.weightSum`. Importing
those definitions does not assume either downstream theorem. The abstract logarithmic estimate
and the realization are packaged in the single named statement below.

The translation `ell : ℕ`, frequency `theta : ℚ`, and scale `T` are fixed before requesting
an accuracy. Then `m`, the real weight parameter `L`, and finally a threshold for `h` are chosen.
Every larger integer `h` works. This last quantifier permits taking the maximum with the
independently obtained threshold in `folding_budget`, using the SAME explicit path data.
No invariance of a compact interval under a perturbed path is assumed.
-/

@[expose] public section

noncomputable section

namespace Hilbert16.OuterTransport

open Set
open scoped BigOperators

/-- Uniform bounds for the value and ambient first derivative of a difference.
Source: the `C¹` estimates in §3.2–3.3, lines 316–355. Regularity is imposed separately;
this is the max-of-two-suprema convention, expressed without a choice of function space. -/
def C1Bound (I : Set ℝ) (f g : ℝ → ℝ) (e : ℝ) : Prop :=
  ∀ x ∈ I, |f x - g x| ≤ e ∧ |deriv f x - deriv g x| ≤ e

/-- Strict uniform `C¹` error, with one bound strictly below the requested tolerance.
Source: the finite accuracy choices in line 355. This does not itself assert regularity. -/
def C1Close (I : Set ℝ) (f g : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∃ e : ℝ, 0 ≤ e ∧ e < ε ∧ C1Bound I f g e

/-- A specified number of distinct simple zeros in a set; additional zeros are permitted.
Source: lines 303, 309 and 355. Using `Fin 0` makes the zero-count assertion vacuous. -/
def HasSimpleZeros (f : ℝ → ℝ) (I : Set ℝ) (k : ℕ) : Prop :=
  ∃ z : Fin k → ℝ, Function.Injective z ∧
    ∀ i, z i ∈ I ∧ f (z i) = 0 ∧ deriv f (z i) ≠ 0

/-- The scalar pullback weight in the logarithmic outer limit, lines 351–353.
Negative real powers are powers of values, not inverse maps. -/
def pullbackWeight (h : ℕ) (C : ℝ → ℝ) (z : ℝ) : ℝ :=
  Real.rpow (C z) (-(h : ℝ)) / (Real.rpow z (-(h : ℝ)) * deriv C z)

/-- Extend an `N`-tuple to source indices `1,...,N`, with value zero elsewhere.
Source: the indexing convention of the path in lines 336–341. -/
def oneIndexed {N : ℕ} (c : Fin N → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else if hk : k - 1 < N then c ⟨k - 1, hk⟩ else 0

/-- Numerical frequencies for the three distinct labels of source §3.1.
The labels stay distinct even if the numerical frequencies coincide. -/
def frequency (theta : ℚ) (r : Fin 3) : ℝ :=
  if r = 0 then 1 else if r = 1 then (theta : ℝ) else -1

/-- The three-frequency phase in lines 296–303, in its cancellation-stable form.
Expanding the last product gives the coefficients stored in `pathData` below. -/
def phase (N : ℕ) (a γ : ℝ) (α b : Fin N → ℝ) (ell : ℕ) (theta : ℚ)
    (u : ℝ) : ℝ :=
  γ + (∑ i : Fin N, α i * Real.exp (-b i * Real.exp (-(ell : ℝ)) * Real.exp u)) -
    Real.exp (2 * a * (ell : ℝ) - 2 * a * (Real.exp ((theta : ℝ) * u) - 1) /
      (theta : ℝ)) *
      (γ + ∑ i : Fin N, α i * Real.exp (-b i * Real.exp (ell : ℝ) * Real.exp (-u)))

/-- Outer coefficients of the registered visits, including both endpoints and excluding
only the first-block return. Source: lines 296–301 and 336–341. -/
def outerCoefficients (N : ℕ) (a γ : ℝ) (α : Fin N → ℝ) (ell : ℕ) (theta : ℚ)
    (i : ℕ) : ℝ :=
  let δ : ℝ := -2 * a / (theta : ℝ)
  let A : ℝ := Real.exp (2 * a * (ell : ℝ) - δ)
  if i = 0 then γ else if i ≤ N then oneIndexed α i else
    if i = N + 1 then -γ * A else -oneIndexed α (i - (N + 1)) * A

/-- The actual sampled words and three-block coefficients for the source construction.
Source: lines 311–341. `base` is the supplied short representation of `W₀`; all three
source/inverse pairs are evaluations of the given family at `-r*T/m`. No map, word or
coefficient is supplied as an unexplained existential witness. -/
def pathData {n bBudget M : ℕ} (A : AnalyticFamily n bBudget M)
    (N : ℕ) (a γ : ℝ) (α b : Fin N → ℝ) (ell : ℕ) (theta : ℚ) (T : ℝ) (m : ℕ) :
    FoldingBudget.Data where
  base := A.base
  baseInv := A.baseInverse
  source := fun r ↦ A.forward.word (-frequency theta r * T / (m : ℝ))
  sourceInv := fun r ↦ A.inverse.word (-frequency theta r * T / (m : ℝ))
  beta := oneIndexed (fun i ↦ -b i * Real.exp (-(ell : ℝ)))
  gamma := oneIndexed (fun i ↦ -b i * Real.exp (ell : ℝ))
  middle := -2 * a / (theta : ℝ)
  outer := outerCoefficients N a γ α ell theta

/-- Common open domains and exact identities for the realized finite path.
Source: lines 330–355, with the neighborhood requirements in `coord/PROOF_ROUTE.md`, §3.
The open partial homeomorphisms represent the registered states on a common source.
Their inverses act on the actual moving targets. `prefix_legal` checks the internal
positive values of all forward and reversed source paths. `transition_words` additionally
records full positive-word legality for the registered transitions and their inverses. -/
structure RealizedPath (d : FoldingBudget.Data) (N m h : ℕ) (L : ℝ) (I U : Set ℝ)
    (F : ℕ → OpenPartialHomeomorph ℝ ℝ) : Prop where
  /-- The whole compact image, including endpoints, has a common open neighborhood. -/
  open_source : IsOpen U
  /-- All coordinate inputs of interest lie in the common domain. -/
  image_subset : FoldingBudget.coordinate d m L '' I ⊆ U
  /-- The weight coordinate is above one. -/
  source_positive : U ⊆ Ioi 1
  /-- Source and image of every registered state are positive open domains. -/
  domains : ∀ i ≤ 2 * N + 1, (F i).source = U ∧ (F i).target ⊆ Ioi 0
  /-- Analytic direct and inverse maps on their respective open domains. -/
  analytic : ∀ i ≤ 2 * N + 1,
    AnalyticOnNhd ℝ (fun z ↦ F i z) U ∧
    AnalyticOnNhd ℝ (fun z ↦ (F i).symm z) (F i).target
  /-- The explicit C² clauses needed by `chain_variation`. -/
  smooth : ∀ i ≤ 2 * N + 1,
    ContDiffOn ℝ 2 (fun z ↦ F i z) U ∧
    ContDiffOn ℝ 2 (fun z ↦ (F i).symm z) (F i).target
  /-- Every registered state has positive spatial derivative. -/
  derivative_pos : ∀ i ≤ 2 * N + 1, ∀ z ∈ U, 0 < deriv (fun x ↦ F i x) z
  /-- Forward states are the actual frozen path, at the prescribed registration times. -/
  forward_eq : ∀ i ≤ 2 * N + 1, EqOn (fun z ↦ F i z)
    (FoldingBudget.state d N m L (h : ℝ)⁻¹ (FoldingBudget.registration N i)) U
  /-- The reverse path gives the inverse on its proper image domain. -/
  inverse_eq : ∀ i ≤ 2 * N + 1, EqOn (fun z ↦ (F i).symm z)
    (FoldingBudget.stateInv d N m L (h : ℝ)⁻¹ (FoldingBudget.registration N i))
    (F i).target
  /-- The initial weight is exactly one; the terminal state need not be identity. -/
  initial_eq : EqOn (fun z ↦ F 0 z) id U
  /-- Every source prefix and its inverse are legal at their actual intermediate inputs. -/
  prefix_legal : ∀ j ≤ 2 * N + 2, ∀ z ∈ U,
    FoldingBudget.LegalSteps d m (h : ℝ)⁻¹ ((FoldingBudget.steps d N).take j)
      (FoldingBudget.coordinateInv d m L z) ∧
    FoldingBudget.LegalSteps d m (h : ℝ)⁻¹
      (ExactPowerFlows.reverseIncrements ((FoldingBudget.steps d N).take j))
      (FoldingBudget.runSteps d m (h : ℝ)⁻¹ ((FoldingBudget.steps d N).take j)
        (FoldingBudget.coordinateInv d m L z))
  /-- Both directions of each registered transition have legal word representations.
  Taking `i=0` or `j=0` also gives representations of the states and their inverses. -/
  transition_words : ∀ i ≤ 2 * N + 1, ∀ j ≤ 2 * N + 1,
    ∃ W Z : PositiveWord,
      W.LegalOn ((F j).target) ∧ Z.LegalOn ((F i).target) ∧
      EqOn W.eval (fun z ↦ F i ((F j).symm z)) (F j).target ∧
      EqOn Z.eval (fun z ↦ F j ((F i).symm z)) (F i).target

/-- The logarithmic outer estimate and the finite-parameter realization of the template.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.2 lines 307–325 and
§3.3 lines 336–355, using phase replacement at lines 289–303. Node `C07_OuterTransport`.

Natural-language proof:

1. For the abstract assertion put `R=C_h-id+G/h`, `u=(C_h-id)/z` and `v=C_h'-1`.
   Compactness, `lower>0` and the C² remainder bound imply `u,u',v,v'=O(1/h)`
   uniformly over the finite index set. Hence `C_h>=lower/2` and `C_h'>=1/2`
   eventually. The Taylor estimate for log on `[-1/2,1/2]` gives
   `log(1+u)=u+O_C¹(1/h²)`; its derivative error is `-u*u'/(1+u)`.
   Also `log C_h'=O_C¹(1/h)`, since its derivative is `C_h''/C_h'`.
   Therefore `log pullbackWeight=-h*log(C_h/z)-log C_h'=G/z+O_C¹(1/h)`.
   Uniform bounds on `G/z` and its derivative and the mean value estimate for exp,
   followed by the product rule, yield the same error order for the exponential.
   Taking maxima over the finitely many indices gives one threshold and constant.
   This is `C07_OuterWeightC1Limit`; for zero indices choose threshold 1 and constant 0.

2. Choose an integer ell greater than all absolute values of the selected template roots
   and greater than zero. Multiplication by `exp(-a*(u-ell))` preserves simplicity.
   Replace its linear negative phase by `-2*a*(exp(theta*u)-1)/theta`.
   Taylor's theorem for exp, also differentiated once, gives C¹ convergence on `[0,2*ell]`.
   Finite simple-zero stability gives one positive rational theta and R distinct simple
   roots of `phase` in `(0,2*ell)`. These are C01 and C07_FiniteSimpleZeroStability.
   Rational theta is obtained by density inside the positive interval of admissible values.

3. The input words give B,B'>0 and analytic V on a neighborhood of the input compact I.
   The short base agrees with W₀ there: equality on a nondegenerate interval extends
   to a neighborhood by analytic continuation. Thus g=V/B has the same M simple zeros,
   with derivative V'/B at each. Choose disjoint interior brackets on which g is strictly
   monotone and crosses zero. For sufficiently large T every selected phase root divided
   by T is inside every bracket's image. IVT and the chain rule give R*M distinct simple
   zeros of f(x)=phase(T*g(x)). This is C02. Fix T and a positive stability tolerance ε₀
   for f once and for all. If R*M=0, there are no brackets and any positive ε₀ works.

4. Given ε>0 work with a smaller tolerance than both ε and ε₀. At fixed T, C03 gives
   v_r/w -> exp(r*T*g) in C¹ simultaneously for the three labels. Finite sums and exp
   preserve this convergence: eventual uniform bounds on phases and derivatives,
   the mean value inequality and `(exp u)'=exp(u)*u'` control the errors. Freeze m>=1
   large enough for the first error to be less than one third of the tolerance and for
   every sampled parameter to have absolute value strictly below A.radius. The words
   in `pathData` then satisfy `FoldingBudget.InputWords`, with no new hypotheses.

5. At this fixed m, C04 gives χ'/χ=P_L/w, χ'>0, χ(I)⊂(1,∞), and P_L -> 1 in C¹.
   The finite exponential sum with phases P_L*sum_r c_r*v_r/w converges to the sum
   just obtained. Freeze L>0 so the second error is less than one third of the tolerance.
   The coordinate is strictly increasing, maps I onto the closed interval between its
   endpoint images, and is analytic on a neighborhood of I.

6. C05 and C06 identify the first variation of each prefix as -G_j and of its
   conjugate as -Gtilde_j, where Gtilde_j(χ(x))=χ'(x)*G_j(x). C07_FinitePathRegularity
   supplies one open legal neighborhood for the finite forward, reverse and transition
   words and the uniform C² expansion C_(j,h)=id-Gtilde_j/h+O_C²(1/h²).
   Inverse identities hold on actual image domains; restrict the increasing analytic
   diffeomorphisms to one common open source U containing J=χ(I). This produces F
   and `RealizedPath`, including the transitions from target j to target i. The domain
   can depend on h. It is not required that a perturbed prefix maps J into J.

7. Apply step 1 to all registered states and sum with the fixed outer coefficients.
   The limiting sum pulled back by χ equals the sum of step 5, because
   Gtilde_j(χ(x))/χ(x)=P_L*sum_r c_r*v_r/w. Expanding the stored coefficients gives
   exactly `phase`: the first-block return is unregistered and no last return occurs.
   Precomposition multiplies C¹ error by at most max(1,sup_I |χ'|). This finite factor
   and the sum of absolute outer coefficients are fixed before choosing h. Choose h₀>=1
   so the last pulled-back error is less than one third of the tolerance for all h>=h₀,
   and so all path legality thresholds hold. The triangle inequality gives `C1Close`.
   Equality of F with the raw states on open U also identifies their ambient derivatives,
   so the sum is literally `ChainVariation.weightSum` used by the next compiler step.

8. C07_FiniteSimpleZeroStability applied on the disjoint brackets yields R*M distinct
   simple zeros of Q_h∘χ for every h>=h₀. Their χ-images are distinct interior points
   of J, above one, and the chain rule gives Q_h'=(Q_h∘χ)'/χ' != 0 there. All these
   roots use the same finite m,L,h. For zero root counts the assertions are vacuous.

The input interval is explicitly nondegenerate, as in this node's source statement.
The compiler handles a singleton zero-root input by retaining its original family; no
positive M or R assumption, coefficient sign condition or simple-zero oracle is added.
The quantitative abstract assertion controls the second derivative remainder because a
mere C¹ remainder does not control the derivative of `log C_h'`.
-/
theorem outer_transport :
    (∀ (k : ℕ) (lower upper : ℝ) (G : Fin k → ℝ → ℝ)
      (C : Fin k → ℕ → ℝ → ℝ),
      0 < lower → lower < upper →
      (∀ i, ∀ z ∈ Icc lower upper, ContDiffAt ℝ 2 (G i) z) →
      (∀ i h, 1 ≤ h → ∀ z ∈ Icc lower upper, ContDiffAt ℝ 2 (C i h) z) →
      (∃ A : ℝ, 0 ≤ A ∧ ∃ h₀ : ℕ, 1 ≤ h₀ ∧
        ∀ h : ℕ, h₀ ≤ h → ∀ i : Fin k, ∀ j : ℕ, j ≤ 2 → ∀ z ∈ Icc lower upper,
          |iteratedDeriv j (fun x ↦ C i h x - x + G i x / (h : ℝ)) z| ≤
            A / (h : ℝ) ^ 2) →
      ∃ h₁ : ℕ, 1 ≤ h₁ ∧ ∃ K : ℝ, 0 ≤ K ∧
        ∀ h : ℕ, h₁ ≤ h → ∀ i : Fin k,
          (∀ z ∈ Icc lower upper, 0 < C i h z ∧ 0 < deriv (C i h) z) ∧
          C1Bound (Icc lower upper) (fun z ↦ Real.log (pullbackWeight h (C i h) z))
            (fun z ↦ G i z / z) (K / (h : ℝ)) ∧
          C1Bound (Icc lower upper) (pullbackWeight h (C i h))
            (fun z ↦ Real.exp (G i z / z)) (K / (h : ℝ))) ∧
    (∀ (n bBudget M N R : ℕ) (A : AnalyticFamily n bBudget M)
      (a γ : ℝ) (α b : Fin N → ℝ),
      1 ≤ N → 0 < a → (∀ i, 0 < b i) → A.lower < A.upper →
      ∀ roots : Fin R → ℝ, Function.Injective roots →
      (∀ i, template N a γ α b (roots i) = 0 ∧
        deriv (template N a γ α b) (roots i) ≠ 0) →
      ∃ ell : ℕ, 0 < ell ∧ (∀ i, |roots i| < (ell : ℝ)) ∧
      ∃ theta : ℚ, 0 < theta ∧
        HasSimpleZeros (phase N a γ α b ell theta) (Ioo 0 (2 * (ell : ℝ))) R ∧
      ∃ T : ℝ, 0 < T ∧
      let I := Icc A.lower A.upper
      let f := fun x ↦ phase N a γ α b ell theta
        (T * (A.forward.firstVariation x / A.base.eval x))
      HasSimpleZeros f (Ioo A.lower A.upper) (R * M) ∧
      ∀ ε : ℝ, 0 < ε →
      ∃ m : ℕ, 1 ≤ m ∧
        (∀ r : Fin 3, |(-frequency theta r * T / (m : ℝ))| < A.radius) ∧
      let d := pathData A N a γ α b ell theta T m
      FoldingBudget.InputWords d I n bBudget ∧
      ∃ L : ℝ, 0 < L ∧
      let χ := FoldingBudget.coordinate d m L
      let J := χ '' I
      StrictMonoOn χ I ∧ J = Icc (χ A.lower) (χ A.upper) ∧
      (∀ x ∈ I, 1 < χ x ∧ 0 < deriv χ x ∧ ContDiffAt ℝ 2 χ x) ∧
      ∃ h₀ : ℕ, 1 ≤ h₀ ∧ ∀ h : ℕ, h₀ ≤ h →
        ∃ U : Set ℝ, ∃ F : ℕ → OpenPartialHomeomorph ℝ ℝ,
          RealizedPath d N m h L I U F ∧
          let Qh := ChainVariation.weightSum h (2 * N + 1) d.outer F
          ContDiffOn ℝ 1 Qh U ∧ C1Close I (fun x ↦ Qh (χ x)) f ε ∧
          HasSimpleZeros Qh (Ioo (χ A.lower) (χ A.upper)) (R * M)) := by
  constructor
  · intro k lower upper G C hlo hlu hG hC hrem
    obtain ⟨A, hA, h₀, hh₀, hR⟩ := hrem
    obtain ⟨h₁, _, hh₁, K, hK, hbound, _⟩ :=
      Hilbert16.outer_weight_c1_limit k lower upper G C hlo hlu hG hC A hA h₀ hh₀ hR
    refine ⟨h₁, hh₁, K, hK, ?_⟩
    intro h hh i
    rcases hbound h hh i with ⟨hpos, hb⟩
    refine ⟨hpos, ?_, ?_⟩
    · intro z hz
      exact ⟨(hb z hz).1, (hb z hz).2.1⟩
    · intro z hz
      exact ⟨(hb z hz).2.2.1, (hb z hz).2.2.2⟩
  · intro n bBudget M N R A a γ α b hN ha hb hI roots hinj hroots
    obtain ⟨⟨ell, hell, hrell⟩, hphase⟩ :=
      PhaseReplacement.phase_replacement N R a γ α b hN ha hb roots hinj hroots
    have hphaseData := hphase ell hell hrell
    dsimp only at hphaseData
    obtain ⟨_, _, _, _, _, hanalytic, _, _, l, r, _, _, θ₀, _, _, hrat⟩ := hphaseData
    obtain ⟨theta, htheta, _, _, w, hwinj, hw⟩ := hrat 1 zero_lt_one
    have hwphase : HasSimpleZeros (phase N a γ α b ell theta)
        (Ioo 0 (2 * (ell : ℝ))) R := by
      refine ⟨w, hwinj, ?_⟩
      intro i
      exact ⟨(hw i).2.1, (hw i).2.2.1, (hw i).2.2.2⟩
    refine ⟨ell, hell, hrell, theta, htheta, hwphase, ?_⟩
    -- Only the regularity part of source transport is needed to prepare the old roots.
    obtain ⟨UV, hUV, hIUV, _, _, hV, _⟩ :=
      frozen_source_transport (k := 0) A (fun i ↦ Fin.elim0 i) 0
    obtain ⟨UB, hUB, hIUB, _, _, hBase, hBasePos⟩ :=
      (WeightCoordinate.weight_coordinate 0).2.1 A.base (Icc A.lower A.upper) A.base_legal
    have hV₁ : ContDiffOn ℝ 1 A.forward.firstVariation UV := hV.contDiffOn hUV.uniqueDiffOn
    obtain ⟨c, hc, hcw⟩ := (Set.finite_range w).isCompact.exists_forall_le'
      continuousOn_id (show ∀ x ∈ Set.range w, (0 : ℝ) < x by
        rintro x ⟨i, rfl⟩
        exact (hw i).2.1.1)
    let d : ℝ := c + 2 * (ell : ℝ) + 1
    have hellR : (0 : ℝ) < ell := by exact_mod_cast hell
    have hcd : c < d := by dsimp [d]; linarith
    have hwcd : ∀ i, w i ∈ Icc c d := by
      intro i
      refine ⟨hcw (w i) ⟨i, rfl⟩, ?_⟩
      have hi := (hw i).2.1.2
      dsimp [d]
      linarith
    have hthetaR : (0 : ℝ) < theta := by exact_mod_cast htheta
    have hψ : AnalyticOnNhd ℝ (phase N a γ α b ell theta) univ :=
      (hanalytic (theta : ℝ) hthetaR).1
    obtain ⟨T, hT, hmult⟩ := rootMultiplication A.lower A.upper c d hI hc hcd
      A.base.eval A.forward.firstVariation (phase N a γ α b ell theta)
      (UV ∩ UB) (hUV.inter hUB) (fun x hx ↦ ⟨hIUV hx, hIUB hx⟩)
      (hBase.mono inter_subset_right) (hV₁.mono inter_subset_left)
      (fun x hx ↦ (hBasePos x (hIUB hx)).1)
      M R A.roots w A.roots_strictMono.injective hwinj A.roots_mem
      A.variation_zero A.variation_simple hwcd
      (fun j ↦ (hψ (w j) (mem_univ _)).differentiableAt)
      (fun j ↦ (hw j).2.2.1) (fun j ↦ (hw j).2.2.2)
    obtain ⟨y, hyinj, hy⟩ := hmult T le_rfl
    let e : Fin (R * M) ≃ Fin M × Fin R :=
      finProdFinEquiv.symm.trans (Equiv.prodComm _ _)
    have hmultRoots : HasSimpleZeros
        (fun x ↦ phase N a γ α b ell theta
          (T * (A.forward.firstVariation x / A.base.eval x)))
        (Ioo A.lower A.upper) (R * M) := by
      refine ⟨fun i ↦ y (e i), hyinj.comp e.injective, ?_⟩
      intro i
      exact ⟨(hy (e i)).1, (hy (e i)).2.2.1, (hy (e i)).2.2.2.2⟩
    refine ⟨T, hT, hmultRoots, ?_⟩
    intro ε hε
    obtain ⟨m, hm, hsample, hwords, L, hL, hmono, hImage, hcoord, h₀, hh₀, hrealize⟩ :=
      frozen_template_realization n bBudget M N R A a γ α b ell theta T
        hN ha hb hI hell htheta hT hmultRoots ε hε
    refine ⟨m, hm, hsample, hwords, L, hL, hmono, hImage, hcoord, h₀, hh₀, ?_⟩
    intro h hh
    obtain ⟨U, F, hopen, hJU, hUpos, hdom, hana, hsmooth, hderiv,
      hfwd, hinverse, hid, hprefix, htrans, hQ, hclose, hzeros⟩ := hrealize h hh
    exact ⟨U, F, ⟨hopen, hJU, hUpos, hdom, hana, hsmooth, hderiv,
      hfwd, hinverse, hid, hprefix, htrans⟩, hQ, hclose, hzeros⟩

end Hilbert16.OuterTransport
