/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.FinitePathRegularity.FirstVariation
public import LeanPool.Hilbert16.Proof.FinitePathRegularity.LegalNeighborhood
public import LeanPool.Hilbert16.Proof.Analysis.UniformC2TaylorRemainder
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import LeanPool.Hilbert16.Proof.PositiveWord
public import LeanPool.Hilbert16.Proof.ExactPowerFlows
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# Common legal neighborhoods and the finite path's uniform C² expansion

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §1.1, lines 53–68,
and §3.3, lines 330–355. DAG node: `C07_FinitePathRegularity`.

The paths are arbitrary finite lists, including the empty list. Labels need no structure:
only labels occurring in the list require chart hypotheses. All data and the exponent are
fixed while the real parameter varies. The source's three-block path is a specialization.

The two predicates below spell out input representation conditions and output regularity.
The theorem's maps, words, inverse words and first field are explicit local expressions.
The flow words, finite concatenations and reverse increments reuse `ExactPowerFlows`.
No scalar power-flow evaluator or downstream compiler/path definition is introduced here.
The common input neighborhood is distinct from the moving images on which inverses act.
-/

@[expose] public section

namespace Hilbert16.FinitePathRegularity

open Set

/-- The given analytic chart and its supplied positive-power representations on a compact tube.

Source: §1.1, lines 53–68, and the fixed maps `B_r, χ` of §3.3, lines 330–350.
The open partial homeomorphism supplies actual inverse identities on its source and target.
Analyticity of both directions and the positive derivative give the analytic diffeomorphism.
Equality of word evaluations is required only on `I` and its actual image; extending those
equalities beyond the compact endpoints is a conclusion proved in the main theorem's proof.
This predicate imposes no exponent-product or word-length constraint.
-/
def ChartRepresentation (e : OpenPartialHomeomorph ℝ ℝ)
    (W G : PositiveWord) (I : Set ℝ) : Prop :=
  I ⊆ e.source ∧ e.source ⊆ Ioi 0 ∧ e.target ⊆ Ioi 0 ∧
  OrdConnected e.source ∧ OrdConnected e.target ∧
  AnalyticOnNhd ℝ (fun x ↦ e x) e.source ∧
  AnalyticOnNhd ℝ (fun y ↦ e.symm y) e.target ∧
  (∀ x ∈ e.source, 0 < deriv (fun y ↦ e y) x) ∧
  W.LegalOn I ∧ G.LegalOn (e '' I) ∧
  EqOn W.eval (fun x ↦ e x) I ∧ EqOn G.eval (fun y ↦ e.symm y) (e '' I)

/-- Regularity and exact inversion for two specified parameter-dependent word representations.

Source: the common positive-domain convention of §1.1, lines 53–68, and §3.3, lines 350–355;
the moving-image clarification in `coord/PROOF_ROUTE.md`, Section 3, item 3.
Both words are legal on the common input set `U`. In addition the forward word is legal on
`g η '' U` and the backward word on `f η '' U`, and both represent their displayed maps there.
These extra image conditions permit both inverse identities without assuming that either map
preserves `U`. `LegalOn` checks every atom prefix, including input and final output.
-/
def RegularInverseWords (f g : ℝ → ℝ → ℝ) (W G : ℝ → PositiveWord)
    (ε : ℝ) (U : Set ℝ) : Prop :=
  AnalyticOnNhd ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2) (Ioo (-ε) ε ×ˢ U) ∧
  AnalyticOnNhd ℝ (fun p : ℝ × ℝ ↦ g p.1 p.2) (Ioo (-ε) ε ×ˢ U) ∧
  ∀ η : ℝ, |η| < ε →
    (W η).LegalOn U ∧ (G η).LegalOn U ∧
    EqOn (W η).eval (f η) U ∧ EqOn (G η).eval (g η) U ∧
    (W η).LegalOn (g η '' U) ∧ (G η).LegalOn (f η '' U) ∧
    EqOn (W η).eval (f η) (g η '' U) ∧ EqOn (G η).eval (g η) (f η '' U) ∧
    StrictMonoOn (f η) U ∧ StrictMonoOn (g η) U ∧
    (∀ z ∈ U, 0 < deriv (f η) z ∧ 0 < deriv (g η) z) ∧
    (∀ z ∈ U, g η (f η z) = z ∧ f η (g η z) = z)

/-- A finite source path has common analytic legal domains and a uniform C² Taylor remainder.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §1.1, lines 53–68,
and §3.3, lines 330–355. Node `C07_FinitePathRegularity`.

The maps use the supplied analytic charts, while the words use their supplied compact
representations. The theorem proves that these descriptions agree on the needed enlarged
domains. The label type can be arbitrary because the fixed list uses only finitely many labels.
In traversal order a transition `E_j ∘ E_k⁻` is the inverse word for k followed by the word for j.
No assumption is made that the complete path returns to zero or that it preserves a compact tube.

Natural-language proof (the nine steps recorded in the node):

1. Apply `C09_UniformLegalTube` with constant coefficients to each supplied word, on its
   compact input or image interval. All atom prefixes remain positive and the evaluations
   are analytic on a slightly larger open interval. Intersect with the given chart domains.
   The word and chart agree on the nonempty interior of the original compact interval, so
   they agree on a neighborhood of its midpoint. `M_C07_AnalyticIdentity` extends equality
   over the enlarged connected interval. Do this for each used B and its inverse and for χ
   and its inverse. Their compact images are nondegenerate intervals, since the charts are
   continuous and increasing. Thus the given words are the same analytic maps beyond both
   endpoints; their representation lengths are retained.
2. For m≥1, `C05_ExactPowerFlows` gives the positive-domain flow identities, the exact
   inverse by sign reversal, and the moving-input parameter derivative. For m=0 the same
   explicit word reduces to translation `y+κη` followed by identity. On its positive input
   and output domain the inverse is translation by `-κη`, and the moving-input derivative
   is `y′(0)+κ`. The conjugate field is therefore `-δ/B′`, the required formula at m=0.
3. Represent a source step by W, the two flow atoms with coefficient -δ, then G. A prefix
   state has traversal word Xinv, followed by the first j source blocks, then X. Its inverse
   uses the reversed first j steps with negated increments. Include all these words, all
   transition words, their inverses, and both round trips of each forward/inverse pair in
   one finite inventory. The coefficients are constant or affine in η.
4. At η=0 every whole source block is identity. Starting from J=χ(I), Xinv visits I,
   each W visits B(I), the raw flow prefixes visit B(x)^(m+1) and B(x), G returns to x,
   and X returns to J. Thus every atom prefix in the inventory and its round trips is
   positive on J. Also require every internal chart input to lie in the extended chart
   intervals from step 1. Choose bounded open subintervals containing the corresponding
   compact values; their endpoints give finitely many strict continuous inequalities.
5. Apply the generic tube lemma to that inventory and those additional inequalities.
   Choose ε>0 and an open positive interval U containing J, inside χ.target and with
   χ⁻¹(U) in all the used source charts. Joint analytic formulas, representation equality
   and every atom's positivity now hold uniformly for |η|<ε. The second halves of the
   round trips give legality and representation equality on the actual moving images.
   No inclusion of either image in U is asserted or needed.
6. The chart inequalities allow cancellation of each B with its inverse around the exact
   sign-reversed flow. Cancel the path in reverse order and then the χ pairs. This proves
   both inverse identities for every prefix and transition. A legal atom has derivative
   `c*ν*x^(ν-1)>0`; the scalar chain rule gives a positive derivative for each whole word.
   Empty words have derivative one. Analyticity supplies continuity; since U is convex,
   `M_C04_StrictMonoOfDerivPos` gives strict monotonicity for all maps on U.
7. For a moving input y(η)=D_(j-1)(η,x), put b=y′(0) and B=B_(r_j). Differentiating
   B(y(η)) gives B′(x)b. The raw moving-input formula gives
   `B′(x)b-δ_j*B(x)^(-m)`. Differentiate B⁻¹(B(x))=x to obtain the inverse derivative
   `1/B′(x)`. The final derivative is therefore `b-δ_j*B(x)^(-m)/B′(x)`.
   Induction starting from the empty path gives D_j(0,x)=x and first derivative -G_j(x),
   where G_j is the displayed finite sum. This uses no net-zero or registration assumption.
8. At z=χ(x), the fixed χ⁻¹ contributes no parameter derivative. The outer χ multiplies
   the field by χ′(x), giving E_j(0,z)=z and first derivative -G_adjusted_j(z) throughout U.
   The fields are analytic there: positive B and B′ allow the powers and division, and
   analytic differentiation and composition preserve analyticity.
9. Apply `C07_UniformC2TaylorRemainder` to the finite family E_j, j≤c.length, analytic
   on (-ε,ε)×U, on the compact J. On the smaller closed strip |η|≤ρ=ε/2, its mixed
   derivatives with two parameter and at most two spatial differentiations are continuous
   and uniformly bounded. Taylor in η for each spatial derivative yields one A≥0 and
   error at most Aη². Negative η uses the reflected function t↦E_j(-t,z). Step 8 identifies
   the remainder with E_j(η,z)-z+ηG_adjusted_j(z) on an open neighborhood, so ordinary spatial
   derivatives agree even at endpoints of J. All bounds are after the finite data freeze.

For an empty path the evaluated prefix is χ∘χ⁻¹ on U and the first field and remainder
vanish. For m=0 this includes nonzero translations, which demonstrate why compact self-map
conditions must not be inserted. The theorem leaves one named stage-2 proof obligation.
-/
theorem finite_path_regularity {ι : Type*} (m : ℕ) (c : List (ι × ℝ))
    (B : ι → OpenPartialHomeomorph ℝ ℝ) (χ : OpenPartialHomeomorph ℝ ℝ)
    (W G : ι → PositiveWord) (X Xinv : PositiveWord)
    (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (hB : ∀ s ∈ c, ChartRepresentation (B s.1) (W s.1) (G s.1) (Icc a b))
    (hχ : ChartRepresentation χ X Xinv (Icc a b)) :
    let J : Set ℝ := χ '' Icc a b
    let step : ℝ → (ι × ℝ) → ℝ → ℝ := fun η s x ↦
      (B s.1).symm ((ExactPowerFlows.word m (-s.2) η).eval (B s.1 x))
    let run : ℝ → List (ι × ℝ) → ℝ → ℝ := fun η path x ↦
      path.foldl (fun y s ↦ step η s y) x
    let E : ℕ → ℝ → ℝ → ℝ := fun j η z ↦ χ (run η (c.take j) (χ.symm z))
    let Einv : ℕ → ℝ → ℝ → ℝ := fun j η z ↦
      χ (run η (ExactPowerFlows.reverseIncrements (c.take j)) (χ.symm z))
    let EW : ℕ → ℝ → PositiveWord := fun j η ↦
      Xinv ++ ExactPowerFlows.conjugateSequence m W G (c.take j) η ++ X
    let EWInv : ℕ → ℝ → PositiveWord := fun j η ↦
      Xinv ++ ExactPowerFlows.conjugateSequence m W G
        (ExactPowerFlows.reverseIncrements (c.take j)) η ++ X
    let field : ℕ → ℝ → ℝ := fun j x ↦
      ((c.take j).map (fun s ↦
        s.2 * Real.rpow (B s.1 x) (-(m : ℝ)) / deriv (fun y ↦ B s.1 y) x)).sum
    let transported : ℕ → ℝ → ℝ := fun j z ↦
      deriv (fun x ↦ χ x) (χ.symm z) * field j (χ.symm z)
    ∃ ε : ℝ, 0 < ε ∧ ∃ U : Set ℝ,
      IsOpen U ∧ OrdConnected U ∧ J ⊆ U ∧ U ⊆ Ioi 0 ∧ U ⊆ χ.target ∧
      (∀ s ∈ c, χ.symm '' U ⊆ (B s.1).source) ∧
      (∀ j : ℕ, j ≤ c.length → RegularInverseWords (E j) (Einv j) (EW j) (EWInv j) ε U) ∧
      (∀ j k : ℕ, j ≤ c.length → k ≤ c.length →
        RegularInverseWords
          (fun η z ↦ E j η (Einv k η z)) (fun η z ↦ E k η (Einv j η z))
          (fun η ↦ EWInv k η ++ EW j η) (fun η ↦ EWInv j η ++ EW k η) ε U) ∧
      (∀ j : ℕ, j ≤ c.length →
        EqOn (E j 0) id U ∧ AnalyticOnNhd ℝ (transported j) U ∧
        ∀ z ∈ U, HasDerivAt (fun η ↦ E j η z) (-transported j z) 0) ∧
      ∃ A : ℝ, 0 ≤ A ∧ ∃ ρ : ℝ, 0 < ρ ∧ ρ < ε ∧
        ∀ η : ℝ, |η| ≤ ρ → ∀ j : ℕ, j ≤ c.length →
          ∀ k : ℕ, k ≤ 2 → ∀ z ∈ J,
            |iteratedDeriv k (fun x ↦ E j η x - x + η * transported j x) z| ≤ A * η ^ 2 := by
  intro J step run E Einv EW EWInv field transported
  -- The geometric domain obligation is separate from the pointwise variation calculation.
  obtain ⟨ε, hε, U, hU, hUord, hJU, hUpos, hUχ, hUB, hprefix, htransition⟩ :=
    finite_path_legal_neighborhood m c B χ W G X Xinv a b ha hab hB hχ
  have hχa := hχ.2.2.2.2.2.1
  have hBdata (s : ι × ℝ) (hs : s ∈ c) (x : ℝ) (hx : x ∈ (B s.1).source) :
      x ∈ (B s.1).source ∧ 0 < B s.1 x ∧ DifferentiableAt ℝ (B s.1) x ∧
        deriv (B s.1) x ≠ 0 := by
    have hb := hB s hs
    exact ⟨hx, hb.2.2.1 ((B s.1).map_source hx),
      (hb.2.2.2.2.2.1 x hx).differentiableAt, ne_of_gt (hb.2.2.2.2.2.2.2.1 x hx)⟩
  have hfirst (j : ℕ) (hj : j ≤ c.length) (z : ℝ) (hz : z ∈ U) :
      E j 0 z = z ∧ HasDerivAt (fun η ↦ E j η z) (-transported j z) 0 := by
    have hzχ := hUχ hz
    have hxχ := χ.map_target hzχ
    have hp := finite_path_first_variation m (c.take j) B (χ.symm z) (by
      intro s hs
      have hsc := List.mem_of_mem_take hs
      exact hBdata s hsc _ (hUB s hsc ⟨z, hz, rfl⟩))
    have hzero : run 0 (c.take j) (χ.symm z) = χ.symm z := hp.1
    refine ⟨?_, ?_⟩
    · change χ (run 0 (c.take j) (χ.symm z)) = z
      rw [hzero, χ.right_inv hzχ]
    · have hd := (hχa (χ.symm z) hxχ).differentiableAt.hasDerivAt
      have h := hd.comp_of_eq 0 hp.2 hzero.symm
      convert h using 1
      · rfl
      · dsimp only [transported, field]
        ring
  have hJ : IsCompact J := isCompact_Icc.image_of_continuousOn
    (χ.continuousOn.mono hχ.1)
  have ht := uniform_c2_taylor_remainder
    (fun j : Fin (c.length + 1) ↦ fun p : ℝ × ℝ ↦ E j.val p.1 p.2)
    J U ε hJ hU hJU hε (fun j ↦ (hprefix j.val (Nat.le_of_lt_succ j.isLt)).1)
  have hvar (j : ℕ) (hj : j ≤ c.length) :
      EqOn (fun z ↦ -deriv (fun η ↦ E j η z) 0) (transported j) U := by
    intro z hz
    change -deriv (fun η ↦ E j η z) 0 = transported j z
    rw [(hfirst j hj z hz).2.deriv, neg_neg]
  refine ⟨ε, hε, U, hU, hUord, hJU, hUpos, hUχ, hUB, hprefix, htransition, ?_, ?_⟩
  · intro j hj
    refine ⟨fun z hz ↦ (hfirst j hj z hz).1, ?_, fun z hz ↦ (hfirst j hj z hz).2⟩
    exact AnalyticOnNhd.congr hU (ht.1 ⟨j, Nat.lt_succ_of_le hj⟩).2.neg (hvar j hj)
  · have hhalf : 0 < ε / 2 := half_pos hε
    have hhalfε : ε / 2 < ε := half_lt_self hε
    obtain ⟨A, hA, hbound⟩ := ht.2 (ε / 2) hhalf hhalfε
    refine ⟨A, hA, ε / 2, hhalf, hhalfε, ?_⟩
    intro η hη j hj k hk z hz
    have heq : EqOn
        (fun x ↦ E j η x - x + η * transported j x)
        (fun x ↦ E j η x - E j 0 x - η * deriv (fun t ↦ E j t x) 0) U := by
      intro x hx
      change E j η x - x + η * transported j x =
        E j η x - E j 0 x - η * deriv (fun t ↦ E j t x) 0
      rw [(hfirst j hj x hx).1, (hfirst j hj x hx).2.deriv]
      ring
    rw [heq.iteratedDeriv_of_isOpen hU k (hJU hz)]
    exact hbound ⟨j, Nat.lt_succ_of_le hj⟩ η hη k hk z hz

end Hilbert16.FinitePathRegularity
