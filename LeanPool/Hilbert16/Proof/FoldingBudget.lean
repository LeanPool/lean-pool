/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.PositiveWord
public import LeanPool.Hilbert16.Proof.FoldingWordLegality
public import LeanPool.Hilbert16.Proof.AnalyticFamily.JointAnalyticity
public import LeanPool.Hilbert16.Proof.PositiveWord.InverseTail
public import LeanPool.Hilbert16.Proof.CompactFiniteMapTube
public import LeanPool.Hilbert16.Proof.PositiveWord.BlockLegality
public import LeanPool.Hilbert16.Proof.PositiveWord.InverseChartOn
public import LeanPool.Hilbert16.Proof.FoldingWordAccounting
public import LeanPool.Hilbert16.Proof.FoldingWordEvaluation
public import LeanPool.Hilbert16.Proof.FoldingWordInverseEvaluation
public import LeanPool.Hilbert16.Proof.PositiveWord.InverseExponentProduct
public import LeanPool.Hilbert16.Proof.ChainVariation
public import LeanPool.Hilbert16.Proof.WeightCoordinate
public import LeanPool.Hilbert16.Proof.ExactPowerFlows
public import LeanPool.Hilbert16.Proof.RegisteredPathDynamics
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
public import Mathlib.Data.List.OfFn

/-!
# The three-block compiler's forward, inverse and folded-base budgets

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §1.1, lines 53–78,
§3.2, lines 311–325, and §3.3, lines 328–378. DAG node: `C09_FoldingBudget`.

Lists are in traversal order. The unregistered first-block return is present; there is
no return in the third block. The three source labels `0,1,2 : Fin 3` denote the
frequencies `+1, θ, -1`. The numerical value of θ is immaterial to this representation
lemma: the compiler supplies its three sampled words after choosing θ,T,m.

The actual flow evaluator and interleaved family are reused from `Paper.ChainVariation`.
The open partial homeomorphisms required there are conclusions here, identified with
explicit raw path maps and inverses on their open domains. All positive-power words use
the existing `Hilbert16.PositiveWord`; no abstract length or cycle-count predicate occurs.
-/

@[expose] public section

noncomputable section

namespace Hilbert16.FoldingBudget

open Set

/-- The fixed base/source words and three-block coefficients from source lines 311–359.
Only `beta 1,...,beta N` and `gamma 1,...,gamma N` are read; both initial states are zero.
The supplied inverse words are separate representations, not segmentwise inversions. -/
structure Data where
  /-- Reference parameter for the family. -/
  base : PositiveWord
  /-- Word that inverts the baseline word on its image. -/
  baseInv : PositiveWord
  /-- Input map of the source family. -/
  source : Fin 3 → PositiveWord
  /-- Inverse of the source map on its legal domain. -/
  sourceInv : Fin 3 → PositiveWord
  /-- Coefficients of the first block in the registered path. -/
  beta : ℕ → ℝ
  /-- Coefficients of the second block in the registered path. -/
  gamma : ℕ → ℝ
  /-- Coefficient of the middle increment between the two blocks. -/
  middle : ℝ
  /-- Coefficients of the outer linear combination in the realization. -/
  outer : ℕ → ℝ

/-- A fixed-length list whose segment data vary with the outer parameter, as required
by the analytic-family definition at source lines 71–78. Its data are explicit functions;
analyticity, legality and its budget are separate propositions in the theorem. -/
structure WordFamily where
  /-- Number of entries in the finite construction. -/
  size : ℕ
  /-- Local piece of the trajectory between specified times. -/
  segment : Fin size → ℝ → PowerSegment

/-- The word at parameter `u`, in the traversal order of source Definition `def:word`. -/
def WordFamily.word (F : WordFamily) (u : ℝ) : PositiveWord :=
  List.ofFn (fun i ↦ F.segment i u)

/-- Analyticity of the three real coefficient functions of every segment, as in
source line 74. No analytic condition is imposed on proposition-valued positivity fields. -/
def WordFamily.AnalyticOn (F : WordFamily) (S : Set ℝ) : Prop :=
  ∀ i, AnalyticOnNhd ℝ (fun u ↦ (F.segment i u).a) S ∧
    AnalyticOnNhd ℝ (fun u ↦ (F.segment i u).c) S ∧
    AnalyticOnNhd ℝ (fun u ↦ (F.segment i u).nu) S

/-- The coordinate `χ = χ_L ∘ B`, source lines 320–324, with its actual base word. -/
def coordinate (d : Data) (m : ℕ) (L x : ℝ) : ℝ :=
  WeightCoordinate.composed m L d.base.eval x

/-- `B⁻¹ ∘ χ_L⁻¹`, source lines 66 and 320. Its legal input domain is above one. -/
def coordinateInv (d : Data) (m : ℕ) (L z : ℝ) : ℝ :=
  d.baseInv.eval (WeightCoordinate.inverseCoordinate m L z)

/-- The exact source conjugate `F_{r,η}(δ)`, including the minus sign on δ,
from source line 330, evaluated using the existing two-segment conjugate word. -/
def sourceMap (d : Data) (m : ℕ) (η : ℝ) (s : Fin 3 × ℝ) (x : ℝ) : ℝ :=
  (ExactPowerFlows.conjugateWord m (d.source s.1) (d.sourceInv s.1) s.2 η).eval x

/-- The complete source path from lines 336–341. The first return is not registered,
but is included as a real step. The third block stops at `gamma N`. -/
def steps (d : Data) (N : ℕ) : List (Fin 3 × ℝ) :=
  (List.range N).map (fun k ↦
    (0, d.beta (k + 1) - if k = 0 then 0 else d.beta k)) ++
  [(0, -d.beta N), (1, d.middle)] ++
  (List.range N).map (fun k ↦
    (2, d.gamma (k + 1) - if k = 0 then 0 else d.gamma k))

/-- Ordered evaluation of a finite source path, source line 344. -/
def runSteps (d : Data) (m : ℕ) (η : ℝ) (s : List (Fin 3 × ℝ)) (x : ℝ) : ℝ :=
  s.foldl (fun y a ↦ sourceMap d m η a y) x

/-- Legality inside each source conjugate, not merely positivity of its final output.
Source line 330 and the neighborhood clarification in `coord/PROOF_ROUTE.md`, §3. -/
def LegalSourceStep (d : Data) (m : ℕ) (η : ℝ) (s : Fin 3 × ℝ) (x : ℝ) : Prop :=
  (d.source s.1).LegalOn {x} ∧
  0 < ChainVariation.radicand m (-s.2) η ((d.source s.1).eval x) ∧
  (d.sourceInv s.1).LegalOn
    {ChainVariation.powerFlow m (-s.2) η ((d.source s.1).eval x)}

/-- Every source block is legal at its own intermediate input, source lines 344–355. -/
def LegalSteps (d : Data) (m : ℕ) (η : ℝ) (s : List (Fin 3 × ℝ)) (x : ℝ) : Prop :=
  ∀ k : Fin s.length,
    LegalSourceStep d m η (s.get k) (runSteps d m η (s.take k.val) x)

/-- The registration `j_i` of source lines 336–341. For N=1 it reads 0,1,3,4. -/
def registration (N i : ℕ) : ℕ := if i ≤ N then i else i + 1

/-- The raw state `C_j = χ D_j χ⁻¹` of line 350, with `C_0=id` exactly. -/
def state (d : Data) (N m : ℕ) (L η : ℝ) (j : ℕ) (z : ℝ) : ℝ :=
  if j = 0 then z else
    coordinate d m L (runSteps d m η ((steps d N).take j) (coordinateInv d m L z))

/-- The explicit reverse path for the inverse state, used only on its proper image
in the conclusion. Source lines 344 and 369–378. -/
def stateInv (d : Data) (N m : ℕ) (L η : ℝ) (j : ℕ) (z : ℝ) : ℝ :=
  if j = 0 then z else coordinate d m L
    (runSteps d m η (ExactPowerFlows.reverseIncrements ((steps d N).take j))
      (coordinateInv d m L z))

/-- The two surviving conjugated flows in the folded base K, source lines 373–376.
The middle-frequency step acts before the last-frequency step. -/
def foldedBase (d : Data) (m : ℕ) (L η : ℝ) (N : ℕ) (z : ℝ) : ℝ :=
  coordinate d m L (sourceMap d m η (2, d.gamma N)
    (sourceMap d m η (1, d.middle) (coordinateInv d m L z)))

/-- The reverse of the folded base in source line 378; the last-frequency inverse
acts first. There is no extra third-block return. -/
def foldedBaseInv (d : Data) (m : ℕ) (L η : ℝ) (N : ℕ) (z : ℝ) : ℝ :=
  coordinate d m L (sourceMap d m η (1, -d.middle)
    (sourceMap d m η (2, -d.gamma N) (coordinateInv d m L z)))

/-- The hypotheses on supplied word representations in source lines 72–75 and 311–315.
Only forward exponent products are assumed to be one; inverse products must be derived.
Inverse identities on the image follow from the displayed left-inverse identities. -/
def InputWords (d : Data) (I : Set ℝ) (n b : ℕ) : Prop :=
  d.base.length ≤ b ∧ d.baseInv.length ≤ b ∧
  d.base.LegalOn I ∧ d.baseInv.LegalOn (d.base.eval '' I) ∧
  (∀ x ∈ I, d.baseInv.eval (d.base.eval x) = x) ∧
  d.base.exponentProduct = 1 ∧
  ∀ r : Fin 3, (d.source r).length ≤ n ∧ (d.sourceInv r).length ≤ n ∧
    (d.source r).LegalOn I ∧
    (d.sourceInv r).LegalOn ((d.source r).eval '' I) ∧
    (∀ x ∈ I, (d.sourceInv r).eval ((d.source r).eval x) = x) ∧
    (d.source r).exponentProduct = 1

/-- Blocks between consecutive registrations. The return and middle step share one
block, and the last block has no return. Source §3.3, lines 336–341 and 369. -/
def blocks (d : Data) (N : ℕ) : List (List (Fin 3 × ℝ)) :=
  (List.range N).map (fun k ↦
    [(0, d.beta (k + 1) - if k = 0 then 0 else d.beta k)]) ++
  [[(0, -d.beta N), (1, d.middle)]] ++
  (List.range N).map (fun k ↦
    [(2, d.gamma (k + 1) - if k = 0 then 0 else d.gamma k)])

/-- The concrete coordinate words, source §3.2, line 320. -/
def coordinateWord (d : Data) (m : ℕ) (L : ℝ) (hL : 0 < L) : PositiveWord :=
  d.base ++ WeightCoordinate.forwardWord m L hL

/-- The supplied inverse base follows the inverse weight coordinate. Source §3.2, line 320. -/
def inverseCoordinateWord (d : Data) (m : ℕ) (L : ℝ) (hL : 0 < L) : PositiveWord :=
  WeightCoordinate.inverseWord m L hL ++ d.baseInv

/-- An actual source word at fixed eta, source §3.3, line 330. -/
def sourceWord (d : Data) (m : ℕ) (η : ℝ) (s : Fin 3 × ℝ) : PositiveWord :=
  ExactPowerFlows.conjugateWord m (d.source s.1) (d.sourceInv s.1) s.2 η

/-- Forward transition words, in registered order. Source §3.3, line 369. -/
def transitionWords (d : Data) (N m : ℕ) (L : ℝ) (hL : 0 < L) (η : ℝ) :
    List PositiveWord :=
  (blocks d N).map (FoldingWordAccounting.transition (coordinateWord d m L hL)
    (inverseCoordinateWord d m L hL) (sourceWord d m η))

/-- Inverse transitions in the same indexed order; each inner path is reversed and
negated, while the supplied short inverse representations are retained. Source §3.3, line 378. -/
def inverseTransitionWords (d : Data) (N m : ℕ) (L : ℝ) (hL : 0 < L) (η : ℝ) :
    List PositiveWord :=
  ((blocks d N).map List.reverse).map
    (FoldingWordAccounting.transition (coordinateWord d m L hL)
      (inverseCoordinateWord d m L hL) (fun s ↦ sourceWord d m η (s.1, -s.2)))

/-- Convert the existing list representation of a family to the finite-index representation.
The size and all coefficients are preserved. Source §1.1, lines 72–74. -/
def indexedFamily (w : PositiveWordFamily) : WordFamily where
  size := w.length
  segment i := w.get i

/-- The complete forward family uses all registered transitions and outer insertions.
Source §3.3, line 359. -/
def forwardFamily (d : Data) (N m h : ℕ) (L : ℝ) (hL : 0 < L) : WordFamily :=
  indexedFamily (FoldingWordAccounting.forward h d.outer 0
    (transitionWords d N m L hL (h : ℝ)⁻¹))

/-- The complete inverse family reverses transitions and negates outer flow times.
Source §3.3, lines 369–378. -/
def backwardFamily (d : Data) (N m h : ℕ) (L : ℝ) (hL : 0 < L) : WordFamily :=
  indexedFamily (FoldingWordAccounting.backward h d.outer 0
    (inverseTransitionWords d N m L hL (h : ℝ)⁻¹))

/-- The folded base retains only the middle and last source flows, in that order.
Source §3.3, lines 373–376. -/
def shortBaseWord (d : Data) (N m h : ℕ) (L : ℝ) (hL : 0 < L) : PositiveWord :=
  FoldingWordAccounting.transition (coordinateWord d m L hL)
    (inverseCoordinateWord d m L hL) (sourceWord d m (h : ℝ)⁻¹)
    [(1, d.middle), (2, d.gamma N)]

/-- Reverse of the two surviving source flows. Source §3.3, lines 376–378. -/
def shortInverseBaseWord (d : Data) (N m h : ℕ) (L : ℝ) (hL : 0 < L) : PositiveWord :=
  FoldingWordAccounting.transition (coordinateWord d m L hL)
    (inverseCoordinateWord d m L hL) (sourceWord d m (h : ℝ)⁻¹)
    [(2, -d.gamma N), (1, -d.middle)]

/-- Indexing a list family preserves its actual word at every parameter.
Source §1.1, lines 72–74. This includes the empty word. -/
theorem indexedFamily_word (w : PositiveWordFamily) (u : ℝ) :
    (indexedFamily w).word u = w.word u := by
  exact List.ofFn_getElem_eq_map w (fun s ↦ s u)

/-- The forward coordinate word evaluates to the raw coordinate formula.
Source §3.2, line 320. This algebraic identity needs no domain hypothesis. -/
theorem coordinateWord_eval (d : Data) (m : ℕ) (L : ℝ) (hL : 0 < L) (x : ℝ) :
    (coordinateWord d m L hL).eval x = coordinate d m L x := by
  rw [coordinateWord, PositiveWord.eval_append]
  simp [WeightCoordinate.forwardWord, PositiveWord.eval, PowerSegment.eval,
    coordinate, WeightCoordinate.composed, WeightCoordinate.coordinate,
    WeightCoordinate.radicand, div_eq_mul_inv, mul_comm]

/-- The inverse coordinate word evaluates to its explicit raw formula.
Source §3.2, line 320. This is a formula identity, not a global inverse assertion. -/
theorem inverseCoordinateWord_eval (d : Data) (m : ℕ) (L : ℝ) (hL : 0 < L) (z : ℝ) :
    (inverseCoordinateWord d m L hL).eval z = coordinateInv d m L z := by
  rw [inverseCoordinateWord, PositiveWord.eval_append]
  unfold coordinateInv
  congr 1
  simp only [WeightCoordinate.inverseWord, PositiveWord.eval, List.foldl_cons,
    List.foldl_nil, PowerSegment.eval, zero_add, one_mul, WeightCoordinate.inverseCoordinate]
  congr 1
  ring

/-- The concrete source path word is exactly the raw source-step fold.
Source §3.3, line 344. The empty path is included. -/
theorem sourcePath_eval (d : Data) (m : ℕ) (η : ℝ) (s : List (Fin 3 × ℝ)) (x : ℝ) :
    (ExactPowerFlows.conjugateSequence m d.source d.sourceInv s η).eval x =
      runSteps d m η s x := by
  exact FoldingWordAccounting.flatMap_eval (sourceWord d m η) s x

/-- The three source-step conditions are exactly all prefix inequalities of its word.
Source §3.3, line 330. Split the conjugate at its source, two flow atoms, and inverse;
the flow domain requires the source output and the radicand to be positive. -/
theorem sourceWord_legalOn_singleton_iff (d : Data) (m : ℕ) (η : ℝ)
    (s : Fin 3 × ℝ) (x : ℝ) :
    (sourceWord d m η s).LegalOn {x} ↔ LegalSourceStep d m η s x := by
  have heval (y : ℝ) : (ExactPowerFlows.word m (-s.2) η).eval y =
      ChainVariation.powerFlow m (-s.2) η y := by
    rw [ExactPowerFlows.eval_word]
    rfl
  simp only [sourceWord, ExactPowerFlows.conjugateWord,
    PositiveWord.legalOn_append_iff, image_singleton, PositiveWord.eval_append,
    ExactPowerFlows.word_legalOn, singleton_subset_iff, heval,
    ExactPowerFlows.domain, mem_ofPred_eq, LegalSourceStep, ChainVariation.radicand]
  constructor
  · rintro ⟨⟨hW, _, hrad⟩, hG⟩
    exact ⟨hW, hrad, hG⟩
  · rintro ⟨hW, hrad, hG⟩
    refine ⟨⟨hW, ?_, hrad⟩, hG⟩
    simpa [PositiveWord.prefixEval] using
      hW x rfl (d.source s.1).length (le_refl _)

/-- Stepwise path legality agrees with full word legality, retaining the empty input test.
Source §3.3, lines 330–355. Apply the finite-block criterion and identify each prefix
with its raw fold. The explicit positivity conjunct is essential when the path is empty. -/
theorem sourcePath_legalOn_singleton_iff (d : Data) (m : ℕ) (η : ℝ)
    (s : List (Fin 3 × ℝ)) (x : ℝ) :
    (ExactPowerFlows.conjugateSequence m d.source d.sourceInv s η).LegalOn {x} ↔
      0 < x ∧ LegalSteps d m η s x := by
  rw [ExactPowerFlows.conjugateSequence,
    PositiveWord.legalOn_flatMap_singleton_iff]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro k
  change (sourceWord d m η (s.get k)).LegalOn
    {(ExactPowerFlows.conjugateSequence m d.source d.sourceInv (s.take k.val) η).eval x} ↔ _
  rw [sourcePath_eval, sourceWord_legalOn_singleton_iff]

/-- All source prefixes and their explicit reverse paths share a positive analytic tube.
Source §3.3, lines 330–355. Apply `conjugate_tube` to the three supplied word pairs
and the singleton inventory containing the entire path. Its word legality becomes
`LegalSteps` by the prefix criterion; its inverse remains on the actual moving image.
This constructs the source-path tube, before conjugation by the weight coordinate. -/
theorem sourcePath_tube (d : Data) (N n b m : ℕ) (hm : 1 ≤ m)
    (lower upper : ℝ) (hlower : 0 < lower) (hinterval : lower < upper)
    (hwords : InputWords d (Icc lower upper) n b) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ O : Set ℝ, IsOpen O ∧ Icc lower upper ⊆ O ∧ O ⊆ Ioi 0 ∧
      ∀ j : ℕ, j ≤ 2 * N + 2 →
        AnalyticOnNhd ℝ
          (fun q : ℝ × ℝ ↦ runSteps d m q.1 ((steps d N).take j) q.2)
          (Ioo (-ε) ε ×ˢ O) ∧
        ∀ η : ℝ, |η| < ε → ∀ x ∈ O,
          LegalSteps d m η ((steps d N).take j) x ∧
          LegalSteps d m η (ExactPowerFlows.reverseIncrements ((steps d N).take j))
            (runSteps d m η ((steps d N).take j) x) ∧
          runSteps d m η (ExactPowerFlows.reverseIncrements ((steps d N).take j))
            (runSteps d m η ((steps d N).take j) x) = x := by
  have hsource := hwords.2.2.2.2.2.2
  obtain ⟨ε, hε, O, hO, hIO, hOpos, htube⟩ :=
    ExactPowerFlows.conjugate_tube m hm 3 d.source d.sourceInv lower upper
      hlower hinterval
      (fun r ↦ ⟨(hsource r).2.2.1, (hsource r).2.2.2.1, (hsource r).2.2.2.2.1⟩)
      [steps d N]
  refine ⟨ε, hε, O, hO, hIO, hOpos, ?_⟩
  intro j hj
  have hlen : (steps d N).length = 2 * N + 2 := by simp [steps]; omega
  obtain ⟨ha, hη⟩ := htube (steps d N) (by simp) j (by simpa only [hlen] using hj)
  refine ⟨?_, ?_⟩
  · simpa only [sourcePath_eval] using ha
  · intro η hηsmall x hx
    obtain ⟨hf, hg, hinv⟩ := hη η hηsmall
    have hfpoint := (sourcePath_legalOn_singleton_iff d m η _ x).mp
      (fun y hy ↦ hf y (by simpa only [mem_singleton_iff.mp hy] using hx))
    have hgpoint := (sourcePath_legalOn_singleton_iff d m η _
      ((ExactPowerFlows.conjugateSequence m d.source d.sourceInv
        ((steps d N).take j) η).eval x)).mp
      (fun y hy ↦ hg y (by rw [mem_singleton_iff.mp hy]; exact ⟨x, hx, rfl⟩))
    refine ⟨hfpoint.2, ?_, ?_⟩
    · simpa only [sourcePath_eval] using hgpoint.2
    · simpa only [sourcePath_eval] using hinv x hx

/-- The weight coordinate and its supplied inverse form an analytic chart on an
open neighborhood of the whole input interval, with target above one.
Source: §1.1, lines 61–78; §3.2, line 320; §3.3, line 350.
Proof: extend the base/inverse pair by `inverse_word_charts`. Append the two
weight-coordinate atoms in each direction. Their positivity and exact inverse
formulas give legality and cancellation on the extended domain and its actual
coordinate image. Apply `inverse_chart_on` to these explicit words. -/
theorem coordinate_chart (d : Data) (n b m : ℕ) (L lower upper : ℝ)
    (hL : 0 < L) (hlower : 0 < lower) (hinterval : lower < upper)
    (hwords : InputWords d (Icc lower upper) n b) :
    ∃ e : OpenPartialHomeomorph ℝ ℝ,
      Icc lower upper ⊆ e.source ∧ e.source ⊆ Ioi 0 ∧ e.target ⊆ Ioi 1 ∧
      (∀ x, e x = coordinate d m L x) ∧
      (∀ z, e.symm z = coordinateInv d m L z) ∧
      (coordinateWord d m L hL).LegalOn e.source ∧
      (inverseCoordinateWord d m L hL).LegalOn e.target ∧
      AnalyticOnNhd ℝ (fun x ↦ e x) e.source ∧
      AnalyticOnNhd ℝ (fun z ↦ e.symm z) e.target ∧
      ContDiffOn ℝ 2 (fun x ↦ e x) e.source ∧
      ContDiffOn ℝ 2 (fun z ↦ e.symm z) e.target := by
  obtain ⟨_, _, hb, hbi, hinv, _⟩ := hwords
  obtain ⟨U, V, hU, _, hIU, _, _, _, _, hBV, hbU, hbiV,
    _, _, _, _, hleft, _, _⟩ :=
    PositiveWord.inverse_word_charts d.base d.baseInv lower upper hlower hinterval hb hbi hinv
  have hc := (WeightCoordinate.weight_coordinate m).1 L hL
  have hbpos (x : ℝ) (hx : x ∈ U) : 0 < d.base.eval x := by
    simpa only [PositiveWord.prefixEval, List.take_length] using
      hbU x hx d.base.length le_rfl
  have hcoordpos (x : ℝ) (hx : x ∈ U) : 1 < coordinate d m L x :=
    hc.bijective.mapsTo (hbpos x hx)
  have hf : (coordinateWord d m L hL).LegalOn U := by
    apply hbU.append (hc.forward_legal.mono ?_)
    rintro y ⟨x, hx, rfl⟩
    exact hbpos x hx
  have hg : (inverseCoordinateWord d m L hL).LegalOn
      ((coordinateWord d m L hL).eval '' U) := by
    apply PositiveWord.LegalOn.append
    · apply hc.inverse_legal.mono
      rintro z ⟨x, hx, rfl⟩
      rw [coordinateWord_eval]
      exact hcoordpos x hx
    · apply hbiV.mono
      rintro y ⟨z, ⟨x, hx, rfl⟩, rfl⟩
      rw [coordinateWord_eval, hc.inverse_eval (hcoordpos x hx)]
      change WeightCoordinate.inverseCoordinate m L
        (WeightCoordinate.coordinate m L (d.base.eval x)) ∈ V
      rw [hc.left_inverse _ (hbpos x hx), ← hBV]
      exact ⟨x, hx, rfl⟩
  have hcancel (x : ℝ) (hx : x ∈ U) :
      (inverseCoordinateWord d m L hL).eval ((coordinateWord d m L hL).eval x) = x := by
    rw [coordinateWord_eval, inverseCoordinateWord_eval]
    change d.baseInv.eval (WeightCoordinate.inverseCoordinate m L
      (WeightCoordinate.coordinate m L (d.base.eval x))) = x
    rw [hc.left_inverse _ (hbpos x hx)]
    exact (hleft x hx).1
  obtain ⟨e, hsource, htarget, he, hei, hpos, _, ha, hai⟩ :=
    PositiveWord.inverse_chart_on _ _ U hU hf hg hcancel
  refine ⟨e, by simpa only [hsource] using hIU, hpos, ?_, ?_, ?_,
    by simpa only [hsource] using hf, by simpa only [htarget] using hg,
    ha, hai, ha.contDiffOn_of_completeSpace, hai.contDiffOn_of_completeSpace⟩
  · rw [htarget]
    rintro z ⟨x, hx, rfl⟩
    rw [coordinateWord_eval]
    exact hcoordpos x hx
  · intro x
    exact (he x).trans (coordinateWord_eval d m L hL x)
  · intro z
    exact (hei z).trans (inverseCoordinateWord_eval d m L hL z)

/-- Every source-path prefix has an analytic open inverse chart on the same open
neighborhood of the input interval, for every sufficiently small parameter.
Source: §3.3, lines 330–355. The zero prefix and repeated or zero increments are included.
Proof: retain the common tube from `sourcePath_tube`. Its stepwise legality is
exactly legality of the forward and reversed words. Its inverse identity allows
`inverse_chart_on` to construct each prefix chart on that same source. The target
is its actual image, the inverse is the explicit reversed path, and analyticity
of the legal words implies C² regularity. No invariance of the source is asserted. -/
theorem sourcePath_charts (d : Data) (N n b m : ℕ) (hm : 1 ≤ m)
    (lower upper : ℝ) (hlower : 0 < lower) (hinterval : lower < upper)
    (hwords : InputWords d (Icc lower upper) n b) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ O : Set ℝ, IsOpen O ∧ Icc lower upper ⊆ O ∧ O ⊆ Ioi 0 ∧
      (∀ j ≤ 2 * N + 2, AnalyticOnNhd ℝ
        (fun q : ℝ × ℝ ↦ runSteps d m q.1 ((steps d N).take j) q.2)
        (Ioo (-ε) ε ×ˢ O)) ∧
      ∀ η : ℝ, |η| < ε →
        ∃ E : Fin (2 * N + 3) → OpenPartialHomeomorph ℝ ℝ,
          ∀ j, (E j).source = O ∧
            (E j).target = runSteps d m η ((steps d N).take j.val) '' O ∧
            (E j).target ⊆ Ioi 0 ∧
            (∀ x, E j x = runSteps d m η ((steps d N).take j.val) x) ∧
            (∀ y, (E j).symm y = runSteps d m η
              (ExactPowerFlows.reverseIncrements ((steps d N).take j.val)) y) ∧
            AnalyticOnNhd ℝ (fun x ↦ E j x) O ∧
            AnalyticOnNhd ℝ (fun y ↦ (E j).symm y) (E j).target ∧
            ContDiffOn ℝ 2 (fun x ↦ E j x) O ∧
            ContDiffOn ℝ 2 (fun y ↦ (E j).symm y) (E j).target := by
  obtain ⟨ε, hε, O, hO, hIO, hOpos, htube⟩ :=
    sourcePath_tube d N n b m hm lower upper hlower hinterval hwords
  refine ⟨ε, hε, O, hO, hIO, hOpos, fun j hj ↦ (htube j hj).1, ?_⟩
  intro η hη
  have hchart (j : Fin (2 * N + 3)) := by
    let s := (steps d N).take j.val
    let f : PositiveWord := ExactPowerFlows.conjugateSequence m d.source d.sourceInv s η
    let g : PositiveWord := ExactPowerFlows.conjugateSequence m d.source d.sourceInv
      (ExactPowerFlows.reverseIncrements s) η
    have hj : j.val ≤ 2 * N + 2 := by omega
    have hf : f.LegalOn O := by
      intro x hx
      exact (sourcePath_legalOn_singleton_iff d m η s x).mpr
        ⟨hOpos hx, ((htube j.val hj).2 η hη x hx).1⟩ x rfl
    have hg : g.LegalOn (f.eval '' O) := by
      rintro y ⟨x, hx, rfl⟩
      have hp : 0 < f.eval x := by
        simpa only [PositiveWord.prefixEval, List.take_length] using
          hf x hx f.length le_rfl
      have hs := ((htube j.val hj).2 η hη x hx).2.1
      rw [← sourcePath_eval] at hs
      exact (sourcePath_legalOn_singleton_iff d m η _ (f.eval x)).mpr
        ⟨hp, hs⟩ _ rfl
    have hi : ∀ x ∈ O, g.eval (f.eval x) = x := by
      intro x hx
      simpa only [f, g, sourcePath_eval] using ((htube j.val hj).2 η hη x hx).2.2
    exact PositiveWord.inverse_chart_on f g O hO hf hg hi
  choose E hE using hchart
  refine ⟨E, ?_⟩
  intro j
  obtain ⟨hsource, htarget, he, hei, _, hpos, ha, hai⟩ := hE j
  refine ⟨hsource, ?_, hpos, ?_, ?_, ?_, hai, ?_, hai.contDiffOn_of_completeSpace⟩
  · simpa only [sourcePath_eval] using htarget
  · intro x
    simpa only [sourcePath_eval] using he x
  · intro y
    simpa only [sourcePath_eval] using hei y
  · simpa only [hsource] using ha
  · simpa only [hsource] using ha.contDiffOn_of_completeSpace (n := 2)

/-- Every finite source path is the identity at zero parameter on the original interval.
Source: §3.3, lines 330–346. Each source word, zero-time two-atom flow, and supplied
inverse cancel. Induction over traversal order keeps every intermediate point equal
 to its initial point, so the given interval inverse identities suffice. -/
theorem runSteps_zero (d : Data) (n b m : ℕ) (lower upper : ℝ)
    (hwords : InputWords d (Icc lower upper) n b)
    (s : List (Fin 3 × ℝ)) (x : ℝ) (hx : x ∈ Icc lower upper) :
    runSteps d m 0 s x = x := by
  have hsource := hwords.2.2.2.2.2.2
  have hstep (a : Fin 3 × ℝ) : sourceMap d m 0 a x = x := by
    have hpos : 0 < (d.source a.1).eval x := by
      simpa only [PositiveWord.prefixEval, List.take_length] using
        (hsource a.1).2.2.1 x hx (d.source a.1).length le_rfl
    simp only [sourceMap, ExactPowerFlows.conjugateWord, PositiveWord.eval_append,
      ExactPowerFlows.word_zero m (-a.2) _ hpos]
    exact (hsource a.1).2.2.2.2.1 x hx
  induction s with
  | nil => rfl
  | cons a s ih =>
    change runSteps d m 0 s (sourceMap d m 0 a x) = x
    rw [hstep a]
    exact ih

/-- The entire coordinate image used for freezing is compact and lies above one.
Source: §3.2, lines 320–325; §3.3, lines 350–355. The analytic coordinate chart
contains the closed interval, so its continuous restriction has compact image.
Every image point belongs to the chart target, which is above one. -/
theorem coordinate_image_compact (d : Data) (n b m : ℕ) (L lower upper : ℝ)
    (hL : 0 < L) (hlower : 0 < lower) (hinterval : lower < upper)
    (hwords : InputWords d (Icc lower upper) n b) :
    IsCompact (coordinate d m L '' Icc lower upper) ∧
      coordinate d m L '' Icc lower upper ⊆ Ioi 1 := by
  obtain ⟨e, hI, _, hpos, he, _⟩ :=
    coordinate_chart d n b m L lower upper hL hlower hinterval hwords
  have heq : (fun x ↦ e x) = coordinate d m L := funext he
  constructor
  · rw [← heq]
    exact isCompact_Icc.image_of_continuousOn (e.continuousOn.mono hI)
  · rintro z ⟨x, hx, rfl⟩
    rw [← he x]
    exact hpos (e.map_source (hI hx))

/-- The common source tube can be chosen so every prefix image stays in a prescribed
open chart domain containing the original interval. Source: §3.3, lines 350–355.
Proof: each prefix is jointly analytic on the existing tube and equals the identity
on the compact zero slice. Apply compact_finite_map_tube to all Q+1 prefixes and
intersect the resulting parameter interval with the existing one. -/
theorem sourcePath_tube_in (d : Data) (N n b m : ℕ) (hm : 1 ≤ m)
    (lower upper : ℝ) (hlower : 0 < lower) (hinterval : lower < upper)
    (hwords : InputWords d (Icc lower upper) n b)
    (V : Set ℝ) (hV : IsOpen V) (hIV : Icc lower upper ⊆ V) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ O : Set ℝ, IsOpen O ∧ Icc lower upper ⊆ O ∧
      O ⊆ Ioi 0 ∧ O ⊆ V ∧ ∀ η : ℝ, |η| < ε → ∀ j ≤ 2 * N + 2,
        ∀ x ∈ O, runSteps d m η ((steps d N).take j) x ∈ V ∧
          LegalSteps d m η ((steps d N).take j) x ∧
          LegalSteps d m η (ExactPowerFlows.reverseIncrements ((steps d N).take j))
            (runSteps d m η ((steps d N).take j) x) ∧
          runSteps d m η (ExactPowerFlows.reverseIncrements ((steps d N).take j))
            (runSteps d m η ((steps d N).take j) x) = x := by
  obtain ⟨δ, hδ, A, hA, hIA, hApos, htube⟩ :=
    sourcePath_tube d N n b m hm lower upper hlower hinterval hwords
  let f : Fin (2 * N + 3) → ℝ × ℝ → ℝ :=
    fun j p ↦ runSteps d m p.1 ((steps d N).take j.val) p.2
  have hf (j : Fin (2 * N + 3)) (x : ℝ) (hx : x ∈ Icc lower upper) :
      ContinuousAt (f j) (0, x) := by
    have hj : j.val ≤ 2 * N + 2 := by omega
    exact ((htube j.val hj).1 (0, x) ⟨⟨neg_lt_zero.mpr hδ, hδ⟩, hIA hx⟩).continuousAt
  have hz (j : Fin (2 * N + 3)) (x : ℝ) (hx : x ∈ Icc lower upper) :
      f j (0, x) ∈ V := by
    change runSteps d m 0 _ x ∈ V
    rw [runSteps_zero d n b m lower upper hwords _ x hx]
    exact hIV hx
  obtain ⟨ε, hε, O, hO, hIO, hOA, hmaps⟩ :=
    compact_finite_map_tube (Icc lower upper) (A ∩ V) V isCompact_Icc
      (hA.inter hV) (fun x hx ↦ ⟨hIA hx, hIV hx⟩) hV f hf hz
  refine ⟨min δ ε, lt_min hδ hε, O, hO, hIO,
    fun x hx ↦ hApos (hOA hx).1, fun x hx ↦ (hOA hx).2, ?_⟩
  intro η hη j hj x hx
  refine ⟨hmaps η (lt_of_lt_of_le hη (min_le_right _ _)) x hx ⟨j, by omega⟩, ?_⟩
  exact (htube j hj).2 η (lt_of_lt_of_le hη (min_le_left _ _)) x (hOA hx).1

/-- A block word evaluates to its explicit coordinate-conjugated raw path.
Source §3.3, lines 369–371. All maps here are total formulas; domain and inverse
identities are separate obligations of `folding_realization`. -/
theorem blockWord_eval (d : Data) (m : ℕ) (L : ℝ) (hL : 0 < L)
    (η : ℝ) (s : List (Fin 3 × ℝ)) (z : ℝ) :
    (FoldingWordAccounting.transition (coordinateWord d m L hL)
      (inverseCoordinateWord d m L hL) (sourceWord d m η) s).eval z =
        coordinate d m L (runSteps d m η s (coordinateInv d m L z)) := by
  rw [FoldingWordAccounting.transition_eval, coordinateWord_eval, inverseCoordinateWord_eval]
  rfl

/-- All coordinate-conjugated source prefixes have analytic inverse charts on one
common neighborhood, uniformly for small source parameter. Source: §3.3, lines
344–355. Shrink the source tube inside the coordinate chart and require every
prefix image to remain in that chart. Concatenating the actual inverse-coordinate,
source-path and coordinate words proves legality; reverse paths cancel on their
moving images. The prescribed-source inverse-chart constructor then supplies the
charts. The empty prefix is the identity on this neighborhood, including its inverse. -/
theorem conjugatedSourcePath_charts (d : Data) (N n b m : ℕ) (hm : 1 ≤ m)
    (L lower upper : ℝ) (hL : 0 < L) (hlower : 0 < lower) (hinterval : lower < upper)
    (hwords : InputWords d (Icc lower upper) n b) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ U : Set ℝ, IsOpen U ∧
      coordinate d m L '' Icc lower upper ⊆ U ∧ U ⊆ Ioi 1 ∧
      ∀ η : ℝ, |η| < ε →
        (∀ j ≤ 2 * N + 2, ∀ z ∈ U,
          LegalSteps d m η ((steps d N).take j) (coordinateInv d m L z) ∧
          LegalSteps d m η (ExactPowerFlows.reverseIncrements ((steps d N).take j))
            (runSteps d m η ((steps d N).take j) (coordinateInv d m L z))) ∧
        ∃ E : Fin (2 * N + 3) → OpenPartialHomeomorph ℝ ℝ,
          ∀ j, (E j).source = U ∧ (E j).target ⊆ Ioi 1 ∧
            AnalyticOnNhd ℝ (fun z ↦ E j z) U ∧
            AnalyticOnNhd ℝ (fun z ↦ (E j).symm z) (E j).target ∧
            ContDiffOn ℝ 2 (fun z ↦ E j z) U ∧
            ContDiffOn ℝ 2 (fun z ↦ (E j).symm z) (E j).target ∧
            EqOn (fun z ↦ E j z) (state d N m L η j.val) U ∧
            EqOn (fun z ↦ (E j).symm z) (stateInv d N m L η j.val) (E j).target := by
  obtain ⟨e, hIe, hepos, hetarget, he, hei, hX, hY, _⟩ :=
    coordinate_chart d n b m L lower upper hL hlower hinterval hwords
  obtain ⟨ε, hε, O, hO, hIO, hOpos, hOe, htube⟩ :=
    sourcePath_tube_in d N n b m hm lower upper hlower hinterval hwords
      e.source e.open_source hIe
  let U : Set ℝ := e '' O
  have hU : IsOpen U := e.isOpen_image_of_subset_source hO hOe
  have hUe : U ⊆ e.target := by
    rintro z ⟨x, hx, rfl⟩
    exact e.map_source (hOe hx)
  have hIU : coordinate d m L '' Icc lower upper ⊆ U := by
    rintro z ⟨x, hx, rfl⟩
    exact ⟨x, hIO hx, he x⟩
  have hback : ∀ z ∈ U, e.symm z ∈ O := by
    rintro z ⟨x, hx, rfl⟩
    simpa only [e.left_inv (hOe hx)] using hx
  refine ⟨ε, hε, U, hU, hIU, fun z hz ↦ hetarget (hUe hz), ?_⟩
  intro η hη
  have hsteps : ∀ j ≤ 2 * N + 2, ∀ z ∈ U,
      LegalSteps d m η ((steps d N).take j) (coordinateInv d m L z) ∧
      LegalSteps d m η (ExactPowerFlows.reverseIncrements ((steps d N).take j))
        (runSteps d m η ((steps d N).take j) (coordinateInv d m L z)) := by
    intro j hj z hz
    rw [← hei z]
    exact ⟨(htube η hη j hj _ (hback z hz)).2.1,
      (htube η hη j hj _ (hback z hz)).2.2.1⟩
  refine ⟨hsteps, ?_⟩
  let T (s : List (Fin 3 × ℝ)) := FoldingWordAccounting.transition
    (coordinateWord d m L hL) (inverseCoordinateWord d m L hL) (sourceWord d m η) s
  have hT (s : List (Fin 3 × ℝ)) (z : ℝ) :
      (T s).eval z = e (runSteps d m η s (e.symm z)) := by
    rw [blockWord_eval, hei, he]
  have hlegal (s : List (Fin 3 × ℝ)) (B : Set ℝ) (hBe : B ⊆ e.source)
      (hs : ∀ x ∈ B, LegalSteps d m η s x)
      (himage : ∀ x ∈ B, runSteps d m η s x ∈ e.source) :
      (T s).LegalOn (e '' B) := by
    have hyB : (inverseCoordinateWord d m L hL).eval '' (e '' B) ⊆ B := by
      rintro y ⟨z, ⟨x, hx, rfl⟩, rfl⟩
      rw [inverseCoordinateWord_eval, ← hei, e.left_inv (hBe hx)]
      exact hx
    have hpath : PositiveWord.LegalOn (s.flatMap (sourceWord d m η)) B := by
      intro x hx
      exact (sourcePath_legalOn_singleton_iff d m η s x).mpr
        ⟨hepos (hBe hx), hs x hx⟩ x rfl
    apply PositiveWord.LegalOn.append
    · exact (hY.mono (by
        rintro z ⟨x, hx, rfl⟩
        exact e.map_source (hBe hx))).append (hpath.mono hyB)
    · apply hX.mono
      rintro y ⟨z, hz, rfl⟩
      rw [PositiveWord.eval_append]
      change (ExactPowerFlows.conjugateSequence m d.source d.sourceInv s η).eval _ ∈ e.source
      rw [sourcePath_eval]
      exact himage _ (hyB ⟨z, hz, rfl⟩)
  have hchart (j : Fin (2 * N + 3)) :
      ∃ a : OpenPartialHomeomorph ℝ ℝ,
        a.source = U ∧ a.target ⊆ Ioi 1 ∧
        AnalyticOnNhd ℝ (fun z ↦ a z) U ∧
        AnalyticOnNhd ℝ (fun z ↦ a.symm z) a.target ∧
        ContDiffOn ℝ 2 (fun z ↦ a z) U ∧
        ContDiffOn ℝ 2 (fun z ↦ a.symm z) a.target ∧
        EqOn (fun z ↦ a z) (state d N m L η j.val) U ∧
        EqOn (fun z ↦ a.symm z) (stateInv d N m L η j.val) a.target := by
    let s := (steps d N).take j.val
    let t := ExactPowerFlows.reverseIncrements s
    have hj : j.val ≤ 2 * N + 2 := by omega
    have hf := hlegal s O hOe (fun x hx ↦ (htube η hη j.val hj x hx).2.1)
      (fun x hx ↦ (htube η hη j.val hj x hx).1)
    have himage : (T s).eval '' U = e '' (runSteps d m η s '' O) := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [hT]
        exact ⟨_, ⟨_, hback y hy, rfl⟩, rfl⟩
      · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
        refine ⟨e x, ⟨x, hx, rfl⟩, ?_⟩
        rw [hT, e.left_inv (hOe hx)]
    have hg : (T t).LegalOn ((T s).eval '' U) := by
      rw [himage]
      apply hlegal t (runSteps d m η s '' O)
      · rintro y ⟨x, hx, rfl⟩
        exact (htube η hη j.val hj x hx).1
      · rintro y ⟨x, hx, rfl⟩
        exact (htube η hη j.val hj x hx).2.2.1
      · rintro y ⟨x, hx, rfl⟩
        rw [(htube η hη j.val hj x hx).2.2.2]
        exact hOe hx
    have hcancel : ∀ z ∈ U, (T t).eval ((T s).eval z) = z := by
      intro z hz
      rw [hT, hT, e.left_inv (htube η hη j.val hj _ (hback z hz)).1,
        (htube η hη j.val hj _ (hback z hz)).2.2.2, e.right_inv (hUe hz)]
    obtain ⟨a, haU, hatarget, ha, hai, _, _, hana, hanai⟩ :=
      PositiveWord.inverse_chart_on (T s) (T t) U hU hf hg hcancel
    have htargete : a.target ⊆ e.target := by
      rw [hatarget, himage]
      rintro z ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      exact e.map_source (htube η hη j.val hj x hx).1
    have hanaU : AnalyticOnNhd ℝ (fun z ↦ a z) U := by
      simpa only [haU] using hana
    refine ⟨a, haU, fun z hz ↦ hetarget (htargete hz), hanaU, hanai,
      hanaU.contDiffOn_of_completeSpace, hanai.contDiffOn_of_completeSpace, ?_, ?_⟩
    · intro z hz
      change a z = _
      rw [ha, hT]
      by_cases hj0 : j.val = 0
      · simp only [s, hj0, List.take_zero, runSteps, List.foldl_nil, state]
        exact e.right_inv (hUe hz)
      · simp only [state, ite_eq_right hj0, he, hei, s]
    · intro z hz
      change a.symm z = _
      rw [hai, hT]
      by_cases hj0 : j.val = 0
      · simp only [t, s, hj0, List.take_zero, ExactPowerFlows.reverseIncrements,
          List.reverse_nil, List.map_nil, runSteps, List.foldl_nil, stateInv]
        exact e.right_inv (htargete hz)
      · simp only [stateInv, ite_eq_right hj0, he, hei, t, s]
  choose E hE using hchart
  exact ⟨E, hE⟩

/-- The short base word is the displayed two surviving conjugated flows.
Source §3.3, lines 373–376. No claim that it equals the full terminal path is needed
for this identity; that cancellation is the remaining analytic realization step. -/
theorem shortBaseWord_eval (d : Data) (N m h : ℕ) (L : ℝ) (hL : 0 < L) (z : ℝ) :
    (shortBaseWord d N m h L hL).eval z = foldedBase d m L (h : ℝ)⁻¹ N z := by
  rw [shortBaseWord, blockWord_eval]
  rfl

/-- The short reverse word applies the negative last flow before the negative middle flow.
Source §3.3, line 378. This checks the order without asserting a global inverse. -/
theorem shortInverseBaseWord_eval (d : Data) (N m h : ℕ)
    (L : ℝ) (hL : 0 < L) (z : ℝ) :
    (shortInverseBaseWord d N m h L hL).eval z =
      foldedBaseInv d m L (h : ℝ)⁻¹ N z := by
  rw [shortInverseBaseWord, blockWord_eval]
  rfl

/-- Flattening the transition blocks recovers all source steps, including the first
return and excluding a third-block return. Source §3.3, lines 336–341. -/
theorem blocks_flatten (d : Data) (N : ℕ) : (blocks d N).flatten = steps d N := by
  simp [blocks, steps, List.flatten_append, ← List.flatMap_def, ← List.map_eq_flatMap]

/-- The first i transition blocks end precisely at registration i.
Source §3.3, lines 336–341 and 369. Proof: before the gap all blocks have one step;
after the gap the double block contributes the one unregistered return. -/
theorem blocks_take_flatten (d : Data) (N i : ℕ) (hi : i ≤ 2 * N + 1) :
    ((blocks d N).take i).flatten = (steps d N).take (registration N i) := by
  by_cases h : i ≤ N
  · simp [blocks, steps, registration, h, List.take_append, ← List.map_take,
      List.take_range, Nat.sub_eq_zero_of_le h, ← List.flatMap_def, ← List.map_eq_flatMap]
  · obtain ⟨k, rfl⟩ : ∃ k, i = N + 1 + k := ⟨i - (N + 1), by omega⟩
    have hk : k ≤ N := by omega
    have hgap : ¬N + 1 + k ≤ N := by omega
    have hfirst : min (N + 1 + k) N = N := by omega
    have hfirst' : min (N + 1 + k + 1) N = N := by omega
    have hsub : N + 1 + k - N = k + 1 := by omega
    have hsub' : N + 1 + k + 1 - N = k + 2 := by omega
    simp [blocks, steps, registration, hgap, List.take_append, ← List.map_take,
      List.take_range, Nat.min_eq_left hk, hfirst, hfirst', hsub, hsub',
      ← List.flatMap_def, ← List.map_eq_flatMap, List.append_assoc]

/-- The next registered prefix is the previous one followed by its actual block.
Source §3.3, lines 336–341 and 369. The middle block contains both the unregistered
return and the middle step; this follows by flattening consecutive block prefixes. -/
theorem blocks_prefix_succ (d : Data) (N i : ℕ) (hi : i < 2 * N + 1) :
    (steps d N).take (registration N (i + 1)) =
      (steps d N).take (registration N i) ++ ((blocks d N)[i]?.getD []) := by
  have hlen : (blocks d N).length = 2 * N + 1 := by simp [blocks]; omega
  have hib : i < (blocks d N).length := by omega
  rw [← blocks_take_flatten d N (i + 1) (by omega),
    ← blocks_take_flatten d N i (by omega), List.take_succ_eq_append_getElem hib]
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.getElem?_eq_getElem hib, Option.getD_some]

/-- Every actual registered source block and its reverse are legal and mutually inverse
on the moving prefix images, uniformly for small eta. Source §3.3, lines 336–355 and
369–378. The prescribed open set V contains all prefix endpoints.
Proof: obtain the source-prefix tube inside V. A pair of consecutive registered prefixes
splits as A followed by B; the reversed next prefix splits as reverse B followed by
reverse A. Apply the legal inverse-tail cancellation theorem to these four actual words.
Its output is legality and cancellation of the intervening block on A(O). This avoids
any claim that the prefix images lie in O. -/
theorem sourceBlock_tube_in (d : Data) (N n b m : ℕ) (hm : 1 ≤ m)
    (lower upper : ℝ) (hlower : 0 < lower) (hinterval : lower < upper)
    (hwords : InputWords d (Icc lower upper) n b)
    (V : Set ℝ) (hV : IsOpen V) (hIV : Icc lower upper ⊆ V) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ O : Set ℝ, IsOpen O ∧ Icc lower upper ⊆ O ∧
      O ⊆ Ioi 0 ∧ O ⊆ V ∧ ∀ η : ℝ, |η| < ε →
        (∀ j ≤ 2 * N + 2, ∀ x ∈ O,
          runSteps d m η ((steps d N).take j) x ∈ V) ∧
        ∀ i < 2 * N + 1,
          let a := (steps d N).take (registration N i)
          let s := (blocks d N)[i]?.getD []
          let a' := (steps d N).take (registration N (i + 1))
          ∀ x ∈ O,
            LegalSteps d m η s (runSteps d m η a x) ∧
            LegalSteps d m η (ExactPowerFlows.reverseIncrements s)
              (runSteps d m η a' x) ∧
            runSteps d m η s (runSteps d m η a x) = runSteps d m η a' x ∧
            runSteps d m η (ExactPowerFlows.reverseIncrements s)
              (runSteps d m η a' x) = runSteps d m η a x := by
  obtain ⟨ε, hε, O, hO, hIO, hOpos, hOV, htube⟩ :=
    sourcePath_tube_in d N n b m hm lower upper hlower hinterval hwords V hV hIV
  refine ⟨ε, hε, O, hO, hIO, hOpos, hOV, ?_⟩
  intro η hη
  refine ⟨fun j hj x hx ↦ (htube η hη j hj x hx).1, ?_⟩
  intro i hi
  dsimp only
  let a := (steps d N).take (registration N i)
  let s := (blocks d N)[i]?.getD []
  let a' := (steps d N).take (registration N (i + 1))
  let w := fun c ↦ ExactPowerFlows.conjugateSequence m d.source d.sourceInv c η
  have hsplit : a' = a ++ s := blocks_prefix_succ d N i hi
  have hw : w a' = w a ++ w s := by
    simp only [w, hsplit, ExactPowerFlows.conjugateSequence, List.flatMap_append]
  have hrev : w (ExactPowerFlows.reverseIncrements a') =
      w (ExactPowerFlows.reverseIncrements s) ++ w (ExactPowerFlows.reverseIncrements a) := by
    simp only [w, hsplit, ExactPowerFlows.reverseIncrements, List.reverse_append,
      List.map_append, ExactPowerFlows.conjugateSequence, List.flatMap_append]
  have hj (k : ℕ) (hk : k ≤ 2 * N + 1) : registration N k ≤ 2 * N + 2 := by
    unfold registration
    split_ifs <;> omega
  have hprefix (k : ℕ) (hk : k ≤ 2 * N + 1) :
      (w ((steps d N).take (registration N k))).LegalOn O ∧
      (w (ExactPowerFlows.reverseIncrements ((steps d N).take (registration N k)))).LegalOn
        ((w ((steps d N).take (registration N k))).eval '' O) ∧
      ∀ x ∈ O,
        (w (ExactPowerFlows.reverseIncrements ((steps d N).take (registration N k)))).eval
          ((w ((steps d N).take (registration N k))).eval x) = x := by
    have hp := htube η hη (registration N k) (hj k hk)
    have hf : (w ((steps d N).take (registration N k))).LegalOn O := by
      intro x hx
      exact (sourcePath_legalOn_singleton_iff d m η _ x).mpr
        ⟨hOpos hx, (hp x hx).2.1⟩ x rfl
    refine ⟨hf, ?_, ?_⟩
    · rintro y ⟨x, hx, rfl⟩
      have hpos : 0 < (w ((steps d N).take (registration N k))).eval x := by
        simpa only [PositiveWord.prefixEval, List.take_length] using
          hf x hx _ le_rfl
      have hl := (hp x hx).2.2.1
      rw [← sourcePath_eval] at hl
      exact (sourcePath_legalOn_singleton_iff d m η _ _).mpr ⟨hpos, hl⟩ _ rfl
    · intro x hx
      simpa only [w, sourcePath_eval] using (hp x hx).2.2.2
  obtain ⟨ha, hga, hia⟩ := hprefix i (by omega)
  obtain ⟨hab, hrg, hiab⟩ := hprefix (i + 1) (by omega)
  change (w a').LegalOn O at hab
  change (w (ExactPowerFlows.reverseIncrements a')).LegalOn ((w a').eval '' O) at hrg
  change ∀ x ∈ O, (w (ExactPowerFlows.reverseIncrements a')).eval ((w a').eval x) = x at hiab
  rw [hw] at hab
  rw [hw, hrev] at hrg hiab
  obtain ⟨hb, hr, hinv⟩ := PositiveWord.inverse_tail (w a) (w s)
    (w (ExactPowerFlows.reverseIncrements a)) (w (ExactPowerFlows.reverseIncrements s))
    O hab hga hrg hia hiab
  intro x hx
  have hy : (w a).eval x ∈ (w a).eval '' O := ⟨x, hx, rfl⟩
  have heval : (w s).eval ((w a).eval x) = (w a').eval x := by
    rw [hw, PositiveWord.eval_append]
  have hbl := (sourcePath_legalOn_singleton_iff d m η s _).mp
    (hb.mono (singleton_subset_iff.mpr hy))
  have hrl := (sourcePath_legalOn_singleton_iff d m η (ExactPowerFlows.reverseIncrements s) _).mp
    (hr.mono (singleton_subset_iff.mpr ⟨_, hy, rfl⟩))
  rw [heval] at hrl
  have hc := hinv _ hy
  rw [heval] at hc
  have hout := And.intro hbl.2 (And.intro hrl.2 (And.intro heval hc))
  simpa only [w, sourcePath_eval, a, s, a'] using hout

/-- The explicit forward and backward transitions are legal and cancel on the actual
registered-state images, on a common coordinate neighborhood for small eta.
Source §3.3, lines 350–355 and 369–378. Choose the source block tube inside the weight
coordinate chart. Conjugate each block and its reverse by the legal coordinate words.
Every prefix endpoint stays in the coordinate chart, so its inverse identities apply.
The zero prefix uses the coordinate inverse identity explicitly. No source invariance
or terminal three-block collapse is asserted. -/
theorem transitionWords_tube (d : Data) (N n b m : ℕ) (hm : 1 ≤ m)
    (L lower upper : ℝ) (hL : 0 < L) (hlower : 0 < lower) (hinterval : lower < upper)
    (hwords : InputWords d (Icc lower upper) n b) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ U : Set ℝ, IsOpen U ∧
      coordinate d m L '' Icc lower upper ⊆ U ∧ U ⊆ Ioi 1 ∧
      ∀ η : ℝ, |η| < ε → ∀ i < 2 * N + 1,
        let C := fun k ↦ state d N m L η (registration N k)
        let T := ((transitionWords d N m L hL η)[i]?.getD [])
        let G := ((inverseTransitionWords d N m L hL η)[i]?.getD [])
        T.LegalOn (C i '' U) ∧ G.LegalOn (C (i + 1) '' U) ∧
        ∀ z ∈ U, T.eval (C i z) = C (i + 1) z ∧ G.eval (C (i + 1) z) = C i z := by
  obtain ⟨e, hIe, hepos, hetarget, he, hei, hX, hY, _⟩ :=
    coordinate_chart d n b m L lower upper hL hlower hinterval hwords
  obtain ⟨ε, hε, O, hO, hIO, hOpos, hOe, htube⟩ :=
    sourceBlock_tube_in d N n b m hm lower upper hlower hinterval hwords
      e.source e.open_source hIe
  let U := e '' O
  have hU : IsOpen U := e.isOpen_image_of_subset_source hO hOe
  refine ⟨ε, hε, U, hU, ?_, ?_, ?_⟩
  · rintro z ⟨x, hx, rfl⟩
    exact ⟨x, hIO hx, he x⟩
  · rintro z ⟨x, hx, rfl⟩
    exact hetarget (e.map_source (hOe hx))
  intro η hη i hi
  dsimp only
  let a := (steps d N).take (registration N i)
  let s := (blocks d N)[i]?.getD []
  let a' := (steps d N).take (registration N (i + 1))
  let t := ExactPowerFlows.reverseIncrements s
  let T := fun c ↦ FoldingWordAccounting.transition (coordinateWord d m L hL)
    (inverseCoordinateWord d m L hL) (sourceWord d m η) c
  have hlen : (blocks d N).length = 2 * N + 1 := by simp [blocks]; omega
  have hib : i < (blocks d N).length := by omega
  have hTf : ((transitionWords d N m L hL η)[i]?.getD []) = T s := by
    simp [transitionWords, s, T, List.getElem?_eq_getElem hib]
  have hTg : ((inverseTransitionWords d N m L hL η)[i]?.getD []) = T t := by
    simp only [inverseTransitionWords, List.getElem?_map, List.getElem?_eq_getElem hib,
      Option.map_some, Option.getD_some, T, t, s, ExactPowerFlows.reverseIncrements,
      FoldingWordAccounting.transition, List.flatMap_map]
  have hj (k : ℕ) (hk : k ≤ 2 * N + 1) : registration N k ≤ 2 * N + 2 := by
    unfold registration
    split_ifs <;> omega
  have hmaps := (htube η hη).1
  have hblock := (htube η hη).2 i hi
  have hC (k : ℕ) (x : ℝ) (hx : x ∈ O) :
      state d N m L η (registration N k) (e x) =
        e (runSteps d m η ((steps d N).take (registration N k)) x) := by
    by_cases hk : registration N k = 0
    · simp [state, hk, runSteps]
    · simp only [state, hk, ite_false, ← he, ← hei, e.left_inv (hOe hx)]
  have himage (k : ℕ) :
      state d N m L η (registration N k) '' U =
        e '' (runSteps d m η ((steps d N).take (registration N k)) '' O) := by
    ext z
    constructor
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, (hC k x hx).symm⟩
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨e x, ⟨x, hx, rfl⟩, hC k x hx⟩
  have hTeval (c : List (Fin 3 × ℝ)) (z : ℝ) :
      (T c).eval z = e (runSteps d m η c (e.symm z)) := by
    dsimp only [T]
    rw [blockWord_eval, he, hei]
  have hlegal (c : List (Fin 3 × ℝ)) (B : Set ℝ) (hBe : B ⊆ e.source)
      (hs : ∀ x ∈ B, LegalSteps d m η c x)
      (hc : ∀ x ∈ B, runSteps d m η c x ∈ e.source) : (T c).LegalOn (e '' B) := by
    have hyB : (inverseCoordinateWord d m L hL).eval '' (e '' B) ⊆ B := by
      rintro y ⟨z, ⟨x, hx, rfl⟩, rfl⟩
      rw [inverseCoordinateWord_eval, ← hei, e.left_inv (hBe hx)]
      exact hx
    have hpath : PositiveWord.LegalOn (c.flatMap (sourceWord d m η)) B := by
      intro x hx
      exact (sourcePath_legalOn_singleton_iff d m η c x).mpr
        ⟨hepos (hBe hx), hs x hx⟩ x rfl
    apply PositiveWord.LegalOn.append
    · exact (hY.mono (by
        rintro z ⟨x, hx, rfl⟩
        exact e.map_source (hBe hx))).append (hpath.mono hyB)
    · apply hX.mono
      rintro y ⟨z, hz, rfl⟩
      rw [PositiveWord.eval_append]
      change (ExactPowerFlows.conjugateSequence m d.source d.sourceInv c η).eval _ ∈ e.source
      rw [sourcePath_eval]
      exact hc _ (hyB ⟨z, hz, rfl⟩)
  rw [hTf, hTg]
  refine ⟨?_, ?_, ?_⟩
  · rw [himage]
    apply hlegal s (runSteps d m η a '' O)
    · rintro y ⟨x, hx, rfl⟩
      exact hmaps _ (hj i (by omega)) x hx
    · rintro y ⟨x, hx, rfl⟩
      exact (hblock x hx).1
    · rintro y ⟨x, hx, rfl⟩
      rw [(hblock x hx).2.2.1]
      exact hmaps _ (hj (i + 1) (by omega)) x hx
  · rw [himage]
    apply hlegal t (runSteps d m η a' '' O)
    · rintro y ⟨x, hx, rfl⟩
      exact hmaps _ (hj (i + 1) (by omega)) x hx
    · rintro y ⟨x, hx, rfl⟩
      exact (hblock x hx).2.1
    · rintro y ⟨x, hx, rfl⟩
      rw [(hblock x hx).2.2.2]
      exact hmaps _ (hj i (by omega)) x hx
  · rintro z ⟨x, hx, rfl⟩
    rw [hC i x hx, hC (i + 1) x hx, hTeval, hTeval,
      e.left_inv (hmaps _ (hj i (by omega)) x hx),
      e.left_inv (hmaps _ (hj (i + 1) (by omega)) x hx)]
    exact ⟨congrArg e (hblock x hx).2.2.1, congrArg e (hblock x hx).2.2.2⟩

/-- Transition words represent the changes of any registered charts with these raw
state formulas, on their actual targets. Source §3.3, lines 369–378. Use the common
transition tube, identify each chart target with the raw state image, and apply the
two block equations at the chart inverse of a target point. The hypotheses only
identify charts; legality and both transition formulas are conclusions. -/
theorem transitionWords_tube_charts (d : Data) (N n b m : ℕ) (hm : 1 ≤ m)
    (L lower upper : ℝ) (hL : 0 < L) (hlower : 0 < lower) (hinterval : lower < upper)
    (hwords : InputWords d (Icc lower upper) n b) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ U : Set ℝ, IsOpen U ∧
      coordinate d m L '' Icc lower upper ⊆ U ∧ U ⊆ Ioi 1 ∧
      ∀ η : ℝ, |η| < ε → ∀ F : ℕ → OpenPartialHomeomorph ℝ ℝ,
        (∀ i ≤ 2 * N + 1, (F i).source ⊆ U ∧
          EqOn (fun z ↦ F i z) (state d N m L η (registration N i)) (F i).source) →
        (∀ i ≤ 2 * N + 1, (F i).source = (F 0).source) →
        ∀ i < 2 * N + 1,
          let T := ((transitionWords d N m L hL η)[i]?.getD [])
          let G := ((inverseTransitionWords d N m L hL η)[i]?.getD [])
          T.LegalOn (F i).target ∧ G.LegalOn (F (i + 1)).target ∧
          EqOn T.eval (fun y ↦ F (i + 1) ((F i).symm y)) (F i).target ∧
          EqOn G.eval (fun y ↦ F i ((F (i + 1)).symm y)) (F (i + 1)).target := by
  obtain ⟨ε, hε, U, hU, hJU, hUpos, htube⟩ :=
    transitionWords_tube d N n b m hm L lower upper hL hlower hinterval hwords
  refine ⟨ε, hε, U, hU, hJU, hUpos, ?_⟩
  intro η hη F hF hsource i hi
  dsimp only
  obtain ⟨hT, hG, hmaps⟩ := htube η hη i hi
  dsimp only at hT hG hmaps
  have htarget (j : ℕ) (hj : j ≤ 2 * N + 1) :
      (F j).target ⊆ state d N m L η (registration N j) '' U := by
    intro y hy
    have hx := (F j).map_target hy
    refine ⟨(F j).symm y, (hF j hj).1 hx, ?_⟩
    exact ((hF j hj).2 hx).symm.trans ((F j).right_inv hy)
  have hsrc (j k : ℕ) (hj : j ≤ 2 * N + 1) (hk : k ≤ 2 * N + 1) :
      (F j).source = (F k).source := (hsource j hj).trans (hsource k hk).symm
  refine ⟨hT.mono (htarget i (by omega)), hG.mono (htarget (i + 1) (by omega)), ?_, ?_⟩
  · intro y hy
    have hx := (F i).map_target hy
    have hx' : (F i).symm y ∈ (F (i + 1)).source := by rwa [← hsrc i (i + 1) (by omega) (by omega)]
    have hmap := (hmaps _ ((hF i (by omega)).1 hx)).1
    rw [← (hF i (by omega)).2 hx, ← (hF (i + 1) (by omega)).2 hx'] at hmap
    simpa only [(F i).right_inv hy] using hmap
  · intro y hy
    have hx := (F (i + 1)).map_target hy
    have hx' : (F (i + 1)).symm y ∈ (F i).source := by
      rwa [hsrc i (i + 1) (by omega) (by omega)]
    have hmap := (hmaps _ ((hF (i + 1) (by omega)).1 hx)).2
    rw [← (hF (i + 1) (by omega)).2 hx, ← (hF i (by omega)).2 hx'] at hmap
    simpa only [(F (i + 1)).right_inv hy] using hmap

/-- Once each concrete transition represents the change of registered state on its
actual target domain, the forward family is exactly the interleaved map.
Source §3.3, lines 359–371. The list has 2N+1 entries, and the finite-list evaluation
bridge applies at each legal prefix. This isolates map identification from the
remaining construction of the analytic state charts and their common legal tube. -/
theorem forwardFamily_eval_interleaved (d : Data) (N m h : ℕ) (L : ℝ) (hL : 0 < L)
    (F : ℕ → OpenPartialHomeomorph ℝ ℝ)
    (hT : ∀ i < 2 * N + 1,
      EqOn ((transitionWords d N m L hL (h : ℝ)⁻¹)[i]?.getD []).eval
        (fun x ↦ F (i + 1) ((F i).symm x)) (F i).target)
    (u z : ℝ) (hlegal : ChainVariation.LegalPrefix h d.outer F u z (2 * N + 1)) :
    ((forwardFamily d N m h L hL).word u).eval z =
      ChainVariation.interleavedPrefix h d.outer F u z (2 * N + 1) := by
  have hlen : (transitionWords d N m L hL (h : ℝ)⁻¹).length = 2 * N + 1 := by
    simp [transitionWords, blocks]
    omega
  rw [forwardFamily, indexedFamily_word]
  exact (FoldingWordAccounting.forward_eval_interleaved_list h
    (transitionWords d N m L hL (h : ℝ)⁻¹) d.outer F
      (by simpa only [hlen] using hT) u z (by simpa only [hlen] using hlegal)).trans
    (by rw [hlen])

/-- The concrete backward family undoes the registered interleaving on its legal domain.
Source §3.3, lines 359–378. Each supplied inverse block is identified on the next
state's target. The reverse-list evaluation theorem cancels the outer flows and
state changes in order, with `LegalPrefix` verifying each inverse-chart input. -/
theorem backwardFamily_eval_interleaved (d : Data) (N m h : ℕ) (L : ℝ) (hL : 0 < L)
    (F : ℕ → OpenPartialHomeomorph ℝ ℝ)
    (hT : ∀ i < 2 * N + 1,
      EqOn ((inverseTransitionWords d N m L hL (h : ℝ)⁻¹)[i]?.getD []).eval
        (fun x ↦ F i ((F (i + 1)).symm x)) (F (i + 1)).target)
    (u z : ℝ) (hlegal : ChainVariation.LegalPrefix h d.outer F u z (2 * N + 1)) :
    ((backwardFamily d N m h L hL).word u).eval
      (ChainVariation.interleavedPrefix h d.outer F u z (2 * N + 1)) = z := by
  have hlen : (inverseTransitionWords d N m L hL (h : ℝ)⁻¹).length = 2 * N + 1 := by
    simp [inverseTransitionWords, blocks]
    omega
  rw [backwardFamily, indexedFamily_word]
  simpa only [hlen] using
    FoldingWordAccounting.backward_eval_interleaved_list h
      (inverseTransitionWords d N m L hL (h : ℝ)⁻¹) d.outer F
      (by simpa only [hlen] using hT) u z (by simpa only [hlen] using hlegal)

/-- Both inverse identities hold on W and the actual image H_u(W).
Source §1.1, lines 61–78 and §3.3, line 378. Represent each image point by its
preimage and apply `backwardFamily_eval_interleaved`; no image containment is needed. -/
theorem backwardFamily_eval_image (d : Data) (N m h : ℕ) (L : ℝ) (hL : 0 < L)
    (F : ℕ → OpenPartialHomeomorph ℝ ℝ)
    (hT : ∀ i < 2 * N + 1,
      EqOn ((inverseTransitionWords d N m L hL (h : ℝ)⁻¹)[i]?.getD []).eval
        (fun x ↦ F i ((F (i + 1)).symm x)) (F (i + 1)).target)
    (u : ℝ) (W : Set ℝ)
    (hlegal : ∀ z ∈ W, ChainVariation.LegalPrefix h d.outer F u z (2 * N + 1)) :
    let H := fun z ↦ ChainVariation.interleavedPrefix h d.outer F u z (2 * N + 1)
    let G := ((backwardFamily d N m h L hL).word u).eval
    EqOn (fun z ↦ G (H z)) id W ∧ EqOn (fun y ↦ H (G y)) id (H '' W) := by
  dsimp only
  have hinv (z : ℝ) (hz : z ∈ W) :=
    backwardFamily_eval_interleaved d N m h L hL F hT u z (hlegal z hz)
  refine ⟨hinv, ?_⟩
  rintro y ⟨z, hz, rfl⟩
  dsimp only
  rw [hinv z hz]
  rfl

/-- Actual representation accounting for the fixed compiler words.
Source §3.3, lines 369–378. Node C09_FoldingBudget (accounting portion).
Proof: the singleton blocks and the middle double block give 2N+1 transitions and
2N+2 source steps. The inverse path has the same counts. Each source word has at
most 2n+2 atoms; each coordinate pair has at most 2b+4. Apply the finite-list
accounting theorem and expand the polynomial. Inverse exponent products follow
from the inverse identity on the nonempty interval interior. Coordinate products
cancel, each source product is one, and all outer atoms have reciprocal exponents.
The short base words have just two source steps. Coefficient analyticity follows
from constant source words and affine outer translations; indexing preserves it. -/
theorem representation_accounting (d : Data) (N n b m h : ℕ)
    (L lower upper : ℝ) (hL : 0 < L) (hlower : 0 < lower) (hinterval : lower < upper)
    (hwords : InputWords d (Icc lower upper) n b) :
    let fw := forwardFamily d N m h L hL
    let bw := backwardFamily d N m h L hL
    let K := shortBaseWord d N m h L hL
    let Ki := shortInverseBaseWord d N m h L hL
    fw.size ≤ (4 * N + 4) * n + (4 * N + 2) * b + 16 * N + 12 ∧
    bw.size ≤ (4 * N + 4) * n + (4 * N + 2) * b + 16 * N + 12 ∧
    fw.AnalyticOn univ ∧ bw.AnalyticOn univ ∧
    K.length ≤ 4 * n + 2 * b + 8 ∧ Ki.length ≤ 4 * n + 2 * b + 8 ∧
    K.exponentProduct = 1 ∧ Ki.exponentProduct = 1 ∧
    ∀ u, (fw.word u).exponentProduct = 1 ∧ (bw.word u).exponentProduct = 1 := by
  have inverse_product (W G : PositiveWord)
      (hw : W.LegalOn (Icc lower upper)) (hg : G.LegalOn (W.eval '' Icc lower upper))
      (hi : ∀ x ∈ Icc lower upper, G.eval (W.eval x) = x) :
      G.exponentProduct * W.exponentProduct = 1 := by
    exact (PositiveWord.inverse_exponent_product W G (Ioo lower upper)
      (nonempty_Ioo.mpr hinterval) isOpen_Ioo ordConnected_Ioo
      (fun x hx ↦ hlower.trans hx.1) (hw.mono Ioo_subset_Icc_self)
      (hg.mono (image_mono Ioo_subset_Icc_self))
      (fun x hx ↦ hi x (Ioo_subset_Icc_self hx))).1
  rcases hwords with ⟨hb, hbi, hbLegal, hbiLegal, hbInv, hbProd, hs⟩
  have hbase := inverse_product d.base d.baseInv hbLegal hbiLegal hbInv
  have hsource (r : Fin 3) := inverse_product (d.source r) (d.sourceInv r)
    (hs r).2.2.1 (hs r).2.2.2.1 (hs r).2.2.2.2.1
  let X := coordinateWord d m L hL
  let Y := inverseCoordinateWord d m L hL
  let f := sourceWord d m (h : ℝ)⁻¹
  let g := fun s : Fin 3 × ℝ ↦ f (s.1, -s.2)
  have hXY : X.length + Y.length ≤ 2 * b + 4 := by
    simp only [X, Y, coordinateWord, inverseCoordinateWord, List.length_append,
      WeightCoordinate.forwardWord, WeightCoordinate.inverseWord, List.length_cons,
      List.length_nil]
    omega
  have hf (s : Fin 3 × ℝ) : (f s).length ≤ 2 * n + 2 := by
    have h1 := (hs s.1).1
    have h2 := (hs s.1).2.1
    simp only [f, sourceWord, ExactPowerFlows.conjugateWord, List.length_append,
      ExactPowerFlows.word, List.length_cons, List.length_nil]
    omega
  have hp : Y.exponentProduct * X.exponentProduct = 1 := by
    have hq : ((m : ℝ) + 1) * L ≠ 0 := ne_of_gt (by positivity)
    have hc : (WeightCoordinate.forwardWord m L hL).exponentProduct =
        ((m : ℝ) + 1) * L ∧ (WeightCoordinate.inverseWord m L hL).exponentProduct =
          (((m : ℝ) + 1) * L)⁻¹ := by
      simp [WeightCoordinate.forwardWord, WeightCoordinate.inverseWord,
        PositiveWord.exponentProduct, mul_comm]
    dsimp only [X, Y, coordinateWord, inverseCoordinateWord]
    simp only [PositiveWord.exponentProduct_append, hc.1, hc.2]
    calc
      _ = (((m : ℝ) + 1) * L)⁻¹ *
          (d.baseInv.exponentProduct * d.base.exponentProduct) * (((m : ℝ) + 1) * L) := by ring
      _ = 1 := by rw [hbase, mul_one, inv_mul_cancel₀ hq]
  have hfp (s : Fin 3 × ℝ) : (f s).exponentProduct = 1 := by
    have hflow : (ExactPowerFlows.word m (-s.2) (h : ℝ)⁻¹).exponentProduct = 1 := by
      have hp' : (m : ℝ) + 1 ≠ 0 := ne_of_gt (by positivity)
      simp [ExactPowerFlows.word, PositiveWord.exponentProduct, hp']
    simpa [f, sourceWord, ExactPowerFlows.conjugateWord,
      PositiveWord.exponentProduct_append, hflow, mul_comm] using hsource s.1
  have hblocks : (blocks d N).length = 2 * N + 1 := by simp [blocks]; omega
  have hcount : FoldingWordAccounting.count (blocks d N) = 2 * N + 2 := by
    simp [blocks, FoldingWordAccounting.count, List.map_map, Function.comp_def]
    omega
  have hrev : FoldingWordAccounting.count ((blocks d N).map List.reverse) =
      FoldingWordAccounting.count (blocks d N) := by
    simp [FoldingWordAccounting.count, List.map_map, Function.comp_def]
  have af := FoldingWordAccounting.accounting X Y f (blocks d N) h d.outer
    (2 * n + 2) (2 * b + 4) hXY hf hp hfp
  have ab := FoldingWordAccounting.accounting X Y g ((blocks d N).map List.reverse)
    h d.outer (2 * n + 2) (2 * b + 4) hXY (fun s ↦ hf (s.1, -s.2)) hp
      (fun s ↦ hfp (s.1, -s.2))
  have hbudget : (2 * N + 2) * (2 * n + 2) + (2 * N + 1) * (2 * b + 4) +
      2 * (2 * N + 1 + 1) = (4 * N + 4) * n + (4 * N + 2) * b + 16 * N + 12 := by ring
  have hbnd (s : List (Fin 3 × ℝ)) (hlen : s.length = 2) :
      (FoldingWordAccounting.transition X Y f s).length ≤ 4 * n + 2 * b + 8 := by
    have ht := FoldingWordAccounting.transition_length X Y f s
      (2 * n + 2) (2 * b + 4) hXY hf
    rw [hlen] at ht
    omega
  have indexed_analytic (w : PositiveWordFamily) (ha : w.AnalyticOn univ) :
      (indexedFamily w).AnalyticOn univ := by
    intro i
    exact ha (w.get i) (List.get_mem ..)
  refine ⟨?_, ?_, indexed_analytic _ af.2.2.1, indexed_analytic _ ab.2.2.2.1,
    hbnd _ rfl, hbnd _ rfl,
    FoldingWordAccounting.transition_product X Y f _ hp hfp,
    FoldingWordAccounting.transition_product X Y f _ hp hfp, ?_⟩
  · simpa only [forwardFamily, indexedFamily, transitionWords, X, Y, f, hblocks,
      hcount, hbudget] using af.1
  · simpa only [backwardFamily, indexedFamily, inverseTransitionWords, X, Y, g, f, hrev,
      List.length_map, hblocks, hcount, hbudget] using ab.2.1
  · intro u
    simpa only [forwardFamily, backwardFamily, indexedFamily_word, transitionWords,
      inverseTransitionWords, X, Y, g, f] using
      And.intro (af.2.2.2.2 u).1 (ab.2.2.2.2 u).2

/-- Freeze the source parameter at 1/h and register the conjugated charts at the
exact indices of the three-block path. Source: §3.3, lines 336–355. Choose h₀ so
1/h lies in the common chart tube for h≥h₀. Registration skips precisely the
unregistered first return; the zero chart is identity and all source and reverse
paths remain legal. No outer-parameter interleaving or terminal collapse is claimed. -/
theorem registered_charts (d : Data) (N n b m : ℕ) (hm : 1 ≤ m)
    (L lower upper : ℝ) (hL : 0 < L) (hlower : 0 < lower) (hinterval : lower < upper)
    (hwords : InputWords d (Icc lower upper) n b) :
    let J := coordinate d m L '' Icc lower upper
    let P := 2 * N + 1
    let Q := 2 * N + 2
    ∃ h₀ : ℕ, 1 ≤ h₀ ∧ ∀ h : ℕ, h₀ ≤ h →
      ∃ U : Set ℝ, IsOpen U ∧ J ⊆ U ∧ U ⊆ Ioi 1 ∧
      ∃ F : ℕ → OpenPartialHomeomorph ℝ ℝ,
        (∀ i ≤ P, (F i).source = U ∧ (F i).target ⊆ Ioi 0 ∧
          AnalyticOnNhd ℝ (fun z ↦ F i z) U ∧
          AnalyticOnNhd ℝ (fun z ↦ (F i).symm z) (F i).target ∧
          ContDiffOn ℝ 2 (fun z ↦ F i z) U ∧
          ContDiffOn ℝ 2 (fun z ↦ (F i).symm z) (F i).target ∧
          EqOn (fun z ↦ F i z)
            (state d N m L (h : ℝ)⁻¹ (registration N i)) U ∧
          EqOn (fun z ↦ (F i).symm z)
            (stateInv d N m L (h : ℝ)⁻¹ (registration N i)) (F i).target) ∧
        EqOn (fun z ↦ F 0 z) id U ∧
        (∀ j ≤ Q, ∀ z ∈ U,
          LegalSteps d m (h : ℝ)⁻¹ ((steps d N).take j) (coordinateInv d m L z) ∧
          LegalSteps d m (h : ℝ)⁻¹ (ExactPowerFlows.reverseIncrements ((steps d N).take j))
            (runSteps d m (h : ℝ)⁻¹ ((steps d N).take j) (coordinateInv d m L z))) := by
  dsimp only
  obtain ⟨ε, hε, U, hU, hJU, hUpos, hcharts⟩ :=
    conjugatedSourcePath_charts d N n b m hm L lower upper hL hlower hinterval hwords
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  refine ⟨k + 1, by omega, ?_⟩
  intro h hh
  have hhpos : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hη : |(h : ℝ)⁻¹| < ε := by
    rw [abs_of_pos (inv_pos.mpr hhpos)]
    calc
      (h : ℝ)⁻¹ ≤ ((k : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast hh)
      _ < ε := by simpa only [one_div] using hk
  obtain ⟨hsteps, E, hE⟩ := hcharts (h : ℝ)⁻¹ hη
  let index (i : ℕ) : Fin (2 * N + 3) :=
    ⟨min (registration N i) (2 * N + 2), by omega⟩
  let F (i : ℕ) := E (index i)
  have hindex (i : ℕ) (hi : i ≤ 2 * N + 1) : (index i).val = registration N i := by
    dsimp only [index]
    apply min_eq_left
    unfold registration
    split_ifs <;> omega
  have hF (i : ℕ) (hi : i ≤ 2 * N + 1) :
      (F i).source = U ∧ (F i).target ⊆ Ioi 0 ∧
        AnalyticOnNhd ℝ (fun z ↦ F i z) U ∧
        AnalyticOnNhd ℝ (fun z ↦ (F i).symm z) (F i).target ∧
        ContDiffOn ℝ 2 (fun z ↦ F i z) U ∧
        ContDiffOn ℝ 2 (fun z ↦ (F i).symm z) (F i).target ∧
        EqOn (fun z ↦ F i z) (state d N m L (h : ℝ)⁻¹ (registration N i)) U ∧
        EqOn (fun z ↦ (F i).symm z)
          (stateInv d N m L (h : ℝ)⁻¹ (registration N i)) (F i).target := by
    obtain ⟨hs, ht, ha, hai, hc, hci, hf, hfi⟩ := hE (index i)
    rw [hindex i hi] at hf hfi
    exact ⟨hs, fun z hz ↦ (show (0 : ℝ) < z from lt_trans zero_lt_one (ht hz)),
      ha, hai, hc, hci, hf, hfi⟩
  refine ⟨U, hU, hJU, hUpos, F, hF, ?_, hsteps⟩
  intro z hz
  simpa [registration, state] using (hF 0 (by omega)).2.2.2.2.2.2.1 hz

/-- The registered charts and their concrete transition words share one source tube.
Source: §3.3, lines 330–378. Intersect the registered chart source with the transition
tube, restrict each chart to that open intersection, and enlarge the integer threshold
so 1/h lies in both parameter tubes. Restriction preserves the total chart functions
and all inverse identities, while each new target is contained in the old target.
Thus the transition identities apply to these exact restricted charts. -/
theorem registered_transition_charts (d : Data) (N n b m : ℕ) (hm : 1 ≤ m)
    (L lower upper : ℝ) (hL : 0 < L) (hlower : 0 < lower) (hinterval : lower < upper)
    (hwords : InputWords d (Icc lower upper) n b) :
    let J := coordinate d m L '' Icc lower upper
    let P := 2 * N + 1
    let Q := 2 * N + 2
    ∃ h₀ : ℕ, 1 ≤ h₀ ∧ ∀ h : ℕ, h₀ ≤ h →
      ∃ U : Set ℝ, IsOpen U ∧ J ⊆ U ∧ U ⊆ Ioi 1 ∧
      ∃ F : ℕ → OpenPartialHomeomorph ℝ ℝ,
        (∀ i ≤ P, (F i).source = U ∧ (F i).target ⊆ Ioi 0 ∧
          AnalyticOnNhd ℝ (fun z ↦ F i z) U ∧
          AnalyticOnNhd ℝ (fun z ↦ (F i).symm z) (F i).target ∧
          ContDiffOn ℝ 2 (fun z ↦ F i z) U ∧
          ContDiffOn ℝ 2 (fun z ↦ (F i).symm z) (F i).target ∧
          EqOn (fun z ↦ F i z)
            (state d N m L (h : ℝ)⁻¹ (registration N i)) U ∧
          EqOn (fun z ↦ (F i).symm z)
            (stateInv d N m L (h : ℝ)⁻¹ (registration N i)) (F i).target) ∧
        EqOn (fun z ↦ F 0 z) id U ∧
        (∀ j ≤ Q, ∀ z ∈ U,
          LegalSteps d m (h : ℝ)⁻¹ ((steps d N).take j) (coordinateInv d m L z) ∧
          LegalSteps d m (h : ℝ)⁻¹ (ExactPowerFlows.reverseIncrements ((steps d N).take j))
            (runSteps d m (h : ℝ)⁻¹ ((steps d N).take j) (coordinateInv d m L z))) ∧
        (∀ i < P,
          let T := (transitionWords d N m L hL (h : ℝ)⁻¹)[i]?.getD []
          let G := (inverseTransitionWords d N m L hL (h : ℝ)⁻¹)[i]?.getD []
          T.LegalOn (F i).target ∧ G.LegalOn (F (i + 1)).target ∧
          EqOn T.eval (fun y ↦ F (i + 1) ((F i).symm y)) (F i).target ∧
          EqOn G.eval (fun y ↦ F i ((F (i + 1)).symm y)) (F (i + 1)).target) := by
  dsimp only
  obtain ⟨a, ha, hcharts⟩ := registered_charts d N n b m hm L lower upper
    hL hlower hinterval hwords
  obtain ⟨δ, hδ, V, hV, hJV, hVpos, htrans⟩ := transitionWords_tube_charts
    d N n b m hm L lower upper hL hlower hinterval hwords
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  refine ⟨max a (k + 1), le_trans ha (le_max_left _ _), ?_⟩
  intro h hh
  have hhpos : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hη : |(h : ℝ)⁻¹| < δ := by
    rw [abs_of_pos (inv_pos.mpr hhpos)]
    calc
      (h : ℝ)⁻¹ ≤ ((k : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast (show k + 1 ≤ h by omega))
      _ < δ := by simpa only [one_div] using hk
  obtain ⟨U, hU, hJU, hUpos, F, hF, hF0, hsteps⟩ := hcharts h (by omega)
  let G (i : ℕ) := (F i).restrOpen V hV
  have hGs (i : ℕ) (hi : i ≤ 2 * N + 1) : (G i).source = U ∩ V := by
    rw [OpenPartialHomeomorph.restrOpen_source, (hF i hi).1]
  have hGt (i : ℕ) : (G i).target ⊆ (F i).target := fun _ hy ↦ hy.1
  refine ⟨U ∩ V, hU.inter hV, fun z hz ↦ ⟨hJU hz, hJV hz⟩,
    fun z hz ↦ hUpos hz.1, G, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨_, ht, hf, hg, hcf, hcg, he, hei⟩ := hF i hi
    exact ⟨hGs i hi, (hGt i).trans ht, hf.mono inter_subset_left,
      hg.mono (hGt i), hcf.mono inter_subset_left, hcg.mono (hGt i),
      he.mono inter_subset_left, hei.mono (hGt i)⟩
  · exact hF0.mono inter_subset_left
  · intro j hj z hz
    exact hsteps j hj z hz.1
  · apply htrans (h : ℝ)⁻¹ hη G
    · intro i hi
      rw [hGs i hi]
      exact ⟨inter_subset_right, ((hF i hi).2.2.2.2.2.2.1).mono inter_subset_left⟩
    · intro i hi
      rw [hGs i hi, hGs 0 (by omega)]

/-- Realize the outer family once the registered transition charts are available.
Source: §3.3, lines 350–378. Apply the chain-variation compact tube and halve its
parameter radius so the closed output interval lies in an open legal rectangle.
The concrete forward and backward words are legal by prefix induction; their
map identities imply both inverse equations and openness of the moving image.
Joint analyticity follows from the actual legal analytic word evaluators, with
local equality on the larger open rectangle for the abstract interleaving. -/
theorem outer_family_tube (d : Data) (N m h : ℕ) (hh : 1 ≤ h)
    (L : ℝ) (hL : 0 < L) (F : ℕ → OpenPartialHomeomorph ℝ ℝ)
    (U J : Set ℝ) (hJ : IsCompact J) (hJU : J ⊆ U) (hU : U ⊆ Ioi 0)
    (hsource : ∀ i ≤ 2 * N + 1, (F i).source = U)
    (htarget : ∀ i ≤ 2 * N + 1, (F i).target ⊆ Ioi 0)
    (hforward : ∀ i ≤ 2 * N + 1, ContDiffOn ℝ 2 (fun z ↦ F i z) U)
    (hinverse : ∀ i ≤ 2 * N + 1,
      ContDiffOn ℝ 2 (fun z ↦ (F i).symm z) (F i).target)
    (hzero : EqOn (fun z ↦ F 0 z) id U)
    (hT : ∀ i < 2 * N + 1,
      let T := (transitionWords d N m L hL (h : ℝ)⁻¹)[i]?.getD []
      let G := (inverseTransitionWords d N m L hL (h : ℝ)⁻¹)[i]?.getD []
      T.LegalOn (F i).target ∧ G.LegalOn (F (i + 1)).target ∧
      EqOn T.eval (fun y ↦ F (i + 1) ((F i).symm y)) (F i).target ∧
      EqOn G.eval (fun y ↦ F i ((F (i + 1)).symm y)) (F (i + 1)).target) :
    let H := fun u z ↦ ChainVariation.interleavedPrefix h d.outer F u z (2 * N + 1)
    let forward := forwardFamily d N m h L hL
    let backward := backwardFamily d N m h L hL
    ∃ ε : ℝ, 0 < ε ∧ ∃ W : Set ℝ, IsOpen W ∧ J ⊆ W ∧ W ⊆ U ∧
      EqOn (H 0) (fun z ↦ F (2 * N + 1) z) W ∧
      AnalyticOnNhd ℝ (fun p : ℝ × ℝ ↦ H p.1 p.2) (Icc (-ε) ε ×ˢ W) ∧
      AnalyticOnNhd ℝ (fun p : ℝ × ℝ ↦ (backward.word p.1).eval p.2)
        {p | |p.1| ≤ ε ∧ p.2 ∈ H p.1 '' W} ∧
      ∀ u : ℝ, |u| ≤ ε →
        (forward.word u).LegalOn W ∧ (backward.word u).LegalOn (H u '' W) ∧
        IsOpen (H u '' W) ∧ EqOn (forward.word u).eval (H u) W ∧
        (∀ z ∈ W, (backward.word u).eval (H u z) = z) ∧
        (∀ z ∈ H u '' W, H u ((backward.word u).eval z) = z) ∧
        (∀ z ∈ W, ChainVariation.LegalPrefix h d.outer F u z (2 * N + 1)) := by
  dsimp only
  obtain ⟨htube, hz, _⟩ := ChainVariation.chain_variation h (2 * N + 1) hh d.outer F U
    hU hsource htarget hforward hinverse hzero
  obtain ⟨δ, hδ, W, hW, hJW, hWU, hlegal⟩ := htube J hJ hJU
  let A := FoldingWordAccounting.forward h d.outer 0
    (transitionWords d N m L hL (h : ℝ)⁻¹)
  let B := FoldingWordAccounting.backward h d.outer 0
    (inverseTransitionWords d N m L hL (h : ℝ)⁻¹)
  have hlen : (transitionWords d N m L hL (h : ℝ)⁻¹).length = 2 * N + 1 := by
    simp [transitionWords, blocks]; omega
  have hilen : (inverseTransitionWords d N m L hL (h : ℝ)⁻¹).length = 2 * N + 1 := by
    simp [inverseTransitionWords, blocks]; omega
  have hf (u : ℝ) (hu : |u| < δ) : (A.word u).LegalOn W := by
    intro z hz
    have hp := hlegal u hu z hz
    have h := FoldingWordAccounting.forward_legal_interleaved_list h
      (transitionWords d N m L hL (h : ℝ)⁻¹) d.outer F
      (fun i hi ↦ ⟨(hT i (by omega)).1, (hT i (by omega)).2.2.1⟩) u z
      (by simpa only [hlen] using hp)
    exact h z rfl
  have hb (u : ℝ) (hu : |u| < δ) : (B.word u).LegalOn
      ((fun z ↦ ChainVariation.interleavedPrefix h d.outer F u z (2 * N + 1)) '' W) := by
    rintro y ⟨z, hz, rfl⟩
    have hp := hlegal u hu z hz
    have h := FoldingWordAccounting.backward_legal_interleaved_list h
      (inverseTransitionWords d N m L hL (h : ℝ)⁻¹) d.outer F
      (fun i hi ↦ ⟨(hT i (by omega)).2.1, (hT i (by omega)).2.2.2⟩) u z
      (by simpa only [hilen] using hp)
    rw [hilen] at h
    exact h _ rfl
  have he (u : ℝ) (hu : |u| < δ) (z : ℝ) (hz : z ∈ W) :
      (A.word u).eval z = ChainVariation.interleavedPrefix h d.outer F u z (2 * N + 1) := by
    simpa only [forwardFamily, indexedFamily_word] using
      forwardFamily_eval_interleaved d N m h L hL F
        (fun i hi ↦ (hT i hi).2.2.1) u z (hlegal u hu z hz)
  have ha : A.AnalyticOn univ := (FoldingWordAccounting.interleaving_analytic h d.outer _ _ 0).1
  have hab : B.AnalyticOn univ := (FoldingWordAccounting.interleaving_analytic h d.outer _ _ 0).2
  have hsmall (u : ℝ) (hu : |u| ≤ δ / 2) : |u| < δ := lt_of_le_of_lt hu (by linarith)
  have hfword (u : ℝ) : (forwardFamily d N m h L hL).word u = A.word u :=
    indexedFamily_word A u
  have hbword (u : ℝ) : (backwardFamily d N m h L hL).word u = B.word u :=
    indexedFamily_word B u
  refine ⟨δ / 2, by linarith, W, hW, hJW, hWU, hz.mono hWU, ?_, ?_, ?_⟩
  · intro p hp
    have hu := hsmall p.1 (abs_le.mpr hp.1)
    have heval := PositiveWordFamily.analyticAt_eval A p.1 p.2
      (fun s hs ↦ ⟨(ha s hs).1.mono (subset_univ _),
        (ha s hs).2.1.mono (subset_univ _), (ha s hs).2.2.mono (subset_univ _)⟩)
      ((hf p.1 hu).mono (singleton_subset_iff.mpr hp.2))
    apply heval.congr
    filter_upwards [(isOpen_Ioo.prod hW).mem_nhds
      (show p ∈ Ioo (-δ) δ ×ˢ W from ⟨abs_lt.mp hu, hp.2⟩)] with q hq
    exact he q.1 (abs_lt.mpr hq.1) q.2 hq.2
  · intro p hp
    simp only [hbword]
    exact PositiveWordFamily.analyticAt_eval B p.1 p.2
      (fun s hs ↦ ⟨(hab s hs).1.mono (subset_univ _),
        (hab s hs).2.1.mono (subset_univ _), (hab s hs).2.2.mono (subset_univ _)⟩)
      ((hb p.1 (hsmall p.1 hp.1)).mono (singleton_subset_iff.mpr hp.2))
  · intro u hu
    have hu' := hsmall u hu
    obtain ⟨hi, hir⟩ := backwardFamily_eval_image d N m h L hL F
      (fun i hi ↦ (hT i hi).2.2.2) u W (hlegal u hu')
    refine ⟨by rw [hfword]; exact hf u hu', by rw [hbword]; exact hb u hu',
      ?_, ?_, hi, hir, hlegal u hu'⟩
    · rw [← Set.image_congr (he u hu')]
      exact (hf u hu').isOpen_image hW
    · intro z hz
      rw [hfword]
      exact he u hu' z hz

/-- The full source path collapses to its two surviving flows on a common tube.
Source: §3.3, lines 336–341 and 373–378. Extend the supplied source inverse words
and restrict their charts to a common open neighborhood of the input interval.
Apply the existing registered-path dynamics theorem with identity transport.
Its local terminal folding holds around every point of the interval; compactness
extracts one parameter radius and one open spatial neighborhood for all of them.
Only same-label flows cancel, and N≥1 ensures the final gamma entry is read. -/
theorem sourceFold_tube (d : Data) (N n b m : ℕ) (hN : 1 ≤ N) (hm : 1 ≤ m)
    (lower upper : ℝ) (hlower : 0 < lower) (hinterval : lower < upper)
    (hwords : InputWords d (Icc lower upper) n b) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ O : Set ℝ, IsOpen O ∧ Icc lower upper ⊆ O ∧
      O ⊆ Ioi 0 ∧ ∀ η : ℝ, |η| < ε → ∀ x ∈ O,
        runSteps d m η (steps d N) x =
          sourceMap d m η (2, d.gamma N) (sourceMap d m η (1, d.middle) x) := by
  classical
  have hs := hwords.2.2.2.2.2.2
  choose U V hcharts using fun r : Fin 3 ↦
    PositiveWord.inverse_word_charts (d.source r) (d.sourceInv r) lower upper
      hlower hinterval (hs r).2.2.1 (hs r).2.2.2.1 (hs r).2.2.2.2.1
  let A := ⋂ r : Fin 3, U r
  have hA : IsOpen A := isOpen_iInter_of_finite (fun r ↦ (hcharts r).1)
  have hIA : Icc lower upper ⊆ A := fun x hx ↦ mem_iInter.mpr (fun r ↦ (hcharts r).2.2.1 hx)
  have hAU (r : Fin 3) : A ⊆ U r := iInter_subset _ r
  have hApos : A ⊆ Ioi 0 := fun x hx ↦ (hcharts 0).2.2.2.1 (hAU 0 hx)
  have he (r : Fin 3) : ∃ e : OpenPartialHomeomorph ℝ ℝ,
      e.source = A ∧ (∀ x, e x = (d.source r).eval x) ∧
      (∀ x, e.symm x = (d.sourceInv r).eval x) ∧ e.target ⊆ Ioi 0 ∧
      ContDiffOn ℝ 1 (fun x ↦ e x) A ∧
      ContDiffOn ℝ 1 (fun x ↦ e.symm x) e.target ∧
      ∀ x ∈ A, 0 < deriv (fun y ↦ e y) x := by
    obtain ⟨_, _, _, _, _, _, _, hWV, hf, hg, _, _, _, _, hi, _, _⟩ := hcharts r
    have hgi : (d.sourceInv r).LegalOn ((d.source r).eval '' A) := by
      apply hg.mono
      rw [← hWV]
      exact image_mono (hAU r)
    obtain ⟨e, heA, _, he, hei, _, het, hae, haei⟩ :=
      PositiveWord.inverse_chart_on (d.source r) (d.sourceInv r) A hA
        (hf.mono (hAU r)) hgi (fun x hx ↦ (hi x (hAU r hx)).1)
    refine ⟨e, heA, he, hei, het, ?_, haei.contDiffOn_of_completeSpace, ?_⟩
    · rw [← heA]
      exact hae.contDiffOn_of_completeSpace
    · intro x hx
      simp only [he]
      exact (hi x (hAU r hx)).2
  choose B hB using he
  have hBdata (r : Fin 3) : (B r).source = A ∧ (B r).target ⊆ Ioi 0 ∧
      ContDiffOn ℝ 1 (fun x ↦ B r x) A ∧
      ContDiffOn ℝ 1 (fun x ↦ (B r).symm x) (B r).target ∧
      ∀ x ∈ A, 0 < deriv (fun y ↦ B r y) x :=
    ⟨(hB r).1, (hB r).2.2.2⟩
  obtain ⟨_, _, hlocal⟩ := RegisteredPath.path_dynamics N hN d.beta d.gamma d.middle
    m hm B (OpenPartialHomeomorph.ofSet A hA) A hApos hBdata rfl hApos
    contDiffOn_id contDiffOn_id (fun _ _ ↦ by simp)
  let S : Set (ℝ × ℝ) := {p | p.2 ∈ A ∧
    runSteps d m p.1 (steps d N) p.2 =
      sourceMap d m p.1 (2, d.gamma N) (sourceMap d m p.1 (1, d.middle) p.2)}
  have hloc : ∀ x ∈ Icc lower upper, S ∈ nhds (0, x) := by
    intro x hx
    obtain ⟨δ, hδ, W, hW, hxW, hWA, hfold⟩ := hlocal x (hIA hx)
    apply Filter.mem_of_superset ((isOpen_Ioo.prod hW).mem_nhds
      (show (0, x) ∈ Ioo (-δ) δ ×ˢ W from ⟨⟨by linarith, hδ⟩, hxW⟩))
    intro p hp
    refine ⟨hWA hp.2, ?_⟩
    have h := ((hfold p.1 (abs_lt.mpr hp.1) p.2 hp.2).2.2.2.2 N le_rfl).2.2
    have hlen : (steps d N).length = N + 2 + N := by simp [steps]; omega
    have hN0 : N ≠ 0 := by omega
    simpa only [← hlen, steps, List.take_length, hN0, ite_false,
      (hB _).2.1, (hB _).2.2.1, runSteps, sourceMap,
      ExactPowerFlows.conjugateWord, PositiveWord.eval_append] using h
  have hS : S ∈ (nhds (0 : ℝ)) ×ˢ (nhdsSet (Icc lower upper)) :=
    isCompact_Icc.mem_prod_nhdsSet_of_forall
      (fun x hx ↦ by rw [← nhds_prod_eq]; exact hloc x hx)
  obtain ⟨T, hT, C, hC, hTC⟩ := Filter.mem_prod_iff.mp hS
  obtain ⟨ε, hε, hεT⟩ := Metric.mem_nhds_iff.mp hT
  obtain ⟨O, hO, hIO, hOC⟩ := mem_nhdsSet_iff_exists.mp hC
  refine ⟨ε, hε, O, hO, hIO, ?_, ?_⟩
  · intro x hx
    exact hApos (hTC (show (0, x) ∈ T ×ˢ C from
      ⟨mem_of_mem_nhds hT, hOC hx⟩)).1
  · intro η hη x hx
    exact (hTC (show (η, x) ∈ T ×ˢ C from
      ⟨hεT (by simpa [Real.dist_eq] using hη), hOC hx⟩)).2

/-- An arbitrary fixed source list and its inverse remain legal inside a prescribed
open coordinate domain. Source: §3.3, lines 330–355. Use the finite inverse inventory
tube for this list and compactness to keep its final image in V. At zero parameter
the list is identity, so the additional containment holds on the reference slice. -/
theorem sourceList_tube_in (d : Data) (n b m : ℕ) (hm : 1 ≤ m)
    (lower upper : ℝ) (hlower : 0 < lower) (hinterval : lower < upper)
    (hwords : InputWords d (Icc lower upper) n b) (s : List (Fin 3 × ℝ))
    (V : Set ℝ) (hV : IsOpen V) (hIV : Icc lower upper ⊆ V) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ O : Set ℝ, IsOpen O ∧ Icc lower upper ⊆ O ∧
      O ⊆ Ioi 0 ∧ O ⊆ V ∧ ∀ η : ℝ, |η| < ε →
        PositiveWord.LegalOn (s.flatMap (sourceWord d m η)) O ∧
        PositiveWord.LegalOn ((ExactPowerFlows.reverseIncrements s).flatMap (sourceWord d m η))
          (runSteps d m η s '' O) ∧
        ∀ x ∈ O, runSteps d m η s x ∈ V ∧
          runSteps d m η (ExactPowerFlows.reverseIncrements s) (runSteps d m η s x) = x := by
  have hs := hwords.2.2.2.2.2.2
  obtain ⟨δ, hδ, A, hA, hIA, hApos, htube⟩ := ExactPowerFlows.conjugate_tube m hm
    3 d.source d.sourceInv lower upper hlower hinterval
    (fun r ↦ ⟨(hs r).2.2.1, (hs r).2.2.2.1, (hs r).2.2.2.2.1⟩) [s]
  obtain ⟨hana, hlegal⟩ := htube s (by simp) s.length le_rfl
  simp only [List.take_length, sourcePath_eval] at hana hlegal
  let f : Unit → ℝ × ℝ → ℝ := fun _ p ↦ runSteps d m p.1 s p.2
  have hf (i : Unit) (x : ℝ) (hx : x ∈ Icc lower upper) : ContinuousAt (f i) (0, x) :=
    (hana (0, x) ⟨⟨neg_lt_zero.mpr hδ, hδ⟩, hIA hx⟩).continuousAt
  have hz (i : Unit) (x : ℝ) (hx : x ∈ Icc lower upper) : f i (0, x) ∈ V := by
    change runSteps d m 0 s x ∈ V
    rw [runSteps_zero d n b m lower upper hwords s x hx]
    exact hIV hx
  obtain ⟨ε, hε, O, hO, hIO, hOA, hmaps⟩ := compact_finite_map_tube
    (Icc lower upper) (A ∩ V) V isCompact_Icc (hA.inter hV)
    (fun x hx ↦ ⟨hIA hx, hIV hx⟩) hV f hf hz
  refine ⟨min δ ε, lt_min hδ hε, O, hO, hIO, fun x hx ↦ hApos (hOA hx).1,
    fun x hx ↦ (hOA hx).2, ?_⟩
  intro η hη
  obtain ⟨hf, hg, hi⟩ := hlegal η (lt_of_lt_of_le hη (min_le_left _ _))
  refine ⟨hf.mono (fun x hx ↦ (hOA hx).1), hg.mono ?_, ?_⟩
  · simpa only [sourcePath_eval] using image_mono (show O ⊆ A from fun x hx ↦ (hOA hx).1)
  · intro x hx
    exact ⟨hmaps η (lt_of_lt_of_le hη (min_le_right _ _)) x hx (), hi x (hOA hx).1⟩

/-- The terminal state and the two short words agree on one legal coordinate tube.
Source: §3.3, lines 373–378. Combine the source folding neighborhood with the
legal forward/reverse tube for the two surviving flows. Transport this intersection
through the actual coordinate chart. Its inverse identities prove cancellation
of the coordinate words; the source inverse gives cancellation of the two flows.
Every image used below is the actual moving image, with no invariance assumption. -/
theorem shortBase_tube (d : Data) (N n b m : ℕ) (hN : 1 ≤ N) (hm : 1 ≤ m)
    (L lower upper : ℝ) (hL : 0 < L) (hlower : 0 < lower) (hinterval : lower < upper)
    (hwords : InputWords d (Icc lower upper) n b) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ U : Set ℝ, IsOpen U ∧
      coordinate d m L '' Icc lower upper ⊆ U ∧
      ∀ h : ℕ, |(h : ℝ)⁻¹| < ε →
        let K := foldedBase d m L (h : ℝ)⁻¹ N
        let Kinv := foldedBaseInv d m L (h : ℝ)⁻¹ N
        EqOn (state d N m L (h : ℝ)⁻¹ (registration N (2 * N + 1))) K U ∧
        (shortBaseWord d N m h L hL).LegalOn U ∧
        (shortInverseBaseWord d N m h L hL).LegalOn (K '' U) ∧
        (∀ z ∈ U, Kinv (K z) = z) ∧
        (∀ z ∈ K '' U, K (Kinv z) = z) := by
  obtain ⟨e, hIe, hepos, hetarget, he, hei, hX, hY, _⟩ :=
    coordinate_chart d n b m L lower upper hL hlower hinterval hwords
  obtain ⟨δ, hδ, C, hC, hIC, _, hfold⟩ :=
    sourceFold_tube d N n b m hN hm lower upper hlower hinterval hwords
  let s : List (Fin 3 × ℝ) := [(1, d.middle), (2, d.gamma N)]
  obtain ⟨ε, hε, O, hO, hIO, hOpos, hOe, htube⟩ :=
    sourceList_tube_in d n b m hm lower upper hlower hinterval hwords s
      e.source e.open_source hIe
  let A := O ∩ C
  let U := e '' A
  have hAe : A ⊆ e.source := fun x hx ↦ hOe hx.1
  have hUe : U ⊆ e.target := by
    rintro z ⟨x, hx, rfl⟩
    exact e.map_source (hAe hx)
  have hback : ∀ z ∈ U, e.symm z ∈ A := by
    rintro z ⟨x, hx, rfl⟩
    simpa only [e.left_inv (hAe hx)] using hx
  refine ⟨min ε δ, lt_min hε hδ, U,
    e.isOpen_image_of_subset_source (hO.inter hC) hAe, ?_, ?_⟩
  · rintro z ⟨x, hx, rfl⟩
    exact ⟨x, ⟨hIO hx, hIC hx⟩, he x⟩
  · intro h hh
    dsimp only
    let η : ℝ := (h : ℝ)⁻¹
    obtain ⟨hf, hg, hi⟩ := htube η (lt_of_lt_of_le hh (min_le_left _ _))
    let T (t : List (Fin 3 × ℝ)) := FoldingWordAccounting.transition
      (coordinateWord d m L hL) (inverseCoordinateWord d m L hL) (sourceWord d m η) t
    have hT (t : List (Fin 3 × ℝ)) (z : ℝ) :
        (T t).eval z = e (runSteps d m η t (e.symm z)) := by
      rw [blockWord_eval, hei, he]
    have hTs (z : ℝ) : (T s).eval z = foldedBase d m L η N z :=
      shortBaseWord_eval d N m h L hL z
    have hTr (z : ℝ) : (T (ExactPowerFlows.reverseIncrements s)).eval z =
        foldedBaseInv d m L η N z := shortInverseBaseWord_eval d N m h L hL z
    have hleg (t : List (Fin 3 × ℝ)) (B : Set ℝ) (hBe : B ⊆ e.source)
        (hl : PositiveWord.LegalOn (t.flatMap (sourceWord d m η)) B)
        (hout : ∀ x ∈ B, runSteps d m η t x ∈ e.source) : (T t).LegalOn (e '' B) := by
      have hyB : (inverseCoordinateWord d m L hL).eval '' (e '' B) ⊆ B := by
        rintro y ⟨z, ⟨x, hx, rfl⟩, rfl⟩
        rw [inverseCoordinateWord_eval, ← hei, e.left_inv (hBe hx)]
        exact hx
      apply PositiveWord.LegalOn.append
      · exact (hY.mono (by
          rintro z ⟨x, hx, rfl⟩
          exact e.map_source (hBe hx))).append (hl.mono hyB)
      · apply hX.mono
        rintro y ⟨z, hz, rfl⟩
        rw [PositiveWord.eval_append]
        change (ExactPowerFlows.conjugateSequence m d.source d.sourceInv t η).eval _ ∈ e.source
        rw [sourcePath_eval]
        exact hout _ (hyB ⟨z, hz, rfl⟩)
    have hf' := hleg s A hAe (hf.mono inter_subset_left)
      (fun x hx ↦ (hi x hx.1).1)
    have himage : (T s).eval '' U = e '' (runSteps d m η s '' A) := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [hT]
        exact ⟨_, ⟨_, hback y hy, rfl⟩, rfl⟩
      · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨e x, ⟨x, hx, rfl⟩, by rw [hT, e.left_inv (hAe hx)]⟩
    have hg' : (T (ExactPowerFlows.reverseIncrements s)).LegalOn ((T s).eval '' U) := by
      rw [himage]
      apply hleg _ (runSteps d m η s '' A)
      · rintro y ⟨x, hx, rfl⟩
        exact (hi x hx.1).1
      · exact hg.mono (image_mono inter_subset_left)
      · rintro y ⟨x, hx, rfl⟩
        rw [(hi x hx.1).2]
        exact hAe hx
    have hcancel (z : ℝ) (hz : z ∈ U) :
        foldedBaseInv d m L η N (foldedBase d m L η N z) = z := by
      rw [← hTs, ← hTr, hT, hT,
        e.left_inv (hi _ (hback z hz).1).1, (hi _ (hback z hz).1).2,
        e.right_inv (hUe hz)]
    refine ⟨?_, hf', ?_, hcancel, ?_⟩
    · intro z hz
      have hreg : registration N (2 * N + 1) = 2 * N + 2 := by
        simp [registration]; omega
      have hlen : (steps d N).length = 2 * N + 2 := by simp [steps]; omega
      rw [hreg, state, ite_eq_right (by omega), ← hlen, List.take_length]
      rw [← hei z, hfold η (lt_of_lt_of_le hh (min_le_right _ _)) _ (hback z hz).2]
      rw [hei]
      rfl
    · change (T (ExactPowerFlows.reverseIncrements s)).LegalOn (foldedBase d m L η N '' U)
      simpa only [hTs] using hg'
    · rintro z ⟨y, hy, rfl⟩
      rw [hcancel y hy]

/-- Domain and map realization of the explicit three-block representations.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.3, lines 330–378;
`coord/PROOF_ROUTE.md`, Section 3, items 3–4. Node C09_FoldingRealization.
This is the remaining analytic and local-inverse obligation. It asserts no length
or exponent budget; those are proved for these very words in `representation_accounting`.
No word representation is chosen by this theorem: all four are fixed constructors.

Proof:
1. Apply the inverse-chart clause of C05 to the base and three source word pairs.
   The inverse identities extend off the nondegenerate closed input interval by
   C09_InverseExponentProduct on its interior. Intersect their source neighborhoods.
   Compose the base chart with the explicit C04 weight chart, whose target is above one.
2. Regard eta as a parameter near zero. Each source conjugate is identity at zero,
   with positive internal word prefixes. Form a finite inventory of original path
   prefixes, their reverse paths, all registered transition blocks, both folded
   two-step paths, and all forward-then-reverse round trips. Include the partial-sum
   flows needed to collapse the two same-frequency strings. Include strict domain
   inequalities for the fixed charts and for the input greater than one to the
   inverse weight chart. C09_UniformLegalTube gives a common neighborhood of zero
   and a spatial neighborhood of the entire compact coordinate image J.
3. Choose h0 at least one with 1/h inside that eta neighborhood for every h>=h0.
   Fix such h. The path prefixes and their explicit reversed maps cancel on their
   legal neighborhoods by C05's flow inverse equations. They are analytic maps
   with analytic inverses, hence open partial homeomorphisms. Restrict their
   sources to one common open U containing J and contained in (1,infinity).
   Take F0 to be the identity there. Set Fi to the prefix with index registration N i;
   for indices beyond P use the identity. Analyticity implies C2 regularity.
   The prefix inventory supplies both displayed LegalSteps assertions on U.
4. The blocks defined above are exactly the intervals between consecutive
   registrations: N singleton blocks, one two-step block, N singleton blocks.
   Cancel the shared prefix in each state transition. Its word is coordinate
   inverse, then its source conjugates, then coordinate. The inverse block uses
   the reversed, negated source list. Therefore the forward constructor evaluates
   to ChainVariation.interleavedPrefix and backward undoes it on its moving image.
5. At outer parameter zero, telescope all state transitions and use the source
   group law. The beta differences followed by the return sum to zero; the gamma
   differences sum to gamma N. N>=1 ensures the last difference sums use the actual
   final values. The middle flow remains between them. The result and its inverse
   are exactly shortBaseWord, foldedBase and their displayed reverse formulas.
6. With h fixed, apply the finite legal-tube lemma again to the full forward word,
   its round trip, both short base words and their round trips at outer parameter
   zero. Intersect the finitely many open conditions defining LegalPrefix.
   Compactness gives an open W with J subset W subset U and an open parameter
   neighborhood. Choose epsilon>0 with its closed symmetric interval inside that
   neighborhood. Suffix legality of the round trip gives inverse legality on the
   actual moving image H_u(W). The inverse equations give both identities, and
   the analytic local diffeomorphism property makes this image open.
7. Each evaluated atom on these neighborhoods is a+c*exp(nu*log x) with x>0.
   Composition gives the two joint analyticity assertions, including the inverse
   on the moving domain. Restrict all previously established identities to W.

The moving image is not assumed contained in W or J. Zero increments, empty base
words and repeated source labels require no extra assumption. -/
theorem folding_realization (d : Data) (N n b m : ℕ) (hN : 1 ≤ N) (hm : 1 ≤ m)
    (L lower upper : ℝ) (hL : 0 < L) (hlower : 0 < lower) (hinterval : lower < upper)
    (hwords : InputWords d (Icc lower upper) n b) :
    let J := coordinate d m L '' Icc lower upper
    let P := 2 * N + 1
    let Q := 2 * N + 2
    ∃ h₀ : ℕ, 1 ≤ h₀ ∧ ∀ h : ℕ, h₀ ≤ h →
      ∃ U : Set ℝ, IsOpen U ∧ J ⊆ U ∧ U ⊆ Ioi 1 ∧
      ∃ F : ℕ → OpenPartialHomeomorph ℝ ℝ,
        (∀ i ≤ P, (F i).source = U ∧ (F i).target ⊆ Ioi 0 ∧
          AnalyticOnNhd ℝ (fun z ↦ F i z) U ∧
          AnalyticOnNhd ℝ (fun z ↦ (F i).symm z) (F i).target ∧
          ContDiffOn ℝ 2 (fun z ↦ F i z) U ∧
          ContDiffOn ℝ 2 (fun z ↦ (F i).symm z) (F i).target ∧
          EqOn (fun z ↦ F i z)
            (state d N m L (h : ℝ)⁻¹ (registration N i)) U ∧
          EqOn (fun z ↦ (F i).symm z)
            (stateInv d N m L (h : ℝ)⁻¹ (registration N i)) (F i).target) ∧
        EqOn (fun z ↦ F 0 z) id U ∧
        (∀ j ≤ Q, ∀ z ∈ U,
          LegalSteps d m (h : ℝ)⁻¹ ((steps d N).take j) (coordinateInv d m L z) ∧
          LegalSteps d m (h : ℝ)⁻¹ (ExactPowerFlows.reverseIncrements ((steps d N).take j))
            (runSteps d m (h : ℝ)⁻¹ ((steps d N).take j) (coordinateInv d m L z))) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∃ W : Set ℝ, IsOpen W ∧ J ⊆ W ∧ W ⊆ U ∧
          let forward := forwardFamily d N m h L hL
          let backward := backwardFamily d N m h L hL
          let baseWord := shortBaseWord d N m h L hL
          let inverseBaseWord := shortInverseBaseWord d N m h L hL
          let H := fun u z ↦ ChainVariation.interleavedPrefix h d.outer F u z P
          let K := foldedBase d m L (h : ℝ)⁻¹ N
          let Kinv := foldedBaseInv d m L (h : ℝ)⁻¹ N
          EqOn (H 0) K W ∧ EqOn (fun z ↦ F P z) K W ∧
          baseWord.LegalOn W ∧ inverseBaseWord.LegalOn (K '' W) ∧
          IsOpen (K '' W) ∧ EqOn baseWord.eval K W ∧
          EqOn inverseBaseWord.eval Kinv (K '' W) ∧
          (∀ z ∈ W, Kinv (K z) = z) ∧ (∀ z ∈ K '' W, K (Kinv z) = z) ∧
          AnalyticOnNhd ℝ (fun p : ℝ × ℝ ↦ H p.1 p.2) (Icc (-ε) ε ×ˢ W) ∧
          AnalyticOnNhd ℝ (fun p : ℝ × ℝ ↦ (backward.word p.1).eval p.2)
            {p | |p.1| ≤ ε ∧ p.2 ∈ H p.1 '' W} ∧
          ∀ u : ℝ, |u| ≤ ε →
            (forward.word u).LegalOn W ∧ (backward.word u).LegalOn (H u '' W) ∧
            IsOpen (H u '' W) ∧ EqOn (forward.word u).eval (H u) W ∧
            (∀ z ∈ W, (backward.word u).eval (H u z) = z) ∧
            (∀ z ∈ H u '' W, H u ((backward.word u).eval z) = z) ∧
            (∀ z ∈ W, ChainVariation.LegalPrefix h d.outer F u z P) := by
  dsimp only
  obtain ⟨a, ha, hcharts⟩ := registered_transition_charts d N n b m hm L lower upper
    hL hlower hinterval hwords
  obtain ⟨δ, hδ, V, hV, hJV, hshort⟩ := shortBase_tube d N n b m hN hm L lower upper
    hL hlower hinterval hwords
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  refine ⟨max a (k + 1), le_trans ha (le_max_left _ _), ?_⟩
  intro h hh
  have hhpos : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hη : |(h : ℝ)⁻¹| < δ := by
    rw [abs_of_pos (inv_pos.mpr hhpos)]
    calc
      (h : ℝ)⁻¹ ≤ ((k : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast (show k + 1 ≤ h by omega))
      _ < δ := by simpa only [one_div] using hk
  obtain ⟨U, hU, hJU, hUpos, F, hF, hF0, hsteps, hT⟩ := hcharts h (by omega)
  obtain ⟨hterminal, hbase, hinverse, hleft, hright⟩ := hshort h hη
  obtain ⟨ε, hε, W, hW, hJW, hWU, hzero, hana, hinva, hfamily⟩ :=
    outer_family_tube d N m h (by omega) L hL F U (coordinate d m L '' Icc lower upper)
      (coordinate_image_compact d n b m L lower upper hL hlower hinterval hwords).1
      hJU (fun z hz ↦ (show (0 : ℝ) < z from lt_trans zero_lt_one (hUpos hz)))
      (fun i hi ↦ (hF i hi).1) (fun i hi ↦ (hF i hi).2.1)
      (fun i hi ↦ (hF i hi).2.2.2.2.1) (fun i hi ↦ (hF i hi).2.2.2.2.2.1) hF0 hT
  have hfinal : EqOn (fun z ↦ F (2 * N + 1) z) (foldedBase d m L (h : ℝ)⁻¹ N)
      (W ∩ V) := by
    intro z hz
    exact ((hF (2 * N + 1) le_rfl).2.2.2.2.2.2.1 (hWU hz.1)).trans
      (hterminal hz.2)
  have hb := hbase.mono (show W ∩ V ⊆ V from inter_subset_right)
  refine ⟨U, hU, hJU, hUpos, F, hF, hF0, hsteps, ε, hε, W ∩ V, hW.inter hV,
    fun z hz ↦ ⟨hJW hz, hJV hz⟩, fun z hz ↦ hWU hz.1,
    ?_, hfinal, hb, hinverse.mono (image_mono inter_subset_right), ?_,
    (fun z _ ↦ shortBaseWord_eval d N m h L hL z),
    (fun z _ ↦ shortInverseBaseWord_eval d N m h L hL z),
    (fun z hz ↦ hleft z hz.2), (fun z hz ↦ hright z (image_mono inter_subset_right hz)),
    hana.mono (prod_mono Subset.rfl inter_subset_left), ?_, ?_⟩
  · intro z hz
    exact (hzero hz.1).trans (hfinal hz)
  · have he : EqOn (shortBaseWord d N m h L hL).eval
        (foldedBase d m L (h : ℝ)⁻¹ N) (W ∩ V) :=
      fun z _ ↦ shortBaseWord_eval d N m h L hL z
    rw [← image_congr he]
    exact hb.isOpen_image (hW.inter hV)
  · apply hinva.mono
    intro p hp
    exact ⟨hp.1, image_mono inter_subset_left hp.2⟩
  · intro u hu
    obtain ⟨hf, hg, _, he, hi, hir, hl⟩ := hfamily u hu
    have hf' := hf.mono (show W ∩ V ⊆ W from inter_subset_left)
    have he' := he.mono (show W ∩ V ⊆ W from inter_subset_left)
    refine ⟨hf', hg.mono (image_mono inter_subset_left), ?_, he',
      (fun z hz ↦ hi z hz.1), (fun z hz ↦ hir z (image_mono inter_subset_left hz)),
      fun z hz ↦ hl z hz.1⟩
    rw [← image_congr he']
    exact hf'.isOpen_image (hW.inter hV)

/-- The representation and domain content of the three-block folding budget.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §3.3 lines 369–378,
with the path of lines 336–341 and the word/inverse conventions of lines 53–78.
DAG node: `C09_FoldingBudget`.

`F i` are the registered states, as open partial homeomorphisms on one common domain U.
Their forward and inverse formulas are tied to the explicit source path. Thus the reused
`ChainVariation.interleavedPrefix` is exactly the H_u in source line 359. W is a smaller
open neighborhood of the whole compact image J. Inverse words are legal on H_u(W), which
is an open neighborhood of H_u(J); no self-map hypothesis H_u(J) ⊆ J is introduced.
The analytic word families have one fixed representation length and analytic coefficients
on a neighborhood of the closed parameter interval. Both words and both short bases have
exponent product one. No inverse exponent-product assumption is hidden in `InputWords`.

Proof (the eleven steps of C09_FoldingBudget):

1. The input interval has nonempty interior. Extend the positive legal domains of the
   finite supplied lists to open neighborhoods. The analytic identity principle extends
   their inverse identities from the interior. The inverse-exponent result C09 gives
   product one for the supplied short inverse representations, without inverting each
   translated segment separately (which could double its length).
2. C04 represents χ_L and χ_L⁻¹ with two segments, products q=(m+1)L and q⁻¹.
   Compose with B and its supplied inverse. Both coordinate words cost at most b+2.
   The coordinate image J lies above one, ensuring positivity of the first inverse atom.
3. C05 represents each source flow and its inverse in two segments and product one.
   A source conjugate therefore costs at most 2n+2 in both directions. Each outer flow
   and its inverse costs two segments. Coefficients may be negative or zero.
4. C06 gives Q=2N+2 source steps, P=2N+1 registered transitions and P+1 insertions.
   The only registration gap of size two combines the unregistered return with the
   middle step. The gaps partition the complete path, including both endpoints.
5. For adjacent registrations ℓ<t, cancel the local inverse of the common prefix to
   rewrite C_t C_ℓ⁻¹ as χ(F_t ... F_(ℓ+1))χ⁻¹. The reverse block uses the reversed
   negated increments. Each costs 2(b+2)+(t-ℓ)(2n+2).
6. Concatenate these representations with the outer insertions. Their fixed lengths
   are bounded by Q(2n+2)+P(2b+4)+2(P+1), which expands to
   (4N+4)n+(4N+2)b+16N+12. Coefficients depend analytically on u.
7. Reverse the blocks and use their already supplied inverse representations. The
   identical count bounds the inverse family; its domain is the moving image H_u(J).
8. At u=0 all outer flows are identity. Telescope the transitions and then apply the
   same-frequency group law. The first block's total increment is zero, the middle
   block's is d.middle, and the last block's is d.gamma N. This gives foldedBase,
   with no last return and without asserting that the resulting base is identity.
9. The folded base and its reverse each cost 2(b+2)+2(2n+2)=4n+2b+8. Coordinate
   exponent products cancel, source and outer products equal one, so all four output
   representations have product one.
10. With all data and m,L fixed, regard η as a parameter near zero. At zero every
    source conjugate is identity and all internal word prefixes are positive on the
    compact tube. Include the finitely many original, reverse, transition and folded
    paths and the partial-sum flows needed for cancellations. C09_UniformLegalTube
    supplies common positive neighborhoods. The extended inverse identities make
    the states genuine increasing analytic local diffeomorphisms. Restrict them to
    one common source U, obtaining F with the stated formulas and inverse domains.
    Choose h0≥1 such that 1/h lies in this parameter neighborhood for all h≥h0.
11. Fix any such h. At u=0 the full and reverse words are legal. Apply the same finite
    neighborhood argument to the full word, its round trip and the short bases. It
    gives ε>0 and W containing J, with all conclusions for |u|≤ε. Exact block inverse
    identities prove the inverse equations on the moving image; positivity and
    analytic coefficient functions give joint analyticity there. Shrink W and ε to
    retain the state-domain and positive-radicand conditions `LegalPrefix`. No choice
    of representation depends discontinuously on u: each WordFamily has fixed length.

For N=49 the bounds specialize to 200n+198b+796 and 4n+2b+8. Empty base words (b=0)
are permitted, as are all zero increments. Only sufficiently large positive h is claimed.
-/
theorem folding_budget (d : Data) (N n b m : ℕ) (hN : 1 ≤ N) (hm : 1 ≤ m)
    (L lower upper : ℝ) (hL : 0 < L) (hlower : 0 < lower) (hinterval : lower < upper)
    (hwords : InputWords d (Icc lower upper) n b) :
    let J := coordinate d m L '' Icc lower upper
    let P := 2 * N + 1
    let Q := 2 * N + 2
    let nBudget := (4 * N + 4) * n + (4 * N + 2) * b + 16 * N + 12
    let bBudget := 4 * n + 2 * b + 8
    ∃ h₀ : ℕ, 1 ≤ h₀ ∧ ∀ h : ℕ, h₀ ≤ h →
      ∃ U : Set ℝ, IsOpen U ∧ J ⊆ U ∧ U ⊆ Ioi 1 ∧
      ∃ F : ℕ → OpenPartialHomeomorph ℝ ℝ,
        (∀ i ≤ P, (F i).source = U ∧ (F i).target ⊆ Ioi 0 ∧
          AnalyticOnNhd ℝ (fun z ↦ F i z) U ∧
          AnalyticOnNhd ℝ (fun z ↦ (F i).symm z) (F i).target ∧
          ContDiffOn ℝ 2 (fun z ↦ F i z) U ∧
          ContDiffOn ℝ 2 (fun z ↦ (F i).symm z) (F i).target ∧
          EqOn (fun z ↦ F i z)
            (state d N m L (h : ℝ)⁻¹ (registration N i)) U ∧
          EqOn (fun z ↦ (F i).symm z)
            (stateInv d N m L (h : ℝ)⁻¹ (registration N i)) (F i).target) ∧
        EqOn (fun z ↦ F 0 z) id U ∧
        (∀ j ≤ Q, ∀ z ∈ U,
          LegalSteps d m (h : ℝ)⁻¹ ((steps d N).take j) (coordinateInv d m L z) ∧
          LegalSteps d m (h : ℝ)⁻¹ (ExactPowerFlows.reverseIncrements ((steps d N).take j))
            (runSteps d m (h : ℝ)⁻¹ ((steps d N).take j) (coordinateInv d m L z))) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∃ W : Set ℝ, IsOpen W ∧ J ⊆ W ∧ W ⊆ U ∧
        ∃ forward backward : WordFamily, ∃ baseWord inverseBaseWord : PositiveWord,
          forward.size ≤ nBudget ∧ backward.size ≤ nBudget ∧
          forward.AnalyticOn (Icc (-ε) ε) ∧ backward.AnalyticOn (Icc (-ε) ε) ∧
          baseWord.length ≤ bBudget ∧ inverseBaseWord.length ≤ bBudget ∧
          baseWord.exponentProduct = 1 ∧ inverseBaseWord.exponentProduct = 1 ∧
          let H := fun u z ↦ ChainVariation.interleavedPrefix h d.outer F u z P
          let K := foldedBase d m L (h : ℝ)⁻¹ N
          let Kinv := foldedBaseInv d m L (h : ℝ)⁻¹ N
          EqOn (H 0) K W ∧ EqOn (fun z ↦ F P z) K W ∧
          baseWord.LegalOn W ∧ inverseBaseWord.LegalOn (K '' W) ∧
          IsOpen (K '' W) ∧ EqOn baseWord.eval K W ∧
          EqOn inverseBaseWord.eval Kinv (K '' W) ∧
          (∀ z ∈ W, Kinv (K z) = z) ∧ (∀ z ∈ K '' W, K (Kinv z) = z) ∧
          AnalyticOnNhd ℝ (fun p : ℝ × ℝ ↦ H p.1 p.2) (Icc (-ε) ε ×ˢ W) ∧
          AnalyticOnNhd ℝ (fun p : ℝ × ℝ ↦ (backward.word p.1).eval p.2)
            {p | |p.1| ≤ ε ∧ p.2 ∈ H p.1 '' W} ∧
          ∀ u : ℝ, |u| ≤ ε →
            (forward.word u).exponentProduct = 1 ∧
            (backward.word u).exponentProduct = 1 ∧
            (forward.word u).LegalOn W ∧ (backward.word u).LegalOn (H u '' W) ∧
            IsOpen (H u '' W) ∧ EqOn (forward.word u).eval (H u) W ∧
            (∀ z ∈ W, (backward.word u).eval (H u z) = z) ∧
            (∀ z ∈ H u '' W, H u ((backward.word u).eval z) = z) ∧
            (∀ z ∈ W, ChainVariation.LegalPrefix h d.outer F u z P) := by
  dsimp only
  obtain ⟨h₀, hh₀, hreal⟩ := folding_realization d N n b m hN hm L lower upper
    hL hlower hinterval hwords
  refine ⟨h₀, hh₀, ?_⟩
  intro h hh
  obtain ⟨U, hU, hJU, hUpos, F, hF, hF0, hsteps, ε, hε, W, hW, hJW, hWU,
    hzero, hterminal, hbaseLegal, hinverseLegal, hopen, hbaseEval, hinverseEval,
    hleft, hright, hanalytic, hinvanalytic, hparameter⟩ := hreal h hh
  obtain ⟨hfw, hbw, haf, hab, hk, hki, hpk, hpki, hp⟩ :=
    representation_accounting d N n b m h L lower upper hL hlower hinterval hwords
  refine ⟨U, hU, hJU, hUpos, F, hF, hF0, hsteps, ε, hε, W, hW, hJW, hWU,
    forwardFamily d N m h L hL, backwardFamily d N m h L hL,
    shortBaseWord d N m h L hL, shortInverseBaseWord d N m h L hL,
    hfw, hbw, ?_, ?_, hk, hki, hpk, hpki, hzero, hterminal, hbaseLegal,
    hinverseLegal, hopen, hbaseEval, hinverseEval, hleft, hright, hanalytic,
    hinvanalytic, ?_⟩
  · intro i
    exact ⟨(haf i).1.mono (subset_univ _), (haf i).2.1.mono (subset_univ _),
      (haf i).2.2.mono (subset_univ _)⟩
  · intro i
    exact ⟨(hab i).1.mono (subset_univ _), (hab i).2.1.mono (subset_univ _),
      (hab i).2.2.mono (subset_univ _)⟩
  · intro u hu
    exact ⟨(hp u).1, (hp u).2, hparameter u hu⟩

end Hilbert16.FoldingBudget
