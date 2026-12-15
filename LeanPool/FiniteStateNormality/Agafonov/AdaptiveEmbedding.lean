/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.AdaptivePredimension
public import LeanPool.FiniteStateNormality.Agafonov.MultiheadPredimension

/-!
# Oblivious gamblers are adaptive gamblers

An oblivious multi-head gambler (head movement independent of the input) is
an adaptive gambler whose movement bits happen to ignore the symbols. The
embedding preserves the finite-word capital and the s-gales, and
transports along equivalences of the state types. Hence the adaptive
predimension `adim h X` is at most the oblivious `dimH h X` of
`MultiheadPredimension`.
-/

@[expose] public section



namespace Agafonov
namespace Multihead

open AdaptiveMultiheadGambler

section embedding

variable {α : Type*} {T : Type*} {Q : Type*} {k : ℕ}
variable [Fintype α] [Fintype T] [Fintype Q]

/-- The adaptive gambler of an oblivious one: the state remembers the
positional state and the betting state. -/
def ofOblivious (G : MultiheadGambler α T Q k) :
    AdaptiveMultiheadGambler α (T × Q) k where
  alphabet_card := G.alphabet_card
  start := (G.startPosition, G.startBet)
  step tq obs a := ((G.nextPosition tq.1, G.nextBet tq.2 obs a), G.move tq.1)
  bet tq a := G.bet tq.2 a
  bet_nonneg tq a := G.bet_nonneg tq.2 a
  bet_sum tq := G.bet_sum tq.2

theorem ofOblivious_trace (G : MultiheadGambler α T Q k) (w : List α) :
    (ofOblivious G).wordTrace w =
      { consumed := w
        state := (G.positionState w.length, (G.wordTrace w).2.1)
        pos := G.position w.length
        factors := G.finiteFactors w } := by
  induction w using List.reverseRecOn with
  | nil =>
    simp [AdaptiveMultiheadGambler.wordTrace, ofOblivious, MultiheadGambler.wordTrace,
      MultiheadGambler.finiteFactors, MultiheadGambler.positionState,
      MultiheadGambler.position]
  | append_singleton w a ih =>
    rw [AdaptiveMultiheadGambler.wordTrace_snoc, ih]
    have hobs : (fun i => AdaptiveMultiheadGambler.observe w a (G.position w.length i)) =
        fun i => G.wordObservation w a i := by
      funext i
      rfl
    have hstate : (G.wordTrace (w ++ [a])).2.1 =
        G.nextBet (G.wordTrace w).2.1 (fun i => G.wordObservation w a i) a := by
      simp [MultiheadGambler.wordTrace_snoc, MultiheadGambler.wordStep,
        MultiheadGambler.wordTrace_letters]
    simp only [AdaptiveMultiheadGambler.traceStep, ofOblivious, hobs,
      List.length_append, List.length_singleton,
      AdaptiveMultiheadGambler.Trace.mk.injEq]
    refine ⟨by simp, ?_, ?_, ?_⟩
    · rw [hstate]
      rfl
    · funext i
      rfl
    · rw [MultiheadGambler.finiteFactors_snoc]
      rfl

theorem ofOblivious_finiteNormalizedCapital (G : MultiheadGambler α T Q k)
    (w : List α) :
    (ofOblivious G).finiteNormalizedCapital w = G.finiteNormalizedCapital w := by
  unfold AdaptiveMultiheadGambler.finiteNormalizedCapital
    AdaptiveMultiheadGambler.finiteFactors MultiheadGambler.finiteNormalizedCapital
  rw [ofOblivious_trace]

theorem ofOblivious_gale (G : MultiheadGambler α T Q k) (c s : ℝ) (w : List α) :
    (ofOblivious G).gale c s w = G.gale c s w := by
  unfold AdaptiveMultiheadGambler.gale AdaptiveMultiheadGambler.finiteCapital
    MultiheadGambler.gale MultiheadGambler.finiteCapital
  rw [ofOblivious_finiteNormalizedCapital]

/-! ### Renaming the states -/

variable {Q' : Type*} [Fintype Q']

/-- Transport an adaptive gambler along an equivalence of state types. -/
def reindexAdaptive (G : AdaptiveMultiheadGambler α Q k) (e : Q ≃ Q') :
    AdaptiveMultiheadGambler α Q' k where
  alphabet_card := G.alphabet_card
  start := e G.start
  step q obs a := ((e (G.step (e.symm q) obs a).1), (G.step (e.symm q) obs a).2)
  bet q a := G.bet (e.symm q) a
  bet_nonneg _ a := G.bet_nonneg _ a
  bet_sum _ := G.bet_sum _

theorem reindexAdaptive_trace (G : AdaptiveMultiheadGambler α Q k) (e : Q ≃ Q')
    (w : List α) :
    (reindexAdaptive G e).wordTrace w =
      { consumed := (G.wordTrace w).consumed
        state := e (G.wordTrace w).state
        pos := (G.wordTrace w).pos
        factors := (G.wordTrace w).factors } := by
  induction w using List.reverseRecOn with
  | nil => simp [AdaptiveMultiheadGambler.wordTrace, reindexAdaptive]
  | append_singleton w a ih =>
    rw [AdaptiveMultiheadGambler.wordTrace_snoc, ih,
      AdaptiveMultiheadGambler.wordTrace_snoc]
    simp [AdaptiveMultiheadGambler.traceStep, reindexAdaptive,
      AdaptiveMultiheadGambler.factor]

theorem reindexAdaptive_gale (G : AdaptiveMultiheadGambler α Q k) (e : Q ≃ Q')
    (c s : ℝ) (w : List α) :
    (reindexAdaptive G e).gale c s w = G.gale c s w := by
  unfold AdaptiveMultiheadGambler.gale AdaptiveMultiheadGambler.finiteCapital
    AdaptiveMultiheadGambler.finiteNormalizedCapital AdaptiveMultiheadGambler.finiteFactors
  rw [reindexAdaptive_trace]

end embedding

/-- Every oblivious success parameter is an adaptive one. -/
theorem successParameters_subset_adaptive {b h : ℕ} (X : Set (ℕ → Fin b)) :
    successParameters h X ⊆ adaptiveSuccessParameters h X := by
  rintro s ⟨hh, hs, t, q, ht, hq, G, c₀, hc, hS⟩
  refine ⟨hh, hs, t * q, Nat.mul_pos ht hq,
    reindexAdaptive (ofOblivious G) (finProdFinEquiv), c₀, hc, fun x hx => ?_⟩
  have h1 : (reindexAdaptive (ofOblivious G) finProdFinEquiv).gale c₀ s = G.gale c₀ s := by
    funext w
    rw [reindexAdaptive_gale, ofOblivious_gale]
  rw [h1]
  exact hS x hx

theorem strongSuccessParameters_subset_adaptive {b h : ℕ} (X : Set (ℕ → Fin b)) :
    strongSuccessParameters h X ⊆ adaptiveStrongSuccessParameters h X := by
  rintro s ⟨hh, hs, t, q, ht, hq, G, c₀, hc, hS⟩
  refine ⟨hh, hs, t * q, Nat.mul_pos ht hq,
    reindexAdaptive (ofOblivious G) (finProdFinEquiv), c₀, hc, fun x hx => ?_⟩
  have h1 : (reindexAdaptive (ofOblivious G) finProdFinEquiv).gale c₀ s = G.gale c₀ s := by
    funext w
    rw [reindexAdaptive_gale, ofOblivious_gale]
  rw [h1]
  exact hS x hx

/-- Adaptivity can only lower the predimension. -/
theorem adim_le_dimH {b : ℕ} (hb : 2 ≤ b) {h : ℕ} (hh : 0 < h)
    (X : Set (ℕ → Fin b)) : adim h X ≤ dimH h X :=
  csInf_le_csInf ⟨0, fun _ hs => hs.2.1⟩ (parameters_nonempty hb hh X)
    (successParameters_subset_adaptive X)

theorem Adim_le_DimH {b : ℕ} (hb : 2 ≤ b) {h : ℕ} (hh : 0 < h)
    (X : Set (ℕ → Fin b)) : Adim h X ≤ DimH h X :=
  csInf_le_csInf ⟨0, fun _ hs => hs.2.1⟩ (strongParameters_nonempty hb hh X)
    (strongSuccessParameters_subset_adaptive X)

end Multihead
end Agafonov
