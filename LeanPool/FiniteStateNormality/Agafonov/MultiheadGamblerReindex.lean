/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.MultiheadUnionMachine
public import LeanPool.FiniteStateNormality.Agafonov.MultiheadPredimension

/-!
# Finite-state reindexing for Theorem 7.1

Huang, Li, Lutz, and Lutz, Multi-Head Finite-State Dimension
(arXiv:2509.22912v2), Theorem 7.1.

Changing the names of positional and betting states preserves every
causal observation and finite-word gale. Transporting an equality of
trailing-head counts then provides a machine with precisely the
head count required by finite-state predimension witnesses.
-/

@[expose] public section



namespace Agafonov
namespace MultiheadGambler

universe u v v' w w'
variable {α : Type u} {T : Type v} {Q : Type w}
variable {T' : Type v'} {Q' : Type w'} {k : ℕ}
variable [Fintype α] [Fintype T] [Fintype Q]
variable [Fintype T'] [Fintype Q']
/-- Conjugate positional and betting controls by equivalences. -/
def reindexControls (G : MultiheadGambler α T Q k)
    (eT : T ≃ T') (eQ : Q ≃ Q') :
    MultiheadGambler α T' Q' k where
  alphabet_card := G.alphabet_card
  nextPosition t := eT (G.nextPosition (eT.symm t))
  nextBet q v a := eQ (G.nextBet (eQ.symm q) v a)
  move t i := G.move (eT.symm t) i
  bet q a := G.bet (eQ.symm q) a
  bet_nonneg q a := G.bet_nonneg (eQ.symm q) a
  bet_sum q := G.bet_sum (eQ.symm q)
  startPosition := eT G.startPosition
  startBet := eQ G.startBet
  initialCapital := G.initialCapital
  initialCapital_nonneg := G.initialCapital_nonneg
/-- The positional state is transported by the first equivalence. -/
theorem reindexControls_positionState
    (G : MultiheadGambler α T Q k)
    (eT : T ≃ T') (eQ : Q ≃ Q') (n : ℕ) :
    (G.reindexControls eT eQ).positionState n =
      eT (G.positionState n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change
        eT (G.nextPosition
          (eT.symm ((G.reindexControls eT eQ).positionState n))) =
          eT (G.nextPosition (G.positionState n))
      rw [ih, eT.symm_apply_apply]
/-- Each trailing-head position is unchanged. -/
theorem reindexControls_position
    (G : MultiheadGambler α T Q k)
    (eT : T ≃ T') (eQ : Q ≃ Q')
    (n : ℕ) (i : Fin k) :
    (G.reindexControls eT eQ).position n i = G.position n i := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change
        (G.reindexControls eT eQ).position n i +
          (G.move
            (eT.symm ((G.reindexControls eT eQ).positionState n)) i).toNat =
          G.position n i + (G.move (G.positionState n) i).toNat
      rw [ih, reindexControls_positionState, eT.symm_apply_apply]
/-- The betting state after any stream prefix is transported by eQ. -/
theorem reindexControls_betState
    (G : MultiheadGambler α T Q k)
    (eT : T ≃ T') (eQ : Q ≃ Q')
    (x : ℕ → α) (n : ℕ) :
    (G.reindexControls eT eQ).betState x n =
      eQ (G.betState x n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change
        eQ (G.nextBet
          (eQ.symm ((G.reindexControls eT eQ).betState x n))
          (fun i => x ((G.reindexControls eT eQ).position n i))
          (x n)) =
          eQ (G.nextBet (G.betState x n)
            (fun i => x (G.position n i)) (x n))
      rw [ih, eQ.symm_apply_apply]
      have hread :
          (fun i : Fin k =>
            x ((G.reindexControls eT eQ).position n i)) =
            (fun i : Fin k => x (G.position n i)) := by
        funext i
        rw [reindexControls_position]
      rw [hread]
private theorem reindexControls_factor
    (G : MultiheadGambler α T Q k)
    (eT : T ≃ T') (eQ : Q ≃ Q') (q : Q) (a : α) :
    (G.reindexControls eT eQ).factor (eQ q) a = G.factor q a := by
  change
    (Fintype.card α : ℝ) * (G.bet (eQ.symm (eQ q)) a : ℝ) =
      (Fintype.card α : ℝ) * (G.bet q a : ℝ)
  rw [eQ.symm_apply_apply]
private theorem reindexControls_wordObservation
    (G : MultiheadGambler α T Q k)
    (eT : T ≃ T') (eQ : Q ≃ Q')
    (w : List α) (a : α) (i : Fin k) :
    (G.reindexControls eT eQ).wordObservation w a i =
      G.wordObservation w a i := by
  simp only [wordObservation, reindexControls_position]
/-- Finite-word betting states agree under the same equivalence. -/
theorem reindexControls_finiteBetState
    (G : MultiheadGambler α T Q k)
    (eT : T ≃ T') (eQ : Q ≃ Q') (w : List α) :
    (G.reindexControls eT eQ).finiteBetState w =
      eQ (G.finiteBetState w) := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
      rw [(G.reindexControls eT eQ).finiteBetState_snoc,
        G.finiteBetState_snoc]
      change
        eQ (G.nextBet
          (eQ.symm ((G.reindexControls eT eQ).finiteBetState w))
          (fun i => (G.reindexControls eT eQ).wordObservation w a i)
          a) =
          eQ (G.nextBet (G.finiteBetState w)
            (fun i => G.wordObservation w a i) a)
      rw [ih, eQ.symm_apply_apply]
      have hread :
          (fun i : Fin k =>
            (G.reindexControls eT eQ).wordObservation w a i) =
            (fun i : Fin k => G.wordObservation w a i) := by
        funext i
        exact reindexControls_wordObservation G eT eQ w a i
      rw [hread]
/-- Finite-word normalized capital is unchanged by reindexing. -/
theorem reindexControls_finiteNormalizedCapital
    (G : MultiheadGambler α T Q k)
    (eT : T ≃ T') (eQ : Q ≃ Q') (w : List α) :
    (G.reindexControls eT eQ).finiteNormalizedCapital w =
      G.finiteNormalizedCapital w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
      rw [(G.reindexControls eT eQ).finiteNormalizedCapital_snoc,
        G.finiteNormalizedCapital_snoc, ih,
        reindexControls_finiteBetState, reindexControls_factor]
/-- Arbitrary-initial-capital gales are preserved at every word. -/
theorem reindexControls_gale
    (G : MultiheadGambler α T Q k)
    (eT : T ≃ T') (eQ : Q ≃ Q')
    (c s : ℝ) (w : List α) :
    (G.reindexControls eT eQ).gale c s w = G.gale c s w := by
  unfold gale finiteCapital
  rw [reindexControls_finiteNormalizedCapital]
/-- Transport along equality of trailing-head counts. -/
def castTrailing {k k' : ℕ}
    (G : MultiheadGambler α T Q k) (hk : k = k') :
    MultiheadGambler α T Q k' := by
  cases hk
  exact G
/-- A count cast cannot alter a finite-word gale. -/
theorem castTrailing_gale {k k' : ℕ}
    (G : MultiheadGambler α T Q k) (hk : k = k')
    (c s : ℝ) (w : List α) :
    (G.castTrailing hk).gale c s w = G.gale c s w := by
  cases hk
  rfl
/-- Every finite-control machine admits nonempty Fin control spaces
with exactly the same gales. -/
theorem exists_finControls
    (G : MultiheadGambler α T Q k) :
    ∃ t q : ℕ, 0 < t ∧ 0 < q ∧
      ∃ H : MultiheadGambler α (Fin t) (Fin q) k,
        ∀ (c s : ℝ) (w : List α), H.gale c s w = G.gale c s w := by
  classical
  have : Nonempty T := ⟨G.startPosition⟩
  have : Nonempty Q := ⟨G.startBet⟩
  refine ⟨Fintype.card T, Fintype.card Q,
    Fintype.card_pos, Fintype.card_pos,
    G.reindexControls (Fintype.equivFin T) (Fintype.equivFin Q), ?_⟩
  intro c s w
  exact reindexControls_gale G
    (Fintype.equivFin T) (Fintype.equivFin Q) c s w
/-- The union product fits the positive ordinal-state convention and
the exact total-head count h₁+h₂-1. -/
theorem exists_reindexedUnionMachine
    {b h₁ h₂ t₁ t₂ q₁ q₂ : ℕ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (G₁ : MultiheadGambler (Fin b) (Fin t₁) (Fin q₁) (h₁ - 1))
    (G₂ : MultiheadGambler (Fin b) (Fin t₂) (Fin q₂) (h₂ - 1))
    (D : ℕ) (hD : 0 < D)
    (upd : Fin (D + 1) → ℚ → ℚ → Fin (D + 1))
    (j₀ : Fin (D + 1)) :
    ∃ t q : ℕ, 0 < t ∧ 0 < q ∧
      ∃ H : MultiheadGambler (Fin b) (Fin t) (Fin q)
          ((h₁ + h₂ - 1) - 1),
        ∀ (c s : ℝ) (w : List (Fin b)),
          H.gale c s w =
            (unionMachine G₁ G₂ D hD upd j₀).gale c s w := by
  have hk :
      (h₁ - 1) + (h₂ - 1) = (h₁ + h₂ - 1) - 1 := by
    omega
  obtain ⟨t, q, ht, hq, H, hH⟩ :=
    exists_finControls (unionMachine G₁ G₂ D hD upd j₀)
  refine ⟨t, q, ht, hq, H.castTrailing hk, ?_⟩
  intro c s w
  rw [castTrailing_gale]
  exact hH c s w
end MultiheadGambler
namespace Multihead
/-- A uniform success theorem for the union product transfers to
a single ordinal-state machine without changing either success mode. -/
theorem exists_unionGambler_of_shift
    {b h₁ h₂ t₁ t₂ q₁ q₂ : ℕ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (G₁ : MultiheadGambler (Fin b) (Fin t₁) (Fin q₁) (h₁ - 1))
    (G₂ : MultiheadGambler (Fin b) (Fin t₂) (Fin q₂) (h₂ - 1))
    (ε : ℝ) (D : ℕ) (hD : 0 < D)
    (upd : Fin (D + 1) → ℚ → ℚ → Fin (D + 1))
    (j₀ : Fin (D + 1))
    (hshift :
      ∀ (s : ℝ) (x : ℕ → Fin b) (c₁ c₂ : ℝ),
        0 ≤ c₁ → 0 ≤ c₂ →
        ((Success (G₁.gale c₁ s) x ∨ Success (G₂.gale c₂ s) x) →
          Success ((MultiheadGambler.unionMachine G₁ G₂ D hD upd j₀).gale
            1 (s + ε)) x) ∧
        ((StrongSuccess (G₁.gale c₁ s) x ∨
            StrongSuccess (G₂.gale c₂ s) x) →
          StrongSuccess
            ((MultiheadGambler.unionMachine G₁ G₂ D hD upd j₀).gale
              1 (s + ε)) x)) :
    ∃ t q : ℕ, 0 < t ∧ 0 < q ∧
      ∃ G : MultiheadGambler (Fin b) (Fin t) (Fin q)
          ((h₁ + h₂ - 1) - 1),
        ∀ (s : ℝ) (x : ℕ → Fin b) (c₁ c₂ : ℝ),
          0 ≤ c₁ → 0 ≤ c₂ →
          ((Success (G₁.gale c₁ s) x ∨ Success (G₂.gale c₂ s) x) →
            Success (G.gale 1 (s + ε)) x) ∧
          ((StrongSuccess (G₁.gale c₁ s) x ∨
              StrongSuccess (G₂.gale c₂ s) x) →
            StrongSuccess (G.gale 1 (s + ε)) x) := by
  obtain ⟨t, q, ht, hq, G, hG⟩ :=
    MultiheadGambler.exists_reindexedUnionMachine
      hh₁ hh₂ G₁ G₂ D hD upd j₀
  refine ⟨t, q, ht, hq, G, ?_⟩
  intro s x c₁ c₂ hc₁ hc₂
  have hEq :
      G.gale 1 (s + ε) =
        (MultiheadGambler.unionMachine G₁ G₂ D hD upd j₀).gale
          1 (s + ε) := by
    funext w
    exact hG 1 (s + ε) w
  rw [hEq]
  exact hshift s x c₁ c₂ hc₁ hc₂
end Multihead
end Agafonov
