/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.FinalArgument

/-! Combine the weighted loss bound, stability and extension to colour the host graph. -/

@[expose] public section
namespace EN.Paper
open Stability Samplers Rounding Extension Finset
universe u

/-- Section 4. The uniform threshold is chosen before the host and the weights.
For an edgeless graph a palette of size zero suffices. -/
theorem colouring_of_loss (hFix : TruncatedSimplexFixedPoint.{u})
    (Λ ε : ℝ) (hΛ : 0 < Λ) (hε : 0 < ε) :
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.maxDegree ≤ D → WeightedLossBound G D Λ →
        ∃ b : ℕ, (b : ℝ) ≤ (Λ / 2 + ε) * (D : ℝ) ^ 2 ∧
          ∃ c : Edge G → Fin b, IsStrongEdgeColouring G c := by
  classical
  let K := Λ / 2 + ε / 2
  have hK : Λ / 2 < K := by unfold K; linarith only [hε]
  have hK₀ : 0 < K := (half_pos hΛ).trans hK
  obtain ⟨k, L, A, hk, hL, hA, hSampler⟩ := local_samplers_of_fixed_point hFix Λ K hΛ hK
  obtain ⟨N₀, hRound⟩ :=
    rounding.{u, 0} 2 K A (ε / 2) (by norm_num) hK₀ hA.le (half_pos hε) k L hk hL
  obtain ⟨d, hd⟩ := exists_nat_gt (max N₀ A)
  refine ⟨d, ?_⟩
  intro D hD V _ _ G _ hmax hLoss
  have hN : max N₀ A < (D : ℝ) := hd.trans_le (Nat.cast_le.mpr hD)
  have hDpos : 0 < D := Nat.cast_pos.mp (hA.trans ((le_max_right _ _).trans_lt hN))
  have hN₀ : N₀ ≤ (D : ℝ) ^ 2 := by
    have hp : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hDpos
    exact ((le_max_left N₀ A).trans hN.le).trans
      (by nlinarith only [hp, mul_nonneg (show (0 : ℝ) ≤ D by positivity) (sub_nonneg.mpr hp)])
  by_cases hEdge : Nonempty (Edge G)
  · let := hEdge
    obtain ⟨m, R, hAct, hMean⟩ := hSampler V G D hmax hDpos hLoss
    let X := conflictGraph G
    have hX : (X.maxDegree : ℝ) ≤ 2 * (D : ℝ) ^ 2 := by
      exact_mod_cast X.maxDegree_le_of_forall_degree_le (2 * D ^ 2)
        (conflictGraph_degree_le G D hmax)
    obtain ⟨b, hb, hcol⟩ := hRound ((D : ℝ) ^ 2) hN₀ (Edge G) X
      (Fin (m + 1) × Bool) R hX hAct hMean
    have he : K + ε / 2 = Λ / 2 + ε := by unfold K; ring
    rw [he] at hb
    obtain ⟨c, hc⟩ := hcol
    exact ⟨b, hb, fun e => c ⟨e, mem_univ e⟩,
      fun e f h => hc ⟨e, mem_univ e⟩ ⟨f, mem_univ f⟩ h⟩
  · exact ⟨0, by simp only [Nat.cast_zero]; positivity, fun e => (hEdge ⟨e⟩).elim,
      fun e _ _ => (hEdge ⟨e⟩).elim⟩

/-- Section 6, with no exceptional edge set in the statement. -/
theorem stability_no_region (ineq : MainInequality.{u})
    {V : Type u} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (D : ℕ) (hd : 10 ≤ D) (hmax : H.maxDegree ≤ D)
    (hnone : IsEmpty (NearlySaturatedRegion H D)) (w : Edge H → ℝ) (hw : ∀ e, 0 ≤ w e) :
    (∑ e, w e * loss H D w e) ≤
      (5 / 2 - stabilitySaving) * (D : ℝ) ^ 2 * W₂ H w :=
  stability H ineq D hd hmax univ (fun r _ _ => (hnone.false r).elim)
    w hw (fun e h => (h (mem_univ e)).elim)

/-- The saving in Section 7.6 beats the rounding loss once βD > 2. -/
theorem strict_palette (D : ℕ) (hD : 0 < D) (β : ℝ) (hβ : 2 < β * D) :
    ((5 / 2 - β)/2 + β/4) * (D : ℝ) ^ 2 < paletteSize D := by
  have hp : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  apply lt_of_lt_of_le _ (paletteSize_lower D)
  nlinarith only [mul_lt_mul_of_pos_right hβ hp]

/-- Apply Lemma 6.1 to every induced subgraph. Induced embeddings preserve
both the lower bounds on part sizes and the bounds on missing neighbours. -/
theorem induced_loss (h : MainInequality.{u})
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ) (hd : 10 ≤ D) (hm : G.maxDegree ≤ D)
    (hne : IsEmpty (NearlySaturatedRegion G D)) :
    WeightedLossBound G D (5 / 2 - stabilitySaving) := by
  classical
  intro S
  dsimp only
  exact stability_no_region h (G.induce S) D hd (induced_maxDegree_le G S D hm)
    ⟨fun r => hne.false (mapNearlySaturatedRegion (SimpleGraph.Embedding.induce (G := G) S) r)⟩

/-- Theorem 1.2, following Section 7.6. Work at a fixed upper degree bound
through the induction, even when the degree of the exterior is smaller. -/
theorem final_argument (hFix : TruncatedSimplexFixedPoint.{u})
    (ineq : MainInequality.{u}) : ErdosNesetrilLarge.{u} := by
  classical
  let β := stabilitySaving
  have hβ : 0 < β := by norm_num [β, stabilitySaving]
  have hΛ : 0 < 5 / 2 - β := by norm_num [β, stabilitySaving]
  obtain ⟨D₀, colour⟩ := colouring_of_loss hFix (5 / 2 - β) (β/4) hΛ (by positivity)
  obtain ⟨d, hd⟩ := exists_nat_gt (2 / β)
  refine ⟨max (max D₀ (10 ^ 12)) d, ?_⟩
  intro V _ G _
  dsimp only
  intro hD
  let D := G.maxDegree
  change max (max D₀ (10 ^ 12)) d ≤ D at hD
  obtain ⟨h₀, hmin⟩ := max_le_iff.mp (max_le_iff.mp hD).1
  have hp : 0 < D := by omega
  have hmul : 2 < β * D := by
    rw [mul_comm]
    exact (div_lt_iff₀ hβ).mp (hd.trans_le (Nat.cast_le.mpr (max_le_iff.mp hD).2))
  have enough := strict_palette D hp β hmul
  have all : ∀ n (W : Type u) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = n → H.maxDegree ≤ D →
        ∃ c : Edge H → Fin (paletteSize D), IsStrongEdgeColouring H c := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro W _ H _ hn hm
      let : DecidableEq W := Classical.decEq W
      by_cases hr : Nonempty (NearlySaturatedRegion H D)
      · obtain ⟨r⟩ := hr
        let S := initialExteriorSet H r
        have hlt : Fintype.card S < n := (initialExterior_card_lt H hp r).trans_le hn.le
        obtain ⟨c, hc⟩ := ih _ hlt S (H.induce S) rfl (induced_maxDegree_le H S D hm)
        obtain ⟨c', hc', _⟩ := extension_from_initial H r hmin hm c hc
        exact ⟨c', hc'⟩
      · have hl := induced_loss ineq H D (by omega) hm ⟨fun r => hr ⟨r⟩⟩
        obtain ⟨b, hb, c, hc⟩ := colour D h₀ W H hm hl
        have fits : b ≤ paletteSize D := Nat.cast_le.mp (hb.trans enough.le)
        exact ⟨fun e => Fin.castLE fits (c e), fun e f he eq =>
          hc e f he (Fin.ext (congrArg (fun z : Fin (paletteSize D) => z.val) eq))⟩
  exact all (Fintype.card V) V G rfl le_rfl

end EN.Paper
