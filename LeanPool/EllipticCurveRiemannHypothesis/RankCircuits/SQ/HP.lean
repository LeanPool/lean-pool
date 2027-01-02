/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.HPRows

/-! # Averaged dimension of constraint spaces -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.HP

open Growth NSA Tally HX

open HX.Obj

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {I : NSA.Obj.{0}} {V : C.Obj}

open scoped Classical in
/-- Tokens: column, row, history; also trivial alternatives. -/
@[internal] def Token (G : Scale) (I : NSA.Obj.{0}) : NSA.Obj.{0} :=
  fixed Bool ×ᵢ fixed Bool ×ᵢ D G ×ᵢ D G ×ᵢ Hist G I

open scoped Classical in
attribute [local instance] prod_ne

open scoped Classical in
instance [Nonempty I] : Nonempty (Token G I) := by
  unfold Token; infer_instance

open scoped Classical in
instance [HFinite I] : HFinite (Token G I) := by
  unfold Token; infer_instance

open scoped Classical in
/-- Menu of candidate masks. -/
def mask (A : I → V.Sub) (t : Token G I) : V.Sub :=
  let rest := isnd (isnd t)
  if ifst t = std true then ⊤
  else if ifst (isnd t) = std true then ⊥
  else response A ⊤ (ifst rest) (ifst (isnd rest)) (isnd (isnd rest))

open scoped Classical in
@[legal] theorem legal_mask : Legal (@mask G _ C) := by unfold mask; legal

open scoped Classical in
theorem has_top [Nonempty I] (A : I → V.Sub) : ∃ t, mask A t = ⊤ := by
  exact ⟨ipair (std true) Classical.ofNonempty, by simp [mask]⟩

open scoped Classical in
theorem has_bot [Nonempty I] (A : I → V.Sub) : ∃ t, mask A t = ⊥ := by
  exact ⟨ipair (std false) (ipair (std true) Classical.ofNonempty), by simp [mask]⟩

open scoped Classical in
theorem has_response (A : I → V.Sub) (d k : D G) (h : Hist G I) :
    ∃ t, mask A t = response A ⊤ d k h := by
  exact ⟨ipair (std false) (ipair (std false) (ipair d (ipair k h))), by simp [mask]⟩

section

variable [HFinite I] [Nonempty I]

open scoped Classical in
/-- Cost from leak outside the sample subspace. -/
def cost (A : I → V.Sub) (U : V.Sub) : G.R :=
  avg fun i => U.leak (A i)

open scoped Classical in
/-- Parametric objective. -/
def score (A : I → V.Sub) (θ : G.R) (U : V.Sub) :=
  θ * U.dim - cost A U

open scoped Classical in
/-- The average over histories of the dimension of `K A U d k h`. -/
def P (A : I → V.Sub) (U : V.Sub) (d k : D G) : G.R :=
  avg fun h => (K A U d k h).dim

open scoped Classical in
/-- The average over histories of the dimension of the residual `residual A U d k h`. -/
def Q (A : I → V.Sub) (U : V.Sub) (d k : D G) : G.R :=
  avg fun h => (residual A U d k h).dim

end

variable [Testable I] [Testable (Hist G I)]

open scoped Classical in
instance : Testable (Token G I) := by
  have : Testable (fixed Bool) := by infer_instance
  unfold Token; infer_instance

omit [Testable (Hist G I)] in
open scoped Classical in
@[legal] theorem legal_cost : Legal (@cost G _ C I) := by unfold cost; legal
omit [Testable (Hist G I)] in
open scoped Classical in
@[legal] theorem legal_score : Legal (@score G _ C I) := by unfold score; legal
omit [Testable I] in
open scoped Classical in
@[legal] theorem legal_P : Legal (@P G _ C I) := by unfold P; legal
omit [Testable I] in
open scoped Classical in
@[legal] theorem legal_Q : Legal (@Q G _ C I) := by unfold Q; legal

variable [HFinite I] [Nonempty I]
variable (A : I → V.Sub) (U : V.Sub)

omit [Testable I] in
open scoped Classical in
theorem P_init (hA : Legal A) (d : D G) :
    P A U d (first G) = pos d * U.dim := by
  unfold P
  focus_sum
  intro h
  rw [K_init,cols_dim]

omit [Testable I] in
open scoped Classical in
theorem P_col (hA : Legal A) (d d' k : D G) (s : Step d d') :
    2 * Q A U d' k ≤ P A U d' k + Q A U d k := by
  have he : Function.Involutive (@flipBit G I d k) := flipBit_flipBit d k
  have e : Q A U d' k +
      avg (fun h => (residual A U d' k (flipBit d k h)).dim) ≤
      P A U d' k + Q A U d k := by
    unfold Q P
    focus_sum
    exact col_ineq A U s k
  rw [avg_bij (fun h => (residual A U d' k h).dim) _ he.bijective] at e
  rw [two_mul]; exact e

open scoped Classical in
/-- Expected loss when adding a constraint, resampling that row's
sample independently in the loss expression. -/
theorem P_row (hA : Legal A) (d k k' : D G) (s : Step k k') :
    P A U d k - P A U d k' =
    avg (fun h => cost A (response A U d k h)) := by
  calc
    _ = avg (fun h => (response A U d k h).leak (A (draw h k))) := by
      unfold P
      focus_sum
      exact fun h => row_eq A U d s h hA
    _ = _ := avg_refresh (fun h => draw h k) (write k) (draw_write k) (write_undo k)
      (fun h i => (response A U d k h).leak (A i))
      (fun h i => by rw [response_write])

omit [Testable (Hist G I)] in
open scoped Classical in
theorem cost_mono (hA : Legal A) {U U' : V.Sub} (h : U ≤ U') :
    cost A U ≤ cost A U' := by
  unfold cost
  focus_sum
  exact fun _ => Sub.leak_mono_left h _

open scoped Classical in
/-- Lower bound: restrict the solution variables to U and count
cost for each row by monotonicity. -/
theorem P_lower (hA : Legal A) (d k : D G) :
    pos d * U.dim - pos k * cost A U ≤ P A ⊤ d k := by
  have mono : P A U d k ≤ P A ⊤ d k := by
    unfold P
    focus_sum
    exact fun h => Sub.dim_mono (K_mono A le_top d k h)
  have start : P A U d (first G) + pos (first G) * cost A U =
      pos d * U.dim := by rw [P_init A U hA, pos_first]; simp
  suffices pos d * U.dim ≤ P A U d k + pos k * cost A U by cash only [this, mono]
  rw [← start]
  refine first_le (fun j => P A U d j + pos j * cost A U) ?_ k
  intro a b s
  have le : P A U d a - P A U d b ≤ cost A U := by
    rw [P_row A U hA d a b s]
    focus_sum
    exact fun h => cost_mono A hA (response_le ..)
  cash only [le,s.pos_eq]

open scoped Classical in
theorem pair (hA : Legal A) {θ F : G.R} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hF : ∀ t, score A θ (mask A t) ≤ F) :
    Pair θ F V.dim (P A ⊤) (Q A ⊤) where
  legalP := by legal
  legalQ := by legal
  theta_nonneg := hθ
  theta_le_one := hθ'
  init d := P_init A ⊤ hA d
  le d k := by
    unfold P Q
    focus_sum
    exact fun _ => Sub.dim_mono inf_le_left
  row d k k' s := by
    suffices P A ⊤ d k - avg (fun h => cost A (response A ⊤ d k h)) ≤
        (1-θ) * P A ⊤ d k + θ * Q A ⊤ d k + F by
      cash only [this, P_row A ⊤ hA d k k' s]
    unfold P Q
    focus_sum
    intro h
    obtain ⟨t,ht⟩ := has_response A d k h
    specialize hF t
    rw [ht,score] at hF
    cash only [hF, residual_dim A ⊤ d k h]
  col := P_col A ⊤ hA

omit [Testable (Hist G I)] in
open scoped Classical in
theorem score_bot (hA : Legal A) {θ : G.R} (h : θ ≤ 0) :
    score A θ U ≤ score A θ ⊥ := by
  unfold score
  cash only [h,Sub.dim_mono (bot_le (a := U)),cost_mono A hA (bot_le (a := U))]

omit [Testable (Hist G I)] in
open scoped Classical in
theorem score_top (hA : Legal A) {θ : G.R} (h : 1 ≤ θ) :
    score A θ U ≤ score A θ ⊤ := by
  unfold score cost
  focus_sum
  intro i
  rw [Sub.top_leak,Sub.dim_top]
  cash only [h,U.dim_le,U.dim_le_add_leak (A i)]

open scoped Classical in
/-- HP mask lemma. -/
theorem hit (hA : Legal A) (θ : G.R) :
    ∃ t : Token G I, ∀ U : V.Sub,
      score A θ U ≤ score A θ (mask A t) + error V.dim := by
  have he : 0 ≤ error V.dim := by
    cash only [V.dim_nonneg,one_le_size G] unfold [error]
  rcases le_total θ 0 with h | h
  · obtain ⟨t,ht⟩ := has_bot A
    exact ⟨t, fun U => by rw [ht]; cash only [he,score_bot A U hA h]⟩
  rcases le_total 1 θ with h' | h'
  · obtain ⟨t,ht⟩ := has_top A
    exact ⟨t, fun U => by rw [ht]; cash only [he,score_top A U hA h']⟩
  obtain ⟨t,ht⟩ := Legal.exists_max (f := fun t => score A θ (mask A t)) (by legal)
  refine ⟨t, fun U => (pair A hA h h' ht).compare U.dim (cost A U)
    U.dim_nonneg U.dim_le (P_lower A U hA)⟩

end OAI.NumberTheory.RankCircuits.SQ.HP
