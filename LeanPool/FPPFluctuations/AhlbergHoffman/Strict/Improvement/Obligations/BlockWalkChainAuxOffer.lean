/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkChainAuxPrimary

/-!
# Helpers for `blockWalk_chain`: the alternative path, geometry of the columns

Source: Part V, Section 9.3 (the alternative path), Part V, Section 9.3 ("These are physical forward
journeys").

In a master world `x` whose alternative completion `offer m c` is good (`OfferCtx`), the heights of
the occurrences on
the walls `W_j`, `l ≤ j < k`, entered and left by the successive minimizing crossings at the rows
`y_j = f_t(j)` are in
order (`ent i ≤ T1 j`, the nominal rise `s/4` of the rows exceeds twice `s/40`), the last wall is
entered `3 p s / 4`
below its node (`p = k - l ≥ 1`), and every traveled edge is retained by the alternative completion.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.BlockWalkChainAux

open WallStripAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- The good events of the alternative completion `offer m c`: the nodes `b_l, b_k` exist, the first
minimizing
crossings exist, the walls and `G` track their lines in the completion, and `G` agrees with its
  primary walk near the
two ends up to the index shift. -/
structure OfferCtx (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (c : Fin 4) (x : World π.U
BlockLabel) :
    Prop where
  small : (g.s : ℝ) < 1 / 10
  bigL : 10 ≤ L
  prim : PrimaryGood π L φ x
  nodeL : ∃ gl wl : ℤ, offerNode π L φ m c ((pairEnds L m c).1 + 1) x = some (gl, wl)
  nodeK : ∃ gk wk : ℤ, offerNode π L φ m c ((pairEnds L m c).2 - 1) x = some (gk, wk)
  minimizer : ∀ j r : ℤ, ∃ tr : CrossingTriple π φ j (completionWorld π L (.offer m c) x),
    crossingMinimizer π φ j r (completionWorld π L (.offer m c) x) = some tr
  long : LongOK π (completionWorld π L (.offer m c) x)
  wall : ∀ j : ℤ, WallOK π φ j (completionWorld π L (.offer m c) x)
  agree : ∀ e ∈ ({(pairEnds L m c).1, (pairEnds L m c).2} : Set ℤ), ∀ u : ℝ,
    (e : ℝ) - 2 ≤ (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.2 u →
    (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.2 u ≤ (e : ℝ) + 2 →
    (copyWalk π (longRoad g n) (completionWorld π L (.offer m c) x)).val.2 (u +
        longShift π L (.offer
    m c) e x) =
      (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.2 u ∧
    walkPoint (copyWalk π (longRoad g n) (completionWorld π L (.offer m c) x))
        (u + longShift π L (.offer m c) e x) =
      walkPoint (copyWalk π (longRoad g n) (completionWorld π L .primary x)) u

/-- The two cut indices of a pair are at least `12 L` apart. -/
theorem pairEnds_gap {L : ℕ} (hL : 0 < L) (m : ℤ) (p : Fin 4) :
    (pairEnds L m p).1 + 12 * (L : ℤ) ≤ (pairEnds L m p).2 := by
  have h₁ : (p.val / 2 : ℕ) ≤ 1 := by have := p.isLt; omega
  have h₂ : (0 : ℤ) ≤ ((p.val % 2 : ℕ) : ℤ) := by positivity
  have h₃ : ((p.val / 2 : ℕ) : ℤ) ≤ 1 := by exact_mod_cast h₁
  have h₄ : (0 : ℤ) < L := by exact_mod_cast hL
  have h₅ : (L : ℤ) * ((p.val / 2 : ℕ) : ℤ) ≤ L * 1 := mul_le_mul_of_nonneg_left h₃ h₄.le
  have h₆ : 0 ≤ (L : ℤ) * ((p.val % 2 : ℕ) : ℤ) := mul_nonneg h₄.le h₂
  unfold pairEnds blockLength blockShift
  simp only
  nlinarith

theorem offerRow_succ (g : RoadGeometry f) (t : ℤ) (x : ℝ) :
    offerRow g t (x + 1) = offerRow g t x + (g.s : ℝ) / 4 := by
  unfold offerRow; ring

/-! ### Concatenation of the successive wall segments and crossings -/

/-- `List.mapM` in `Option` over a list on which the function is given by `V`. -/
theorem mapM_eq_some_of {α β : Type} (F : α → Option β) (V : α → β) :
    ∀ l : List α, (∀ a ∈ l, F a = some (V a)) → l.mapM F = some (l.map V)
  | [], _ => by simp
  | a :: l, h => by
    have h1 : F a = some (V a) := h a (by simp)
    have h2 : l.mapM F = some (l.map V) := mapM_eq_some_of F V l (fun b hb => h b (by simp [hb]))
    simp [List.mapM_cons, h1, h2]

/-- The cast of the range list written in the list monad. -/
theorem range_cast_eq (N : ℕ) :
    (do let a ← List.range N; pure (a : ℤ) : List ℤ) = (List.range N).map (fun a : ℕ => (a : ℤ)) :=
    by
  simp only [bind_pure_comp]
  rfl

/-- The prefix `[G₁] ++ (W₀, Γ₀, …, W_{a-1}, Γ_{a-1})` concatenates when consecutive pieces join. -/
theorem prefix_spec (G1 : AnyWalk) (Wk Gk : ℕ → AnyWalk) (A : ℕ → ℤ × ℤ) (Pr : grid.Dart → Prop) (Nb
: ℕ)
    (h0 : G1.finish = A 0) (hG1 : ∀ d ∈ G1.2.2.darts, Pr d)
    (hW : ∀ a < Nb, (Wk a).start = A a) (hWG : ∀ a < Nb, (Wk a).finish = (Gk a).start)
    (hG : ∀ a < Nb, (Gk a).finish = A (a + 1))
    (hPW : ∀ a < Nb, ∀ d ∈ (Wk a).2.2.darts, Pr d) (hPG : ∀ a < Nb, ∀ d ∈ (Gk a).2.2.darts, Pr d) :
    ∀ N' ≤ Nb, ∃ w, concatList ([G1] ++ ((List.range N').map fun a => [Wk a, Gk a]).flatten) = some
    w ∧
      w.start = G1.start ∧ w.finish = A N' ∧ ∀ d ∈ w.2.2.darts, Pr d := by
  intro N'
  induction N' with
  | zero =>
    intro _
    exact ⟨G1, by simp [concatList], rfl, by simpa using h0, hG1⟩
  | succ N' ih =>
    intro hN
    obtain ⟨a, ha, has, haf, had⟩ := ih (by omega)
    obtain ⟨b, hb⟩ := append?_eq_some (u := Wk N') (v := Gk N') (hWG N' (by omega))
    have hcb : concatList [Wk N', Gk N'] = some b := by simpa [concatList] using hb
    have hjoin : a.finish = b.start := by
      rw [haf, (AnyWalk.append?_start_finish hb).1, hW N' (by omega)]
    obtain ⟨c, hc, hcs, hcf, hcd⟩ := concatList_append_some _ _ a b ha hcb hjoin
    refine ⟨c, ?_, ?_, ?_, ?_⟩
    · rw [List.range_succ, List.map_append, List.flatten_append, ← List.append_assoc]
      simpa using hc
    · rw [hcs, has]
    · rw [hcf, (AnyWalk.append?_start_finish hb).2, hG N' (by omega)]
    · intro d hd
      rcases hcd d hd with h | h
      · exact had d h
      · rcases append?_darts hb h with h' | h'
        · exact hPW N' (by omega) d h'
        · exact hPG N' (by omega) d h'

section

variable {π : RoadPair P g n} {L : ℕ} {φ : ℝ} {m : ℤ} {c : Fin 4} {x : World π.U BlockLabel}

/-- The node `b_j` of the alternative completion: common vertex, clock of `G` near `j`, height of
the wall near `0`.
-/
theorem offerNode_bounds (ctx : OfferCtx π L φ m c x) {j gj wj : ℤ}
    (h : offerNode π L φ m c j x = some (gj, wj)) :
    (copyWalk π (wall g n φ j) (completionWorld π L (.offer m c) x)).val.1 wj =
      (copyWalk π (longRoad g n) (completionWorld π L (.offer m c) x)).val.1 gj ∧
    |(copyWalk π (longRoad g n) (completionWorld π L (.offer m c) x)).val.2 (gj : ℝ) - j| ≤ 2 *
        tol g
    ∧
    |hgt π φ j (completionWorld π L (.offer m c) x) (wj : ℝ)| ≤ 2 * tol g :=
  node_bounds π φ j _ ctx.long (ctx.wall j) h

/-- At an end, the index shift carries the primary occurrence of `c_e` on `G` to the occurrence of
`G` in the alternative
completion with the same vertex and the same nominal clock. -/
theorem offer_end_shift (ctx : OfferCtx π L φ m c x) {e : ℤ}
    (he : e = (pairEnds L m c).1 ∨ e = (pairEnds L m c).2) {ge we : ℤ}
    (hn : primaryNode π L φ e x = some (ge, we)) :
    (copyWalk π (longRoad g n) (completionWorld π L (.offer m c) x)).val.1
        (ge + ⌊longShift π L (.offer m c) e x⌋) =
      (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.1 ge ∧
    (copyWalk π (longRoad g n) (completionWorld π L (.offer m c) x)).val.2
        ((ge + ⌊longShift π L (.offer m c) e x⌋ : ℤ) : ℝ) =
      (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.2 (ge : ℝ) := by
  obtain ⟨-, hb, -⟩ := primaryNode_bounds ctx.prim hn
  have h4 := tol_small ctx.small
  rw [abs_le] at hb
  have hmem : e ∈ ({(pairEnds L m c).1, (pairEnds L m c).2} : Set ℤ) := by
    rcases he with rfl | rfl <;> simp
  obtain ⟨h1, h2⟩ := ctx.agree e hmem (ge : ℝ)
    (by linarith [hb.1, tol_pos g]) (by linarith [hb.2, tol_pos g])
  exact shift_agree _ _ ge _ h1 h2

/-! ### The columns of the alternative path -/

/-- The entry occurrence on the wall `l + i`: the node `b_l` for `i = 0`, else the exit of the
previous crossing.
-/
def entI (T : (j : ℤ) → CrossingTriple π φ j (completionWorld π L (.offer m c) x)) (wl : ℤ) (i : ℤ)
: ℤ :=
  if i = 0 then wl else (T ((pairEnds L m c).1 + 1 + i - 1)).2.1

variable (T : (j : ℤ) → CrossingTriple π φ j (completionWorld π L (.offer m c) x))

/-- The heights at the two ends of the crossing `T j`. -/
theorem offer_crossing_heights (ctx : OfferCtx π L φ m c x)
    (hT : ∀ j, crossingMinimizer π φ j (offerRowIndex (pairEnds L m c).1 j) (completionWorld π L
    (.offer m c) x) =
      some (T j)) (j : ℤ) :
    |hgt π φ j (completionWorld π L (.offer m c) x) ((T j).1 : ℝ) + (g.s : ℝ) * j -
        offerRow g (pairEnds L m c).1 (j : ℝ)| ≤ (g.s : ℝ) / 40 ∧
    |hgt π φ (j + 1) (completionWorld π L (.offer m c) x) ((T j).2.1 : ℝ) + (g.s : ℝ) * ((j : ℝ) +
    1) -
        offerRow g (pairEnds L m c).1 (j : ℝ)| ≤ (g.s : ℝ) / 40 := by
  obtain ⟨-, hadm⟩ := crossingMinimizer_mem π φ j _ _ (hT j)
  have := crossing_endpoint_heights π φ j (offerRowIndex (pairEnds L m c).1 j) _ ctx.small (ctx.wall
  j)
    (ctx.wall (j + 1)) (T j) hadm
  rwa [rowHeight_offerRowIndex] at this

/-- The height at the exit of the crossing `T j`, on the wall `j' = j + 1`. -/
theorem offer_crossing_heights_exit (ctx : OfferCtx π L φ m c x)
    (hT : ∀ j, crossingMinimizer π φ j (offerRowIndex (pairEnds L m c).1 j) (completionWorld π L
    (.offer m c) x) =
      some (T j)) (j j' : ℤ) (hj' : j' = j + 1) :
    |hgt π φ j' (completionWorld π L (.offer m c) x) ((T j).2.1 : ℝ) + (g.s : ℝ) * (j' : ℝ) -
        offerRow g (pairEnds L m c).1 (j : ℝ)| ≤ (g.s : ℝ) / 40 := by
  subst hj'
  have := (offer_crossing_heights T ctx hT j).2
  push_cast
  exact this

/-- The height of the entry occurrence: `offerRow g t j - s j - s/4` within `s/40`. -/
theorem entI_height (ctx : OfferCtx π L φ m c x) {gl wl : ℤ}
    (hnl : offerNode π L φ m c ((pairEnds L m c).1 + 1) x = some (gl, wl))
    (hT : ∀ j, crossingMinimizer π φ j (offerRowIndex (pairEnds L m c).1 j) (completionWorld π L
    (.offer m c) x) =
      some (T j)) (i : ℤ) :
    |hgt π φ ((pairEnds L m c).1 + 1 + i) (completionWorld π L (.offer m c) x) (entI T wl i : ℝ) -
        (offerRow g (pairEnds L m c).1 (((pairEnds L m c).1 + 1 + i : ℤ) : ℝ) -
          (g.s : ℝ) * (((pairEnds L m c).1 + 1 + i : ℤ) : ℝ) - (g.s : ℝ) / 4)| ≤ (g.s : ℝ) / 40 :=
          by
  have hs0 := s_pos_real g
  by_cases hi : i = 0
  · subst hi
    obtain ⟨-, -, hb⟩ := offerNode_bounds ctx hnl
    unfold entI
    simp only [↓reduceIte, add_zero]
    rw [abs_le] at hb ⊢
    have ht : tol g = 3 * ((g.s : ℝ) / 1000) := rfl
    have e0 : offerRow g (pairEnds L m c).1 (((pairEnds L m c).1 + 1 : ℤ) : ℝ) -
        (g.s : ℝ) * (((pairEnds L m c).1 + 1 : ℤ) : ℝ) - (g.s : ℝ) / 4 = 0 := by
      unfold offerRow; push_cast; ring
    rw [e0]
    constructor <;> linarith [hb.1, hb.2]
  · unfold entI
    simp only [hi, ↓reduceIte]
    have := offer_crossing_heights_exit T ctx hT ((pairEnds L m c).1 + 1 + i - 1)
      ((pairEnds L m c).1 + 1 + i) (by ring)
    have e2 : offerRow g (pairEnds L m c).1 (((pairEnds L m c).1 + 1 + i : ℤ) : ℝ) =
        offerRow g (pairEnds L m c).1 (((pairEnds L m c).1 + 1 + i - 1 : ℤ) : ℝ) + (g.s : ℝ) / 4 :=
        by
      rw [← offerRow_succ]; congr 1; push_cast; ring
    rw [abs_le] at this ⊢
    constructor <;> linarith [this.1, this.2, e2]

/-- The entry occurrence is before the first occurrence of the crossing on the wall `l + i`: the
rise `s/4` of the rows
exceeds twice `s/40` (Part V, Section 9.3). -/
theorem entI_le (ctx : OfferCtx π L φ m c x) {gl wl : ℤ}
    (hnl : offerNode π L φ m c ((pairEnds L m c).1 + 1) x = some (gl, wl))
    (hT : ∀ j, crossingMinimizer π φ j (offerRowIndex (pairEnds L m c).1 j) (completionWorld π L
    (.offer m c) x) =
      some (T j)) (i : ℤ) :
    entI T wl i ≤ (T ((pairEnds L m c).1 + 1 + i)).1 := by
  have hs0 := s_pos_real g
  refine idx_le_of_hgt_lt π φ ((pairEnds L m c).1 + 1 + i) (completionWorld π L (.offer m c) x) ?_
  have h1 := entI_height T ctx hnl hT i
  have h2 := (offer_crossing_heights T ctx hT ((pairEnds L m c).1 + 1 + i)).1
  rw [abs_le] at h1 h2
  linarith [h1.1, h1.2, h2.1, h2.2]

/-- The edges of the wall segment of the column `l + i` are retained by the alternative completion.
-/
theorem entI_darts (ctx : OfferCtx π L φ m c x) {gl wl : ℤ}
    (hnl : offerNode π L φ m c ((pairEnds L m c).1 + 1) x = some (gl, wl))
    (hT : ∀ j, crossingMinimizer π φ j (offerRowIndex (pairEnds L m c).1 j) (completionWorld π L
    (.offer m c) x) =
      some (T j)) (i : ℤ) {W : AnyWalk}
    (hW : occSegment (copyWalk π (wall g n φ ((pairEnds L m c).1 + 1 + i)) (completionWorld π L
    (.offer m c) x))
      (entI T wl i) (T ((pairEnds L m c).1 + 1 + i)).1 = some W) :
    DartsIn (retainedEdges g n L (.offer m c)) W := by
  have hs0 := s_pos_real g
  have h1 := entI_height T ctx hnl hT i
  have h2 := (offer_crossing_heights T ctx hT ((pairEnds L m c).1 + 1 + i)).1
  rw [abs_le] at h1 h2
  exact wallSeg_dartsIn_offer_mid π φ _ _ L m c (ctx.wall _) ctx.small hW
    (by linarith [h1.1, h1.2]) (by linarith [h2.1, h2.2])

/-- The edges of the crossing `T j` are retained by the alternative completion. -/
theorem offer_crossing_darts (ctx : OfferCtx π L φ m c x)
    (hT : ∀ j, crossingMinimizer π φ j (offerRowIndex (pairEnds L m c).1 j) (completionWorld π L
    (.offer m c) x) =
      some (T j)) (j : ℤ) :
    DartsIn (retainedEdges g n L (.offer m c)) (⟨_, _, (T j).2.2⟩ : AnyWalk) := by
  obtain ⟨-, hadm⟩ := crossingMinimizer_mem π φ j _ _ (hT j)
  exact crossing_dartsIn_offer n φ j _ (T j).2.2 L m c hadm ctx.small (rowHeight_offerRowIndex g _
  j)

/-- The last wall is entered by the last crossing before its node `b_k` (Part V, Section 9.3: the
nominal gap at the last
wall is `3 p s / 4`). -/
theorem last_order (ctx : OfferCtx π L φ m c x) {gk wk : ℤ}
    (hnk : offerNode π L φ m c ((pairEnds L m c).2 - 1) x = some (gk, wk))
    (hT : ∀ j, crossingMinimizer π φ j (offerRowIndex (pairEnds L m c).1 j) (completionWorld π L
    (.offer m c) x) =
      some (T j)) :
    (T ((pairEnds L m c).2 - 1 - 1)).2.1 ≤ wk := by
  have hs0 := s_pos_real g
  refine idx_le_of_hgt_lt π φ ((pairEnds L m c).2 - 1) (completionWorld π L (.offer m c) x) ?_
  obtain ⟨-, -, hb⟩ := offerNode_bounds ctx hnk
  have h1 := offer_crossing_heights_exit T ctx hT ((pairEnds L m c).2 - 1 - 1) ((pairEnds L m c).2 -
  1) (by ring)
  have hgap := pairEnds_gap (L := L) (by have := ctx.bigL; omega) m c
  have hgap' : ((pairEnds L m c).1 : ℝ) + 12 * (L : ℝ) ≤ ((pairEnds L m c).2 : ℝ) := by
    exact_mod_cast hgap
  have hL : (10 : ℝ) ≤ L := by exact_mod_cast ctx.bigL
  rw [abs_le] at h1 hb
  have ht : tol g = 3 * ((g.s : ℝ) / 1000) := rfl
  have e1 : offerRow g (pairEnds L m c).1 (((pairEnds L m c).2 - 1 - 1 : ℤ) : ℝ) -
      (g.s : ℝ) * (((pairEnds L m c).2 - 1 : ℤ) : ℝ) =
      -(3 / 4) * (g.s : ℝ) * (((pairEnds L m c).2 : ℝ) - ((pairEnds L m c).1 : ℝ) - 2) := by
    unfold offerRow; push_cast; ring
  have hp : (118 : ℝ) ≤ ((pairEnds L m c).2 : ℝ) - ((pairEnds L m c).1 : ℝ) - 2 := by linarith
  have := mul_nonneg hs0.le (sub_nonneg.2 hp)
  rw [ht] at hb
  nlinarith [h1.1, h1.2, hb.1, hb.2]

/-- The last wall segment is retained by the alternative completion (end window of `u'`). -/
theorem last_darts (ctx : OfferCtx π L φ m c x) {a b : ℤ} {W : AnyWalk}
    (hW : occSegment (copyWalk π (wall g n φ ((pairEnds L m c).2 - 1)) (completionWorld π L (.offer
    m c) x)) a b =
      some W) :
    DartsIn (retainedEdges g n L (.offer m c)) W := by
  refine wallSeg_dartsIn_offer_end π φ _ _ L m c (ctx.wall _) hW (e := (pairEnds L m c).2) (Or.inr
  rfl) ?_
  have hL : (10 : ℝ) ≤ L := by exact_mod_cast ctx.bigL
  have h4 := tol_small ctx.small
  have e : (((pairEnds L m c).2 - 1 : ℤ) : ℝ) - ((pairEnds L m c).2 : ℤ) = -1 := by
    push_cast; ring
  have : |(((pairEnds L m c).2 - 1 : ℤ) : ℝ) - ((pairEnds L m c).2 : ℤ)| = 1 := by
    rw [e]; simp
  rw [this]
  linarith [tol_pos g]

/-- The first portion of `G`, from `c_t` to `b_l`, in the alternative completion. -/
theorem g1_facts (ctx : OfferCtx π L φ m c x) {gt wt gl wl : ℤ}
    (hnt : primaryNode π L φ (pairEnds L m c).1 x = some (gt, wt))
    (hnl : offerNode π L φ m c ((pairEnds L m c).1 + 1) x = some (gl, wl)) :
    gt + ⌊longShift π L (.offer m c) (pairEnds L m c).1 x⌋ ≤ gl ∧
    ∀ {W : AnyWalk},
      occSegment (copyWalk π (longRoad g n) (completionWorld π L (.offer m c) x))
        (gt + ⌊longShift π L (.offer m c) (pairEnds L m c).1 x⌋) gl = some W →
      DartsIn (retainedEdges g n L (.offer m c)) W := by
  obtain ⟨-, hc⟩ := offer_end_shift ctx (Or.inl rfl) hnt
  obtain ⟨-, hP, -⟩ := primaryNode_bounds ctx.prim hnt
  obtain ⟨-, hO, -⟩ := offerNode_bounds ctx hnl
  have h4 := tol_small ctx.small
  have hL : (10 : ℝ) ≤ L := by exact_mod_cast ctx.bigL
  rw [abs_le] at hP hO
  push_cast at hO
  refine ⟨idx_le_of_clock_lt π (completionWorld π L (.offer m c) x) ?_, fun hW => ?_⟩
  · rw [hc]; linarith [hP.2, hO.1, tol_pos g]
  · exact longSeg_dartsIn_offer_end π _ L m c ctx.long hW (e := (pairEnds L m c).1) (Or.inl rfl)
      (by rw [hc]; linarith [hP.1, tol_pos g]) (by linarith [hO.2, tol_pos g])

/-- The last portion of `G`, from `b_k` to `c_{u'}`, in the alternative completion. -/
theorem g2_facts (ctx : OfferCtx π L φ m c x) {gu wu gk wk : ℤ}
    (hnu : primaryNode π L φ (pairEnds L m c).2 x = some (gu, wu))
    (hnk : offerNode π L φ m c ((pairEnds L m c).2 - 1) x = some (gk, wk)) :
    gk ≤ gu + ⌊longShift π L (.offer m c) (pairEnds L m c).2 x⌋ ∧
    ∀ {W : AnyWalk},
      occSegment (copyWalk π (longRoad g n) (completionWorld π L (.offer m c) x)) gk
        (gu + ⌊longShift π L (.offer m c) (pairEnds L m c).2 x⌋) = some W →
      DartsIn (retainedEdges g n L (.offer m c)) W := by
  obtain ⟨-, hc⟩ := offer_end_shift ctx (Or.inr rfl) hnu
  obtain ⟨-, hP, -⟩ := primaryNode_bounds ctx.prim hnu
  obtain ⟨-, hO, -⟩ := offerNode_bounds ctx hnk
  have h4 := tol_small ctx.small
  have hL : (10 : ℝ) ≤ L := by exact_mod_cast ctx.bigL
  rw [abs_le] at hP hO
  push_cast at hO
  refine ⟨idx_le_of_clock_lt π (completionWorld π L (.offer m c) x) ?_, fun hW => ?_⟩
  · rw [hc]; linarith [hP.1, hO.2, tol_pos g]
  · exact longSeg_dartsIn_offer_end π _ L m c ctx.long hW (e := (pairEnds L m c).2) (Or.inr rfl)
      (by linarith [hO.1, tol_pos g]) (by rw [hc]; linarith [hP.2, tol_pos g])

/-- The alternative block walk exists, joins the selected primary nodes and travels retained edges.
-/
theorem offerBlockWalk_spec (ctx : OfferCtx π L φ m c x) :
    ∃ w, offerBlockWalk π L φ m c x = some w ∧
      w.start = (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.1
        (nodeG π L φ x (pairEnds L m c).1) ∧
      w.finish = (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.1
        (nodeG π L φ x (pairEnds L m c).2) ∧
      DartsIn (retainedEdges g n L (.offer m c)) w ∧ 1 ≤ w.length := by
  obtain ⟨gt, wt, hnt⟩ := ctx.prim.node (pairEnds L m c).1
  obtain ⟨gu, wu, hnu⟩ := ctx.prim.node (pairEnds L m c).2
  obtain ⟨gl, wl, hnl⟩ := ctx.nodeL
  obtain ⟨gk, wk, hnk⟩ := ctx.nodeK
  choose T hT using fun j => ctx.minimizer j (offerRowIndex (pairEnds L m c).1 j)
  obtain ⟨hlt1, hd1⟩ := g1_facts ctx hnt hnl
  obtain ⟨hlt2, hd2⟩ := g2_facts ctx hnu hnk
  obtain ⟨G1, hG1⟩ : ∃ G1 : AnyWalk, occSegment (copyWalk π (longRoad g n) (completionWorld π L
  (.offer m c) x))
      (gt + ⌊longShift π L (.offer m c) (pairEnds L m c).1 x⌋) gl = some G1 := by
    obtain ⟨w, hw⟩ := occSegment_eq_some _ hlt1
    exact ⟨_, hw⟩
  obtain ⟨G2, hG2⟩ : ∃ G2 : AnyWalk, occSegment (copyWalk π (longRoad g n) (completionWorld π L
  (.offer m c) x))
      gk (gu + ⌊longShift π L (.offer m c) (pairEnds L m c).2 x⌋) = some G2 := by
    obtain ⟨w, hw⟩ := occSegment_eq_some _ hlt2
    exact ⟨_, hw⟩
  have hG1ss := occSegment_start_finish _ hG1
  have hG2ss := occSegment_start_finish _ hG2
  have hWex : ∀ i : ℤ, ∃ W : AnyWalk, occSegment (copyWalk π (wall g n φ ((pairEnds L m c).1 + 1 +
  i))
      (completionWorld π L (.offer m c) x)) (entI T wl i) (T ((pairEnds L m c).1 + 1 + i)).1 = some
      W := by
    intro i
    obtain ⟨w, hw⟩ := occSegment_eq_some _ (entI_le T ctx hnl hT i)
    exact ⟨_, hw⟩
  choose W hW using hWex
  obtain ⟨Wl, hWl⟩ : ∃ Wl : AnyWalk, occSegment (copyWalk π (wall g n φ ((pairEnds L m c).2 - 1))
      (completionWorld π L (.offer m c) x)) (T ((pairEnds L m c).2 - 1 - 1)).2.1 wk = some Wl := by
    obtain ⟨w, hw⟩ := occSegment_eq_some _ (last_order T ctx hnk hT)
    exact ⟨_, hw⟩
  unfold offerBlockWalk
  rw [hnt, hnu, hnl, hnk]
  dsimp only
  rw [hG1, hG2]
  simp only [Option.bind_some]
  rw [mapM_eq_some_of _ (fun i : ℤ => [W i, (⟨_, _, (T ((pairEnds L m c).1 + 1 + i)).2.2⟩ :
  AnyWalk)])]
  · simp only [Option.bind_some]
    rw [hT]
    simp only [Option.bind_some]
    rw [hWl]
    simp only [Option.bind_some]
    rw [range_cast_eq, List.map_map]
    -- the data of the pieces
    have hgap := pairEnds_gap (L := L) (by have := ctx.bigL; omega) m c
    have hL10 := ctx.bigL
    have hN : (((((pairEnds L m c).2 - 1 - ((pairEnds L m c).1 + 1)).toNat : ℕ)) : ℤ) =
        (pairEnds L m c).2 - 1 - ((pairEnds L m c).1 + 1) := Int.toNat_of_nonneg (by omega)
    set N := ((pairEnds L m c).2 - 1 - ((pairEnds L m c).1 + 1)).toNat with hNdef
    have hJ : ∀ J J' : ℤ, J = J' → (T J).2.1 = (T J').2.1 := by
      rintro J J' rfl; rfl
    obtain ⟨hvl, -, -⟩ := offerNode_bounds ctx hnl
    obtain ⟨hvk, -, -⟩ := offerNode_bounds ctx hnk
    have hpre := prefix_spec G1 (fun a => W (a : ℤ))
      (fun a => (⟨_, _, (T ((pairEnds L m c).1 + 1 + (a : ℤ))).2.2⟩ : AnyWalk))
      (fun a => (copyWalk π (wall g n φ ((pairEnds L m c).1 + 1 + (a : ℤ)))
        (completionWorld π L (.offer m c) x)).val.1 (entI T wl (a : ℤ)))
      (fun d => (⟨d.edge, d.edge_mem⟩ : Edge) ∈ retainedEdges g n L (.offer m c)) N
      (by
        have e0 : entI T wl ((0 : ℕ) : ℤ) = wl := by simp [entI]
        change G1.finish = (copyWalk π (wall g n φ ((pairEnds L m c).1 + 1 + ((0 : ℕ) : ℤ)))
          (completionWorld π L (.offer m c) x)).val.1 (entI T wl ((0 : ℕ) : ℤ))
        rw [e0]
        simp only [Nat.cast_zero, add_zero]
        rw [hG1ss.2]
        exact hvl.symm)
      (hd1 hG1)
      (fun a _ => (occSegment_start_finish _ (hW (a : ℤ))).1)
      (fun a _ => (occSegment_start_finish _ (hW (a : ℤ))).2)
      (fun a _ => by
        have e1 : entI T wl (((a + 1 : ℕ)) : ℤ) = (T ((pairEnds L m c).1 + 1 + (a : ℤ))).2.1 := by
          have hne : ((a + 1 : ℕ) : ℤ) ≠ 0 := by omega
          unfold entI
          simp only [hne, ↓reduceIte]
          exact hJ _ _ (by push_cast; ring)
        have e2 : (pairEnds L m c).1 + 1 + (((a + 1 : ℕ)) : ℤ) = (pairEnds L m c).1 + 1 + (a : ℤ) +
        1 := by
          push_cast; ring
        change (copyWalk π (gridRoad g n φ (true, (pairEnds L m c).1 + 1 + (a : ℤ) + 1))
          (completionWorld π L (.offer m c) x)).val.1 (T ((pairEnds L m c).1 + 1 + (a : ℤ))).2.1 =
          (copyWalk π (wall g n φ ((pairEnds L m c).1 + 1 + (((a + 1 : ℕ)) : ℤ)))
            (completionWorld π L (.offer m c) x)).val.1 (entI T wl (((a + 1 : ℕ)) : ℤ))
        rw [e1, e2]
        rfl)
      (fun a _ => entI_darts T ctx hnl hT (a : ℤ) (hW (a : ℤ)))
      (fun a _ => offer_crossing_darts T ctx hT _) N le_rfl
    obtain ⟨w₁, hw₁, hs₁, hf₁, hd₁⟩ := hpre
    have hf₁' : w₁.finish = (copyWalk π (wall g n φ ((pairEnds L m c).1 + 1 + (N : ℤ)))
        (completionWorld π L (.offer m c) x)).val.1 (entI T wl (N : ℤ)) := hf₁
    have e3 : (pairEnds L m c).1 + 1 + (N : ℤ) = (pairEnds L m c).2 - 1 := by omega
    have e4 : entI T wl (N : ℤ) = (T ((pairEnds L m c).2 - 1 - 1)).2.1 := by
      have hne : (N : ℤ) ≠ 0 := by omega
      unfold entI
      simp only [hne, ↓reduceIte]
      exact hJ _ _ (by omega)
    rw [e3, e4] at hf₁'
    have hjoin2 : Wl.finish = G2.start := by
      rw [(occSegment_start_finish _ hWl).2, hG2ss.1]
      exact hvk
    obtain ⟨b₂, hb₂⟩ := append?_eq_some (u := Wl) (v := G2) hjoin2
    have hcb₂ : concatList [Wl, G2] = some b₂ := by simpa [concatList] using hb₂
    have hjoin3 : w₁.finish = b₂.start := by
      rw [hf₁', (AnyWalk.append?_start_finish hb₂).1, (occSegment_start_finish _ hWl).1]
    obtain ⟨cc, hcc, hccs, hccf, hccd⟩ := concatList_append_some _ _ w₁ b₂ hw₁ hcb₂ hjoin3
    have hstart : cc.start = (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.1
        (nodeG π L φ x (pairEnds L m c).1) := by
      rw [hccs, hs₁, hG1ss.1, (offer_end_shift ctx (Or.inl rfl) hnt).1, nodeG_eq hnt]
    have hfinish : cc.finish = (copyWalk π (longRoad g n) (completionWorld π L .primary x)).val.1
        (nodeG π L φ x (pairEnds L m c).2) := by
      rw [hccf, (AnyWalk.append?_start_finish hb₂).2, hG2ss.2, (offer_end_shift ctx (Or.inr rfl)
      hnu).1,
        nodeG_eq hnu]
    refine ⟨cc, hcc, hstart, hfinish, ?_, ?_⟩
    · intro d hd
      rcases hccd d hd with h | h
      · exact hd₁ d h
      · rcases append?_darts hb₂ h with h' | h'
        · exact last_darts ctx hWl d h'
        · exact hd2 hG2 d h'
    · by_contra hlen
      have h0 : cc.length = 0 := by omega
      have heq := AnyWalk.start_eq_finish_of_length_eq_zero h0
      rw [hstart, hfinish] at heq
      have a := nodeVertex_xi1 ctx.prim (pairEnds L m c).1
      have b := nodeVertex_xi1 ctx.prim (pairEnds L m c).2
      rw [heq] at a
      have h10 := tol_small ctx.small
      have hgap' : ((pairEnds L m c).1 : ℝ) + 12 * (L : ℝ) ≤ ((pairEnds L m c).2 : ℝ) := by
        exact_mod_cast hgap
      have hL : (10 : ℝ) ≤ L := by exact_mod_cast hL10
      rw [abs_le] at a b
      linarith [a.1, a.2, b.1, b.2, tol_pos g]
  · intro a _
    rw [hT ((pairEnds L m c).1 + 1 + a)]
    simp only [Option.bind_some]
    have hent : (if a = 0 then some wl else Option.map (fun tp => tp.snd.fst)
        (crossingMinimizer π φ ((pairEnds L m c).1 + 1 + a - 1)
          (offerRowIndex (pairEnds L m c).1 ((pairEnds L m c).1 + 1 + a - 1))
          (completionWorld π L (.offer m c) x))) = some (entI T wl a) := by
      unfold entI
      split_ifs with h
      · rfl
      · rw [hT]; rfl
    rw [hent]
    simp only [Option.bind_some]
    rw [hW a]
    rfl

end

end AhlbergHoffman.Strict.Improvement.BlockWalkChainAux
