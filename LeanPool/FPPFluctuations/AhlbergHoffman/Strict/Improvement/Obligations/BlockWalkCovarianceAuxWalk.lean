/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkCovarianceAuxMin

/-!
# Helpers for `blockWalk_covariance`: the walks of the columns under translation

Source: Part V, Sections 9.1, 9.4 and 9.5.

Translation (`AnyWalk.translate`) commutes with the operations that assemble the walks: the segment
of a corresponding
parametrized walk (`occSegment_corr`), the concatenation `append?`, `concatList`, `chainWalk`, and
the monadic list
traversal. For a grid world `w` with `Good` correspondences, the forward portion of `G`, the rows,
and the column walks of
`w` at the column `j + kb` are the translates of those of `Tg w` at the column `j`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.BlockWalkCovarianceAux

open AhlbergHoffman.Strict.Improvement.LinkLawTranslateAux
open AhlbergHoffman.Strict.Improvement.PrimaryBlockWalkLocalAux
open AhlbergHoffman.Strict.Improvement.CrossingCostLocalAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-! ### Segments and concatenations -/

/-- A segment of a corresponding parametrized walk is the translate of the segment. -/
theorem occSegment_corr {p q : ParametrizedWalk} {k i : ℤ} {z : ℤ × ℤ} (h : Corr p q k i z) (a b :
  ℤ) :
    occSegment p (a + k) (b + k) = (occSegment q a b).map (AnyWalk.translate z) := by
  by_cases hab : a ≤ b
  · have hab' : a + k ≤ b + k := by omega
    simp only [occSegment, hab, hab', ↓reduceDIte, Option.map_some]
    congr 1
    refine anyWalk_eq_translate z _ _ (h.1 a) (h.1 b) ?_
    simp only [SimpleGraph.Walk.support_copy, occWalk_support]
    have hk : (b + k - (a + k)).toNat = (b - a).toNat := by omega
    rw [hk, List.map_map]
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply]
    rw [show a + k + (j : ℤ) = a + (j : ℤ) + k by ring]
    exact h.1 _
  · have hab' : ¬ a + k ≤ b + k := by omega
    simp [occSegment, hab, hab']

theorem occSegment_corr_zero {p q : ParametrizedWalk} {i : ℤ} {z : ℤ × ℤ} (h : Corr p q 0 i z) (a b
  : ℤ) :
    occSegment p a b = (occSegment q a b).map (AnyWalk.translate z) := by
  simpa using occSegment_corr h a b

/-- Concatenation commutes with translation. -/
theorem append?_translate (z : ℤ × ℤ) (u v : AnyWalk) :
    (AnyWalk.translate z u).append? (AnyWalk.translate z v) = (u.append? v).map (AnyWalk.translate
      z) := by
  by_cases h : u.2.1 = v.1
  · have h' : (AnyWalk.translate z u).2.1 = (AnyWalk.translate z v).1 := by
      simp only [AnyWalk.translate]
      rw [h]
    have e1 : u.append? v = some ⟨u.1, v.2.1, u.2.2.append (v.2.2.copy h.symm rfl)⟩ := by
      simp only [AnyWalk.append?, h, ↓reduceDIte]
    have e2 : (AnyWalk.translate z u).append? (AnyWalk.translate z v) =
        some ⟨(AnyWalk.translate z u).1, (AnyWalk.translate z v).2.1,
          (AnyWalk.translate z u).2.2.append ((AnyWalk.translate z v).2.2.copy h'.symm rfl)⟩ := by
      simp only [AnyWalk.append?, h', ↓reduceDIte]
    rw [e1, e2, Option.map_some]
    congr 1
    refine anyWalk_eq_translate z _ _ rfl rfl ?_
    simp only [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_copy, translate_support,
      List.map_append, List.map_tail]
  · have h' : ¬ (AnyWalk.translate z u).2.1 = (AnyWalk.translate z v).1 := by
      simp only [AnyWalk.translate]
      intro hh
      exact h (add_right_cancel hh)
    simp [AnyWalk.append?, h, h']

/-- Concatenation of a list of walks commutes with translation. -/
theorem concatList_translate (z : ℤ × ℤ) :
    ∀ l : List AnyWalk, concatList (l.map (AnyWalk.translate z)) = (concatList l).map
      (AnyWalk.translate z)
  | [] => rfl
  | [w] => rfl
  | w :: v :: vs => by
    have ih := concatList_translate z (v :: vs)
    simp only [List.map_cons] at ih ⊢
    change (concatList (AnyWalk.translate z v :: vs.map (AnyWalk.translate z))).bind
        (fun c => (AnyWalk.translate z w).append? c) = (((concatList (v :: vs)).bind fun c =>
          w.append? c)).map _
    rw [ih]
    cases concatList (v :: vs) with
    | none => rfl
    | some c => exact append?_translate z w c

/-- The chain of the columns commutes with translation. -/
theorem chainWalk_translate (z : ℤ × ℤ) {fx fT : ℤ → Option AnyWalk} (t kb : ℤ)
    (h : ∀ i : ℤ, fx (i + kb) = (fT i).map (AnyWalk.translate z)) :
    ∀ k : ℕ, chainWalk fx (t + kb) k = (chainWalk fT t k).map (AnyWalk.translate z) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => exact h t
    | succ k =>
      change (chainWalk fx (t + kb) (k + 1)).bind (fun u => (fx (t + kb + ((k + 1 : ℕ) : ℤ))).bind
          fun v => u.append? v) = ((chainWalk fT t (k + 1)).bind (fun u => (fT (t + ((k + 1 : ℕ) :
            ℤ))).bind
          fun v => u.append? v)).map _
      rw [ih, show t + kb + ((k + 1 : ℕ) : ℤ) = (t + ((k + 1 : ℕ) : ℤ)) + kb by ring, h]
      cases chainWalk fT t (k + 1) with
      | none => rfl
      | some u =>
        cases fT (t + ((k + 1 : ℕ) : ℤ)) with
        | none => rfl
        | some v => exact append?_translate z u v

/-- The monadic traversal of a list commutes with an option map. -/
theorem mapM_map {α β γ : Type} (F : α → Option β) (G : α → Option γ) (ψ : β → γ)
    (h : ∀ a, G a = (F a).map ψ) : ∀ l : List α, l.mapM G = (l.mapM F).map (List.map ψ)
  | [] => by simp
  | a :: l => by
    rw [List.mapM_cons, List.mapM_cons, mapM_map F G ψ h l, h a]
    cases F a with
    | none => rfl
    | some b =>
      cases l.mapM F with
      | none => rfl
      | some bs => rfl

/-- The assembly of a row: the segment of the first wall, the crossing, the segment of the second
wall.
-/
noncomputable def rowAssemble (pj pj' : ParametrizedWalk) (wj wj' a a' : ℤ) (mid : AnyWalk) :
  Option AnyWalk :=
  (occSegment pj wj a).bind fun s₁ => (occSegment pj' a' wj').bind fun s₃ =>
    (s₁.append? mid).bind fun s => s.append? s₃

theorem rowAssemble_translate {p p' q q' : ParametrizedWalk} {i i' : ℤ} {z : ℤ × ℤ} (h : Corr p q 0
  i z)
    (h' : Corr p' q' 0 i' z) {wj wj' a a' b b' : ℤ} {mid mid' : AnyWalk} (ha : a = b) (ha' : a' =
      b')
    (hm : mid = AnyWalk.translate z mid') :
    rowAssemble p p' wj wj' a a' mid = (rowAssemble q q' wj wj' b b' mid').map (AnyWalk.translate
      z) := by
  subst ha ha' hm
  unfold rowAssemble
  rw [occSegment_corr_zero h, occSegment_corr_zero h']
  cases occSegment q wj a with
  | none => rfl
  | some s₁ =>
    cases occSegment q' a' wj' with
    | none => rfl
    | some s₃ =>
      simp only [Option.map_some, Option.bind_some]
      rw [append?_translate]
      cases s₁.append? mid' with
      | none => rfl
      | some s => simp only [Option.map_some, Option.bind_some]; exact append?_translate z s s₃

/-! ### The walk of a column in a grid world -/

/-- The forward portion of `G` between the nodes of the columns `j` and `j + 1`, read in a grid
world.
-/
noncomputable def cLong (π : RoadPair P g n) (φ : ℝ) (j : ℤ) (w : World π.U (Bool × ℤ)) : Option
  AnyWalk :=
  match gNode π φ j w, gNode π φ (j + 1) w with
  | some (gj, _), some (gj', _) => occSegment (copyWalk π (longRoad g n) w) gj gj'
  | _, _ => none

/-- The walk of the row `upper` of the column `j`, read in a grid world. -/
noncomputable def cRow (π : RoadPair P g n) (φ : ℝ) (j : ℤ) (upper : Bool) (w : World π.U (Bool ×
  ℤ)) :
    Option AnyWalk :=
  match gNode π φ j w, gNode π φ (j + 1) w, crossingMinimizer π φ j (primaryRow j upper) w with
  | some (_, wj), some (_, wj'), some t =>
      rowAssemble (copyWalk π (wall g n φ j) w) (copyWalk π (wall g n φ (j + 1)) w) wj wj' t.1 t.2.1
        ⟨_, _, t.2.2⟩
  | _, _, _ => none

/-- The walk chosen in the column `j`, read in a grid world. -/
noncomputable def cCol (π : RoadPair P g n) (φ : ℝ) (j : ℤ) (w : World π.U (Bool × ℤ)) : Option
  AnyWalk :=
  if gLong π φ j w ≤ min (gRow π φ j false w) (gRow π φ j true w) then cLong π φ j w
  else if gRow π φ j false w ≤ gRow π φ j true w then cRow π φ j false w
  else cRow π φ j true w

theorem longPortionWalk_eq_cLong (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (j : ℤ) (x : World π.U
  BlockLabel) :
    longPortionWalk π L φ j x = cLong π φ j (completionWorld π L .primary x) := rfl

theorem rowWalk_eq_cRow (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (j : ℤ) (u : Bool) (x : World π.U
  BlockLabel) :
    rowWalk π L φ j u x = cRow π φ j u (completionWorld π L .primary x) := by
  unfold rowWalk cRow
  have e0 : primaryNode π L φ j x = gNode π φ j (completionWorld π L .primary x) := rfl
  have e1 : primaryNode π L φ (j + 1) x = gNode π φ (j + 1) (completionWorld π L .primary x) := rfl
  rw [e0, e1]
  rcases gNode π φ j (completionWorld π L .primary x) with _ | ⟨a, b⟩ <;>
  rcases gNode π φ (j + 1) (completionWorld π L .primary x) with _ | ⟨a', b'⟩ <;>
  rcases crossingMinimizer π φ j (primaryRow j u) (completionWorld π L .primary x) with _ | t <;>
    rfl

theorem columnWalk_eq_cCol (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (j : ℤ) (x : World π.U BlockLabel) :
    columnWalk π L φ j x = cCol π φ j (completionWorld π L .primary x) := by
  unfold columnWalk cCol
  have h1 : longPrice π L φ j x = gLong π φ j (completionWorld π L .primary x) := rfl
  have h2 : ∀ u, rowPrice π L φ j u x = gRow π φ j u (completionWorld π L .primary x) := fun u =>
    rfl
  rw [h1, h2, h2, longPortionWalk_eq_cLong, rowWalk_eq_cRow, rowWalk_eq_cRow]

variable {π : RoadPair P g n} {φ : ℝ} {z : ℤ × ℤ} {kb kG : ℤ} {w : World π.U (Bool × ℤ)}

theorem cLong_translate (hz : toPlane z = (kb : ℝ) • ((n : ℝ) • directionA g)) (hg : Good π φ z kb
  kG w) (j : ℤ) :
    cLong π φ (j + kb) w = (cLong π φ j (Tg π z kb w)).map (AnyWalk.translate z) := by
  unfold cLong
  rw [gNode_translate hz hg j, gNode_translate_succ hz hg j]
  rcases h0 : gNode π φ j (Tg π z kb w) with _ | ⟨a, b⟩ <;>
    rcases h1 : gNode π φ (j + 1) (Tg π z kb w) with _ | ⟨a', b'⟩ <;>
    simp only [Option.map_some, Option.map_none]
  exact occSegment_corr hg.long.walk a a'

theorem cRow_translate (hz : toPlane z = (kb : ℝ) • ((n : ℝ) • directionA g)) (hg : Good π φ z kb
  kG w) (j : ℤ)
    (upper : Bool) :
    cRow π φ (j + kb) upper w = (cRow π φ j upper (Tg π z kb w)).map (AnyWalk.translate z) := by
  unfold cRow
  rw [gNode_translate hz hg j, gNode_translate_succ hz hg j, primaryRow_shift]
  rcases minimizer_translate hz hg j (primaryRow j upper) with ⟨hx, hT⟩ | ⟨t, t', hx, hT, e1, e2,
    e3⟩
  · rw [hx, hT]
    rcases h0 : gNode π φ j (Tg π z kb w) with _ | ⟨a, b⟩ <;>
      rcases h1 : gNode π φ (j + 1) (Tg π z kb w) with _ | ⟨a', b'⟩ <;>
      simp only [Option.map_some, Option.map_none]
  · rw [hx, hT]
    rcases h0 : gNode π φ j (Tg π z kb w) with _ | ⟨a, b⟩ <;>
      rcases h1 : gNode π φ (j + 1) (Tg π z kb w) with _ | ⟨a', b'⟩ <;>
      simp only [Option.map_some, Option.map_none]
    exact rowAssemble_translate (hg.walls j).walk (hg.wall_succ j).walk e1 e2 e3

theorem cCol_translate (hz : toPlane z = (kb : ℝ) • ((n : ℝ) • directionA g)) (hg : Good π φ z kb
  kG w) (j : ℤ) :
    cCol π φ (j + kb) w = (cCol π φ j (Tg π z kb w)).map (AnyWalk.translate z) := by
  unfold cCol
  rw [gLong_translate hz hg, gRow_translate hz hg, gRow_translate hz hg]
  split_ifs
  · exact cLong_translate hz hg j
  · exact cRow_translate hz hg j false
  · exact cRow_translate hz hg j true

end AhlbergHoffman.Strict.Improvement.BlockWalkCovarianceAux
