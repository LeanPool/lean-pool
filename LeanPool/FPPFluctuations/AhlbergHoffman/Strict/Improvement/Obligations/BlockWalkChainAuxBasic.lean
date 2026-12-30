/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.BlockWalk
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingMinimizerSpecAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingVertexSpecAux
public import Mathlib.Order.Int.ConditionallyCompleteOrder

/-!
# Helpers for `blockWalk_chain`: concatenation of walks, segments, canonical choices

Deterministic, combinatorial facts about the walks of `Core/BlockWalk.lean`:

* concatenation (`AnyWalk.append?`, `chainWalk`, `concatList`) of consecutive walks that join is
defined, starts where
  the first starts, finishes where the last finishes, and its darts are darts of the pieces;
* the darts of a segment `occSegment p a b` are the occurrence edges `p.1.1 i → p.1.1 (i + 1)` with
`a ≤ i < b`;
* the canonical choices `crossingVertex` and `crossingMinimizer`, when they are `some`, satisfy
their defining conditions;
* a point of a parametrized walk that is a lattice point is an integer occurrence (the index shift
of `G` is an
  integer).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.BlockWalkChainAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-! ### Concatenation -/

/-- A joinable pair of walks concatenates. -/
theorem append?_eq_some {u v : AnyWalk} (h : u.finish = v.start) : ∃ w, u.append? v = some w := by
  refine ⟨⟨u.1, v.2.1, u.2.2.append (v.2.2.copy h.symm rfl)⟩, ?_⟩
  have h' : u.2.1 = v.1 := h
  simp [AnyWalk.append?, h']

/-- The pieces of a concatenation join. -/
theorem append?_join {u v w : AnyWalk} (h : u.append? v = some w) : u.finish = v.start := by
  unfold AnyWalk.append? at h
  split_ifs at h with he
  exact he

/-- The darts of a concatenation are the darts of the pieces. -/
theorem append?_darts_eq {u v w : AnyWalk} (h : u.append? v = some w) :
    w.2.2.darts = u.2.2.darts ++ v.2.2.darts := by
  unfold AnyWalk.append? at h
  split_ifs at h with he
  cases h
  simp [SimpleGraph.Walk.darts_append, SimpleGraph.Walk.darts_copy]

/-- The darts of a concatenation are darts of the pieces. -/
theorem append?_darts {u v w : AnyWalk} (h : u.append? v = some w) {d : grid.Dart}
    (hd : d ∈ w.2.2.darts) : d ∈ u.2.2.darts ∨ d ∈ v.2.2.darts := by
  rw [append?_darts_eq h] at hd
  exact List.mem_append.1 hd

theorem concatList_cons {w : AnyWalk} {ws : List AnyWalk} (h : ws ≠ []) :
    concatList (w :: ws) = (concatList ws).bind fun v => w.append? v := by
  cases ws with
  | nil => exact absurd rfl h
  | cons v vs => rfl

theorem concatList_nil_ne {l : List AnyWalk} {a : AnyWalk} (h : concatList l = some a) : l ≠ [] :=
  by
  rintro rfl
  simp [concatList] at h

/-- Appending a nonempty concatenable list at the end of a concatenable list whose ends join. -/
theorem concatList_append_some : ∀ (l₁ l₂ : List AnyWalk) (a b : AnyWalk),
    concatList l₁ = some a → concatList l₂ = some b → a.finish = b.start →
    ∃ c, concatList (l₁ ++ l₂) = some c ∧ c.start = a.start ∧ c.finish = b.finish ∧
      ∀ d ∈ c.2.2.darts, d ∈ a.2.2.darts ∨ d ∈ b.2.2.darts := by
  intro l₁
  induction l₁ with
  | nil => intro l₂ a b ha; simp [concatList] at ha
  | cons w ws ih =>
    intro l₂ a b ha hb hab
    have hl₂ : l₂ ≠ [] := concatList_nil_ne hb
    cases ws with
    | nil =>
      have : a = w := by simpa [concatList] using ha.symm
      subst this
      obtain ⟨c, hc⟩ := append?_eq_some hab
      refine ⟨c, ?_, ?_, ?_, ?_⟩
      · rw [List.singleton_append, concatList_cons hl₂, hb]; exact hc
      · exact (AnyWalk.append?_start_finish hc).1
      · exact (AnyWalk.append?_start_finish hc).2
      · intro d hd; exact append?_darts hc hd
    | cons w' ws' =>
      rw [concatList_cons (List.cons_ne_nil _ _)] at ha
      obtain ⟨a', ha', hwa⟩ := Option.bind_eq_some_iff.1 ha
      have hf : a.finish = a'.finish := (AnyWalk.append?_start_finish hwa).2
      obtain ⟨c', hc', hs', hf', hd'⟩ := ih l₂ a' b ha' hb (hf ▸ hab)
      have hjoin : w.finish = c'.start := by rw [hs']; exact append?_join hwa
      obtain ⟨c, hc⟩ := append?_eq_some hjoin
      refine ⟨c, ?_, ?_, ?_, ?_⟩
      · rw [List.cons_append, concatList_cons (by simp), hc']
        exact hc
      · rw [(AnyWalk.append?_start_finish hc).1, (AnyWalk.append?_start_finish hwa).1]
      · rw [(AnyWalk.append?_start_finish hc).2, hf']
      · intro d hd
        rcases append?_darts hc hd with h | h
        · left; rw [append?_darts_eq hwa]; exact List.mem_append_left _ h
        · rcases hd' d h with h' | h'
          · left; rw [append?_darts_eq hwa]; exact List.mem_append_right _ h'
          · right; exact h'

/-- The concatenation `chainWalk` of columns that join: it exists, starts at the first vertex and
finishes at the last,
and its darts satisfy any predicate that holds on the darts of every column. -/
theorem chainWalk_spec (fw : ℤ → Option AnyWalk) (t : ℤ) (V : ℤ → ℤ × ℤ) (Pr : grid.Dart → Prop) :
    ∀ k : ℕ, 1 ≤ k →
      (∀ i : ℕ, i < k → ∃ w, fw (t + i) = some w ∧ w.start = V (t + i) ∧ w.finish = V (t + i + 1) ∧
        ∀ d ∈ w.2.2.darts, Pr d) →
      ∃ w, chainWalk fw t k = some w ∧ w.start = V t ∧ w.finish = V (t + k) ∧ ∀ d ∈ w.2.2.darts, Pr
      d := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _ hcol
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · obtain ⟨w, hw, hs, hf, hd⟩ := hcol 0 (by norm_num)
      refine ⟨w, ?_, ?_, ?_, hd⟩
      · simpa [chainWalk] using hw
      · simpa using hs
      · simpa using hf
    · obtain ⟨u, hu, hus, huf, hud⟩ := ih hk (fun i hi => hcol i (by omega))
      obtain ⟨v, hv, hvs, hvf, hvd⟩ := hcol k (by omega)
      have hjoin : u.finish = v.start := by rw [huf, hvs]
      obtain ⟨w, hw⟩ := append?_eq_some hjoin
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      refine ⟨w, ?_, ?_, ?_, ?_⟩
      · change (chainWalk fw t (k' + 1)).bind (fun u => (fw (t + ((k' + 1 : ℕ) : ℤ))).bind fun v =>
      u.append? v) = _
        rw [hu]
        simp only [Option.bind_some]
        rw [hv]
        exact hw
      · rw [(AnyWalk.append?_start_finish hw).1, hus]
      · rw [(AnyWalk.append?_start_finish hw).2, hvf]
        push_cast
        ring_nf
      · intro d hd
        rcases append?_darts hw hd with h | h
        · exact hud d h
        · exact hvd d h

/-! ### Segments of a parametrized walk -/

/-- The edge of the `i`-th occurrence of a parametrized walk. -/
def occEdge (p : ParametrizedWalk) (i : ℤ) : Edge := ⟨s(p.val.1 i, p.val.1 (i + 1)), p.property.1 i⟩

theorem occWalk_darts (p : ParametrizedWalk) (a : ℤ) :
    ∀ (k : ℕ), ∀ d ∈ (occWalk p a k).darts, ∃ i : ℤ, a ≤ i ∧ i < a + k ∧
      d.edge = s(p.val.1 i, p.val.1 (i + 1)) := by
  intro k
  induction k with
  | zero => intro d hd; simp [occWalk] at hd
  | succ k ih =>
    intro d hd
    simp only [occWalk, SimpleGraph.Walk.darts_copy, SimpleGraph.Walk.darts_concat] at hd
    rw [List.concat_eq_append, List.mem_append] at hd
    rcases hd with hd | hd
    · obtain ⟨i, h1, h2, h3⟩ := ih d hd
      exact ⟨i, h1, by push_cast; omega, h3⟩
    · rw [List.mem_singleton] at hd
      subst hd
      exact ⟨a + k, by omega, by push_cast; omega, rfl⟩

/-- The darts of a segment are occurrence edges between its ends. -/
theorem occSegment_darts (p : ParametrizedWalk) {a b : ℤ} {w : AnyWalk} (h : occSegment p a b = some
w)
    {d : grid.Dart} (hd : d ∈ w.2.2.darts) :
    ∃ i : ℤ, a ≤ i ∧ i < b ∧ d.edge = s(p.val.1 i, p.val.1 (i + 1)) := by
  unfold occSegment at h
  split_ifs at h with hab
  cases h
  simp only [SimpleGraph.Walk.darts_copy] at hd
  obtain ⟨i, h1, h2, h3⟩ := occWalk_darts p a _ d hd
  exact ⟨i, h1, by omega, h3⟩

theorem occSegment_start_finish (p : ParametrizedWalk) {a b : ℤ} {w : AnyWalk} (h : occSegment p a b
= some w) :
    w.start = p.val.1 a ∧ w.finish = p.val.1 b := by
  unfold occSegment at h
  split_ifs at h with hab
  cases h
  exact ⟨rfl, rfl⟩

/-- A walk with no edge has equal ends. -/
theorem AnyWalk.start_eq_finish_of_length_eq_zero {w : AnyWalk} (h : w.length = 0) : w.start =
w.finish :=
  SimpleGraph.Walk.eq_of_length_eq_zero h

/-! ### The canonical choices -/

/-- The first minimizing crossing is a simple admissible crossing. -/
theorem crossingMinimizer_mem (π : RoadPair P g n) (φ : ℝ) (j k : ℤ) (x : World π.U (Bool × ℤ))
    {t : CrossingTriple π φ j x} (h : crossingMinimizer π φ j k x = some t) :
    t.2.2.IsPath ∧ IsAdmissibleCrossing g n φ j k t.2.2 := by
  classical
  unfold crossingMinimizer at h
  dsimp only at h
  split_ifs at h with hex
  cases h
  exact (Classical.choose_spec (Nat.find_spec hex)).1

/-- The canonical common vertex, when it exists, is a common vertex of both copies with both
occurrence
parameters within `6r` of the crossing parameters. -/
theorem crossingVertex_props {Λ : Type} (π : RoadPair P g n) (cA cB : RoadCopy Λ) (o : Plane)
    (x : World π.U Λ) {kA kB : ℤ} (h : crossingVertex π cA cB o x = some (kA, kB)) :
    (copyWalk π cB x).val.1 kB = (copyWalk π cA x).val.1 kA := by
  classical
  unfold crossingVertex at h
  dsimp only at h
  split_ifs at h with hex
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  set pA := copyWalk π cA x
  set pB := copyWalk π cB x
  set tA := copyParameterAt g n cA o
  set tB := copyParameterAt g n cB o
  set R : ℝ := (g.s : ℝ) / 1000 with hR
  let okB : ℤ → ℤ → Prop := fun kA kB => pB.val.1 kB = pA.val.1 kA ∧ |pB.val.2 kB - tB| ≤ 6 * R
  let okA : ℤ → Prop := fun kA => |pA.val.2 kA - tA| ≤ 6 * R ∧ ∃ kB, okB kA kB
  have hA : ∃ a, okA a := hex
  have hbA : BddBelow {a | okA a} :=
    ((CrossingVertexSpecAux.finite_window pA tA (6 * R)).subset
      (t := {a | okA a}) (fun _ h => h.1)).bddBelow
  have ha : okA (sInf {a | okA a}) := Int.csInf_mem (show {a | okA a}.Nonempty from hA) hbA
  have hbB : BddBelow {b | okB (sInf {a | okA a}) b} :=
    ((CrossingVertexSpecAux.finite_window pB tB (6 * R)).subset
      (t := {b | okB (sInf {a | okA a}) b}) (fun _ h => h.2)).bddBelow
  exact (Int.csInf_mem (show {b | okB (sInf {a | okA a}) b}.Nonempty from ha.2) hbB).1

/-! ### Lattice points on a parametrized walk -/

theorem toPlane_injective' {a b : ℤ × ℤ} (h : toPlane a = toPlane b) : a = b := by
  have h0 : (toPlane a) 0 = (toPlane b) 0 := by rw [h]
  have h1 : (toPlane a) 1 = (toPlane b) 1 := by rw [h]
  change ((a.1 : ℤ) : ℝ) = b.1 at h0
  change ((a.2 : ℤ) : ℝ) = b.2 at h1
  exact Prod.ext (Int.cast_injective h0) (Int.cast_injective h1)

theorem not_int_between {θ : ℝ} {m : ℤ} (h : θ = m) (h0 : θ ≠ 0) (h1 : 0 ≤ θ) (h2 : θ < 1) : False
:= by
  have hm0 : 0 ≤ m := by exact_mod_cast (h ▸ h1 : (0 : ℝ) ≤ m)
  have hm1 : m < 1 := by exact_mod_cast (h ▸ h2 : (m : ℝ) < 1)
  have : m = 0 := by omega
  subst this
  apply h0
  simpa using h

/-- A point of a parametrized walk that is a lattice point is an integer occurrence. -/
theorem exists_int_of_walkPoint_eq (p : ParametrizedWalk) (u : ℝ) (z : ℤ × ℤ)
    (h : walkPoint p u = toPlane z) : ∃ k : ℤ, u = k ∧ p.val.1 k = z := by
  set i := ⌊u⌋ with hi
  set θ := u - i with hθ
  have hθ0 : 0 ≤ θ := by rw [hθ, hi]; exact Int.fract_nonneg u
  have hθ1 : θ < 1 := by rw [hθ, hi]; exact Int.fract_lt_one u
  by_cases hz : θ = 0
  · refine ⟨i, by linarith, ?_⟩
    have : walkPoint p u = toPlane (p.val.1 i) := by
      simp only [walkPoint, ← hi, ← hθ, hz]
      simp
    exact toPlane_injective' (this.symm.trans h)
  · exfalso
    have hadj := p.property.1 i
    have h0 := congrArg (fun q : Plane => q 0) h
    have h1 := congrArg (fun q : Plane => q 1) h
    simp only [walkPoint, ← hi, ← hθ, toPlane, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      at h0 h1
    simp at h0 h1
    set a := p.val.1 i with ha
    set b := p.val.1 (i + 1) with hb
    unfold grid at hadj
    rw [SimpleGraph.fromRel_adj] at hadj
    obtain ⟨hne, hr⟩ := hadj
    rcases hr with (h' | h') | (h' | h')
    · have e1 : b.1 = a.1 + 1 := by rw [h']; simp
      have e2 : b.2 = a.2 := by rw [h']; simp
      refine not_int_between (m := z.1 - a.1) ?_ hz hθ0 hθ1
      have : (b.1 : ℝ) = a.1 + 1 := by exact_mod_cast e1
      push_cast
      nlinarith [this]
    · have e1 : b.1 = a.1 := by rw [h']; simp
      have e2 : b.2 = a.2 + 1 := by rw [h']; simp
      refine not_int_between (m := z.2 - a.2) ?_ hz hθ0 hθ1
      have : (b.2 : ℝ) = a.2 + 1 := by exact_mod_cast e2
      push_cast
      nlinarith [this]
    · have e1 : a.1 = b.1 + 1 := by rw [h']; simp
      have e2 : a.2 = b.2 := by rw [h']; simp
      refine not_int_between (m := b.1 + 1 - z.1) ?_ hz hθ0 hθ1
      have : (a.1 : ℝ) = b.1 + 1 := by exact_mod_cast e1
      push_cast
      nlinarith [this]
    · have e1 : a.1 = b.1 := by rw [h']; simp
      have e2 : a.2 = b.2 + 1 := by rw [h']; simp
      refine not_int_between (m := b.2 + 1 - z.2) ?_ hz hθ0 hθ1
      have : (a.2 : ℝ) = b.2 + 1 := by exact_mod_cast e2
      push_cast
      nlinarith [this]

/-- The index shift of two walks that agree at an integer occurrence is an integer: the vertex and
the clock at the
shifted index are those of the primary occurrence. -/
theorem shift_agree (pO pP : ParametrizedWalk) (gt : ℤ) (δ : ℝ)
    (hclock : pO.val.2 ((gt : ℝ) + δ) = pP.val.2 (gt : ℝ))
    (hpos : walkPoint pO ((gt : ℝ) + δ) = walkPoint pP (gt : ℝ)) :
    pO.val.1 (gt + ⌊δ⌋) = pP.val.1 gt ∧ pO.val.2 ((gt + ⌊δ⌋ : ℤ) : ℝ) = pP.val.2 (gt : ℝ) := by
  have hz : walkPoint pP (gt : ℝ) = toPlane (pP.val.1 gt) := by simp [walkPoint]
  obtain ⟨k, hk, hv⟩ := exists_int_of_walkPoint_eq pO _ _ (hpos.trans hz)
  have hδ : δ = ((k - gt : ℤ) : ℝ) := by push_cast; linarith
  have hfl : ⌊δ⌋ = k - gt := by rw [hδ]; exact Int.floor_intCast _
  have e : gt + ⌊δ⌋ = k := by omega
  rw [e]
  refine ⟨hv, ?_⟩
  rw [← hclock, hk]

end AhlbergHoffman.Strict.Improvement.BlockWalkChainAux
