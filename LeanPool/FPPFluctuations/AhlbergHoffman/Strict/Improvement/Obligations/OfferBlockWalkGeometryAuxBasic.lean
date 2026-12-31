/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkChainAuxOffer

/-!
Vertex bounds for finite walks, additive bounds under concatenation, and the vertices of occurrence
segments.
-/

@[expose] public section

namespace AhlbergHoffman.Strict.Improvement.OfferBlockWalkGeometryAux

open BlockWalkChainAux

/-- Vertex bounds, including the constant terminal extension of the vertex sequence. -/
def Bounds (X Y : (ℤ × ℤ) → ℝ) (B : ℝ) (w : AnyWalk) : Prop :=
  (∀ i : ℕ, |Y (w.2.2.getVert i)| ≤ B) ∧
  ∀ i j : ℕ, i ≤ j → X (w.2.2.getVert i) ≤ X (w.2.2.getVert j) + B

theorem Bounds.mono {X Y : (ℤ × ℤ) → ℝ} {B C : ℝ} {w : AnyWalk}
    (h : Bounds X Y B w) (hBC : B ≤ C) : Bounds X Y C w :=
  ⟨fun i => (h.1 i).trans hBC, fun i j hij => (h.2 i j hij).trans (by linarith)⟩

theorem bounds_append {X Y : (ℤ × ℤ) → ℝ} {B C : ℝ} {u v w : AnyWalk}
    (h : u.append? v = some w) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hu : Bounds X Y B u) (hv : Bounds X Y C v) : Bounds X Y (B + C) w := by
  unfold AnyWalk.append? at h
  split_ifs at h with he
  cases h
  constructor
  · intro i
    simp only [SimpleGraph.Walk.getVert_append, SimpleGraph.Walk.getVert_copy]
    split_ifs
    · exact (hu.1 i).trans (by linarith)
    · exact (hv.1 _).trans (by linarith)
  · intro i j hij
    simp only [SimpleGraph.Walk.getVert_append, SimpleGraph.Walk.getVert_copy]
    split_ifs with hi hj hj
    · exact (hu.2 i j hij).trans (by linarith)
    · have h1 := hu.2 i u.2.2.length (by omega)
      have h2 := hv.2 0 (j - u.2.2.length) (Nat.zero_le _)
      simp only [SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero] at h1 h2
      have heX := congrArg X he
      linarith
    · omega
    · exact (hv.2 (i - u.2.2.length) (j - u.2.2.length) (Nat.sub_le_sub_right hij _)).trans (by
      linarith)

theorem bounds_concat {X Y : (ℤ × ℤ) → ℝ} {B : ℝ} (hB : 0 ≤ B) :
    ∀ (ws : List AnyWalk) (w : AnyWalk), concatList ws = some w →
      (∀ u ∈ ws, Bounds X Y B u) → Bounds X Y ((ws.length : ℝ) * B) w := by
  intro ws
  induction ws with
  | nil => intro w hw; simp [concatList] at hw
  | cons u us ih =>
    intro w hw hs
    cases us with
    | nil =>
      have hw' : u = w := Option.some.inj hw
      subst w
      simpa using hs u (by simp)
    | cons v vs =>
      rw [concatList_cons (List.cons_ne_nil _ _)] at hw
      obtain ⟨z, hz, huz⟩ := Option.bind_eq_some_iff.1 hw
      have hb := bounds_append huz hB (mul_nonneg (Nat.cast_nonneg _) hB)
        (hs u (by simp)) (ih z hz (fun a ha => hs a (by simp [ha])))
      simpa only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm] using hb

/-- The vertices of an occurrence segment are the corresponding occurrences of its parent walk. -/
theorem occWalk_getVert (p : ParametrizedWalk) (a : ℤ) : ∀ k i : ℕ,
    (occWalk p a k).getVert i = p.val.1 (a + (min i k : ℕ)) := by
  intro k
  induction k with
  | zero => intro i; simp [occWalk]
  | succ k ih =>
    intro i
    by_cases hi : i ≤ k
    · simp only [occWalk, SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.concat_eq_append,
        SimpleGraph.Walk.getVert_append', occWalk_length]
      rw [ite_eq_left hi, ih, Nat.min_eq_left hi, Nat.min_eq_left (by omega : i ≤ k + 1)]
    · have hi' : k + 1 ≤ i := by omega
      have hlen : (occWalk p a (k + 1)).length ≤ i := by rw [occWalk_length]; exact hi'
      exact ((occWalk p a (k + 1)).getVert_of_length_le hlen).trans
        (by rw [Nat.min_eq_right hi'])

theorem segment_vertices (p : ParametrizedWalk) {a b : ℤ} {w : AnyWalk}
    (hw : occSegment p a b = some w) :
    ∃ k : ℕ, b = a + k ∧ ∀ i : ℕ, w.2.2.getVert i = p.val.1 (a + (min i k : ℕ)) := by
  unfold occSegment at hw
  split_ifs at hw with hab
  cases hw
  refine ⟨(b - a).toNat, by omega, ?_⟩
  intro i
  simp only [SimpleGraph.Walk.getVert_copy, occWalk_getVert]

theorem length_pairs (F G : ℕ → AnyWalk) (N : ℕ) :
    (((List.range N).map fun i => [F i, G i]).flatten).length = 2 * N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.length_append, ih]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.length_cons, List.length_nil]
    omega

end AhlbergHoffman.Strict.Improvement.OfferBlockWalkGeometryAux
