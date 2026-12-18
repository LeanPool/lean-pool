/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.WeakGraph

/-!
# A simple graph as a one-dimensional simplicial complex

Use one singleton for each vertex and one pair for each edge. The linear
parameter of each pair is a quotient map onto the closed simplex.
-/

@[expose] public section

open Set Topology
open scoped unitInterval
noncomputable section
namespace WhiteheadDirect.WeakGraph

variable {V E : Type*} (a b : E → V)

open scoped Classical in
/-- The simplicial complex with one singleton face for each vertex and one face for each edge. -/
def complex : Simplices V (V ⊕ E) where
  face := Sum.elim (fun i => {i}) (fun e => {a e, b e})
  cover i := ⟨.inl i, by simp⟩
  small t := by
    rcases t with i|e
    · simp
    · by_cases h : a e = b e <;> simp [h]

theorem small (l) : ((complex a b).face l).card ≤ 2 := by
  rcases l with i|e
  · simp [complex]
  · by_cases h : a e = b e <;> simp [complex, h]

/-- The barycentric point concentrated at a single vertex. -/
def ptAt (i : V) : (complex a b).Space := by
  classical
  refine ⟨fun j => if j = i then 1 else 0, .inl i, ?_, ?_, ?_⟩
  · exact fun j => ite_nonneg zero_le_one le_rfl
  · simp [complex]
  · simp [complex]

open scoped Classical in
/-- Interpolate the two endpoint weights along the edge. -/
def weights (e : E) (t : I) (j : V) :=
  (if j = a e then 1 - (t : ℝ) else 0) + (if j = b e then (t : ℝ) else 0)

/-- Parametrize the simplex associated with the edge by the unit interval. -/
def parametrization (e : E) : C(I, ↥((complex a b).simplex (.inr e))) := by
  classical
  have mem (t : I) : weights a b e t ∈ (complex a b).simplex (.inr e) := by
    refine ⟨fun j => add_nonneg (ite_nonneg (sub_nonneg.mpr t.property.2) le_rfl)
      (ite_nonneg t.property.1 le_rfl), ?_, ?_⟩
    · simp [complex, weights, Finset.sum_add_distrib]
    · intro i hi
      simp only [complex, Sum.elim_inr, Finset.mem_insert, Finset.mem_singleton] at hi
      simp [weights, (not_or.mp hi).1, (not_or.mp hi).2]
  refine ⟨fun t => ⟨_, mem t⟩, Continuous.subtype_mk (continuous_pi fun j => ?_) _⟩
  unfold weights
  split_ifs <;> fun_prop

variable (dist : ∀ e, a e ≠ b e)

include dist in
theorem onto (e : E) : Function.Surjective (parametrization a b e) := by
  classical
  rintro ⟨y, h, one, off⟩
  change (∑ i ∈ ({a e, b e} : Finset V), y i) = 1 at one
  rw [Finset.sum_pair (dist e)] at one
  let t : I := ⟨y (b e), h _, by linarith [h (a e)]⟩
  refine ⟨t, Subtype.ext (funext fun j => ?_)⟩
  change weights a b e t j = y j
  by_cases ha : j = a e
  · simp [weights, ha, dist e, t]
    linarith
  by_cases hb : j = b e
  · simp [weights, hb, (dist e).symm, t]
  · simp [weights, ha, hb, off j (by simp [complex, ha, hb])]

/-- The characteristic interval map into the entire simplicial realization. -/
def line (e : E) : C(I, (complex a b).Space) :=
  ⟨_, ((complex a b).continuous_chart (.inr e)).comp (parametrization a b e).continuous⟩

theorem line_zero (e : E) : line a b e 0 = ptAt a b (a e) := by
  classical
  apply Simplices.Space.ext
  funext j
  change weights a b e 0 j = if j = a e then 1 else 0
  simp [weights]

theorem line_one (e : E) : line a b e 1 = ptAt a b (b e) := by
  classical
  apply Simplices.Space.ext
  funext j
  change weights a b e 1 j = if j = b e then 1 else 0
  simp [weights]

theorem pt_support (i j : V) : ptAt a b i ∈ (complex a b).star j ↔ j = i := by
  classical
  change 0 < (if j = i then (1 : ℝ) else 0) ↔ _
  split <;> simp_all

theorem line_support (e : E) (s : I) (h0 : s ≠ 0) (h1 : s ≠ 1) (j : V) :
    line a b e s ∈ (complex a b).star j ↔ j = a e ∨ j = b e := by
  classical
  have hs : (0 : ℝ) < s := lt_of_le_of_ne s.property.1 (fun h => h0 (Subtype.ext h.symm))
  have hs' : (s : ℝ) < 1 := lt_of_le_of_ne s.property.2 (fun h => h1 (Subtype.ext h))
  change 0 < weights a b e s j ↔ _
  unfold weights
  split_ifs with ha hb hb
  · exact iff_of_true (by linarith) (.inl ha)
  · exact iff_of_true (by linarith) (.inl ha)
  · exact iff_of_true (by linarith) (.inr hb)
  · exact iff_of_false (by linarith) (not_or.mpr ⟨ha, hb⟩)

private theorem singleton_chart (v : V) (x : (complex a b).simplex (.inl v)) :
    (complex a b).chart (.inl v) x = ptAt a b v := by
  classical
  apply Simplices.Space.ext
  funext j
  change x.val j = if j = v then 1 else 0
  by_cases hj : j = v
  · rw [ite_eq_left hj, hj]
    simpa [complex] using x.property.2.1
  · rw [ite_eq_right hj]
    exact x.property.2.2 _ (by simp [complex, hj])

include dist in
theorem line_closed (A : Set (complex a b).Space)
    (h : ∀ e, IsClosed (line a b e ⁻¹' A)) : IsClosed A := by
  classical
  apply (complex a b).quotient.isCoinducing.isClosed_preimage.mp
  apply isClosed_sigma_iff.mpr
  rintro (v|e)
  · change IsClosed ((complex a b).chart (.inl v) ⁻¹' A)
    rw [show (complex a b).chart (.inl v) = fun _ => ptAt a b v from
      funext (singleton_chart a b v)]
    by_cases h : ptAt a b v ∈ A <;> simp [Set.preimage, h]
  · have q := IsQuotientMap.of_surjective_continuous (onto a b dist e)
      (parametrization a b e).continuous
    exact q.isCoinducing.isClosed_preimage.mp (h e)


variable (uniq : ∀ e f, a e = a f → b e = b f → e = f)
    (rev : ∀ e f, a e = b f → b e ≠ a f)

open scoped Classical in
/-- View the simplicial realization as a graph with the prescribed endpoints. -/
def linearGraph : WeakGraph a b (complex a b).Space where
  pt := ptAt a b
  arc := line a b
  zero := line_zero a b
  one := line_one a b
  pinj := by
    intro i j h
    exact (pt_support a b j i).mp (h ▸ (pt_support a b i i).mpr rfl)
  away := by
    intro e t i he
    by_contra hn
    obtain ⟨h0, h1⟩ := not_or.mp hn
    have left := (line_support a b e t h0 h1 (a e)).mpr (.inl rfl)
    have right := (line_support a b e t h0 h1 (b e)).mpr (.inr rfl)
    rw [he, pt_support] at left right
    exact dist e (left.trans right.symm)
  disj := by
    intro e f s t hs hs' he
    have incl (i : V) (h : i = a e ∨ i = b e) : i = a f ∨ i = b f := by
      have pos := (line_support a b e s hs hs' i).mpr h
      rw [he] at pos
      change 0 < weights a b f t i at pos
      by_contra hn
      simp [weights, (not_or.mp hn).1, (not_or.mp hn).2] at pos
    have eq : e = f := by
      rcases incl (a e) (.inl rfl) with h|h <;> rcases incl (b e) (.inr rfl) with k|k
      · exact (dist e (h.trans k.symm)).elim
      · exact uniq _ _ h k
      · exact (rev _ _ h k).elim
      · exact (dist e (h.trans k.symm)).elim
    subst f
    have ht : weights a b e s (b e) = weights a b e t (b e) :=
      congrArg (fun y => y.val (b e)) he
    exact ⟨rfl, Subtype.ext (by simpa [weights, (dist e).symm] using ht)⟩
  cover := by
    intro y
    obtain ⟨⟨v|e, z⟩, rfl⟩ := (complex a b).quotient.surjective y
    · exact .inl ⟨v, singleton_chart a b v z⟩
    · obtain ⟨t, rfl⟩ := onto a b dist e z
      exact .inr ⟨e, t, rfl⟩
  closed := line_closed a b dist

include dist uniq rev in
theorem realize {X : Type*} [TopologicalSpace X] (G : WeakGraph a b X)
    (R : Set X) (stable : ∀ e t, t ≠ 0 → t ≠ 1 →
      (G.arc e t ∈ R ↔ G.pt (a e) ∈ R ∧ G.pt (b e) ∈ R)) :
    ∃ f : X ≃ₜ (complex a b).Space, ∀ x, x ∈ R ↔
      ∀ i, f x ∈ (complex a b).star i → G.pt i ∈ R := by
  classical
  obtain ⟨f, pt, arc⟩ := G.homeo (linearGraph a b dist uniq rev)
  have atPt (j : V) : G.pt j ∈ R ↔ ∀ i, f (G.pt j) ∈ (complex a b).star i → G.pt i ∈ R := by
    rw [pt]
    change G.pt j ∈ R ↔ ∀ i, ptAt a b j ∈ (complex a b).star i → G.pt i ∈ R
    simp [pt_support]
  refine ⟨f, fun x => ?_⟩
  rcases G.cover x with ⟨i, rfl⟩|⟨e, t, rfl⟩
  · exact atPt i
  by_cases h : t = 0 ∨ t = 1
  · rcases h with rfl|rfl
    · rw [G.zero]
      exact atPt _
    · rw [G.one]
      exact atPt _
  obtain ⟨h0, h1⟩ := not_or.mp h
  rw [stable _ _ h0 h1, arc]
  change _ ↔ ∀ i, line a b e t ∈ (complex a b).star i → G.pt i ∈ R
  simp only [line_support a b e t h0 h1]
  constructor
  · rintro ⟨h, k⟩ i (rfl|rfl)
    · exact h
    · exact k
  · intro h
    exact ⟨h _ (.inl rfl), h _ (.inr rfl)⟩

end WhiteheadDirect.WeakGraph
