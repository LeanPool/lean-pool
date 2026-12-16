/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Infra.Planar.Winding
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Crossings of a strip and of a half-plane; end order

* `exists_mem_support_of_strip`: two walks crossing the strip `N ≤ s ≤ M` between alternating
  boundary points meet.
* `exists_mem_support_of_halfPlane`: in the half-plane `N ≤ s`, a walk joining two points of the
  boundary line meets every walk from a boundary point between them to a vertex further right.
* `firstHit` and `EventuallyBelow`: the end order of two walks going to `s = +∞`, by the heights
  of their first hits of distant vertical lines; it is total for walks with disjoint tails
  (`eventuallyBelow_or_eventuallyBelow`) and depends only on tails.

Both crossing lemmas close one walk by a detour outside the strip and compare winding numbers
at the endpoints of the other.
-/

@[expose] public section

open Filter SimpleGraph

namespace AhlbergHoffman.Planar

/-! ### Two crossing lemmas -/

theorem crossing_eq_neg_one_of {p q z : ℤ × ℤ} (h1 : p.1 = z.1) (h2 : q.1 = z.1 + 1)
    (h3 : p.2 = q.2) (h4 : z.2 < p.2) : crossing p q z = -1 := by
  unfold crossing; split_ifs <;> omega

theorem crossing_eq_one_of {p q z : ℤ × ℤ} (h1 : p.1 = z.1 + 1) (h2 : q.1 = z.1)
    (h3 : p.2 = q.2) (h4 : z.2 < p.2) : crossing p q z = 1 := by
  unfold crossing; split_ifs <;> omega

theorem crossing_eq_zero_of_not {p q z : ℤ × ℤ}
    (h : ¬ ((p.1 = z.1 ∧ q.1 = z.1 + 1) ∨ (p.1 = z.1 + 1 ∧ q.1 = z.1)) ∨ p.2 ≤ z.2) :
    crossing p q z = 0 := by
  unfold crossing; split_ifs <;> omega

theorem forall_support_append {u v w : ℤ × ℤ} {Pr : ℤ × ℤ → Prop}
    (X : squareLattice.Walk u v) (Y : squareLattice.Walk v w) (hX : ∀ x ∈ X.support, Pr x)
    (hY : ∀ x ∈ Y.support, Pr x) : ∀ x ∈ (X.append Y).support, Pr x := fun x hx =>
  ((Walk.mem_support_append_iff X Y).1 hx).elim (hX x) (hY x)

theorem forall_support_cons {u v w : ℤ × ℤ} {Pr : ℤ × ℤ → Prop} (h : squareLattice.Adj u v)
    (Y : squareLattice.Walk v w) (hu : Pr u) (hY : ∀ x ∈ Y.support, Pr x) :
    ∀ x ∈ (Walk.cons h Y).support, Pr x := by
  intro x hx
  rw [Walk.support_cons, List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact hu
  · exact hY x hx

theorem forall_support_nil {u : ℤ × ℤ} {Pr : ℤ × ℤ → Prop} (hu : Pr u) :
    ∀ x ∈ (Walk.nil : squareLattice.Walk u u).support, Pr x := by
  intro x hx; simp only [Walk.support_nil, List.mem_singleton] at hx; subst hx; exact hu

/-- Two walks crossing the strip `N ≤ s ≤ M` between alternating boundary points meet. -/
theorem exists_mem_support_of_strip {p p' q q' : ℤ × ℤ} (P : squareLattice.Walk p p')
    (Q : squareLattice.Walk q q') {N M : ℤ} (hP : ∀ v ∈ P.support, N ≤ v.1 ∧ v.1 ≤ M)
    (hQ : ∀ v ∈ Q.support, N ≤ v.1 ∧ v.1 ≤ M) (hp : p.1 = N) (hq : q.1 = N) (hp' : p'.1 = M)
    (hq' : q'.1 = M) (hpq : p.2 < q.2) (hqp' : q'.2 < p'.2) :
    ∃ v, v ∈ P.support ∧ v ∈ Q.support := by
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  have hpP : p ∈ P.support := Walk.start_mem_support P
  have hp'P : p' ∈ P.support := Walk.end_mem_support P
  have hNM : N ≤ M := by have := hP p hpP; omega
  obtain ⟨T, hT⟩ := exists_bound_list Q.support (fun v => -v.2)
  obtain ⟨B, hB1, hB2, hBQ⟩ : ∃ B : ℤ, B < p.2 ∧ B < p'.2 ∧ ∀ v ∈ Q.support, B < v.2 :=
    ⟨min (min (-T) (p.2 - 1)) (p'.2 - 1), by omega, by omega, fun v hv => by
      have := hT v hv; omega⟩
  have hBq : B < q.2 := hBQ q (Walk.start_mem_support Q)
  have hBq' : B < q'.2 := hBQ q' (Walk.end_mem_support Q)
  have a1 : squareLattice.Adj p' (p'.1 + 1, p'.2) := adj_add_one_fst p'
  have a2 : squareLattice.Adj (p.1 - 1, p.2) p := by rw [squareLattice_adj_iff]; omega
  -- the detour from `p'` around the bottom back to `p`
  let D : squareLattice.Walk p' p :=
    Walk.cons a1 ((vWalk (p'.1 + 1) p'.2 B).append ((hWalk B (p'.1 + 1) (p.1 - 1)).append
      ((vWalk (p.1 - 1) B p.2).append (Walk.cons a2 Walk.nil))))
  let Pr : ℤ × ℤ → Prop := fun v => v = p' ∨ v = p ∨
    (v.1 = p'.1 + 1 ∧ B ≤ v.2 ∧ v.2 ≤ p'.2) ∨ (v.1 = p.1 - 1 ∧ B ≤ v.2 ∧ v.2 ≤ p.2) ∨ v.2 = B
  have hD : ∀ v ∈ D.support, Pr v := by
    refine forall_support_cons _ _ (Or.inl rfl) (forall_support_append _ _ ?_
      (forall_support_append _ _ ?_ (forall_support_append _ _ ?_
        (forall_support_cons _ _ ?_ (forall_support_nil (Or.inr (Or.inl rfl)))))))
    · intro v hv
      have := mem_support_vWalk hv
      exact Or.inr (Or.inr (Or.inl ⟨this.1, by omega, by omega⟩))
    · intro v hv
      exact Or.inr (Or.inr (Or.inr (Or.inr (mem_support_hWalk hv).1)))
    · intro v hv
      have := mem_support_vWalk hv
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨this.1, by omega, by omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by simp only; omega, le_rfl⟩)))
  let C : squareLattice.Walk p p := P.append D
  have hCD : ∀ v, v ∈ C.support ↔ v ∈ P.support ∨ v ∈ D.support := fun v =>
    Walk.mem_support_append_iff P D
  have hnotC : ∀ v ∈ Q.support, v ∉ C.support := by
    intro v hv hvC
    have h1 := hQ v hv
    have h2 := hBQ v hv
    rcases (hCD v).1 hvC with h | h
    · exact hcon v h hv
    · rcases hD v h with rfl | rfl | h | h | h
      · exact hcon _ hp'P hv
      · exact hcon _ hpP hv
      · omega
      · omega
      · omega
  have hqC := hnotC q (Walk.start_mem_support Q)
  have hq1 : (q.1 - 1, q.2) ∉ C.support := by
    intro h
    rcases (hCD _).1 h with h | h
    · have := (hP _ h).1; simp only at this; omega
    · rcases hD _ h with h | h | h | h | h
      · have := congrArg Prod.fst h; simp only at this; omega
      · have := congrArg Prod.fst h; simp only at this; omega
      · simp only at h; omega
      · simp only at h; omega
      · simp only at h; omega
  have hwq : winding C q = 0 := by
    have hadj : squareLattice.Adj q (q.1 - 1, q.2) := by rw [squareLattice_adj_iff]; omega
    rw [winding_eq_of_adj C hqC hq1 hadj, winding_eq_crossSum, crossSum_append]
    have hP0 : crossSum P (q.1 - 1, q.2) = 0 :=
      crossSum_eq_zero_of_support P (Or.inl fun x hx => by have := (hP x hx).1; omega)
    have c1 : crossing p' (p'.1 + 1, p'.2) (q.1 - 1, q.2) = 0 :=
      crossing_eq_zero_of_not (Or.inl (by simp only; omega))
    have c2 : crossing (p.1 - 1, p.2) p (q.1 - 1, q.2) = 0 :=
      crossing_eq_zero_of_not (Or.inr (by simp only; omega))
    have c3 : crossSum (hWalk B (p'.1 + 1) (p.1 - 1)) (q.1 - 1, q.2) = 0 :=
      crossSum_hWalk_of_le _ _ _ (by simp only; omega)
    simp only [D, crossSum_cons, crossSum_append, crossSum_vWalk, crossSum_nil, c1, c2, c3, hP0]
    ring
  have hwq' : winding C q' = -1 := by
    rw [winding_eq_crossSum, crossSum_append]
    have hP0 : crossSum P q' = 0 :=
      crossSum_eq_zero_of_support P (Or.inr (Or.inl fun x hx => by have := (hP x hx).2; omega))
    have c1 : crossing p' (p'.1 + 1, p'.2) q' = -1 :=
      crossing_eq_neg_one_of (by omega) (by simp only; omega) rfl (by omega)
    have c2 : crossing (p.1 - 1, p.2) p q' = 0 :=
      crossing_eq_zero_of_not (Or.inl (by simp only; omega))
    have c3 : crossSum (hWalk B (p'.1 + 1) (p.1 - 1)) q' = 0 :=
      crossSum_hWalk_of_le _ _ _ (by omega)
    simp only [D, crossSum_cons, crossSum_append, crossSum_vWalk, crossSum_nil, c1, c2, c3, hP0]
    ring
  have := winding_eq_of_walk C Q hnotC
  omega

/-- In the half-plane `N ≤ s`, a walk joining `(N, a)` to `(N, c)` meets every walk from `(N, b)`,
`a < b < c`, to a vertex further right than the first walk. -/
theorem exists_mem_support_of_halfPlane {p r q q' : ℤ × ℤ} (P : squareLattice.Walk p r)
    (Q : squareLattice.Walk q q') {N : ℤ} (hP : ∀ v ∈ P.support, N ≤ v.1)
    (hQ : ∀ v ∈ Q.support, N ≤ v.1) (hp : p.1 = N) (hr : r.1 = N) (hq : q.1 = N)
    (hpq : p.2 < q.2) (hqr : q.2 < r.2) (hq' : ∀ v ∈ P.support, v.1 < q'.1) :
    ∃ v, v ∈ P.support ∧ v ∈ Q.support := by
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  have a1 : squareLattice.Adj r (r.1 - 1, r.2) := by rw [squareLattice_adj_iff]; omega
  have a2 : squareLattice.Adj (r.1 - 1, p.2) p := by rw [squareLattice_adj_iff]; omega
  let D : squareLattice.Walk r p :=
    Walk.cons a1 ((vWalk (r.1 - 1) r.2 p.2).append (Walk.cons a2 Walk.nil))
  have hD : ∀ v ∈ D.support, v = r ∨ v = p ∨ v.1 = N - 1 := by
    refine forall_support_cons _ _ (Or.inl rfl) (forall_support_append _ _ ?_
      (forall_support_cons _ _ ?_ (forall_support_nil (Or.inr (Or.inl rfl)))))
    · intro v hv; exact Or.inr (Or.inr (by rw [(mem_support_vWalk hv).1]; omega))
    · exact Or.inr (Or.inr (by simp only; omega))
  let C : squareLattice.Walk p p := P.append D
  have hCD : ∀ v, v ∈ C.support ↔ v ∈ P.support ∨ v ∈ D.support := fun v =>
    Walk.mem_support_append_iff P D
  have hnotC : ∀ v ∈ Q.support, v ∉ C.support := by
    intro v hv hvC
    rcases (hCD v).1 hvC with h | h
    · exact hcon v h hv
    · rcases hD v h with rfl | rfl | h
      · exact hcon _ (Walk.end_mem_support P) hv
      · exact hcon _ (Walk.start_mem_support P) hv
      · have := hQ v hv; omega
  have hqC := hnotC q (Walk.start_mem_support Q)
  have hrP := hq' r (Walk.end_mem_support P)
  have hwq : winding C q = 1 := by
    have hR := (isWindingPair_winding C).right (q.1 - 1, q.2)
    have e1 : (q.1 - 1, q.2) + (1, 0) = q := by ext <;> simp
    rw [e1, walkNet_eq_zero_of_notMem hqC] at hR
    have h0 : winding C (q.1 - 1, q.2) = 1 := by
      rw [winding_eq_crossSum, crossSum_append]
      have hP0 : crossSum P (q.1 - 1, q.2) = 0 :=
        crossSum_eq_zero_of_support P (Or.inl fun x hx => by have := hP x hx; omega)
      have c1 : crossing r (r.1 - 1, r.2) (q.1 - 1, q.2) = 1 :=
        crossing_eq_one_of (by simp only; omega) (by simp only; omega) rfl (by simp only; omega)
      have c2 : crossing (r.1 - 1, p.2) p (q.1 - 1, q.2) = 0 :=
        crossing_eq_zero_of_not (Or.inr (by simp only; omega))
      simp only [D, crossSum_cons, crossSum_append, crossSum_vWalk, crossSum_nil, c1, c2, hP0]
      ring
    omega
  have hwq' : winding C q' = 0 := by
    rw [winding_eq_crossSum]
    apply crossSum_eq_zero_of_support
    left
    intro x hx
    rcases (hCD x).1 hx with h | h
    · have := hq' x h; omega
    · rcases hD x h with rfl | rfl | h <;> omega
  have := winding_eq_of_walk C Q hnotC
  omega

/-! ### Sequences: intermediate values, first hits and last visits -/

/-- The first vertex of `f` on the vertical line `s = M` (`f 0` if there is none; the theorems
assume adjacent steps and `s → +∞`, so that every line `s = M ≥ (f 0).1` is hit). -/
noncomputable def firstHit (f : ℕ → ℤ × ℤ) (M : ℤ) : ℤ × ℤ := f (sInf {n | (f n).1 = M})


section Sequences

variable {f : ℕ → ℤ × ℤ}

theorem seq_ivt_up (hf : ∀ n, squareLattice.Adj (f n) (f (n + 1))) {i : ℕ} {M : ℤ}
    (hi : (f i).1 ≤ M) : ∀ j, i ≤ j → M ≤ (f j).1 → ∃ n, i ≤ n ∧ n ≤ j ∧ (f n).1 = M := by
  intro j hij
  induction j, hij using Nat.le_induction with
  | base => intro h; exact ⟨i, le_rfl, le_rfl, le_antisymm hi h⟩
  | succ j hij ih =>
    intro hj
    by_cases h : M ≤ (f j).1
    · obtain ⟨n, h1, h2, h3⟩ := ih h
      exact ⟨n, h1, by omega, h3⟩
    · have := hf j
      rw [squareLattice_adj_iff] at this
      exact ⟨j + 1, by omega, le_rfl, by omega⟩

theorem seq_ivt_down (hf : ∀ n, squareLattice.Adj (f n) (f (n + 1))) {i : ℕ} {M : ℤ}
    (hi : M ≤ (f i).1) : ∀ j, i ≤ j → (f j).1 ≤ M → ∃ n, i ≤ n ∧ n ≤ j ∧ (f n).1 = M := by
  intro j hij
  induction j, hij using Nat.le_induction with
  | base => intro h; exact ⟨i, le_rfl, le_rfl, le_antisymm h hi⟩
  | succ j hij ih =>
    intro hj
    by_cases h : (f j).1 ≤ M
    · obtain ⟨n, h1, h2, h3⟩ := ih h
      exact ⟨n, h1, by omega, h3⟩
    · have := hf j
      rw [squareLattice_adj_iff] at this
      exact ⟨j + 1, by omega, le_rfl, by omega⟩

/-- Every function on an initial segment of `ℕ` is bounded above. -/
theorem exists_bound_range (g : ℕ → ℤ) (n : ℕ) : ∃ M, ∀ k ≤ n, g k < M := by
  obtain ⟨M, hM⟩ := exists_bound_list (List.range (n + 1)) g
  exact ⟨M, fun k hk => hM k (List.mem_range.2 (by omega))⟩

theorem exists_hit (hf : ∀ n, squareLattice.Adj (f n) (f (n + 1)))
    (hs : Tendsto (fun n => (f n).1) atTop atTop) {M : ℤ} (hM : (f 0).1 ≤ M) :
    ∃ n, (f n).1 = M := by
  obtain ⟨n₁, hn₁⟩ := (tendsto_atTop.1 hs M).exists_forall_of_atTop
  obtain ⟨n, -, -, h⟩ := seq_ivt_up hf hM n₁ (Nat.zero_le _) (hn₁ n₁ le_rfl)
  exact ⟨n, h⟩

/-- The first hit of a column: its index, its value, and the walk stays left before it. -/
theorem firstHit_spec (hf : ∀ n, squareLattice.Adj (f n) (f (n + 1)))
    (hs : Tendsto (fun n => (f n).1) atTop atTop) {M : ℤ} (hM : (f 0).1 ≤ M) :
    ∃ μ, firstHit f M = f μ ∧ (f μ).1 = M ∧ ∀ n < μ, (f n).1 < M := by
  have hne : {n | (f n).1 = M}.Nonempty := exists_hit hf hs hM
  refine ⟨sInf {n | (f n).1 = M}, rfl, Nat.sInf_mem hne, fun n hn => ?_⟩
  by_contra h
  simp only [not_lt] at h
  obtain ⟨m, -, hm, hmM⟩ := seq_ivt_up hf hM n (Nat.zero_le _) h
  exact Nat.notMem_of_lt_sInf (lt_of_le_of_lt hm hn) hmM

/-- The last visit of a column, for a walk going to `s = +∞`: after it the walk stays to the
right. -/
theorem exists_lastVisit (hf : ∀ n, squareLattice.Adj (f n) (f (n + 1)))
    (hs : Tendsto (fun n => (f n).1) atTop atTop) {N : ℤ} {i : ℕ} (hi : (f i).1 ≤ N) :
    ∃ lv, i ≤ lv ∧ (f lv).1 = N ∧ ∀ n, lv < n → N < (f n).1 := by
  obtain ⟨n₁, hn₁⟩ := (tendsto_atTop.1 hs (N + 1)).exists_forall_of_atTop
  have hex : ∃ n, (f n).1 = N ∧ i ≤ n := by
    obtain ⟨n, h1, -, h⟩ := seq_ivt_up hf hi (max i n₁) (le_max_left _ _)
      (by have := hn₁ (max i n₁) (le_max_right _ _); omega)
    exact ⟨n, h, h1⟩
  have hbound : ∀ n, (f n).1 = N → n < n₁ := fun n hn => by
    by_contra h; simp only [not_lt] at h; have := hn₁ n h; omega
  classical
  let lv := Nat.findGreatest (fun n => (f n).1 = N ∧ i ≤ n) n₁
  obtain ⟨n, hn, hin⟩ := hex
  have hlv : (f lv).1 = N ∧ i ≤ lv :=
    Nat.findGreatest_spec (P := fun n => (f n).1 = N ∧ i ≤ n) (hbound n hn).le ⟨hn, hin⟩
  refine ⟨lv, hlv.2, hlv.1, fun m hm => ?_⟩
  by_contra h
  simp only [not_lt] at h
  by_cases hm1 : m ≤ n₁
  · by_cases hmN : (f m).1 = N
    · exact Nat.findGreatest_is_greatest (P := fun n => (f n).1 = N ∧ i ≤ n) hm hm1
        ⟨hmN, by omega⟩
    · obtain ⟨k, hk1, hk2, hk3⟩ := seq_ivt_up hf (show (f m).1 ≤ N by omega) n₁ hm1
        (by have := hn₁ n₁ le_rfl; omega)
      have hk : k ≤ n₁ := hk2
      exact Nat.findGreatest_is_greatest (P := fun n => (f n).1 = N ∧ i ≤ n)
        (show lv < k by omega) hk ⟨hk3, by omega⟩
  · have := hn₁ m (by omega); omega

end Sequences

/-! ### End order -/

/-- End order: the first hits of `f` on all sufficiently distant vertical lines lie strictly
below those of `g`. -/
def EventuallyBelow (f g : ℕ → ℤ × ℤ) : Prop :=
  ∀ᶠ M in atTop, (firstHit f M).2 < (firstHit g M).2

theorem not_eventuallyBelow_and (f g : ℕ → ℤ × ℤ) :
    ¬ (EventuallyBelow f g ∧ EventuallyBelow g f) := by
  rintro ⟨h1, h2⟩
  obtain ⟨M, hM⟩ := (h1.and h2).exists
  exact lt_asymm hM.1 hM.2

theorem EventuallyBelow.trans {f g h : ℕ → ℤ × ℤ} (h1 : EventuallyBelow f g)
    (h2 : EventuallyBelow g h) : EventuallyBelow f h :=
  (h1.and h2).mono fun _ hM => hM.1.trans hM.2

theorem eventuallyBelow_reflect_iff (f g : ℕ → ℤ × ℤ) :
    EventuallyBelow (reflect ∘ f) (reflect ∘ g) ↔ EventuallyBelow g f := by
  have key : ∀ (f : ℕ → ℤ × ℤ) M, firstHit (reflect ∘ f) M = reflect (firstHit f M) := by
    intro f M
    simp only [firstHit, Function.comp_apply, reflect_apply]
  unfold EventuallyBelow
  simp only [key, reflect_apply, neg_lt_neg_iff]

/-- After the last visits of a common far column, the end order of two rightward walks with
disjoint tails is the order of those last visits. -/
theorem eventuallyBelow_of_lastVisit {f g : ℕ → ℤ × ℤ}
    (hf : ∀ n, squareLattice.Adj (f n) (f (n + 1))) (hg : ∀ n, squareLattice.Adj (g n) (g (n + 1)))
    (hfs : Tendsto (fun n => (f n).1) atTop atTop) (hgs : Tendsto (fun n => (g n).1) atTop atTop)
    {N : ℤ} {lf lg : ℕ} (hlf : (f lf).1 = N) (hlg : (g lg).1 = N)
    (hf' : ∀ n, lf < n → N < (f n).1) (hg' : ∀ n, lg < n → N < (g n).1)
    (hdisj : ∀ i j, lf ≤ i → lg ≤ j → f i ≠ g j) (hlt : (f lf).2 < (g lg).2) :
    EventuallyBelow f g := by
  obtain ⟨Af, hAf⟩ := exists_bound_range (fun n => (f n).1) lf
  obtain ⟨Ag, hAg⟩ := exists_bound_range (fun n => (g n).1) lg
  filter_upwards [eventually_ge_atTop (max (max Af Ag) (max ((f 0).1) ((g 0).1)))] with M hM
  obtain ⟨μf, hμf, hμf1, hμf2⟩ := firstHit_spec hf hfs (M := M) (by omega)
  obtain ⟨μg, hμg, hμg1, hμg2⟩ := firstHit_spec hg hgs (M := M) (by omega)
  have hNAf := hAf lf le_rfl
  have hNAg := hAg lg le_rfl
  have hμlf : lf < μf := by
    by_contra h; simp only [not_lt] at h; have := hAf μf h; omega
  have hμlg : lg < μg := by
    by_contra h; simp only [not_lt] at h; have := hAg μg h; omega
  rw [hμf, hμg]
  have hne : f μf ≠ g μg := hdisj _ _ hμlf.le hμlg.le
  rcases lt_trichotomy (f μf).2 (g μg).2 with h | h | h
  · exact h
  · exact absurd (Prod.ext (hμf1.trans hμg1.symm) h) hne
  · exfalso
    let P := seqWalk f hf lf (μf - lf)
    let Q := seqWalk g hg lg (μg - lg)
    have ePf : lf + (μf - lf) = μf := by omega
    have ePg : lg + (μg - lg) = μg := by omega
    have hPs : ∀ v ∈ P.support, N ≤ v.1 ∧ v.1 ≤ M := by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := (mem_support_seqWalk_iff f hf lf (μf - lf)).1 hv
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp [hlf]; omega
      · have h1 := hf' (lf + j) (by omega)
        rcases Nat.lt_or_ge (lf + j) μf with h2 | h2
        · have := hμf2 _ h2; omega
        · have : lf + j = μf := by omega
          rw [this]; omega
    have hQs : ∀ v ∈ Q.support, N ≤ v.1 ∧ v.1 ≤ M := by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := (mem_support_seqWalk_iff g hg lg (μg - lg)).1 hv
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp [hlg]; omega
      · have h1 := hg' (lg + j) (by omega)
        rcases Nat.lt_or_ge (lg + j) μg with h2 | h2
        · have := hμg2 _ h2; omega
        · have : lg + j = μg := by omega
          rw [this]; omega
    obtain ⟨v, hvP, hvQ⟩ := exists_mem_support_of_strip P Q hPs hQs hlf hlg
      (by rw [ePf]; exact hμf1) (by rw [ePg]; exact hμg1) hlt (by rw [ePf, ePg]; exact h)
    obtain ⟨j, hj, rfl⟩ := (mem_support_seqWalk_iff f hf lf (μf - lf)).1 hvP
    obtain ⟨k, hk, hk'⟩ := (mem_support_seqWalk_iff g hg lg (μg - lg)).1 hvQ
    exact hdisj (lf + j) (lg + k) (by omega) (by omega) hk'.symm

theorem eventuallyBelow_or_eventuallyBelow {f g : ℕ → ℤ × ℤ}
    (hf : ∀ n, squareLattice.Adj (f n) (f (n + 1))) (hg : ∀ n, squareLattice.Adj (g n) (g (n + 1)))
    (hfs : Tendsto (fun n => (f n).1) atTop atTop) (hgs : Tendsto (fun n => (g n).1) atTop atTop)
    (hfg : ∃ n₀, ∀ i j, n₀ ≤ i → n₀ ≤ j → f i ≠ g j) :
    EventuallyBelow f g ∨ EventuallyBelow g f := by
  obtain ⟨n₀, hn₀⟩ := hfg
  obtain ⟨Bf, hBf⟩ := exists_bound_range (fun n => (f n).1) n₀
  obtain ⟨Bg, hBg⟩ := exists_bound_range (fun n => (g n).1) n₀
  set N := max Bf Bg with hN
  obtain ⟨lf, -, hlf, hf'⟩ := exists_lastVisit hf hfs (N := N) (i := 0)
    (by have := hBf 0 (Nat.zero_le _); omega)
  obtain ⟨lg, -, hlg, hg'⟩ := exists_lastVisit hg hgs (N := N) (i := 0)
    (by have := hBg 0 (Nat.zero_le _); omega)
  have hlf0 : n₀ ≤ lf := by
    by_contra h; simp only [not_le] at h; have := hBf lf h.le; omega
  have hlg0 : n₀ ≤ lg := by
    by_contra h; simp only [not_le] at h; have := hBg lg h.le; omega
  have hdisj : ∀ i j, lf ≤ i → lg ≤ j → f i ≠ g j := fun i j hi hj =>
    hn₀ i j (hlf0.trans hi) (hlg0.trans hj)
  have hne : f lf ≠ g lg := hdisj _ _ le_rfl le_rfl
  rcases lt_trichotomy (f lf).2 (g lg).2 with h | h | h
  · exact Or.inl (eventuallyBelow_of_lastVisit hf hg hfs hgs hlf hlg hf' hg' hdisj h)
  · exact absurd (Prod.ext (hlf.trans hlg.symm) h) hne
  · exact Or.inr (eventuallyBelow_of_lastVisit hg hf hgs hfs hlg hlf hg' hf'
      (fun i j hi hj h => hdisj j i hj hi h.symm) h)

/-- First hits of distant columns only see the tail. -/
theorem firstHit_eventually_eq_of_tail {f f' : ℕ → ℤ × ℤ}
    (hf : ∀ n, squareLattice.Adj (f n) (f (n + 1)))
    (hfs : Tendsto (fun n => (f n).1) atTop atTop)
    (hff' : ∃ i j : ℕ, ∀ n, f (i + n) = f' (j + n)) :
    ∀ᶠ M in atTop, firstHit f M = firstHit f' M := by
  obtain ⟨i, j, hij⟩ := hff'
  obtain ⟨Af, hAf⟩ := exists_bound_range (fun n => (f n).1) i
  obtain ⟨Af', hAf'⟩ := exists_bound_range (fun n => (f' n).1) j
  filter_upwards [eventually_ge_atTop (max (max Af Af') ((f 0).1))] with M hM
  obtain ⟨μ, hμ, hμ1, hμ2⟩ := firstHit_spec hf hfs (M := M) (by omega)
  have hμi : i < μ := by
    by_contra h; simp only [not_lt] at h; have := hAf μ h; omega
  -- the first hit of `f'` is at index `j + (μ - i)`
  have hset : sInf {n | (f' n).1 = M} = j + (μ - i) := by
    apply le_antisymm
    · apply Nat.sInf_le
      change (f' (j + (μ - i))).1 = M
      rw [← hij, show i + (μ - i) = μ by omega, hμ1]
    · apply le_csInf ⟨j + (μ - i), by
        change (f' (j + (μ - i))).1 = M
        rw [← hij, show i + (μ - i) = μ by omega, hμ1]⟩
      intro m hm
      by_contra h
      simp only [not_le] at h
      rcases Nat.lt_or_ge m j with hmj | hmj
      · have := hAf' m hmj.le; simp only [Set.mem_ofPred_eq] at hm this; omega
      · have h1 : f' m = f (i + (m - j)) := by rw [hij, show j + (m - j) = m by omega]
        simp only [Set.mem_ofPred_eq] at hm
        rw [h1] at hm
        have := hμ2 (i + (m - j)) (by omega)
        omega
  rw [hμ]
  simp only [firstHit, hset, ← hij, show i + (μ - i) = μ by omega]

theorem eventuallyBelow_congr_left {f f' g : ℕ → ℤ × ℤ}
    (hf : ∀ n, squareLattice.Adj (f n) (f (n + 1)))
    (hfs : Tendsto (fun n => (f n).1) atTop atTop)
    (hff' : ∃ i j : ℕ, ∀ n, f (i + n) = f' (j + n)) :
    EventuallyBelow f g ↔ EventuallyBelow f' g := by
  have h := firstHit_eventually_eq_of_tail hf hfs hff'
  constructor
  · intro h1; filter_upwards [h1, h] with M h1 h2; rwa [← h2]
  · intro h1; filter_upwards [h1, h] with M h1 h2; rwa [h2]

theorem eventuallyBelow_congr_right {f g g' : ℕ → ℤ × ℤ}
    (hg : ∀ n, squareLattice.Adj (g n) (g (n + 1)))
    (hgs : Tendsto (fun n => (g n).1) atTop atTop)
    (hgg' : ∃ i j : ℕ, ∀ n, g (i + n) = g' (j + n)) :
    EventuallyBelow f g ↔ EventuallyBelow f g' := by
  have h := firstHit_eventually_eq_of_tail hg hgs hgg'
  constructor
  · intro h1; filter_upwards [h1, h] with M h1 h2; rwa [← h2]
  · intro h1; filter_upwards [h1, h] with M h1 h2; rwa [h2]

end AhlbergHoffman.Planar
