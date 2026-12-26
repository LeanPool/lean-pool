/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Plane.PeelRim

/-! # A triangulation, as a set of directed sides

Every region with the properties of `Rim` has a triangulation on its own corners: cut off one
triangle after the other (`Rim.tiling`). The paper proves Lemma 3.1 in another
way.

A directed side `(a, b)` belongs to the triangle on its left, and `th (a, b)` is the third corner of
this triangle. So a triangulation is a finite set `D` of directed sides with one function `th`. -/

@[expose] public section

open Filter Topology

namespace VertexGuards

variable {V : Type*} [Fintype V] [DecidableEq V] {p : V → Pt} {W : Finset (V × V)}

/-- a triangulation of the region with the directed boundary edges `W`, whose corners are among the
points `p` -/
structure Tiling (p : V → Pt) (W : Finset (V × V)) where
  /-- the directed sides of the triangles -/
  D : Finset (V × V)
  /-- the third corner of the triangle on the left of a side -/
  th : V × V → V
  next : ∀ a b, (a, b) ∈ D → (b, th (a, b)) ∈ D ∧ th (b, th (a, b)) = a
  pos : ∀ d ∈ D, 0 < ccw (p d.1) (p d.2) (p (th d))
  /-- a side occurs without its reverse exactly if it is in `W` -/
  bal : ∀ a b, net (ind D) a b = net (ind W) a b
  /-- a triangle contains no corner other than its own three -/
  empty : ∀ d ∈ D, ∀ c, p c ∈ CTri (p d.1) (p d.2) (p (th d)) → c = d.1 ∨ c = d.2 ∨ c = th d

namespace Tiling

variable (T : Tiling p W)

/-- the next side of the same triangle -/
def rho (d : V × V) : V × V := (d.2, T.th d)

variable {T}

omit [Fintype V] in
theorem rho_mem {d : V × V} (hd : d ∈ T.D) : T.rho d ∈ T.D := (T.next d.1 d.2 hd).1

omit [Fintype V] in
theorem rho2 {d : V × V} (hd : d ∈ T.D) : T.rho (T.rho d) = (T.th d, d.1) :=
  Prod.ext rfl (T.next d.1 d.2 hd).2

omit [Fintype V] in
theorem th_rho {d : V × V} (hd : d ∈ T.D) : T.th (T.rho d) = d.1 := (T.next d.1 d.2 hd).2

omit [Fintype V] in
theorem rho3 {d : V × V} (hd : d ∈ T.D) : T.rho (T.rho (T.rho d)) = d := by
  classical
  have h1 := rho2 (rho_mem hd)
  rw [h1]
  exact Prod.ext (th_rho hd) rfl

omit [Fintype V] in
theorem sum_rho [Finite V] {M : Type*} [AddCommMonoid M] (f : V × V → M) :
    ∑ d ∈ T.D, f (T.rho d) = ∑ d ∈ T.D, f d :=
  Finset.sum_nbij' T.rho (fun d => T.rho (T.rho d)) (fun _ h => rho_mem h)
    (fun _ h => rho_mem (rho_mem h)) (fun _ h => rho3 h) (fun _ h => rho3 h) fun _ _ => rfl

/-- the number of triangles over a point, each counted for its three sides, is three times the
number of edges below it -/
theorem tile3 (x : Pt) : (∑ d ∈ T.D, (cr3 (p d.1) (p d.2) (p (T.th d)) x : ℚ)) =
    3 * wind p (ind W) x := by
  have h1 : wind p (ind W) x = ∑ d ∈ T.D, (cr (p d.1) (p d.2) x : ℚ) := by
    rw [← wind_ind]; exact wind_congr (fun a b => (T.bal a b).symm) x
  have h2 : ∑ d ∈ T.D, (cr (p d.2) (p (T.th d)) x : ℚ) = ∑ d ∈ T.D, (cr (p d.1) (p d.2) x : ℚ) :=
    sum_rho (T := T) fun d => (cr (p d.1) (p d.2) x : ℚ)
  have h3 : ∑ d ∈ T.D, (cr (p (T.th d)) (p d.1) x : ℚ) = ∑ d ∈ T.D, (cr (p d.1) (p d.2) x : ℚ) := by
    rw [← sum_rho (T := T) fun d => (cr (p d.1) (p d.2) x : ℚ),
      ← sum_rho (T := T) fun d => (cr (p (T.rho d).1) (p (T.rho d).2) x : ℚ)]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [rho2 hd]
  simp only [cr3, Int.cast_add, Finset.sum_add_distrib]
  rw [h2, h3, h1]; ring

open Classical in
/-- **The triangles cover the region once.** (Each is counted for its three sides.) -/
theorem tile : ∀ᶠ x in Al, (∑ d ∈ T.D, if InTri (p d.1) (p d.2) (p (T.th d)) x then (1 : ℚ) else
  0) =
    3 * wind p (ind W) x := by
  have h1 : ∀ᶠ x in Al, ∀ d ∈ T.D, cr3 (p d.1) (p d.2) (p (T.th d)) x =
      if InTri (p d.1) (p d.2) (p (T.th d)) x then 1 else 0 :=
    (eventually_countable_ball T.D.countable_toSet).2 fun d hd => cr3_eq (T.pos d hd)
  filter_upwards [h1] with x hx
  rw [← tile3 (T := T)]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [hx d hd]; split_ifs <;> simp

/-- inside a triangle the number of edges below a point is positive -/
theorem wind_pos {d : V × V} (hd : d ∈ T.D) : ∀ᶠ x in Al, InTri (p d.1) (p d.2) (p (T.th d)) x →
    0 < wind p (ind W) x := by
  classical
  filter_upwards [T.tile] with x hx h1
  have h2 : (1 : ℚ) ≤ ∑ d ∈ T.D, if InTri (p d.1) (p d.2) (p (T.th d)) x then (1 : ℚ) else 0 := by
    refine le_trans ?_ (Finset.single_le_sum (fun e _ => ?_) hd)
    · simp [h1]
    · split_ifs <;> simp
  rw [hx] at h2
  linarith

end Tiling

theorem two_sum {f : V → V → ℝ} (hf : ∀ a b, f b a = -f a b) (W : Finset (V × V)) :
    2 * ∑ e ∈ W, f e.1 e.2 = ∑ a, ∑ b, (net (ind W) a b : ℝ) * f a b := by
  have h1 : ∑ a, ∑ b, (ind W a b : ℝ) * f a b = ∑ e ∈ W, f e.1 e.2 := by
    have h0 : ∀ a b, (ind W a b : ℝ) = if (a, b) ∈ W then 1 else 0 := by
      intro a b; simp only [ind]; split_ifs <;> simp
    rw [← Finset.sum_product']
    simp only [h0, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext e; simp
  have h2 : ∑ a, ∑ b, (ind W b a : ℝ) * f a b = - ∑ e ∈ W, f e.1 e.2 := by
    rw [← h1, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hf]; ring
  simp only [net, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib]
  rw [h1, h2]; ring

/-- twice the signed area -/
def area (p : V → Pt) (W : Finset (V × V)) : ℝ := ∑ e ∈ W, ccw 0 (p e.1) (p e.2)

theorem area_peel (h : Rim p W) {v w z : V} (E : Ear p W v w z) :
    area p (peelW W v w z) = area p W - ccw (p v) (p w) (p z) := by
  obtain ⟨n1, n2, n3⟩ := E.ne
  have hf : ∀ a b, ccw 0 (p b) (p a) = - ccw 0 (p a) (p b) := by intro a b; simp only [ccw]; ring
  have h1 := two_sum hf (peelW W v w z)
  have h2 := two_sum hf W
  have h3 := two_sum hf (triW v w z)
  have h4 : ∑ e ∈ triW v w z, ccw 0 (p e.1) (p e.2) = ccw (p v) (p w) (p z) := by
    rw [triW, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
    · simp only [ccw, Prod.fst_zero, Prod.snd_zero]; ring
    · simp [n2]
    · simp [n1, n3.symm]
  simp only [E.net_peel h, Rat.cast_sub, sub_mul, Finset.sum_sub_distrib] at h1
  rw [← h2, ← h3, h4] at h1
  unfold area; linarith

omit [Fintype V] in
theorem ind_union {A B : Finset (V × V)} (h : Disjoint A B) (a b : V) :
    ind (A ∪ B) a b = ind A a b + ind B a b := by
  simp only [ind, Finset.mem_union]
  by_cases h1 : (a, b) ∈ A
  · simp [h1, Finset.disjoint_left.1 h h1]
  · simp [h1]

/-- the triangle is put back -/
theorem Tiling.add (h : Rim p W) {v w z : V} (E : Ear p W v w z) (T : Tiling p (peelW W v w z)) :
    Nonempty (Tiling p W) := by
  classical
  obtain ⟨n1, n2, n3⟩ := E.ne
  have D2 : 0 < ccw (p w) (p z) (p v) := by rw [ccw_rot]; exact E.pos
  have D3 : 0 < ccw (p z) (p v) (p w) := by rw [ccw_rot']; exact E.pos
  -- now the number is 0 on the triangle
  have hz : ∀ᶠ x in Al, InTri (p v) (p w) (p z) x → wind p (ind (peelW W v w z)) x = 0 := by
    filter_upwards [E.one, cr3_eq E.pos] with x h1 h2 h3
    rw [E.wind_peel h, h2, h1 h3]; simp [h3]
  have new : ∀ a b c, 0 < ccw (p a) (p b) (p c) →
      (∀ x, InTri (p a) (p b) (p c) x → InTri (p v) (p w) (p z) x) → (a, b) ∉ T.D := by
    intro a b c hD hsub hab
    have hm : (1 / 2 : ℝ) • p a + (1 / 2 : ℝ) • p b ∈ openSegment ℝ (p a) (p b) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have n1 : (GmL (p a) (p b) ((1 / 2 : ℝ) • p a + (1 / 2 : ℝ) • p b)).NeBot :=
      gmL_neBot (ne_of_ccw hD.ne').1 (ccw_seg (openSegment_subset_segment _ _ _ hm)).ge
    have h2 : ∀ᶠ y in GmL (p a) (p b) ((1 / 2 : ℝ) • p a + (1 / 2 : ℝ) • p b), InTri (p a) (p b)
      (p c) y :=
      mem_inf_of_left (inTri_side hD hm)
    have h3 : ∀ᶠ y in GmL (p a) (p b) ((1 / 2 : ℝ) • p a + (1 / 2 : ℝ) • p b),
        InTri (p a) (p b) (p (T.th (a, b))) y := mem_inf_of_left (inTri_side (T.pos _ hab) hm)
    obtain ⟨y, e1, e2, e3, e4⟩ := (h2.and (h3.and ((hz.and (T.wind_pos hab)).filter_mono
      inf_le_right))).exists
    have := e4 e2
    rw [e3 (hsub y e1)] at this
    exact lt_irrefl _ this
  have k1 : (v, w) ∉ T.D := new v w z E.pos fun x hx => hx
  have k2 : (w, z) ∉ T.D := new w z v D2 fun x hx => inTri_rot.1 hx
  have k3 : (z, v) ∉ T.D := new z v w D3 fun x hx => hx.rot
  have hdis : Disjoint T.D (triW v w z) := by
    rw [Finset.disjoint_right]; intro d hd
    simp only [triW, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl <;> assumption
  let th : V × V → V := fun d => if d = (v, w) then z else if d = (w, z) then v else
    if d = (z, v) then w else T.th d
  have t1 : th (v, w) = z := by simp [th]
  have t2 : th (w, z) = v := by simp [th, n1.symm]
  have t3 : th (z, v) = w := by simp [th, n3, n1, n2.symm]
  have t4 : ∀ d ∈ T.D, th d = T.th d := by
    intro d hd
    have h1 : d ≠ (v, w) := fun e => k1 (e ▸ hd)
    have h2 : d ≠ (w, z) := fun e => k2 (e ▸ hd)
    have h3 : d ≠ (z, v) := fun e => k3 (e ▸ hd)
    simp only [th, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
  have cases : ∀ {P : V × V → Prop}, (∀ d ∈ T.D, P d) → P (v, w) → P (w, z) → P (z, v) →
      ∀ d ∈ T.D ∪ triW v w z, P d := by
    intro P h1 h2 h3 h4 d hd
    rcases Finset.mem_union.1 hd with hd | hd
    · exact h1 d hd
    · simp only [triW, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl <;> assumption
  have m1 : (v, w) ∈ T.D ∪ triW v w z := Finset.mem_union_right _ (by simp [triW])
  have m2 : (w, z) ∈ T.D ∪ triW v w z := Finset.mem_union_right _ (by simp [triW])
  have m3 : (z, v) ∈ T.D ∪ triW v w z := Finset.mem_union_right _ (by simp [triW])
  refine ⟨⟨T.D ∪ triW v w z, th, ?_, ?_, ?_, ?_⟩⟩
  · intro a b hab
    refine cases (P := fun d => (d.2, th d) ∈ T.D ∪ triW v w z ∧ th (d.2, th d) = d.1) ?_ ?_ ?_ ?_
      (a, b) hab
    · intro d hd
      have h1 := T.next d.1 d.2 hd
      rw [t4 d hd]
      exact ⟨Finset.mem_union_left _ h1.1, by rw [t4 _ h1.1]; exact h1.2⟩
    · simp only [t1]; exact ⟨m2, t2⟩
    · simp only [t2]; exact ⟨m3, t3⟩
    · simp only [t3]; exact ⟨m1, t1⟩
  · refine cases (fun d hd => ?_) ?_ ?_ ?_
    · rw [t4 d hd]; exact T.pos d hd
    · rw [t1]; exact E.pos
    · rw [t2]; exact D2
    · rw [t3]; exact D3
  · intro a b
    have h1 := T.bal a b
    rw [E.net_peel h] at h1
    simp only [net] at h1 ⊢
    rw [ind_union hdis, ind_union hdis]
    linarith
  · refine cases (fun d hd => ?_) ?_ ?_ ?_
    · rw [t4 d hd]; exact T.empty d hd
    · rw [t1]; exact E.empty
    · rw [t2]; intro c hc; simp only [cTri_rot] at hc; have := E.empty c hc; tauto
    · rw [t3]; intro c hc; simp only at hc; rw [← cTri_rot] at hc; have := E.empty c hc; tauto

/-- **Every region has a triangulation on its own corners**, as a set of directed sides. -/
theorem Rim.tiling (h : Rim p W) : Nonempty (Tiling p W) := by
  classical
  have wf : WellFounded fun A B : Finset (V × V) => area p A < area p B :=
    Finite.wellFounded_of_trans_of_irrefl _
  induction W using wf.induction with
  | _ W ih =>
    rcases W.eq_empty_or_nonempty with rfl | hW
    · exact ⟨⟨∅, fun d => d.1, by simp, by simp, fun _ _ => rfl, by simp⟩⟩
    · obtain ⟨v, w, z, E⟩ := h.exists_ear hW
      obtain ⟨T⟩ := ih _ (by rw [area_peel h E]; linarith [E.pos]) (h.peel E)
      exact T.add h E

end VertexGuards
