/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Plane.Tiling

/-! # How the triangles of a triangulation meet

The last statement of Lemma 3.1. `Tiling.apart`: two triangles have no inner
point in common. `Tiling.meet`: a common point of two different triangles is a common corner or lies
on a common side. -/

@[expose] public section

open Filter Topology

namespace VertexGuards

theorem convex_cTri (p q r : Pt) : Convex ℝ (CTri p q r) := by
  have h : ∀ a b : Pt, Convex ℝ {x | 0 ≤ ccw a b x} := by
    intro a b x hx y hy s t hs ht hst
    change 0 ≤ ccw _ _ _
    rw [ccw_combo _ _ _ _ hst]
    exact add_nonneg (mul_nonneg hs hx) (mul_nonneg ht hy)
  exact (h p q).inter ((h q r).inter (h r p))

theorem cTri_hull {p q r : Pt} (h : 0 < ccw p q r) : convexHull ℝ {p, q, r} = CTri p q r := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ (convex_cTri p q r)
    rintro x (rfl | rfl | rfl)
    · exact left_mem_cTri h
    · exact mid_mem_cTri h
    · exact right_mem_cTri h
  · intro x hx
    have h1 := (convex_convexHull ℝ ({p, q, r} : Set Pt)).sum_mem (t := Finset.univ)
      (w := ![ccw q r x / ccw p q r, ccw r p x / ccw p q r, ccw p q x / ccw p q r]) (z := ![p, q,
        r])
      (by
        intro i _; fin_cases i
        · exact div_nonneg hx.2.1 h.le
        · exact div_nonneg hx.2.2 h.le
        · exact div_nonneg hx.1 h.le)
      (by
        rw [Fin.sum_univ_three]; simp only [Matrix.cons_val]
        rw [← add_div, ← add_div, div_eq_one_iff_eq h.ne']
        linarith [ccw_add p q r x])
      (by
        intro i _; apply subset_convexHull
        fin_cases i <;> simp)
    rw [Fin.sum_univ_three] at h1
    simp only [Matrix.cons_val] at h1
    rwa [← bary h.ne' x] at h1

variable {V : Type*} [Fintype V] [DecidableEq V] {p : V → Pt} {W : Finset (V × V)}

namespace Tiling

variable {T : Tiling p W}

/-- the closed triangle on the left of a side -/
def cl (T : Tiling p W) (d : V × V) : Set Pt := CTri (p d.1) (p d.2) (p (T.th d))

/-- the open triangle on the left of a side -/
def op (T : Tiling p W) (d : V × V) : Set Pt := {x | InTri (p d.1) (p d.2) (p (T.th d)) x}

omit [Fintype V] in
theorem op_rho [Finite V] {d : V × V} (hd : d ∈ T.D) : T.op (T.rho d) = T.op d := by
  classical
  ext x
  have h : T.th (T.rho d) = d.1 := th_rho hd
  simp only [op, Set.mem_ofPred_eq, h]
  exact inTri_rot

omit [Fintype V] in
theorem cl_rho [Finite V] {d : V × V} (hd : d ∈ T.D) : T.cl (T.rho d) = T.cl d := by
  classical
  have h : T.th (T.rho d) = d.1 := th_rho hd
  simp only [cl, h]
  exact cTri_rot

/-- `e` is a side of the triangle of `d` -/
def Sib (T : Tiling p W) (d e : V × V) : Prop := e = d ∨ e = T.rho d ∨ e = T.rho (T.rho d)

omit [Fintype V] in
theorem rho_ne [Finite V] {d : V × V} (hd : d ∈ T.D) :
    T.rho d ≠ d ∧ T.rho (T.rho d) ≠ d ∧ T.rho (T.rho d) ≠ T.rho d := by
  classical
  obtain ⟨h1, h2, h3⟩ := ne_of_ccw (T.pos d hd).ne'
  have k1 : d.1 ≠ d.2 := fun e => h1 (by rw [e])
  have k2 : d.2 ≠ T.th d := fun e => h2 (by rw [← e])
  have k3 : T.th d ≠ d.1 := fun e => h3 (by rw [e])
  rw [rho2 hd]
  refine ⟨fun e => k1 ?_, fun e => k3 ?_, fun e => k2 ?_⟩
  · exact (Prod.ext_iff.1 e).1.symm
  · exact (Prod.ext_iff.1 e).1
  · exact (Prod.ext_iff.1 e).1.symm

/-- two triangles have no inner point in common -/
theorem apart {d e : V × V} (hd : d ∈ T.D) (he : e ∈ T.D) (hne : ¬ T.Sib d e)
    (h01 : ∀ᶠ x in Al, wind p (ind W) x = 0 ∨ wind p (ind W) x = 1) : Disjoint (T.op d) (T.op e)
      := by
  classical
  rw [Set.disjoint_left]
  intro x hx hx'
  obtain ⟨y, ⟨h1, h2⟩, h3, h4⟩ := exists_gm ((isOpen_inTri _ _ _).inter (isOpen_inTri _ _ _))
    ⟨x, hx, hx'⟩ (T.tile.and h01)
  simp only [Sib, not_or] at hne
  obtain ⟨n1, n2, n3⟩ := rho_ne hd
  have hsub : ({d, T.rho d, T.rho (T.rho d), e} : Finset (V × V)) ⊆ T.D := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact hd
    · exact rho_mem hd
    · exact rho_mem (rho_mem hd)
    · exact he
  have hm : ∀ f, y ∈ T.op f → (if InTri (p f.1) (p f.2) (p (T.th f)) y then (1 : ℚ) else 0) = 1 :=
    fun f hf => ite_eq_left hf
  have h5 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun f : V × V =>
    if InTri (p f.1) (p f.2) (p (T.th f)) y then (1 : ℚ) else 0) hsub
    (fun f _ _ => by split_ifs <;> simp)
  rw [h3, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton,
    hm d h1, hm _ (by rw [op_rho hd]; exact h1),
    hm _ (by rw [op_rho (rho_mem hd), op_rho hd]; exact h1), hm e h2] at h5
  · rcases h4 with h4 | h4 <;> rw [h4] at h5 <;> norm_num at h5
  · simp only [Finset.mem_singleton]; exact fun e => hne.2.2 e.symm
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨n3.symm, fun e => hne.2.1 e.symm⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨n1.symm, n2.symm, fun e => hne.1 e.symm⟩

/-- a closed triangle does not meet another open one -/
theorem apart' {d e : V × V} (hd : d ∈ T.D) (he : e ∈ T.D) (hne : ¬ T.Sib d e)
    (h01 : ∀ᶠ x in Al, wind p (ind W) x = 0 ∨ wind p (ind W) x = 1) : Disjoint (T.cl d) (T.op e)
      := by
  rw [Set.disjoint_left]
  intro x hx hx'
  obtain ⟨y, h1, h2⟩ := near_inTri (T.pos d hd) hx ((isOpen_inTri _ _ _).mem_nhds hx')
  exact Set.disjoint_left.1 (T.apart hd he hne h01) h2 h1

omit [Fintype V] in
theorem Sib.symm [Finite V] {d e : V × V} (hd : d ∈ T.D) (h : T.Sib d e) : T.Sib e d := by
  classical
  rcases h with rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inr (rho3 hd).symm)
  · exact .inr (.inl (rho3 hd).symm)

/-- the corners of the triangle on the left of a side -/
def cor (T : Tiling p W) (d : V × V) : Finset V := {d.1, d.2, T.th d}

omit [Fintype V] in
theorem mem_cor {d : V × V} {c : V} : c ∈ T.cor d ↔ c = d.1 ∨ c = d.2 ∨ c = T.th d := by
  classical
  simp [cor]

omit [Fintype V] in
theorem cor_rho [Finite V] {d : V × V} (hd : d ∈ T.D) : T.cor (T.rho d) = T.cor d := by
  classical
  ext c
  have h : T.th (T.rho d) = d.1 := th_rho hd
  rw [mem_cor, mem_cor, h]
  simp only [rho]; tauto

omit [Fintype V] in
theorem Sib.cor [Finite V] {d e : V × V} (hd : d ∈ T.D) (h : T.Sib d e) : T.cor e = T.cor d := by
  classical
  rcases h with rfl | rfl | rfl
  · rfl
  · exact cor_rho hd
  · rw [cor_rho (rho_mem hd), cor_rho hd]

omit [Fintype V] in
/-- a point of a closed triangle lies inside it or on one of its sides -/
theorem on_side [Finite V] {d : V × V} (hd : d ∈ T.D) {x : Pt} (hx : x ∈ T.cl d) (h : x ∉ T.op d) :
    ∃ e ∈ T.D, T.Sib d e ∧ x ∈ segment ℝ (p e.1) (p e.2) := by
  classical
  by_contra h1
  push Not at h1
  refine h (inTri_of_cTri (T.pos d hd) hx (h1 d hd (.inl rfl)) (h1 _ (rho_mem hd) (.inr (.inl
    rfl))) ?_)
  have h2 := h1 _ (rho_mem (rho_mem hd)) (.inr (.inr rfl))
  rwa [rho2 hd] at h2

/-- **A common point of two triangles is a common corner or lies on a common side.** -/
theorem meet (hi : Function.Injective p) {d e : V × V} (hd : d ∈ T.D) (he : e ∈ T.D) (hne : ¬
  T.Sib d e)
    (h01 : ∀ᶠ x in Al, wind p (ind W) x = 0 ∨ wind p (ind W) x = 1) {x : Pt} (hx : x ∈ T.cl d)
    (hx' : x ∈ T.cl e) : (∃ c ∈ T.cor d ∩ T.cor e, x = p c) ∨
      ∃ a ∈ T.cor d ∩ T.cor e, ∃ b ∈ T.cor d ∩ T.cor e, x ∈ segment ℝ (p a) (p b) := by
  have hne' : ¬ T.Sib e d := fun h => hne (h.symm he)
  obtain ⟨d', hd', hs, hxd⟩ := on_side hd hx fun h => Set.disjoint_left.1 (T.apart' he hd hne'
    h01) hx' h
  obtain ⟨e', he', hs', hxe⟩ := on_side he hx' fun h => Set.disjoint_left.1 (T.apart' hd he hne
    h01) hx h
  have cd := hs.cor hd
  have ce := hs'.cor he
  -- a corner of one triangle in the other is a common corner
  have k : ∀ c, x = p c → c ∈ T.cor d ∩ T.cor e := by
    rintro c rfl
    rw [Finset.mem_inter, mem_cor, mem_cor]
    exact ⟨T.empty d hd c hx, T.empty e he c hx'⟩
  by_cases h1 : ∃ c, x = p c
  · obtain ⟨c, hc⟩ := h1; exact .inl ⟨c, k c hc, hc⟩
  push Not at h1
  have ho := mem_openSegment_of_ne_left_right (fun e => h1 _ e.symm) (fun e => h1 _ e.symm) hxd
  have ho' := mem_openSegment_of_ne_left_right (fun e => h1 _ e.symm) (fun e => h1 _ e.symm) hxe
  have cl' : T.cl d' = T.cl d := by
    rcases hs with rfl | rfl | rfl
    · rfl
    · exact cl_rho hd
    · rw [cl_rho (rho_mem hd), cl_rho hd]
  have op' : T.op e' = T.op e := by
    rcases hs' with rfl | rfl | rfl
    · rfl
    · exact op_rho he
    · rw [op_rho (rho_mem he), op_rho he]
  have h2 := side_cross' hi (T.pos e' he') (T.empty e' he') (side_thin hi (T.pos d' hd') (T.empty
    d' hd'))
    (fun y hy hy' => by
      have h3 : y ∈ T.cl d := by rw [← cl']; exact side_sub (T.pos d' hd') hy
      have h4 : y ∈ T.op e := by rw [← op']; exact hy'
      exact Set.disjoint_left.1 (T.apart' hd he hne h01) h3 h4) ho ho'
  have m1 : d'.1 ∈ T.cor d := by rw [← cd, mem_cor]; exact .inl rfl
  have m2 : d'.2 ∈ T.cor d := by rw [← cd, mem_cor]; exact .inr (.inl rfl)
  have m3 : e'.1 ∈ T.cor e := by rw [← ce, mem_cor]; exact .inl rfl
  have m4 : e'.2 ∈ T.cor e := by rw [← ce, mem_cor]; exact .inr (.inl rfl)
  refine .inr ⟨d'.1, ?_, d'.2, ?_, hxd⟩ <;> rw [Finset.mem_inter]
  · rcases h2 with h2 | h2
    · exact ⟨m1, by rw [h2.1]; exact m3⟩
    · exact ⟨m1, by rw [h2.1]; exact m4⟩
  · rcases h2 with h2 | h2
    · exact ⟨m2, by rw [h2.2]; exact m4⟩
    · exact ⟨m2, by rw [h2.2]; exact m3⟩

end Tiling

end VertexGuards
