/-
Copyright (c) 2026 Nicholas Amirsoleimani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Amirsoleimani
-/
module

public import LeanPool.VertexGuards.Plane.Step

/-! # After a triangle is cut off, what is left has the properties of `Rim` again

This is `Rim.peel`. With it, `Rim.tiling` in `Plane/Tiling.lean` cuts off triangle after triangle.
-/

@[expose] public section

open Filter Topology

namespace VertexGuards

variable {V : Type*} [Fintype V] [DecidableEq V] {p : V → Pt} {W : Finset (V × V)}

omit [DecidableEq V] in
theorem cyc_iff {c : V → V → ℚ} : Cyc c ↔ ∀ a, ∑ b, net c a b = 0 := by
  simp only [Cyc, net, Finset.sum_sub_distrib, sub_eq_zero]

theorem cyc_triW {v w z : V} (h1 : v ≠ w) (h2 : w ≠ z) (h3 : z ≠ v) : Cyc (ind (triW v w z)) := by
  have e : ∀ a b, ind (triW v w z) a b = (if a = v then if b = w then 1 else 0 else 0) +
      (if a = w then if b = z then 1 else 0 else 0) + (if a = z then if b = v then 1 else 0 else
        0) := by
    intro a b
    simp only [ind, triW, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    by_cases a1 : a = v
    · subst a1; simp [h1, h3.symm]
    · by_cases a2 : a = w
      · subst a2; simp [h2, a1]
      · by_cases a3 : a = z
        · subst a3; simp [h2.symm, h3]
        · simp [a1, a2, a3]
  intro a
  simp only [e, Finset.sum_add_distrib]
  have k : ∀ x y : V, (∑ b, if a = x then if b = y then (1 : ℚ) else 0 else 0) = if a = x then 1
    else 0 := by
    intro x y; split_ifs <;> simp
  have k' : ∀ x y : V, (∑ b, if b = x then if a = y then (1 : ℚ) else 0 else 0) = if a = y then 1
    else 0 := by
    intro x y; simp
  rw [k, k, k, k', k', k']; ring

theorem Rim.peel (h : Rim p W) {v w z : V} (E : Ear p W v w z) : Rim p (peelW W v w z) := by
  classical
  obtain ⟨n1, n2, n3⟩ := E.ne
  have hzw := E.zw h
  have hvz := E.vz h
  -- the triangle, read from its two other sides
  have D2 : 0 < ccw (p w) (p z) (p v) := by rw [ccw_rot]; exact E.pos
  have D3 : 0 < ccw (p z) (p v) (p w) := by rw [ccw_rot']; exact E.pos
  have e2 : ∀ d, p d ∈ CTri (p w) (p z) (p v) → d = w ∨ d = z ∨ d = v := by
    intro d hd; rw [cTri_rot] at hd; have := E.empty d hd; tauto
  have e3 : ∀ d, p d ∈ CTri (p z) (p v) (p w) → d = z ∨ d = v ∨ d = w := by
    intro d hd; rw [← cTri_rot] at hd; have := E.empty d hd; tauto
  have f2 : ∀ d e, (d, e) ∈ W → ∀ x ∈ segment ℝ (p d) (p e), ¬ InTri (p w) (p z) (p v) x :=
    fun d e hde x hx hx' => E.free d e hde x hx (inTri_rot.1 hx')
  have f3 : ∀ d e, (d, e) ∈ W → ∀ x ∈ segment ℝ (p d) (p e), ¬ InTri (p z) (p v) (p w) x :=
    fun d e hde x hx hx' => E.free d e hde x hx hx'.rot
  have hcr : ∀ᶠ x in Al, cr3 (p v) (p w) (p z) x = if InTri (p v) (p w) (p z) x then 1 else 0 := by
    filter_upwards [cr3_eq E.pos] with x hx
    rw [hx]
  have hval : ∀ᶠ x in Al, wind p (ind (peelW W v w z)) x = 0 ∨ wind p (ind (peelW W v w z)) x = 1
    := by
    filter_upwards [h.val, E.one, hcr] with x h1 h2 h3
    rw [E.wind_peel h, h3]
    by_cases h4 : InTri (p v) (p w) (p z) x
    · rw [h2 h4]; simp [h4]
    · simpa [h4] using h1
  have hle : ∀ᶠ x in Al, wind p (ind W) x = 0 → wind p (ind (peelW W v w z)) x = 0 := by
    filter_upwards [E.one, hcr] with x h2 h3 h1
    rw [E.wind_peel h, h3]
    by_cases h4 : InTri (p v) (p w) (p z) x
    · rw [h2 h4] at h1; exact (one_ne_zero h1).elim
    · simpa [h4] using h1
  have hcyc : Cyc (ind (peelW W v w z)) := by
    rw [cyc_iff]; intro a
    simp only [E.net_peel h, Finset.sum_sub_distrib]
    rw [cyc_iff.1 h.cyc a, cyc_iff.1 (cyc_triW n1 n2 n3) a, sub_self]
  have hthin : ∀ a b c, (a, b) ∈ peelW W v w z → p c ∉ openSegment ℝ (p a) (p b) := by
    intro a b c hab
    rcases mem_peelW.1 hab with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h.thin a b c h1.1
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      rw [openSegment_symm]; exact side_thin h.inj D2 e2 c
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      rw [openSegment_symm]; exact side_thin h.inj D3 e3 c
  -- old edges against new sides
  have o1 : ∀ a b, (a, b) ∈ W → (a, b) ≠ (w, z) →
      Disjoint (openSegment ℝ (p a) (p b)) (openSegment ℝ (p z) (p w)) := by
    intro a b hab hne
    rw [Set.disjoint_left]; intro x hx hx'
    rw [openSegment_symm] at hx'
    rcases h.side_cross D2 e2 f2 hab hx hx' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne rfl
    · exact hzw hab
  have o2 : ∀ a b, (a, b) ∈ W → (a, b) ≠ (z, v) →
      Disjoint (openSegment ℝ (p a) (p b)) (openSegment ℝ (p v) (p z)) := by
    intro a b hab hne
    rw [Set.disjoint_left]; intro x hx hx'
    rw [openSegment_symm] at hx'
    rcases h.side_cross D3 e3 f3 hab hx hx' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne rfl
    · exact hvz hab
  have o3 : Disjoint (openSegment ℝ (p z) (p w)) (openSegment ℝ (p v) (p z)) := by
    rw [Set.disjoint_left]; rintro x hx ⟨s, t, hs, ht, hst, e⟩
    rw [openSegment_symm] at hx
    have h1 := ccw_seg (openSegment_subset_segment _ _ _ hx)
    rw [← e, ccw_combo _ _ _ _ hst, ccw_self_right, mul_zero, add_zero] at h1
    exact (mul_pos hs D2).ne' h1
  refine ⟨h.inj, ?_, hcyc, hthin, ?_, hval, ?_⟩
  · intro a b hab hba
    rcases mem_peelW.1 hab with h1 | ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases mem_peelW.1 hba with h2 | ⟨h2, _⟩ | ⟨h2, _⟩
    · exact h.asym _ _ h1.1 h2.1
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2; exact h1.2.2.1 rfl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2; exact h1.2.2.2 rfl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1; exact h2.2.2.1 rfl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1; exact n2 (Prod.mk.inj h2).1
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1; exact n1 (Prod.mk.inj h2).1.symm
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1; exact h2.2.2.2 rfl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1; exact n1 (Prod.mk.inj h2).2
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1; exact n3 (Prod.mk.inj h2).1
  · rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd hne
    rcases mem_peelW.1 hab with h1 | ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases mem_peelW.1 hcd with h2 | ⟨h2, _⟩ | ⟨h2, _⟩
    · exact h.dis _ h1.1 _ h2.1 hne
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2; exact o1 _ _ h1.1 h1.2.2.1
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2; exact o2 _ _ h1.1 h1.2.2.2
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1; exact (o1 _ _ h2.1 h2.2.2.1).symm
    · exact (hne (h1.trans h2.symm)).elim
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2; exact o3
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1; exact (o2 _ _ h2.1 h2.2.2.2).symm
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2; exact o3.symm
    · exact (hne (h1.trans h2.symm)).elim
  · intro c hc
    by_cases hOn : ∃ b, (c, b) ∈ W
    · -- `c` has lost its edges: near `c` the number is constant, and it is 0 beside the old edge
      obtain ⟨b, hb⟩ := hOn
      have hin : ∀ a, (a, c) ∉ peelW W v w z := by
        intro a ha
        have h1 := hcyc c
        rw [Finset.sum_eq_zero fun d _ => by simp [ind, hc d]] at h1
        have h3 : ind (peelW W v w z) a c ≤ ∑ d, ind (peelW W v w z) d c :=
          Finset.single_le_sum (f := fun d => ind (peelW W v w z) d c)
            (fun d _ => by simp only [ind]; split_ifs <;> simp) (Finset.mem_univ a)
        rw [← h1] at h3
        simp [ind, ha] at h3
        linarith
      have h1 : p c ∈ (trace p (ind (peelW W v w z)))ᶜ := by
        rintro hz
        obtain ⟨a, b, h2, h3⟩ := Rim.trace_mem hz
        refine hthin a b c h2 (mem_openSegment_of_ne_left_right (fun e => ?_) (fun e => ?_) h3)
        · rw [h.inj e] at h2; exact hc _ h2
        · rw [h.inj e] at h2; exact hin _ h2
      obtain ⟨r, hr⟩ := wind_lc h.inj hcyc (p c) h1
      obtain ⟨s, t, hs, ht, hst, hm⟩ := near_end (b := p b) (gm_spread hr)
      have hmo : s • p c + t • p b ∈ openSegment ℝ (p c) (p b) := ⟨s, t, hs, ht, hst, rfl⟩
      have hpne : p b ≠ p c := fun e => h.ne hb (h.inj e.symm)
      have n1 : (GmL (p b) (p c) (s • p c + t • p b)).NeBot := gmL_neBot hpne
        (by rw [ccw_swap, ccw_seg (openSegment_subset_segment _ _ _ hmo), neg_zero])
      have hm' : ∀ᶠ y in Gm (s • p c + t • p b), wind p (ind (peelW W v w z)) y = r := hm
      obtain ⟨y, g1, g2, g3⟩ := (((h.sides hb hmo).2).and ((hm'.filter_mono (gmL_le _ _ _)).and
        (hle.filter_mono inf_le_right))).exists
      have : r = 0 := by rw [← g2, g3 g1]
      rw [this] at hr; exact hr
    · filter_upwards [h.dead c fun b hb => hOn ⟨b, hb⟩, ae_gm hle (p c)] with y h1 h2 using h2 h1

end VertexGuards
