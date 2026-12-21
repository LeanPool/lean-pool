/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.AllOrders.Complement

/-! # Cover -/

@[expose] public section

open Finset Fdf
noncomputable section

namespace FonDerFlaassV2

open scoped Classical in
private theorem triple_conditions {V : Type} {G : V → V → Prop} (ho : oriented G)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : globalGood G {a, b, c}) :
    (adj G a b ∨ adj G a c) ∧ (adj G b a ∨ adj G b c) ∧ (adj G c a ∨ adj G c b) ∧
      ¬ (G a b ∧ G a c) ∧ ¬ (G b a ∧ G b c) ∧ ¬ (G c a ∧ G c b) := by
  have nonisolated (u v w : V) (hset : ({u, v, w} : Finset V) = {a, b, c}) :
      adj G u v ∨ adj G u w := by
    obtain ⟨x, hx, hxedge⟩ := h.1 u (hset ▸ mem_insert_self _ _)
    rw [← hset] at hx
    rcases mem_insert.mp hx with hxu | hx
    · subst x
      exact False.elim (hxedge.elim (ho.1 u) (ho.1 u))
    rcases mem_insert.mp hx with rfl | hx
    · exact Or.inl hxedge
    exact Or.inr (mem_singleton.mp hx ▸ hxedge)
  have hn (u v w : V) (hset : ({u, v, w} : Finset V) = {a, b, c}) (hne : v ≠ w) :
      ¬ (G u v ∧ G u w) := by
    rintro ⟨h1, h2⟩
    have h2' := hset.symm ▸ h.2
    exact hne (h2' u (by simp) v (by simp) w (by simp) h1 h2)
  have hbset : ({b, a, c} : Finset V) = {a, b, c} := insert_comm _ _ _
  have hcset : ({c, a, b} : Finset V) = {a, b, c} := by
    ext x
    simp only [mem_insert, mem_singleton]
    tauto
  exact ⟨nonisolated a b c rfl, nonisolated b a c hbset, nonisolated c a b hcset,
    hn a b c rfl hbc, hn b a c hbset hac, hn c a b hcset hab⟩

open scoped Classical in
theorem not_four_good {V : Type} {G : V → V → Prop}
    (ho : oriented G) (hc : clean G) (a b c d : V)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h1 : globalGood G {a, b, c}) (h2 : globalGood G {a, b, d})
    (h3 : globalGood G {a, c, d}) (h4 : globalGood G {b, c, d}) : False := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := triple_conditions ho hab hac hbc h1
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := triple_conditions ho hab had hbd h2
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := triple_conditions ho hac had hcd h3
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := triple_conditions ho hbc hbd hcd h4
  simp only [adj] at p1 p2 p3 q1 q2 q3 r1 r2 r3 s1 s2 s3
  have orientation_ab : ¬ (G a b ∧ G b a) :=
    fun ⟨h, k⟩ => ho.2 _ _ h k
  have orientation_ac : ¬ (G a c ∧ G c a) :=
    fun ⟨h, k⟩ => ho.2 _ _ h k
  have orientation_ad : ¬ (G a d ∧ G d a) :=
    fun ⟨h, k⟩ => ho.2 _ _ h k
  have orientation_bc : ¬ (G b c ∧ G c b) :=
    fun ⟨h, k⟩ => ho.2 _ _ h k
  have orientation_bd : ¬ (G b d ∧ G d b) :=
    fun ⟨h, k⟩ => ho.2 _ _ h k
  have orientation_cd : ¬ (G c d ∧ G d c) :=
    fun ⟨h, k⟩ => ho.2 _ _ h k
  have cycle_bcd : ¬ (G a b ∧ G b c ∧ G c d ∧ G d a ∧
      ¬ G a c ∧ ¬ G c a ∧ ¬ G b d ∧ ¬ G d b) := by
    intro edges
    exact hc ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, edges⟩
  have cycle_bdc : ¬ (G a b ∧ G b d ∧ G d c ∧ G c a ∧
      ¬ G a d ∧ ¬ G d a ∧ ¬ G b c ∧ ¬ G c b) := by
    intro edges
    exact hc ⟨a, b, d, c, hab, had, hac, hbd, hbc, (Ne.symm hcd), edges⟩
  have cycle_cbd : ¬ (G a c ∧ G c b ∧ G b d ∧ G d a ∧
      ¬ G a b ∧ ¬ G b a ∧ ¬ G c d ∧ ¬ G d c) := by
    intro edges
    exact hc ⟨a, c, b, d, hac, hab, had, (Ne.symm hbc), hcd, hbd, edges⟩
  have cycle_cdb : ¬ (G a c ∧ G c d ∧ G d b ∧ G b a ∧
      ¬ G a d ∧ ¬ G d a ∧ ¬ G c b ∧ ¬ G b c) := by
    intro edges
    exact hc ⟨a, c, d, b, hac, had, hab, hcd, (Ne.symm hbc), (Ne.symm hbd), edges⟩
  have cycle_dbc : ¬ (G a d ∧ G d b ∧ G b c ∧ G c a ∧
      ¬ G a b ∧ ¬ G b a ∧ ¬ G d c ∧ ¬ G c d) := by
    intro edges
    exact hc ⟨a, d, b, c, had, hab, hac, (Ne.symm hbd), (Ne.symm hcd), hbc, edges⟩
  have cycle_dcb : ¬ (G a d ∧ G d c ∧ G c b ∧ G b a ∧
      ¬ G a c ∧ ¬ G c a ∧ ¬ G d b ∧ ¬ G b d) := by
    intro edges
    exact hc ⟨a, d, c, b, had, hac, hab, (Ne.symm hcd), (Ne.symm hbd), (Ne.symm hbc), edges⟩
  clear ho hc hab hac had hbc hbd hcd h1 h2 h3 h4
  rcases p1 with (edge | edge) | (edge | edge) <;> grind (splits := 40) only

open scoped Classical in
private theorem triple_in_complement {N : ℕ} (G : Fin N → Fin N → Prop)
    (a b c : Fin N) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : ¬ globalGood G {a, b, c}) : {a, b, c} ∈ complement N G := by
  apply mem_filter.mpr
  refine ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, h⟩
  exact card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩

open scoped Classical in
theorem complement_covers_four {N : ℕ} (G : Fin N → Fin N → Prop)
    (ho : oriented G) (hc : clean G) (a b c d : Fin N)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    {a, b, c} ∈ complement N G ∨ {a, b, d} ∈ complement N G ∨
      {a, c, d} ∈ complement N G ∨ {b, c, d} ∈ complement N G := by
  by_cases h1 : globalGood G {a, b, c}
  · by_cases h2 : globalGood G {a, b, d}
    · by_cases h3 : globalGood G {a, c, d}
      · right; right; right
        apply triple_in_complement G b c d hbc hbd hcd
        intro h4
        exact not_four_good ho hc a b c d hab hac had hbc hbd hcd
          (by convert h1 using 1; ext x; simp)
          (by convert h2 using 1; ext x; simp)
          (by convert h3 using 1; ext x; simp)
          (by convert h4 using 1; ext x; simp)
      · exact Or.inr (Or.inr (Or.inl (triple_in_complement G a c d hac had hcd h3)))
    · exact Or.inr (Or.inl (triple_in_complement G a b d hab had hbd h2))
  · exact Or.inl (triple_in_complement G a b c hab hac hbc h1)

open scoped Classical in
theorem fdf_exact_four (G : Fin 4 → Fin 4 → Prop) (ho : oriented G) (hc : clean G) :
    2 * (FDF 4 G).card ≤ fdfExactBound2 4 := by
  have h := complement_covers_four G ho hc 0 1 2 3 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have hne : (complement 4 G).Nonempty := by
    rcases h with h | h | h | h <;> exact ⟨_, h⟩
  have hp := card_pos.mpr hne
  have hs := fdf_add_complement_card 4 G
  norm_num [Nat.choose] at hs
  norm_num [fdfExactBound2]
  omega

end FonDerFlaassV2
