/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alegonca
-/
module

public import LeanPool.ModK.Lists

/-!
# The `1 mod k` chromatic index of `d`-degenerate graphs

Theorem 1 of arXiv 2612.35798: every `d`-degenerate graph has a `1 mod k` edge colouring with
`k + 2d - 2` colours.
-/

@[expose] public section
open Finset

namespace ModK

variable {V α : Type*} [Fintype V] [DecidableEq α]

/-- The processing argument: vertices are handled from the last one in the order `r` downwards. -/
public theorem process (G : SimpleGraph V) [DecidableRel G.Adj] (k d : ℕ) (hk : 2 ≤ k) (hd : 1 ≤ d)
    [Fintype α] [Inhabited α] (hα : Fintype.card α = k + 2 * d - 2)
    (r : V → ℕ) (hr : Function.Injective r)
    (hdeg : ∀ v, (univ.filter (fun u => G.Adj v u ∧ r v < r u)).card ≤ d) :
    ∀ (n : ℕ) (P : Finset V), P.card = n → (∀ x ∈ P, ∀ u ∉ P, r u < r x) →
      ∃ c : V → V → α, (∀ x y, c x y = c y x) ∧
        (∀ x ∈ P, ∀ a, Ok k (univ.filter (fun u => G.Adj x u ∧ c x u = a)).card) ∧
        (∀ x ∉ P, ∀ u ∈ P, ∀ w ∈ P, G.Adj x u → G.Adj x w → c x u = c x w → u = w) := by
  classical
  intro n
  induction n with
  | zero =>
    intro P hP _
    have : P = ∅ := card_eq_zero.mp hP
    subst this
    exact ⟨fun _ _ => default, fun _ _ => rfl, by simp, by simp⟩
  | succ n ih =>
    intro P hP hup
    obtain ⟨v, hvP, hvmin⟩ := exists_min_image P r (card_pos.mp (by omega))
    have hlt : ∀ x ∈ P, x ≠ v → r v < r x := fun x hx hne =>
      lt_of_le_of_ne (hvmin x hx) (fun h => hne (hr h).symm)
    obtain ⟨c, hsym, ha, hb⟩ := ih (P.erase v) (by rw [card_erase_of_mem hvP, hP]; rfl) (by
      intro x hx u hu
      have hxP := mem_of_mem_erase hx
      by_cases huP : u ∈ P
      · have : u = v := by
          by_contra h
          exact hu (mem_erase.mpr ⟨h, huP⟩)
        subst this
        exact hlt x hxP (ne_of_mem_erase hx)
      · exact hup x hxP u huP)
    obtain ⟨Npre, hNmem⟩ : ∃ N : Finset V, ∀ u, u ∈ N ↔ G.Adj v u ∧ u ∈ P :=
      ⟨univ.filter (fun u => G.Adj v u ∧ u ∈ P), by simp⟩
    obtain ⟨U, hUmem⟩ : ∃ U : Finset V, ∀ u, u ∈ U ↔ G.Adj v u ∧ u ∉ P :=
      ⟨univ.filter (fun u => G.Adj v u ∧ u ∉ P), by simp⟩
    have hvU : v ∉ U := fun h => G.irrefl ((hUmem v).mp h).1
    have hAcard : (Npre.image (c v)).card ≤ d := by
      refine card_image_le.trans ((card_le_card ?_).trans (hdeg v))
      intro u hu
      have := (hNmem u).mp hu
      exact mem_filter.mpr ⟨mem_univ _, this.1, hlt u this.2 (G.ne_of_adj this.1).symm⟩
    obtain ⟨L, hL⟩ : ∃ L : V → Finset α, ∀ x, L x =
        ((univ.filter (fun w => G.Adj x w ∧ w ∈ P.erase v)).image (c x))ᶜ := ⟨_, fun _ => rfl⟩
    have hLcard : ∀ x ∈ U, k + d - 1 ≤ (L x).card := by
      intro x hx
      obtain ⟨hvx, hxP⟩ := (hUmem x).mp hx
      have h1 : (insert v (univ.filter (fun w => G.Adj x w ∧ w ∈ P.erase v))).card ≤ d := by
        refine (card_le_card ?_).trans (hdeg x)
        intro w hw
        rcases mem_insert.mp hw with rfl | hw
        · exact mem_filter.mpr ⟨mem_univ _, hvx.symm, hup w hvP x hxP⟩
        · have := (mem_filter.mp hw).2
          exact mem_filter.mpr ⟨mem_univ _, this.1, hup w (mem_of_mem_erase this.2) x hxP⟩
      rw [card_insert_of_notMem (by simp)] at h1
      have h2 : ((univ.filter (fun w => G.Adj x w ∧ w ∈ P.erase v)).image (c x)).card ≤ d - 1 :=
        card_image_le.trans (by omega)
      rw [hL, card_compl, hα]
      omega
    obtain ⟨g, hg, hgok⟩ := star k d hk hd hα U.card U (Npre.image (c v)) L rfl hAcard hLcard
    obtain ⟨c', h1, h2, h3⟩ : ∃ c' : V → V → α, (∀ y ∈ U, c' v y = g y) ∧
        (∀ x ∈ U, c' x v = g x) ∧
        (∀ x y, ¬(x = v ∧ y ∈ U) → ¬(y = v ∧ x ∈ U) → c' x y = c x y) :=
      ⟨fun x y => if x = v ∧ y ∈ U then g y else if y = v ∧ x ∈ U then g x else c x y,
        by intro y hy; simp [hy], by intro x hx; simp [hx, hvU],
        by intro x y h1 h2; simp only [h1, h2, ite_false]⟩
    refine ⟨c', ?_, ?_, ?_⟩
    · intro x y
      by_cases hxy1 : x = v ∧ y ∈ U
      · obtain ⟨hx, hy⟩ := hxy1
        rw [hx, h1 y hy, h2 y hy]
      · by_cases hxy2 : y = v ∧ x ∈ U
        · obtain ⟨hy, hx⟩ := hxy2
          rw [hy, h2 x hx, h1 x hx]
        · rw [h3 x y hxy1 hxy2, h3 y x hxy2 hxy1]
          exact hsym x y
    · intro x hx a
      by_cases hxv : x = v
      · rw [hxv]
        have hF : univ.filter (fun u => G.Adj v u ∧ c' v u = a)
            = Npre.filter (fun u => c v u = a) ∪ U.filter (fun u => g u = a) := by
          ext u
          simp only [mem_filter, mem_union, mem_univ, true_and, hNmem, hUmem]
          constructor
          · rintro ⟨hadj, hc⟩
            by_cases huP : u ∈ P
            · left
              refine ⟨⟨hadj, huP⟩, ?_⟩
              rw [← hc]
              exact (h3 v u (fun h => ((hUmem u).mp h.2).2 huP) (fun h => hvU h.2)).symm
            · right
              refine ⟨⟨hadj, huP⟩, ?_⟩
              rw [← hc]
              exact (h1 u ((hUmem u).mpr ⟨hadj, huP⟩)).symm
          · rintro (⟨⟨hadj, huP⟩, hc⟩ | ⟨⟨hadj, huP⟩, hc⟩)
            · exact ⟨hadj, by
                rw [h3 v u (fun h => ((hUmem u).mp h.2).2 huP) (fun h => hvU h.2)]; exact hc⟩
            · exact ⟨hadj, by rw [h1 u ((hUmem u).mpr ⟨hadj, huP⟩)]; exact hc⟩
        have hdisj : Disjoint (Npre.filter (fun u => c v u = a)) (U.filter (fun u => g u = a)) :=
          disjoint_left.mpr (fun u hu1 hu2 =>
            ((hUmem u).mp (mem_filter.mp hu2).1).2 ((hNmem u).mp (mem_filter.mp hu1).1).2)
        have hfirst : (Npre.filter (fun u => c v u = a)).card
            = if a ∈ Npre.image (c v) then 1 else 0 := by
          by_cases haA : a ∈ Npre.image (c v)
          · simp only [haA, ite_true]
            obtain ⟨u0, hu0, rfl⟩ := mem_image.mp haA
            have hu0' := (hNmem u0).mp hu0
            refine card_eq_one.mpr ⟨u0, ?_⟩
            ext u
            simp only [mem_filter, mem_singleton]
            constructor
            · rintro ⟨hu, hcu⟩
              have hu' := (hNmem u).mp hu
              exact hb v (notMem_erase v P) u (mem_erase.mpr ⟨(G.ne_of_adj hu'.1).symm, hu'.2⟩)
                u0 (mem_erase.mpr ⟨(G.ne_of_adj hu0'.1).symm, hu0'.2⟩) hu'.1 hu0'.1 hcu
            · rintro rfl
              exact ⟨hu0, rfl⟩
          · simp only [haA, ite_false]
            exact card_eq_zero.mpr
              (filter_false_of_mem (fun u hu h => haA (mem_image.mpr ⟨u, hu, h⟩)))
        rw [hF, card_union_of_disjoint hdisj, hfirst]
        exact hgok a
      · have hcc : ∀ u, c' x u = c x u := fun u =>
          h3 x u (fun h => hxv h.1) (fun h => ((hUmem x).mp h.2).2 hx)
        simp only [hcc]
        exact ha x (mem_erase.mpr ⟨hxv, hx⟩) a
    · intro x hx u hu w hw hxu hxw hc
      have hxv : x ≠ v := fun h => hx (h ▸ hvP)
      have hxPe : x ∉ P.erase v := fun h => hx (mem_of_mem_erase h)
      have key : ∀ w, w ∈ P → w ≠ v → G.Adj x w → G.Adj x v → c' x v ≠ c' x w := by
        intro w hw hwv hxw hxv'
        have hxU : x ∈ U := (hUmem x).mpr ⟨hxv'.symm, hx⟩
        rw [h2 x hxU, h3 x w (fun h => hxv h.1) (fun h => hwv h.1)]
        intro heq
        have hg1 := hg x hxU
        rw [hL] at hg1
        exact (mem_compl.mp hg1) (mem_image.mpr
          ⟨w, mem_filter.mpr ⟨mem_univ _, hxw, mem_erase.mpr ⟨hwv, hw⟩⟩, heq.symm⟩)
      by_cases huv : u = v
      · by_cases hwv : w = v
        · exact huv.trans hwv.symm
        · rw [huv] at hc hxu
          exact (key w hw hwv hxw hxu hc).elim
      · by_cases hwv : w = v
        · rw [hwv] at hc hxw
          exact (key u hu huv hxu hxw hc.symm).elim
        · rw [h3 x u (fun h => hxv h.1) (fun h => huv h.1),
            h3 x w (fun h => hxv h.1) (fun h => hwv h.1)] at hc
          exact hb x hxPe u (mem_erase.mpr ⟨huv, hu⟩) w (mem_erase.mpr ⟨hwv, hw⟩) hxu hxw hc

/-- A graph is `d`-degenerate if every nonempty set of vertices contains a vertex with at most
`d` neighbours inside the set. -/
public def IsDegenerate (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) : Prop :=
  ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, (S.filter (fun u => G.Adj v u)).card ≤ d

omit [Fintype V] in
/-- A degenerate graph has an ordering in which every vertex has at most `d` later neighbours. -/
public lemma exists_order (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (hG : IsDegenerate G d) :
    ∀ (n : ℕ) (S : Finset V), S.card = n → ∃ r : V → ℕ, Set.InjOn r S ∧
      ∀ v ∈ S, (S.filter (fun u => G.Adj v u ∧ r v < r u)).card ≤ d := by
  classical
  intro n
  induction n with
  | zero =>
    intro S hS
    have : S = ∅ := card_eq_zero.mp hS
    subst this
    exact ⟨fun _ => 0, by simp, by simp⟩
  | succ n ih =>
    intro S hS
    obtain ⟨v, hvS, hv⟩ := hG S (card_pos.mp (by omega))
    obtain ⟨r, hinj, hr⟩ := ih (S.erase v) (by rw [card_erase_of_mem hvS, hS]; rfl)
    refine ⟨fun x => if x = v then 0 else r x + 1, ?_, ?_⟩
    · intro x hx y hy hxy
      by_cases hxv : x = v
      · by_cases hyv : y = v
        · exact hxv.trans hyv.symm
        · simp [hxv, hyv] at hxy
      · by_cases hyv : y = v
        · simp [hxv, hyv] at hxy
        · simp only [hxv, hyv, ite_false, Nat.add_right_cancel_iff] at hxy
          exact hinj (mem_erase.mpr ⟨hxv, mem_coe.mp hx⟩) (mem_erase.mpr ⟨hyv, mem_coe.mp hy⟩) hxy
    · intro x hx
      by_cases hxv : x = v
      · refine (card_le_card ?_).trans hv
        intro u hu
        have := mem_filter.mp hu
        exact mem_filter.mpr ⟨this.1, hxv ▸ this.2.1⟩
      · refine (card_le_card ?_).trans (hr x (mem_erase.mpr ⟨hxv, hx⟩))
        intro u hu
        obtain ⟨huS, hadj, hlt⟩ := mem_filter.mp hu
        have huv : u ≠ v := by
          rintro rfl
          simp [hxv] at hlt
        simp only [hxv, huv, ite_false, Nat.add_lt_add_iff_right] at hlt
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨huv, huS⟩, hadj, hlt⟩

/-- **Theorem 1 of arXiv 2612.35798.** For `k ≥ 2` and `d ≥ 1`, every finite simple `d`-degenerate
graph has an edge colouring with `k + 2d - 2` colours in which, at every vertex, every colour
appears either zero times or a number of times congruent to one modulo `k`. -/
public theorem modk_chromatic_index_degenerate (G : SimpleGraph V) [DecidableRel G.Adj] (k d : ℕ)
    (hk : 2 ≤ k) (hd : 1 ≤ d) (hG : IsDegenerate G d) :
    ∃ c : Sym2 V → Fin (k + 2 * d - 2), ∀ v a,
      (univ.filter (fun u => G.Adj v u ∧ c s(v, u) = a)).card = 0 ∨
      (univ.filter (fun u => G.Adj v u ∧ c s(v, u) = a)).card % k = 1 := by
  classical
  have : Inhabited (Fin (k + 2 * d - 2)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨r, hinj, hr⟩ := exists_order G d hG _ univ rfl
  have hinj' : Function.Injective r := fun x y h => hinj (mem_coe.mpr (mem_univ x))
    (mem_coe.mpr (mem_univ y)) h
  obtain ⟨c, hsym, hok, -⟩ := process (α := Fin (k + 2 * d - 2)) G k d hk hd (by simp) r hinj'
    (fun v => hr v (mem_univ v)) _ univ rfl (fun x _ u hu => absurd (mem_univ u) hu)
  refine ⟨Sym2.lift ⟨c, hsym⟩, fun v a => ?_⟩
  have h := hok v (mem_univ v) a
  simp only [Sym2.lift_mk]
  exact h

end ModK
