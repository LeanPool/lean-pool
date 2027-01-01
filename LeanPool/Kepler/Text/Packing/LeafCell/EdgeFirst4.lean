/-
Copyright (c) 2026 Zhang Zhuo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhang Zhuo
-/
-- Consolidated from: EdgeFirst23, EdgeFirst4
module

public import LeanPool.Kepler.Text.Fan.Polytope
public import LeanPool.Kepler.Text.Fan.TopologyFan
public import LeanPool.Kepler.Text.Packing.LeafCell.ChiMsbCell
public import LeanPool.Kepler.Text.Packing.LeafCell.WedgeSplit
public import LeanPool.Kepler.Text.Packing.MarchalCells.CellRigidity
public import LeanPool.Kepler.Text.Packing.MarchalCells.GammaXBounds
public import LeanPool.Kepler.Text.Packing.MarchalCells.Mcell2RogersCover
public import LeanPool.Kepler.Text.Packing.MarchalCells.Measurability
public import LeanPool.Kepler.Text.Packing.MarchalCells.NullBoundary
public import LeanPool.Kepler.Text.Packing.MarchalCells.SmallestAngle
public import LeanPool.Kepler.Text.Trig.SphereKit

/-!
# Leaf Cells: Edge-First Reparameterization for 2- and 3-Cells

Flyspeck source: `packing/leaf_cell.hl` (lines 3104–3374).

Proves list-rearrangement and set-insertion helpers (`SET2_INSERT1`, `SET2_INSERT2`),
edge-first reparameterizations for 2- and 3-cells (`MCELL2_EDGE_FIRST`,
`MCELL3_EDGE_FIRST`), and affine independence of `barV 3` quadruples
(`pa18e_barV3_distinct`, `pa18e_affInd_of_barV3`).
-/

@[expose] public section

/-! ### Section: `EdgeFirst23` -/
section
namespace Kepler.Text

open Kepler.Geom Set

noncomputable section

/-! ## PA18 pool-C edge-first wave (lane BG): mcell edge-rigidity kit

Ports `TWO_REARRANGEMENT_LEMMA_ALT` (leaf_cell.hl:3104-3112) and builds the
tail-fixed left-action realizability consumed by `MCELL2_EDGE_FIRST` /
`MCELL3_EDGE_FIRST` (leaf_cell.hl:3114-3374) through the PA10 `RVFXZBU` and
PA14 `QZKSYKG1` interfaces (both closed, standard three; reached via PA18's
PA15/PA17 imports). -/

/-- HOL `Geomdetail.PAIR_EQ_EXPAND`, used at leaf_cell.hl:3338: a two-element
set equality splits into the two orderings. -/
private theorem pa18c_pair_eq_cases {a b c d : V3} (h : ({a, b} : Set V3) = {c, d}) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha : a = c ∨ a = d := by simpa using h.subset (by simp : a ∈ ({a, b} : Set V3))
  have hb : b = c ∨ b = d := by simpa using h.subset (by simp : b ∈ ({a, b} : Set V3))
  have hc : c = a ∨ c = b := by simpa using h.symm.subset (by simp : c ∈ ({c, d} : Set V3))
  have hd : d = a ∨ d = b := by simpa using h.symm.subset (by simp : d ∈ ({c, d} : Set V3))
  tauto

/-- Index-level expansion of `leftActionList` on a length-4 list: entry `i`
reads the source at `p.symm i` (PA2 `leftActionList` definition). -/
private theorem pa18c_leftActionList_four {α : Type*} [Inhabited α] (p : Equiv.Perm ℕ)
    (a b c e : α) :
    leftActionList p [a, b, c, e] =
      [[a, b, c, e].getD (p.symm 0) default, [a, b, c, e].getD (p.symm 1) default,
        [a, b, c, e].getD (p.symm 2) default, [a, b, c, e].getD (p.symm 3) default] := by
  change (List.range [a, b, c, e].length).map
    (fun i => [a, b, c, e].getD (p.symm i) default) = _
  rw [show [a, b, c, e].length = 4 from rfl, show List.range 4 = [0, 1, 2, 3] from rfl]
  simp only [List.map_cons, List.map_nil]

private theorem pa18c_leftActionList_perm4 {α : Type*} [Inhabited α] {p : Equiv.Perm ℕ}
    {i0 i1 i2 i3 : ℕ} (h0 : p i0 = 0) (h1 : p i1 = 1) (h2 : p i2 = 2) (h3 : p i3 = 3)
    (a b c e : α) :
    leftActionList p [a, b, c, e] =
      [[a, b, c, e].getD i0 default, [a, b, c, e].getD i1 default,
        [a, b, c, e].getD i2 default, [a, b, c, e].getD i3 default] := by
  rw [pa18c_leftActionList_four, p.symm_apply_eq.mpr h0.symm, p.symm_apply_eq.mpr h1.symm,
    p.symm_apply_eq.mpr h2.symm, p.symm_apply_eq.mpr h3.symm]

private theorem pa18c_leftActionList_swap01 {α : Type*} [Inhabited α] (a b c e : α) :
    leftActionList (Equiv.swap 0 1) [a, b, c, e] = [b, a, c, e] := by
  rw [pa18c_leftActionList_perm4 (i0 := 1) (i1 := 0) (i2 := 2) (i3 := 3)
    (Equiv.swap_apply_right _ _) (Equiv.swap_apply_left _ _)
    (Equiv.swap_apply_of_ne_of_ne (by decide) (by decide))
    (Equiv.swap_apply_of_ne_of_ne (by decide) (by decide))]
  simp

private theorem pa18c_leftActionList_swap12 {α : Type*} [Inhabited α] (a b c e : α) :
    leftActionList (Equiv.swap 1 2) [a, b, c, e] = [a, c, b, e] := by
  rw [pa18c_leftActionList_perm4 (i0 := 0) (i1 := 2) (i2 := 1) (i3 := 3)
    (Equiv.swap_apply_of_ne_of_ne (by decide) (by decide))
    (Equiv.swap_apply_right _ _) (Equiv.swap_apply_left _ _)
    (Equiv.swap_apply_of_ne_of_ne (by decide) (by decide))]
  simp

private theorem pa18c_leftActionList_swap02 {α : Type*} [Inhabited α] (a b c e : α) :
    leftActionList (Equiv.swap 0 2) [a, b, c, e] = [c, b, a, e] := by
  rw [pa18c_leftActionList_perm4 (i0 := 2) (i1 := 1) (i2 := 0) (i3 := 3)
    (Equiv.swap_apply_right _ _)
    (Equiv.swap_apply_of_ne_of_ne (by decide) (by decide))
    (Equiv.swap_apply_left _ _)
    (Equiv.swap_apply_of_ne_of_ne (by decide) (by decide))]
  simp

/-- The 3-cycle `0 ↦ 2, 1 ↦ 0, 2 ↦ 1` (`x ↦ swap12 (swap01 x)`). -/
private theorem pa18c_leftActionList_cycle1 {α : Type*} [Inhabited α] (a b c e : α) :
    leftActionList (Equiv.swap 1 2 * Equiv.swap 0 1) [a, b, c, e] = [b, c, a, e] := by
  rw [pa18c_leftActionList_perm4 (i0 := 1) (i1 := 2) (i2 := 0) (i3 := 3)
    (by simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne])
    (by simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne])
    (by simp [Equiv.Perm.mul_apply])
    (by simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne])]
  simp

/-- The 3-cycle `0 ↦ 1, 1 ↦ 2, 2 ↦ 0` (`x ↦ swap01 (swap12 x)`). -/
private theorem pa18c_leftActionList_cycle2 {α : Type*} [Inhabited α] (a b c e : α) :
    leftActionList (Equiv.swap 0 1 * Equiv.swap 1 2) [a, b, c, e] = [c, a, b, e] := by
  rw [pa18c_leftActionList_perm4 (i0 := 2) (i1 := 0) (i2 := 1) (i3 := 3)
    (by simp [Equiv.Perm.mul_apply])
    (by simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne])
    (by simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne])
    (by simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne])]
  simp

private theorem pa18c_fix_swap01 : ∀ j : ℕ, 2 ≤ j → (Equiv.swap 0 1) j = j :=
  fun j hj => Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)

private theorem pa18c_fix_swap12 : ∀ j : ℕ, 3 ≤ j → (Equiv.swap 1 2) j = j :=
  fun j hj => Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)

private theorem pa18c_fix_swap02 : ∀ j : ℕ, 3 ≤ j → (Equiv.swap 0 2) j = j :=
  fun j hj => Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)

private theorem pa18c_fix_cycle1 :
    ∀ j : ℕ, 3 ≤ j → ((Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm ℕ)) j = j :=
  fun j hj => by
    have hi : (Equiv.swap 0 1 : Equiv.Perm ℕ) j = j :=
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    rw [Equiv.Perm.mul_apply, hi]
    exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)

private theorem pa18c_fix_cycle2 :
    ∀ j : ℕ, 3 ≤ j → ((Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm ℕ)) j = j :=
  fun j hj => by
    have hi : (Equiv.swap 1 2 : Equiv.Perm ℕ) j = j :=
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    rw [Equiv.Perm.mul_apply, hi]
    exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)

/-- Weak-`permutes` membership on `Icc 0 m` follows from bounds on `p 0, p 1`
plus tail-fixedness beyond `m` (injectivity kills the stray-image case). -/
private theorem pa18c_permutes_of_bounds {p : Equiv.Perm ℕ} {m : ℕ}
    (_h0 : p 0 ≤ m) (_h1 : p 1 ≤ m) (hfix : ∀ j : ℕ, m + 1 ≤ j → p j = j) :
    permutes p (Set.Icc 0 m) := by
  intro x
  have hinj := Equiv.injective p
  constructor
  · intro hx
    simp only [Set.mem_Icc] at hx ⊢
    rcases Nat.lt_or_ge x (m + 1) with hx3 | hx3
    · rcases Nat.lt_or_ge (p x) (m + 1) with hy | hy
      · omega
      · exfalso
        have hpy := hfix (p x) hy
        have hpx : p x = x := hinj hpy
        omega
    · rw [hfix x hx3]
      omega
  · intro hx
    simp only [Set.mem_Icc] at hx ⊢
    rcases Nat.lt_or_ge x (m + 1) with hx3 | hx3
    · omega
    · rw [hfix x hx3] at hx
      omega

private theorem pa18c_permutes_swap01 : permutes (Equiv.swap 0 1) (Set.Icc 0 1) :=
  pa18c_permutes_of_bounds (by decide) (by decide) pa18c_fix_swap01

private theorem pa18c_ncard_pair_le {α : Type*} (p q : α) : ({p, q} : Set α).ncard ≤ 2 := by
  have h1 := Set.ncard_insert_le p ({q} : Set α)
  have h2 : ({q} : Set α).ncard = 1 := Set.ncard_singleton q
  omega

private theorem pa18c_card3_of_distinct {α : Type*} {a b c : α}
    (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) : Nat.card ({a, b, c} : Set α) = 3 := by
  have e1 : ({a, b, c} : Set α).ncard = ({b, c} : Set α).ncard + 1 :=
    Set.ncard_insert_of_notMem (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨h1, h2⟩)
  have e2 : ({b, c} : Set α).ncard = ({c} : Set α).ncard + 1 :=
    Set.ncard_insert_of_notMem (by simp only [Set.mem_singleton_iff]; exact h3)
  have e3 : ({c} : Set α).ncard = 1 := Set.ncard_singleton c
  have he : Nat.card ({a, b, c} : Set α) = ({a, b, c} : Set α).ncard := rfl
  omega

/-- From a 4-element point set: the first three entries are pairwise distinct. -/
private theorem pa18c_card4_distinct3 {α : Type*} {a b c d : α}
    (h4 : Nat.card ({a, b, c, d} : Set α) = 4) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have h3le : ∀ (q r s : α), Nat.card ({q, r, s} : Set α) ≤ 3 := by
    intro q r s
    have k1 : ({q, r, s} : Set α).ncard ≤ ({r, s} : Set α).ncard + 1 :=
      Set.ncard_insert_le q ({r, s} : Set α)
    have k2 : ({r, s} : Set α).ncard ≤ ({s} : Set α).ncard + 1 :=
      Set.ncard_insert_le r ({s} : Set α)
    have k3 : ({s} : Set α).ncard = 1 := Set.ncard_singleton s
    have ke : Nat.card ({q, r, s} : Set α) = ({q, r, s} : Set α).ncard := rfl
    omega
  have hdupe : ∀ (p q : α), p = q → ∀ (r s : α), Nat.card ({p, q, r, s} : Set α) ≤ 3 := by
    intro p q hpq r s
    have hset : ({p, q, r, s} : Set α) = ({q, r, s} : Set α) := by
      rw [← hpq]; ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; clear * -; tauto
    have hh := h3le q r s
    have ke : Nat.card ({q, r, s} : Set α) = ({q, r, s} : Set α).ncard := rfl
    have kg : Nat.card ({p, q, r, s} : Set α) = Nat.card ({q, r, s} : Set α) := by rw [hset]
    omega
  refine ⟨fun hcon => absurd (hdupe a b hcon c d) (by omega),
    fun hcon => by
      have hh := hdupe a c hcon b d
      have hperm : ({a, b, c, d} : Set α) = ({a, c, b, d} : Set α) := by
        ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; clear * -; tauto
      rw [← hperm] at hh
      exact absurd hh (by omega),
    fun hcon => by
      have hh := hdupe b c hcon a d
      have hperm : ({a, b, c, d} : Set α) = ({b, c, a, d} : Set α) := by
        ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; clear * -; tauto
      rw [← hperm] at hh
      exact absurd hh (by omega)⟩

/-- Tail-fixed realizability of an arbitrary reordering of the first three
entries of a 4-element list: the `MCELL3_EDGE_FIRST` workhorse (cf. PA15
`LEFT_ACTION_LIST_2_EXISTS`, whose existential permutation carries no
tail-fixedness, which the `RVFXZBU`/`QZKSYKG1` interfaces require). -/
private theorem pa18c_leftActionList2ExistsFix {α : Type*} [Inhabited α]
    (u0 u1 u2 d x y z : α) (hset : ({x, y, z} : Set α) = {u0, u1, u2})
    (hcard : Nat.card ({u0, u1, u2, d} : Set α) = 4) :
    ∃ p : Equiv.Perm ℕ, permutes p (Set.Icc 0 2) ∧ (∀ j : ℕ, 3 ≤ j → p j = j) ∧
      [x, y, z, d] = leftActionList p [u0, u1, u2, d] := by
  obtain ⟨h01, h02, h12⟩ := pa18c_card4_distinct3 hcard
  have h3u : Nat.card ({u0, u1, u2} : Set α) = 3 := pa18c_card3_of_distinct h01 h02 h12
  have hmR : ∀ t : α, t ∈ ({u0, u1, u2} : Set α) ↔ t = u0 ∨ t = u1 ∨ t = u2 := by
    intro t; simp
  have hx : x = u0 ∨ x = u1 ∨ x = u2 := (hmR x).1 (by rw [← hset]; simp)
  have hy : y = u0 ∨ y = u1 ∨ y = u2 := (hmR y).1 (by rw [← hset]; simp)
  have hz : z = u0 ∨ z = u1 ∨ z = u2 := (hmR z).1 (by rw [← hset]; simp)
  have h3xyz : Nat.card ({x, y, z} : Set α) = 3 := by rw [hset]; exact h3u
  have hxy : x ≠ y := by
    intro hcon
    have k1 : ({x, y, z} : Set α) = ({x, z} : Set α) := by
      rw [← hcon]; ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; clear * -; tauto
    have k2 := pa18c_ncard_pair_le (α := α) x z
    have kg : Nat.card ({x, y, z} : Set α) = Nat.card ({x, z} : Set α) := by rw [k1]
    have kb : Nat.card ({x, z} : Set α) = ({x, z} : Set α).ncard := rfl
    omega
  have hxz : x ≠ z := by
    intro hcon
    have k1 : ({x, y, z} : Set α) = ({x, y} : Set α) := by
      rw [← hcon]; ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; clear * -; tauto
    have k2 := pa18c_ncard_pair_le (α := α) x y
    have kg : Nat.card ({x, y, z} : Set α) = Nat.card ({x, y} : Set α) := by rw [k1]
    have kb : Nat.card ({x, y} : Set α) = ({x, y} : Set α).ncard := rfl
    omega
  have hyz : y ≠ z := by
    intro hcon
    have k1 : ({x, y, z} : Set α) = ({x, y} : Set α) := by
      rw [← hcon]; ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; clear * -; tauto
    have k2 := pa18c_ncard_pair_le (α := α) x y
    have kg : Nat.card ({x, y, z} : Set α) = Nat.card ({x, y} : Set α) := by rw [k1]
    have kb : Nat.card ({x, y} : Set α) = ({x, y} : Set α).ncard := rfl
    omega
  rcases hx with hxe | hxe | hxe
  · rcases hy with hye | hye | hye
    · exact absurd (hxe.trans hye.symm) hxy
    · rcases hz with hze | hze | hze
      · exact absurd (hxe.trans hze.symm) hxz
      · exact absurd (hye.trans hze.symm) hyz
      · -- (x, y, z) = (u0, u1, u2)
        refine ⟨Equiv.refl ℕ, pa18c_permutes_of_bounds (m := 2) (by decide) (by decide)
          fun _ _ => rfl, fun _ _ => rfl, ?_⟩
        rw [hxe, hye, hze, pa18c_leftActionList_four]
        simp
    · rcases hz with hze | hze | hze
      · exact absurd (hxe.trans hze.symm) hxz
      · -- (x, y, z) = (u0, u2, u1)
        refine ⟨Equiv.swap 1 2, pa18c_permutes_of_bounds (m := 2) (by decide) (by decide)
          pa18c_fix_swap12, pa18c_fix_swap12, ?_⟩
        rw [hxe, hye, hze, pa18c_leftActionList_swap12]
      · exact absurd (hye.trans hze.symm) hyz
  · rcases hy with hye | hye | hye
    · rcases hz with hze | hze | hze
      · exact absurd (hye.trans hze.symm) hyz
      · exact absurd (hxe.trans hze.symm) hxz
      · -- (x, y, z) = (u1, u0, u2)
        refine ⟨Equiv.swap 0 1, pa18c_permutes_of_bounds (m := 2) (by decide) (by decide)
          (fun j hj => pa18c_fix_swap01 j (by omega)),
          fun j hj => pa18c_fix_swap01 j (by omega), ?_⟩
        rw [hxe, hye, hze, pa18c_leftActionList_swap01]
    · exact absurd (hxe.trans hye.symm) hxy
    · rcases hz with hze | hze | hze
      · -- (x, y, z) = (u1, u2, u0)
        refine ⟨Equiv.swap 1 2 * Equiv.swap 0 1, pa18c_permutes_of_bounds (m := 2)
          (by decide) (by decide) pa18c_fix_cycle1, pa18c_fix_cycle1, ?_⟩
        rw [hxe, hye, hze, pa18c_leftActionList_cycle1]
      · exact absurd (hxe.trans hze.symm) hxz
      · exact absurd (hye.trans hze.symm) hyz
  · rcases hy with hye | hye | hye
    · rcases hz with hze | hze | hze
      · exact absurd (hye.trans hze.symm) hyz
      · -- (x, y, z) = (u2, u0, u1)
        refine ⟨Equiv.swap 0 1 * Equiv.swap 1 2, pa18c_permutes_of_bounds (m := 2)
          (by decide) (by decide) pa18c_fix_cycle2, pa18c_fix_cycle2, ?_⟩
        rw [hxe, hye, hze, pa18c_leftActionList_cycle2]
      · exact absurd (hxe.trans hze.symm) hxz
    · rcases hz with hze | hze | hze
      · -- (x, y, z) = (u2, u1, u0)
        refine ⟨Equiv.swap 0 2, pa18c_permutes_of_bounds (m := 2) (by decide) (by decide)
          pa18c_fix_swap02, pa18c_fix_swap02, ?_⟩
        rw [hxe, hye, hze, pa18c_leftActionList_swap02]
      · exact absurd (hye.trans hze.symm) hyz
      · exact absurd (hxe.trans hze.symm) hxz
    · exact absurd (hxe.trans hye.symm) hxy

/-- HOL `TWO_REARRANGEMENT_LEMMA_ALT` (leaf_cell.hl:3104-3112): the 01-swap of
a `barV V 3` list is realized by the left action of a permutation of `0..1`
(HL proof: one `MESON_TAC` off `Qzksykg.TWO_REARRANGEMENT_LEMMA`; the
realizer here is the explicit transposition, which also fixes the tail). -/
theorem pa18c_two_rearrangement_lemma_alt {V : Set V3} {ul : List V3}
    {u0 u1 u2 u3 : V3} (_hp : Packing V) (_hs : saturated V) (_hb : barV V 3 ul)
    (hul : ul = [u0, u1, u2, u3]) :
    ∃ p : Equiv.Perm ℕ, permutes p (Set.Icc 0 1) ∧
      [u1, u0, u2, u3] = leftActionList p ul := by
  refine ⟨Equiv.swap 0 1, pa18c_permutes_swap01, ?_⟩
  rw [hul]
  exact pa18c_leftActionList_swap01 u0 u1 u2 u3

/-- HOL `MCELL2_EDGE_FIRST` (leaf_cell.hl:3338-3374). -/
theorem MCELL2_EDGE_FIRST {V : Set V3} {ul : List V3} {u v : V3} (hs : saturated V)
    (hp : Packing V) (hb : barV V 3 ul)
    (he : {u, v} ∈ edgeX V (mcell2 V ul)) :
    ∃ vl, barV V 3 vl ∧ u = vl.getD 0 0 ∧ v = vl.getD 1 0 ∧ mcell2 V ul = mcell2 V vl := by
  have hne : mcell 2 V ul ≠ ∅ := by
    intro hc
    have hnull : nullSet (mcell 2 V ul) := by rw [hc]; exact MeasureTheory.measure_empty
    rw [BumpP4.MCELL2 V ul, BumpP4.RIJRIED V ul 2 hnull] at he
    simp at he
  have hab := BumpP4.MCELL2_EDGE V ul ({u, v} : Set V3) hs hp hb he
  rcases pa18c_pair_eq_cases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨ul, hb, rfl, rfl, rfl⟩
  · refine ⟨leftActionList (Equiv.swap 0 1) ul, QZKSYKG1 hs hp hb (by simp) hne
      pa18c_permutes_swap01 pa18c_fix_swap01 rfl, ?_, ?_, ?_⟩
    · rw [list4_eq ul hb.1, pa18c_leftActionList_swap01]; simp [elV]
    · rw [list4_eq ul hb.1, pa18c_leftActionList_swap01]; simp [elV]
    · rw [BumpP4.MCELL2 V ul, BumpP4.MCELL2 V (leftActionList (Equiv.swap 0 1) ul)]
      exact (RVFXZBU (by simp) hs hp hb pa18c_permutes_swap01 pa18c_fix_swap01).symm

/-- HOL `FINITE_CARD1_IMP_SINGLETON_pa18` (leaf_cell.hl:3338-3374). -/
theorem FINITE_CARD1_IMP_SINGLETON_pa18 {α : Type*} {S : Set α}
    (h : Nat.card S = 1) : ∃ x, S = {x} := by
  have hfin : S.Finite := by
    by_contra hin
    have hz : Nat.card S = 0 := @Nat.card_eq_zero_of_infinite _ (infinite_coe_iff.2 hin)
    omega
  exact Set.ncard_eq_one.1 h

/-- HOL `SET2_INSERT1` (leaf_cell.hl:3375-?). -/
theorem SET2_INSERT1 {a b x y z : V3} (hsub : ({a, b} : Set V3) ⊆ {x, y, z})
    (hne : a ≠ b) : ∃ c : V3, ({a, b, c} : Set V3) = {x, y, z} := by
  have ha : a = x ∨ a = y ∨ a = z := by simpa using hsub (Set.mem_insert a {b})
  have hb : b = x ∨ b = y ∨ b = z := by simpa using hsub (Set.mem_insert_of_mem a rfl)
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact absurd rfl hne
  · exact ⟨z, rfl⟩
  · exact ⟨y, by ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; clear * -; tauto⟩
  · exact ⟨z, by ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; clear * -; tauto⟩
  · exact absurd rfl hne
  · exact ⟨x, by ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; clear * -; tauto⟩
  · exact ⟨y, by ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; clear * -; tauto⟩
  · exact ⟨x, by ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; clear * -; tauto⟩
  · exact absurd rfl hne

/-- HOL `MCELL3_EDGE_FIRST` (leaf_cell.hl:3375-?). -/
theorem MCELL3_EDGE_FIRST {V : Set V3} {ul : List V3} {u v : V3} (hs : saturated V)
    (hp : Packing V) (hb : barV V 3 ul)
    (he : {u, v} ∈ edgeX V (mcell3 V ul)) :
    ∃ vl, barV V 3 vl ∧ u = vl.getD 0 0 ∧ v = vl.getD 1 0 ∧ mcell3 V ul = mcell3 V vl := by
  have hnull : ¬nullSet (mcell3 V ul) := by
    intro hcon
    have hrij := BumpP4.RIJRIED V ul 3 (by rw [← BumpP4.MCELL3 V ul]; exact hcon)
    rw [BumpP4.MCELL3 V ul, hrij] at he
    simp at he
  have hne : mcell 3 V ul ≠ ∅ := fun hc =>
    hnull (by rw [BumpP4.MCELL3 V ul, hc]; exact MeasureTheory.measure_empty)
  obtain ⟨huv, hsub⟩ := (BumpP4.MCELL3_EDGE V ul u v hp hs hnull hb).mp he
  have hle : 3 ≤ ul.length := by have := hb.1; omega
  rw [BumpP4.SET_OF_LIST_TRUNCATE_2 ul hle] at hsub
  obtain ⟨c, hc⟩ := SET2_INSERT1 hsub huv
  have hb4 : ul.length = 4 := hb.1
  have hcard4 : Nat.card ({elV ul 0, elV ul 1, elV ul 2, elV ul 3} : Set V3) = 4 := by
    have hcard := (BARV_IMP_LENGTH_EQ_CARD V ul 3 hp hb).2
    rw [list4_eq ul hb4,
      show ([ul.getD 0 0, ul.getD 1 0, ul.getD 2 0, ul.getD 3 0].toFinset : Set V3) =
        {ul.getD 0 0, ul.getD 1 0, ul.getD 2 0, ul.getD 3 0} by ext; simp] at hcard
    rw [list4_eq ul hb4]
    simp only [elV, List.getD_cons_zero, List.getD_cons_succ]
    exact hcard
  obtain ⟨p, hperm, hfix, hlist⟩ := pa18c_leftActionList2ExistsFix
    (elV ul 0) (elV ul 1) (elV ul 2) (elV ul 3) u v c hc hcard4
  rw [list4_eq ul hb4] at hlist
  simp only [elV, List.getD_cons_zero, List.getD_cons_succ] at hlist
  refine ⟨leftActionList p ul, QZKSYKG1 hs hp hb (by simp) hne hperm hfix rfl, ?_, ?_, ?_⟩
  · rw [list4_eq ul hb4, ← hlist]; simp
  · rw [list4_eq ul hb4, ← hlist]; simp
  · rw [BumpP4.MCELL3 V ul, BumpP4.MCELL3 V (leftActionList p ul)]
    exact (RVFXZBU (by simp) hs hp hb hperm hfix).symm

/-- HOL `SET2_INSERT2` (leaf_cell.hl:3375-?). -/
theorem SET2_INSERT2 {a b w x y z : V3} (hsub : ({a, b} : Set V3) ⊆ {w, x, y, z})
    (hne : a ≠ b) (_h4 : Nat.card ({w, x, y, z} : Set V3) = 4) :
    ∃ c d : V3, ({w, x, y, z} : Set V3) = {a, b, c, d} := by
  have ha : a = w ∨ a = x ∨ a = y ∨ a = z := by simpa using hsub (Set.mem_insert a {b})
  have hb : b = w ∨ b = x ∨ b = y ∨ b = z := by simpa using hsub (Set.mem_insert_of_mem a rfl)
  rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
  · exact absurd rfl hne
  · exact ⟨y, z, rfl⟩
  · exact ⟨x, z, by ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; clear * -; tauto⟩
  · exact ⟨x, y, by ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; clear * -; tauto⟩
  · exact ⟨y, z, by ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; clear * -; tauto⟩
  · exact absurd rfl hne
  · exact ⟨w, z, by ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; clear * -; tauto⟩
  · exact ⟨w, y, by ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; clear * -; tauto⟩
  · exact ⟨x, z, by ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; clear * -; tauto⟩
  · exact ⟨w, z, by ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; clear * -; tauto⟩
  · exact absurd rfl hne
  · exact ⟨w, x, by ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; clear * -; tauto⟩
  · exact ⟨x, y, by ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; clear * -; tauto⟩
  · exact ⟨w, y, by ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; clear * -; tauto⟩
  · exact ⟨w, x, by ext t; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; clear * -; tauto⟩
  · exact absurd rfl hne

/-- The four entries of a `barV V 3` list are pairwise distinct (from the
prefix `voronoiNondg` dimensions, the set-only dependence of `voronoiList`,
and `MHFTTZN1`; MCELL4_EDGE_FIRST support). -/
theorem pa18e_barV3_distinct (V : Set V3) (a b c d : V3) (hp : Packing V)
    (hb : barV V 3 [a, b, c, d]) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have hnd1 := hb.2 [a] ⟨⟨[b, c, d], rfl⟩, by simp⟩
  have hnd2 := hb.2 [a, b] ⟨⟨[c, d], rfl⟩, by simp⟩
  have hnd3 := hb.2 [a, b, c] ⟨⟨[d], rfl⟩, by simp⟩
  have hnd4 := hb.2 [a, b, c, d] ⟨⟨[], rfl⟩, by simp⟩
  have hd1 : affDim (voronoiList V [a]) + ((1 : ℕ) : ℤ) = 4 := hnd1.2.2
  have hd2 : affDim (voronoiList V [a, b]) + ((2 : ℕ) : ℤ) = 4 := by
    simpa using hnd2.2.2
  have hd3 : affDim (voronoiList V [a, b, c]) + ((3 : ℕ) : ℤ) = 4 := by
    simpa using hnd3.2.2
  have hd4 : affDim (voronoiList V [a, b, c, d]) + ((4 : ℕ) : ℤ) = 4 := by
    simpa using hnd4.2.2
  -- the singleton Voronoi face is full-dimensional
  have hsing : affDim (voronoiList V [a]) = 3 := by
    change affDim (voronoiSet V (([a] : List V3).toFinset : Set V3)) = 3
    rw [show (([a] : List V3).toFinset : Set V3) = {a} from by ext x; simp, VORONOI_SET_SING]
    exact AFF_DIM_VORONOI_CLOSED V a hp
  -- a collision collapses a prefix face onto a shorter certified one
  have hab : a ≠ b := by
    intro h; subst h
    have hset : voronoiList V [a, a] = voronoiList V [a] := by
      change voronoiSet V (([a, a] : List V3).toFinset : Set V3) =
        voronoiSet V (([a] : List V3).toFinset : Set V3)
      congr 1
      ext x; simp
    rw [hset, hsing] at hd2
    omega
  have hac : a ≠ c := by
    intro h; subst h
    have hset : voronoiList V [a, b, a] = voronoiList V [a, b] := by
      change voronoiSet V (([a, b, a] : List V3).toFinset : Set V3) =
        voronoiSet V (([a, b] : List V3).toFinset : Set V3)
      congr 1
      ext x; simp only [Finset.mem_coe, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
        or_false]
      tauto
    rw [hset] at hd3
    have h2 := hd2
    omega
  have hbc : b ≠ c := by
    intro h; subst h
    have hset : voronoiList V [a, b, b] = voronoiList V [a, b] := by
      change voronoiSet V (([a, b, b] : List V3).toFinset : Set V3) =
        voronoiSet V (([a, b] : List V3).toFinset : Set V3)
      congr 1
      ext x; simp
    rw [hset] at hd3
    have h2 := hd2
    omega
  have had : a ≠ d := by
    intro h; subst h
    have hset : voronoiList V [a, b, c, a] = voronoiList V [a, b, c] := by
      change voronoiSet V (([a, b, c, a] : List V3).toFinset : Set V3) =
        voronoiSet V (([a, b, c] : List V3).toFinset : Set V3)
      congr 1
      ext x; simp only [Finset.mem_coe, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
        or_false]
      tauto
    rw [hset] at hd4
    have h3 := hd3
    omega
  -- the remaining collisions drop the 4-point set to a 3-point set, whose
  -- affine dimension is at most two, contradicting MHFTTZN1
  have hdim3 : affDim ([a, b, c, d].toFinset : Set V3) = 3 := MHFTTZN1 V [a, b, c, d] 3 hp hb
  have hbd : b ≠ d := by
    intro h; subst h
    have h2 := affDim_triple_le a b c
    have hset : ([a, b, c, b].toFinset : Set V3) = {a, b, c} := by
      ext x
      simp only [List.toFinset_cons, List.toFinset_nil, Finset.coe_insert, Finset.coe_empty,
        Set.mem_insert_iff, Set.mem_empty_iff_false]
      tauto
    rw [hset] at hdim3
    omega
  have hcd : c ≠ d := by
    intro h; subst h
    have h2 := affDim_triple_le a b c
    rw [show ([a, b, c, c].toFinset : Set V3) = {a, b, c} from by ext x; simp] at hdim3
    omega
  exact ⟨hab, hac, had, hbc, hbd, hcd⟩

/-- The entries of a `barV V 3` list are affinely independent as a point set
(MCELL4_EDGE_FIRST support, `CC_CELL_INDEPENDENT` pattern). -/
theorem pa18e_affInd_of_barV3 (V : Set V3) (a b c d : V3) (hp : Packing V)
    (hb : barV V 3 [a, b, c, d]) (hd : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
    ¬affineDependent ({a, b, c, d} : Set V3) := by
  set S : Set V3 := ({a, b, c, d} : Set V3) with hS
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hd
  have hcard := pa18_card4_of_distinct h1 h2 h3 h4 h5 h6
  have hne : S ≠ ∅ := by
    intro hc
    have hmem : a ∈ S := by simp [hS]
    rw [hc] at hmem
    simp at hmem
  have hfin : S.Finite :=
    Set.Finite.insert _ (Set.Finite.insert _ (Set.Finite.insert _ (Set.finite_singleton d)))
  let _instF : Fintype ↥S := hfin.fintype
  have hcardfi : Fintype.card ↥S = 4 := by rwa [Nat.card_eq_fintype_card] at hcard
  have hrange : Set.range (fun x : ↥S => (x : V3)) = S := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩; exact x.property
    · intro hy; exact ⟨⟨y, hy⟩, rfl⟩
  refine fun hdep => hdep ?_
  rw [affineIndependent_iff_not_finrank_vectorSpan_le ℝ
    (fun x : ↥S => (x : V3)) (n := 2) hcardfi, hrange]
  intro hle
  have hdim3 := MHFTTZN1 V [a, b, c, d] 3 hp hb
  rw [show ([a, b, c, d].toFinset : Set V3) = S from by
    rw [hS]; ext x; simp] at hdim3
  have hdim : affDim S ≤ 2 := by
    rw [affDim_ne_empty hne]
    exact_mod_cast hle
  omega


end

end Kepler.Text
end

/-! ### Section: `EdgeFirst4` -/
section
/-!
# Leaf Cells: Edge-First Reparameterization for 4-Cells and `FCHKUGT`

Flyspeck source: `packing/leaf_cell.hl` (lines 3375–3528).
Proves edge-first reparameterization for 4-cells (`MCELL4_EDGE_FIRST`), stem-edge
inclusion (`STEM_EDGEX`), and the leaf-cell incidence theorem (`FCHKUGT`).
-/

namespace Kepler.Text

open Kepler.Geom Set ComplexConjugate

noncomputable section

private noncomputable def pa18e_dotR (a : V3) : V3 →ₗ[ℝ] ℝ where
  toFun x := inner ℝ a x
  map_add' x y := inner_add_right a x y
  map_smul' r x := real_inner_smul_right a x r

private theorem pa18_card3_of_distinct {a b c : V3} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) :
    Nat.card ({a, b, c} : Set V3) = 3 := by
  change ({a, b, c} : Set V3).ncard = 3
  rw [Set.ncard_insert_of_notMem (by simp [h1, h2]), Set.ncard_insert_of_notMem (by simp [h3]),
    Set.ncard_singleton]

private theorem pa18e_finrank_ker_dot {a : V3} (ha : a ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (pa18e_dotR a)) = 2 := by
  have hDpos : 0 < pa18e_dotR a a := by
    change 0 < inner ℝ a a; rw [real_inner_self_eq_norm_sq]; positivity
  have hrange_ne : LinearMap.range (pa18e_dotR a) ≠ ⊥ := fun hbot =>
    hDpos.ne' ((Submodule.mem_bot (R := ℝ)).mp (hbot ▸ ⟨a, rfl⟩))
  have hnk := LinearMap.finrank_range_add_finrank_ker (pa18e_dotR a)
  rw [show Module.finrank ℝ V3 = 3 from finrank_euclideanSpace_fin] at hnk
  have hfrle : Module.finrank ℝ (LinearMap.range (pa18e_dotR a)) ≤ 1 := by
    simpa using Submodule.finrank_mono (le_top : LinearMap.range (pa18e_dotR a) ≤ ⊤)
  have hfrne : Module.finrank ℝ (LinearMap.range (pa18e_dotR a)) ≠ 0 :=
    fun h => hrange_ne (Submodule.finrank_eq_zero.mp h)
  omega

private theorem pa18e_affDim_bis_pair {u0 u1 : V3} (hne : u0 ≠ u1) :
    affDim (bis u0 u1) = 2 := by
  rw [BIS_EQ_HYPERPLANE, show {x : V3 | 2 * ((u1 - u0) ⬝ᵥ x) = u1 ⬝ᵥ u1 - u0 ⬝ᵥ u0} =
    {x : V3 | (u1 - u0) ⬝ᵥ x = (u1 ⬝ᵥ u1 - u0 ⬝ᵥ u0) / 2} by
      ext x; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith]
  exact affDim_hyperplane (sub_ne_zero.mpr hne.symm) _

private theorem pa18e_radv_mono {s t : Set V3} (hs : ¬ affineDependent s)
    (hsub : t ⊆ s) (hne : t.Nonempty) : radV t ≤ radV s := by
  classical
  have hainds : AffineIndependent ℝ (fun x : ↥s => (x : V3)) := not_not.mp hs
  have haindt : AffineIndependent ℝ (fun x : ↥t => (x : V3)) :=
    hainds.comp_embedding
      (⟨fun x => ⟨(x : V3), hsub x.property⟩,
          fun _ _ h => Subtype.ext (Subtype.mk.inj h)⟩ : ↥t ↪ ↥s)
  have hctd : ∀ w ∈ t, radV t = dist (circumcenter t) w :=
    fun w hw => OAPVION2_concl t (not_not.mpr haindt) w hw
  have hcsd : ∀ w ∈ s, radV s = dist (circumcenter s) w :=
    fun w hw => OAPVION2_concl s hs w hw
  have horth : ∀ w ∈ t, ∀ w' ∈ t, inner ℝ (circumcenter s - circumcenter t) (w - w') = 0 := fun w hw
    w' hw' => by
    have eqR : ∀ (c : V3) (r : ℝ) (z : V3), r = dist c z →
        ‖z‖ ^ 2 - 2 * inner ℝ c z + ‖c‖ ^ 2 = r ^ 2 := fun c r z hz => by
      have h := norm_sub_sq_real z c
      rw [← dist_eq_norm, dist_comm, ← hz, real_inner_comm] at h; exact h.symm
    have t1 := eqR _ _ w (hctd w hw); have t1' := eqR _ _ w' (hctd w' hw')
    have s1 := eqR _ _ w (hcsd w (hsub hw)); have s1' := eqR _ _ w' (hcsd w' (hsub hw'))
    rw [inner_sub_right, inner_sub_left, inner_sub_left]
    linarith only [t1, t1', s1, s1']
  have hctHull := OAPVION1 t (Set.ne_empty_iff_nonempty.mpr hne) (not_not.mpr haindt)
  have hperp : ∀ w ∈ t, inner ℝ (circumcenter s - circumcenter t) (w - circumcenter t) = 0 := fun w
    hw => by
    have h1 : (w -ᵥ circumcenter t : V3) ∈ (affineSpan ℝ t).direction :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ t hw) hctHull
    rw [direction_affineSpan, vsub_eq_sub] at h1
    have hle : vectorSpan ℝ t ≤ LinearMap.ker (pa18e_dotR (circumcenter s - circumcenter t)) := by
      rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨p, hp, p', hp', rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]; dsimp only [pa18e_dotR, LinearMap.coe_mk,
        AddHom.coe_mk]
      rw [vsub_eq_sub]; exact horth p hp p' hp'
    exact LinearMap.mem_ker.mp (hle h1)
  obtain ⟨w0, hw0⟩ := hne
  have hpyth : ‖w0 - circumcenter s‖ ^ 2 = ‖w0 - circumcenter t‖ ^ 2 + ‖circumcenter s -
    circumcenter t‖ ^ 2 := by
    rw [show w0 - circumcenter s = (w0 - circumcenter t) - (circumcenter s - circumcenter t) by
      abel,
      norm_sub_sq_real, real_inner_comm, hperp w0 hw0, mul_zero, sub_zero]
  have h1 : ‖w0 - circumcenter t‖ = radV t := by rw [← dist_eq_norm, dist_comm]; exact (hctd w0
    hw0).symm
  have h2 : ‖w0 - circumcenter s‖ = radV s := by rw [← dist_eq_norm, dist_comm]; exact (hcsd w0
    (hsub hw0)).symm
  have h2s : radV t ^ 2 ≤ radV s ^ 2 := by
    rw [← h1, ← h2, hpyth]; exact le_add_of_nonneg_right (sq_nonneg _)
  have hp0 : 0 ≤ radV t := by rw [hctd w0 hw0]; exact dist_nonneg
  have hq0 : 0 ≤ radV s := by rw [hcsd w0 (hsub hw0)]; exact dist_nonneg
  exact (sq_le_sq₀ hp0 hq0).mp h2s

private theorem pa18e_affines_inter_ball_eq (s t : Set V3) (x : V3) (r : ℝ)
    (hs : ∃ K : AffineSubspace ℝ V3, (K : Set V3) = s)
    (ht : ∃ K : AffineSubspace ℝ V3, (K : Set V3) = t)
    (hr : 0 < r) (heq : s ∩ Metric.ball x r = t ∩ Metric.ball x r)
    (hx : x ∈ s) : s = t := by
  have hxt : x ∈ t := by
    have h1 : x ∈ s ∩ Metric.ball x r := ⟨hx, Metric.mem_ball_self hr⟩
    rw [heq] at h1; exact h1.1
  obtain ⟨Ks, rfl⟩ := hs; obtain ⟨Kt, rfl⟩ := ht
  have shift : ∀ K : AffineSubspace ℝ V3, x ∈ K →
      ∃ L : Submodule ℝ V3, (L : Set V3) = (fun p : V3 => p - x) '' (K : Set V3) := fun K hxK =>
    ⟨K.direction, by ext q; exact ⟨fun hq => ⟨q + x, AffineSubspace.vadd_mem_of_mem_direction hq
      hxK, by simp⟩,
      fun ⟨p, hp, h⟩ => h ▸ AffineSubspace.vsub_mem_direction hp hxK⟩⟩
  have hshift : ((fun p : V3 => p - x) '' (Ks : Set V3)) ∩ Metric.ball 0 r =
      ((fun p : V3 => p - x) '' (Kt : Set V3)) ∩ Metric.ball 0 r := by
    ext q; simp only [Set.mem_inter_iff, Set.mem_image, Metric.mem_ball, dist_zero_right]
    constructor <;> rintro ⟨⟨p, hp, rfl⟩, hqb⟩
    · have h2 : p ∈ (Kt : Set V3) ∩ Metric.ball x r := heq ▸ ⟨hp, by rwa [Metric.mem_ball,
      dist_eq_norm]⟩
      exact ⟨⟨p, h2.1, rfl⟩, hqb⟩
    · have h2 : p ∈ (Ks : Set V3) ∩ Metric.ball x r := heq.symm ▸ ⟨hp, by rwa [Metric.mem_ball,
      dist_eq_norm]⟩
      exact ⟨⟨p, h2.1, rfl⟩, hqb⟩
  have hsub := SUBSPACES_INTER_BALL_EQ_IMP_EQ _ _ r (shift Ks hx) (shift Kt hxt) hr hshift
  ext p
  have hinj : ∀ A : Set V3, (p - x ∈ (fun q : V3 => q - x) '' A) ↔ p ∈ A := fun A =>
    ⟨fun ⟨p', hp', h⟩ => by simpa [show p' = p by simpa using h] using hp', fun hp => ⟨p, hp, rfl⟩⟩
  rw [← hinj, ← hinj, hsub]

private theorem pa18e_YIFVQDV_lemma (V : Set V3) (vl : List V3) (hV : Packing V)
    (hsub : (vl.toFinset : Set V3) ⊆ V) (hind : ¬ affineDependent (vl.toFinset : Set V3))
    (hhl : hl vl < Real.sqrt 2) :
    affDim (voronoiList V vl) = affDim (⋂₀ {bis (hdV vl) v | v ∈ (vl.toFinset : Set V3)}) := by
  classical
  cases vl with
  | nil =>
    have h1 : voronoiList V [] = univ := by ext q; simp [voronoiList, voronoiSet]
    have h2 : ⋂₀ {bis (hdV []) v | v ∈ (([] : List V3).toFinset : Set V3)} = univ := by ext q; simp
    rw [h1, h2]
  | cons a t =>
    set vl := a :: t
    have hgap : ∀ u ∈ (vl.toFinset : Set V3), ∀ v ∈ V \ (vl.toFinset : Set V3),
        dist v (circumcenter (vl.toFinset : Set V3)) > dist u (circumcenter (vl.toFinset : Set V3))
          :=
      fun u hu v hv => XYOFCGX V (vl.toFinset : Set V3) (circumcenter (vl.toFinset : Set V3)) hV
        hsub hind rfl hhl u v hu hv
    obtain ⟨r, hrpos, hrgap⟩ := NEIGHBORHOOD_lemma V (vl.toFinset : Set V3) (circumcenter
      (vl.toFinset : Set V3)) hV hsub hgap
    have hdm : hdV vl ∈ (vl.toFinset : Set V3) := by simp [vl, hdV]
    have hpH : circumcenter (vl.toFinset : Set V3) ∈ (affineSpan ℝ (voronoiList V vl) : Set V3) :=
      subset_affineSpan ℝ _ (CIRCUMCENTER_IN_VORONOI_SET V (vl.toFinset : Set V3) hV hsub hind hhl)
    have heq : (affineSpan ℝ (voronoiList V vl) : Set V3) ∩ Metric.ball (circumcenter (vl.toFinset :
      Set V3)) r =
        (⋂₀ {bis (hdV vl) v | v ∈ (vl.toFinset : Set V3)}) ∩ Metric.ball (circumcenter (vl.toFinset
          : Set V3)) r := by
      ext q; constructor
      · rintro ⟨hqa, hqb⟩; exact ⟨AFFINE_HULL_VORONOI_LIST_SUBSET_INTERS_BIS V vl hsub hqa, hqb⟩
      · rintro ⟨hqt, hqb⟩
        have hqvc : q ∈ voronoiClosed V (hdV vl) := fun w hw => by
          by_cases hwS : w ∈ (vl.toFinset : Set V3)
          · exact le_of_eq (Set.mem_sInter.mp hqt _ ⟨w, hwS, rfl⟩)
          · have hg := hrgap q hqb (hdV vl) hdm w ⟨hw, hwS⟩
            rw [dist_comm w q, dist_comm (hdV vl) q] at hg; exact hg.le
        have hqvl : q ∈ voronoiList V vl := by
          rw [VORONOI_LIST_EQ_INTERS_BIS V vl hsub (by simp [vl])]; exact ⟨hqvc, hqt⟩
        exact ⟨subset_affineSpan ℝ _ hqvl, hqb⟩
    have hspaneq := pa18e_affines_inter_ball_eq _ _ _ r ⟨affineSpan ℝ (voronoiList V vl), rfl⟩
      ⟨affineSpan ℝ _, AFFINE_HULL_INTERS_BIS _ _⟩ hrpos heq hpH
    rw [← affDim_affineSpan, hspaneq]

private theorem pa18e_bis_mk' (a b : V3) :
    (AffineSubspace.mk' ((2⁻¹ : ℝ) • (a + b)) (LinearMap.ker (pa18e_dotR (b - a))) : Set V3) = bis a
      b := by
  ext x; rw [SetLike.mem_coe, AffineSubspace.mem_mk', LinearMap.mem_ker]
  change inner ℝ (b - a) (x - (2⁻¹ : ℝ) • (a + b)) = 0 ↔ dist x a = dist x b
  rw [inner_sub_right, real_inner_smul_right, dist_eq_norm, dist_eq_norm,
    ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real x a, norm_sub_sq_real x b]
  have hE : inner ℝ (b - a) (a + b) = ‖b‖ ^ 2 - ‖a‖ ^ 2 := by
    rw [inner_add_right, inner_sub_left, inner_sub_left, real_inner_comm b a,
      real_inner_self_eq_norm_sq a, real_inner_self_eq_norm_sq b]; ring
  rw [inner_sub_left, hE]
  constructor <;> intro h <;> linarith [real_inner_comm x a, real_inner_comm x b]

private theorem pa18e_vectorSpan_triple (x y z : V3) :
    vectorSpan ℝ ({x, y, z} : Set V3) = Submodule.span ℝ ({y - x, z - x} : Set V3) := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ (show x ∈ ({x, y, z} : Set V3) from by simp)]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨_, rfl | rfl | rfl, rfl⟩
    · simp
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
  · rintro _ (rfl | rfl)
    · exact Submodule.subset_span ⟨y, by simp, rfl⟩
    · exact Submodule.subset_span ⟨z, by simp, rfl⟩

private theorem pa18e_affDim_bis2 {u v w : V3} (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w) (hnc : Module.finrank ℝ (vectorSpan ℝ ({u, v, w} : Set V3)) = 2) :
    affDim (bis u v ∩ bis u w) = 1 := by
  classical
  have hfin : ({u, v, w} : Set V3).Finite := by simp
  have : Fintype ↥({u, v, w} : Set V3) := hfin.fintype
  have hind3 : ¬ affineDependent ({u, v, w} : Set V3) := by
    rw [affineDependent, not_not, affineIndependent_iff_not_finrank_vectorSpan_le ℝ
      (fun x : ↥({u, v, w} : Set V3) => (x : V3))
      (by rw [← Nat.card_eq_fintype_card]; exact pa18_card3_of_distinct huv huw hvw),
      Subtype.range_coe, hnc]
    norm_num
  have hc0 : circumcenter ({u, v, w} : Set V3) ∈ bis u v ∩ bis u w := by
    constructor
    · change dist _ u = dist _ v
      linarith [OAPVION2_concl _ hind3 u (by simp), OAPVION2_concl _ hind3 v (by simp)]
    · change dist _ u = dist _ w
      linarith [OAPVION2_concl _ hind3 u (by simp), OAPVION2_concl _ hind3 w (by simp)]
  set K1 := AffineSubspace.mk' ((2⁻¹ : ℝ) • (u + v)) (LinearMap.ker (pa18e_dotR (v - u)))
  set K2 := AffineSubspace.mk' ((2⁻¹ : ℝ) • (u + w)) (LinearMap.ker (pa18e_dotR (w - u)))
  have hK1 : (K1 : Set V3) = bis u v := pa18e_bis_mk' u v
  have hK2 : (K2 : Set V3) = bis u w := pa18e_bis_mk' u w
  have hc0mem : circumcenter ({u, v, w} : Set V3) ∈ ↑(K1 ⊓ K2) := by
    rw [AffineSubspace.mem_inf_iff]
    exact ⟨SetLike.mem_coe.mp (hK1.symm ▸ hc0.1), SetLike.mem_coe.mp (hK2.symm ▸ hc0.2)⟩
  have hcarrier : (bis u v ∩ bis u w : Set V3) = ↑(K1 ⊓ K2) := by rw [← hK1, ← hK2, ←
    AffineSubspace.coe_inf]
  have hdirEq : (K1 ⊓ K2).direction = LinearMap.ker (pa18e_dotR (v - u)) ⊓ LinearMap.ker (pa18e_dotR
    (w - u)) := by
    rw [AffineSubspace.direction_inf_of_mem_inf hc0mem, AffineSubspace.direction_mk',
      AffineSubspace.direction_mk']
  rw [affDim_ne_empty (Set.ne_empty_iff_nonempty.mpr ⟨_, hc0⟩),
    hcarrier, ← AffineSubspace.direction_eq_vectorSpan, hdirEq]
  have hle : LinearMap.ker (pa18e_dotR (v - u)) ⊓ LinearMap.ker (pa18e_dotR (w - u)) ≤
      (Submodule.span ℝ ({v - u, w - u} : Set V3))ᗮ := fun q hq => by
    rw [Submodule.mem_orthogonal]; intro y hy
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hy
    have hq1 : inner ℝ (v - u) q = 0 := hq.1
    have hq2 : inner ℝ (w - u) q = 0 := hq.2
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hq1, hq2]; ring
  have hleFr := Submodule.finrank_mono hle
  have horthrank : Module.finrank ℝ ((Submodule.span ℝ ({v - u, w - u} : Set V3))ᗮ) = 1 := by
    have h := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({v - u, w - u} : Set V3))
    rw [← pa18e_vectorSpan_triple] at h ⊢
    rw [hnc, show Module.finrank ℝ V3 = 3 from finrank_euclideanSpace_fin] at h
    omega
  have hsubmod := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.ker (pa18e_dotR (v - u))) (LinearMap.ker (pa18e_dotR (w - u)))
  have htop : Module.finrank ℝ ↥(LinearMap.ker (pa18e_dotR (v - u)) ⊔ LinearMap.ker (pa18e_dotR (w -
    u))) ≤ 3 :=
    (Submodule.finrank_mono (le_top : _ ≤ ⊤)).trans (by rw [finrank_top]; exact
      finrank_euclideanSpace_fin.le)
  rw [pa18e_finrank_ker_dot (sub_ne_zero.mpr huv.symm),
    pa18e_finrank_ker_dot (sub_ne_zero.mpr huw.symm)] at hsubmod
  rw [horthrank] at hleFr
  have hfr1 : Module.finrank ℝ ↥(LinearMap.ker (pa18e_dotR (v - u)) ⊓ LinearMap.ker (pa18e_dotR (w -
    u))) = 1 := by omega
  rw [hfr1]; rfl

private theorem pa18e_nc3_of_affInd4 {q0 q1 q2 q3 y x0 x1 x2 : V3}
    (hind : ¬ affineDependent ({q0, q1, q2, q3} : Set V3))
    (hcard : Nat.card ({q0, q1, q2, q3} : Set V3) = 4)
    (hyq : y ∈ ({q0, q1, q2, q3} : Set V3))
    (hsub : ({x0, x1, x2} : Set V3) ⊆ ({q0, q1, q2, q3} : Set V3))
    (hyne : ∀ t ∈ ({x0, x1, x2} : Set V3), t ≠ y)
    (hd : x0 ≠ x1 ∧ x0 ≠ x2 ∧ x1 ≠ x2) :
    Module.finrank ℝ (vectorSpan ℝ ({x0, x1, x2} : Set V3)) = 2 := by
  classical
  have hup : Module.finrank ℝ (vectorSpan ℝ ({x0, x1, x2} : Set V3)) ≤ 2 := by
    rw [pa18e_vectorSpan_triple]; exact pa18_vol4_span_pair_le (x1 - x0) (x2 - x0)
  have hfin4 : ({q0, q1, q2, q3} : Set V3).Finite := by simp
  have hy3 : y ∉ ({x0, x1, x2} : Set V3) := fun hm => hyne y hm rfl
  have h4eq : ({y, x0, x1, x2} : Set V3) = ({q0, q1, q2, q3} : Set V3) := by
    refine Set.eq_of_subset_of_ncard_le (Set.insert_subset hyq hsub) ?_ hfin4
    rw [Set.ncard_insert_of_notMem hy3]
    have h3 : ({x0, x1, x2} : Set V3).ncard = 3 := pa18_card3_of_distinct hd.1 hd.2.1 hd.2.2
    have h4 : ({q0, q1, q2, q3} : Set V3).ncard = 4 := hcard
    omega
  have hchord : vectorSpan ℝ ({q0, q1, q2, q3} : Set V3) ≤
      vectorSpan ℝ ({x0, x1, x2} : Set V3) ⊔ Submodule.span ℝ ({y - x0} : Set V3) := by
    rw [← h4eq, vectorSpan_def, Submodule.span_le]
    rintro _ ⟨p, hp, p', hp', rfl⟩
    rcases hp with rfl | hp <;> rcases hp' with rfl | hp'
    · simp
    · dsimp only; rw [vsub_eq_sub, show p - p' = (p - x0) - (p' - x0) by module]
      exact sub_mem (Submodule.mem_sup_right (Submodule.subset_span (by simp)))
        (Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ hp' (by simp)))
    · dsimp only; rw [vsub_eq_sub, show p - p' = (p - x0) - (p' - x0) by module]
      exact sub_mem (Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ hp (by simp)))
        (Submodule.mem_sup_right (Submodule.subset_span (by simp)))
    · exact Submodule.mem_sup_left (vsub_mem_vectorSpan ℝ hp hp')
  have hQ1 : Module.finrank ℝ ↥(vectorSpan ℝ ({x0, x1, x2} : Set V3) ⊔ Submodule.span ℝ ({y - x0} :
    Set V3)) ≤
      Module.finrank ℝ (vectorSpan ℝ ({x0, x1, x2} : Set V3)) + 1 := by
    have hsm := Submodule.finrank_sup_add_finrank_inf_eq
      (vectorSpan ℝ ({x0, x1, x2} : Set V3)) (Submodule.span ℝ ({y - x0} : Set V3))
    have h1 : Module.finrank ℝ (Submodule.span ℝ ({y - x0} : Set V3)) = 1 :=
      finrank_span_singleton (sub_ne_zero.mpr fun h => hy3 (h ▸ by simp))
    omega
  have : Fintype ↥({q0, q1, q2, q3} : Set V3) := hfin4.fintype
  have hge : 3 ≤ Module.finrank ℝ (vectorSpan ℝ ({q0, q1, q2, q3} : Set V3)) := by
    have hind' := not_not.mp hind
    rw [affineIndependent_iff_not_finrank_vectorSpan_le ℝ
      (fun x : ↥({q0, q1, q2, q3} : Set V3) => (x : V3))
      (by rwa [← Nat.card_eq_fintype_card]), Subtype.range_coe] at hind'
    omega
  have hmono := Submodule.finrank_mono hchord
  omega

private theorem pa18e_initSublist_four {a b c d : V3} {zl : List V3}
    (hini : initialSublist zl [a, b, c, d]) (hz : 0 < zl.length) :
    zl = [a, b, c, d] ∨ zl = [a, b, c] ∨ zl = [a, b] ∨ zl = [a] := by
  obtain ⟨yl, hyl⟩ := hini
  rcases zl with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, _ | ⟨v, t⟩⟩⟩⟩⟩
  · simp at hz
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hyl; grind
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hyl; grind
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hyl; grind
  · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hyl; grind
  · have := congrArg List.length hyl; simp at this

private theorem pa18e_barV3_of_set (V : Set V3) (w0 w1 w2 w3 : V3) (hp : Packing V)
    (hsub : ([w0, w1, w2, w3].toFinset : Set V3) ⊆ V)
    (hd : w0 ≠ w1 ∧ w0 ≠ w2 ∧ w0 ≠ w3 ∧ w1 ≠ w2 ∧ w1 ≠ w3 ∧ w2 ≠ w3)
    (hind : ¬ affineDependent ([w0, w1, w2, w3].toFinset : Set V3))
    (hhl : hl [w0, w1, w2, w3] < Real.sqrt 2)
    (hfull : voronoiNondg V [w0, w1, w2, w3])
    (x0 x1 x2 x3 : V3) (hset : ([x0, x1, x2, x3].toFinset : Set V3) = ([w0, w1, w2, w3].toFinset :
      Set V3))
    (hdistx : x0 ≠ x1 ∧ x0 ≠ x2 ∧ x0 ≠ x3 ∧ x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3) :
    barV V 3 [x0, x1, x2, x3] := by
  classical
  rw [hl] at hhl
  have hsab : ([w0, w1, w2, w3].toFinset : Set V3) = {w0, w1, w2, w3} := by ext t; simp
  have hs4 : ({x0, x1, x2, x3} : Set V3) = ([x0, x1, x2, x3].toFinset : Set V3) := by ext t; simp
  have hcardx : Nat.card ({x0, x1, x2, x3} : Set V3) = 4 := by
    rw [hs4, hset, hsab]
    exact pa18_card4_of_distinct hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.1 hd.2.2.2.2.2
  have hindx : ¬ affineDependent ({x0, x1, x2, x3} : Set V3) := by rw [hs4, hset]; exact hind
  refine ⟨rfl, fun vl ⟨hini, hpos⟩ => ?_⟩
  rcases pa18e_initSublist_four hini hpos with rfl | rfl | rfl | rfl
  · exact (pa18_voronoiNondg_congr hset rfl).2 hfull
  · have hs3 : ([x0, x1, x2].toFinset : Set V3) = {x0, x1, x2} := by ext t; simp
    have hsub3w : ([x0, x1, x2].toFinset : Set V3) ⊆ ([w0, w1, w2, w3].toFinset : Set V3) := by
      rw [← hset]; intro t ht; simp only [Finset.mem_coe, List.mem_toFinset, List.mem_cons] at ht ⊢;
        clear * - ht; tauto
    have hfr3 : Module.finrank ℝ (vectorSpan ℝ ({x0, x1, x2} : Set V3)) = 2 :=
      pa18e_nc3_of_affInd4 (y := x3) hindx hcardx (by simp)
        (by intro t ht; rcases ht with rfl | rfl | rfl <;> simp)
        (by intro t ht; rcases ht with rfl | rfl | rfl; exacts [hdistx.2.2.1, hdistx.2.2.2.2.1,
          hdistx.2.2.2.2.2])
        ⟨hdistx.1, hdistx.2.1, hdistx.2.2.2.1⟩
    have hind3 : ¬ affineDependent ([x0, x1, x2].toFinset : Set V3) := by
      rw [hs3, affineDependent, not_not]
      have : Fintype ↥({x0, x1, x2} : Set V3) := (by simp : ({x0, x1, x2} : Set V3).Finite).fintype
      have hcard : Fintype.card ↥({x0, x1, x2} : Set V3) = 3 := by
        rw [← Nat.card_eq_fintype_card]
        exact pa18_card3_of_distinct hdistx.1 hdistx.2.1 hdistx.2.2.2.1
      rw [affineIndependent_iff_not_finrank_vectorSpan_le ℝ
        (fun x : ↥({x0, x1, x2} : Set V3) => (x : V3)) hcard, Subtype.range_coe, hfr3]
      norm_num
    have hhl3 : hl [x0, x1, x2] < Real.sqrt 2 :=
      lt_of_le_of_lt (pa18e_radv_mono hind hsub3w ⟨x0, by simp⟩) hhl
    refine ⟨by norm_num, hsub3w.trans hsub, ?_⟩
    change affDim (voronoiList V [x0, x1, x2]) + ((3 : ℕ) : ℤ) = 4
    rw [pa18e_YIFVQDV_lemma V [x0, x1, x2] hp (hsub3w.trans hsub) hind3 hhl3, hs3]
    have hbis3 : ⋂₀ {bis x0 v | v ∈ ({x0, x1, x2} : Set V3)} = bis x0 x1 ∩ bis x0 x2 := by
      ext q; simp only [Set.mem_sInter, Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · intro h; exact ⟨h _ ⟨x1, by simp, rfl⟩, h _ ⟨x2, by simp, rfl⟩⟩
      · rintro ⟨h1, h2⟩ _ ⟨z, rfl | rfl | rfl, rfl⟩
        · rfl
        · exact h1
        · exact h2
    change affDim (⋂₀ {bis x0 v | v ∈ ({x0, x1, x2} : Set V3)}) + ((3 : ℕ) : ℤ) = 4
    rw [hbis3, pa18e_affDim_bis2 hdistx.1 hdistx.2.1 hdistx.2.2.2.1 hfr3]; norm_num
  · have hs2 : ([x0, x1].toFinset : Set V3) = {x0, x1} := by ext t; simp
    have hsub2w : ([x0, x1].toFinset : Set V3) ⊆ ([w0, w1, w2, w3].toFinset : Set V3) := by
      rw [← hset]; intro t ht; simp only [Finset.mem_coe, List.mem_toFinset, List.mem_cons] at ht ⊢;
        clear * - ht; tauto
    have hind2 : ¬ affineDependent ([x0, x1].toFinset : Set V3) := by
      rw [hs2, affineDependent, not_not]
      have : Fintype ↥({x0, x1} : Set V3) := (by simp : ({x0, x1} : Set V3).Finite).fintype
      have hcard2 : Nat.card ({x0, x1} : Set V3) = 2 := by
        change ({x0, x1} : Set V3).ncard = 2
        rw [Set.ncard_insert_of_notMem (by simp [hdistx.1]), Set.ncard_singleton]
      rw [affineIndependent_iff_not_finrank_vectorSpan_le ℝ (fun x : ↥({x0, x1} : Set V3) => (x :
        V3))
        (by rwa [← Nat.card_eq_fintype_card]), Subtype.range_coe, vectorSpan_pair_rev,
        finrank_span_singleton (show (x1 -ᵥ x0 : V3) ≠ 0 from sub_ne_zero.mpr hdistx.1.symm)];
          norm_num
    have hhl2 : hl [x0, x1] < Real.sqrt 2 :=
      lt_of_le_of_lt (pa18e_radv_mono hind hsub2w ⟨x0, by simp⟩) hhl
    refine ⟨by norm_num, hsub2w.trans hsub, ?_⟩
    change affDim (voronoiList V [x0, x1]) + ((2 : ℕ) : ℤ) = 4
    rw [pa18e_YIFVQDV_lemma V [x0, x1] hp (hsub2w.trans hsub) hind2 hhl2, hs2]
    have hbis2 : ⋂₀ {bis x0 v | v ∈ ({x0, x1} : Set V3)} = bis x0 x1 := by
      ext q; simp only [Set.mem_sInter, Set.mem_ofPred_eq]
      constructor
      · intro h; exact h _ ⟨x1, by simp, rfl⟩
      · rintro h _ ⟨z, rfl | rfl, rfl⟩
        · rfl
        · exact h
    change affDim (⋂₀ {bis x0 v | v ∈ ({x0, x1} : Set V3)}) + ((2 : ℕ) : ℤ) = 4
    rw [hbis2, pa18e_affDim_bis_pair hdistx.1]; norm_num
  · refine ⟨by norm_num, ?_, ?_⟩
    · intro t ht
      apply hsub
      rw [← hset]
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_cons] at ht ⊢
      tauto
    · change affDim (voronoiList V [x0]) + ((1 : ℕ) : ℤ) = 4
      rw [VORONOI_LIST_SING V x0, AFF_DIM_VORONOI_CLOSED V x0 hp]
      norm_num

/-- HOL `MCELL4_EDGE_FIRST` (leaf_cell.hl:3375). -/
theorem MCELL4_EDGE_FIRST {V : Set V3} {ul : List V3} {u v : V3} (hs : saturated V)
    (hp : Packing V) (hb : barV V 3 ul)
    (he : {u, v} ∈ edgeX V (mcell4 V ul)) :
    ∃ vl, barV V 3 vl ∧ u = vl.getD 0 0 ∧ v = vl.getD 1 0 ∧ mcell4 V ul = mcell4 V vl := by
  have hnn : ¬ nullSet (mcell4 V ul) := fun hnull => by
    obtain ⟨u', -, -, hu', -, -⟩ := he
    simp [VX, hnull] at hu'
  have hhl : hl ul < Real.sqrt 2 := by_contra fun hcon => hnn (by
    change MeasureTheory.volume (mcell4 V ul) = 0; simp [mcell4, hcon])
  obtain ⟨hune, husub⟩ := (BumpP4.MCELL4_EDGE V ul u v hp hs hnn hb).mp he
  obtain ⟨a, b, c, d, rfl⟩ := BARV_3_EXPLICIT V ul hb
  have hdw := pa18e_barV3_distinct V a b c d hp hb
  have hcard := pa18_card4_of_distinct hdw.1 hdw.2.1 hdw.2.2.1 hdw.2.2.2.1 hdw.2.2.2.2.1
    hdw.2.2.2.2.2
  have hind := pa18e_affInd_of_barV3 V a b c d hp hb hdw
  have hsab : ([a, b, c, d].toFinset : Set V3) = {a, b, c, d} := by ext t; simp
  rw [hsab] at husub
  obtain ⟨e, f, hset4⟩ := SET2_INSERT2 husub hune hcard
  have hcard4 : ({u, v, e, f} : Set V3).ncard = 4 := by rw [← hset4]; exact hcard
  have hle3 : ∀ p q r : V3, ({p, q, r} : Set V3).ncard ≤ 3 := fun p q r => by
    have := Set.ncard_insert_le p {q, r}; have := Set.ncard_insert_le q {r}
    have := Set.ncard_singleton r; omega
  have hde : u ≠ e := by
    intro h
    have hle := hle3 e v f
    have hset : ({u, v, e, f} : Set V3) = {e, v, f} := by
      rw [h]
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [hset] at hcard4
    omega
  have hdf : u ≠ f := by
    intro h
    have hle := hle3 f v e
    have hset : ({u, v, e, f} : Set V3) = {f, v, e} := by
      rw [h]
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [hset] at hcard4
    omega
  have hdve : v ≠ e := by
    intro h
    have hle := hle3 u e f
    have hset : ({u, v, e, f} : Set V3) = {u, e, f} := by
      rw [h]
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [hset] at hcard4
    omega
  have hdvf : v ≠ f := by
    intro h
    have hle := hle3 u f e
    have hset : ({u, v, e, f} : Set V3) = {u, f, e} := by
      rw [h]
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [hset] at hcard4
    omega
  have hdef : e ≠ f := by
    intro h
    have hle := hle3 u v f
    have hset : ({u, v, e, f} : Set V3) = {u, v, f} := by
      rw [h]
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [hset] at hcard4
    omega
  have hset4' : ([u, v, e, f].toFinset : Set V3) = ([a, b, c, d].toFinset : Set V3) := by
    rw [show ([u, v, e, f].toFinset : Set V3) = {u, v, e, f} by ext; simp, ← hset4, hsab]
  have hhl' : hl [u, v, e, f] < Real.sqrt 2 := by rw [hl, hset4']; exact hhl
  have hbar' := pa18e_barV3_of_set V a b c d hp (BARV_SUBSET V 3 [a, b, c, d] hb) hdw
    (hsab.symm ▸ hind) hhl (hb.2 [a, b, c, d] ⟨⟨[], (List.append_nil _).symm⟩, by simp⟩)
    u v e f hset4' ⟨hune, hde, hdf, hdve, hdvf, hdef⟩
  refine ⟨[u, v, e, f], hbar', rfl, rfl, ?_⟩
  simp only [mcell4, hhl, hhl', hset4', ↓reduceIte]

/-- HOL `STEM_EDGEX` (leaf_cell.hl:3375–3432). -/
theorem STEM_EDGEX {V : Set V3} {ul : List V3} (hp : Packing V) (hs : saturated V)
    (hl' : leaf V ul) :
    {(ccUh V ul).getD 0 0, (ccUh V ul).getD 1 0} ∈ edgeX V (ccCell V ul) := by
  obtain ⟨hbarU, htrU, -⟩ := (Classical.choose_spec (cc_uh_exists V ul)) hp hs hl'
  obtain ⟨he0, he1, -⟩ := EL_CC_UH (V := V) (ul := ul) hp hs hl'
  obtain ⟨u0, u1, u2, rfl⟩ : ∃ u0 u1 u2, ul = [u0, u1, u2] := ⟨_, _, _, list3_eq ul hl'.1.1⟩
  have htrU2 : truncateSimplex 2 (ccUh V [u0, u1, u2]) = [u0, u1, u2] := htrU
  have h0 : (ccUh V [u0, u1, u2]).getD 0 0 = u0 := by rw [he0]; simp
  have h1 : (ccUh V [u0, u1, u2]).getD 1 0 = u1 := by rw [he1]; simp
  rw [h0, h1]
  have hcol := GBEWYFX (V := V) (ul := [u0, u1, u2]) hp hs hl'
  simp only [List.getElem!_cons_zero, List.getElem!_cons_succ] at hcol
  have hne01 : u0 ≠ u1 := ne₁₂_of_not_collinear hcol
  have hnull := CC_CELL_NOT_NULLSET hp hs hl'
  rcases CC_KE_34 V [u0, u1, u2] with h3 | h4
  · have hm : ccCell V [u0, u1, u2] = mcell3 V (ccUh V [u0, u1, u2]) := by simp [ccCell, h3, mcell]
    rw [hm] at hnull ⊢
    rw [BumpP4.MCELL3_EDGE V (ccUh V [u0, u1, u2]) u0 u1 hp hs hnull hbarU, htrU2]
    exact ⟨hne01, fun z hz => by rcases hz with rfl | rfl <;> simp⟩
  · have hm : ccCell V [u0, u1, u2] = mcell4 V (ccUh V [u0, u1, u2]) := by simp [ccCell, h4, mcell]
    rw [hm] at hnull ⊢
    rw [BumpP4.MCELL4_EDGE V (ccUh V [u0, u1, u2]) u0 u1 hp hs hnull hbarU, LIST_OF_CC_UH hs hp hl',
      h0, h1]
    exact ⟨hne01, fun z hz => by rcases hz with rfl | rfl <;> simp⟩

private theorem pa18w5_affsign_mem_affSpan {s t : Set V3} {sgn : ℝ → Prop} {v : V3}
    (hv : Affsign sgn s t v) : v ∈ (affineSpan ℝ (s ∪ t) : Set V3) := by
  obtain ⟨f, hfin, hvec, -, hone⟩ := hv
  by_cases hF : hfin.toFinset = ∅
  · rw [hF, Finset.sum_empty] at hone; norm_num at hone
  · obtain ⟨w₀, hw₀F⟩ := Finset.ne_empty_iff_nonempty.mp hF
    have hw₀S : w₀ ∈ s ∪ t := (Set.Finite.mem_toFinset hfin).1 hw₀F
    have key : v - w₀ = ∑ w ∈ hfin.toFinset, f w • (w - w₀) := by
      rw [Finset.sum_congr rfl fun w _ => smul_sub _ _ _, Finset.sum_sub_distrib,
        ← Finset.sum_smul, hvec, hone, one_smul]
    have hd : v -ᵥ w₀ ∈ (affineSpan ℝ (s ∪ t)).direction := by
      rw [direction_affineSpan, vectorSpan_def, vsub_eq_sub, key]
      exact Submodule.sum_mem _ fun w hw => Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_vsub.2 ⟨w, (Set.Finite.mem_toFinset hfin).1 hw, w₀, hw₀S,
          rfl⟩))
    simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hd (subset_affineSpan ℝ (s ∪ t)
      hw₀S)

private theorem pa18w5_X_IN_AFF_GT_X {S : Set V3} (hS : S.Finite) (x : V3) :
    x ∈ affGt S ({x} : Set V3) := by
  have hfin : (S ∪ {x}).Finite := by simp [hS]
  have hmem : x ∈ hfin.toFinset := by simp
  refine ⟨fun w => if w = x then 1 else 0, hfin, ?_, fun w hw => by simp [Set.mem_singleton_iff.mp
    hw], ?_⟩
  · rw [Finset.sum_eq_single_of_mem x hmem (fun u _ hu => by simp [hu])]; simp
  · rw [Finset.sum_eq_single_of_mem x hmem (fun u _ hu => by simp [hu])]; simp

/-- HOL `FCHKUGT` (leaf_cell.hl:3432–3528). -/
theorem FCHKUGT {V : Set V3} {u0 u1 u2 u2' : V3} (hs : saturated V) (hp : Packing V)
    (hA : ccA0 [u0, u1, u2] = ccA0 [u0, u1, u2'])
    (hl1 : leaf V [u0, u1, u2]) (hl2 : leaf V [u0, u1, u2']) : u2 = u2' := by
  have hA' : affGt ({u0, u1} : Set V3) {u2} = affGt ({u0, u1} : Set V3) {u2'} := by
    simpa [ccA0] using hA
  have hne01 : u0 ≠ u1 := by
    have hcol := GBEWYFX (V := V) (ul := [u0, u1, u2]) hp hs hl1
    simp only [List.getElem!_cons_zero, List.getElem!_cons_succ] at hcol
    exact ne₁₂_of_not_collinear hcol
  obtain ⟨hl1s, -⟩ := ZASUVOR hp hs hl1
  obtain ⟨f0, f1, f2⟩ := EL_CC_UH (V := V) (ul := [u0, u1, u2]) hp hs hl1
  obtain ⟨g0, g1, g2⟩ := EL_CC_UH (V := V) (ul := [u0, u1, u2']) hp hs hl2
  obtain ⟨w0, w1, w2⟩ := EL_CC_UH (V := V) (ul := [u1, u0, u2]) hp hs hl1s
  rw [pa18_getD3_0] at f0 g0 w0; rw [pa18_getD3_1] at f1 g1 w1; rw [pa18_getD3_2] at f2 g2 w2
  have sV : stem [u0, u1, u2'] = {u0, u1} := by rw [STEM_OF_LEAF hl2, pa18_getD3_0, pa18_getD3_1]
  have sU : stem [u0, u1, u2] = {u0, u1} := by rw [STEM_OF_LEAF hl1, pa18_getD3_0, pa18_getD3_1]
  have sW : stem [u1, u0, u2] = {u1, u0} := by rw [STEM_OF_LEAF hl1s, pa18_getD3_0, pa18_getD3_1]
  have hpair : ({u0, u1} : Set V3) = {u1, u0} := Set.pair_comm u0 u1
  have he : {(ccUh V [u0, u1, u2]).getD 0 0, (ccUh V [u0, u1, u2]).getD 1 0} ∈
      edgeX V (ccCell V [u0, u1, u2']) := by
    have h0 := STEM_EDGEX (V := V) (ul := [u0, u1, u2']) hp hs hl2
    have hset : ({(ccUh V [u0, u1, u2]).getD 0 0, (ccUh V [u0, u1, u2]).getD 1 0} : Set V3) =
        {(ccUh V [u0, u1, u2']).getD 0 0, (ccUh V [u0, u1, u2']).getD 1 0} := by rw [f0, f1, g0, g1]
    rwa [hset]
  have hnA : ccCell V [u0, u1, u2'] ∩ ccA0 [u0, u1, u2] ≠ ∅ := by
    rw [hA, Set.inter_comm]; exact NUNRRDS_0 (V := V) (ul := [u0, u1, u2']) hp hs hl2
  have hdich : ccCell V [u0, u1, u2'] = ccCell V [u0, u1, u2] ∨
      ccCell V [u0, u1, u2'] = ccCell V [u1, u0, u2] :=
    (Classical.em _).imp_right fun hne => by
      have h := CFFONNL hp hs hl1 (CC_CELL_IN_MCELL_SET hs hp hl2) he hnA hne
      rwa [f1, f0, f2] at h
  rcases CC_KE_34 V [u0, u1, u2'] with h3 | h4
  · rcases hdich with hc | hd
    · exact (congrArg (fun L : List V3 => L.getD 2 0)
        (FUEIMOV_3 hs hp hl2 hl1 h3 (by rw [g0, g1, f0, f1]) hc)).symm
    · exact (congrArg (fun L : List V3 => L.getD 2 0)
        (FUEIMOV_3 hs hp hl2 hl1s h3 (by rw [g0, g1, w0, w1, hpair]) hd)).symm
  · by_contra hne22
    rcases hdich with hc | hd
    · have hF := FUEIMOV_4 hs hp hl2 hl1 hc (sV.trans sU.symm) h4 (fun hL => hne22 (congrArg (·.getD
      2 0) hL).symm)
      rw [g1, g0, g2, LIST_OF_CC_UH hs hp hl1, f0, f1, f2] at hF
      exact hne01 (congrArg (·.getD 0 0) hF)
    · have hF := FUEIMOV_4 hs hp hl2 hl1s hd (sV.trans (hpair.trans sW.symm)) h4 (fun hL => hne01
      (congrArg (·.getD 0 0) hL))
      rw [g1, g0, g2, LIST_OF_CC_UH hs hp hl1s, w0, w1, w2] at hF
      have hpp : u2 = if ccKe V [u0, u1, u2'] = 3 then mxi V (ccUh V [u0, u1, u2'])
          else (ccUh V [u0, u1, u2']).getD 3 0 := by
        rw [ite_eq_right_iff.mpr (by omega)]; exact congrArg (·.getD 2 0) hF
      have hnc := CC_CELL_NOT_COPLANAR_EXTREME hp hs hl2 hpp
      rw [g0, g1, g2] at hnc
      refine hnc ⟨u0, u1, u2, fun t ht => ?_⟩
      rcases ht with rfl | rfl | ht | rfl
      · exact subset_affineSpan ℝ _ (by simp)
      · exact subset_affineSpan ℝ _ (by simp)
      · rw [ht]
        have hx : u2' ∈ affGt ({u0, u1} : Set V3) {u2} :=
          hA' ▸ pa18w5_X_IN_AFF_GT_X (by simp : ({u0, u1} : Set V3).Finite) u2'
        have heq : ({u0, u1} : Set V3) ∪ {u2} = {u0, u1, u2} := by
          rw [Set.union_singleton]
          ext x
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          tauto
        exact heq ▸ pa18w5_affsign_mem_affSpan hx
      · exact subset_affineSpan ℝ _ (by simp)

end

end Kepler.Text
end
