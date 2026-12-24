/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.CentralLift.Congruence
public import LeanPool.OrdinaryChowla.Clusters.Uniform

/-! # Many common neighbours and the exceptional-label bound -/

@[expose] public section
noncomputable section

/-! ## Local comparison data for a central lift

The scalar frame supplies positions and the prime band. The additional
relation records an integral horizontal constant and central coefficients
in the variable Mt. A branch is a composed path with one extra dilation.
-/

section

open Finset Chowla.Clusters Chowla.Lift
namespace Chowla.CentralLift

/-- Integer coordinates of a horizontal displacement. -/
abbrev Hor (ι : Type*) := ι → ℤ

/-- Comparison and branching rules on prime dilates of a separated set of positions. -/
structure System (α ι : Type*) where
  /-- Positions, phases and admissible prime labels. -/
  pos : Frame α
  /-- Radius at which the initial comparisons hold. -/
  base : ℝ
  /-- Largest radius at which the branch counting and descent rules apply. -/
  limit : ℝ
  /-- Enlargement of the comparison radius in one descent. -/
  grow : ℝ → ℝ
  base_ge : 1 / 10 ≤ base
  grows : ∀ ⦃C⦄, 0 ≤ C → C ≤ grow C
  monotone : Monotone grow
  /-- Comparison at a given radius with specified horizontal and central data. -/
  Comp : ℝ → Pt α → Pt α → Hor ι → Coeff → Prop
  degree : ∀ ⦃C u v c D⦄, Comp C u v c D → Degree pos.d D
  location : ∀ ⦃C u v c D⦄, Comp C u v c D → |pos.loc u - pos.loc v| ≤ C * pos.Q
  extend : ∀ ⦃C R u v c D⦄, Comp C u v c D → C ≤ R → Comp R u v c D
  reverse : ∀ ⦃C u v c D⦄, Comp C u v c D → Comp C v u (-c) (-D)
  /-- A common prime label witnessing a horizontal difference between two points. -/
  Branch : ℝ → Pt α → Pt α → ℕ → Hor ι → Prop
  /-- Possible horizontal differences for a fixed pair at a given radius. -/
  palette : ℝ → Pt α → Pt α → Finset (Hor ι)
  /-- Uniform bound for the number of possible differences. -/
  J : ℕ
  /-- Sharper bound for the number of differences at the initial radius. -/
  J₀ : ℕ
  colors : ∀ ⦃C u v a c⦄, C ≤ limit → Branch C u v a c → c ∈ palette C u v
  color_cap : ∀ ⦃C⦄, C ≤ limit → ∀ u v, (palette C u v).card ≤ J
  initial_cap : ∀ u v, (palette base u v).card ≤ J₀
  two : ∀ ⦃C⦄ ⦃u v a : Pt α⦄ ⦃c e D B⦄, C ≤ limit →
    u.2 ∈ pos.P → v.2 ∈ pos.P → a.2 ∈ pos.P →
    Comp C u a c D → Comp C v a e B → Branch C u v a.2 (c - e)
  three : ∀ ⦃C x x' y y' p q r s c e f D B A⦄, C ≤ limit →
    p ∈ pos.P → q ∈ pos.P → r ∈ pos.P → s ∈ pos.P →
    Comp C (x, p) (y, q) c D → Comp C (x', p) (y', q) e B →
    Comp C (x, r) (x', s) f A → Branch C (y, r) (y', s) p (f - c + e)
  descend : ∀ ⦃C u v a b c⦄, C ≤ limit → a ∈ pos.P → b ∈ pos.P → a ≠ b →
    Branch C u v a c → Branch C u v b c → ∃ e D, Comp (grow C) u v e D

namespace System

variable {α ι : Type*} (G : System α ι) {C R : ℝ} {u v : Pt α}

/-- Prime labels in the underlying frame. -/
abbrev P := G.pos.P
/-- Lower endpoint of the dyadic prime band. -/
abbrev Q := G.pos.Q
/-- Undilated position of a vertex. -/
abbrev X := G.pos.X
/-- Number of available primes, viewed as a real number. -/
abbrev N := G.pos.N
/-- Position of a vertex after dilation by its prime label. -/
abbrev loc := G.pos.loc
/-- Small loss factor `N ^ (-1/10000)` used in density estimates. -/
abbrev weak := G.pos.weak
/-- Integer cutoff obtained by rounding `N ^ (95/100)` down. -/
abbrev cutoff := G.pos.cutoff
/-- Multiplicity threshold obtained by rounding `N ^ (99/100)` up. -/
abbrev threshold := G.pos.threshold
/-- The radius is within the range of the descent rules. -/
abbrev Small (C : ℝ) := C ≤ G.limit
/-- Radius after two applications of the enlargement rule. -/
abbrev outer (C : ℝ) := G.grow (G.grow C)
/-- Radius after the first enlargement of the base scale. -/
abbrev initial := G.grow G.base
/-- Bound for the number of combinations of a color and a position within one window. -/
abbrev occupancy := G.J * width G.limit

/-- The two points admit a comparison at radius `C`. -/
def D (C : ℝ) (u v : Pt α) : Prop := ∃ c A, G.Comp C u v c A

/-- A set of prime-labelled points whose members are pairwise comparable. -/
def Cluster (C : ℝ) (S : Finset (Pt α)) : Prop :=
  (∀ z ∈ S, z.2 ∈ G.P) ∧ ∀ u ∈ S, ∀ v ∈ S, G.D C u v

/-- The edges obey the frame constraints and admit comparisons at the base scale. -/
def Respects (E : Edges α) : Prop :=
  G.pos.Respects E ∧ ∀ ⦃x y p q⦄, (p, q) ∈ E x y → G.D G.base (x, p) (y, q)

lemma labelling {E : Edges α} (h : G.Respects E) : Labelling E G.P := G.pos.labelling h.1

lemma D_loc (h : G.D C u v) : |G.loc u - G.loc v| ≤ C * G.Q := by
  obtain ⟨_, _, h⟩ := h
  exact G.location h

lemma symm (h : G.D C u v) : G.D C v u := by
  obtain ⟨_, _, h⟩ := h
  exact ⟨_, _, G.reverse h⟩

lemma D_mono (h : G.D C u v) (hle : C ≤ R) : G.D R u v := by
  obtain ⟨_, _, h⟩ := h
  exact ⟨_, _, G.extend h hle⟩

lemma cluster_mono {S T : Finset (Pt α)} (h : G.Cluster C S) (ht : T ⊆ S) :
    G.Cluster C T := ⟨fun z hz => h.1 z (ht hz), fun _ hu _ hv => h.2 _ (ht hu) _ (ht hv)⟩

lemma thin_cluster {S : Finset (Pt α)} (hc : G.Cluster C S) : Thin S (width C) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · intro p
    simp
  exact G.pos.thin_loc S (G.loc z) hc.1 fun u hu => G.D_loc (hc.2 u hu z hz)

lemma le_grow (hC : 0 ≤ C) : C ≤ G.grow C := G.grows hC
lemma grow_nonneg (hC : 0 ≤ C) : 0 ≤ G.grow C := hC.trans (G.grows hC)
lemma le_outer (hC : 0 ≤ C) : C ≤ G.outer C := (G.grows hC).trans (G.grows (G.grow_nonneg hC))
lemma outer_mono (h : C ≤ R) : G.outer C ≤ G.outer R := G.monotone (G.monotone h)
lemma small_mono (h : C ≤ R) (hs : G.Small R) : G.Small C := h.trans hs

variable [Fintype α]
/-- All pairs of a vertex and an admissible prime label. -/
abbrev pool := G.pos.pool
/-- Points whose dilated positions lie within `C * Q` of the center. -/
abbrev window := G.pos.window

end System
end Chowla.CentralLift

end

open Finset Chowla.Clusters Chowla.Lift
namespace Chowla.CentralLift.System

variable {α ι : Type*} (F : System α ι) {C : ℝ} {u v : Pt α} {p : ℕ}

open scoped Classical in
/-- Primes witnessing at least one branch between two fixed points. -/
def branches (C : ℝ) (u v : Pt α) := F.P.filter fun a => ∃ c, F.Branch C u v a c

/-- If descent fails, distinct dilations have disjoint sets of colours. -/
theorem branch_cap (hs : F.Small C) (h : ¬F.D (F.grow C) u v) :
    (F.branches C u v).card ≤ F.J := by
  classical
  let f (a : ℕ) := if h : ∃ c, F.Branch C u v a c then h.choose else (0 : Hor ι)
  have hf (a) (ha : a ∈ F.branches C u v) : F.Branch C u v a (f a) := by
    have hh := (mem_filter.mp ha).2
    unfold f
    rw [dite_eq_left hh]
    exact hh.choose_spec
  apply le_trans _ (F.color_cap hs u v)
  refine card_le_card_of_injOn f (fun a ha => F.colors hs (hf a ha)) ?_
  intro a ha b hb he
  by_contra hne
  have he' := hf a ha
  rw [he] at he'
  exact h (F.descend hs (mem_filter.mp ha).1 (mem_filter.mp hb).1 hne he' (hf b hb))

/-- More than J times the local occupancy gives a descended comparison. -/
theorem common (hs : F.Small C) (hu : u.2 ∈ F.P) (hv : v.2 ∈ F.P)
    {S : Finset (Pt α)} (hsize : F.occupancy < S.card)
    (hp : ∀ a ∈ S, a.2 ∈ F.P) (ha : ∀ a ∈ S, F.D C u a) (hb : ∀ a ∈ S, F.D C v a) :
    F.D (F.grow C) u v := by
  classical
  by_contra hbad
  have hmap (a : Pt α) (h : a ∈ S) : a.2 ∈ F.branches C u v := by
    obtain ⟨c, A, hA⟩ := ha a h
    obtain ⟨e, B, hB⟩ := hb a h
    exact mem_filter.mpr ⟨hp _ h, _, F.two hs hu hv (hp _ h) hA hB⟩
  have hl := F.pos.thin_loc S (F.loc u) hp (fun a h => F.D_loc (F.symm (ha a h)))
  apply hsize.not_ge
  apply (card_le_mul_card_image_of_maps_to (f := Prod.snd) hmap (width C)
    (fun r _ => hl r)).trans
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul (F.branch_cap hs hbad) (width_mono hs)

theorem between [DecidableEq α] {S T : Finset (Pt α)} (hs : F.Small C)
    (hS : F.Cluster C S) (hT : F.Cluster C T) (h : F.occupancy < (S ∩ T).card)
    (hu : u ∈ S) (hv : v ∈ T) : F.D (F.grow C) u v :=
  F.common hs (hS.1 _ hu) (hT.1 _ hv) h
    (fun a ha => hS.1 a (mem_inter.mp ha).1)
    (fun a ha => hS.2 _ hu a (mem_inter.mp ha).1)
    (fun a ha => hT.2 _ hv a (mem_inter.mp ha).2)

/-- A square with input coordinates x,x', output positions u,v, and
three controlled sides. The transport labels are p,q on each row. -/
def Corner (C : ℝ) (p : ℕ) (u v : Pt α) : Prop :=
  p ∈ F.P ∧ u.2 ∈ F.P ∧ v.2 ∈ F.P ∧
    ∃ q ∈ F.P, ∃ x x' : α, F.D C (x, p) (u.1, q) ∧
      F.D C (x', p) (v.1, q) ∧ F.D C (x, u.2) (x', v.2)

lemma corner_loc (h : F.Corner C p u v) :
    |F.loc u - F.loc v| ≤ (6 * C) * F.Q := by
  obtain ⟨hp, hu, hv, q, hq, x, y, hxu, hyv, hxy⟩ := h
  let a := F.loc (x, u.2) - F.loc (y, v.2)
  let b := F.loc (x, p) - F.loc (u.1, q)
  let c := F.loc (y, p) - F.loc (v.1, q)
  have hC : 0 ≤ C * F.Q := (abs_nonneg _).trans (F.D_loc hxu)
  have hscaled (d : ℕ) (hd : d ∈ F.P) (z : ℝ) (hz : |z| ≤ C * F.Q) :
      |d * z| ≤ 2 * F.Q * (C * F.Q) := by
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul (F.pos.band d hd).2 hz (abs_nonneg _) (by have := F.pos.Qpos; positivity)
  have hid : (q : ℝ) * (F.loc u - F.loc v) = p * a - u.2 * b + v.2 * c := by
    unfold a b c loc Frame.loc
    dsimp only
    ring
  apply le_of_mul_le_mul_left _ F.pos.Qpos
  calc
    _ ≤ (q : ℝ) * |F.loc u - F.loc v| :=
      mul_le_mul_of_nonneg_right (F.pos.band q hq).1 (abs_nonneg _)
    _ = |(p : ℝ) * a - u.2 * b + v.2 * c| := by rw [← hid, abs_mul, Nat.abs_cast]
    _ ≤ |(p : ℝ) * a| + |(u.2 : ℝ) * b| + |(v.2 : ℝ) * c| :=
      (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ 2 * F.Q * (C * F.Q) + 2 * F.Q * (C * F.Q) + 2 * F.Q * (C * F.Q) :=
      add_le_add (add_le_add (hscaled p hp a (F.D_loc hxy)) (hscaled _ hu b (F.D_loc hxu)))
        (hscaled _ hv c (F.D_loc hyv))
    _ = _ := by ring

lemma corner_branch (hs : F.Small C) (h : F.Corner C p u v) :
    p ∈ F.branches C u v := by
  classical
  obtain ⟨hp, hu, hv, q, hq, x, y, ⟨c, D, hD⟩, ⟨e, A, hA⟩, ⟨f, B, hB⟩⟩ := h
  exact mem_filter.mpr ⟨hp, _, F.three hs hp hq hu hv hD hA hB⟩

end Chowla.CentralLift.System
