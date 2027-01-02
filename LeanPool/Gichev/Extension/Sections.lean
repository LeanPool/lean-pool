/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.PurePower
public import LeanPool.Gichev.Extension.Zonal

/-!
# Affine plane sections of the sphere
-/

@[expose] public section

noncomputable section
namespace Conic
open Finset MvPolynomial
variable {u v : Vec} {p : Form} {n : ℕ}

/-- Spherical zero set of a ternary form. -/
def surface (p : Form) := {z : Vec | unit z ∧ eval z p = 0}

/-- Affine plane sections of the sphere. A tangent plane contributes a single
    point and a disjoint plane contributes the empty set. -/
def Sections (S : Set Vec) : Prop :=
  ∃ A : Set (Vec × ℝ), A.Finite ∧ (∀ a ∈ A, a.1 ≠ 0) ∧
    ∀ z, z ∈ S ↔ unit z ∧ ∃ a ∈ A, eval z (lin a.1) = a.2

theorem levels (hu : u ≠ 0) {B : Set ℝ} (hb : B.Finite)
    (h : ∀ z, unit z → (eval z p = 0 ↔ eval z (lin u) ∈ B)) :
    Sections (surface p) := by
  refine ⟨(fun t => (u, t)) '' B, hb.image _, ?_, ?_⟩
  · rintro _ ⟨t, _, rfl⟩; exact hu
  · intro z
    constructor
    · rintro ⟨hz, hv⟩
      exact ⟨hz, _, ⟨_, (h _ hz).mp hv, rfl⟩, rfl⟩
    · rintro ⟨hz, _, ⟨t, ht, rfl⟩, he⟩
      exact ⟨hz, (h _ hz).mpr (show eval z (lin u) ∈ B by
        change eval z (lin u) = t at he; rwa [he])⟩

theorem section_small (hp : p.IsHomogeneous n) (hn : n ≤ 1) (pn : p ≠ 0) :
    Sections (surface p) := by
  rcases Nat.eq_zero_or_pos n with rfl|h
  · obtain ⟨c, rfl⟩ := degree_zero_is_constant hp
    have hc : c ≠ 0 := by intro h; rw [h, map_zero] at pn; contradiction
    exact ⟨∅, Set.finite_empty, by simp, by simp [surface, hc]⟩
  · have h1 : n = 1 := by omega
    subst n
    obtain ⟨a, rfl⟩ := linear hp
    have ha : a ≠ 0 := by intro h; simp [h, lin] at pn
    exact levels ha (Set.finite_singleton 0) (by intro z _; rfl)

theorem finite_levels (a b : ℝ) (hn : 2 ≤ n) (h : a ≠ 0 ∨ b ≠ 0) :
    {r : ℝ | a * r ^ n = b * r ^ (n - 2)}.Finite := by
  have hs : (signs (b / a)).Finite := by
    rcases lt_trichotomy (b / a) 0 with h|h|h
    · have he : signs (b / a) = ∅ := by
        ext t; simp only [signs, Set.mem_ofPred_eq, Set.notMem_empty, iff_false]; nlinarith
      rw [he]; exact Set.finite_empty
    · rw [h]; exact Set.finite_of_ncard_ne_zero (by rw [signs_zero]; decide)
    · exact Set.finite_of_ncard_ne_zero (by rw [signs_pos h]; decide)
  apply (hs.insert 0).subset
  intro t ht
  change a * t ^ n = b * t ^ (n - 2) at ht
  by_cases ht0 : t = 0
  · exact Or.inl ht0
  have he : a * t ^ 2 = b := by
    apply mul_right_cancel₀ (pow_ne_zero (n - 2) ht0)
    rw [mul_assoc, ←pow_add, Nat.add_sub_of_le hn, ht]
  have ha : a ≠ 0 := by
    intro ha
    rw [ha, zero_mul] at he
    exact (h.resolve_left (not_not.mpr ha)) he.symm
  right
  exact (eq_div_iff ha).mpr ((mul_comm _ _).trans he)

theorem zonal (hp : p.IsHomogeneous n) (hl : 2 ≤ n) (hr : n ≤ 3) (pn : p ≠ 0)
    (h : LinearIndependent ℝ ![lin u, lin v])
    (hu : lap (p * lin u) = 0) (hv : lap (p * lin v) = 0) :
    Sections (surface p) := by
  have hh : rad.IsHomogeneous 2 := by
    have hX (i) : (X i ^ 2 : Form).IsHomogeneous 2 := by simpa using (isHomogeneous_X ℝ i).pow 2
    exact ((hX _).add (hX _)).add (hX _)
  have hc : (4 * p + rad * lap p).IsHomogeneous n := by
    rw [show (4 : Form) = C 4 from (map_ofNat C 4).symm]
    exact (hp.C_mul _).add (by simpa only [Nat.add_sub_of_le hl] using hh.mul (lap_hom hp))
  obtain ⟨a, ha⟩ := axis_power h hc (modified_zero hp hr hu) (modified_zero hp hr hv)
  obtain ⟨b, hb⟩ := axis_power h (lap_hom hp) (dir_lap_zero hp hr hu) (dir_lap_zero hp hr hv)
  have hn : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! hz
    rw [hz.2, map_zero, zero_mul] at hb
    rw [hz.1, map_zero, zero_mul, hb, mul_zero, add_zero] at ha
    exact pn ((mul_eq_zero.mp ha).resolve_left (by norm_num))
  obtain ⟨i, hi⟩ := normal_ne h
  have nz : normal u v ≠ 0 := fun h => hi (congrFun h i)
  apply levels nz (finite_levels a b hl hn)
  intro z hz
  have hm : eval z rad = 1 := by simpa [rad] using (show z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 1 from hz)
  have he := congrArg (eval z) ha
  rw [map_add, map_mul, map_mul, hm, one_mul, hb, map_mul, eval_C,
    map_pow, map_mul, eval_C, map_pow, map_ofNat] at he
  change eval z p = 0 ↔ a * eval z (lin (normal u v)) ^ n = b * eval z (lin (normal u v)) ^ (n - 2)
  constructor <;> intro hx <;> linarith
end Conic
end
