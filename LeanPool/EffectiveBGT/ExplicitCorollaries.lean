/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.PolynomialGrowth

/-! # Explicit corollaries in the approximate-group development -/

@[expose] public section

namespace BGT
open scoped Pointwise
open Finset LogRank
namespace Displacement
variable {X G : Type} [MetricSpace X] [Group G] [MulAction G X]
variable (iso : ∀ g : G, Isometry (fun y : X => g • y)) (x : X)
include iso

open Classical in
theorem product (g h : G) :
    dist ((g * h) • x) x ≤ dist (h • x) x + dist (g • x) x := by
  rw [mul_smul]
  exact (dist_triangle _ (g • x) _).trans_eq (congrArg (· + dist (g • x) x)
    ((iso g).dist_eq (h • x) x))

open Classical in
theorem inverse (g : G) : dist (g⁻¹ • x) x = dist (g • x) x := by
  have b : dist (g • g⁻¹ • x) (g • x) = dist (g⁻¹ • x) x :=
    (iso g).dist_eq _ _
  rw [smul_inv_smul, dist_comm] at b
  exact b.symm

open Classical in
theorem difference (g h : G) : dist ((h⁻¹ * g) • x) x = dist (g • x) (h • x) := by
  rw [mul_smul]
  have e : dist (h • h⁻¹ • g • x) (h • x) = dist (h⁻¹ • g • x) x :=
    (iso h).dist_eq _ _
  rw [smul_inv_smul] at e
  exact e.symm

variable [DecidableEq G]

open Classical in
/-- Choose one group element for each occupied unit ball. Empty balls
make no contribution and may be assigned the identity. -/
theorem doubling {F : Finset X} (cover : Metric.ball x 4 ⊆ ⋃ z ∈ F, Metric.ball z 1)
    {A : Finset G} (mem : ∀ g, g ∈ A ↔ dist (g • x) x < 2) :
    (A * A).card ≤ F.card * A.card := by
  have reps (z : X) : ∃ h : G, (∃ g : G, dist (g • x) z < 1) → dist (h • x) z < 1 := by
    by_cases b : ∃ g : G, dist (g • x) z < 1
    · exact ⟨b.choose, fun _ => b.choose_spec⟩
    exact ⟨1, fun e => False.elim (b e)⟩
  choose v hv using reps
  have sub : A * A ⊆ F.image v * A := by
    intro g hg
    have d : g • x ∈ Metric.ball x 4 := by
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hg
      exact Metric.mem_ball.mpr ((product iso x a b).trans_lt
        (by linarith [(mem a).mp ha, (mem b).mp hb]))
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (cover d)
    obtain ⟨fz, near⟩ := Set.mem_iUnion.mp hz
    have p := Metric.mem_ball.mp near
    have q := hv z ⟨g, p⟩
    refine Finset.mem_mul.mpr ⟨_, mem_image_of_mem v fz, (v z)⁻¹ * g, (mem _).mpr ?_,
        mul_inv_cancel_left _ _⟩
    rw [difference iso x]
    exact (dist_triangle_right _ _ z).trans_lt (by linarith)
  exact (card_le_card sub).trans (card_mul_le.trans (Nat.mul_le_mul_right _ card_image_le))

open Classical in
theorem word {t : ℝ} {S : Finset G} (small : ∀ g ∈ S, dist (g • x) x < t)
    (n : ℕ) (pos : 0 < n) (g : G) (hg : g ∈ S ^ n) :
    dist (g • x) x < n * t := by
  induction n generalizing g with
  | zero => omega
  | succ n ih =>
    by_cases e : n = 0
    · subst n
      simp only [zero_add, pow_one] at hg
      simpa using small g hg
    rw [pow_succ'] at hg
    obtain ⟨s, hs, h, hh, rfl⟩ := Finset.mem_mul.mp hg
    apply (product iso x _ _).trans_lt
    rw [Nat.cast_succ, add_mul, one_mul]
    exact add_lt_add (ih (Nat.pos_of_ne_zero e) h hh) (small s hs)

open Classical in
theorem at_radius {K M D : ℕ} (pos : 0 < M) {F : Finset X} (card : F.card ≤ K)
    (cover : Metric.ball x 4 ⊆ ⋃ z ∈ F, Metric.ball z 1)
    (finite : ∀ t : ℝ, 0 < t → {g : G | dist (g • x) x < t}.Finite)
    (criterion : ∀ A S : Finset G, A.Nonempty → ((A * A).card : ℝ) ≤ K * (A.card : ℝ) →
      (1 : G) ∈ S → (∀ s ∈ S, s⁻¹ ∈ S) → S ^ M ⊆ A →
      Structure (Subgroup.closure (S : Set G)) M D Set.univ) :
    Structure (Subgroup.closure {g : G | dist (g • x) x < 2 / (M : ℝ)}) M D Set.univ := by
  let t := 2 / (M : ℝ)
  have p : 0 < t := by unfold t; positivity
  let A := (finite 2 (by norm_num)).toFinset
  let S := (finite t p).toFinset
  have mem (g : G) : g ∈ A ↔ dist (g • x) x < 2 := Set.Finite.mem_toFinset _
  have small (g : G) : g ∈ S ↔ dist (g • x) x < t := Set.Finite.mem_toFinset _
  have size := (doubling iso x cover mem).trans (Nat.mul_le_mul_right _ card)
  have eq : (S : Set G) = {g : G | dist (g • x) x < t} := Set.Finite.coe_toFinset _
  rw [← eq]
  apply criterion A S ⟨1, (mem _).mpr (by simp)⟩ (by exact_mod_cast size)
    ((small 1).mpr (by simpa using p))
  · intro s hs
    rw [small, inverse iso x]
    exact (small s).mp hs
  intro g hg
  have d := word iso x (fun y hy => (small y).mp hy) M pos g hg
  rw [show (M : ℝ) * t = 2 from mul_div_cancel₀ _ (by positivity)] at d
  exact (mem g).mpr d

end Displacement


open Classical in
theorem explicitMargulis : ExplicitMargulis := by
  intro X mx G gr act iso K hK cov x finite k M
  obtain ⟨F, c, cover⟩ := cov x
  have pos : 0 < M := by
    have hk : 2 ≤ k := le_max_left _ _
    unfold M doublingPower
    exact Nat.mul_pos (by positivity) (index_pos (by positivity))
  apply Displacement.at_radius iso x pos c cover finite
  intro A S ne size one sym sub
  have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have e := explicitDoubling K hk G A S ne size one sym
  rw [Nat.ceil_natCast] at e
  exact e sub

end BGT
