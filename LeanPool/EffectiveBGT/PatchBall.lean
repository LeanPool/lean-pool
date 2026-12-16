/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.PatchQuotient

/-! Small balls in the quotient model retain the length of their
lifts. In particular a complete cyclic subgroup cannot fit in one. -/

@[expose] public noncomputable section
namespace BGT.Layers.Patch
open Finset Subgroup Local Local.Paths
open scoped Pointwise commutatorElement

variable {G H : Type} [Group H] {L : Local G} {K : Local.Budget} {A : Finset G}
  {R : Regular L A K} {ρ a b c : ℝ} {x y z : G} {u v : H}
  (P : Patch R ρ H)

open Classical in
/-- The image in the patch quotient of the inner ball rescaled by `ρ`. -/
def ball (a : ℝ) : Finset P.W :=
  ((R.inner_finite P.h (a * ρ)).toFinset).image P.q

open Classical in
theorem mem_ball {v : P.W} : v ∈ P.ball a ↔ ∃ x ∈ R.inner (a * ρ), P.q x = v := by
  simp only [ball, mem_image, Set.Finite.mem_toFinset]

open Classical in
theorem mono (l : a ≤ b) : P.ball a ⊆ P.ball b := by
  intro v hv
  obtain ⟨x, hx, rfl⟩ := P.mem_ball.mp hv
  exact P.mem_ball.mpr ⟨_, R.mono (mul_le_mul_of_nonneg_right l P.pos.le) hx, rfl⟩

open Classical in
theorem unit (p : 0 ≤ a) : 1 ∈ P.ball a :=
  P.mem_ball.mpr ⟨_, R.unit P.h (mul_nonneg p P.pos.le), P.q_one⟩

open Classical in
include P in
theorem within (hx : x ∈ R.inner (a * ρ)) (l : a ≤ 1) : x ∈ R.inner (1 * ρ) :=
  R.mono (mul_le_mul_of_nonneg_right l P.pos.le) hx

open Classical in
theorem inv {u : P.W} (hx : u ∈ P.ball a) (l : a ≤ 1) : u⁻¹ ∈ P.ball a := by
  obtain ⟨x, h, rfl⟩ := P.mem_ball.mp hx
  exact P.mem_ball.mpr ⟨_, R.inverse P.h h, P.q_inv (P.within h l)⟩

open Classical in
theorem join_ball {u v : P.W} (hx : u ∈ P.ball a) (hy : v ∈ P.ball b)
    (l : a + 2 * b ≤ 1) : u * v ∈ P.ball (a + 2 * b) := by
  obtain ⟨x, h, rfl⟩ := P.mem_ball.mp hx
  obtain ⟨y, k, rfl⟩ := P.mem_ball.mp hy
  obtain ⟨z, e⟩ := P.prod h k le_rfl (l.trans (by norm_num))
  refine P.mem_ball.mpr ⟨_, z,?_⟩
  rw [q, e, P.send_mul (P.member (P.within h (by linarith [P.nonneg k])))
    (P.member (P.within k (by linarith [P.nonneg h])))]
  rfl

open Classical in
theorem bracket {u v : P.W} (hx : u ∈ P.ball a) (hy : v ∈ P.ball b)
    (l : a ≤ 1) (r : b ≤ 1) : ⁅u, v⁆ ∈ P.ball (a * b) := by
  obtain ⟨x, h, rfl⟩ := P.mem_ball.mp hx
  obtain ⟨y, k, rfl⟩ := P.mem_ball.mp hy
  obtain ⟨z, hz, e⟩ := P.mem.mp (P.comm h k l r)
  refine P.mem_ball.mpr ⟨z, hz,?_⟩
  rw [q, e, P.send_comm (P.member (P.within h l)) (P.member (P.within k r))]
  rfl

open Classical in
theorem gen : closure (P.ball 1 : Set P.W) = ⊤ := by
  let V := closure (P.ball 1 : Set P.W)
  let f := QuotientGroup.mk' P.I
  have t : V.comap f = ⊤ := by
    apply span_le
    intro w hw
    apply mem_comap.mpr
    apply Subgroup.subset_closure
    obtain ⟨x, hx, e⟩ := P.mem.mp hw
    refine P.mem_ball.mpr ⟨x, hx,?_⟩
    rw [q, e, P.send_apply w.property]
  apply top_unique
  intro x _
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
  exact mem_comap.mp (show y ∈ V.comap f by rw [t]; trivial)

open Classical in
theorem restore (hx : x ∈ R.inner (5 * ρ)) (full : P.f x ∈ P.U)
    (h : P.q x ∈ P.ball a) (sm : a ≤ 1) : x ∈ R.inner (a * ρ) := by
  obtain ⟨y, hy, e⟩ := P.mem_ball.mp h
  have fy := P.within hy sm
  obtain ⟨d, r⟩ := P.prod hx (R.inverse P.h fy) (by norm_num : (5 : ℝ) + 2 * 1 ≤ 7) (by norm_num)
  rw [P.inverse (P.big fy (by norm_num))] at r
  have diff : L.total x (L.inv y) ∈ R.inner 0 := by
    have z := (P.send_eq full (P.member fy)).mp e.symm
    rw [← r] at z
    simpa using P.back z (P.big d (by norm_num)) (by norm_num)
  have v := (R.diff_iff P.h (R.mono (by linarith [P.cap] : 5 * ρ ≤ 1) hx) (P.small fy)).mpr diff
  exact ⟨hx.1, (R.length_congr (R.near P.h hx) (R.near P.h hy) v).le.trans hy.2⟩

open Classical in
theorem free (g : P.W) (all : ∀ i : ℕ, g ^ i ∈ P.ball 1) : g = 1 := by
  obtain ⟨x, hx, eq⟩ := P.mem_ball.mp (show g ∈ P.ball 1 from by simpa using all 1)
  have step (i : ℕ) :
      L.val (List.replicate i x) ∈ R.inner (1 * ρ) ∧ P.q (L.val (List.replicate i x)) = g ^ i := by
    induction i with
    | zero =>
      rw [List.replicate_zero, pow_zero]
      exact ⟨R.unit P.h (by have := P.pos; positivity), P.q_one⟩
    | succ i ih =>
      obtain ⟨h, e⟩ := ih
      obtain ⟨d, f⟩ := P.prod hx h (by norm_num : (1 : ℝ) + 2 * 1 ≤ 5) (by norm_num)
      have q := (P.q_mul hx h (P.big d (by norm_num))
        (total_mul P.h hx.1.1 h.1.1 (by decide)))
      rw [eq, e, ← pow_succ'] at q
      rw [List.replicate_succ]
      refine ⟨P.restore (x := L.total x (L.val (List.replicate i x))) d ?_
        (q.symm ▸ all _) le_rfl, q⟩
      rw [f]
      exact P.U.mul_mem (P.member hx) (P.member h)
  have z : R.t x ≤ 0 := by
    by_contra! p
    obtain ⟨j, hj⟩ := exists_nat_gt (2 * (1 * ρ) / R.t x)
    have jp : 0 < (j : ℝ) := lt_trans (by have := P.pos; positivity) hj
    have v := R.sharpen P.h (by have := P.pos; positivity : 0 ≤ 1 * ρ)
      (by linarith [P.cap]) (Nat.cast_pos.mp jp)
      (run_of_values P.h (fun _ hx => hx.1.1) (fun i _ _ => (step i).1))
    apply not_lt_of_ge v.2 ((div_lt_iff₀ jp).mpr ?_)
    rw [mul_comm (R.t x)]
    exact (div_lt_iff₀ p).mp hj
  rw [← eq, ← P.q_one, P.q_eq hx (R.unit P.h (by have := P.pos; positivity))]
  exact (R.size_zero P.h _).mp (by
    rw [R.size_pi P.h (P.small hx), (R.zero_iff P.h hx).mp ⟨hx.1, z⟩, mul_zero])

end BGT.Layers.Patch
