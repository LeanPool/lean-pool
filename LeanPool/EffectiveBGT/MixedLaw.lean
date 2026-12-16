/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RelativeGoal
public import LeanPool.EffectiveBGT.CubeBalance

/-! Mixtures, continuous families of finite laws, and a lazy choice of
the active law which retains a fixed share of any given test law. -/

@[expose] public noncomputable section
namespace BGT.Walks
open Finset Matrix Spectral
open scoped Pointwise

variable {X Y G ι : Type}

namespace Law

open Classical in
theorem avg_nn (P : Law X) {f : X → ℝ} (h : ∀ x ∈ P.dom, 0 ≤ f x) : 0 ≤ P.avg f := P.ge h

open Classical in
theorem neg (P : Law X) (f : X → ℝ) : P.avg (fun x => - f x) = - P.avg f := by
  simpa only [neg_one_mul] using P.mul (-1) f

open Classical in
theorem div (P : Law X) (f : X → ℝ) (c : ℝ) : P.avg (fun x => f x / c) = P.avg f / c := by
  simp only [div_eq_mul_inv, P.rmul]

open Classical in
theorem abs_le (P : Law X) (f : X → ℝ) : |P.avg f| ≤ P.avg (fun x => |f x|) := by
  apply _root_.abs_le.mpr
  rw [neg_le, ← P.neg]
  exact ⟨P.mono fun _ _ => neg_le_abs _, P.mono fun _ _ => le_abs_self _⟩

open Classical in
/-- Continuity of expectations, including when both the atom masses
and the integrand depend on the parameter. -/
def Family [TopologicalSpace X] (P : X → Law Y) :=
  ∀ f : X → Y → ℝ, (∀ y, Continuous fun x => f x y) → Continuous (fun x => (P x).avg (f x))

open Classical in
theorem family_const [TopologicalSpace X] (P : Law Y) : Family (fun _ : X => P) := by
  classical
  intro f hf
  simp_rw [P.expand]
  exact continuous_finsetSum _ (fun y _ => continuous_const.mul (hf y))

variable [DecidableEq G] (P Q : Law G) {c : ℝ}

open Classical in
/-- Mean with weights c and 1. -/
def mix (c : ℝ) (cp : 0 < c) : Law G where
  dom := P.dom ∪ Q.dom
  avg f := (c * P.avg f + Q.avg f) / (c + 1)
  const d := by rw [P.const, Q.const]; field_simp
  add f g := by rw [P.add, Q.add]; ring
  mul a f := by rw [P.mul, Q.mul]; ring
  mono h := div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left (P.mono fun _ hx => h _ (mem_union_left _ hx)) cp.le)
      (Q.mono fun _ hx => h _ (mem_union_right _ hx))) (by positivity)
  strict h s := by
    obtain ⟨x, hx, t⟩ := s
    have a := fun y hy => h y (mem_union_left Q.dom hy)
    have b := fun y hy => h y (mem_union_right P.dom hy)
    apply div_pos _ (by positivity)
    rcases mem_union.mp hx with e | e
    · exact add_pos_of_pos_of_nonneg (mul_pos cp (P.strict a ⟨x, e, t⟩)) (Q.ge b)
    exact add_pos_of_nonneg_of_pos (mul_nonneg cp.le (P.ge a)) (Q.strict b ⟨x, e, t⟩)

open Classical in
theorem mix_avg (cp : 0 < c) (f : G → ℝ) :
    (P.mix Q c cp).avg f = (c * P.avg f + Q.avg f) / (c + 1) := rfl

open Classical in
theorem mix_dom (cp : 0 < c) : (P.mix Q c cp).dom = P.dom ∪ Q.dom := rfl

open Classical in
theorem mix_times (cp : 0 < c) (f : G → ℝ) :
    (c + 1) * (P.mix Q c cp).avg f = c * P.avg f + Q.avg f := by
  rw [mix_avg, mul_div_cancel₀ _ (by positivity : c + 1 ≠ 0)]

open Classical in
theorem Family.mix [TopologicalSpace X] {P Q : X → Law G}
    (p : Family P) (q : Family Q) (cp : 0 < c) :
    Family (fun x => (P x).mix (Q x) c cp) := by
  intro f hf
  exact ((continuous_const.mul (p f hf)).add (q f hf)).div_const _

variable [Group G]

open Classical in
theorem mix_symm (p : P.Symm) (q : Q.Symm) (cp : 0 < c) : (P.mix Q c cp).Symm := by
  intro f
  rw [mix_avg, mix_avg, p, q]

open Classical in
omit [DecidableEq G] in
theorem one_symm : (point (1 : G)).Symm := by intro f; simp [point]

open Classical in
/-- The condition that the law assigns mass at least one half to the identity. -/
def Lazy (P : Law G) : Prop :=
  ∀ f : G → ℝ, (∀ x ∈ P.dom, 0 ≤ f x) → f 1 ≤ 2 * P.avg f

open Classical in
/-- The law that averages the original law with the point mass at the identity. -/
def slow : Law G := (point 1).mix P 1 one_pos

open Classical in
theorem slow_lazy : P.slow.Lazy := by
  intro f h
  have b := P.avg_nn (f := f) fun _ hx => h _ (mem_union_right _ hx)
  change f 1 ≤ 2 * ((1 * f 1 + P.avg f) / (1 + 1))
  linarith

end Law

open Gap

variable [Group G] [DecidableEq G] {T : Finset G}

open Classical in
/-- A symmetric finite law with the specified support. -/
structure Choice (T : Finset G) where
  /-- The probability law on the fixed alphabet. -/
  law : Law G
  dom : law.dom = T
  sym : law.Symm

namespace Choice

open Classical in
/-- The symmetric uniform law on the alphabet. -/
def flat (t : Alphabet T) : Choice T :=
  ⟨Law.uniform _ ⟨_, t.unit⟩, rfl, Law.uniform_symm _ t.inv⟩

open Classical in
/-- The equal-weight mixture of two choices on the same alphabet. -/
def mix (P Q : Choice T) : Choice T :=
  ⟨P.law.mix Q.law 1 one_pos, by rw [Law.mix_dom, P.dom, Q.dom, union_idempotent],
    Law.mix_symm _ _ P.sym Q.sym _⟩

open Classical in
/-- The law that averages the original law with the point mass at the identity. -/
def slow (P : Choice T) (t : Alphabet T) : Choice T := by
  refine ⟨P.law.slow, ?_, Law.mix_symm _ _ Law.one_symm P.sym _⟩
  rw [Law.slow, Law.mix_dom, P.dom]
  exact union_eq_right.mpr (singleton_subset_iff.mpr t.unit)

variable (t : Alphabet T)

open Classical in
/-- The symmetric law obtained from the coordinate vote on the cube. -/
def poll (x : Cube.Box ↥T) : Choice T := by
  let : Nonempty ↥T := ⟨⟨1, t.unit⟩⟩
  let p := (Cube.vote x).push (fun i : ↥T => i.val)
  let q := (Cube.vote x).push (fun i : ↥T => i.val⁻¹)
  refine ⟨p.mix q 1 one_pos,?_,?_⟩
  · ext v
    simp only [Law.mix_dom, p, q, Law.push, Law.bind, Law.point, Cube.vote, mem_union, mem_biUnion,
      mem_univ, true_and, mem_singleton]
    constructor
    · rintro (⟨i, rfl⟩|⟨i, rfl⟩)
      · exact i.property
      exact t.inv _ i.property
    intro hv
    exact Or.inl ⟨⟨v, hv⟩, rfl⟩
  intro f
  simp only [Law.mix_avg, p, q, Law.push, Law.bind, Law.point, inv_inv, one_mul]
  rw [add_comm]

open Classical in
/-- The lazy mixture of a fixed choice and the vote from a point of the cube. -/
def varied (P : Choice T) (x : Cube.Box ↥T) := (P.mix (poll t x)).slow t

open Classical in
theorem varied_lazy (P : Choice T) (x : Cube.Box ↥T) : (varied t P x).law.Lazy :=
  Law.slow_lazy _

open Classical in
theorem varied_keep (P : Choice T) (x : Cube.Box ↥T) (f : G → ℝ) (nn : ∀ y, 0 ≤ f y) :
    P.law.avg f ≤ 4 * (varied t P x).law.avg f := by
  have p := (poll t x).law.avg_nn (f := f) fun _ _ => nn _
  change P.law.avg f ≤ 4 * ((1 * f 1 + (1 * P.law.avg f + (poll t x).law.avg f) / (1 + 1)) / (1 +
      1))
  linarith [nn 1]

open Classical in
theorem varied_vote [Nonempty ↥T] (P : Choice T) (x : Cube.Box ↥T) (f : G → ℝ)
    (nn : ∀ y, 0 ≤ f y) :
    (Cube.vote x).avg (fun i => f i.val) ≤ 8 * (varied t P x).law.avg f := by
  have a := (Cube.vote x).avg_nn (f := fun i => f i.val⁻¹) fun _ _ => nn _
  have g : (poll t x).law.avg f = ((Cube.vote x).avg (fun i => f i.val) +
      (Cube.vote x).avg (fun i => f i.val⁻¹)) / 2 := by
    simp only [poll, Law.mix_avg, Law.push, Law.bind, Law.point, one_mul, one_add_one_eq_two]
  change _ ≤ 8 * ((1 * f 1 + (1 * P.law.avg f + (poll t x).law.avg f) / (1 + 1)) / (1 + 1))
  linarith only [a, g, nn 1, P.law.avg_nn (f := f) fun _ _ => nn _]

open Classical in
theorem varied_family (P : Choice T) : Law.Family (fun x => (varied t P x).law) := by
  let : Nonempty ↥T := ⟨⟨1, t.unit⟩⟩
  refine Law.Family.mix (Law.family_const _) ?_ one_pos
  refine Law.Family.mix (Law.family_const _) ?_ one_pos
  refine Law.Family.mix ?_ ?_ one_pos
  · intro f hf
    exact Cube.vote_cont _ (fun i => hf i.val)
  · intro f hf
    exact Cube.vote_cont _ (fun i => hf i.val⁻¹)

end Choice
end BGT.Walks
