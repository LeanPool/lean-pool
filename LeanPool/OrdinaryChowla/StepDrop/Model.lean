/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.StepDrop.Quotient
public import LeanPool.OrdinaryChowla.StepDrop.Prepare
public import LeanPool.OrdinaryChowla.Freeze.Cover

/-! # Choosing a lattice on the refiltered subgroup

The right rational translation need not normalize the original lattice.
A finite-index change on the source suffices. The filtration is
unchanged, hence the middle polynomial still pushes forward exactly. -/

@[expose] public section
noncomputable section
open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.StepDrop

universe u
attribute [local instance] Refilter.ring Refilter.alg Branch.ring Branch.alg
  Branch.topology Branch.add Branch.smul Branch.hausdorff

variable {L M : Type u} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d : ℕ} {D : RationalFilteredNilmanifold L (s + 1) d}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {T : D.Niltest wt} {H p : ℝ}

theorem Branch.weaken (B : Branch D T H p) {r : ℝ} (hH : 0 < H) (hpr : p ≤ r) :
    Nonempty (Branch D T H r) := by
  have he := Real.exp_le_exp.mpr hpr
  have hneg := Real.exp_le_exp.mpr (neg_le_neg hpr)
  have hM := mul_le_mul_of_nonneg_right he hH.le
  exact ⟨{
    M := B.M, e := B.e, E := B.E, cost := B.cost.mono B.E hpr
    f := B.f, Q := B.Q, top := B.top, w := B.w, adapted := B.adapted
    φ := B.φ, filtered := B.filtered, inj := B.inj
    embedding := B.embedding.mono B.E D hpr
    projection := B.projection.mono B.E B.Q hpr
    S := B.S, complexity := B.complexity.mono hpr
    a := B.a, q := B.q, n := B.n, shift := B.shift.trans hM
    pos := B.pos, stride := B.stride.trans he
    lower := (mul_le_mul_of_nonneg_right hneg hH.le).trans B.lower
    upper := B.upper.trans hM, bias := hneg.trans B.bias
    left := B.left, right := B.right, obs := B.obs
    Y := B.Y, curve := B.curve, X := B.X, Z := B.Z
    outer := B.outer.mono D hH hpr, exactness := B.exactness
  }⟩

omit [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] in
theorem change_source {F G : NilpotentLieFiltration M (s + 1)} (h : F = G)
    (φ : M →ₗ⁅ℚ⁆ L) (hF : Filtered F D.filtration φ.toLinearMap)
    (hG : Filtered G D.filtration φ.toLinearMap) (Y : PolyGroup G.realification) :
    ∃ Y' : PolyGroup F.realification, push F D.filtration φ hF Y' = push G D.filtration φ hG Y := by
  subst F
  exact ⟨Y, rfl⟩

theorem model_branch (s : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {L : Type u} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L (s + 1) d) (T : D.Niltest wt) (p H r : ℝ)
      (B : Refilter D T H p), 0 ≤ r → p ≤ r → 0 < H → T.ComplexityLE r →
      Prepared B r → Nonempty (Branch D T H ((r + A) ^ A)) := by
  obtain ⟨a, ha, hcover⟩ := Chowla.Freeze.exists_cover.{u, u} (s + 1)
  obtain ⟨b, _, hmaps⟩ := Chowla.Freeze.exists_maps.{u, u} (s + 1) 1
  obtain ⟨c, _, hbranch⟩ := quotient_branch.{u} s
  let V : Polynomial ℕ := (Polynomial.X + Polynomial.C a) ^ a
  obtain ⟨A, hA, hcost⟩ := exists_natPolynomial_eval_budget
    ((V + (V + Polynomial.C b) ^ b + Polynomial.C c) ^ c)
  refine ⟨A, hA, ?_⟩
  intro L _ _ d _ _ _ _ D T p H r B hr hpr hH hT P
  obtain ⟨m, hm, hm', hg⟩ := P.right
  obtain ⟨E, hEF, hEb, hE, hcomp⟩ := hcover B.E D B.φ r hr (B.cost.mono B.E hpr)
    hT.1 (fun i j => (B.embedding j i).trans hpr) m hm hm'
  obtain ⟨τ, hadd, hsmul, ht2, _⟩ :=
    exists_realification_topology_of_grid E.basis E.lattice E.grid E.grid_pos E.outer_grid
  let v := (r + a) ^ a
  let l := (v + b) ^ b
  let q := v + l
  have hrv : r ≤ v := growth ha hr
  have hv := hr.trans hrv
  have hl : 0 ≤ l := by dsimp [l]; positivity
  have hvq : v ≤ q := le_add_of_nonneg_right hl
  have hrq := hrv.trans hvq
  have hφ : Filtered E.filtration D.filtration B.φ.toLinearMap := by
    rw [hEF]
    exact B.filtered
  have hinv : TopInvariant D T E.filtration B.φ := by
    rw [hEF]
    exact B.invariant
  have hM : MatrixBound E D B.φ.toLinearMap v := by
    intro i j
    rw [hEb]
    exact (B.embedding i j).trans (hpr.trans hrv)
  have hleft : Chowla.Freeze.Bounded D P.a (Real.exp ((v + ((1 : ℕ) : ℝ)) ^ 1)) :=
    fun i => (P.left i).trans (Real.exp_le_exp.mpr (by rw [pow_one, Nat.cast_one];linarith))
  obtain ⟨f, hf, hval⟩ := hmaps E D B.φ v hv hE.1 (hT.1.mono D hrv)
    (fun i j => hM j i) m hcomp P.a P.b hleft hg
  obtain ⟨Y, hY⟩ := change_source (D := D) hEF B.φ hφ B.filtered B.Y
  obtain ⟨U, hU, htraj, hobs⟩ := frozen_test D E T Y B.φ hl (hT.mono hrv) hE P.a P.b f hf hval
  have he : B.X * push E.filtration D.filtration B.φ hφ Y * B.last = traj D T := by
    rw [hY]
    exact B.identity
  have hh : Hit (Chowla.Freeze.sample D T.observable
      (push E.filtration D.filtration B.φ hφ Y) P.a P.b) H q := by
    rw [hY]
    exact P.hits.mono hH hrq
  obtain ⟨out⟩ := hbranch D E T U q H (hr.trans hrq) hH hU B.φ hφ B.inj
    (hM.mono E D hvq) hinv P.a P.b B.X B.last Y hobs htraj he
    (P.outer.mono D hH hrq) hh
  apply out.weaken hH
  simpa [q, l, v, V, Polynomial.eval₂_pow] using hcost r hr

end Chowla.StepDrop
