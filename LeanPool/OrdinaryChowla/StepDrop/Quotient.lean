/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.StepDrop.Top
public import LeanPool.OrdinaryChowla.StepDrop.Frozen
public import LeanPool.OrdinaryChowla.StepDrop.Sample
public import LeanPool.OrdinaryChowla.StepDrop.Branch
public import LeanPool.OrdinaryChowla.StepDrop.Descent

/-! # Produce the next biased test by projection through the top layer -/

@[expose] public section
noncomputable section
open OAI.Erdos3
open scoped TensorProduct BigOperators

namespace Chowla.StepDrop

universe u

theorem quotient_branch (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L M : Type u} [LieRing L] [LieAlgebra ℚ L]
      [LieRing M] [LieAlgebra ℚ M] {d e : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
      (D : RationalFilteredNilmanifold L (s + 1) d) (E : RationalFilteredNilmanifold M (s + 1) e)
      (T : D.Niltest wt) (U : E.Niltest wt) (p H : ℝ),
      0 ≤ p → 0 < H → U.ComplexityLE p →
      ∀ (φ : M →ₗ⁅ℚ⁆ L) (hφ : Filtered E.filtration D.filtration φ.toLinearMap),
      Function.Injective (realificationLieHom φ) → MatrixBound E D φ.toLinearMap p →
      TopInvariant D T E.filtration φ →
      ∀ (a r : D.RealGroup) (X Z : PolyGroup D.filtration.realification)
        (Y : PolyGroup E.filtration.realification),
      (∀ x, U.observable (QuotientGroup.mk x) =
        T.observable (QuotientGroup.mk (a * groupMap D E.filtration φ x * r))) →
      traj E U = Y →
      X * push E.filtration D.filtration φ hφ Y * Z = traj D T →
      Outer D H p X Z →
      Hit (Chowla.Freeze.sample D T.observable (push E.filtration D.filtration φ hφ Y) a r) H p →
      Nonempty (Branch D T H ((p + C) ^ C)) := by
  obtain ⟨b, hb, hdes⟩ := descent.{u, u} s
  obtain ⟨C, hC, hcost⟩ := exists_natPolynomial_eval_budget
    (((Polynomial.X + 3) ^ 11 + Polynomial.C b) ^ b)
  refine ⟨C, hC, ?_⟩
  intro L M _ _ _ _ d e _ _ _ _ _ _ _ _ D E T U p H hp hH hU
    φ hφ hinj hm hinv a r X Z Y hobs hy hx ho hh
  obtain ⟨f, Q, hQF, hQL, hQ, hπ, w, hw⟩ := top_model E hp hU.1
  obtain ⟨τ, hadd, hsmul, ht2, _⟩ :=
    exists_realification_topology_of_grid Q.basis Q.lattice Q.grid Q.grid_pos Q.outer_grid
  let π := topProjection E.filtration
  have hf : Filtered E.filtration Q.filtration π.toLinearMap := by
    rw [hQF]
    exact topProjection_filtered E.filtration
  have hcover : Q.lattice ≤ E.lattice.map (NilpotentLieBCHGroup.mapOfSteps π) := by
    rw [hQL]
    exact le_rfl
  have hkernel : ∀ z ∈ (groupMap Q E.filtration π).ker, ∀ x,
      U.observable (QuotientGroup.mk (z * x)) = U.observable (QuotientGroup.mk x) := by
    intro z hz
    apply frozen_invariant D E T U φ hφ hinv a r hobs
    apply (realification_mkQ_eq_zero_iff (E.filtration.layerIdeal (s + 1)).toSubmodule z.coord).mp
    exact congrArg (fun x : Q.RealGroup => x.coord) (MonoidHom.mem_ker.mp hz)
  let v := (p + 3) ^ 11
  have hpv : p ≤ v := (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 3)).trans
    (le_self_pow₀ (by linarith) (by decide))
  have hv := hp.trans hpv
  obtain ⟨S, hS, ht, hob⟩ := hdes E Q π hf (lieQuotientMap_surjective _) hcover U v hv
    (hU.mono hpv) hQ hπ hkernel
  have hcost' : (v + b) ^ b ≤ (p + C) ^ C := by
    simpa [v, Polynomial.eval₂_pow] using hcost p hp
  have hv' := (growth hb hv).trans hcost'
  have hp' := hpv.trans hv'
  have hse (x : E.RealGroup) :
      S.observable (QuotientGroup.mk (groupMap Q E.filtration π x)) =
      T.observable (QuotientGroup.mk (a * groupMap D E.filtration φ x * r)) :=
    (hob x).trans (hobs x)
  rw [hy] at ht
  obtain ⟨i, t, n, hi, htp, ht', hn, hn', hbias⟩ := hh.mono hH hp'
  have hsig : Bias Q S i t n ((p + C) ^ C) := by
    unfold Bias
    have hval (j : ℕ) : S.eval (fun _ => (i : ℤ) + (t : ℤ) * j) =
        Chowla.Freeze.sample D T.observable
          (push E.filtration D.filtration φ hφ Y) a r (i + t * j) := by
      simpa only [Nat.cast_add, Nat.cast_mul] using
        sample_descends D E Q φ π hφ hf T S a r Y ht hse (i + t * j)
    simp only [hval]
    exact hbias
  exact ⟨{
    M := M, e := e, E := E, cost := hU.1.mono E hp'
    f := f, Q := Q, top := hQF, w := w, adapted := hw
    φ := φ, filtered := hφ, inj := hinj, embedding := hm.mono E D hp'
    projection := hπ.mono E Q hv'
    S := S, complexity := hS.mono hcost'
    a := i, q := t, n := n, shift := by simpa using hi
    pos := htp, stride := ht', lower := hn, upper := hn', bias := hsig
    left := a, right := r, obs := hse
    Y := Y, curve := ht, X := X, Z := Z
    outer := ho.mono D hH hp', exactness := hx
  }⟩

end Chowla.StepDrop
