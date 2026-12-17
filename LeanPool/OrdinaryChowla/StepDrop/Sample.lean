/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.StepDrop.Through
public import LeanPool.OrdinaryChowla.StepDrop.Transport
public import LeanPool.OrdinaryChowla.Freeze.Basic
public import LeanPool.OrdinaryChowla.Progressions.Lattices.PhysicalSubboxResidueSlice

/-! # Interval averages and their frozen subprogressions -/

@[expose] public section
noncomputable section
open OAI.Erdos3
open scoped BigOperators TensorProduct

namespace Chowla.StepDrop

/-- One-variable integer box based at zero with the specified side length. -/
def box (n : ℕ) := translatedIntegerBox (0 : Unit → ℤ) (fun _ => n)

theorem box_nonempty {n : ℕ} (hn : 0 < n) : (box n).Nonempty := by
  exact ⟨0, (mem_translatedIntegerBox _ _ _).mpr (fun i => by simp [hn])⟩

theorem box_mean (n : ℕ) (f : (Unit → ℤ) → ℂ) :
    (𝔼 x ∈ box n, f x) = 𝔼 i ∈ Finset.range n, f (fun _ => i) := by
  symm
  refine Finset.expect_bij (fun i _ _ => (i : ℤ)) ?_ (fun _ _ => rfl) ?_ ?_
  · intro i hi
    exact (mem_translatedIntegerBox _ _ _).mpr
      (fun _ => by simpa using Finset.mem_range.mp hi)
  · intro i _ j _ h
    exact_mod_cast congrFun h ()
  · intro x hx
    have hx' : 0 ≤ x () ∧ x () < n := by
      simpa using (mem_translatedIntegerBox _ _ _).mp hx ()
    refine ⟨(x ()).toNat, Finset.mem_range.mpr (by omega), ?_⟩
    funext i
    cases i
    exact Int.toNat_of_nonneg hx'.1

/-- A short progression on which the value function has large mean.
The upper bounds refer to the original ambient scale. -/
def Hit (f : ℕ → ℂ) (H p : ℝ) : Prop :=
  ∃ a q n : ℕ, (a : ℝ) ≤ Real.exp p * H ∧ 0 < q ∧ (q : ℝ) ≤ Real.exp p ∧
    Real.exp (-p) * H ≤ n ∧ (n : ℝ) ≤ Real.exp p * H ∧
    Real.exp (-p) ≤ ‖𝔼 j ∈ Finset.range n, f (a + q * j)‖

theorem Hit.mono {f : ℕ → ℂ} {H p r : ℝ}
    (hf : Hit f H p) (hH : 0 < H) (hpr : p ≤ r) : Hit f H r := by
  obtain ⟨a, q, n, ha, hq, hq', hn, hn', h⟩ := hf
  have hv := Real.exp_le_exp.mpr hpr
  have hu := Real.exp_le_exp.mpr (neg_le_neg hpr)
  have hs := mul_le_mul_of_nonneg_right hv hH.le
  exact ⟨a, q, n, ha.trans hs, hq, hq'.trans hv,
    (mul_le_mul_of_nonneg_right hu hH.le).trans hn, hn'.trans hs, hu.trans h⟩

variable {L M N : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [LieRing N] [LieAlgebra ℚ N] {s d e f : ℕ} (D : RationalFilteredNilmanifold L (s + 1) d)
  (E : RationalFilteredNilmanifold M (s + 1) e) (Q : RationalFilteredNilmanifold N s f)
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  [TopologicalSpace (ℝ ⊗[ℚ] N)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] N)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] N)] [T2Space (ℝ ⊗[ℚ] N)]

theorem freeze_hit (T : D.Niltest wt) (b : PolyGroup D.filtration.realification)
    {H p : ℝ} {ℓ : ℕ} (hℓ : (ℓ : ℝ) ≤ Real.exp p * H)
    (h : Chowla.Freeze.Conclusion T b H ℓ (Real.exp p)) :
    ∃ a r : D.RealGroup, Chowla.Freeze.Bounded D a (Real.exp p) ∧
      Chowla.Freeze.Rational D r (Real.exp p) ∧
      Hit (Chowla.Freeze.sample D T.observable b a r) H p := by
  obtain ⟨a, r, ha, _, hr, i, t, n, ht, ht', hn, hi, hlo, hb⟩ := h
  have hst : n - 1 ≤ t * (n - 1) := Nat.le_mul_of_pos_left _ ht
  refine ⟨a, r, ha, hr, i, t, n, (Nat.cast_le.mpr (show i ≤ ℓ by omega)).trans hℓ, ht, ht', ?_,
    (Nat.cast_le.mpr (show n ≤ ℓ by omega)).trans hℓ, ?_⟩
  · rwa [Real.exp_neg, mul_comm, ← div_eq_mul_inv]
  · rwa [Real.exp_neg]

theorem sample_descends (φ : M →ₗ⁅ℚ⁆ L) (ψ : M →ₗ⁅ℚ⁆ N)
    (hφ : Filtered E.filtration D.filtration φ.toLinearMap)
    (hψ : Filtered E.filtration Q.filtration ψ.toLinearMap)
    (T : D.Niltest wt) (S : Q.Niltest wt) (a r : D.RealGroup)
    (Y : PolyGroup E.filtration.realification)
    (ht : traj Q S = push E.filtration Q.filtration ψ hψ Y)
    (ho : ∀ x, S.observable (QuotientGroup.mk (groupMap Q E.filtration ψ x)) =
      T.observable (QuotientGroup.mk (a * groupMap D E.filtration φ x * r))) (i : ℕ) :
    S.eval (fun _ => i) = Chowla.Freeze.sample D T.observable
      (push E.filtration D.filtration φ hφ Y) a r i := by
  change S.observable (QuotientGroup.mk (Q.filtration.realification.polynomialOrbitEval wt
    (fun _ => (i : ℤ)) ((Q.filtration.realification.polynomialOrbitCoordinates wt).symm
      (traj Q S)))) = _
  rw [ht, push_eval]
  unfold Chowla.Freeze.sample Chowla.Freeze.valAt
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, push_eval]
  exact ho _

end Chowla.StepDrop
