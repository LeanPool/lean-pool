/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LocalLift.Native
public import LeanPool.OrdinaryChowla.Transport.Period
public import LeanPool.OrdinaryChowla.Freeze.Period
public import LeanPool.OrdinaryChowla.Transport.ReverseAffine
public import LeanPool.OrdinaryChowla.Transport.Products
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Extending a local pair along an affine prime row -/

@[expose] public section
noncomputable section
open OAI.Erdos3
open Real (exp exp_pos exp_le_exp exp_add add_one_le_exp)
open scoped TensorProduct
namespace Chowla.LocalLift
open Transport (Quality Slow SmallGrid affineCost progression)

private lemma wrapped_read {L : Type} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    (D : RationalFilteredNilmanifold L s d) (z : Transport.Orbit D.filtration.realification)
    (i : ℕ) :
    (QuotientGroup.mk (Freeze.valAt D i (Transport.wrap D.filtration z)) : D.Space) =
      OrbitNet.point D.filtration.realification D.realLattice z i := by
  simp only [Freeze.valAt, Transport.wrap, MonoidHom.comp_apply,
    MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulEquiv.symm_apply_apply, OrbitNet.point]

/-- Extend the slow factor by inverse substitution. For the rational factor only
the residual in the projection kernel is reindexed modulo its short period. -/
theorem affine_extension (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d e k : ℕ} {D : RationalFilteredNilmanifold L s d}
      {B : RationalFilteredNilmanifold M s e} {π : L →ₗ⁅ℚ⁆ M} {u : ℝ},
      1 ≤ u → ∀ (A : Data D B π k u) (P H p : ℕ), 0 < H → exp ((u + C) ^ C) < P →
      p ∈ Law.primes P → ∀ (b : Fin p) (a r : Transport.Orbit D.filtration.realification)
      (Y : ℕ), (Y : ℝ) ≤ exp u → Quality D.filtration D.basis H Y a r →
      ∀ (x y : Transport.Orbit B.filtration.realification),
      A.orbit.π a = progression B.filtration.realification p b x →
      A.orbit.π r = progression B.filtration.realification p b y →
      ∀ r₀ : Transport.Orbit D.filtration.realification, A.orbit.π r₀ = y →
      SmallGrid D.filtration D.basis u r₀ →
      ∃ a' r', A.orbit.π a' = x ∧ A.orbit.π r' = y ∧ A.affine.line b a' = a ∧
      (∀ i, A.orbit.read (A.affine.line b r') i = A.orbit.read r i) ∧ ∃ X : ℕ,
      (X : ℝ) ≤ exp ((u + C) ^ C) ∧ Quality D.filtration D.basis (↑(P * H) : ℝ) X a' r' := by
  obtain ⟨K, hK, hgrid⟩ := Transport.period_extension s
  obtain ⟨J, hJ, hperiod⟩ := Freeze.exists_period s
  let W := (s + 1) * 2 ^ s * 4 ^ s
  let R : Polynomial ℕ := ((Polynomial.X + Polynomial.C K) ^ K + Polynomial.C J) ^ J +
    Polynomial.C W + Polynomial.X
  obtain ⟨C, hC, hbud⟩ := exists_natPolynomial_eval_budget R
  refine ⟨C, hC, ?_⟩
  intro L M _ _ _ _ _ _ _ _ d e k D B π u hu A P H p hH hP hp b a r Y hY hQ x y ha hr r₀ hr₀ h₀
  have hu₀ := zero_le_one.trans hu
  have hbig : ((u + K) ^ K + J) ^ J + W + u ≤ (u + C) ^ C := by
    simpa only [R, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_C,
      Nat.coe_castRingHom] using hbud u hu₀
  have hKbig : u ≤ (u + K) ^ K :=
    (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
      (le_self_pow₀ (hu.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))) (by omega))
  have hJbig : (u + K) ^ K ≤ ((u + K) ^ K + J) ^ J :=
    (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
      (le_self_pow₀ ((hu.trans hKbig).trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))
        (by omega))
  have hcost : ((u + K) ^ K + J) ^ J ≤ (u + C) ^ C := by linarith [Nat.cast_nonneg (α := ℝ) W]
  have hP' : 0 < P := Nat.cast_pos.mp ((exp_pos _).trans hP)
  obtain ⟨hs, q, hq, hqY, hg⟩ := hQ
  obtain ⟨a', hax, ha', hs'⟩ := A.affine.smooth b
    (bound := Slow D.filtration D.basis ((P : ℝ) * H) (affineCost s Y))
    ha (Transport.progression_injective B.filtration.realification p b)
    ⟨Transport.reverse D.filtration.realification p b a, Transport.progression_reverse b a,
      hs.inverse_progression (Nat.one_le_cast.mpr hH) hP' hp b⟩
  have hsmall : SmallGrid D.filtration D.basis u r :=
    ⟨q, hq, (Nat.cast_le.mpr hqY).trans hY, hg⟩
  let z := (progression D.filtration.realification p b r₀)⁻¹ * r
  obtain ⟨⟨m, hm, hmB, hmz⟩, hres⟩ := hgrid D A.source h₀ hsmall b
  obtain ⟨t, ht, htB, hcos⟩ := hperiod D ((u + K) ^ K) (hu.trans hKbig)
    (A.source.mono _ hKbig) m hm hmB
  have htp : t < p := Nat.cast_lt.mp <| htB.trans_lt <| (exp_le_exp.mpr hcost).trans_lt
    (hP.trans_le (Nat.cast_le.mpr (Law.mem_primes.mp hp).1.1))
  have hread : ∀ n m, n ≡ m [MOD t] → A.orbit.read z n = A.orbit.read z m := by
    intro n m hnm
    have he := hcos (Transport.wrap D.filtration z) (Transport.wrapped_grid.mp hmz) n m hnm
    rw [wrapped_read, wrapped_read] at he
    exact he
  obtain ⟨r', hry, hr', q', hq', hqB, hg'⟩ := A.affine.rational b
    (bound := SmallGrid D.filtration D.basis ((u + K) ^ K))
    (Law.mem_primes.mp hp).2 hr r₀ hr₀ z rfl ht htp hread (fun a _ c _ => hres a c)
  refine ⟨a', r', hax, hry, ha', hr', max (affineCost s Y) q', ?_, ?_, q', hq',
    le_max_right _ _, hg'⟩
  · rw [Nat.cast_max]
    refine max_le ?_ (hqB.trans (exp_le_exp.mpr (hJbig.trans hcost)))
    have hW : (W : ℝ) + u ≤ (u + C) ^ C := by linarith
    apply le_trans _ (exp_le_exp.mpr hW)
    have he : affineCost s Y = W * Y := by unfold affineCost W; rw [mul_right_comm _ Y]
    rw [he, Nat.cast_mul, exp_add]
    exact mul_le_mul ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)) hY
      (Nat.cast_nonneg _) (exp_pos _).le
  · rw [Nat.cast_mul]
    exact hs'.mono (le_max_left _ _)

end Chowla.LocalLift
