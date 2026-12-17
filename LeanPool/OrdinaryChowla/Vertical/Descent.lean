/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Vertical.Central
public import LeanPool.OrdinaryChowla.LocalLift.Families
public import LeanPool.OrdinaryChowla.Progressions.Dynamics.ReconstructionBudget
public import LeanPool.OrdinaryChowla.Progressions.Estimates.QuotientInducedMark
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Descending the invariant part through a rational central quotient -/

@[expose] public section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace Chowla.Vertical

open Module NilpotentLieBCHGroup Real LocalSieve
open scoped TensorProduct

/-- Uniform exponent in the Lipschitz estimate for rational reconstruction. -/
def quotientExponent (s : ℕ) : ℕ :=
  Classical.choose (exists_rationalReconstructionLipschitzBound_exp s)

theorem quotientExponent_two (s : ℕ) : 2 ≤ quotientExponent s :=
  (Classical.choose_spec (exists_rationalReconstructionLipschitzBound_exp s)).1

section

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d e : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L s d) (v : L)
    (hz : ∀ w : L, ⁅v, w⁆ = 0) (I : LieIdeal ℚ L)
    (hI : I.toSubmodule = Submodule.span ℚ {v})

include hI in
theorem central_representative (z : D.RealGroup) (h : z.coord ∈ I.toSubmodule.baseChange ℝ) :
    let := D.metricSpace
    ∃ t : Angle, ∀ x, (Central.action D v hz).act t x = z • x := by
  let := D.metricSpace
  rw [hI, Submodule.baseChange_span, Set.image_singleton] at h
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h
  have hm : (Central.period D v : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Central.period_pos D v).ne'
  refine ⟨((a / Central.period D v : ℝ) : Angle), ?_⟩
  intro x
  rw [Central.action_coe]
  congr 1
  apply NilpotentLieBCHGroup.ext
  change (a / Central.period D v : ℝ) • Central.direction D v = z.coord
  rw [Central.direction_eq, smul_smul, div_mul_cancel₀ _ hm]
  exact ha

variable [TopologicalSpace (ℝ ⊗[ℚ] (L ⧸ I))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ I))]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] (L ⧸ I))] [T2Space (ℝ ⊗[ℚ] (L ⧸ I))]
    (E : RationalFilteredNilmanifold (L ⧸ I) s e)

/-- Homomorphism on real groups induced by projection along the central line. -/
abbrev lineMap := realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
  (hM := E.filtration.lowerCentralSeries_eq_bot) (lieQuotientMap I)

omit [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  [TopologicalSpace (ℝ ⊗[ℚ] (L ⧸ I))] [IsTopologicalAddGroup (ℝ ⊗[ℚ] (L ⧸ I))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (L ⧸ I))] [T2Space (ℝ ⊗[ℚ] (L ⧸ I))] in
theorem lineMap_surjective (y : E.Space) :
    ∃ x : D.RealGroup, QuotientGroup.mk (lineMap D I E x) = y := by
  induction y using Quotient.inductionOn with
  | h y =>
    obtain ⟨x, hx⟩ := LinearMap.lTensor_surjective ℝ (lieQuotientMap_surjective I) y.coord
    exact ⟨⟨x⟩, congrArg QuotientGroup.mk (NilpotentLieBCHGroup.ext hx)⟩

variable {p : ℝ} (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p) (hE : E.GeometryComplexityLE p)
    (hΓ : E.lattice ≤ D.lattice.map (mapOfSteps
      (hL := D.filtration.lowerCentralSeries_eq_bot) (hM :=
        E.filtration.lowerCentralSeries_eq_bot)
      (lieQuotientMap I)))
    (he : ∀ i j, rationalLogHeight (E.basis.repr (lieQuotientMap I (D.basis j)) i) ≤ p)

include hI hp hD hE hΓ he in
theorem descend_one {Q Q' : ℕ} (hQ : (Q : ℝ) ≤ exp p)
    (hQ' : exp ((p + 1 + quotientExponent s) ^ (quotientExponent s)) ≤ Q') (f : D.Space → ℂ)
    (hf : let := D.metricSpace; LipschitzWith (Q : ℝ≥0) f)
    (hb : ∀ y, ‖f y‖ ≤ 1) :
    let := D.metricSpace
    let := E.metricSpace
    ∃ g : E.Space → ℂ, LipschitzWith (Q' : ℝ≥0) g ∧ (∀ y, ‖g y‖ ≤ 1) ∧
      ∀ x : D.RealGroup, g (QuotientGroup.mk (lineMap D I E x)) =
        avg (Central.action D v hz) f (QuotientGroup.mk x) := by
  let := D.metricSpace
  let := E.metricSpace
  let A := Central.action D v hz
  let H := ⌈exp p⌉₊
  have hker (k : D.RealGroup) (hk : k ∈ (lineMap D I E).ker) (x : D.RealGroup) :
      avg A f (QuotientGroup.mk (k * x)) = avg A f (QuotientGroup.mk x) := by
    have hm := (realification_mkQ_eq_zero_iff I.toSubmodule k.coord).mp
      (congrArg (fun z : E.RealGroup => z.coord) (MonoidHom.mem_ker.mp hk))
    obtain ⟨t, ht⟩ := central_representative D v hz I hI k hm
    change avg A f (k • QuotientGroup.mk x) = _
    rw [← ht, avg_invariant]
  have hl : LipschitzWith (Q : ℝ≥0) (avg A f) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm]
    refine avg_sub_le A hf.continuous hf.continuous fun t => ?_
    rw [← dist_eq_norm]
    exact (hf.dist_le_mul _ _).trans_eq (by rw [(A.isometry_act t).dist_eq])
  have hu : ∀ y, ‖avg A f y‖ ≤ ((1 : ℝ≥0) : ℝ) := by simpa using avg_norm A hb
  let : MetricSpace (D.RealGroup ⧸ D.lattice.map realificationHom) := D.metricSpace
  let : MetricSpace (E.RealGroup ⧸ E.lattice.map realificationHom) := E.metricSpace
  obtain ⟨g, hg, hgl, hgu⟩ := exists_lipschitz_realification_reconstruction
    D.basis E.basis (lieQuotientMap I) (lieQuotientMap_surjective I) D.lattice E.lattice hΓ
    D.grid E.grid H D.grid_pos E.grid_pos (one_le_ceil_exp p) D.outer_grid E.outer_grid
    (fun i j => rationalHeightLE_ceil_exp (he i j))
    (fun i j k => rationalHeightLE_ceil_exp (hE.2.2.1 i j k))
    (avg A f) hker Q 1 hl hu
  refine ⟨g, hgl.weaken ?_, fun y => (hgu y).trans_eq NNReal.coe_one, hg⟩
  rw [Fintype.card_fin, Fintype.card_fin, ← NNReal.coe_le_coe, NNReal.coe_natCast]
  refine le_trans ?_ hQ'
  exact (Classical.choose_spec (exists_rationalReconstructionLipschitzBound_exp s)).2
    d e H Q 1 (p + 1) (by linarith) (hD.1.trans (by linarith))
    (hE.1.trans (by linarith)) (ceil_exp_le_exp_add_one hp)
    (by simpa using hQ.trans (exp_le_exp.mpr (show p ≤ p + 1 by linarith)))
    (by simpa using Real.one_le_exp (show 0 ≤ p + 1 by linarith))

include hI hp hD hE hΓ he in
theorem descend_allowed {N Q Q' : ℕ} (hQ : (Q : ℝ) ≤ exp p)
    (hQ' : exp ((p + 1 + quotientExponent s) ^ (quotientExponent s)) ≤ Q') (hqq : Q ≤ Q')
    (F : ℕ → D.Space → ℂ) (hf : let := D.metricSpace; Allowed N Q dist F) :
    let := D.metricSpace
    let := E.metricSpace
    ∃ G : ℕ → E.Space → ℂ, Allowed N Q' dist G ∧ ∀ n < N, ∀ x : D.RealGroup,
      G n (QuotientGroup.mk (lineMap D I E x)) =
        family (Central.action D v hz) F n (QuotientGroup.mk x) := by
  classical
  let := D.metricSpace
  let := E.metricSpace
  have h₀ (n : ℕ) (hn : n < N) := descend_one D v hz I hI E hp hD hE hΓ he hQ hQ'
    (F n) (allowed_lip hf hn) (hf.1 n hn)
  choose! G hl hu hg using h₀
  refine ⟨G, ?_, hg⟩
  have ha := LocalLift.enlarge (allowed (Central.action D v hz) hf)
    (fun _ _ => dist_nonneg) hqq
  obtain ⟨_, q, hq, hq', c, hc, h⟩ := ha
  refine ⟨hu, q, hq, hq', c, hc, ?_⟩
  intro n hn m hm he₁ he₂ x y
  have ht : ‖G n x - G m x‖ ≤ Q' * |(n : ℝ) / N - (m : ℝ) / N| := by
    obtain ⟨z, rfl⟩ := lineMap_surjective D I E x
    rw [hg n hn, hg m hm]
    have hr := h n hn m hm he₁ he₂ (QuotientGroup.mk z) (QuotientGroup.mk z)
    rw [dist_self, add_zero] at hr
    exact hr
  have hs := (hl m hm).dist_le_mul x y
  rw [dist_eq_norm, NNReal.coe_natCast] at hs
  rw [mul_add]
  exact (norm_sub_le_norm_sub_add_norm_sub (G n x) (G m x) (G m y)).trans
    (add_le_add ht hs)

end
end Chowla.Vertical
