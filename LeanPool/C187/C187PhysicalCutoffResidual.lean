/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187CutoffFormResidual

/-! Bounded truncation of the exact signed pair potential in the form dual. -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace C187.PassB

/-- The exact part of the pair form removed by zeroing the bounded cutoff tail. -/
noncomputable def physicalPairCutoffResidual {N M : ℕ} (w : KatoPlane → ℝ)
    (n : ℕ) (u v : ConfigurationL2 N M) : ℝ :=
  let V := configurationPairWeight (N := N) (M := M) w
  ∫ z in {z : Configuration N M | (n : ℝ) < |V z|}, V z * u z * v z

attribute [local irreducible] physicalKinetic in
private theorem oscillatorHilbertState_unit_kinetic {N M : ℕ} {ωx ωy : ℝ}
    (y : oscillatorHilbertGraph N M ωx ωy) (hy : ‖y‖ ≤ 1) :
    ‖oscillatorHilbertState N M ωx ωy y‖ ^ 2 ≤ 1 ∧
      physicalKinetic (oscillatorHilbertState N M ωx ωy y) ≤ 1 := by
  let J := oscillatorHilbertState N M ωx ωy
  let z := oscillatorHilbertData N M (y : OscillatorHilbertSpace N M)
  have hz : z ∈ oscillatorGraph ωx ωy := y.property
  let kin := (1 / 2 : ℝ) * ∑ i, ‖z.2.1 i‖ ^ 2
  have hk : physicalKinetic (J y) = kin := physicalKinetic_eq_graph hz
  have henergy := (oscillatorHilbertData_norm_comparison (y : OscillatorHilbertSpace N M)).1
  change ‖J y‖ ^ 2 + kin + ‖z.2.2‖ ^ 2 ≤ ‖y‖ ^ 2 at henergy
  have hkin : 0 ≤ kin := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hy2 : ‖y‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg y) hy
  have hsum : ‖J y‖ ^ 2 + kin ≤ 1 :=
    (le_add_of_nonneg_right (sq_nonneg ‖z.2.2‖)).trans (henergy.trans hy2)
  have hmass : ‖J y‖ ^ 2 ≤ 1 := (le_add_of_nonneg_right hkin).trans hsum
  have hkinBound : kin ≤ 1 := (le_add_of_nonneg_left (sq_nonneg ‖J y‖)).trans hsum
  exact ⟨hmass, hk.symm ▸ hkinBound⟩

private theorem graph_weak_partials {N M : ℕ} {ωx ωy : ℝ}
    (y : oscillatorHilbertGraph N M ωx ωy) :
    HasL2WeakPartials (oscillatorHilbertState N M ωx ωy y) := by
  let q : OscillatorGraphSpace N M := oscillatorHilbertData N M y.val
  have hq : q ∈ oscillatorGraph ωx ωy := y.property
  change HasL2WeakPartials q.1
  exact ⟨fun i x ↦ q.2.1 i x, hq.1, fun i ↦ Lp.memLp (q.2.1 i)⟩

attribute [local irreducible] configurationPairWeight physicalKinetic oscillatorHilbertState in
theorem exists_graph_unit_abs_pair_bound {N M : ℕ} {w : KatoPlane → ℝ} {ωx ωy : ℝ}
    (hrel : PhysicalRelativePairBound N M w) :
    let V := configurationPairWeight (N := N) (M := M) w
    let J := oscillatorHilbertState N M ωx ωy
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y : oscillatorHilbertGraph N M ωx ωy, ‖y‖ ≤ 1 →
      Integrable (fun z => |V z| * (J y z) ^ 2) ∧ (∫ z, |V z| * (J y z) ^ 2) ≤ K := by
  intro V J
  have hrelOne := hrel (1 : ℝ) one_pos
  obtain ⟨C, hC, hb⟩ := hrelOne
  refine ⟨1 + C, by positivity, fun y hy => ?_⟩
  have hd : HasL2WeakPartials (J y) := graph_weak_partials y
  obtain ⟨hin, hval⟩ := hb (J y) hd
  have hUnit := @oscillatorHilbertState_unit_kinetic N M ωx ωy y hy
  obtain ⟨hmass, hkinBound⟩ := hUnit
  have hweighted : C * ‖J y‖ ^ 2 ≤ C := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hmass hC.le
  rw [one_mul] at hval
  exact ⟨hin, hval.trans (add_le_add hkinBound hweighted)⟩

attribute [local irreducible] configurationPairWeight physicalKinetic in
/-- For each fixed graph state, the discarded physical pair form tends to zero
uniformly on the actual form graph's test unit ball. -/
theorem physicalCutoff_residual_graphUnit {N M : ℕ} {w : KatoPlane → ℝ} {ωx ωy : ℝ}
    (hw : Measurable w) (hrel : PhysicalRelativePairBound N M w)
    (x : oscillatorHilbertGraph N M ωx ωy) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ y : oscillatorHilbertGraph N M ωx ωy, ‖y‖ ≤ 1 →
      |@physicalPairCutoffResidual N M w n (oscillatorHilbertState N M ωx ωy x)
        (oscillatorHilbertState N M ωx ωy y)| < ε := by
  let J := oscillatorHilbertState N M ωx ωy
  let V := configurationPairWeight (N := N) (M := M) w
  obtain ⟨K, hK, hb⟩ := exists_graph_unit_abs_pair_bound (ωx := ωx) (ωy := ωy) hrel
  have hx := (oscillatorHilbertState_mem_formDomain hrel x).2.2.1
  have hm : Measurable V := measurable_configurationPairWeight hw
  have ht := signedPotentialCutoff_residual (μ := (volume : Measure (Configuration N M)))
    (V := V) (u := J x) hm hx hK hε
  filter_upwards [ht] with n hn
  intro y hy
  obtain ⟨hi, hby⟩ := hb y hy
  exact hn (J y) hi hby

end C187.PassB
