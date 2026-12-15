/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187HermiteSectorEigenform
public import LeanPool.C187.C187PhysicalTrapConvergence
public import LeanPool.C187.C187ShiftedWeakResolvent
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! The exact shifted trapped inverse acts diagonally on the signed Hermite occupations. -/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace C187.PassB

variable {N M : ℕ} {ωx ωy s : ℝ}

local notation "G" => oscillatorHilbertGraph N M ωx ωy
local notation "J" => oscillatorHilbertState N M ωx ωy
local notation "H" => ConfigurationL2 N M
local notation "Op" => H →L[ℝ] H
local notation "Bilin" => G →L[ℝ] G →L[ℝ] ℝ
local notation "I" => Fin (N + M) → C187.Occupation.Orbital

attribute [local irreducible] oscillatorHilbertState in
/-- The unperturbed shifted oscillator form is coercive on the physical graph. -/
theorem trappedGraphPair_zero_coercive {w : KatoPlane → ℝ}
    (hs : 0 < s) {A : Bilin} (hA : @trappedGraphPair N M ωx ωy 0 w s A) :
    IsCoercive A := by
  let r : ℝ := min s 1
  have hr : 0 < r := lt_min hs zero_lt_one
  refine ⟨r / 2, div_pos hr (by norm_num), fun z => ?_⟩
  let d := oscillatorHilbertData N M (z : OscillatorHilbertSpace N M)
  have hd : d ∈ oscillatorGraph ωx ωy := z.property
  have hJ : d.1 = J z :=
    (oscillatorHilbertData_fst (z : OscillatorHilbertSpace N M)).trans
      (oscillatorHilbertState_apply z).symm
  let m := ‖d.1‖ ^ 2
  let k := (1 / 2 : ℝ) * ∑ i, ‖d.2.1 i‖ ^ 2
  let v := ‖d.2.2‖ ^ 2
  have hm : 0 ≤ m := sq_nonneg _
  have hk : 0 ≤ k := mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hv : 0 ≤ v := sq_nonneg _
  have hnorm : ‖z‖ ^ 2 ≤ 2 * (m + k + v) :=
    (oscillatorHilbertData_norm_comparison (z : OscillatorHilbertSpace N M)).2
  have hzero : physicalForm ωx ωy 0 w d.1 d.1 =
      physicalKinetic d.1 +
        ∫ x : Configuration N M, oscillatorWeight ωx ωy x * d.1 x * d.1 x := by
    unfold physicalForm weightedSchrodingerForm physicalKinetic
    rw [zero_mul, add_zero]
  have hAread : A z z = k + v + s * m := by
    rw [hA z z, ← hJ, real_inner_self_eq_norm_sq, hzero,
      physicalKinetic_eq_graph hd, oscillatorWeight_integral_eq_graph hd]
  have hmk : r * m ≤ s * m := mul_le_mul_of_nonneg_right (min_le_left _ _) hm
  have hkk : r * k ≤ k :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hk).trans_eq (one_mul k)
  have hvv : r * v ≤ v :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hv).trans_eq (one_mul v)
  calc
    _ = (r / 2) * ‖z‖ ^ 2 := by rw [pow_two, mul_assoc]
    _ ≤ (r / 2) * (2 * (m + k + v)) :=
      mul_le_mul_of_nonneg_left hnorm (div_nonneg hr.le (by norm_num))
    _ = r * k + r * v + r * m := by ring
    _ ≤ k + v + s * m := add_le_add (add_le_add hkk hvv) hmk
    _ = _ := hAread.symm

private theorem inverse_apply_of_graph_pairing {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (j : X →L[ℝ] Y) (A : X →L[ℝ] X →L[ℝ] ℝ) (hAc : IsCoercive A)
    (T : Y →L[ℝ] X) (R : Y →L[ℝ] Y) (hR : R = j.comp T)
    (hT : ∀ f y, A (T f) y = ⟪f, j y⟫_ℝ)
    (u : Y) (z : X) (hz : j z = u) {k : ℝ} (hk : 0 < k)
    (hRead : ∀ y, A z y = k * ⟪u, j y⟫_ℝ) :
    R u = k⁻¹ • u := by
  have hScaled (y : X) : A (k⁻¹ • z) y = ⟪u, j y⟫_ℝ := by
    calc
      _ = k⁻¹ * A z y := congrArg (fun b : X →L[ℝ] ℝ => b y) (map_smul A k⁻¹ z)
      _ = k⁻¹ * (k * ⟪u, j y⟫_ℝ) := congrArg (k⁻¹ * ·) (hRead y)
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul]
  have hUnique : T u = k⁻¹ • z :=
    weakGraph_eq_of_same_pairing hAc (fun y => (hT u y).trans (hScaled y).symm)
  calc
    _ = j (T u) := congrArg (fun Q : Y →L[ℝ] Y => Q u) hR
    _ = j (k⁻¹ • z) := congrArg (fun y : X => j y) hUnique
    _ = _ := (map_smul j k⁻¹ z).trans (congrArg (k⁻¹ • ·) hz)

attribute [local irreducible] oscillatorHilbertState in
private theorem zeroTrappedInverse_apply_of_weakMode {w : KatoPlane → ℝ}
    (hrel : PhysicalRelativePairBound N M w)
    {A : Bilin} {T : H →L[ℝ] G} {R : Op}
    (hAc : IsCoercive A) (hR : R = (J).comp T)
    (hA : @trappedGraphPair N M ωx ωy 0 w s A)
    (hT : ∀ f y, A (T f) y = ⟪f, J y⟫_ℝ)
    {E : ℝ} (he : 0 < E + s) {u : H} (hu : u ∈ physicalFormDomain ωx ωy w)
    (hMode : ∀ v ∈ physicalFormDomain ωx ωy w,
      physicalForm ωx ωy 0 w u v = E * ⟪u, v⟫_ℝ) :
    R u = (E + s)⁻¹ • u := by
  obtain ⟨z, hz⟩ := @exists_oscillatorHilbertState_eq N M ωx ωy w hrel u hu
  have hRead (y : G) : A z y = (E + s) * ⟪u, J y⟫_ℝ := by
    have hy := @oscillatorHilbertState_mem_formDomain N M ωx ωy w hrel y
    let a (v : H) := physicalForm ωx ωy 0 w v (J y) + s * ⟪v, J y⟫_ℝ
    have hzRead : A z y = a u := (hA z y).trans (congrArg a hz)
    exact hzRead.trans ((congrArg (· + s * ⟪u, J y⟫_ℝ) (hMode (J y) hy)).trans
      (add_mul E s _).symm)
  exact inverse_apply_of_graph_pairing J A hAc T R hR hT u z hz he hRead

/-- Every signed Hermite occupation has strictly positive shifted energy for
positive oscillator frequencies and positive mass shift. -/
theorem signedHermiteOccupation_energy_add_shift_pos
    (hx : 0 < ωx) (hy : 0 < ωy) (hs : 0 < s) (a : I) :
    0 < labeledOccupationEnergy ωx ωy a + s := by
  apply add_pos_of_nonneg_of_pos _ hs
  unfold labeledOccupationEnergy
  apply Finset.sum_nonneg
  intro i _
  unfold C187.Occupation.orbitalEnergy
  positivity

attribute [local irreducible] oscillatorHilbertState in
/-- Each native signed Hermite occupation satisfies the exact inverse
eigenaction at zero coupling, including the modes whose signed sum vanishes. -/
theorem nativeZeroCouplingInverse_apply_signedHermite {w : KatoPlane → ℝ}
    (hrel : PhysicalRelativePairBound N M w)
    (hx : 0 < ωx) (hy : 0 < ωy) (hs : 0 < s)
    {A : Bilin} {T : H →L[ℝ] G} {R : Op}
    (hR : R = (J).comp T) (hA : @trappedGraphPair N M ωx ωy 0 w s A)
    (hT : ∀ f y, A (T f) y = ⟪f, J y⟫_ℝ) :
    let f := fun j n => normalizedHermiteOrbital (hermiteAxisFrequency ωx ωy j) n
    ∀ (hc : ∀ j n, Continuous (f j n)) (hf : ∀ j n, MemLp (f j n) 2 volume) (a : I),
      R (signedOccupationSum hc hf a) =
        (labeledOccupationEnergy ωx ωy a + s)⁻¹ • signedOccupationSum hc hf a := by
  intro f hc hf a
  let u : H := signedOccupationSum hc hf a
  let e := labeledOccupationEnergy ωx ωy a
  have hMode := signedHermiteOccupationSum_eigenform (N := N) (M := M) hx hy w a hc hf
  have hDom := physicalFormDomain_eq_oscillatorFormDomain hrel ωx ωy
  have hu : u ∈ physicalFormDomain ωx ωy w := hDom.symm ▸ hMode.1
  have hWeak (v : H) (hv : v ∈ physicalFormDomain ωx ωy w) :
      physicalForm ωx ωy 0 w u v = e * ⟪u, v⟫_ℝ :=
    hMode.2 v (hDom ▸ hv)
  exact zeroTrappedInverse_apply_of_weakMode hrel (trappedGraphPair_zero_coercive hs hA)
    hR hA hT (signedHermiteOccupation_energy_add_shift_pos hx hy hs a) hu hWeak

end C187.PassB
