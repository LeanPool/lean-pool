/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.QuasiperiodicJet
public import LeanPool.TwoHarmonicPrice.PositiveCellBVP

/-! # The global bounded C² extension of the actual positive-density cell -/
@[expose] public section

noncomputable section

open Set Function

namespace C201.AppendixB.Quasiperiodic

/-- Computes the momentum derivative from drag, the response term and phase forcing. -/
def momentumRhs (m b eps : ℝ) (n : ℤ) (rho : ℝ → ℝ) (f p : ℝ → ℂ) (t : ℝ) : ℂ :=
  (-b / m : ℝ) • p t + (rho t + eps * (n : ℝ) ^ 2) • f t - rho t • CellEnergy.phase n t

/-- A global phase-twisted cell solution with uniform bounds through the second derivative. -/
structure GlobalProfile (m b L eps : ℝ) (n : ℤ) (rho : ℝ → ℝ) where
  /-- The twice continuously differentiable complex response on the real line. -/
  f : ℝ → ℂ
  /-- The complex momentum on the real line, coupled to the response by mass. -/
  p : ℝ → ℂ
  f_twist : Twists L (CellEnergy.phase n L) f
  p_twist : Twists L (CellEnergy.phase n L) p
  f_deriv : ∀ t, HasDerivAt f ((1 / m : ℝ) • p t) t
  p_deriv : ∀ t, HasDerivAt p (momentumRhs m b eps n rho f p t) t
  f_smooth : ContDiff ℝ 2 f
  bounds :
    ∃ F D C : ℝ,
      0 ≤ F ∧
        0 ≤ D ∧
          0 ≤ C ∧
            (∀ t, ‖f t‖ ≤ F) ∧
              (∀ t, ‖(1 / m : ℝ) • p t‖ ≤ D) ∧
                (∀ t, ‖(1 / m : ℝ) • momentumRhs m b eps n rho f p t‖ ≤ C)

private theorem phase_twists (n : ℤ) (L : ℝ) :
    Twists L (CellEnergy.phase n L) (CellEnergy.phase n) := by
  intro x j
  unfold CellEnergy.phase
  rw [← Complex.exp_intCast_mul, ← Complex.exp_add]
  congr 1
  simp only [zsmul_eq_mul]
  push_cast
  ring

private theorem smul_twists {L : ℝ} {k : ℂ} {U : ℝ → ℂ} (c : ℝ) (hU : Twists L k U) :
    Twists L k (fun t ↦ c • U t) := by
  intro t j
  simp only [hU t j, Complex.real_smul]
  ring

theorem extend_cell_solution {m b L eps : ℝ} (n : ℤ) (rho : ℝ → ℝ) (hL : 0 < L)
    (hc : Continuous rho) (hper : Periodic rho L) {f p : ℝ → ℂ}
    (hs :
      CellEnergy.Solves m b (fun t ↦ rho t + eps * (n : ℝ) ^ 2)
        (fun t ↦ rho t • CellEnergy.phase n t) L f p)
    (hf : f L = CellEnergy.phase n L * f 0) (hp : p L = CellEnergy.phase n L * p 0) :
    ∃ G : GlobalProfile m b L eps n rho, EqOn G.f f (Icc 0 L) ∧ EqOn G.p p (Icc 0 L) := by
  let k := CellEnergy.phase n L
  have hk : k ≠ 0 := Complex.exp_ne_zero _
  have hkn : ‖k‖ = 1 := by
    have h := CellEnergy.phase_normSq n L
    rw [← Complex.sq_norm] at h
    change ‖k‖ ^ 2 = 1 at h
    nlinarith [norm_nonneg k]
  let F := extend hL k f
  let P := extend hL k p
  let D := fun t ↦ (1 / m : ℝ) • P t
  let H := momentumRhs m b eps n rho F P
  have hF : Twists L k F := extend_twists hL hk f
  have hP : Twists L k P := extend_twists hL hk p
  have hD : Twists L k D := smul_twists _ hP
  have hH : Twists L k H := by
    intro t j
    dsimp only [H, momentumRhs]
    rw [hP t j, hF t j, (hper.zsmul j) t, phase_twists n L t j]
    simp only [Complex.real_smul]
    dsimp [k]
    ring
  have eqF : EqOn F f (Icc 0 L) := extend_eq_on_cell hL hk hf
  have eqP : EqOn P p (Icc 0 L) := extend_eq_on_cell hL hk hp
  have dF : ∀ t, HasDerivAt F (D t) t := by
    apply global_derivative hL hF hD
    intro t ht
    change HasDerivWithinAt F ((1 / m : ℝ) • P t) _ t
    rw [eqP ht]
    exact (hs.1 t ht).congr_of_mem (fun _ hs ↦ eqF hs) ht
  have dP : ∀ t, HasDerivAt P (H t) t := by
    apply global_derivative hL hP hH
    intro t ht
    dsimp only [H, momentumRhs]
    rw [eqF ht, eqP ht]
    exact (hs.2 t ht).congr_of_mem (fun _ hs ↦ eqP hs) ht
  have Fc : Continuous F := continuous_iff_continuousAt.mpr fun t ↦ (dF t).continuousAt
  have Pc : Continuous P := continuous_iff_continuousAt.mpr fun t ↦ (dP t).continuousAt
  have Hc : Continuous H := by
    have ph : Continuous (CellEnergy.phase n) := by unfold CellEnergy.phase; fun_prop
    change
      Continuous
        (fun t ↦
          (-b / m : ℝ) • P t + (rho t + eps * (n : ℝ) ^ 2) • F t -
            rho t • CellEnergy.phase n t)
    fun_prop
  have P1 : ContDiff ℝ 1 P := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun t ↦ (dP t).differentiableAt, ?_⟩
    rwa [show deriv P = H from funext fun t ↦ (dP t).deriv]
  have F2 : ContDiff ℝ 2 F := by
    change ContDiff ℝ (1 + 1) F
    apply contDiff_succ_iff_deriv.mpr
    refine ⟨fun t ↦ (dF t).differentiableAt, by simp, ?_⟩
    rw [show deriv F = D from funext fun t ↦ (dF t).deriv]
    exact P1.const_smul _
  obtain ⟨a, ha, ba⟩ := exists_global_bound hL hkn hF Fc.continuousOn
  have Dc : Continuous D := by dsimp only [D]; fun_prop
  obtain ⟨d, hd, bd⟩ := exists_global_bound hL hkn hD Dc.continuousOn
  obtain ⟨e, he, be⟩ :=
    exists_global_bound hL hkn (smul_twists (1 / m : ℝ) hH)
      (show Continuous (fun t ↦ (1 / m : ℝ) • H t) by fun_prop).continuousOn
  exact ⟨⟨F, P, hF, hP, dF, dP, F2, a, d, e, ha, hd, he, ba, bd, be⟩, eqF, eqP⟩

/-- Existence of the global profile requires only the physical data. -/
theorem exists_global_profile {m b L eps : ℝ} (n : ℤ) (rho : ℝ → ℝ) (hm : 0 < m) (hL : 0 < L)
    (heps : 0 ≤ eps) (hc : Continuous rho) (hper : Periodic rho L)
    (hpos : ∀ t ∈ Icc 0 L, 0 < rho t) : Nonempty (GlobalProfile m b L eps n rho) := by
  obtain ⟨f, p, hs, hf, hp, _⟩ :=
    TwistedCell.exists_unique_physical_twisted_cell (b := b) n rho hm hL heps hc.continuousOn
      hpos
  obtain ⟨G, _, _⟩ := extend_cell_solution n rho hL hc hper hs hf hp
  exact ⟨G⟩

theorem density_bounds {L : ℝ} (hL : 0 < L) {rho : ℝ → ℝ} (hc : Continuous rho)
    (hper : Periodic rho L) (hpos : ∀ t ∈ Icc 0 L, 0 < rho t) :
    ∃ lo hi : ℝ, 0 < lo ∧ (∀ t, lo ≤ rho t) ∧ (∀ t, rho t ≤ hi) := by
  obtain ⟨a, ha, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hL.le) hc.continuousOn
  obtain ⟨b, hb, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hL.le) hc.continuousOn
  have hread (t : ℝ) : rho (toIcoMod hL 0 t) = rho t := hper.sub_zsmul_eq _
  refine ⟨rho a, rho b, hpos a ha, fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [← hread t]
    exact hmin (Ico_subset_Icc_self (toIcoMod_mem_Ico' hL t))
  · rw [← hread t]
    exact hmax (Ico_subset_Icc_self (toIcoMod_mem_Ico' hL t))

end C201.AppendixB.Quasiperiodic
