/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import LeanPool.BeurlingHelson.FourierCompactSeries
public import Mathlib.Topology.Separation.Connected

/-! # The character group of a compact group -/

@[expose] public section
namespace FourierBank
noncomputable section
open MeasureTheory FourierCompactSeries FourierCompactApproximation
open FourierNearUnitMain FourierDiagonalInduction FourierHitCover
namespace FourierNativeCompact
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]
/-- The continuous additive characters of `G` with values in the unit circle. -/
abbrev Characters (G : Type*) [AddCommGroup G] [TopologicalSpace G] := G →ₜ+ UnitAddCircle
/-- The homomorphism forgetting the continuity of a character. -/
def forget : Characters G →+ (G →+ UnitAddCircle) where
  toFun f := f.toAddMonoidHom
  map_zero' := rfl
  map_add' _ _ := rfl
theorem forget_inj : Function.Injective (forget : Characters G →+ _) := by
  intro f g h
  apply ContinuousAddMonoidHom.ext
  intro x
  exact congrArg (fun a : G →+ UnitAddCircle => a x) h
theorem forget_continuous (f : Characters G) : Continuous (forget f) :=
  f.continuous_toFun
variable [PreconnectedSpace G]
theorem nsmul_eq_zero (n : ℕ) (hn : 0 < n) (f : Characters G) (hf : n • f = 0) : f=0 := by
  have hr : Set.range (fun x : G => f x) ⊆ {u : UnitAddCircle | n • u=0} := by
    rintro _ ⟨x,rfl⟩
    let ev : Characters G →+ UnitAddCircle :=
      {toFun:=fun g=>g x, map_zero':=rfl, map_add':=fun _ _=>rfl}
    have H := congrArg ev hf
    rw [map_nsmul,map_zero] at H
    exact H
  have hfin := (AddCircle.finite_torsion (1:ℝ) hn).subset hr
  have hpc := isPreconnected_range f.continuous_toFun
  have hss : (Set.range (fun x : G => f x)).Subsingleton := by
    by_contra H
    exact hfin.not_infinite (hpc.infinite_of_nontrivial (Set.not_subsingleton_iff.mp H))
  apply ContinuousAddMonoidHom.ext
  intro x
  have H := hss (Set.mem_range_self x) (Set.mem_range_self (0:G))
  simpa using H
theorem torsionFree : Module.IsTorsionFree ℤ (Characters G) := by
  apply Module.IsTorsionFree.of_smul_eq_zero
  intro r f hf
  by_cases hr:r=0
  · exact Or.inl hr
  right
  apply nsmul_eq_zero r.natAbs (Int.natAbs_pos.mpr hr) f
  rcases Int.natAbs_eq r with h|h
  · rw [h] at hf
    simpa using hf
  · rw [h,neg_smul] at hf
    simpa using hf
variable [CompactSpace G]
theorem native_compact_series_phase_transfer
    (f : C(G, ℂ)) (hu : ∀ x, ‖f x‖ = 1)
    (c : Characters G → ℂ) (hs : Summable (fun γ => ‖c γ‖))
    (he : ∀ x, f x = ∑' γ, c γ * (AddCircle.toCircle (γ x) : ℂ)) :
    ∃ (P : C(G,ℝ)) (γ : Characters G),
      (∀ x,f x=phaseExp (P x)*(AddCircle.toCircle (γ x):ℂ)) ∧
      ∀ x y,|P x-P y|≤Real.exp (realLineConstant*(∑'γ,‖c γ‖)^8*
        (Real.log (2*(∑'γ,‖c γ‖)))^2)-2+Real.pi := by
  let : Module.IsTorsionFree ℤ (Characters G) := torsionFree
  exact compact_actual_series_phase_transfer forget forget_inj forget_continuous f hu c hs he
/-- Actual continuous character series, with robust normalized phase. The
Fourier series itself is supplied, not reconstructed from Haar coefficients. -/
theorem native_compact_nearunit_series_phase_transfer
    (f : C(G, ℂ)) (c : Characters G → ℂ) (hs : Summable (fun γ => ‖c γ‖))
    (he : ∀ x, f x = ∑' γ, c γ * (AddCircle.toCircle (γ x) : ℂ))
    (M : ℝ) (hM : 1 ≤ M) (hMass : (∑' γ, ‖c γ‖) ≤ M)
    (hne : ∀ x, |‖f x‖ - 1| ≤ tolerance M / 2) :
    ∃ (P : C(G,ℝ)) (γ : Characters G),
      (∀ x,f x/(‖f x‖:ℂ)=phaseExp (P x)*(AddCircle.toCircle (γ x):ℂ)) ∧
      ∀ x y,|P x-P y|≤Real.exp (realLineConstant*M^8*(Real.log (2*M))^2)-2+Real.pi := by
  let : Module.IsTorsionFree ℤ (Characters G) := torsionFree
  have htol := tolerance_small M hM
  have hn (x:G) : (‖f x‖:ℂ) ≠ 0 := by
    have H := (abs_le.mp (hne x)).1
    have hpos : 0<‖f x‖ := by linarith
    exact_mod_cast hpos.ne'
  let g : C(G,ℂ) :=
    ⟨fun x=>f x/(‖f x‖:ℂ), f.continuous.div (Complex.continuous_ofReal.comp f.continuous.norm) hn⟩
  have hgu (x:G) : ‖g x‖=1 := by
    change ‖f x/(‖f x‖:ℂ)‖=1
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact div_self (by exact_mod_cast hn x)
  have hgf (x:G) : ‖g x-f x‖≤tolerance M/2 := by
    have hEq : f x=(‖f x‖:ℂ)*g x := by
      change _= _*(f x/(‖f x‖:ℂ))
      field_simp [hn x]
    calc
      ‖g x-f x‖=‖(1-(‖f x‖:ℂ))*g x‖:=by rw [sub_mul,one_mul,←hEq]
      _=|1-‖f x‖| := by rw [norm_mul,hgu,mul_one,←Complex.ofReal_one,←Complex.ofReal_sub,
          Complex.norm_real,Real.norm_eq_abs]
      _≤tolerance M/2 := by rw [abs_sub_comm]; exact hne x
  have he' : ∀ x,f x=∑' γ,c γ*charMap forget forget_continuous γ x := he
  obtain ⟨S,hS,hclose⟩:=compact_series_uniform_truncation forget forget_continuous f c hs he'
    (tolerance M/2) (by linarith [tolerance_pos M])
  apply compact_finite_polynomial_phase_transfer forget forget_inj forget_continuous g hgu S c M hM
      (hS.trans hMass)
  intro x
  calc
    ‖g x-∑ γ∈S,c γ*charMap forget forget_continuous γ x‖
      ≤ ‖g x-f x‖+‖f x-∑ γ∈S,c γ*charMap forget forget_continuous γ x‖ := by
        rw [show g x-(∑ γ∈S,c γ*charMap forget forget_continuous γ x) =
          (g x-f x)+(f x-∑ γ∈S,c γ*charMap forget forget_continuous γ x) by ring]
        exact norm_add_le _ _
    _≤tolerance M := by linarith [hgf x,hclose x]

end FourierNativeCompact

end
end FourierBank
