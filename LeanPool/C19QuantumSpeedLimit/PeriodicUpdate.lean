/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanQuantumSpeedLimitDerivation. -/
module

public import LeanPool.C19QuantumSpeedLimit.PeriodicBasis
public import LeanPool.C19Core.Extensions.CoarseGraining.AmplitudeTangent

/-! # Native tangent for arbitrary transverse periodic matter profiles -/

@[expose] public section

namespace C19SpeedLimit

open C19Core.CoarseGraining LeanDirac Complex
noncomputable section

variable {S : Type}

/-- Axial chi vacuum with an arbitrary infinitesimal transverse matter field. -/
def packetLine (u : Fin 2 → S → ℂ) (ε : ℝ) : VectorLayer S :=
  fun x => (![0, (ε : ℂ) * u 0 x, (ε : ℂ) * u 1 x], ![19, 0, 0])

/-- The first variation of the native force on one transverse component. -/
def transverseForce (g : C19Lattice S) (u : S → ℂ) (x : S) : ℂ :=
  -(361 : ℂ) * u x + spectralRulerForce g u x

private def packetDensity (u : Fin 2 → S → ℂ) (x : S) : ℝ :=
  normSq (u 0 x) + normSq (u 1 x)

private theorem stencil_packetLine (g : C19Lattice S) (u : Fin 2 → S → ℂ)
    (ε : ℝ) (x : S) :
    vectorStencil g (channels ∘ packetLine u ε) x =
      (![19 * (ε : ℂ) * spectralRulerForce g (u 0) x,
          19 * (ε : ℂ) * spectralRulerForce g (u 1) x, 0], 0) := by
  apply Prod.ext
  · funext j
    let eval : SiteVector →L[ℝ] ℂ := (ContinuousLinearMap.proj j).comp
      (ContinuousLinearMap.fst ℝ C3 C3)
    change eval (vectorStencil g (channels ∘ packetLine u ε) x) = _
    fin_cases j <;>
      simp only [Fin.zero_eta, Fin.isValue, vectorStencil, Function.comp_apply, channels,
        packetLine, Prod.mk_sub_mk, sub_self, Prod.smul_mk, smul_zero, map_sum,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', map_smul,
        ContinuousLinearMap.proj_apply, Pi.sub_apply, wedge, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, sub_zero, real_smul, ofReal_mul, ofReal_ofNat,
        Nat.succ_eq_add_one, Nat.reduceAdd, spectralRulerForce, Finset.mul_sum, eval,
        Fin.mk_one, Matrix.cons_val, Fin.reduceFinMk, zero_mul, Finset.sum_const_zero]
    all_goals
      apply Finset.sum_congr rfl
      intro d _
      ring
  · funext j
    let eval : SiteVector →L[ℝ] ℂ := (ContinuousLinearMap.proj j).comp
      (ContinuousLinearMap.snd ℝ C3 C3)
    change eval (vectorStencil g (channels ∘ packetLine u ε) x) = _
    fin_cases j <;> simp [vectorStencil, map_sum, eval, packetLine, channels]

private def chiLoad (g : C19Lattice S) (u : Fin 2 → S → ℂ) (x : S) : ℂ :=
  -19 * (packetDensity u x : ℂ) +
    (star (u 0 x) * spectralRulerForce g (u 0) x +
      star (u 1 x) * spectralRulerForce g (u 1) x) / 19

private theorem packetLine_force (g : C19Lattice S) (u : Fin 2 → S → ℂ)
    (ε : ℝ) (x : S) :
    vectorForce g (packetLine u ε) x =
      (![0,
          (ε : ℂ) * transverseForce g (u 0) x - (ε : ℂ)^3 * (packetDensity u x : ℂ) * u 0 x,
          (ε : ℂ) * transverseForce g (u 1) x - (ε : ℂ)^3 * (packetDensity u x : ℂ) * u 1 x],
        ![(ε : ℂ)^2 * chiLoad g u x, 0, 0]) := by
  unfold vectorForce
  rw [stencil_packetLine]
  apply Prod.ext <;> funext j <;> fin_cases j <;>
    simp [localForce, onsiteGradient, density, Fin.sum_univ_three, stateOfLayer,
      transportResponse, packetLine, wedgeAdjoint, c3ScaleReal,
      transverseForce, packetDensity, chiLoad, Complex.normSq_mul,
      Complex.normSq_ofReal, ← sq] <;> ring

/-- The omitted matter component is identically zero under the exact
update of the axial launch. There is no projection after stepping. -/
theorem transverse_native_inactive_zero [Fintype S] (g : C19Lattice S) (h ε : ℝ)
    (old now : Fin 2 → S → ℂ) (x : S) :
    (LeanGauge.advance h (c19Bond g) (stateOfLayer (packetLine old ε))
      (stateOfLayer (packetLine now ε))).psi x 0 = 0 := by
  have hstep := congrFun
    (native_vector_step g h (stateOfLayer (packetLine old ε)) (stateOfLayer (packetLine now ε))) x
  simp only [vectorLayer_stateOfLayer, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, two_nsmul,
    packetLine_force] at hstep
  simpa [vectorLayer, atSite, packetLine] using congrArg (fun v : SiteVector => v.1 0) hstep

/-- Arbitrary matter on both committed layers gives the exact linearized
transverse centered update. Every chi derivative vanishes at this vacuum. -/
theorem transverse_native_step [Fintype S] (g : C19Lattice S) (h : ℝ)
    (old now : Fin 2 → S → ℂ) (x : S) :
    let next := fun ε : ℝ => LeanGauge.advance h (c19Bond g)
      (stateOfLayer (packetLine old ε)) (stateOfLayer (packetLine now ε))
    (∀ j : Fin 2, HasDerivAt (fun ε => (next ε).psi x j.succ)
      (scalarCenteredStep h (old j x) (now j x) (transverseForce g (now j) x)) 0) ∧
    (∀ j : Fin 3, HasDerivAt (fun ε => (next ε).chi x j) 0 0) := by
  dsimp only
  have coord (ε : ℝ) := congrFun
    (native_vector_step g h (stateOfLayer (packetLine old ε)) (stateOfLayer (packetLine now ε))) x
  simp only [vectorLayer_stateOfLayer, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, two_nsmul,
    packetLine_force] at coord
  constructor
  · intro j
    have he (ε : ℝ) :
        (LeanGauge.advance h (c19Bond g) (stateOfLayer (packetLine old ε))
          (stateOfLayer (packetLine now ε))).psi x j.succ =
          (ε : ℂ) * scalarCenteredStep h (old j x) (now j x) (transverseForce g (now j) x) -
            (ε : ℂ)^3 * ((h : ℂ)^2 * (packetDensity now x : ℂ) * now j x) := by
      have hc := congrArg (fun v : SiteVector => v.1 j.succ) (coord ε)
      fin_cases j <;>
        simp only [vectorLayer, atSite, Fin.zero_eta, Fin.isValue, Fin.succ_zero_eq_one,
          packetLine, Prod.mk_add_mk, Matrix.add_cons, Matrix.head_cons, add_zero,
          Matrix.tail_cons, Matrix.empty_add_empty, Prod.mk_sub_mk, Matrix.sub_cons, sub_self,
          Matrix.zero_empty, add_sub_cancel_right, Nat.succ_eq_add_one, Nat.reduceAdd,
          Prod.smul_mk, Matrix.smul_cons, smul_zero, real_smul, ofReal_pow, Matrix.smul_empty,
          zero_add, Matrix.cons_val_one, Matrix.cons_val_zero, scalarCenteredStep, Fin.mk_one,
          Fin.succ_one_eq_two, Matrix.cons_val] at hc ⊢ <;>
        (rw [hc]; ring)
    simp_rw [he]
    have h₁ := (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
      (scalarCenteredStep h (old j x) (now j x) (transverseForce g (now j) x))
    have h₃ := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).pow 3).mul_const
      ((h : ℂ)^2 * (packetDensity now x : ℂ) * now j x)
    simpa using h₁.fun_sub h₃
  · intro j
    have he (ε : ℝ) :
        (LeanGauge.advance h (c19Bond g) (stateOfLayer (packetLine old ε))
          (stateOfLayer (packetLine now ε))).chi x j =
          (![19, 0, 0] : C3) j + (ε : ℂ)^2 * (![ (h : ℂ)^2 * chiLoad g now x, 0, 0] : C3) j := by
      have hc := congrArg (fun v : SiteVector => v.2 j) (coord ε)
      fin_cases j <;>
        simp only [vectorLayer, atSite, Fin.zero_eta, Fin.isValue, packetLine, Prod.mk_add_mk,
          Matrix.add_cons, Matrix.head_cons, add_zero, Matrix.tail_cons, Matrix.empty_add_empty,
          Prod.mk_sub_mk, Matrix.sub_cons, sub_self, Matrix.zero_empty, add_sub_cancel_right,
          Nat.succ_eq_add_one, Nat.reduceAdd, Prod.smul_mk, Matrix.smul_cons, smul_zero,
          real_smul, ofReal_pow, Matrix.smul_empty, zero_add, Matrix.cons_val_zero, Fin.mk_one,
          Matrix.cons_val_one, mul_zero, Fin.reduceFinMk, Matrix.cons_val] at hc ⊢ <;>
        rw [hc]; ring
    simp_rw [he]
    have h₂ := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).pow 2).mul_const
      ((![ (h : ℂ)^2 * chiLoad g now x, 0, 0] : C3) j)
    simpa using h₂.const_add ((![19, 0, 0] : C3) j)

end

end C19SpeedLimit
