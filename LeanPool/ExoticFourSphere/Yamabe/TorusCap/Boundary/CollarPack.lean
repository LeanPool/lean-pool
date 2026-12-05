/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Hexagonal.Frame
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.TorusCharts
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.ConfigurationFiber
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.FourierFiber

/-!
# Boundary: Collar Pack
-/

namespace ExoticFourSphere

public section

noncomputable section
namespace Yamabe.TorusCap.Boundary.Collar
open Yamabe.Manifolds Yamabe.Monopole

local notation "Cyl" => ℝ × Tor3

private def decodeA (a : GaugeAlgebra) (b : Fin 3 → GaugeAlgebra) :
    TangentFiber Cyl →L[ℝ] GaugeAlgebra :=
  LinearMap.toContinuousLinearMap {
    toFun y := y.1 • a + ∑ i : Fin 3, (Hexagonal.hex y.2 i) • b i
    map_add' := by
      rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
      change (x₁ + y₁) • a + ∑ i, Hexagonal.hex (x₂ + y₂) i • b i = _
      simp only [map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      abel
    map_smul' := by
      rintro c ⟨x₁, x₂⟩
      change (c * x₁) • a + ∑ i, Hexagonal.hex (c • x₂) i • b i = _
      simp [mul_smul, smul_add, Finset.smul_sum]
  }

private theorem decodeA_apply (a : GaugeAlgebra) (b : Fin 3 → GaugeAlgebra) (y : TangentFiber Cyl) :
    decodeA a b y = y.1 • a + ∑ i : Fin 3, (Hexagonal.hex y.2 i) • b i := rfl

private theorem sum_e (z : Fin 3 → ℝ) :
    ∑ i, (Hexagonal.hex z i) • Hexagonal.e i = z := by
  apply Hexagonal.hex.injective
  simp only [map_sum, map_smul, Hexagonal.hex_e]
  ext
  simp [Finset.sum_apply, Pi.single_apply]

private theorem decodeA_encodeA (A : TangentFiber Cyl →L[ℝ] GaugeAlgebra) :
    decodeA (A (1,0)) (fun i => A (0,Hexagonal.e i)) = A := by
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [decodeA_apply, ← map_smul, ← map_sum, ← map_add]
  congr 1
  change x.1 • (1, 0) + ∑ i, Hexagonal.hex x.2 i • (0, Hexagonal.e i) =
    ((x.1, x.2) : ℝ × (Fin 3 → ℝ))
  apply Prod.ext
  · rw [Prod.fst_add, Prod.fst_sum]
    change x.1 * 1 + ∑ i, Hexagonal.hex x.2 i * 0 = x.1
    simp
  · rw [Prod.snd_add, Prod.snd_sum]
    change x.1 • (0 : Fin 3 → ℝ) + ∑ i, Hexagonal.hex x.2 i • Hexagonal.e i = x.2
    simp [sum_e]

/-- Read components in physical frame: normal, then tangential gauge plus matter. -/
def pack : ConfigurationFiber Cyl ≃L[ℝ] BoundaryFiber :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun z := BoundaryFiber.mk (z.1 (1,0)) (TangentialFiber.mk (fun i => z.1 (0,
      Hexagonal.e i)) z.2)
    invFun w := (decodeA w.normal w.tan.connection, w.tan.spinor)
    map_add' := by intro x y; refine BoundaryFiber.ext ?_ (TangentialFiber.ext ?_ ?_) <;> simp
    map_smul' := by intro c x; refine BoundaryFiber.ext ?_ (TangentialFiber.ext ?_ ?_) <;> simp
    left_inv := by intro z; simp [decodeA_encodeA]
    right_inv := by
      intro w
      refine BoundaryFiber.ext ?_ (TangentialFiber.ext ?_ ?_) <;> simp [decodeA_apply,
        Hexagonal.hex_e, Pi.single_apply]
  }

theorem pack_apply (z : ConfigurationFiber Cyl) :
    pack z = (BoundaryFiber.mk (z.1 (1,0)) (TangentialFiber.mk (fun i => z.1 (0,
      Hexagonal.e i)) z.2)) := by rfl

@[simp] theorem pack_normal (z : ConfigurationFiber Cyl) : (pack z).normal = z.1 (1,0)
  := by simp [pack_apply]

@[simp] theorem pack_a (z : ConfigurationFiber Cyl) (i : Fin 3) :
    (pack z).tan.connection i = z.1 (0, Hexagonal.e i) := by simp [pack_apply]

@[simp] theorem pack_v (z : ConfigurationFiber Cyl) : (pack z).tan.spinor = z.2
  := by simp [pack_apply]

theorem pack_symm_fst (w : BoundaryFiber) (y : TangentFiber Cyl) :
    (pack.symm w).1 y = y.1 • w.normal + ∑ i : Fin 3, (Hexagonal.hex y.2 i) • w.tan.connection i
      := by rfl

@[simp] theorem pack_symm_snd (w : BoundaryFiber) : (pack.symm w).2 = w.tan.spinor := by rfl

@[simp] theorem pack_symm_normal (w : BoundaryFiber) : (pack.symm w).1 (1,0) = w.normal := by
  rw [← pack_normal, pack.apply_symm_apply]

@[simp] theorem pack_symm_a (w : BoundaryFiber) (i : Fin 3) :
    (pack.symm w).1 (0, Hexagonal.e i) = w.tan.connection i := by
  rw [← pack_a, pack.apply_symm_apply]

/-- Read output as tangential field. -/
def packOut : EquationFiber ≃L[ℝ] TangentialFiber :=
  (ContinuousLinearEquiv.prodCongr (DualityComponents.equiv (E :=
    GaugeAlgebra)) (.refl ℝ Spinor)).trans TangentialFiber.mkCLM

@[simp] theorem packOut_a (y : EquationFiber) (i : Fin 3) : (packOut y).connection i = y.1 i
  := by simp [packOut]
@[simp] theorem packOut_v (y : EquationFiber) : (packOut y).spinor = y.2 := by simp [packOut]

@[simp] theorem packOut_symm_a (w : TangentialFiber) (i : Fin 3) :
    (packOut.symm w).1 i = w.connection i := by rw [← packOut_a, packOut.apply_symm_apply]

@[simp] theorem packOut_symm_v (w : TangentialFiber) : (packOut.symm w).2 = w.spinor := by
  rw [← packOut_v, packOut.apply_symm_apply]

end Yamabe.TorusCap.Boundary.Collar

end

end

end ExoticFourSphere
