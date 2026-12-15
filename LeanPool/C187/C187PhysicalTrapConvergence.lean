/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187TrapStateTransport
public import LeanPool.C187.C187MonotoneTrapRecovery
public import LeanPool.C187.C187OrderedTrapForms
public import LeanPool.C187.C187ShiftedWeakResolvent

/-! Ordered trap cutoffs converge to the exact trapped graph solution. -/

@[expose] public section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace C187.PassB

variable {N M : ℕ} {ωx ωy : ℝ}
local notation "X" => Configuration N M
local notation "G" => oscillatorHilbertGraph N M ωx ωy
local notation "G₀" => oscillatorHilbertGraph N M 0 0
local notation "E" => oscillatorHilbertEraseTrap N M ωx ωy
local notation "J" => oscillatorHilbertState N M ωx ωy
local notation "J₀" => oscillatorHilbertState N M 0 0
local notation "State" => ConfigurationL2 N M

/-- The pair term and mass term are identical for every clipped trap. -/
def clippedTrapGraphPair (ωx ωy g : ℝ) (w : KatoPlane → ℝ) (s : ℝ) (n : ℕ)
    (B : G₀ →L[ℝ] G₀ →L[ℝ] ℝ) : Prop :=
  ∀ x y, B x y = physicalForm 0 0 g w (J₀ x) (J₀ y) +
    (∫ a : X, min (oscillatorWeight ωx ωy a) n * J₀ x a * J₀ y a) + s * ⟪J₀ x, J₀ y⟫_ℝ

/-- Exact pairing for the full trapped weak graph. -/
def trappedGraphPair (g : ℝ) (w : KatoPlane → ℝ) (s : ℝ) (A : G →L[ℝ] G →L[ℝ] ℝ) :
    Prop :=
  ∀ x y, A x y = physicalForm ωx ωy g w (J x) (J y) + s * ⟪J x, J y⟫_ℝ

private theorem physicalForm_add_exact_trap (g : ℝ) (w : KatoPlane → ℝ) (f k : State) :
    physicalForm ωx ωy g w f k =
      physicalForm 0 0 g w f k + ∫ a : X, oscillatorWeight ωx ωy a * f a * k a := by
  rw [physicalForm_zero_trap_pairing]
  unfold physicalForm weightedSchrodingerForm
  ring

private def linearBilin {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : H →L[ℝ] H →L[ℝ] ℝ) : LinearMap.BilinForm ℝ H :=
  LinearMap.mk₂ ℝ (fun x y => A x y)
    (fun x y z => by rw [map_add]; rfl)
    (fun c x y => by rw [map_smul]; rfl)
    (fun x y z => map_add (A x) y z)
    (fun c x y => map_smul (A x) c y)

private theorem tendsto_of_eq_map_limit {u v : ℕ → ℝ} {a b : ℝ}
    (hMap : ∀ n, u n = v n) (hLimit : a = b) (h : Tendsto u atTop (𝓝 a)) :
    Tendsto v atTop (𝓝 b) :=
  hLimit ▸ h.congr hMap

attribute [local irreducible] physicalForm oscillatorHilbertEraseTrap oscillatorHilbertState in
theorem tendsto_exact_clippedTrap_solutions {w : KatoPlane → ℝ} {s g : ℝ}
    {B : ℕ → G₀ →L[ℝ] G₀ →L[ℝ] ℝ} {A : G →L[ℝ] G →L[ℝ] ℝ}
    (hB : ∀ n, clippedTrapGraphPair ωx ωy g w s n (B n))
    (hA : trappedGraphPair g w s A) (hAc : IsCoercive A)
    (hSym : ∀ n x y, B n x y = B n y x) (hSymA : ∀ x y, A x y = A y x)
    {c : ℝ} (hc : 0 < c) (hLower : ∀ n x, c * ‖x‖ ^ 2 ≤ B n x x)
    (hMono : ∀ x, Monotone (fun n => B n x x))
    (f : State) (u : ℕ → G₀) (hU : ∀ n y, B n (u n) y = ⟪f, J₀ y⟫_ℝ)
    (v : G) (hV : ∀ y, A v y = ⟪f, J y⟫_ℝ) :
    Tendsto u atTop (𝓝 (E v)) := by
  let F : G₀ →L[ℝ] ℝ := (innerSL ℝ f).comp J₀
  have hTrap (n : ℕ) (x : G₀) : B n x x - B 0 x x =
      ∫ a : X, min (oscillatorWeight ωx ωy a) n * (J₀ x a) ^ 2 := by
    have h₀ (a : X) : min (oscillatorWeight ωx ωy a) (0 : ℝ) = 0 :=
      min_eq_right (oscillatorWeight_nonneg ωx ωy a)
    let P : ℝ := physicalForm 0 0 g w (J₀ x) (J₀ x)
    let L : ℝ := s * ⟪J₀ x, J₀ x⟫_ℝ
    let I (n : ℕ) : ℝ := ∫ a : X, min (oscillatorWeight ωx ωy a) n * J₀ x a * J₀ x a
    have hI : I 0 = 0 := by
      simp only [I, Nat.cast_zero, h₀, zero_mul, integral_zero]
    calc
      _ = (P + I n + L) - (P + I 0 + L) := congrArg₂ (· - ·) (hB n x x) (hB 0 x x)
      _ = I n := by rw [hI]; ring
      _ = _ := by simp only [I, pow_two, ← mul_assoc]
  have hDiag (y : G) : Tendsto (fun n => B n (E y) (E y)) atTop (𝓝 (A y y)) := by
    have he := oscillatorHilbertEraseTrap_state y
    have hLimit := (tendsto_const_nhds (x := physicalForm 0 0 g w (J y) (J y))).add
      (tendsto_paired_oscillatorTrap_cutoffs y y)
    have hLimit' := hLimit.add (tendsto_const_nhds (x := s * ⟪J y, J y⟫_ℝ))
    let Q (n : ℕ) (z : State) : ℝ := physicalForm 0 0 g w z z +
      (∫ a : X, min (oscillatorWeight ωx ωy a) n * z a * z a) + s * ⟪z, z⟫_ℝ
    have hRead (n : ℕ) : B n (E y) (E y) = Q n (J y) :=
      (hB n (E y) (E y)).trans (congrArg (Q n) he)
    have hTarget : A y y = (physicalForm 0 0 g w (J y) (J y) +
        (∫ a : X, oscillatorWeight ωx ωy a * J y a * J y a)) + s * ⟪J y, J y⟫_ℝ :=
      (hA y y).trans (congrArg (· + s * ⟪J y, J y⟫_ℝ) (physicalForm_add_exact_trap g w (J y) (J y)))
    exact tendsto_of_eq_map_limit (u := fun n => Q n (J y)) (a := _)
      (fun n => (hRead n).symm) hTarget.symm hLimit'
  have hInjective {x y : G} (h : ∀ z, A x z = A y z) : x = y :=
    weakGraph_eq_of_same_pairing hAc h
  have hV' (y : G) : A v y = F (E y) :=
    (hV y).trans (congrArg (fun z : State => ⟪f, z⟫_ℝ) (oscillatorHilbertEraseTrap_state y).symm)
  exact tendsto_weakGraphSolutions_of_trapRecovery (ωx := ωx) (ωy := ωy) B (linearBilin A)
    hSym hSymA hc hLower hMono hTrap hDiag hInjective F u hU v hV'

end C187.PassB
