/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187AffineInverseLaw
public import LeanPool.C187.C187CompactHilbertState
public import LeanPool.C187.C187UniformPhysicalShift
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import all LeanPool.C187.C187CompactWeakResolvent
import Mathlib.Tactic.Ring

/-! Operator-norm expansion of the physical Kato form resolvent at zero coupling. -/

@[expose] public section

open MeasureTheory InnerProductSpace
open scoped InnerProductSpace

namespace C187.PassB

private theorem affine_of_inner {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (L B E : X →L[ℝ] X) (g : ℝ)
    (h : ∀ z y : X, ⟪L z, y⟫_ℝ =
      ⟪B z, y⟫_ℝ + g * (⟪E z, y⟫_ℝ - ⟪B z, y⟫_ℝ)) :
    L = B + g • (E - B) := by
  apply ContinuousLinearMap.ext
  intro z
  apply ext_inner_right (𝕜 := ℝ)
  intro y
  change ⟪L z, y⟫_ℝ = ⟪B z + g • (E z - B z), y⟫_ℝ
  rw [inner_add_left, real_inner_smul_left, inner_sub_left]
  exact h z y

private theorem inverse_norm_le_four {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] (e : X ≃L[ℝ] X)
    (h : ∀ z : X, (1 / 4 : ℝ) * ‖z‖ ^ 2 ≤ ⟪e z, z⟫_ℝ) :
    ‖e.symm.toContinuousLinearMap‖ ≤ 4 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  let z := e.symm f
  change ‖z‖ ≤ 4 * ‖f‖
  have he : e z = f := e.apply_symm_apply f
  have hzBound := h z
  rw [he] at hzBound
  have hh := hzBound.trans (real_inner_le_norm f z)
  by_cases hz : ‖z‖ = 0
  · rw [hz]
    positivity
  have hz' : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz)
  have hp : ((1 / 4 : ℝ) * ‖z‖) * ‖z‖ ≤ ‖f‖ * ‖z‖ := by
    simpa only [pow_two, mul_assoc] using hh
  have hb := (mul_le_mul_iff_left₀ hz').mp hp
  linarith

private theorem graph_inverse_taylor {X H : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : X →L[ℝ] H) (form : ℝ → X → X → ℝ) {G : ℝ} (hG : 1 ≤ G)
    (hforms : ∀ g, |g| ≤ G → ∃ A : X →L[ℝ] X →L[ℝ] ℝ,
      IsCoercive A ∧ ∀ x y, A x y = form g x y)
    (hdiag : ∀ g, |g| ≤ G → ∀ x, (1 / 4 : ℝ) * ‖x‖ ^ 2 ≤ form g x x)
    (haff : ∀ g x y, form g x y = form 0 x y + g * (form 1 x y - form 0 x y)) :
    ∃ (S : ℝ → H →L[ℝ] X) (D : H →L[ℝ] H) (C : ℝ), 0 ≤ C ∧
      ∀ g, |g| ≤ G →
        (∀ f : H, (∀ y, form g (S g f) y = ⟪f, J y⟫_ℝ) ∧
          ∀ x, (∀ y, form g x y = ⟪f, J y⟫_ℝ) → x = S g f) ∧
        (∀ f : H, 0 ≤ ⟪J (S g f), f⟫_ℝ) ∧
        ‖J.comp (S g) - J.comp (S 0) - g • D‖ ≤ C * g ^ 2 := by
  let A (g : ℝ) (hg : |g| ≤ G) : X →L[ℝ] X →L[ℝ] ℝ := Classical.choose (hforms g hg)
  have hA (g : ℝ) (hg : |g| ≤ G) : IsCoercive (A g hg) :=
    (Classical.choose_spec (hforms g hg)).1
  let e (g : ℝ) (hg : |g| ≤ G) : X ≃L[ℝ] X :=
    (hA g hg).continuousLinearEquivOfBilin
  have hE (g : ℝ) (hg : |g| ≤ G) (x y : X) : ⟪e g hg x, y⟫_ℝ = form g x y :=
    ((hA g hg).continuousLinearEquivOfBilin_apply x y).trans
      ((Classical.choose_spec (hforms g hg)).2 x y)
  have hzero : |(0 : ℝ)| ≤ G := by rw [abs_zero]; linarith
  have hone : |(1 : ℝ)| ≤ G := by simpa only [abs_one] using hG
  let B := (e 0 hzero).toContinuousLinearMap
  let W := (e 1 hone).toContinuousLinearMap - B
  have hAff (g : ℝ) (hg : |g| ≤ G) :
      (e g hg).toContinuousLinearMap = B + g • W := by
    refine affine_of_inner (e g hg).toContinuousLinearMap B (e 1 hone).toContinuousLinearMap
      g (fun x y ↦ ?_)
    change ⟪e g hg x, y⟫_ℝ = ⟪e 0 hzero x, y⟫_ℝ +
      g * (⟪e 1 hone x, y⟫_ℝ - ⟪e 0 hzero x, y⟫_ℝ)
    rw [hE g hg, hE 1 hone, hE 0 hzero]
    exact haff g x y
  have hInv (g : ℝ) (hg : |g| ≤ G) : ‖(e g hg).symm.toContinuousLinearMap‖ ≤ 4 :=
    inverse_norm_le_four (e g hg) fun x ↦ (hdiag g hg x).trans_eq (hE g hg x x).symm
  let S (g : ℝ) : H →L[ℝ] X :=
    if hg : |g| ≤ G then (e g hg).symm.toContinuousLinearMap.comp J.adjoint else 0
  have hS (g : ℝ) (hg : |g| ≤ G) (f : H) : S g f = (e g hg).symm (J.adjoint f) := by
    simp only [S, dite_eq_left hg, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  have hEq (g : ℝ) (hg : |g| ≤ G) (f : H) (y : X) : form g (S g f) y = ⟪f, J y⟫_ℝ := by
    rw [← hE g hg, hS g hg, (e g hg).apply_symm_apply, J.adjoint_inner_left]
  let P := (e 0 hzero).symm.toContinuousLinearMap
  let D := -J.comp ((P * W * P).comp J.adjoint)
  let C := ‖J‖ * ‖J.adjoint‖ * (64 * ‖W‖ ^ 2)
  refine ⟨S, D, C, by dsimp [C]; positivity, fun g hg ↦ ⟨fun f ↦ ⟨hEq g hg f, ?_⟩, ?_, ?_⟩⟩
  · intro x hx
    have heq : e g hg x = J.adjoint f := by
      apply ext_inner_right (𝕜 := ℝ)
      intro y
      rw [hE g hg, J.adjoint_inner_left]
      exact hx y
    rw [hS g hg, ← heq, (e g hg).symm_apply_apply]
  · intro f
    have hDiag := hdiag g hg (S g f)
    have hNonneg : 0 ≤ form g (S g f) (S g f) :=
      (mul_nonneg (by norm_num) (sq_nonneg _)).trans hDiag
    rw [hEq g hg f (S g f)] at hNonneg
    exact (real_inner_comm (J (S g f)) f) ▸ hNonneg
  · simp only [S, dite_eq_left hg, dite_eq_left hzero]
    change ‖J.comp ((e g hg).symm.toContinuousLinearMap.comp J.adjoint) -
      J.comp (P.comp J.adjoint) - g • (-J.comp ((P * W * P).comp J.adjoint))‖ ≤ C * g ^ 2
    rw [smul_neg, sub_neg_eq_add]
    have h := compressed_affineInverse_firstOrder_norm_le J J.adjoint B W
      (e 0 hzero) (e g hg) g rfl (hAff g hg) (hInv 0 hzero) (hInv g hg)
    dsimp only at h
    refine h.trans_eq ?_
    dsimp [C]
    ring

private theorem assemble_weak_resolvent_taylor {X H : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : X →L[ℝ] H) (hJ : IsCompactOperator J) (G : ℝ)
    (coercive : ℝ → ℝ → X → Prop) (form : ℝ → ℝ → X → X → ℝ)
    (weak : ℝ → ℝ → (H →L[ℝ] H) → Prop)
    (hShift : ∃ s > (0 : ℝ), ∀ g, |g| ≤ max G 1 → ∀ z, coercive s g z)
    (hTaylor : ∀ s, (∀ g, |g| ≤ max G 1 → ∀ z, coercive s g z) →
      ∃ (S : ℝ → H →L[ℝ] X) (D : H →L[ℝ] H) (C : ℝ), 0 ≤ C ∧
        ∀ g, |g| ≤ max G 1 →
          (∀ f : H, (∀ y : X, form s g (S g f) y = ⟪f, J y⟫_ℝ) ∧
            ∀ x : X, (∀ y : X, form s g x y = ⟪f, J y⟫_ℝ) → x = S g f) ∧
          (∀ f : H, 0 ≤ ⟪J (S g f), f⟫_ℝ) ∧
          ‖J.comp (S g) - J.comp (S 0) - g • D‖ ≤ C * g ^ 2)
    (hPhysical : ∀ s g (S : H →L[ℝ] X),
      (∀ f : H, (∀ y : X, form s g (S f) y = ⟪f, J y⟫_ℝ) ∧
        ∀ x : X, (∀ y : X, form s g x y = ⟪f, J y⟫_ℝ) → x = S f) →
      IsSelfAdjoint (J.comp S) ∧ weak s g (J.comp S)) :
    ∃ s > (0 : ℝ), ∃ (R : ℝ → H →L[ℝ] H) (D : H →L[ℝ] H), ∃ C ≥ (0 : ℝ),
      (∀ g, |g| ≤ G → ∀ z, coercive s g z) ∧
      ∀ g, |g| ≤ G → IsCompactOperator (R g) ∧ IsSelfAdjoint (R g) ∧
        (∀ f : H, 0 ≤ ⟪R g f, f⟫_ℝ) ∧ weak s g (R g) ∧
        ‖R g - R 0 - g • D‖ ≤ C * g ^ 2 := by
  obtain ⟨s, hs, hCoercive⟩ := hShift
  obtain ⟨S, D, C, hC, hS⟩ := hTaylor s hCoercive
  refine ⟨s, hs, fun g => J.comp (S g), D, C, hC,
    fun g hg => hCoercive g (hg.trans (le_max_left G 1)), fun g hg => ?_⟩
  obtain ⟨hForms, hPos, hRem⟩ := hS g (hg.trans (le_max_left G 1))
  obtain ⟨hSelf, hWeak⟩ := hPhysical s g (S g) hForms
  exact ⟨hJ.comp_clm (S g), hSelf, hPos, hWeak, hRem⟩

section

variable {N M : ℕ} {ωx ωy : ℝ}

local notation "H" => ConfigurationL2 N M
local notation "X" => oscillatorHilbertGraph N M ωx ωy
local notation "J" => oscillatorHilbertState N M ωx ωy

private theorem physical_shiftedForm_affine (w : KatoPlane → ℝ) (s g : ℝ) (u v : H) :
    physicalForm ωx ωy g w u v + s * ⟪u, v⟫_ℝ =
      (physicalForm ωx ωy 0 w u v + s * ⟪u, v⟫_ℝ) +
        g * ((physicalForm ωx ωy 1 w u v + s * ⟪u, v⟫_ℝ) -
          (physicalForm ωx ωy 0 w u v + s * ⟪u, v⟫_ℝ)) := by
  unfold physicalForm weightedSchrodingerForm
  ring

attribute [local irreducible] physicalForm oscillatorHilbertState in
private theorem physical_shifted_graph_diag (w : KatoPlane → ℝ) (g s : ℝ) (x : X) :
    physicalForm ωx ωy g w (J x) (J x) + s * ⟪J x, J x⟫_ℝ =
      shiftedPhysicalEnergy ωx ωy g w s (J x) :=
  congrArg (fun r : ℝ ↦ physicalForm ωx ωy g w (J x) (J x) + s * r)
    (real_inner_self_eq_norm_sq (J x))

attribute [local irreducible] physicalForm oscillatorHilbertState in
private theorem physical_graph_inverse_taylor {w : KatoPlane → ℝ}
    (hw : Measurable w) (hrel : PhysicalRelativePairBound N M w)
    {B s : ℝ} (hB : 1 ≤ B)
    (hlo : ∀ g, |g| ≤ B → ∀ x : X, (1 / 4 : ℝ) * ‖x‖ ^ 2 ≤
      shiftedPhysicalEnergy ωx ωy g w s (J x)) :
    let form (g : ℝ) (x y : X) : ℝ :=
      physicalForm ωx ωy g w (J x) (J y) + s * ⟪J x, J y⟫_ℝ
    ∃ (S : ℝ → H →L[ℝ] X) (D : H →L[ℝ] H) (C : ℝ), 0 ≤ C ∧
      ∀ g, |g| ≤ B →
        (∀ f : H, (∀ y : X, form g (S g f) y = ⟪f, J y⟫_ℝ) ∧
          ∀ x : X, (∀ y : X, form g x y = ⟪f, J y⟫_ℝ) → x = S g f) ∧
        (∀ f : H, 0 ≤ ⟪J (S g f), f⟫_ℝ) ∧
        ‖(J).comp (S g) - (J).comp (S 0) - g • D‖ ≤ C * g ^ 2 := by
  intro form
  have hforms (g : ℝ) (hg : |g| ≤ B) :
      ∃ A : X →L[ℝ] X →L[ℝ] ℝ, IsCoercive A ∧ ∀ x y, A x y = form g x y :=
    @exists_coercive_graphBilin_at_shift N M w hw hrel ωx ωy g s (hlo g hg)
  have hdiag (g : ℝ) (hg : |g| ≤ B) (x : X) :
      (1 / 4 : ℝ) * ‖x‖ ^ 2 ≤ form g x x :=
    (hlo g hg x).trans_eq (physical_shifted_graph_diag w g s x).symm
  have haff (g : ℝ) (x y : X) :
      form g x y = form 0 x y + g * (form 1 x y - form 0 x y) :=
    physical_shiftedForm_affine (ωx := ωx) (ωy := ωy) w s g (J x) (J y)
  exact @graph_inverse_taylor X H _ _ _ _ _ _ J form B hB hforms hdiag haff

attribute [local irreducible] physicalForm oscillatorHilbertState in
private theorem physical_graph_solution_spec {w : KatoPlane → ℝ}
    (hrel : PhysicalRelativePairBound N M w) (g s : ℝ) (S : H →L[ℝ] X)
    (hS : ∀ f : H,
      (∀ y : X, physicalForm ωx ωy g w (J (S f)) (J y) +
        s * ⟪J (S f), J y⟫_ℝ = ⟪f, J y⟫_ℝ) ∧
      ∀ x : X, (∀ y : X, physicalForm ωx ωy g w (J x) (J y) +
        s * ⟪J x, J y⟫_ℝ = ⟪f, J y⟫_ℝ) → x = S f) :
    ∀ f : H, ((J).comp S) f ∈ physicalFormDomain ωx ωy w ∧
      (∀ v ∈ physicalFormDomain ωx ωy w,
        physicalForm ωx ωy g w (((J).comp S) f) v +
          s * ⟪((J).comp S) f, v⟫_ℝ = ⟪f, v⟫_ℝ) ∧
      (∀ u ∈ physicalFormDomain ωx ωy w,
        (∀ v ∈ physicalFormDomain ωx ωy w,
          physicalForm ωx ωy g w u v + s * ⟪u, v⟫_ℝ = ⟪f, v⟫_ℝ) →
        u = ((J).comp S) f) := by
  intro f
  refine ⟨oscillatorHilbertState_mem_formDomain hrel (S f), ?_, ?_⟩
  · intro v hv
    obtain ⟨y, rfl⟩ := exists_oscillatorHilbertState_eq hrel hv
    exact (hS f).1 y
  · intro u hu hsol
    obtain ⟨x, rfl⟩ := exists_oscillatorHilbertState_eq hrel hu
    have hx : x = S f := (hS f).2 x fun y ↦
      hsol (J y) (oscillatorHilbertState_mem_formDomain hrel y)
    exact congrArg (fun z : X ↦ J z) hx

end

attribute [local irreducible] physicalForm oscillatorHilbertState in
/-- A common mass shift gives the physical bounded-interval resolvent family
an exact first-order operator-norm expansion with a quadratic remainder. -/
theorem exists_firstOrder_physicalWeakResolvent_withCoercivity {N M : ℕ} {w : KatoPlane → ℝ}
    (hw : Measurable w) (hrel : PhysicalRelativePairBound N M w)
    {ωx ωy : ℝ} (hx : 0 < ωx) (hy : 0 < ωy) {G : ℝ} (hG : 0 ≤ G) :
    let H := ConfigurationL2 N M
    ∃ s > (0 : ℝ), ∃ (R : ℝ → H →L[ℝ] H) (D : H →L[ℝ] H), ∃ C ≥ (0 : ℝ),
      (∀ g, |g| ≤ G → ∀ z : oscillatorHilbertGraph N M ωx ωy,
        (1 / 4 : ℝ) * ‖z‖ ^ 2 ≤
          shiftedPhysicalEnergy ωx ωy g w s (oscillatorHilbertState N M ωx ωy z)) ∧
      ∀ g : ℝ, |g| ≤ G →
        IsCompactOperator (R g) ∧ IsSelfAdjoint (R g) ∧
        (∀ f : H, 0 ≤ ⟪R g f, f⟫_ℝ) ∧
        (∀ f, R g f ∈ physicalFormDomain ωx ωy w ∧
          (∀ v ∈ physicalFormDomain ωx ωy w,
            physicalForm ωx ωy g w (R g f) v +
              s * ⟪R g f, v⟫_ℝ = ⟪f, v⟫_ℝ) ∧
          (∀ u ∈ physicalFormDomain ωx ωy w,
            (∀ v ∈ physicalFormDomain ωx ωy w,
              physicalForm ωx ωy g w u v + s * ⟪u, v⟫_ℝ = ⟪f, v⟫_ℝ) → u = R g f)) ∧
        ‖R g - R 0 - g • D‖ ≤ C * g ^ 2 := by
  let H : Type := ConfigurationL2 N M
  let X : Type := oscillatorHilbertGraph N M ωx ωy
  let J : X →L[ℝ] H := oscillatorHilbertState N M ωx ωy
  let coercive (s g : ℝ) (z : X) : Prop :=
    (1 / 4 : ℝ) * ‖z‖ ^ 2 ≤ shiftedPhysicalEnergy ωx ωy g w s (J z)
  let form (s g : ℝ) (x y : X) : ℝ :=
    physicalForm ωx ωy g w (J x) (J y) + s * ⟪J x, J y⟫_ℝ
  let weak (s g : ℝ) (R : H →L[ℝ] H) : Prop :=
    ∀ f, R f ∈ physicalFormDomain ωx ωy w ∧
      (∀ v ∈ physicalFormDomain ωx ωy w,
        physicalForm ωx ωy g w (R f) v + s * ⟪R f, v⟫_ℝ = ⟪f, v⟫_ℝ) ∧
      (∀ u ∈ physicalFormDomain ωx ωy w,
        (∀ v ∈ physicalFormDomain ωx ωy w,
          physicalForm ωx ωy g w u v + s * ⟪u, v⟫_ℝ = ⟪f, v⟫_ℝ) → u = R f)
  have hJ : IsCompactOperator J := isCompactOperator_oscillatorHilbertState hx hy
  have hShift : ∃ s > (0 : ℝ), ∀ g, |g| ≤ max G 1 → ∀ z, coercive s g z :=
    @exists_uniform_physicalCoerciveShift N M w hrel ωx ωy (max G 1)
      (hG.trans (le_max_left G 1))
  refine assemble_weak_resolvent_taylor J hJ G coercive form weak hShift ?_ ?_
  · intro s hCoercive
    exact physical_graph_inverse_taylor (N := N) (M := M) (ωx := ωx) (ωy := ωy)
      hw hrel (le_max_right G 1) hCoercive
  · intro s g S hS
    have hWeak : weak s g (J.comp S) :=
      physical_graph_solution_spec (N := N) (M := M) (ωx := ωx) (ωy := ωy) hrel g s S hS
    have hSelf : IsSelfAdjoint (J.comp S) :=
      physicalWeakResolvent_isSelfAdjoint (N := N) (M := M) (ωx := ωx) (ωy := ωy)
        (w := w) (g := g) (shift := s) (R := J.comp S)
        (fun f => ⟨(hWeak f).1, (hWeak f).2.1⟩)
    exact ⟨hSelf, hWeak⟩

attribute [local irreducible] physicalForm oscillatorHilbertState in
/-- A common mass shift gives the physical bounded-interval resolvent family
an exact first-order operator-norm expansion with a quadratic remainder. -/
theorem exists_firstOrder_physicalWeakResolvent {N M : ℕ} {w : KatoPlane → ℝ}
    (hw : Measurable w) (hrel : PhysicalRelativePairBound N M w)
    {ωx ωy : ℝ} (hx : 0 < ωx) (hy : 0 < ωy) {G : ℝ} (hG : 0 ≤ G) :
    let H := ConfigurationL2 N M
    ∃ s > (0 : ℝ), ∃ (R : ℝ → H →L[ℝ] H) (D : H →L[ℝ] H), ∃ C ≥ (0 : ℝ),
      ∀ g : ℝ, |g| ≤ G →
        IsCompactOperator (R g) ∧ IsSelfAdjoint (R g) ∧
        (∀ f : H, 0 ≤ ⟪R g f, f⟫_ℝ) ∧
        (∀ f, R g f ∈ physicalFormDomain ωx ωy w ∧
          (∀ v ∈ physicalFormDomain ωx ωy w,
            physicalForm ωx ωy g w (R g f) v +
              s * ⟪R g f, v⟫_ℝ = ⟪f, v⟫_ℝ) ∧
          (∀ u ∈ physicalFormDomain ωx ωy w,
            (∀ v ∈ physicalFormDomain ωx ωy w,
              physicalForm ωx ωy g w u v + s * ⟪u, v⟫_ℝ = ⟪f, v⟫_ℝ) → u = R g f)) ∧
        ‖R g - R 0 - g • D‖ ≤ C * g ^ 2 := by
  obtain ⟨s, hs, R, D, C, hC, _, hRest⟩ :=
    exists_firstOrder_physicalWeakResolvent_withCoercivity hw hrel hx hy hG
  exact ⟨s, hs, R, D, C, hC, hRest⟩

end C187.PassB

end
