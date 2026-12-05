/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187Eq11NativeCompactReadout
public import LeanPool.C187.C187Eq11ProjectedDualSemigroup
public import LeanPool.C187.C187NativeProjectedHeatGap
public import LeanPool.C187.C187NativeProjectedModeIntegral
public import LeanPool.C187.C187ProjectedHeatCompactTail

/-! The exact projected form-dual heat agrees with a Bochner-integrable
continuous compact target after two fixed positive smoothing intervals. -/

@[expose] public section

open Filter MeasureTheory Set InnerProductSpace
open scoped NNReal Topology InnerProductSpace

namespace C187.PassB

variable {N M : ℕ} {ωx ωy s : ℝ}
local notation "X" => Configuration N M
local notation "State" => ConfigurationL2 N M
local notation "G" => oscillatorHilbertGraph N M ωx ωy
local notation "J" => oscillatorHilbertState N M ωx ωy
local notation "Op" => State →L[ℝ] State

private theorem split_rescaled_heat {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Sa Sb Sab : H →L[ℝ] H) (u : H) (c E a t : ℝ)
    (hExp : c * E = a * E + t * E) (hS : Sab u = Sa (Sb u)) :
    Real.exp (c * E) • Sab u = Real.exp (a * E) • Sa (Real.exp (t * E) • Sb u) := by
  rw [hExp, hS, Real.exp_add, map_smul, mul_smul]

attribute [local irreducible] oscillatorHilbertState compactResolventHeat in
private theorem projected_tail_readback
    {w : KatoPlane → ℝ} (hrel : PhysicalRelativePairBound N M w)
    (T : State →L[ℝ] G) (R : Op) (hR : R = (J).comp T)
    (hPos : R.IsPositive) (hCompact : IsCompactOperator R)
    (z : G) (E : ℝ) (hJ : Function.Injective J)
    (L : ℝ≥0 → State →L[ℝ] G) (D : ℝ≥0 → StrongDual ℝ G →L[ℝ] State)
    (hL : ∀ t : ℝ≥0, 0 < (t : ℝ) →
      (J).comp (L t) = @compactResolventHeat State _ _ _ R hCompact hPos.isSymmetric s t)
    (hD : ∀ (t : ℝ≥0), 0 < (t : ℝ) → ∀ (f : StrongDual ℝ G) (v : State),
      ⟪D t f, v⟫_ℝ = f (L t v))
    (f : StrongDual ℝ G) (p : ℝ≥0 → X → ℝ)
    (hp : ∀ t : ℝ≥0, 0 < (t : ℝ) → Continuous (p t) ∧ p t =ᵐ[volume]
      ((Real.exp ((t : ℝ) * E) • D t f - f z • J z : State) : X → ℝ))
    (a : ℝ≥0) (ha : 0 < (a : ℝ)) (K : Set X)
    (Q : State →L[ℝ] C(K, ℝ))
    (hQ : ∀ (v : State), v ∈ antisymmetricConfigurationSubmodule N M → ∀ q : X → ℝ,
      Continuous q → q =ᵐ[volume]
        (@compactResolventHeat State _ _ _ R hCompact hPos.isSymmetric s a v : X → ℝ) →
      ∀ k : K, Q v k = q k.val)
    (hMode : ∀ t : ℝ≥0, @compactResolventHeat State _ _ _ R hCompact hPos.isSymmetric s t
      (J z) = Real.exp (-((t : ℝ) * E)) • J z)
    (t : ℝ) (ht : 0 < t) (k : K) :
    let S := @compactResolventHeat State _ _ _ R hCompact hPos.isSymmetric s
    let u := Real.exp ((a : ℝ) * E) • D a f - f z • J z
    Real.exp ((a : ℝ) * E) * Q (Real.exp (t * E) • S t.toNNReal u) k =
      p (a + (a + t.toNNReal)) k.val := by
  intro S u
  let b := t.toNNReal
  have hb : 0 < (b : ℝ) := by simpa [b, Real.coe_toNNReal _ ht.le] using ht
  have hab : 0 < ((a + (a + b) : ℝ≥0) : ℝ) := by simp only [NNReal.coe_add]; positivity
  have hSplit := graph_dual_heat_groundSubtracted_split J hJ (S a) (S (a + b))
    (S (a + (a + b))) (L a) (L (a + (a + b))) (D a) (D (a + (a + b)))
    (hL a ha) (hL (a + (a + b)) hab)
    (compactResolventHeat_add R hCompact hPos.isSymmetric s a (a + b))
    (compactResolventHeat_isSymmetric R hCompact hPos.isSymmetric s (a + b))
    (hD a ha) (hD (a + (a + b)) hab) a (a + b : ℝ≥0) E z (hMode (a + b)) f
  let v : State := Real.exp (t * E) • S b u
  have hv : v ∈ antisymmetricConfigurationSubmodule N M :=
    (antisymmetricConfigurationSubmodule N M).smul_mem _
      (@native_positive_heat_mem_sector N M ωx ωy s w hrel T R hR hPos hCompact b hb u)
  have hS : S (a + b) u = S a (S b u) :=
    congrArg (fun P : Op => P u) (compactResolventHeat_add R hCompact hPos.isSymmetric s a b)
  let q (x : X) := (Real.exp ((a : ℝ) * E))⁻¹ * p (a + (a + b)) x
  have hTarget : Real.exp (((a + (a + b) : ℝ≥0) : ℝ) * E) • D (a + (a + b)) f - f z • J z =
      Real.exp ((a : ℝ) * E) • S a v := by
    have hExp : ((a + b : ℝ≥0) : ℝ) * E = (a : ℝ) * E + t * E := by
      simp only [NNReal.coe_add, show (b : ℝ) = t from Real.coe_toNNReal _ ht.le, add_mul]
    exact (congrArg (fun c : ℝ => Real.exp c • D (a + (a + b)) f - f z • J z)
      (congrArg (fun c : ℝ => c * E) (NNReal.coe_add a (a + b)))).trans
      (hSplit.trans (split_rescaled_heat (S a) (S b) (S (a + b)) u
        ((a + b : ℝ≥0) : ℝ) E (a : ℝ) t hExp hS))
  have hq : q =ᵐ[volume] (S a v : X → ℝ) := by
    have hAE : p (a + (a + b)) =ᵐ[volume] ((Real.exp ((a : ℝ) * E) • S a v : State) : X → ℝ) := by
      rw [← hTarget]
      exact (hp (a + (a + b)) hab).2
    filter_upwards [hAE, Lp.coeFn_smul (Real.exp ((a : ℝ) * E)) (S a v)] with x hx hs'
    change (Real.exp ((a : ℝ) * E))⁻¹ * p (a + (a + b)) x = _
    rw [hx, hs']
    change (Real.exp ((a : ℝ) * E))⁻¹ * (Real.exp ((a : ℝ) * E) * (S a v : X → ℝ) x) = _
    rw [← mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]
  have hQc := hQ v hv q (continuous_const.mul (hp (a + (a + b)) hab).1) hq k
  calc
    _ = Real.exp ((a : ℝ) * E) * q k.val := congrArg
      (fun c : ℝ => Real.exp ((a : ℝ) * E) * c) hQc
    _ = _ := by
      dsimp only [q]
      rw [← mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]

attribute [local irreducible] oscillatorHilbertState compactResolventHeat in
theorem exists_physical_projected_heat_compact_tail
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hrel : PhysicalRelativePairBound N M w) (hs : 0 < s)
    (A : G →L[ℝ] G →L[ℝ] ℝ) (T : State →L[ℝ] G) (R : Op)
    (hR : R = (J).comp T) (hA : @trappedGraphPair N M ωx ωy 0 w s A)
    (hT : ∀ u y, A (T u) y = ⟪u, J y⟫_ℝ)
    (hPos : R.IsPositive) (hCompact : IsCompactOperator R)
    (z : G) (E : ℝ) (hE : 0 < E + s)
    (hGround : IsGappedPhysicalGroundState ωx ωy 0 w E (J z))
    (hNorm : ‖J z‖ = 1) (hEigR : R (J z) = (E + s)⁻¹ • J z)
    (read : @ZeroHeatPathReadback N M ωx ωy w
      (@compactResolventHeat State _ _ _ R hCompact hPos.isSymmetric s))
    (L : ℝ≥0 → State →L[ℝ] G) (D : ℝ≥0 → StrongDual ℝ G →L[ℝ] State)
    (hL : ∀ t : ℝ≥0, 0 < (t : ℝ) →
      (J).comp (L t) = @compactResolventHeat State _ _ _ R hCompact hPos.isSymmetric s t)
    (hD : ∀ (t : ℝ≥0), 0 < (t : ℝ) → ∀ (f : StrongDual ℝ G) (v : State),
      ⟪D t f, v⟫_ℝ = f (L t v))
    (f : StrongDual ℝ G) (p : ℝ≥0 → X → ℝ)
    (hp : ∀ t : ℝ≥0, 0 < (t : ℝ) → Continuous (p t) ∧ p t =ᵐ[volume]
      ((Real.exp ((t : ℝ) * E) • D t f - f z • J z : State) : X → ℝ))
    (a : ℝ≥0) (ha : 0 < (a : ℝ)) (K : Set X) (hK : IsCompact K) :
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    ∃ (B : ℝ → C(K, ℝ)) (C Δ : ℝ), 0 ≤ C ∧ 0 < Δ ∧ Continuous B ∧
      IntegrableOn B (Ioi (0 : ℝ)) ∧
      (∀ (t : ℝ), 0 < t → ∀ k : K, B t k = p (a + (a + t.toNNReal)) k.val) ∧
      ∀ T₀ : ℝ, 0 ≤ T₀ → ‖∫ t in Ioi T₀, B t‖ ≤ C * (Real.exp (-Δ * T₀) / Δ) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let S := @compactResolventHeat State _ _ _ R hCompact hPos.isSymmetric s
  let u := Real.exp ((a : ℝ) * E) • D a f - f z • J z
  have hJ := @native_zero_trapped_graph_state_injective N M ωx ωy s w hs A hA
  have hMode (t : ℝ≥0) : S t (J z) = Real.exp (-((t : ℝ) * E)) • J z := by
    have h := @compactResolventHeat_apply_positive_eigenvector State _ _ _ R hCompact
      hPos.isSymmetric s t (E + s)⁻¹ (inv_pos.mpr hE) (J z) hEigR
    simpa only [inv_inv, add_sub_cancel_right] using h
  have hu : ⟪u, J z⟫_ℝ = 0 :=
    graph_dual_heat_shifted_groundSubtracted_orthogonal J hJ (S a) (L a) (D a)
      (hL a ha) (hD a ha) a E z (hMode a) hNorm f
  obtain ⟨Δ, hΔ, hGap⟩ :=
    @native_zero_heat_groundComplement_gap N M ωx ωy s w hrel A T R hR hA hT
      hPos hCompact E (E + s)⁻¹ (J z) hGround hEigR
  obtain ⟨Q, hQ⟩ := @exists_zeroHeat_compact_readout N M ωx ωy w hw hKato S read a ha K hK
  let Qa : State →L[ℝ] C(K, ℝ) := Real.exp ((a : ℝ) * E) • Q
  let B (t : ℝ) : C(K, ℝ) := Qa (Real.exp (t * E) • S t.toNNReal u)
  have hB : Continuous B := Qa.continuous.comp
    ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).smul
      ((continuous_compactResolventHeat_apply R hCompact hPos.isSymmetric s
          u).comp continuous_real_toNNReal))
  have ⟨hInt, hTail⟩ := projected_compact_heat_integrable_tail R hCompact hPos.isSymmetric
    s E Δ hΔ Qa u (fun t => hGap t u hu)
  refine ⟨B, ‖Qa‖ * ‖u‖, Δ, by positivity, hΔ, hB, hInt, ?_, hTail⟩
  intro t ht k
  exact @projected_tail_readback N M ωx ωy s w hrel T R hR hPos hCompact z E hJ
    L D hL hD f p hp a ha K Q hQ hMode t ht k

end C187.PassB
