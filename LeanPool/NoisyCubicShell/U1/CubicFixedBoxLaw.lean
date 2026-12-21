/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicFixedBoxFill
public import LeanPool.NoisyCubicShell.U1.CubicNativeRestrictedCompare

/-! # Cubic Fixed Box Law -/

@[expose] public section

namespace U1.Chi
open Finset U1.OpenFace
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Fixed signed box conflict, before any periodic identification. -/
def cubicFixedConflict (R : ℕ) (U V : CubicFixedSpec R) : Prop :=
  ∃ a ∈ U.val, ∃ b ∈ V.val, cubicRuleEdge a b

/-- Period-independent normalized hard-core gas on the signed fixed-box palette. -/
def cubicFixedGasMass (R : ℕ) (u : ℝ) (G : Finset (CubicFixedSpec R)) : ℝ :=
  gasMass (pairAllowed (cubicFixedConflict R)) (fun U => u ^ U.val.card) G

variable (N : ℕ) [NeZero N] (ell R : ℕ) (hN : 2 * (R + 2) < N)
  (hCut : (cubicTypedBox R).card < ell)

omit [NeZero N] in
/-- Embed the fixed palette directly in the full torus species type. -/
def fixedSpecEmbedding : CubicFixedSpec R ↪ TorusSmallSpec N ell :=
  (cubicFixedSpecEquiv N ell R hN hCut).toEmbedding.trans
    ⟨Subtype.val, Subtype.val_injective⟩

omit [NeZero N] in
theorem fixedSpec_embedding_inside (U : CubicFixedSpec R) :
    (fixedSpecEmbedding N ell R hN hCut U).val ⊆ cubicProjectedTypedBox N R :=
  (cubicFixedSpecProject N ell R hN hCut U).property

omit [NeZero N] in
theorem fixedSpec_map_inside (G : Finset (CubicFixedSpec R)) :
    ∀ U ∈ G.map (fixedSpecEmbedding N ell R hN hCut), U.val ⊆ cubicProjectedTypedBox N R :=
  by
  intro U hU
  obtain ⟨V, _, rfl⟩ := mem_map.mp hU
  exact fixedSpec_embedding_inside N ell R hN hCut V

omit [NeZero N] in
theorem fixedConfig_map_bijective :
    Function.Bijective
      (fun G : Finset (CubicFixedSpec R) =>
        (⟨G.map (fixedSpecEmbedding N ell R hN hCut),
            fixedSpec_map_inside N ell R hN hCut G⟩ :
          { P : Finset (TorusSmallSpec N ell) //
            ∀ U ∈ P, U.val ⊆ cubicProjectedTypedBox N R })) :=
  by
  constructor
  · intro G F h
    exact Finset.map_injective _ (congrArg Subtype.val h)
  · rintro ⟨P, hP⟩
    let e := cubicFixedSpecEquiv N ell R hN hCut
    let f (U : ↥P) := e.symm ⟨U.val, hP U.val U.property⟩
    refine ⟨P.attach.image f, Subtype.ext ?_⟩
    ext U
    constructor
    · intro h
      obtain ⟨V, hV, rfl⟩ := mem_map.mp h
      obtain ⟨V', _, rfl⟩ := mem_image.mp hV
      have he : fixedSpecEmbedding N ell R hN hCut (f V') = V'.val :=
        congrArg Subtype.val (e.apply_symm_apply ⟨V'.val, hP _ V'.property⟩)
      rw [he]
      exact V'.property
    · intro hU
      let x : ↥P := ⟨U, hU⟩
      have he : fixedSpecEmbedding N ell R hN hCut (f x) = U :=
        congrArg Subtype.val (e.apply_symm_apply ⟨U, hP _ hU⟩)
      exact mem_map.mpr ⟨f x, mem_image_of_mem _ (mem_attach P x), he⟩

omit [NeZero N] in
theorem fixedConfig_map_allowed (G : Finset (CubicFixedSpec R)) :
    restrictedAllowed (fun U V : TorusSmallSpec N ell => torusContourConflict N U.val V.val)
        (fun U => U.val ⊆ cubicProjectedTypedBox N R)
        (G.map (fixedSpecEmbedding N ell R hN hCut)) ↔
      pairAllowed (cubicFixedConflict R) G :=
  by
  let e := fixedSpecEmbedding N ell R hN hCut
  constructor
  · intro h A hA B hB hn hc
    exact
      h.1 (e A) (mem_map_of_mem _ hA) (e B) (mem_map_of_mem _ hB) (e.injective.ne hn)
        ((cubicFixedSpec_project_conflict N ell R hN hCut A B).mpr hc)
  · intro h
    refine ⟨?_, fixedSpec_map_inside N ell R hN hCut G⟩
    intro A hA B hB hn hc
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hA
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hB
    exact
      h x hx y hy (fun he => hn (congrArg e he))
        ((cubicFixedSpec_project_conflict N ell R hN hCut x y).mp hc)

omit [NeZero N] in
theorem fixedConfig_map_weight (u : ℝ) (G : Finset (CubicFixedSpec R)) :
    gasWeight
        (restrictedAllowed
          (fun U V : TorusSmallSpec N ell => torusContourConflict N U.val V.val)
          (fun U => U.val ⊆ cubicProjectedTypedBox N R))
        (fun U => u ^ U.val.card) (G.map (fixedSpecEmbedding N ell R hN hCut)) =
      gasWeight (pairAllowed (cubicFixedConflict R)) (fun U => u ^ U.val.card) G :=
  by
  unfold gasWeight
  rw [fixedConfig_map_allowed]
  split
  · rw [prod_map]
    exact
      prod_congr rfl fun U _ =>
        congrArg (u ^ ·) (cubicFixedSpec_project_mass N ell R hN hCut U)
  · rfl

/-- All finite sums under the supported torus weights pull back to the signed
catalog. Collections with outside species contribute exactly zero. -/
theorem fixedConfig_weighted_sum (u : ℝ) (f : Finset (TorusSmallSpec N ell) → ℝ)
    (g : Finset (CubicFixedSpec R) → ℝ)
    (he : ∀ G, f (G.map (fixedSpecEmbedding N ell R hN hCut)) = g G) :
    (∑ G,
        gasWeight
            (restrictedAllowed
              (fun U V : TorusSmallSpec N ell => torusContourConflict N U.val V.val)
              (fun U => U.val ⊆ cubicProjectedTypedBox N R))
            (fun U => u ^ U.val.card) G *
          f G) =
      ∑ G, gasWeight (pairAllowed (cubicFixedConflict R)) (fun U => u ^ U.val.card) G * g G :=
  by
  let P (G : Finset (TorusSmallSpec N ell)) := ∀ U ∈ G, U.val ⊆ cubicProjectedTypedBox N R
  let e := Equiv.ofBijective _ (fixedConfig_map_bijective N ell R hN hCut)
  let v (G : Finset (TorusSmallSpec N ell)) :=
    gasWeight
        (restrictedAllowed
          (fun U V : TorusSmallSpec N ell => torusContourConflict N U.val V.val)
          (fun U => U.val ⊆ cubicProjectedTypedBox N R))
        (fun U => u ^ U.val.card) G *
      f G
  have hs := Fintype.sum_subtype_add_sum_subtype P v
  have hz : ∑ G : { x // ¬P x }, v G.val = 0 :=
    by
    apply sum_eq_zero
    intro G _
    have h :
      ¬restrictedAllowed
          (fun U V : TorusSmallSpec N ell => torusContourConflict N U.val V.val)
          (fun U => U.val ⊆ cubicProjectedTypedBox N R) G.val :=
      fun h => G.property h.2
    simp [v, gasWeight, h]
  rw [hz, add_zero] at hs
  change (∑ G, v G) = _
  rw [← hs]
  refine
    (Fintype.sum_equiv e (fun G => v (e G).val) (fun G : { x // P x } => v G.val)
          (fun _ => rfl)).symm.trans
      ?_
  apply sum_congr rfl
  intro G _
  change gasWeight _ _ (G.map (fixedSpecEmbedding N ell R hN hCut)) * _ = _
  rw [fixedConfig_map_weight]
  exact
    congrArg (gasWeight (pairAllowed (cubicFixedConflict R)) (fun U => u ^ U.val.card) G * ·)
      (he G)

/-- The original fixed-box correction vector law is identical at every large
enough period; the same signed gas can be used for all torus comparisons. -/
theorem fixedBox_correction_law {W : Type*} (hN : 2 * (R + 2) < N)
    (hCut : (cubicTypedBox R).card < ell) (hEll : 2 * ell + 1 ≤ N)
    (hMargin : 2 * (R + (cubicTypedBox R).card + 1) < N) (q : W → Site)
    (hq : ∀ w, cubicShort R (q w)) (u : ℝ) (f : (W → Bit) → ℝ) :
    (∑ G,
        torusGasBoxMass N ell (cubicProjectedTypedBox N R) u G *
          f (fun w => torusGasFill N ell hEll G (torusProject N (q w)))) =
      ∑ G,
        cubicFixedGasMass R u G * f (fun w => ∑ U ∈ G, (cubicFixedFill R U).coeff (-(q w))) :=
  by
  let w₁ :=
    gasWeight
      (restrictedAllowed
        (fun U V : TorusSmallSpec N ell => torusContourConflict N U.val V.val)
        (fun U => U.val ⊆ cubicProjectedTypedBox N R))
      (fun U => u ^ U.val.card)
  let w₂ := gasWeight (pairAllowed (cubicFixedConflict R)) (fun U => u ^ U.val.card)
  let f₁ (G : Finset (TorusSmallSpec N ell)) :=
    f (fun w => torusGasFill N ell hEll G (torusProject N (q w)))
  let f₂ (G : Finset (CubicFixedSpec R)) :=
    f (fun w => ∑ U ∈ G, (cubicFixedFill R U).coeff (-(q w)))
  have hF (G : Finset (CubicFixedSpec R)) :
    f₁ (G.map (fixedSpecEmbedding N ell R hN hCut)) = f₂ G :=
    by
    apply congrArg f
    funext w
    simp only [torusGasFill, Finset.sum_apply, sum_map]
    apply sum_congr rfl
    intro U _
    exact fixedSpec_fill_readback N ell R hN hCut hEll hMargin U (q w) (hq w)
  have hNum : (∑ G, w₁ G * f₁ G) = ∑ G, w₂ G * f₂ G :=
    fixedConfig_weighted_sum N ell R hN hCut u f₁ f₂ hF
  have hDen : (∑ G, w₁ G) = ∑ G, w₂ G := by
    simpa only [mul_one] using
      fixedConfig_weighted_sum N ell R hN hCut u (fun _ => 1) (fun _ => 1) (fun _ => rfl)
  change (∑ G, (w₁ G / (∑ H, w₁ H)) * f₁ G) = ∑ G, (w₂ G / (∑ H, w₂ H)) * f₂ G
  have hL (G : Finset (TorusSmallSpec N ell)) :
    (w₁ G / (∑ H, w₁ H)) * f₁ G = (w₁ G * f₁ G) * (∑ H, w₁ H)⁻¹ := by
    exact mul_right_comm _ _ _
  have hR (G : Finset (CubicFixedSpec R)) :
    (w₂ G / (∑ H, w₂ H)) * f₂ G = (w₂ G * f₂ G) * (∑ H, w₂ H)⁻¹ := by
    exact mul_right_comm _ _ _
  simp only [hL, hR]
  rw [← sum_mul, ← sum_mul, hNum, hDen]

end
end U1.Chi
