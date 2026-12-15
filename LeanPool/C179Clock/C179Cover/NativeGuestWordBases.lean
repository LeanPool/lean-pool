/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.NativeGuestRowOrbit
public import LeanPool.C179Clock.C179Cover.WordSpanStabilization
public import LeanPool.C179Clock.C179Cover.SandwichRank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring

/-! Appendix E: Native Guest Word Bases. -/

@[expose] public section
namespace C179Cover

open Matrix UpperHalfPlane Set Module A62U5.Deck C179Cover.CalibratedAcquisition
open scoped MatrixGroups UpperHalfPlane
noncomputable section

private theorem genuine_word_inverse {G : Type*} [Group G] {A : Set G} {n : ℕ}
    (hs : ∀ a ∈ A, a⁻¹ ∈ A) {g : G} (hg : g ∈ wordBall A n) :
    g⁻¹ ∈ wordBall A n := by
  obtain ⟨w, hLetters, hLength, hProd⟩ := hg
  let winv := (w.map fun a => a⁻¹).reverse
  refine ⟨winv, ?_, ?_, ?_⟩
  · intro a ha
    have hab : a ∈ w.map (fun b => b⁻¹) := by
      simpa only [winv, List.mem_reverse] using ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hab
    exact hs b (hLetters b hb)
  · simpa only [winv, List.length_reverse, List.length_map] using hLength
  · simp only [winv, ← List.prod_inv_reverse, hProd]

private theorem future_port_ne_zero (v : ℍ) : futurePort v ≠ 0 := by
  intro he
  exact (ne_of_gt (futurePort_future_unit v).1) (congrFun he (0 : Fin 3))

private theorem genuine_span_at_two {G : Type*} [Group G]
    (A : Set G) (φ : G → CoverVector) (R : G → CoverVector →ₗ[ℝ] CoverVector)
    (hR : ∀ a g, R a (φ g) = φ (g * a)) (hφ : φ 1 ≠ 0)
    (hSym : ∀ a ∈ A, a⁻¹ ∈ A) (hGen : Subgroup.closure A = ⊤)
    (hFull : Submodule.span ℝ (Set.range φ) = ⊤) :
    Submodule.span ℝ (φ '' wordBall A 2) = ⊤ := by
  let W := wordReachSpan ℝ A φ 3
  let _ : FiniteDimensional ℝ W := Submodule.finiteDimensional_of_le
    (show W ≤ (⊤ : Submodule ℝ CoverVector) from le_top)
  have hCap : finrank ℝ W ≤ 3 := by
    have hh := LinearMap.finrank_le_finrank_of_injective (f := W.subtype) Subtype.val_injective
    simpa only [CoverVector, Module.finrank_pi, Fintype.card_fin] using hh
  change wordReachSpan ℝ A φ 2 = ⊤
  exact (word_span_eq_all_from_rank_cap ℝ A φ R hR hSym hGen
    (d := 3) (r := 2) hφ hCap (by decide)).trans hFull

private theorem true_three_word_basis {G : Type*} [Group G]
    (A : Set G) (φ : G → CoverVector)
    (hSpan : Submodule.span ℝ (φ '' wordBall A 2) = ⊤) :
    ∃ k : Fin 3 → G, (∀ j, k j ∈ wordBall A 2) ∧
      LinearIndependent ℝ (fun j => φ (k j)) ∧
      Submodule.span ℝ (Set.range (fun j => φ (k j))) = ⊤ := by
  classical
  let S : Set CoverVector := φ '' wordBall A 2
  have hdim : finrank ℝ (Submodule.span ℝ S) = 3 := by
    change finrank ℝ (Submodule.span ℝ (φ '' wordBall A 2)) = 3
    rw [hSpan, finrank_top, show finrank ℝ CoverVector = 3 by
      simp only [CoverVector, Module.finrank_pi, Fintype.card_fin]]
  have hSelect := Submodule.exists_fun_fin_finrank_span_eq ℝ S
  rw [hdim] at hSelect
  obtain ⟨b, hb, hbs, hbl⟩ := hSelect
  have hb' (j : Fin 3) : ∃ g ∈ wordBall A 2, φ g = b j := hb j
  choose k hk hEq using hb'
  have hfun : (fun j => φ (k j)) = b := funext hEq
  refine ⟨k, hk, ?_, ?_⟩
  · rw [hfun]
    exact hbl
  · rw [hfun]
    exact hbs.trans hSpan

theorem original_guest_depth_two_word_bases_with_center
    (Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    {D : ℝ} (hD : DiamLe Λ D) (h0 : 0 ≤ D) (u w v : ℍ) :
    ∃ h k : Fin 3 → Λ,
      (∀ i, h i ∈ wordBall (alphabet Λ w D) 2) ∧
      (∀ j, k j ∈ wordBall (alphabet Λ w D) 2) ∧
      LinearIndependent ℝ (fun i => nativeGuestRow Λ u (h i)) ∧
      LinearIndependent ℝ (fun j => futurePort (k j • v)) ∧
      Submodule.span ℝ (Set.range (fun i => nativeGuestRow Λ u (h i))) = ⊤ ∧
      Submodule.span ℝ (Set.range (fun j => futurePort (k j • v))) = ⊤ := by
  obtain ⟨_, hSym, hGen⟩ := actual_short_alphabet Λ hD h0 w
  let RR (a : Λ) : CoverVector →ₗ[ℝ] CoverVector :=
    (actualDeckMatrix (a : PGL(2, ℝ))).vecMulLinear
  have hRR (a g : Λ) :
      RR a (nativeGuestRow Λ u g) = nativeGuestRow Λ u (g * a) := by
    change Matrix.vecMul (Matrix.vecMul (guestCovector (futurePort u))
      (actualDeckMatrix (g : PGL(2, ℝ)))) (actualDeckMatrix (a : PGL(2, ℝ))) =
        Matrix.vecMul (guestCovector (futurePort u))
          (actualDeckMatrix ((g * a : Λ) : PGL(2, ℝ)))
    rw [Subgroup.coe_mul, actual_deck_mul, Matrix.vecMul_vecMul]
  have hOneR : nativeGuestRow Λ u 1 ≠ 0 := by
    intro hz
    have hp := congrFun hz (0 : Fin 3)
    rw [nativeGuestRow, Subgroup.coe_one, actual_deck_one, Matrix.vecMul_one,
      guest_covector_literal] at hp
    exact (ne_of_gt (futurePort_future_unit u).1) hp
  have hRS := genuine_span_at_two (alphabet Λ w D) (nativeGuestRow Λ u) RR hRR hOneR
    hSym hGen (original_guest_row_orbit_span Λ hD h0 u)
  let φ (g : Λ) := futurePort (g⁻¹ • v)
  let RC (a : Λ) : CoverVector →ₗ[ℝ] CoverVector :=
    (actualDeckMatrix ((a⁻¹ : Λ) : PGL(2, ℝ))).mulVecLin
  have hRC (a g : Λ) : RC a (φ g) = φ (g * a) := by
    change (actualDeckMatrix ((a⁻¹ : Λ) : PGL(2, ℝ))).mulVec (futurePort (g⁻¹ • v)) =
      futurePort ((g * a)⁻¹ • v)
    rw [actual_deck_intertwines]
    change futurePort (a⁻¹ • (g⁻¹ • v)) = futurePort ((g * a)⁻¹ • v)
    rw [_root_.mul_inv_rev, mul_smul]
  have hOneC : φ 1 ≠ 0 := by
    simpa only [φ, inv_one, one_smul] using future_port_ne_zero v
  have hRange : Set.range φ = Set.range (fun a : Λ => futurePort (a • v)) := by
    ext z
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a⁻¹, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a⁻¹, by simp only [φ, inv_inv]⟩
  have hFullC : Submodule.span ℝ (Set.range φ) = ⊤ := by
    rw [hRange]
    exact original_guest_future_orbit_span Λ hD h0 v
  have hCS := genuine_span_at_two (alphabet Λ w D) φ RC hRC hOneC hSym hGen hFullC
  obtain ⟨h, hh, hr, hSpanR⟩ := true_three_word_basis (alphabet Λ w D) (nativeGuestRow Λ u) hRS
  obtain ⟨b, hb, hc, hSpanC⟩ := true_three_word_basis (alphabet Λ w D) φ hCS
  exact ⟨h, (fun j => (b j)⁻¹), hh, (fun j => genuine_word_inverse hSym (hb j)),
    hr, hc, hSpanR, hSpanC⟩

theorem original_guest_depth_two_word_bases
    (Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
    {D : ℝ} (hD : DiamLe Λ D) (h0 : 0 ≤ D) (u v : ℍ) :
    ∃ h k : Fin 3 → Λ,
      (∀ i, h i ∈ wordBall (alphabet Λ v D) 2) ∧
      (∀ j, k j ∈ wordBall (alphabet Λ v D) 2) ∧
      LinearIndependent ℝ (fun i => nativeGuestRow Λ u (h i)) ∧
      LinearIndependent ℝ (fun j => futurePort (k j • v)) ∧
      Submodule.span ℝ (Set.range (fun i => nativeGuestRow Λ u (h i))) = ⊤ ∧
      Submodule.span ℝ (Set.range (fun j => futurePort (k j • v))) = ⊤ := by
  exact original_guest_depth_two_word_bases_with_center Λ hD h0 u v v

theorem original_sandwich_word_mem85 {G : Type*} [Group G] (A : Set G) {h g k : G}
    (hh : h ∈ wordBall A 2) (hg : g ∈ wordBall A 81) (hk : k ∈ wordBall A 2) :
    h * g * k ∈ wordBall A 85 := by
  obtain ⟨wh, hlh, hnh, hph⟩ := hh
  obtain ⟨wg, hlg, hng, hpg⟩ := hg
  obtain ⟨wk, hlk, hnk, hpk⟩ := hk
  refine ⟨(wh ++ wg) ++ wk, ?_, ?_, ?_⟩
  · intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · rcases List.mem_append.1 ha with ha | ha
      · exact hlh a ha
      · exact hlg a ha
    · exact hlk a ha
  · simp only [List.length_append]
    omega
  · simp only [List.prod_append, hph, hpg, hpk]

theorem original_guest_sandwich_coordinates
    (Λ : Subgroup PGL(2, ℝ)) (u v : ℍ) (h k : Λ) (X : CoverMatrix) :
    dotProduct (nativeGuestRow Λ u h) (X.mulVec (futurePort (k • v))) =
      coverScalar u v
        (actualDeckMatrix (h : PGL(2, ℝ)) * X * actualDeckMatrix (k : PGL(2, ℝ))) := by
  have hk : (actualDeckMatrix (k : PGL(2, ℝ))).mulVec (futurePort v) =
      futurePort (k • v) := actual_deck_intertwines (k : PGL(2, ℝ)) v
  change dotProduct (Matrix.vecMul (guestCovector (futurePort u))
      (actualDeckMatrix (h : PGL(2, ℝ)))) (X.mulVec (futurePort (k • v))) =
        lorentzPair (futurePort u)
          ((actualDeckMatrix (h : PGL(2, ℝ)) * X * actualDeckMatrix (k : PGL(2, ℝ))).mulVec
            (futurePort v))
  rw [← hk, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  let a := futurePort u
  let b := (actualDeckMatrix (h : PGL(2, ℝ)) * X * actualDeckMatrix (k : PGL(2, ℝ))).mulVec
    (futurePort v)
  change dotProduct (guestCovector a) b = lorentzPair a b
  rw [guest_covector_literal, Matrix.vec3_dotProduct]
  change a 0 * b 0 + (-a 1) * b 1 + (-a 2) * b 2 =
    a 0 * b 0 - a 1 * b 1 - a 2 * b 2
  ring

end
end C179Cover
