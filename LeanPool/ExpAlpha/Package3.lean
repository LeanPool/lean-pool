/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import LeanPool.ExpAlpha.Package2
public import LeanPool.ExpAlpha.Assemble
public import LeanPool.ExpAlpha.SiegelSys

/-!
# The approximation package for the graded system: Siegel + zero estimate + heights + smallness.
-/

@[expose] public section

open Polynomial Module NumberField

namespace ExpAlpha

/-- bound for the house of the Siegel coefficients `g_{a,k}` -/
noncomputable def BhB (d e : ℕ) (c0 Cs R Cc : ℝ) (D ιc H T : ℕ) : ℝ :=
  (d : ℝ) * (Cs * (c0 * (c0 * ((d * (H + 1) : ℕ) : ℝ) *
    (2 ^ T * (D : ℝ) ^ H * ((ιc : ℝ) * (Cc * Cs * R ^ T))))
      ^ (((e * T : ℕ) : ℝ) / (((d * (H + 1) : ℕ) : ℝ) - ((e * T : ℕ) : ℝ)))))

/-- bound for the heights of the `q_{m,i}` -/
noncomputable def HtB (Ωc D : ℕ) (R Bh : ℝ) (H M0 : ℕ) : ℝ :=
  (Ωc : ℝ) * (((H : ℝ) + 1) * ((H.factorial : ℝ) * (((D : ℝ) + R) ^ M0 * Bh)))

/-- bound for the forms -/
noncomputable def SmB (Γc ιc D : ℕ) (R Cc Bh : ℝ) (H T M0 : ℕ) : ℝ :=
  (H.factorial : ℝ) * (D : ℝ) ^ M0 * ((Γc : ℝ) * (Real.exp R *
    ((ιc : ℝ) * (Cc * ((1 + R) ^ M0 * Bh * Real.exp R
      / ((T - M0).factorial : ℝ) * (1 + R) ^ T)))))

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} {𝔅 : Type*} [Fintype 𝔅]

local notation "φ" => algebraMap (𝓞 K) K

theorem approx_package (b : 𝔅 → K) (hb : Function.Injective b) (cI : Fin n → 𝔅 → 𝓞 K)
    (hc : ∀ v : Fin n → K, (∀ β, ∑ i, v i * φ (cI i β) = 0) → v = 0) (hn : 0 < n)
    (D : ℕ) (hD1 : 1 ≤ D) (Ω Γ : Finset K) (hΩ : ∀ w ∈ Ω, ∀ β, b β + w ∈ Γ) (hΩne : Ω.Nonempty)
    (ωI : Fin n × Ω → 𝓞 K) (CI : Matrix Γ (Fin n × Ω) (𝓞 K))
    (hωI : ∀ a, φ (ωI a) = φ ((D : ℕ) : 𝓞 K) * omG n Ω a)
    (hCI : ∀ A a, φ (CI A a) = CmG b (fun i β => φ (cI i β)) Ω Γ A a)
    (R Cc : ℝ) (hR1 : 1 ≤ R) (hCc1 : 1 ≤ Cc) (hRω : ∀ a, house (φ (ωI a)) ≤ R)
    (hRA : ∀ A : Γ, house (A : K) ≤ R) (hCcb : ∀ A a, house (φ (CI A a)) ≤ Cc) :
    ∃ (d e : ℕ) (c0 Cs : ℝ), 0 < e ∧ n * Ω.card * e ≤ d * Γ.card ∧ d ≤ n * Ω.card ∧
      1 ≤ c0 ∧ 1 ≤ Cs ∧
      ∀ (H T M0 : ℕ) (ε : ℚ), 0 ≤ ε → 0 < T → e * T < d * (H + 1) →
        ((d : ℚ) / (e : ℚ) - ε) * H ≤ T →
        (∀ Qp : Fin n → K[X], (∀ i, (Qp i).natDegree ≤ H) → Qp ≠ 0 →
          c1 (fun i β => φ (cI i β)) ∈ vanishG (om1 n b) (P1 𝔅 Qp) 0 T →
          finrank K (LinearMap.range (QL Qp)) = n) →
        ε * Fintype.card Γ * H + Fintype.card Γ * Fintype.card (Fin n × Ω)
          + Fintype.card (Fin n × Ω) + 1 ≤ (M0 : ℚ) →
        H + M0 ≤ T →
        ∃ q : Fin M0 → Fin n → 𝓞 K,
          (∀ u : Fin n → K, (∀ m, ∑ i, u i * φ (q m i) = 0) → u = 0) ∧
          (∀ m i, house (φ (q m i))
            ≤ HtB Ω.card D R (BhB d e c0 Cs R Cc D (n * Ω.card) H T) H M0) ∧
          (∀ (τ : K →+* ℂ) m,
            ‖∑ i, τ (φ (q m i)) * (∑ β, τ (φ (cI i β)) * Complex.exp (τ (b β)))‖
              ≤ SmB Γ.card (n * Ω.card) D R Cc (BhB d e c0 Cs R Cc D (n * Ω.card) H T) H T M0) := by
  classical
  have hcι : Fintype.card (Fin n × Ω) = n * Ω.card := by simp
  obtain ⟨Sg, hSg, hepos, hslope, hzero⟩ :=
    prop312 b hb (fun i β => φ (cI i β)) hc hn Ω Γ hΩ hΩne
  obtain ⟨s, hsmem, hsli⟩ := exists_integral_basis Sg
  obtain ⟨γ0, hγ0card, hγ0⟩ :=
    exists_coord_inj (Sg.map (CmG b (fun i β => φ (cI i β)) Ω Γ).mulVecLin)
  have hDK' : (D : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hDK : φ ((D : ℕ) : 𝓞 K) ≠ 0 := by
    rw [map_natCast]
    exact hDK'
  obtain ⟨c0, hc01, hsieg⟩ := siegel_solution (omG n Ω) (CmG b (fun i β => φ (cI i β)) Ω Γ) Sg hSg
    ((D : ℕ) : 𝓞 K) ωI CI hωI hCI hDK s hsmem hsli γ0 hγ0
  obtain ⟨Cs, hCsdef⟩ : ∃ Cs : ℝ, Cs = 1 + ∑ j, ∑ a, house (φ (s j a)) := ⟨_, rfl⟩
  have hsum0 : 0 ≤ ∑ j, ∑ a, house (φ (s j a)) :=
    Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun a _ => house_nonneg _))
  have hCs1 : 1 ≤ Cs := by
    rw [hCsdef]
    linarith
  have hCs0 : 0 ≤ Cs := by linarith
  have hCc0 : 0 ≤ Cc := by linarith
  have hR0 : 0 ≤ R := by linarith
  have hD1' : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
  have hCs : ∀ j a, house (φ (s j a)) ≤ Cs := by
    intro j a
    have h1 : house (φ (s j a)) ≤ ∑ a, house (φ (s j a)) :=
      Finset.single_le_sum (f := fun a => house (φ (s j a))) (fun a _ => house_nonneg _)
        (Finset.mem_univ a)
    have h2 : ∑ a, house (φ (s j a)) ≤ ∑ j, ∑ a, house (φ (s j a)) :=
      Finset.single_le_sum (f := fun j => ∑ a, house (φ (s j a)))
        (fun j _ => Finset.sum_nonneg (fun a _ => house_nonneg _)) (Finset.mem_univ j)
    rw [hCsdef]
    linarith
  have hDh : house (φ ((D : ℕ) : 𝓞 K)) ≤ (D : ℝ) := by
    rw [map_natCast, house_natCast']
  refine ⟨finrank K Sg, finrank K (Sg.map (CmG b (fun i β => φ (cI i β)) Ω Γ).mulVecLin), c0, Cs,
    hepos, ?_, ?_, hc01, hCs1, ?_⟩
  · rw [← hcι]
    exact hslope
  · have h := Submodule.finrank_le Sg
    rw [Module.finrank_fintype_fun_eq_card, hcι] at h
    exact h
  · intro H T M0 ε hε hT hpq hTμ hindep hM0 hHM
    have hA : ∀ r c, house (φ (sMat ((D : ℕ) : 𝓞 K) ωI CI s H T γ0 r c))
        ≤ 2 ^ T * (D : ℝ) ^ H * (((n * Ω.card : ℕ) : ℝ) * (Cc * Cs * R ^ T)) := by
      intro r c
      rw [← hcι]
      exact house_sMat_le ((D : ℕ) : 𝓞 K) ωI CI s H T γ0 (D : ℝ) Cc Cs R hD1' hDh hCc0 hCs0
        hCcb hCs hRω hR1 r c
    have hι1 : (1 : ℝ) ≤ ((n * Ω.card : ℕ) : ℝ) := by
      have h : 1 ≤ n * Ω.card := Nat.mul_pos hn (Finset.card_pos.mpr hΩne)
      exact_mod_cast h
    have hA1 : (1 : ℝ) ≤ 2 ^ T * (D : ℝ) ^ H * (((n * Ω.card : ℕ) : ℝ) * (Cc * Cs * R ^ T)) := by
      have h1 : (1 : ℝ) ≤ 2 ^ T := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ (D : ℝ) ^ H := one_le_pow₀ hD1'
      have h3 : (1 : ℝ) ≤ R ^ T := one_le_pow₀ hR1
      have h4 : (1 : ℝ) ≤ Cc * Cs := one_le_mul_of_one_le_of_one_le hCc1 hCs1
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2)
        (one_le_mul_of_one_le_of_one_le hι1 (one_le_mul_of_one_le_of_one_le h4 h3))
    obtain ⟨ξ, hξb, hPne, hrows⟩ := hsieg H T
      (2 ^ T * (D : ℝ) ^ H * (((n * Ω.card : ℕ) : ℝ) * (Cc * Cs * R ^ T)))
      (by rw [hγ0card]; exact Nat.mul_pos hepos hT) (by rw [hγ0card]; exact hpq) hA1 hA
    rw [hγ0card] at hξb
    have hξB0 : 0 ≤ c0 * (c0 * ((finrank K Sg * (H + 1) : ℕ) : ℝ) *
        (2 ^ T * (D : ℝ) ^ H * (((n * Ω.card : ℕ) : ℝ) * (Cc * Cs * R ^ T))))
        ^ (((finrank K (Sg.map (CmG b (fun i β => φ (cI i β)) Ω Γ).mulVecLin) * T : ℕ) : ℝ)
          / (((finrank K Sg * (H + 1) : ℕ) : ℝ)
            - ((finrank K (Sg.map (CmG b (fun i β => φ (cI i β)) Ω Γ).mulVecLin) * T : ℕ) : ℝ))) :=
      mul_nonneg (by linarith) (Real.rpow_nonneg
        (mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by linarith)) _)
    have hgb : ∀ a k, house (φ (gOf s H ξ a k))
        ≤ BhB (finrank K Sg) (finrank K (Sg.map (CmG b (fun i β => φ (cI i β)) Ω Γ).mulVecLin))
          c0 Cs R Cc D (n * Ω.card) H T :=
      house_gOf_le s H ξ Cs _ hCs0 hξB0 hCs hξb
    have hBh0 : 0 ≤ BhB (finrank K Sg)
        (finrank K (Sg.map (CmG b (fun i β => φ (cI i β)) Ω Γ).mulVecLin))
          c0 Cs R Cc D (n * Ω.card) H T :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hCs0 hξB0)
    have hsp := hzero (polyOf φ (gOf s H ξ) H) H (natDegree_polyOf_le φ _ H) hPne T hrows hindep
      ε hε hTμ 1 one_ne_zero M0 hM0
    have homG : ∀ a, house (omG n Ω a) ≤ R := by
      intro a
      have e : omG n Ω a = φ (ωI a) / (D : K) := by
        rw [hωI, map_natCast]
        rw [mul_div_cancel_left₀ _ hDK']
      rw [e]
      exact (house_div_natCast_le _ D (by omega)).trans (hRω a)
    refine ⟨fun m i => qI ((D : ℕ) : 𝓞 K) ωI (gOf s H ξ) H (m : ℕ) i, ?_, ?_, ?_⟩
    · intro u hu
      exact span_qI φ ((D : ℕ) : 𝓞 K) hDK ωI hωI (gOf s H ξ) H (gOf_zero s H ξ) M0 hsp u hu
    · intro m i
      have h := house_qI_le ((D : ℕ) : 𝓞 K) ωI (gOf s H ξ) H (D : ℝ) R _ (by linarith) hR0 hDh hRω
        hgb (m : ℕ) i
      refine h.trans ?_
      have hpow : ((D : ℝ) + R) ^ (m : ℕ) ≤ ((D : ℝ) + R) ^ M0 :=
        pow_le_pow_right₀ (by linarith) m.isLt.le
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hpow hBh0) (Nat.cast_nonneg _))
        (by positivity)) (Nat.cast_nonneg _)
    · intro τ m
      have h := forms_qI_le τ b cI Ω Γ hΩ D hD1 ωI hωI (gOf s H ξ) H (gOf_zero s H ξ) T M0 (m : ℕ)
        m.isLt.le hHM hrows R Cc _ hR0 hCc0 hBh0
        (fun a => (norm_embedding_le_house _ τ).trans (homG a))
        (fun A => (norm_embedding_le_house _ τ).trans (hRA A))
        (fun A a => by
          rw [← hCI]
          exact (norm_embedding_le_house _ τ).trans (hCcb A a))
        (fun a k => (norm_embedding_le_house _ τ).trans (hgb a k))
      rw [hcι] at h
      exact h

end ExpAlpha
