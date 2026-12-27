/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.BvA

/-! # The arms `e` of `Rz.Arms`

`exists_arms_e`: the arms from the base points to the marks, with the fields `e_pth`, `e_zero`,
`L`. At depth `0` the arm is given by `e_zero`; at the other depths it is the path `Tw.up` in the
disk of the bush. In each case it has the class of `Tw.up` to the point `yh (1 + 2 s) i + k` of
the exterior ring, with a bounded integer `k`.
-/

public section

open Set Filter Topology Metric Complex
open scoped Real
open MLC.ArmLoop hiding cat
open MLC.Funnel MLC.Cusp MLC.CoverFacts MLC.Pt MLC.Rd MLC.PBw MLC.Re MLC.Fl
open MLC.HC MLC.FinOrb MLC.LitRen
open MLC.Nc (Chain)

noncomputable section
namespace MLC.Bus

variable {K θ C : ℝ} {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ}
  {pr : ℕ → ℕ → ℕ} {a : ℕ → ℕ → ℝ} {φ Θ : ℕ → ℕ → ℂ → ℂ}

/-- the points of the bush are inside the mark -/
lemma off_bush {l : ℕ} {s Λ R δ₀ : ℝ} (S' : Side₀ c n l s (1 + s / 2) Λ R δ₀ φ)
    (X : Exs c n φ Θ) (s0 : 0 < s) {j i i' : ℕ} (hi : i < n (l * j))
    (h : i' % n (l * j) = i % n (l * j)) {z : ℂ} (hz : 1 ≤ ‖S'.χ j i z‖) :
    z ∉ Bs c n (l * j) i' :=
  by
  have M0 : 0 < 1 + 2 * s := by linarith
  have nw : ‖((1 + 2 * s : ℝ) : ℂ) * S'.χ j i z‖ = (1 + 2 * s) * ‖S'.χ j i z‖ := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg M0.le]
  have h1 : 1 + 2 * s ≤ (1 + 2 * s) * ‖S'.χ j i z‖ := le_mul_of_one_le_right M0.le hz
  have h2 :=
    S'.ext j i hi (((1 + 2 * s : ℝ) : ℂ) * S'.χ j i z)
      (by rw [nw]; refine le_trans ?_ h1; rw [div_le_iff₀ (by linarith)]; nlinarith)
  rw [mul_div_cancel_left₀ _ (ofReal_ne_zero.2 M0.ne')] at h2
  rw [← (S'.χ j i).injective h2, Fam.congr h]
  exact (X.ext _ _).φ_notMem _ (by rw [nw]; linarith)

/-- **the arms** -/
theorem exists_arms_e (F : Fam K b c n t t' ρ y) (hθ : 0 < θ) {s : ℝ} (s0 : 0 < s)
    (hs : yh (1 + 2 * s) < θ) {l : ℕ} {Λ R δ₀ : ℝ} (hδ : 0 < δ₀) (X : Exs c n φ Θ)
    (W : Tw K θ C c n y pr a φ) {B₀ : ℕ → ℂ → ℂ} {C₀ : ℝ} (Z : W.Zr B₀ C₀)
    (hk : ∀ δ₀ > 0, ∀ κ ∈ Icc 1 (n 1), ∀ z ∈ S θ, ∀ ω₁ : ℝ → ℂ, Pth (Bs c n 0 1)ᶜ (far c (Rz.stt a
        δ₀ 0 1)) (Px (φ 0 1) z) ω₁ →
      ∃ k : ℤ, Lnd (Orb c)ᶜ (cat (Re.rev (Rz.rr c n y a δ₀ 0 κ)) (cat (fun v => far c (Rz.sgm
          (Rz.stt a δ₀ 0 κ) (Rz.stt a δ₀ 0 1) v)) ω₁)) (W.up B₀ 0 κ (z + k)))
    (S' : Side₀ c n l s (1 + s / 2) Λ R δ₀ φ) (ω₁ : ℝ → ℂ) (hω : Pth ({z | 1 ≤ ‖S'.χ 0 0 z‖}
        \ Orb c) (far c (Rz.stt a δ₀ (l * 0) 1)) ((S'.χ 0 0).symm 1) ω₁) :
    ∃ (k : ℕ → ℕ → ℤ) (kb : ℝ) (e₁ : ℕ → ℕ → ℝ → ℂ), (∀ j, ∀ κ ∈ Icc 1 (n (l * j + 1)),
        |(k j κ : ℝ)| ≤ kb) ∧ (∀ j κ, k (j + 1) κ = 0) ∧
      (∀ j, ∀ κ ∈ Icc 1 (n (l * j + 1)), Lnd (Orb c)ᶜ (e₁ j κ) (W.up B₀ (l * j) κ (yh (1 + 2 * s)
          * I + k j κ))) ∧
      (∀ j, ∀ κ ∈ Icc 1 (n (l * j + 1)), Pth (Orb c)ᶜ (Rz.al c n y (l * j) κ) ((S'.χ j (κ % n (l *
          j))).symm 1) (e₁ j κ)) ∧
      (∀ κ ∈ Icc 1 (n 1), e₁ 0 κ = cat (Re.rev (Rz.rr c n y a δ₀ 0 κ)) (cat (fun v => far c
          (Rz.sgm (Rz.stt a δ₀ 0 κ) (Rz.stt a δ₀ 0 1) v)) ω₁)) ∧
      ∀ j N, l * j = N + 1 → ∀ κ ∈ Icc 1 (n (l * j + 1)), ∀ κ' ∈ Icc 1 (n (l * j + 1)),
          κ % n (l * j) = κ' % n (l * j) → Lnd (Orb c)ᶜ (cat (Rz.dd' c n y pr a N κ) (e₁ j κ))
          (cat (Rz.dd' c n y pr a N κ') (e₁ j κ')) := by
  have M1 : 1 < 1 + 2 * s := by linarith
  have M0 : 0 < 1 + 2 * s := by linarith
  have hyh : yh (1 + 2 * s) ∈ Ioo 0 θ := ⟨yh_pos M1, hs⟩
  have hw : (1 + s) / (1 + s / 2) ≤ 1 + 2 * s := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have n0 : n 0 = 1 := (F.chain 1 le_rfl).zero
  -- the marks
  have mark : ∀ j κ κ' : ℕ, κ' % n (l * j) = κ % n (l * j) → ∀ m : ℤ, Px (φ (l * j) κ')
      (yh (1 + 2 * s) * I + m) = (S'.χ j (κ % n (l * j))).symm 1 := fun j κ κ' h m => by
    have h1 := chi_symm S' X F.pos s0 j κ h hw
    rw [div_self M0.ne', ofReal_one] at h1
    rw [h1, px_yh _ M0]
  -- the depth `0`
  have hω' : Pth (Bs c n 0 1)ᶜ (far c (Rz.stt a δ₀ 0 1)) (Px (φ 0 1) (yh (1 + 2 * s) * I)) ω₁ := by
    have e1 : Px (φ 0 1) (yh (1 + 2 * s) * I) = (S'.χ 0 0).symm 1 := by
      have h1 := mark 0 0 1 (by change 1 % n 0 = 0 % n 0; rw [n0]) 0
      rw [Int.cast_zero, add_zero, Nat.zero_mod] at h1; exact h1
    rw [e1]
    refine Rz.pth_mono hω fun z hz => ?_
    exact off_bush S' X s0 (j := 0) (i := 0) (i' := 1) (F.pos _)
        (by change 1 % n 0 = 0 % n 0; rw [n0]) hz.1
  have hk' : ∀ κ, ∃ k : ℤ, κ ∈ Icc 1 (n 1) → Lnd (Orb c)ᶜ (cat (Re.rev (Rz.rr c n y a δ₀ 0 κ))
      (cat (fun v => far c (Rz.sgm (Rz.stt a δ₀ 0 κ) (Rz.stt a δ₀ 0 1) v)) ω₁)) (W.up B₀ 0 κ (yh
      (1 + 2 * s) * I + k)) := fun κ => by
    by_cases h : κ ∈ Icc 1 (n 1)
    · obtain ⟨k, h1⟩ := hk δ₀ hδ κ h _ (by simpa using yh_mem hyh 0) ω₁ hω'
      exact ⟨k, fun _ => h1⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose k₀ hk₀ using hk'
  obtain ⟨kb, hkb⟩ := ((finite_Icc 1 (n 1)).image fun κ => |(k₀ κ : ℝ)|).bddAbove
  obtain ⟨k, k1, k2⟩ : ∃ k : ℕ → ℕ → ℤ, (∀ κ, k 0 κ = k₀ κ) ∧ ∀ j κ, k (j + 1) κ = 0 :=
      ⟨fun j κ => if j = 0 then k₀ κ else 0, fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨e₁, a1, a2⟩ : ∃ e₁ : ℕ → ℕ → ℝ → ℂ, (∀ κ, e₁ 0 κ = cat (Re.rev (Rz.rr c n y a δ₀ 0 κ))
      (cat (fun v => far c (Rz.sgm (Rz.stt a δ₀ 0 κ) (Rz.stt a δ₀ 0 1) v)) ω₁)) ∧
      ∀ j, j ≠ 0 → ∀ κ, e₁ j κ = W.up B₀ (l * j) κ (yh (1 + 2 * s) * I + k j κ) :=
    ⟨fun j κ => if j = 0 then cat (Re.rev (Rz.rr c n y a δ₀ 0 κ)) (cat (fun v => far c (Rz.sgm
        (Rz.stt a δ₀ 0 κ) (Rz.stt a δ₀ 0 1) v)) ω₁) else W.up B₀ (l * j) κ (yh (1 + 2 * s)
        * I + k j κ), fun _ => ite_eq_left rfl, fun j hj _ => ite_eq_right hj⟩
  have up : ∀ j, ∀ κ ∈ Icc 1 (n (l * j + 1)), Pth (Orb c)ᶜ (Rz.al c n y (l * j) κ)
      ((S'.χ j (κ % n (l * j))).symm 1) (W.up B₀ (l * j) κ (yh (1 + 2 * s) * I + k j κ)) :=
      fun j κ hκ => by
    have h1 := W.up_pth F Z hθ hκ (yh_mem hyh (k j κ))
    rwa [mark j κ _ (Rz.ptl_mod hκ.1)] at h1
  have cl : ∀ j, ∀ κ ∈ Icc 1 (n (l * j + 1)), Lnd (Orb c)ᶜ (e₁ j κ) (W.up B₀ (l * j)
      κ (yh (1 + 2 * s) * I + k j κ)) := fun j κ hκ => by
    rcases eq_or_ne j 0 with rfl | hj
    · rw [a1, k1]; exact hk₀ κ hκ
    · rw [a2 j hj]; exact Rz.p_refl (up j κ hκ)
  refine ⟨k, max kb 0, e₁, fun j κ hκ => ?_, k2, cl, fun j κ hκ => Rz.p_end (up j κ hκ)
      (cl j κ hκ).symm, fun κ _ => a1 κ, fun j N hN κ hκ κ' hκ' h => ?_⟩
  · rcases j with _ | j
    · rw [k1]; exact (hkb (mem_image_of_mem _ hκ)).trans (le_max_left _ _)
    · rw [k2]; simp
  · have hj : j ≠ 0 := fun h0 => by rw [h0, mul_zero] at hN; omega
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [a2 _ hj, a2 _ hj, k2, k2]
    rw [hN] at hκ hκ' h ⊢
    exact W.cls_L Z hθ F hκ hκ' h (yh_mem hyh 0)

end MLC.Bus
