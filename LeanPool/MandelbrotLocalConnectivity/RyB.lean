/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RyA
public import LeanPool.MandelbrotLocalConnectivity.BvA

/-! # The paths `σ` of `Rz.Arms`, II: for `Side₀`

* `hs_sub`: the set `Hs` is in the set of `σ_pth`;
* `sig_side`: **the paths `σ` with `σ_pth`, `σ_bdd`**, one bound for all depths `j`, and their
  form: a path in the disk of the bush from the ring (moved by the integer `k j κ`) to the ring of
  the hole `κ`, then a path in the thin collar of the bush `κ` of the next level.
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

lemma hs_sub {c : ℂ} {n : ℕ → ℕ} {l : ℕ} {s Λ R δ₀ c₁ : ℝ} {φ Θ : ℕ → ℕ → ℂ → ℂ}
    (S' : Side₀ c n l s (1 + s / 2) Λ R δ₀ φ) (X : Exs c n φ Θ) (hn : ∀ N, 0 < n N)
    (s0 : 0 < s) (hΛ : Λ = (1 + 2 * s) / (1 + s))
    (hρ : ∀ j κ, S'.ρ j κ = c₁ * diam (Bs c n (l * j + 1) κ)) (j κ : ℕ) {yO : ℝ}
    (hO : Real.exp (2 * π * yO) ≤ (1 + s) * (1 + s / 2)) :
    Hs c n φ (1 + s / 2) c₁ (l * j) κ yO ⊆
      {z |
        Λ * ‖S'.χ j (κ % n (l * j)) z‖ < 1 + s / 2 ∧
          ∀ κ' ∈ Icc 1 (n (l * j + 1)),
            κ' % n (l * j) = κ % n (l * j) → S'.ρ j κ' / (1 + s / 2) < ‖z - pt c κ'‖} :=
  by
  subst hΛ
  rintro z ⟨h1, h2⟩
  refine ⟨?_, fun κ' hκ' h => by rw [hρ]; exact h2 κ' hκ' h⟩
  refine
    (S'.low_iff (Nat.mod_lt κ (hn (l * j))) (X.ext (l * j) (κ % n (l * j))) s0 (by linarith)
          (by linarith)).2
      fun h3 => ?_
  rw [← dn_congr X (Nat.mod_mod κ (n (l * j)))] at h1
  exact ((mem_ext (X.ext _ _)).1 h1 h3).trans_le hO

variable {K : ℝ} {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y y' : ℕ → ℂ}
  {pr : ℕ → ℕ → ℕ} {τ e x a : ℕ → ℕ → ℝ} (F : Fam K b c n t t' ρ y)
include F

/-- **the paths `σ`** -/
theorem sig_side {θ C C₀ : ℝ} (hθ : 0 < θ) :
    ∃ s₁ : ℝ,
      0 < s₁ ∧
        ∀ s,
          0 < s →
            s ≤ s₁ →
              ∃ y₂ s₀ c₂ : ℝ,
                y₂ ∈ Ioo 0 θ ∧
                  0 < s₀ ∧
                    s₀ < 1 / (2 * K) ∧
                      0 < c₂ ∧
                        ∀ c₁,
                          0 < c₁ →
                            c₁ ≤ c₂ →
                              ∀ kb : ℝ,
                                ∃ Cb : ℝ,
                                  ∀ φ Θ : ℕ → ℕ → ℂ → ℂ,
                                    Exs c n φ Θ →
                                      ∀ (W : Tw K θ C c n y pr a φ) (B₀ : ℕ → ℂ → ℂ),
                                        W.Zr B₀ C₀ →
                                          W.Good →
                                            W.ZOn B₀ →
                                              ∀ (l : ℕ) (Λ R δ₀ : ℝ)
                                                (S' : Side₀ c n l s (1 + s / 2) Λ R δ₀ φ),
                                                Λ = (1 + 2 * s) / (1 + s) →
                                                  (∀ j κ,
                                                      S'.ρ j κ =
                                                        c₁ * diam (Bs c n (l * j + 1) κ)) →
                                                    ∀ k : ℕ → ℕ → ℤ,
                                                      (∀ j,
                                                          ∀ κ ∈ Icc 1 (n (l * j + 1)),
                                                            |(k j κ : ℝ)| ≤ kb) →
                                                        ∃ σ : ℕ → ℕ → ℝ → ℂ,
                                                          (∀ j,
                                                              ∀ κ ∈ Icc 1 (n (l * j + 1)),
                                                                Pth
                                                                  {z |
                                                                    Λ *
                                                                          ‖S'.χ j
                                                                              (κ %
                                                                                n (l * j))
                                                                              z‖ <
                                                                        1 + s / 2 ∧
                                                                      ∀
                                                                        κ' ∈
                                                                          Icc 1
                                                                            (n (l * j + 1)),
                                                                        κ' % n (l * j) =
                                                                            κ % n (l * j) →
                                                                          S'.ρ j κ' /
                                                                              (1 + s / 2) <
                                                                            ‖z - pt c κ'‖}
                                                                  ((S'.χ j
                                                                        (κ %
                                                                          n (l * j))).symm
                                                                    (1 / Λ))
                                                                  (pt c κ + S'.ρ j κ)
                                                                  (σ j κ)) ∧
                                                            (∀ j,
                                                                ∀ i < n (l * j),
                                                                  Bdd
                                                                    {z |
                                                                      Λ * ‖S'.χ j i z‖ <
                                                                          1 + s / 2 ∧
                                                                        ∀
                                                                          κ ∈
                                                                            Icc 1
                                                                              (n
                                                                                (l * j +
                                                                                  1)),
                                                                          κ % n (l * j) =
                                                                              i →
                                                                            S'.ρ j κ /
                                                                                (1 +
                                                                                  s / 2) <
                                                                              ‖z - pt c κ‖}
                                                                    ((S'.χ j i).symm
                                                                      (1 / Λ))
                                                                    Cb
                                                                    {κ |
                                                                      κ ∈
                                                                          Icc 1
                                                                            (n
                                                                              (l * j + 1)) ∧
                                                                        κ % n (l * j) = i}
                                                                    (σ j)) ∧
                                                              ∀ j,
                                                                ∀ κ ∈ Icc 1 (n (l * j + 1)),
                                                                  ∃ γ g' : ℝ → ℂ,
                                                                    Pth (ball 0 1)
                                                                        (W.bk B₀ (l * j) κ
                                                                          (yh (1 + s) * I +
                                                                            k j κ))
                                                                        (W.T (l * j) κ
                                                                          (y₂ * I))
                                                                        γ ∧
                                                                      Pth
                                                                          (D
                                                                              (Bs c n
                                                                                (l * j + 1)
                                                                                κ)
                                                                              (W.PX
                                                                                (l * j + 1)
                                                                                κ)
                                                                              s₀ \
                                                                            {pt c κ})
                                                                          (Px
                                                                            (φ (l * j + 1)
                                                                              κ)
                                                                            (y₂ * I))
                                                                          (pt c κ +
                                                                            S'.ρ j κ)
                                                                          g' ∧
                                                                        (∀
                                                                            v ∈
                                                                              Icc (0 : ℝ) 1,
                                                                            pt c κ +
                                                                                (1 - v :
                                                                                    ℝ) *
                                                                                  S'.ρ j κ ∈
                                                                              D
                                                                                (Bs c n
                                                                                  (l * j +
                                                                                    1)
                                                                                  κ)
                                                                                (W.PX
                                                                                  (l * j +
                                                                                    1)
                                                                                  κ)
                                                                                s₀) ∧
                                                                          σ j κ =
                                                                            cat
                                                                              (W.pj (l * j)
                                                                                  κ ∘
                                                                                γ)
                                                                              g' :=
  by
  refine ⟨min 1 (θ / 2), lt_min one_pos (half_pos hθ), fun s s0 hs => ?_⟩
  have s1 : s ≤ 1 := hs.trans (min_le_left _ _)
  have s2 : s ≤ θ / 2 := hs.trans (min_le_right _ _)
  have r1 : 1 < 1 + s / 2 := by linarith
  have w1 : 1 < (1 + s) * (1 + s / 2) := by nlinarith
  have w2 : 1 + s < (1 + s) * (1 + s / 2) := by nlinarith
  have hyO : yh ((1 + s) * (1 + s / 2)) ≤ θ := (yh_le w1.le).trans (by nlinarith)
  obtain ⟨y₂, s₀, c₂, v1, v2, v3, v4, H⟩ :=
    sig_ex F (C := C) (C₀ := C₀) (pr := pr) (a := a) hθ (yh_pos (by linarith : 1 < 1 + s))
      (yh_lt (by linarith) w2) hyO r1
  refine ⟨y₂, s₀, c₂, v1, v2, v3, v4, fun c₁ c10 hc kb => ?_⟩
  obtain ⟨Cb, hCb⟩ := H c₁ c10 hc kb
  refine ⟨Cb, fun φ Θ X W B₀ Z gd zo l Λ R δ₀ S' hΛ hρ k hk => ?_⟩
  have sub := fun j κ =>
    hs_sub S' X F.pos s0 hΛ hρ j κ (yO := yh ((1 + s) * (1 + s / 2)))
      (yh_exp (by linarith)).le
  choose! γ g' q1 q2 q3 q4 q5 using fun j κ (hκ : κ ∈ Icc 1 (n (l * j + 1))) =>
    hCb φ Θ X W B₀ Z gd zo (l * j) κ hκ (k j κ) (hk j κ hκ) _ (sub j κ)
  have st :
    ∀ j κ, (S'.χ j (κ % n (l * j))).symm (1 / Λ) = Px (φ (l * j) κ) (yh (1 + s) * I) :=
    fun j κ =>
    by
    rw [px_yh' _ (by linarith), ←
      chi_symm S' X F.pos s0 j κ rfl (div_le_self (by linarith) r1.le)]
    congr 1; rw [hΛ]; push_cast; rw [one_div_div]
  have L1 : 1 ≤ Λ := by rw [hΛ, le_div_iff₀ (by linarith)]; linarith
  simp only [← st, ← hρ] at q2 q3 q4
  refine
    ⟨fun j κ => cat (W.pj (l * j) κ ∘ γ j κ) (g' j κ), q4, fun j i hi => ?_, fun j κ hκ =>
      ⟨γ j κ, g' j κ, q1 j κ hκ, q2 j κ hκ, q3 j κ hκ, rfl⟩⟩
  obtain ⟨o1, o2, o3⟩ := S'.sig_set (fun k => ⟨F.dvd k, F.pos k⟩) r1 L1 hi rfl
  obtain ⟨i', i1, i2, i3⟩ := F.rep (l * j) i
  rw [Nat.mod_eq_of_lt hi] at i3
  have p0 := q4 j i' ⟨i1, i2.trans (Nat.le_of_dvd (F.pos _) (F.dvd _))⟩
  rw [i3] at p0
  refine bdd_of o1 o2 o3 (by have := p0.2.1 i0; rwa [p0.2.2.1] at this) fun κ hκ => ?_
  obtain ⟨hκ, rfl⟩ := hκ
  exact ⟨q5 j κ hκ, (q4 j κ hκ).2.2.1⟩

end MLC.Bus
