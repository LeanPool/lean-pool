/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Prop3_8.ChoiceCases

/-! # Horizontal bounds for a single choice step -/

@[expose] public section

noncomputable section


namespace Halving
namespace Prop38

open Finset Process SlopeTree TreeInput Packing

open Classical in
theorem horizontal_bounds_step
    (hd : dExp < 1)
    (hnextS : NextSegStmt)
    (hrposS : RposStmt)
    (hnearS : NearStmt)
    (hdepth : DepthStmt)
    (hd0 : 0 < dExp)
    (hβ0 : 0 < 1 - dExp)
    (hβ2 : (1 - dExp) ^ 2 ≤ (1 - dExp) / 2)
    {lam0 α γ g0 g1 Λ₀ : ℝ}
    {r0 : ℕ}
    (hlam0 : 0 < lam0)
    (hlam01 : lam0 < 1)
    (hα : 0 < α)
    (hα12 : α ≤ 1 / 2)
    (hg0 : 0 < g0)
    (hg1 : 0 < g1)
    (hΛ₀1 : 1 ≤ Λ₀)
    {ct Cs : ℝ}
    (hct : ct = -Real.logb 2 (1 - lam0))
    (hct0 : 0 < ct)
    (hCs : Cs = 1 / ct + 3)
    (hCs0 : 0 < Cs)
    {c2 c3 αE γE C12 : ℝ}
    (hc2 : 0 < c2)
    (hc3 : 0 < c3)
    (hαE : 0 < αE)
    (hC12 : 1 ≤ C12)
    (hGP : ∀ (M : TreeModel) (σ : SegPar), σ.lam0 = lam0 → σ.α = α → σ.γ = γ → σ.r0 = r0 →
      Lemma63.HypGoodPos (treeInput M σ) αE γE)
    (hpaths : ∀ (M : TreeModel) (σ : SegPar) (π : Proc M.N M.Φ (ℕ × ℤ)), π.toInput = treeInput M σ →
      Lemma61.pathsEq53 π.x π.y π.r C12)
    {Cc : ℝ}
    (hC7 : 7 ≤ Cc)
    (hCc0 : 0 < Cc)
    (hCbig : 1 ≤ c3 / 2 * Cc - dExp)
    {ζ η1 τ : ℝ}
    (hη1a : η1 ≤ (1 - dExp) * g0 / 12)
    (hη1b : η1 ≤ 1 / 4)
    (hτ : τ = η1 / 9)
    (hζ0 : 0 < ζ)
    (hτ0 : 0 < τ)
    {Cv' : ℝ}
    (hCv' : Cv' = (1 + 2 / (1 - dExp)) * (1 + 2 * Cs) * (Cc + 1))
    (hCv'0 : 0 < Cv')
    {ν Λ : ℝ}
    (hν_def : ν = Prop71.nu α g1)
    (hν : 0 < ν)
    {B K : ℕ}
    (hΛ : Λ = Λ₀ + ν + Cc + 1)
    {θA θκ θx : ℝ}
    (hθA : θA = τ / (6 * (1 + Cc) * (1 + Cs)))
    (hθκ : θκ = τ * (Cc - 1) / (3 * c3 * Cc * (1 + Cc) * (1 + Cs)))
    (hθx : θx = ζ / (36 * (1 + Cc) * (1 + Cs)))
    {Jx : ℕ}
    {A κ κx : ℝ}
    (hkA : 576 * (2 / A) * (1 + Real.logb 2 (1 / (2 / A))) ≤ θA)
    (hkκ : 576 * κ * (1 + Real.logb 2 (1 / κ)) ≤ θκ)
    (hkx : 576 * κx * (1 + Real.logb 2 (1 / κx)) ≤ θx)
    (hJxA : 32 / (2 : ℝ) ^ Jx ≤ θA)
    (hJxκ : 32 / (2 : ℝ) ^ Jx ≤ θκ)
    (hJxx : 32 / (2 : ℝ) ^ Jx ≤ θx)
    (hA4 : 4 ≤ A)
    {b0 : ℕ}
    (hb0 : 4 * A ≤ (2 : ℝ) ^ b0)
    (hb1 : 1 ≤ b0)
    (hκ0 : 0 < κ)
    (hκ1 : κ ≤ 1 / 2)
    (hκx0 : 0 < κx)
    (hκx1 : κx ≤ 1 / 2)
    {ε71 CB : ℝ}
    (hε71 : ε71 = ζ / (6 * Cc * (1 + Cs)))
    (hCB : 0 ≤ CB)
    {D0 : ℝ}
    (hD0 : ∀ {N : ℕ} {Φ : Type} [Fintype Φ] {C : Type} [DecidableEq C] (π : Proc N Φ C) (hH : π.Hyp)
      (α : ℝ), π.A = A → π.κ = κ → π.Cc = Cc → Lemma63.HypGoodPos π.toInput α γE →
      (∀ (l : ℕ) (g : Φ), D0 ≤ π.Dsc l g) → Lemma63.HypDisp π hH α)
    {δ : ℝ}
    (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1)
    (hδν : δ ≤ ν)
    (hδb : δ ≤ ct / (4 * c2 * Cc))
    (hδc : δ ≤ τ * αE * ct / (12 * c3 * Cc * Cv'))
    (hδd : δ ≤ ζ * ν / (18 * Cc * Cv'))
    (hCsCcδ : Cs * Cc * δ ≤ (1 - dExp) ^ 2 / 48)
    {R : ℕ}
    (hR1 : 1 ≤ R)
    (hu5 : 2 * Cc * CB * Cs / R ≤ ζ / 6)
    {ρD ϑ q : ℝ}
    (hρD0 : 0 < ρD)
    (hρDδ : ρD ≤ δ)
    (hϑ0 : 0 < ϑ)
    (hϑ1 : ϑ ≤ (1 - dExp) ^ 2 / 48)
    (hϑ2 : ϑ ≤ η1 * ρD / 2)
    (hq1q : 1 / q = dExp - ϑ)
    (hq1 : 1 / dExp < q)
    {Cq Cv C8 c5 : ℝ}
    (hCq : 0 < Cq)
    (hCv : 0 < Cv)
    (hC8 : 0 < C8)
    (hRd : ∀ (M : TreeModel) (σ : SegPar) (π : Proc M.N M.Φ (ℕ × ℤ)), π.toInput = treeInput M σ →
        π.Hyp →
      ∃ R : π.model.RData q Cq Cv C8, R.rr = π.rr)
    (hc5 : 0 ≤ c5)
    (hL62 : ∀ (M : TreeModel) (σ : SegPar) (π : Proc M.N M.Φ (ℕ × ℤ)), π.toInput =
        treeInput M σ → π.Hyp →
      Lemma63.HypL62 π q c2 c3 c5 αE)
    {s : ℝ}
    (hs0 : 0 ≤ s)
    (hs1 : (2 : ℝ) ^ (-s) ≤ g0 * ρD / (48 * (1 + Cs) * δ))
    (hs2 : (2 : ℝ) ^ (-s) ≤ τ * ρD / 144)
    {Lc EB Q1 c'' : ℝ}
    (hLc : Lc = Real.logb 2 Cq / q + Real.logb 2 Cv + Real.logb 2 C8)
    (hEB : EB = |Real.logb 2 Cq| / q + |Real.logb 2 Cv| + |Real.logb 2 C8|)
    (hQ1 : Q1 = (1 / q) * Real.logb 2 (max Cq 1) + c5)
    (hQ10 : 0 ≤ Q1)
    (hc'' : c'' = 24 * c3 * Cc * δ / (αE * ct))
    {kν : ℕ}
    (hkν : (2 : ℝ) ^ (-(kν : ℝ)) ≤ ζ / (18 * Cc * Cs))
    (hKr : (0 : ℝ) < K)
    (kK1 : 96 * Cs * ((b0 : ℝ) + 1) ≤ (1 - dExp) ^ 2 * K)
    (kK2 : 48 * Cs * |Lc| ≤ (1 - dExp) ^ 2 * K)
    (kK3 : (Real.logb 2 12 + 2 * (b0 : ℝ)) * Cs ≤ τ * ρD * K)
    (kK4 : EB * Cs ≤ τ * ρD * K)
    (kK5 : (2 + 2 * Real.logb 2 C12) * Cs ≤ τ * ρD * K)
    (kK6 : Q1 * Cs ≤ τ * ρD * K)
    (kK7 : 2 * c3 * Cc * Cs ≤ τ / 3 * ρD * K)
    (kK8 : c'' * Cs ≤ τ / 3 * ρD * K)
    (kK9 : |Real.logb 2 Cv| * Cs ≤ τ * ρD * K)
    (kK10 : (kν : ℝ) ≤ ν / 3 * K)
    (kK11 : 12 * Cs * (1 + CB) ≤ ζ * ρD * K)
    (kK12 : D0 * 2 ^ R ≤ δ * K)
    (hP : Prop37.P71Concl α γ g1 κx A Λ ε71 r0 B CB K)
    (hδK0 : 0 < δ * K)
    (hDb : Rectangles.Dbar (δ * K) R = ρD * K)
    {ε52 η : ℝ}
    (hε520 : 0 < ε52)
    (hε52a : ε52 ≤ (1 - dExp) ^ 2 / 48)
    (hε52b : ε52 ≤ τ * ρD / 3)
    (hη0 : 0 < η)
    (hη2 : η ≤ 1 / 2)
    (hη3 : η ≤ τ * ρD / 1152)
    (hη4 : η ≤ g0 * ρD * (1 - dExp) / (384 * (1 + Cs) * δ))
    (MM : TreeModel)
    (hL1 : 1 ≤ MM.L2)
    (hLK : (K : ℝ) ≤ MM.L2)
    (hLs1 : 64 * s / (1 - dExp) ≤ MM.L2)
    (hLs2 : 144 * s / (1 - dExp) ^ 2 ≤ MM.L2)
    (hLc3 : 3 * c3 * Cc * δ * K * (1 + 4 / αE) / (2 * τ * ρD) ≤ MM.L2)
    (hLδ : δ * K / 7 ≤ MM.L2)
    (hm2 : 2 ≤ MM.F.m)
    (hNup : MM.N ≤ 2 * MM.F.m ^ 10)
    (hNlow : MM.F.m ^ 10 ≤ MM.N)
    (hbm1 : (MM.F.m : ℝ) ^ (-(dExp + 1)) ≤ MM.F.b)
    (h52m : ∀ (I : Set ℝ), I.OrdConnected → ∀ (U : Finset (Fin MM.N)) (E : Finset (ℕ × Fin MM.N)),
      (∀ f ∈ E, f ∈ MM.F.flags → MM.F.flagSlope f ∈ I ∧ f.2 ∈ U) → 0 < MM.F.prob E →
      -Real.logb 2 (MM.F.r I U) ≤ dExp * (-Real.logb 2 (MM.F.prob E)) +
        (1 - dExp) * max (-Real.logb 2 (MM.F.prob E) - MM.L2) 0 + ε52 * MM.L2)
    (hJm : MM.flagTree.E (fun f => ∑ i ∈ range (MM.stop f), MM.flagTree.J i f) ≤ MM.Θ + η * MM.L2)
    {o : ℕ}
    (ho : o < K) :
    let D := Rectangles.Dbar (δ * K) R
    let W := D * (MM.L2 / K)
    let Sel := MM.flagTree.E (MM.nsel lam0 α γ r0 K B g1 Λ₀ o)
    0 < W ∧ (1 - dExp) * (D * Sel) - (1 - dExp) * g0 / 2 * W ≤ ζ * W := by
  obtain ⟨n, hn1, hnM, hnCs⟩ := exists_n MM ⟨lam0, α, γ, r0, K, B, g1, Λ₀, o⟩ hlam0 hlam01
    (show 1 ≤ K by omega) hL1 hLK
  have : NeZero n := ⟨by omega⟩
  have hnCs' : (n : ℝ) ≤ Cs * (MM.L2 / K) := by rw [hCs, hct]; exact hnCs
  obtain ⟨ND, hND⟩ := hdepth MM A (by linarith only [hA4])
  have hL0 : 0 < MM.L2 := by linarith only [hL1]
  have hL0' : 0 ≤ MM.L2 := hL0.le
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hWeq : Rectangles.Dbar (δ * K) R * (MM.L2 / K) = ρD * MM.L2 := by rw [hDb]; field_simp
  have F1 := c_F1 hKr hL0' hδ0 hCc0 hnCs' hCsCcδ
  have F2 : 2 * ((b0 : ℝ) + 1) * n ≤ (1 - dExp) ^ 2 / 48 * MM.L2 :=
    lin_nL (by positivity) hnCs' hKr hL0' (by linarith only [kK1])
  have F3 : |Lc| * n ≤ (1 - dExp) ^ 2 / 48 * MM.L2 :=
    lin_nL (abs_nonneg _) hnCs' hKr hL0' (by linarith only [kK2])
  have F3' := c_F3' hn0 F3
  have hs3 : 3 * s ≤ (1 - dExp) ^ 2 / 48 * MM.L2 := by
    rw [div_le_iff₀ (by positivity)] at hLs2; linarith only [hLs2]
  have hs4 : 2 * s ≤ (1 - dExp) * MM.L2 / 32 := by
    rw [div_le_iff₀ (by positivity)] at hLs1; linarith only [hLs1]
  have hβL : (1 - dExp) ^ 2 / 48 * MM.L2 ≤ (1 - dExp) * MM.L2 / 96 := by
    have h1 := mul_le_mul_of_nonneg_right hβ2 hL0'; linarith only [h1]
  have hβL0 : 0 ≤ (1 - dExp) * MM.L2 := by positivity
  have hq0 : 0 < q := lt_trans (by positivity) hq1
  have hEB0 : 0 ≤ EB := by
    rw [hEB]
    exact add_nonneg (add_nonneg (div_nonneg (abs_nonneg _) hq0.le) (abs_nonneg _)) (abs_nonneg _)
  subst hct hν_def hCv' hLc hEB hQ1
  exact horizontal_bounds_inst hd hnextS hrposS hnearS MM ⟨lam0, α, γ, r0, K, B, g1, Λ₀, o⟩
    ⟨A, Cc, b0, δ * K, R, ND + Jx, κ, 0⟩ κx ND n hm2 hNup hL0
    (hpt0_of MM hm2 hNlow hbm1 (δK := δ * K) (by linarith only [hLδ]))
    hε520.le hη0.le h52m hJm (g0 := g0)
    hnM hCs0.le hnCs' hA4 hb0 hb1 hC7 hδ0 rfl hR1 (show ND ≤ ND + Jx by omega) hκ0 hκ1 hκx0 hκx1
    (fun ω hH l g => hND _ _ rfl rfl hb1 hH l g) hq1 hCq hCv hC8
        (fun ω hH => hRd MM _ _ rfl hH) hC12
    (fun ω => hpaths MM _ _ rfl) hc2 hc3 hc5 hαE (fun ω hH => hL62 MM _ _ rfl hH)
    (fun ω hH => hD0 (C := ℕ × ℤ) _ hH αE rfl rfl rfl (hGP MM _ rfl rfl rfl rfl)
      (Dsc_ge _ hδK0 kK12))
    (Λ := Λ) (ε71 := ε71) (CB := CB) ho hα (by linarith only [hα12]) hg1 (zero_le_one.trans hΛ₀1)
    (mul_le_mul_of_nonneg_right hδν hKr.le) (c_hΛ0 hΛ hν hCc0) (c_hΛ hΛ hδ1 hCc0 hKr) hP
    hCB (s := s) (x := (1 - dExp) * MM.L2 / 32) (τ := τ) (η1 := η1) (η2 := η1) (ζ := ζ)
    (by positivity) (c_hc1 hs4 F1 F2 hβL hβL0)
    (c_hc2 hd hn0 hs0 hCc0 hδK0 hL0' hϑ0 hq1q hϑ1 hε52a F1 F2 F3' hs3) hCbig
    (c_hthr hc2 hCc0 hct0 hKr hδb) (mul_pos hct0 hKr)
    (c_hq' hd hL0' hϑ0 hWeq hq1q hη2 hϑ2) (c_he1 hd0 hβ0 hL0 hWeq hε52b hη3 hs2)
    (c_he2 hnCs' hKr hL0' hWeq kK3) (c_heB hEB0 hnCs' hKr hL0' hWeq kK4)
    (c_he3a hA4 hCc0 hCs0 hτ0 hkA hJxA hθA) (c_he3b hC12 hnCs' hKr hL0' hWeq kK5)
    (c_he4a hQ10 hnCs' hKr hL0' hWeq kK6)
    (c_he4b hn0 hnCs' hKr hL0' hWeq hc3 hCc0 hδ0 hαE hct0 hτ0 hρD0 hLc3 kK7 hc'' kK8)
    (c_he4c hκ0 hκ1 hc3 hC7 hCs0 hτ0 hkκ hJxκ hθκ)
    (c_he4d hc3 hCc0 hKr hαE hct0 hCv'0 hδc) (c_he5 hn0 hnCs' hKr hL0' hWeq kK9)
    (c_hτη hτ) (c_hsmall hβ0 hL0 hKr hnCs' hCs0 hδ0 hg0 hρD0 hη0 hWeq hs1 hη4 hη1a)
    (c_hu1 hκx0 hκx1 hCc0 hCs0 hζ0 hkx hJxx hθx) (c_hu2 hCc0 hCs0 hkν kK10)
    (c_hu3 hCc0 hCv'0 hν hKr hDb hρDδ hδd) (c_hu4 hCc0 hCs0 hζ0 hε71) hu5
    (c_hu6 hρD0 hKr hζ0 hDb kK11) (c_hη13 hτ hη1b)

end Prop38
end Halving
