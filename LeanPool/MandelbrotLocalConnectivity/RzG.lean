/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.RzF
public import LeanPool.MandelbrotLocalConnectivity.RzE

/-! # `Re.Deliver`, VII: the assembly with the paths

`ArmsEx`: **the one statement that is left**: the arms (`Rz.Arms`) exist, for one parameter.
`deliver_of_arms`: `ArmsEx → Re.Deliver`.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open MLC.Pt MLC.Rg MLC.Bus
open MLC.HC MLC.FinOrb MLC.LitRen
open MLC.StarRot hiding St
open MLC.Btt (Rb)
open MLC.Annul (Ext)
open MLC.PBw (Pth)
open MLC.Re (far Orb Deliver)

noncomputable section
namespace MLC.Rz

/-- **the arms exist.** All constants are for one parameter; `C` comes last -/
def ArmsEx : Prop :=
  ∀ (K : ℝ) (b : ℕ) (c : ℂ) (n : ℕ → ℕ) (t t' : ℕ → ℝ) (ρ y y' : ℕ → ℂ) (Kf : ℕ → Set ℂ)
    (pr : ℕ → ℕ → ℕ) (τ e x a : ℕ → ℕ → ℝ) (fs : ℕ → ℕ) (xs : ℕ → ℝ),
    StrictMono n →
      Fam K b c n t t' ρ y →
        Lvs c n t t' ρ y y' Kf →
          Acc n t t' pr τ e x a →
            Fst n t t' pr τ e x fs xs →
              ∃ s₁ : ℝ,
                0 < s₁ ∧
                  ∀ s,
                    0 < s →
                      s ≤ s₁ →
                        ∃ l₁ : ℕ,
                          ∀ l ≥ l₁,
                            1 ≤ l →
                              ∃ c₂ : ℝ,
                                0 < c₂ ∧
                                  ∀ c₁,
                                    0 < c₁ →
                                      c₁ ≤ c₂ →
                                        ∃ R₁ : ℝ,
                                          ∀ R ≥ R₁,
                                            ∃ δ₁ : ℝ,
                                              ∀ δ₀ ≥ δ₁,
                                                0 < δ₀ →
                                                  ∃ φ Θ : ℕ → ℕ → ℂ → ℂ,
                                                    (∀ N i,
                                                        Ext (Bs c n N i) (φ N i) (Θ N i)) ∧
                                                      ∀ S :
                                                        Side₀ c n l s (1 + s / 2)
                                                          ((1 + 2 * s) / (1 + s)) R δ₀ φ,
                                                        (∀ j κ,
                                                            S.ρ j κ =
                                                              c₁ *
                                                                diam
                                                                  (Bs c n (l * j + 1) κ)) →
                                                          ∀ ω₁ : ℝ → ℂ,
                                                            Pth
                                                                ({z | 1 ≤ ‖S.χ 0 0 z‖} \
                                                                  Orb c)
                                                                (far c (stt a δ₀ (l * 0) 1))
                                                                ((S.χ 0 0).symm 1) ω₁ →
                                                              ∃ C : ℝ,
                                                                Nonempty
                                                                  (Arms y y' t t' pr a fs S
                                                                    ω₁ C)

/-- the paths from the arms -/
theorem paths_of (h : ArmsEx) {K : ℝ} {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ}
    {ρ y y' : ℕ → ℂ} {Kf : ℕ → Set ℂ} {pr : ℕ → ℕ → ℕ} {τ e x a : ℕ → ℕ → ℝ}
    (hn : StrictMono n) (F : Fam K b c n t t' ρ y) (L : Lvs c n t t' ρ y y' Kf)
    (A : Acc n t t' pr τ e x a) : Paths (fun l δ₀ => angs n t t' pr a l δ₀) c n t t' y y' :=
  by
  have C := F.chain
  obtain ⟨fs, xs, hf⟩ := exists_fst C L A
  obtain ⟨s₁, a0, a1⟩ := h K b c n t t' ρ y y' Kf pr τ e x a fs xs hn F L A hf
  refine ⟨min s₁ 1, lt_min a0 one_pos, fun s s0 hs => ?_⟩
  have hr : 1 < 1 + s / 2 := by linarith
  have hΛ : 1 + s / 2 ≤ (1 + 2 * s) / (1 + s) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith [hs.trans (min_le_right _ _)]
  obtain ⟨l₁, a2⟩ := a1 s s0 (hs.trans (min_le_left _ _))
  refine ⟨l₁, fun l h1 hl => ?_⟩
  obtain ⟨c₂, p0, a3⟩ := a2 l h1 hl
  refine ⟨c₂, p0, fun c₁ q q1 => ?_⟩
  obtain ⟨R₁, a4⟩ := a3 c₁ q q1
  refine ⟨R₁, fun R hR => ?_⟩
  obtain ⟨δ₁, a5⟩ := a4 R hR
  refine ⟨δ₁, fun δ₀ h2 hδ => ?_⟩
  obtain ⟨φ, Θ, X, a6⟩ := a5 δ₀ h2 hδ
  refine ⟨φ, Θ, X, fun S hρ => ?_⟩
  obtain ⟨ω₁, hω⟩ :=
    exists_om C S hr hΛ (far_out C S hr hΛ (far_gr (a := a) L hδ (l * 0) 1) 0 0 (n_pos C _))
  obtain ⟨Cst, ⟨B⟩⟩ := a6 S hρ ω₁ hω
  obtain ⟨E, e1, e2, e3, e4, e5⟩ := exists_E L A hl hδ
  exact
    ⟨Cst,
      { ω := om c n pr a l δ₀ _ S.χ B.τ ω₁
        τ := B.τ
        σ := B.σ
        E := E
        w := ww c n y l δ₀ pr a
        ω_pth := om_pth C L A S hr hΛ hδ B hω
        τ_pth := B.τ_pth
        σ_pth := B.σ_pth
        τ_bdd := B.τ_bdd
        σ_bdd := B.σ_bdd
        E_step := e1
        E_pth := e2
        step := fun j _ hκ => om_step C L A S hr hΛ hδ B hω j hκ
        loop := fun j _ hκ _ hκ' h => om_loop C L A S hr hΛ hδ B hω hl j hκ hκ' h
        tail := fun j _ hi => om_tail C L A S hr hΛ hδ B hω hf j (e4 j) e5 hi
        last := fun j _ hκ => om_last C L A S hr hΛ hδ B hω hf j (e4 j) e5 hκ }, e3⟩

/-- **`Re.Deliver` from the arms** -/
theorem deliver_of_arms (h : ArmsEx) : Deliver :=
  by
  refine
    deliver_of fun b n t t' ρ =>
      ?_
        -- the accesses are chosen before the parameter
  obtain ⟨pr, a, hA⟩ :
    ∃ (pr : ℕ → ℕ → ℕ) (a : ℕ → ℕ → ℝ),
      (∃ pr τ e x a, Acc n t t' pr τ e x a) → ∃ τ e x, Acc n t t' pr τ e x a :=
    by
    by_cases h0 : ∃ pr τ e x a, Acc n t t' pr τ e x a
    · obtain ⟨pr, τ, e, x, a, A⟩ := h0
      exact ⟨pr, a, fun _ => ⟨τ, e, x, A⟩⟩
    · exact ⟨fun _ _ => 0, fun _ _ => 0, fun h1 => absurd h1 h0⟩
  refine ⟨fun l δ₀ => angs n t t' pr a l δ₀, fun K c y y' Kf hn F L => ?_⟩
  obtain ⟨τ, e, x, A⟩ := hA (exists_acc F.chain)
  exact ⟨fun l hl δ₀ hδ => angs_ok F L hn A hl hδ, paths_of h hn F L A⟩

end MLC.Rz
