/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.BvB
public import LeanPool.MandelbrotLocalConnectivity.RyB
public import LeanPool.MandelbrotLocalConnectivity.RzG
public import LeanPool.MandelbrotLocalConnectivity.RzJ
public import LeanPool.MandelbrotLocalConnectivity.PtZX
public import LeanPool.MandelbrotLocalConnectivity.PtZW

/-! # True arcs, XIX: the assembly of `Rz.Arms`

* `Fam.exists_exs`: exterior maps of all bushes, the same for all indices of one bush;
* `PEx`: the classes `P₁`, `P₂` with the path `y₁`, for the arms and the paths `σ` of `sig_side`;
* `arms_ex_of`: **`PEx → Rz.ArmsEx`**. The exterior maps, the disks `W` and the rings `B₀` are
  chosen before all constants.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real
open MLC.ArmLoop hiding cat
open MLC.Funnel MLC.Cusp MLC.CoverFacts MLC.Pt MLC.Rd MLC.PBw MLC.Re MLC.Fl
open MLC.HC MLC.FinOrb MLC.LitRen
open MLC.StarRot hiding St
open MLC.Btt (Rb)
open MLC.Nc (Chain)

noncomputable section
namespace MLC.Bus

theorem _root_.MLC.Pt.Fam.exists_exs {K : ℝ} {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ}
    {ρ y : ℕ → ℂ} (F : Fam K b c n t t' ρ y) : ∃ φ Θ, Exs c n φ Θ :=
  by
  obtain ⟨φ, Θ, h⟩ := F.exists_ext
  refine
    ⟨fun N i => φ N (i % n N), fun N i => Θ N (i % n N), fun N i => ?_, fun N i i' e => by
      rw [e]⟩
  rw [Fam.congr (c := c) (n := n) (N := N)
      (show i % n N = i % n N % n N from (Nat.mod_mod _ _).symm)]
  exact h N (i % n N)

/-- **the classes at the points**: `y₁`, `P₁`, `P₂` -/
def PEx : Prop :=
  ∀ (K : ℝ) (b : ℕ) (c : ℂ) (n : ℕ → ℕ) (t t' : ℕ → ℝ) (ρ y y' : ℕ → ℂ) (Kf : ℕ → Set ℂ)
    (pr : ℕ → ℕ → ℕ) (τ e x a : ℕ → ℕ → ℝ) (fs : ℕ → ℕ) (xs : ℕ → ℝ),
    StrictMono n →
      Fam K b c n t t' ρ y →
        Lvs c n t t' ρ y y' Kf →
          Rz.Acc n t t' pr τ e x a →
            Rz.Fst n t t' pr τ e x fs xs →
              ∀ θ C C₀ : ℝ,
                0 < θ →
                  ∃ s₂ : ℝ,
                    0 < s₂ ∧
                      ∀ s,
                        0 < s →
                          s ≤ s₂ →
                            ∀ y₂ s₀ : ℝ,
                              y₂ ∈ Ioo 0 θ →
                                0 < s₀ →
                                  s₀ < 1 / (2 * K) →
                                    ∀ φ Θ : ℕ → ℕ → ℂ → ℂ,
                                      Exs c n φ Θ →
                                        ∀ (W : Tw K θ C c n y pr a φ) (B₀ : ℕ → ℂ → ℂ),
                                          W.Zr B₀ C₀ →
                                            W.Good →
                                              W.ZOn B₀ →
                                                (∀ N,
                                                    ∀ i ∈ Icc 1 (n N),
                                                      D (Bs c n N i) (Px (φ N i)) θ ⊆
                                                        D (Bs c n N i) (W.PX N i)
                                                          (1 / (4 * K))) →
                                                  ∀ (l : ℕ) (Λ R δ₀ c₁ : ℝ)
                                                    (S :
                                                      Side₀ c n l s (1 + s / 2) Λ R δ₀ φ),
                                                    1 ≤ l →
                                                      Λ = (1 + 2 * s) / (1 + s) →
                                                        0 < c₁ →
                                                          (∀ j κ,
                                                              S.ρ j κ =
                                                                c₁ *
                                                                  diam
                                                                    (Bs c n (l * j + 1)
                                                                      κ)) →
                                                            ∀ (k : ℕ → ℕ → ℤ)
                                                              (e₁ σ : ℕ → ℕ → ℝ → ℂ),
                                                              (∀ j,
                                                                  ∀
                                                                    κ ∈
                                                                      Icc 1 (n (l * j + 1)),
                                                                    Lnd (Orb c)ᶜ (e₁ j κ)
                                                                      (W.up B₀ (l * j) κ
                                                                        (yh (1 + 2 * s) *
                                                                            I +
                                                                          k j κ))) →
                                                                (∀ j,
                                                                    ∀
                                                                      κ ∈
                                                                        Icc 1
                                                                          (n (l * j + 1)),
                                                                      ∃ γ g' : ℝ → ℂ,
                                                                        Pth (ball 0 1)
                                                                            (W.bk B₀ (l * j)
                                                                              κ
                                                                              (yh (1 + s) *
                                                                                  I +
                                                                                k j κ))
                                                                            (W.T (l * j) κ
                                                                              (y₂ * I))
                                                                            γ ∧
                                                                          Pth
                                                                              (D
                                                                                  (Bs c n
                                                                                    (l * j +
                                                                                      1)
                                                                                    κ)
                                                                                  (W.PX
                                                                                    (l * j +
                                                                                      1)
                                                                                    κ)
                                                                                  s₀ \
                                                                                {pt c κ})
                                                                              (Px
                                                                                (φ
                                                                                  (l * j +
                                                                                    1)
                                                                                  κ)
                                                                                (y₂ * I))
                                                                              (pt c κ +
                                                                                S.ρ j κ)
                                                                              g' ∧
                                                                            (∀
                                                                                v ∈
                                                                                  Icc
                                                                                    (0 : ℝ)
                                                                                    1,
                                                                                pt c κ +
                                                                                    (1 - v :
                                                                                        ℝ) *
                                                                                      S.ρ j
                                                                                        κ ∈
                                                                                  D
                                                                                    (Bs c n
                                                                                      (l *
                                                                                          j +
                                                                                        1)
                                                                                      κ)
                                                                                    (W.PX
                                                                                      (l *
                                                                                          j +
                                                                                        1)
                                                                                      κ)
                                                                                    s₀) ∧
                                                                              σ j κ =
                                                                                cat
                                                                                  (W.pj
                                                                                      (l *
                                                                                        j)
                                                                                      κ ∘
                                                                                    γ)
                                                                                  g') →
                                                                  ∃ y₁ : ℕ → ℝ → ℂ,
                                                                    (∀ j,
                                                                        ContinuousOn (y₁ j)
                                                                            (Icc 0 1) ∧
                                                                          y₁ j 0 =
                                                                              y
                                                                                (l * j +
                                                                                  2) ∧
                                                                            y₁ j 1 = c ∧
                                                                              (∀
                                                                                  v ∈
                                                                                    Icc
                                                                                      (0 :
                                                                                        ℝ)
                                                                                      1,
                                                                                  y₁ j v ∈
                                                                                    Sec'
                                                                                      (Rb c)
                                                                                      (n
                                                                                        (l *
                                                                                            j +
                                                                                          1))
                                                                                      (y
                                                                                        (l *
                                                                                            j +
                                                                                          1))
                                                                                      (y'
                                                                                        (l *
                                                                                            j +
                                                                                          1))
                                                                                      (t
                                                                                        (l *
                                                                                            j +
                                                                                          1))
                                                                                      (t'
                                                                                        (l *
                                                                                            j +
                                                                                          1))) ∧
                                                                                ∀
                                                                                  v ∈
                                                                                    Ico
                                                                                      (0 :
                                                                                        ℝ)
                                                                                      1,
                                                                                  y₁ j v ≠
                                                                                    c) ∧
                                                                      (∀ j,
                                                                          ∀
                                                                            κ ∈
                                                                              Icc 1
                                                                                (n
                                                                                  (l * j +
                                                                                    1)),
                                                                            Lnd
                                                                              (Pts c
                                                                                  (n
                                                                                    (l * j +
                                                                                      1)))ᶜ
                                                                              (cat (e₁ j κ)
                                                                                (cat
                                                                                  (rg Λ
                                                                                    (S.χ j
                                                                                      (κ %
                                                                                        n
                                                                                          (l *
                                                                                            j))))
                                                                                  (cat
                                                                                    (σ j κ)
                                                                                    fun v =>
                                                                                    pt c κ +
                                                                                      (1 -
                                                                                            v :
                                                                                          ℝ) *
                                                                                        S.ρ
                                                                                          j
                                                                                          κ)))
                                                                              (cat
                                                                                (Rz.dd' c n
                                                                                  y pr a
                                                                                  (l * j)
                                                                                  (κ +
                                                                                    n
                                                                                        (l *
                                                                                            j +
                                                                                          1) *
                                                                                      fs
                                                                                        (l *
                                                                                          j)))
                                                                                ((f
                                                                                      c)^[κ -
                                                                                      1] ∘
                                                                                  y₁ j))) ∧
                                                                        ∀ j,
                                                                          ∀ i < n (l * j),
                                                                            Lnd
                                                                              ((fun i =>
                                                                                    pt c
                                                                                      (Re.mk
                                                                                        (n
                                                                                          (l *
                                                                                            j))
                                                                                        i)) ''
                                                                                  Iio
                                                                                    (n
                                                                                      (l *
                                                                                        j)))ᶜ
                                                                              (cat
                                                                                (e₁ j
                                                                                  (Re.mk
                                                                                    (n
                                                                                      (l *
                                                                                        j))
                                                                                    i))
                                                                                (rad
                                                                                  (S.χ j
                                                                                    i)))
                                                                              (cat
                                                                                (Rz.dd' c n
                                                                                  y pr a
                                                                                  (l * j)
                                                                                  (Re.mk
                                                                                      (n
                                                                                        (l *
                                                                                          j))
                                                                                      i +
                                                                                    n
                                                                                        (l *
                                                                                            j +
                                                                                          1) *
                                                                                      fs
                                                                                        (l *
                                                                                          j)))
                                                                                ((f
                                                                                      c)^[Re.mk
                                                                                        (n
                                                                                          (l *
                                                                                            j))
                                                                                        i -
                                                                                      1] ∘
                                                                                  y₁ j))

theorem arms_ex_of (hP : PEx) : Rz.ArmsEx :=
  by
  intro K b c n t t' ρ y y' Kf pr τ e x a fs xs hn F L A hf
  obtain ⟨θ, θ0, C, hW⟩ := exists_tw' F L A
  obtain ⟨φ, Θ, X⟩ := F.exists_exs
  obtain ⟨W, gd, low⟩ := hW φ Θ X.ext
  have n0 : n 0 = 1 := (F.chain 1 le_rfl).zero
  obtain ⟨B₀, C₀, Z, zo, hk⟩ := W.exists_zr F L A X.ext θ0 (low 0 1 ⟨le_rfl, n0.ge⟩)
  obtain ⟨s₁, a0, a1⟩ := Tw.tau_arm F L A θ0 C C₀
  obtain ⟨s₂, b0, b1⟩ := sig_side F (C := C) (C₀ := C₀) (pr := pr) (a := a) θ0
  obtain ⟨s₃, d0, d1⟩ := hP K b c n t t' ρ y y' Kf pr τ e x a fs xs hn F L A hf θ C C₀ θ0
  refine ⟨min s₁ (min s₂ s₃), lt_min a0 (lt_min b0 d0), fun s s0 hs => ?_⟩
  obtain ⟨eθ, l₁, a2⟩ := a1 s s0 (hs.trans (min_le_left _ _))
  obtain ⟨y₂, s₀, c₂, v1, v2, v3, v4, b2⟩ :=
    b1 s s0 (hs.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have d2 :=
    d1 s s0 (hs.trans ((min_le_right _ _).trans (min_le_right _ _))) y₂ s₀ v1 v2 v3 φ Θ X W
      B₀ Z gd zo low
  refine
    ⟨l₁, fun l hl hl1 =>
      ⟨c₂, v4, fun c₁ c10 hc =>
        ⟨0, fun R _ => ⟨0, fun δ₀ _ hδ => ⟨φ, Θ, X.ext, fun S hρ ω₁ hω => ?_⟩⟩⟩⟩⟩
  obtain ⟨k, kb, e₁, k1, k2, k3, k4, k5, k6⟩ :=
    exists_arms_e F θ0 s0 eθ.2 hδ X W Z hk S ω₁ hω
  obtain ⟨Cτ, a3⟩ := a2 l hl kb
  obtain ⟨Cσ, b3⟩ := b2 c₁ c10 hc kb
  obtain ⟨τ₁, t1, t2, t3⟩ := a3 _ R δ₀ φ Θ rfl X S W B₀ Z gd zo k e₁ k1 k2 k3
  obtain ⟨σ, q1, q2, q3⟩ := b3 φ Θ X W B₀ Z gd zo l _ R δ₀ S rfl hρ k k1
  obtain ⟨y₁, r1, r2, r3⟩ := d2 l _ R δ₀ c₁ S hl1 rfl c10 hρ k e₁ σ k3 q3
  exact
    ⟨max Cτ Cσ,
      ⟨{  τ := τ₁, σ := σ, e := e₁, y₁ := y₁
          τ_pth := t1, σ_pth := q1
          τ_bdd := fun j i hi => (t2 j i hi).mono (le_max_left _ _) Subset.rfl
          σ_bdd := fun j i hi => (q2 j i hi).mono (le_max_right _ _) Subset.rfl
          e_pth := k4, e_zero := k5, y₁_pth := r1, T := t3, L := k6, P₁ := r2, P₂ := r3 }⟩⟩

end MLC.Bus
