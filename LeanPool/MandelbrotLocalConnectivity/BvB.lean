/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.BvA

/-! # True arcs, XVIII: the paths `τ` of `Rz.Arms`

For paths `e₁ j κ` in the class of `Tw.up` (up to a turn `k` at the depth `0`), `tau_arm` gives
**the paths `τ` with the fields `τ_pth`, `τ_bdd`, `T`**.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real
open MLC.ArmLoop hiding cat
open MLC.Funnel MLC.Cusp MLC.CoverFacts MLC.Pt MLC.Rd MLC.PBw MLC.Re MLC.Fl
open MLC.HC MLC.FinOrb MLC.LitRen
open MLC.Nc (Chain)

noncomputable section
namespace MLC.Bus

/-- the set of `τ_pth` -/
def Ov {c : ℂ} {n : ℕ → ℕ} {l : ℕ} {s r Λ R δ₀ : ℝ} {φ : ℕ → ℕ → ℂ → ℂ}
    (S' : Side₀ c n l s r Λ R δ₀ φ) (j i : ℕ) : Set ℂ :=
  {z |
    Λ * ‖S'.χ j i z‖ < r ∧
      ∀ i' < n (l * (j + 1)), i' % n (l * j) = i → 1 / r < ‖S'.χ (j + 1) i' z‖}

namespace Tw
variable {K θ C C₀ : ℝ} {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y y' : ℕ → ℂ}
  {Kf : ℕ → Set ℂ} {pr : ℕ → ℕ → ℕ} {τ e x a : ℕ → ℕ → ℝ} {φ Θ : ℕ → ℕ → ℂ → ℂ}

/-- to another point of the disk -/
lemma up_br (W : Tw K θ C c n y pr a φ) {B₀ : ℕ → ℂ → ℂ} (Z : W.Zr B₀ C₀) (hθ : 0 < θ)
    (F : Fam K b c n t t' ρ y) {N κ : ℕ} (h : κ ∈ Icc 1 (n (N + 1))) {z z' : ℂ}
    (hz : z ∈ S θ) (hz' : z' ∈ S θ) {g : ℝ → ℂ}
    (hg : Pth (ball 0 1) (W.bk B₀ N κ z) (W.bk B₀ N κ z') g) :
    Pth (Orb c)ᶜ (Px (φ N (Rz.ptl (n N) κ)) z) (Px (φ N (Rz.ptl (n N) κ)) z')
        (W.pj N κ ∘ g) ∧
      Lnd (Orb c)ᶜ (cat (W.up B₀ N κ z) (W.pj N κ ∘ g)) (W.up B₀ N κ z') :=
  by
  obtain ⟨h1, h2, h3, -⟩ := W.bk_ok F Z hθ N κ h
  have M := W.pj_maps F N (κ := κ)
  have p1 := sg_pth (x := 0) (by simp) (mem_ball1.1 (h2 hz))
  refine ⟨?_, ?_⟩
  · have := pth_map M.1.continuousOn M.2 hg
    rwa [h3 z hz, h3 z' hz'] at this
  · have :=
      lnd_ball (P := (Orb c)ᶜ) M.1.continuousOn M.2 (Rz.pth_cat p1 hg)
        (sg_pth (by simp) (mem_ball1.1 (h2 hz')))
    rwa [comp_cat] at this

/-- **down along the radius**, from the mark to the start of `τ` and `σ` -/
theorem up_rg (F : Fam K b c n t t' ρ y) {l : ℕ} {s Λ R δ₀ : ℝ}
    (S' : Side₀ c n l s (1 + s / 2) Λ R δ₀ φ) (X : Exs c n φ Θ) (s0 : 0 < s)
    (hΛ : Λ = (1 + 2 * s) / (1 + s)) (hθ : 0 < θ) (eθ : yh (1 + 2 * s) ∈ Ioo 0 θ)
    (W : Tw K θ C c n y pr a φ) {B₀ : ℕ → ℂ → ℂ} (Z : W.Zr B₀ C₀) (j : ℕ) {κ₀ κ : ℕ}
    (h : κ₀ ∈ Icc 1 (n (l * j + 1))) (hκ : κ₀ % n (l * j) = κ % n (l * j)) (m₀ : ℤ) :
    Pth (Orb c)ᶜ (Px (φ (l * j) (Rz.ptl (n (l * j)) κ₀)) (yh (1 + 2 * s) * I + m₀))
        (Px (φ (l * j) (Rz.ptl (n (l * j)) κ₀)) (yh (1 + s) * I + m₀))
        (rg Λ (S'.χ j (κ % n (l * j)))) ∧
      Lnd (Orb c)ᶜ
        (cat (W.up B₀ (l * j) κ₀ (yh (1 + 2 * s) * I + m₀)) (rg Λ (S'.χ j (κ % n (l * j)))))
        (W.up B₀ (l * j) κ₀ (yh (1 + s) * I + m₀)) :=
  by
  have sR : (1 + s) / (1 + s / 2) ≤ 1 + s := div_le_self (by linarith) (by linarith)
  have iΛ : 1 / Λ = (1 + s) / (1 + 2 * s) := by rw [hΛ, one_div_div]
  have aθ : yh (1 + s) ∈ Ioo 0 θ :=
    ⟨yh_pos (by linarith), (yh_lt (by linarith) (by linarith)).trans eθ.2⟩
  have Se := yh_mem eθ m₀
  have Sa := yh_mem aθ m₀
  have pe := W.up_pth F Z hθ h Se
  obtain ⟨b1, b2, b3, -⟩ := W.bk_ok F Z hθ (l * j) κ₀ h
  have pw :
    ∀ v ∈ Icc (0 : ℝ) 1, 1 + s ≤ 1 + 2 * s - v * s ∧ 1 + 2 * s - v * s ≤ 1 + 2 * s :=
    fun v hv => ⟨by nlinarith [hv.2], by nlinarith [hv.1]⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → ℂ, γ = fun v => yh (1 + 2 * s - v * s) * I + m₀ := ⟨_, rfl⟩
  have pγ : Pth (S θ) (yh (1 + 2 * s) * I + m₀) (yh (1 + s) * I + m₀) γ :=
    by
    refine ⟨?_, fun v hv => ?_, by simp [hγ], ?_⟩
    · have : ContinuousOn (fun v : ℝ => yh (1 + 2 * s - v * s)) (Icc 0 1) :=
        (ContinuousOn.log (by fun_prop) fun v hv => by linarith [(pw v hv).1]).div_const _
      rw [hγ]
      exact
        ((continuous_ofReal.comp_continuousOn this).mul continuousOn_const).add
          continuousOn_const
    · rw [hγ]
      exact
        yh_mem
          ⟨yh_pos (by linarith [(pw v hv).1]),
            lt_of_le_of_lt
              (div_le_div_of_nonneg_right
                (Real.log_le_log (by linarith [(pw v hv).1]) (pw v hv).2) (by positivity))
              eθ.2⟩
          m₀
    · rw [hγ]; beta_reduce; rw [show 1 + 2 * s - 1 * s = 1 + s by ring]
  have rgE :
    EqOn (Px (φ (l * j) (Rz.ptl (n (l * j)) κ₀)) ∘ γ) (rg Λ (S'.χ j (κ % n (l * j))))
      (Icc 0 1) :=
    fun v hv => by
    simp only [Function.comp, hγ]
    rw [px_yh _ (by linarith [(pw v hv).1]), ←
      chi_symm S' X F.pos s0 j κ ((Rz.ptl_mod h.1).trans hκ) (w := 1 + 2 * s - v * s)
        (sR.trans (pw v hv).1),
      rg]
    congr 2
    rw [iΛ]; field_simp; ring
  have c1 := W.up_move Z hθ F h Se Sa pγ
  have M := W.pj_maps F (l * j) (κ := κ₀)
  have pg :
    Pth (Orb c)ᶜ (Px (φ (l * j) (Rz.ptl (n (l * j)) κ₀)) (yh (1 + 2 * s) * I + m₀))
      (Px (φ (l * j) (Rz.ptl (n (l * j)) κ₀)) (yh (1 + s) * I + m₀))
      (Px (φ (l * j) (Rz.ptl (n (l * j)) κ₀)) ∘ γ) :=
    by
    refine
      ⟨?_, fun v hv => ?_, by simp only [Function.comp, pγ.2.2.1], by
        simp only [Function.comp, pγ.2.2.2]⟩
    · exact
        ((M.1.continuousOn.comp b1.continuousOn b2).comp pγ.1 pγ.2.1).congr fun v hv =>
          (b3 _ (pγ.2.1 hv)).symm
    · simp only [Function.comp]; rw [← b3 _ (pγ.2.1 hv)]; exact M.2 (b2 (pγ.2.1 hv))
  have pr' :
    Pth (Orb c)ᶜ (Px (φ (l * j) (Rz.ptl (n (l * j)) κ₀)) (yh (1 + 2 * s) * I + m₀))
      (Px (φ (l * j) (Rz.ptl (n (l * j)) κ₀)) (yh (1 + s) * I + m₀))
      (rg Λ (S'.χ j (κ % n (l * j)))) :=
    ⟨pg.1.congr rgE.symm, fun v hv => rgE hv ▸ pg.2.1 hv, (rgE i0).symm.trans pg.2.2.1,
      (rgE i1).symm.trans pg.2.2.2⟩
  exact ⟨pr', (Rz.p_r pe pr' ((Rz.p_refl pg).congr rgE fun _ _ => rfl)).trans c1⟩

/-- **the paths `τ`.** `k` = the turn at the depth `0` -/
theorem tau_arm (F : Fam K b c n t t' ρ y) (L : Lvs c n t t' ρ y y' Kf) (A : Rz.Acc n t t' pr τ e
    x a) (hθ : 0 < θ) (C C₀ : ℝ) : ∃ s₁ : ℝ, 0 < s₁ ∧ ∀ s, 0 < s → s ≤ s₁ → yh (1 + 2 * s)
    ∈ Ioo 0 θ ∧ ∃ l₁ : ℕ, ∀ l ≥ l₁, ∀ kb : ℝ, ∃ C' : ℝ,
    ∀ (Λ R δ₀ : ℝ) (φ Θ : ℕ → ℕ → ℂ → ℂ) (_ : Λ = (1 + 2 * s) / (1 + s)) (_ : Exs c n φ Θ)
        (S' : Side₀ c n l s (1 + s / 2) Λ R δ₀ φ) (W : Tw K θ C c n y pr a φ) (B₀ : ℕ → ℂ → ℂ),
        W.Zr B₀ C₀ → W.Good → W.ZOn B₀ →
      ∀ (k : ℕ → ℕ → ℤ) (e₁ : ℕ → ℕ → ℝ → ℂ), (∀ j, ∀ κ ∈ Icc 1 (n (l * j + 1)), |(k j κ : ℝ)| ≤
          kb) → (∀ j κ, k (j + 1) κ = 0) → (∀ j, ∀ κ ∈ Icc 1 (n (l * j + 1)), Lnd (Orb c)ᶜ (e₁ j
          κ) (W.up B₀ (l * j) κ (yh (1 + 2 * s) * I + k j κ))) →
      ∃ τ₁ : ℕ → ℕ → ℝ → ℂ,
        (∀ j, ∀ κ ∈ Icc 1 (n (l * (j + 1) + 1)), Pth (Ov S' j (κ % n (l * j))) ((S'.χ j (κ % n (l
            * j))).symm (1 / Λ)) ((S'.χ (j + 1) (κ % n (l * (j + 1)))).symm 1) (τ₁ j κ)) ∧
        (∀ j, ∀ i < n (l * j), Bdd (Ov S' j i) ((S'.χ j i).symm (1 / Λ)) C' {κ | κ ∈ Icc 1 (n (l *
            (j + 1) + 1)) ∧ κ % n (l * j) = i} (τ₁ j)) ∧
        ∀ j, ∀ κ ∈ Icc 1 (n (l * (j + 1) + 1)), Lnd (Orb c)ᶜ (cat (e₁ j (Rz.prs pr (l * j) l κ))
            (cat (rg Λ (S'.χ j (κ % n (l * j)))) (τ₁ j κ))) (cat (Rz.DD c n y pr a (l * j) l κ)
            (e₁ (j + 1) κ)) := by
  obtain ⟨y₁, y0, hP⟩ := pieces F A (C := C) (C₀ := C₀) hθ
  refine ⟨min 1 (min (y₁ / 4) (θ / 4)), by positivity, fun s s0 hs => ?_⟩
  have s1 : s ≤ 1 := hs.trans (min_le_left _ _)
  have s2 : s ≤ y₁ / 4 := hs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have s3 : s ≤ θ / 4 := hs.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨rI, hrI⟩ : ∃ rI, rI = ((1 + 2 * s) / (1 + s / 2) + (1 + 2 * s)) / 2 := ⟨_, rfl⟩
  have q1 : 1 < (1 + 2 * s) / (1 + s / 2) := by rw [lt_div_iff₀ (by linarith)]; linarith
  have q2 : (1 + 2 * s) / (1 + s / 2) < 1 + 2 * s := div_lt_self (by linarith) (by linarith)
  have rI1 : 1 < rI := by linarith
  have rIe : rI < 1 + 2 * s := by linarith
  have rO1 : 1 + s < (1 + s) * (1 + s / 2) := by nlinarith
  have rO2 : (1 + s) * (1 + s / 2) - 1 ≤ 2 * s := by nlinarith
  have a0 : 0 < yh (1 + s) := yh_pos (by linarith)
  have aO : yh (1 + s) < yh ((1 + s) * (1 + s / 2)) := yh_lt (by linarith) rO1
  have O1 : yh ((1 + s) * (1 + s / 2)) ≤ 2 * s := (yh_le (by linarith)).trans rO2
  have e1 : yh (1 + 2 * s) ≤ 2 * s := (yh_le (by linarith)).trans (by linarith)
  have e0 : 0 < yh (1 + 2 * s) := yh_pos (by linarith)
  have eθ : yh (1 + 2 * s) ∈ Ioo 0 θ := ⟨e0, by linarith⟩
  have aθ : yh (1 + s) ∈ Ioo 0 θ := ⟨a0, by linarith⟩
  refine ⟨eθ, ?_⟩
  obtain ⟨l₁, hl₁⟩ := hP (yh (1 + s)) (yh ((1 + s) * (1 + s / 2))) (yh rI) (yh (1 + 2 * s))
      a0 aO (yh_pos rI1) (yh_lt (by linarith) rIe) (by linarith) (by linarith)
  obtain ⟨l₂, hl₂⟩ := ring_ot F (yO := yh ((1 + s) * (1 + s / 2))) a0 (yh_pos rI1)
  refine ⟨max l₁ l₂, fun l hl kb => ?_⟩
  obtain ⟨h, Lb, L0, h1, h2, h3, h4⟩ := hl₁ l ((le_max_left _ _).trans hl)
  obtain ⟨Ls, Ls0, hLs⟩ := strip_br (θ := θ) (a₀ := yh (1 + s) / 2) (b₀ := yh ((1 + s)
      * (1 + s / 2))) (a := yh (1 + s)) (b := yh (1 + s)) (x₀ := kb) (by positivity) (by linarith)
      aO (by linarith) le_rfl
  refine ⟨Ls + l * Lb, fun Λ R δ₀ φ Θ hΛ X S' W B₀ Z gd zo k e₁ hk hk0 he => ?_⟩
  have hn := F.pos
  have iΛ : 1 / Λ = (1 + s) / (1 + 2 * s) := by rw [hΛ, one_div_div]
  have sR : (1 + s) / (1 + s / 2) ≤ 1 + s := div_le_self (by linarith) (by linarith)
  -- one path
  have key : ∀ j, ∀ κ ∈ Icc 1 (n (l * (j + 1) + 1)), ∃ τ₁ : ℝ → ℂ,
      Pth (Ov S' j (κ % n (l * j))) ((S'.χ j (κ % n (l * j))).symm (1 / Λ)) ((S'.χ (j + 1)
          (κ % n (l * (j + 1)))).symm 1) τ₁ ∧ Bp (Ov S' j (κ % n (l * j))) (Ls + l * Lb) τ₁ ∧
      Lnd (Orb c)ᶜ (cat (e₁ j (Rz.prs pr (l * j) l κ)) (cat (rg Λ (S'.χ j (κ % n (l * j)))) τ₁))
          (cat (Rz.DD c n y pr a (l * j) l κ) (e₁ (j + 1) κ)) := fun j κ hκ => by
    have sub : ∀ κ', κ' % n (l * j) = κ % n (l * j) → Ot c n φ (l * j) κ' l (yh ((1 + s)
        * (1 + s / 2))) (yh rI) ⊆ Ov S' j (κ % n (l * j)) := fun κ' hκ' => by
      have := ot_sub S' X hn s0 s1 hΛ j κ' (yh_exp (w := (1 + s) * (1 + s / 2)) (by
          positivity)).le (yI := yh rI) (by rw [yh_exp (by linarith)]; linarith)
      rwa [hκ'] at this
    have hκ1 : κ ∈ Icc 1 (n (l * j + l + 1)) := hκ
    obtain ⟨p1, p2⟩ := A.prs_mem F.dvd (l * j) l κ hκ1
    have he₀ := he j _ p1
    have hk₀ := hk j _ p1
    have pD := Rz.DD_fac F.chain L A (l * j) l κ hκ1
    have ptc : Rz.ptl (n (l * j)) (Rz.prs pr (l * j) l κ) = Rz.ptl (n (l * j)) κ :=
        ptl_congr p1.1 hκ.1 p2
    -- the ring at the start
    have rO : ∀ κ', 1 ≤ κ' → κ' % n (l * j) = κ % n (l * j) → ∀ z : ℂ, yh (1 + s)
        / 2 < z.im → z.im < yh ((1 + s) * (1 + s / 2)) → Px (φ (l * j) (Rz.ptl (n (l * j)) κ'))
        z ∈ Ov S' j (κ % n (l * j)) := fun κ' h h' z z1 z2 =>
      sub _ ((Rz.ptl_mod h).trans h') (hl₂ l ((le_max_right _ _).trans hl) φ Θ X (l * j)
          (Rz.ptl (n (l * j)) κ') z z1 z2)
    -- the levels
    obtain ⟨τ₂, t1, t2, t3, t4⟩ := W.chain_paths F L A Z hθ (O := Ov S' j (κ % n (l * j))) (Lb :=
        Lb) (ζ := fun m => (h m : ℂ) * I) (fun m => im_mem (h1 m)) (N := l * j) (i :=
        κ % n (l * j)) (l := l)
      (fun κ' g1 g2 => by
        rw [h2]
        exact rO κ' g1 g2 _ (by simp; linarith) (by simpa using aO))
      (fun m hm lam hlam g => h4 φ Θ X W B₀ Z gd zo (l * j) m hm lam hlam _ (sub lam g))
      l le_rfl κ hκ1 rfl
    rw [h2, h3] at t1; rw [h2, h3] at t4
    generalize Rz.prs pr (l * j) l κ = κ₀ at p1 p2 ptc he₀ hk₀ pD t4 ⊢
    generalize k j κ₀ = m₀ at he₀ hk₀
    -- the turn
    obtain ⟨b1, b2, b3, -⟩ := W.bk_ok F Z hθ (l * j) κ₀ p1
    have Sa := yh_mem aθ m₀
    have Sa0 : (yh (1 + s) * I : ℂ) ∈ S θ := im_mem aθ
    obtain ⟨g, g1, g2⟩ := hLs (W.pj (l * j) κ₀) (W.bk B₀ (l * j) κ₀)
        (Ov S' j (κ % n (l * j))) (W.pj_maps F (l * j)).1 b1 b2 (fun ζ hζ z1 z2 =>
        by rw [b3 ζ hζ]; exact rO κ₀ p1.1 p2 ζ z1 z2) (yh (1 + s) * I + m₀)
        (yh (1 + s) * I) (by simp) (by simp) (by simpa using hk₀)
    obtain ⟨u1, u2⟩ := W.up_br Z hθ F p1 Sa Sa0 g1
    have u3 : Pth (Ov S' j (κ % n (l * j))) (Px (φ (l * j) (Rz.ptl (n (l * j)) κ₀)) (yh (1 + s)
        * I + m₀)) (Px (φ (l * j) (Rz.ptl (n (l * j)) κ₀)) (yh (1 + s) * I)) (W.pj (l * j) κ₀ ∘ g)
        := ⟨u1.1, g2.2.1, u1.2.2.1, u1.2.2.2⟩
    rw [← ptc] at t1
    -- the ends
    have E1 : (S'.χ j (κ % n (l * j))).symm (1 / Λ) = Px (φ (l * j) (Rz.ptl (n (l * j)) κ₀))
        (yh (1 + s) * I + m₀) := by
      rw [px_yh _ (by linarith), ← chi_symm S' X hn s0 j κ ((Rz.ptl_mod p1.1).trans p2) sR,
          ← iΛ]; push_cast; rfl
    have E2 : (S'.χ (j + 1) (κ % n (l * (j + 1)))).symm 1 = Px (φ (l * j + l) (Rz.ptl (n (l * j +
        l)) κ)) (yh (1 + 2 * s) * I) := by
      rw [px_yh' _ (by linarith)]
      have := chi_symm S' X hn s0 (j + 1) κ (κ' := Rz.ptl (n (l * (j + 1))) κ) (Rz.ptl_mod hκ.1)
          (w := 1 + 2 * s) (by linarith)
      rw [div_self (by linarith : (1 + 2 * s) ≠ 0), ofReal_one] at this
      exact this
    refine ⟨cat (W.pj (l * j) κ₀ ∘ g) τ₂, by rw [E1, E2]; exact Rz.pth_cat u3 t1,
        g2.cat t2 (u3.2.2.2.trans t1.2.2.1.symm), ?_⟩
    -- the class
    have pe := W.up_pth F Z hθ p1 (yh_mem eθ m₀)
    have pa := W.up_pth F Z hθ p1 Sa
    obtain ⟨pr', c1⟩ := W.up_rg F S' X s0 hΛ hθ eθ Z j p1 p2 m₀
    have pt : Pth (Orb c)ᶜ (Px (φ (l * j) (Rz.ptl (n (l * j)) κ₀)) (yh (1 + s) * I)) _ τ₂ :=
        ⟨t1.1, t3, t1.2.2.1, t1.2.2.2⟩
    have he' := he (j + 1) κ hκ
    rw [hk0 j κ, Int.cast_zero, add_zero] at he'
    have pn := W.up_pth F Z hθ (N := l * j + l) hκ1 (im_mem eθ)
    have d1 := Rz.p_l (Rz.p_end pe he₀.symm) (Rz.pth_cat pr' (Rz.pth_cat u1 pt)) he₀
    have d2 := (Rz.p_as pe pr' (Rz.pth_cat u1 pt)).symm.trans (Rz.p_l (Rz.pth_cat pe pr')
        (Rz.pth_cat u1 pt) c1)
    have d3 := (Rz.p_as pa u1 pt).symm.trans (Rz.p_l (Rz.pth_cat pa u1) pt u2)
    exact ((d1.trans d2).trans d3).trans (t4.trans (Rz.p_r pD pn he'.symm))
  have hk' : ∀ j κ, ∃ τ₁ : ℝ → ℂ, κ ∈ Icc 1 (n (l * (j + 1) + 1)) → Pth (Ov S' j (κ % n (l * j)))
      ((S'.χ j (κ % n (l * j))).symm (1 / Λ)) ((S'.χ (j + 1) (κ % n (l * (j + 1)))).symm 1)
      τ₁ ∧ Bp (Ov S' j (κ % n (l * j))) (Ls + l * Lb) τ₁ ∧
      Lnd (Orb c)ᶜ (cat (e₁ j (Rz.prs pr (l * j) l κ)) (cat (rg Λ (S'.χ j (κ % n (l * j)))) τ₁))
          (cat (Rz.DD c n y pr a (l * j) l κ) (e₁ (j + 1) κ)) := fun j κ => by
    by_cases h : κ ∈ Icc 1 (n (l * (j + 1) + 1))
    · obtain ⟨τ₁, h'⟩ := key j κ h; exact ⟨τ₁, fun _ => h'⟩
    · exact ⟨fun _ => 0, fun h' => absurd h' h⟩
  choose τ₁ hτ using hk'
  refine ⟨τ₁, fun j κ hκ => (hτ j κ hκ).1, fun j i hi => ?_, fun j κ hκ => (hτ j κ hκ).2.2⟩
  obtain ⟨o1, o2, o3⟩ := S'.tau_set (fun k => ⟨F.dvd k, F.pos k⟩) (by linarith)
      (by rw [hΛ, le_div_iff₀ (by linarith)]; nlinarith) hi rfl
  obtain ⟨κ, k1, k2, k3⟩ := F.rep (l * j) i
  have hκ : κ ∈ Icc 1 (n (l * (j + 1) + 1)) := ⟨k1, k2.trans (Nat.le_of_dvd (F.pos _)
      (F.dvd' (l * j) (l + 1)))⟩
  refine bdd_of o1 o2 o3 ?_ fun κ' hκ' => ?_
  · have := (hτ j κ hκ).1
    rw [k3.trans (Nat.mod_eq_of_lt hi)] at this
    exact this.2.2.1 ▸ this.2.1 i0
  · have := hτ j κ' hκ'.1
    rw [hκ'.2] at this
    exact ⟨this.2.1, this.1.2.2.1⟩
end Tw
end MLC.Bus
