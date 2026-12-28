/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PtZV
public import LeanPool.MandelbrotLocalConnectivity.BuY
public import LeanPool.MandelbrotLocalConnectivity.PtZU

/-! # The paths `σ` of `Rz.Arms`, I: in the coordinates of the bushes

`Hs c n φ r c₁ N κ yO` = the points in the collar of height `yO` of the bush `κ` of the level `N`,
not in the round holes of radius `c₁ * diam / r` around its points `pt c κ'`, `κ' ≤ n (N + 1)`.
* `Bp.mono'`: a bounded path is bounded in a larger set;
* `sig_ex`: **from the exterior ring of a bush, at the height `ya`, to the round curve around `pt
  c κ`, in each set that contains `Hs`, with one bound for all bushes.** The path is a path `γ` in
  the disk of the bush to the ring of the hole `κ`,
  then a path `g'` in the thin collar (`W.PX (N + 1) κ`, height `s₀`) of the bush `κ` of the next
  level, less the point `pt c κ`. The start may be moved by an integer `k`; the bound depends on
  `|k|`. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real
open MLC.ArmLoop hiding cat
open MLC.Funnel MLC.Cusp MLC.CoverFacts MLC.Pt MLC.Rd MLC.PBw MLC.Re MLC.Fl
open MLC.HC MLC.FinOrb MLC.LitRen
open MLC.Nc (Chain)

noncomputable section
namespace MLC.Bus

/-- The outer neighborhood trimmed by round holes about the next bush points. -/
def Hs (c : ℂ) (n : ℕ → ℕ) (φ : ℕ → ℕ → ℂ → ℂ) (r c₁ : ℝ) (N κ : ℕ) (yO : ℝ) : Set ℂ :=
  {z |
    z ∈ DN c n φ N κ yO ∧
      ∀ κ' ∈ Icc 1 (n (N + 1)),
        κ' % n N = κ % n N → c₁ * diam (Bs c n (N + 1) κ') / r < ‖z - pt c κ'‖}

lemma Bp.mono' {P O : Set ℂ} {L : ℝ} {γ : ℝ → ℂ} (h : Bp P L γ) (hO : IsOpen P)
    (hc : IsPreconnected P) (hn : Pᶜ.Nontrivial) (hs : P ⊆ O) : Bp O L γ :=
  by
  obtain ⟨q, hq, q0⟩ := exists_base hO hc hn (h.2.1 i0)
  exact
    h.map hO hq (mem_ball_self one_pos) q0 (G := id) differentiableOn_id fun z hz => hs hz

variable {K : ℝ} {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y y' : ℕ → ℂ}
  {pr : ℕ → ℕ → ℕ} {τ e x a : ℕ → ℕ → ℝ} (F : Fam K b c n t t' ρ y)
include F

/-- the collar of a bush less a round hole -/
lemma less_hole {s : ℝ} (s0 : 0 < s) (hs : s < 1 / (2 * K)) {N κ : ℕ} {PX : ℂ → ℂ}
    (R : IsRing c n N κ PX) {d : ℝ} (d0 : 0 < d)
    (hd : closedBall (pt c κ) d ⊆ D (Bs c n N κ) PX s) :
    IsOpen {z | z ∈ D (Bs c n N κ) PX s ∧ d < ‖z - pt c κ‖} ∧
      IsPreconnected {z | z ∈ D (Bs c n N κ) PX s ∧ d < ‖z - pt c κ‖} ∧
        {z | z ∈ D (Bs c n N κ) PX s ∧ d < ‖z - pt c κ‖}ᶜ.Nontrivial :=
  by
  obtain ⟨o1, o2, -⟩ := F.disk_sc s0 hs R
  have H :=
    holes o1 o2.isPathConnected.isConnected.isPreconnected (I := { κ }) (finite_singleton κ)
      (singleton_nonempty κ) (T := fun _ => closedBall (pt c κ) d)
      (fun _ _ => round_facts _ d0) (fun _ _ => hd) fun i hi j hj h =>
      absurd ((mem_singleton_iff.1 hi).trans (mem_singleton_iff.1 hj).symm) h
  have e :
    {z | z ∈ D (Bs c n N κ) PX s ∧ d < ‖z - pt c κ‖} =
      {z | z ∈ D (Bs c n N κ) PX s ∧ ∀ i ∈ ({ κ } : Set ℕ), z ∉ closedBall (pt c κ) d} :=
    by ext z; simp [not_le, dist_eq_norm]
  rw [e]; exact H

theorem sig_ex {θ C C₀ : ℝ} (hθ : 0 < θ) {ya yO r : ℝ} (a0 : 0 < ya) (aO : ya < yO) (hO : yO ≤ θ)
    (hr : 1 < r) : ∃ y₂ s₀ c₂ : ℝ, y₂ ∈ Ioo 0 θ ∧ 0 < s₀ ∧ s₀ < 1 / (2 * K) ∧ 0 < c₂ ∧ ∀ c₁,
    0 < c₁ → c₁ ≤ c₂ → ∀ kb : ℝ, ∃ L : ℝ,
    ∀ φ Θ : ℕ → ℕ → ℂ → ℂ, Exs c n φ Θ → ∀ (W : Tw K θ C c n y pr a φ) (B₀ : ℕ → ℂ → ℂ),
        W.Zr B₀ C₀ → W.Good → W.ZOn B₀ → ∀ N, ∀ κ ∈ Icc 1 (n (N + 1)), ∀ k : ℤ, |(k : ℝ)| ≤ kb → ∀
        O, Hs c n φ r c₁ N κ yO ⊆ O →
      ∃ γ g' : ℝ → ℂ, Pth (ball 0 1) (W.bk B₀ N κ (ya * I + k)) (W.T N κ (y₂ * I)) γ ∧
        Pth (D (Bs c n (N + 1) κ) (W.PX (N + 1) κ) s₀ \ {pt c κ}) (Px (φ (N + 1) κ) (y₂ * I))
            (pt c κ + (c₁ * diam (Bs c n (N + 1) κ) : ℝ)) g' ∧
        (∀ v ∈ Icc (0 : ℝ) 1, pt c κ + (1 - v : ℝ) * (c₁ * diam (Bs c n (N + 1) κ) : ℝ)
            ∈ D (Bs c n (N + 1) κ) (W.PX (N + 1) κ) s₀) ∧
        Pth O (Px (φ N κ) (ya * I)) (pt c κ + (c₁ * diam (Bs c n (N + 1) κ) : ℝ))
            (cat (W.pj N κ ∘ γ) g') ∧ Bp O L (cat (W.pj N κ ∘ γ) g') := by
  have K0 := F.Kpos
  have r0 : 0 < r := by linarith
  set s₀ := 1 / (4 * K) with hs₀
  have s00 : 0 < s₀ := by positivity
  have s01 : s₀ < 1 / (2 * K) := one_div_lt_one_div_of_lt (by positivity) (by linarith)
  set Cm := max (max C₀ (C + C)) C with hCm
  -- the thin collar
  obtain ⟨st, st0, hst⟩ := dn_of_dt F (a0.trans aO)
  set s := min st s₀ with hsd
  have sp : 0 < s := lt_min st0 s00
  have ss : s < 1 / (2 * K) := (min_le_right _ _).trans_lt s01
  obtain ⟨a₂, p2, h2⟩ := dt_of_dn F (s := s / 2) (by positivity) (by linarith)
  set hl := min a₂ ya / 2 with hhl
  have hl0 : 0 < hl := by have := lt_min p2 a0; positivity
  have hla : hl < a₂ := by have h1 := min_le_left a₂ ya; linarith
  have hly : hl < ya := by have h1 := min_le_right a₂ ya; linarith
  have hlθ : hl < θ := by linarith
  obtain ⟨D₂, hD₂⟩ := strip_dd (θ := θ) (a := hl) (b := hl) hθ hl0 hlθ
  obtain ⟨L₅, L50, a₆, p6, hP₂⟩ := Tw.push_br F (C := C) (pr := pr) (a := a) hθ sp ss (Cm + D₂)
  -- the holes
  obtain ⟨sI, sI0, hsI⟩ := dn_of_dt F (lt_min p6 (half_pos hl0))
  obtain ⟨cI, cI0, hcI⟩ := F.ball_sub (s := min sI s₀) (lt_min sI0 s00) ((min_le_right _
      _).trans_lt s01)
  obtain ⟨c₀, c00, hc₀⟩ := F.ball_sub sp ss
  obtain ⟨c₂, c20, hc₂⟩ := F.hole_path (s₁ := s / 2) (s₀ := s) (η := 2 * π * hl) (by positivity)
      (by linarith) ss (by positivity) hr
  refine ⟨hl, s, min c₂ (min cI c₀ / 2), ⟨hl0, hlθ⟩, sp, ss, lt_min c20 (half_pos (lt_min cI0
      c00)), fun c₁ c10 hc kb => ?_⟩
  have k1 : c₁ ≤ c₂ := hc.trans (min_le_left _ _)
  have k2 : c₁ ≤ min cI c₀ / 2 := hc.trans (min_le_right _ _)
  have k3 : c₁ < cI := by have := min_le_left cI c₀; linarith
  have k4 : c₁ < c₀ := by have := min_le_right cI c₀; linarith
  obtain ⟨L₆, hL₆⟩ := hc₂ c₁ c10 k1
  obtain ⟨L₂, L20, hL₂⟩ := strip_br (θ := θ) (a₀ := hl / 2) (b₀ := yO) (a := hl) (b := ya) (x₀ :=
      kb) (by positivity) (by linarith) aO hO hly.le
  refine ⟨L₂ + L₅ + L₆, fun φ Θ X W B₀ Z gd zo N κ hκ k hk O hO' => ?_⟩
  have hnn : n (N + 1) ≤ n (N + 2) := Nat.le_of_dvd (F.pos _) (F.dvd _)
  have hlam : κ ∈ Icc 1 (n (N + 2)) := ⟨hκ.1, hκ.2.trans hnn⟩
  have hp : Rz.ptl (n (N + 1)) κ = κ := by
    have h1 := hκ.1; have h2 := hκ.2
    rw [Rz.ptl, Nat.mod_eq_of_lt (by omega)]; omega
  obtain ⟨b1, b2, b3, b4⟩ := W.bk_ok F Z hθ N κ hκ
  obtain ⟨d1, d2, d3, d4⟩ := W.tt_ok F (N := N) hlam
  have ot := gd.t N κ hlam
  rw [hp] at d1 d2 d3 d4 ot
  have ob := W.bk_on F gd zo N κ hκ
  have P1 := (W.pj_maps F N (κ := κ)).1
  have pp : Px (φ N (Rz.ptl (n N) κ)) = Px (φ N κ) := by rw [X.per N _ κ (Rz.ptl_mod hκ.1)]
  rw [pp] at b3
  have bm : ∀ ζ ∈ S θ, ∀ r : ℝ, W.pj N κ (W.bk B₀ N κ ζ) ∈ DN c n φ N κ r ↔ ζ.im < r :=
      fun ζ hζ r => by
    rw [b3 ζ hζ]; exact px_mem (X.ext _ _) hζ.1
  have dm : ∀ ζ ∈ S θ, ∀ r : ℝ, W.pj N κ (W.T N κ ζ) ∈ DN c n φ (N + 1) κ r ↔ ζ.im < r :=
      fun ζ hζ r => by
    rw [d3 ζ hζ]; exact px_mem (X.ext _ _) hζ.1
  have R₁ := W.ring F N hκ.1
  have R₂ := W.ring F (N + 1) hκ.1
  rw [hp] at R₂
  have dpos : ∀ κ', 0 < diam (Bs c n (N + 1) κ') := F.diam_pos (N + 1)
  -- the holes are deep
  have hole : ∀ z κ', ‖z - pt c κ'‖ ≤ c₁ * diam (Bs c n (N + 1) κ') / r → z ∈ DN c n φ (N + 1)
      κ' (min a₆ (hl / 2)) := fun z κ' h => by
    obtain ⟨X', σ', E', hX', PX', G, -, -, -⟩ := F.fill (N + 1) κ'
    have R' : IsRing c n (N + 1) κ' PX' := ⟨_, G.ac⟩
    refine hsI φ Θ X _ _ _ R' (D_mono (min_le_left _ _) (hcI _ _ _ R' _ (F.orb (N + 1) κ') ?_))
    rw [mem_ball, dist_eq_norm]
    have h1 : c₁ * diam (Bs c n (N + 1) κ') / r ≤ c₁ * diam (Bs c n (N + 1) κ') :=
        div_le_self (mul_nonneg c10.le (dpos κ').le) hr.le
    exact (h.trans h1).trans_lt (mul_lt_mul_of_pos_right k3 (dpos κ'))
  have imh : ∀ r : ℝ, ((r : ℂ) * I).im = r := fun r => by simp
  have mh := im_mem (θ := θ) ⟨hl0, hlθ⟩
  have ma : ((ya : ℂ) * I + k) ∈ S θ := by constructor <;> simp <;> linarith
  -- along the ring
  have p1 := hL₂ (W.pj N κ) _ O P1 b1 b2 (fun ζ hζ z1 z2 => by
    refine hO' ⟨(bm ζ hζ _).2 z2, fun κ' _ h3 => ?_⟩
    by_contra! h4
    have h5 := dn_sub F X N 1 h3 _ (hole _ κ' h4)
    have := (bm ζ hζ _).1 (dn_le (min_le_right _ _) h5); linarith) (ya * I + k) (hl * I)
        (by simpa only [add_im, imh, intCast_im, add_zero, mem_Icc, Std.le_refl, and_true]
          using hly.le)
        (by simpa only [imh, mem_Icc, Std.le_refl, true_and] using hly.le) (by simpa using hk)
  -- over the ring
  have p2 := hP₂ φ Θ X W N κ hκ.1 O (fun z hz h4 => by
      refine hO' ⟨hst φ Θ X _ _ _ R₁ (D_mono (min_le_left _ _) hz), fun κ' _ h3 => ?_⟩
      by_contra! h5
      exact h4 κ' h3 (dn_le (min_le_left _ _) (hole _ κ' h5))) _ _ (mem_ball1.1 (b2 mh))
          (mem_ball1.1 (d2 mh))
    (hD₂ _ b1 b2 _ (b4.trans (le_max_left _ _)) _ ⟨le_rfl, le_rfl⟩) (hD₂ _ d1 d2 _ (d4.trans
        (le_max_right _ _)) _ ⟨le_rfl, le_rfl⟩) (ob _ mh) (ot _ mh)
    (h2 φ Θ X _ _ _ R₁ ((bm _ mh _).2 (by rw [imh]; exact hla))) (h2 φ Θ X _ _ _ R₁ (dn_sub F X N
        1 rfl _ ((dm _ mh _).2 (by rw [imh]; exact hla))))
  obtain ⟨γ, g1, g2⟩ := p1.trans p2
  -- the last part
  have xn : Real.exp (2 * π * hl) = ‖CoverFacts.ex (hl * I)‖ := by rw [CoverFacts.ex_norm, imh]
  have q1 : φ (N + 1) κ (CoverFacts.ex (hl * I)) ∈ D (Bs c n (N + 1) κ) (W.PX (N + 1) κ) (s / 2)
      := by
    refine h2 φ Θ X _ _ _ R₂ ?_
    exact (px_mem (X.ext (N + 1) κ) mh.1).2 (by rw [imh]; exact hla)
  obtain ⟨g', ⟨u1, u2, u3, u4⟩, u5⟩ := hL₆ φ Θ X.ext (N + 1) κ _ R₂ (CoverFacts.ex (hl * I))
      xn.le q1
  have dκ := dpos κ
  have ρ0 : 0 < c₁ * diam (Bs c n (N + 1) κ) := by positivity
  have ρr : 0 < c₁ * diam (Bs c n (N + 1) κ) / r := by positivity
  have inb : ∀ z, ‖z - pt c κ‖ ≤ c₁ * diam (Bs c n (N + 1) κ) → z ∈ D (Bs c n (N + 1) κ)
      (W.PX (N + 1) κ) s := fun z hz =>
    hc₀ _ _ _ R₂ _ (F.orb (N + 1) κ) (by
      rw [mem_ball, dist_eq_norm]
      exact hz.trans_lt (mul_lt_mul_of_pos_right k4 dκ))
  obtain ⟨o1, o2, o3⟩ := less_hole F sp ss R₂ ρr fun z hz => inb z (by
    rw [mem_closedBall, dist_eq_norm] at hz; exact hz.trans (div_le_self ρ0.le hr.le))
  have sub : {z | z ∈ D (Bs c n (N + 1) κ) (W.PX (N + 1) κ) s ∧ c₁ * diam (Bs c n (N + 1) κ)
      / r < ‖z - pt c κ‖} ⊆ O := by
    rintro z ⟨h1, h3⟩
    refine hO' ⟨dn_sub F X N 1 rfl _ (hst φ Θ X _ _ _ R₂ (D_mono (min_le_left _ _) h1)),
        fun κ' hκ' _ => ?_⟩
    by_cases h4 : κ = κ'
    · subst h4; exact h3
    by_contra! h5
    obtain ⟨X', σ', E', hX', PX', G, -, -, -⟩ := F.fill (N + 1) κ'
    have R' : IsRing c n (N + 1) κ' PX' := ⟨_, G.ac⟩
    refine disjoint_left.1 (F.sib (icc_mod hκ hκ' h4) R₂ R' ss.le) h1 (hc₀ _ _ _ R' _ (F.orb (N +
        1) κ') ?_)
    rw [mem_ball, dist_eq_norm]
    exact (h5.trans (div_le_self (mul_nonneg c10.le (dpos κ').le) hr.le)).trans_lt
        (mul_lt_mul_of_pos_right k4 (dpos κ'))
  have e1 : (W.pj N κ ∘ γ) 1 = g' 0 := by
    rw [u3, Function.comp, g1.2.2.2, d3 _ mh]; rfl
  have e0 : (W.pj N κ ∘ γ) 0 = Px (φ N κ) (ya * I) := by
    rw [Function.comp, g1.2.2.1, b3 _ ma, Px, Px]; congr 1; exact (CoverFacts.ex_eq.2 ⟨k, rfl⟩).symm
  have bp := g2.cat (u5.mono' o1 o2 o3 sub) e1
  refine ⟨γ, g', g1, ⟨u1, fun v hv => ⟨(u2 hv).1, fun h => ?_⟩, u3, u4⟩, fun v hv => inb _ ?_,
      ⟨bp.1, bp.2.1, by rw [cat_zero, e0], by rw [cat_one, u4]⟩, bp⟩
  · have := (u2 hv).2
    rw [mem_singleton_iff.1 h, sub_self, norm_zero] at this; linarith
  · rw [add_sub_cancel_left, norm_mul, norm_real, norm_real, Real.norm_of_nonneg (by linarith
      [hv.2]), Real.norm_of_nonneg ρ0.le]
    nlinarith [hv.1]

end MLC.Bus
