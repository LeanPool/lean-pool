/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.BuY

/-! # True arcs, XVI: the pieces of the paths `τ`

`Ot N i l yO yI` = the points in the collar of height `yO` of the bush `i` of the level `N`, not
in the collars of height `yI` of the bushes of the level `N + l` in it.
`pieces`: **for `l` large the paths from the ring of a bush of the level `N + m` to the rings of
its holes, `m < l`, can be taken in this set, with a uniform bound.** The first `l₂` pieces are
near their bush, in a thin collar; the
others are in a collar of fixed height, which is deep in the bush of the level `N`. The holes of
the level `N + l` are deep in the holes near the first pieces, and not near the points at bounded
distance for the last pieces. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real
open MLC.ArmLoop hiding cat
open MLC.Funnel MLC.Cusp MLC.CoverFacts MLC.Pt MLC.Rd MLC.PBw MLC.Re MLC.Fl
open MLC.HC MLC.FinOrb MLC.LitRen
open MLC.Nc (Chain)

noncomputable section
namespace MLC.Bus

/-- The outer neighborhood with the deeper bush neighborhoods removed. -/
def Ot (c : ℂ) (n : ℕ → ℕ) (φ : ℕ → ℕ → ℂ → ℂ) (N i l : ℕ) (yO yI : ℝ) : Set ℂ :=
  {z | z ∈ DN c n φ N i yO ∧ ∀ i', i' % n N = i % n N → z ∉ DN c n φ (N + l) i' yI}

variable {K : ℝ} {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y y' : ℕ → ℂ}
  {pr : ℕ → ℕ → ℕ} {τ e x a : ℕ → ℕ → ℝ} (F : Fam K b c n t t' ρ y)
include F

/-- the bushes of a far level that are not in the bush `κ` are not in its collar -/
lemma other_off {at' : ℝ}
    (hat :
      ∀ φ Θ : ℕ → ℕ → ℂ → ℂ,
        Exs c n φ Θ →
          ∀ N i PX, IsRing c n N i PX → DN c n φ N i at' ⊆ D (Bs c n N i) PX (1 / (4 * K)))
    {φ Θ : ℕ → ℕ → ℂ → ℂ} (X : Exs c n φ Θ) {yI : ℝ} (hy : yI ≤ at') {M r Lv κ : ℕ}
    (hLv : Lv = M + r) {PX : ℂ → ℂ} (R : IsRing c n M κ PX) {z : ℂ}
    (hz : z ∈ D (Bs c n M κ) PX (1 / (4 * K)))
    (h : ∀ κ', κ' % n M = κ % n M → z ∉ DN c n φ Lv κ' yI) (i' : ℕ) :
    z ∉ DN c n φ Lv i' yI := by
  subst hLv
  by_cases hi : i' % n M = κ % n M
  · exact h i' hi
  intro h1
  have K0 := F.Kpos
  obtain ⟨_, _, _, _, PX', G, -, -, -⟩ := F.fill M i'
  have h2 := hat φ Θ X M i' PX' ⟨_, G.ac⟩ (dn_le hy (dn_sub F X M r rfl _ h1))
  exact
    disjoint_left.1
      (F.sib hi ⟨_, G.ac⟩ R (one_div_le_one_div_of_le (by positivity) (by linarith))) h2 hz

omit F in
private lemma small_collar_heights {a b θ : ℝ} (ha : 0 < a) (hb : 0 < b) (hθ : 0 < θ) :
    let height := min (min a b) θ / 2
    0 < height ∧ height < a ∧ height < b := by
  have hpos := lt_min (lt_min ha hb) hθ
  have hle := min_le_left (min a b) θ
  exact ⟨half_pos hpos, by linarith [min_le_left a b],
    by linarith [min_le_right a b]⟩

omit F in
private lemma piece_heights {θ start middle finish : ℝ} {early l : ℕ} (horder : early < l)
    (hstart : start ∈ Ioo 0 θ) (hmiddle : middle ∈ Ioo 0 θ) (hfinish : finish ∈ Ioo 0 θ) :
    ∃ h : ℕ → ℝ, (∀ m, h m ∈ Ioo 0 θ) ∧ (∀ m ≤ early, h m = start) ∧
      (∀ m, early < m → m < l → h m = middle) ∧ h l = finish := by
  let h : ℕ → ℝ := fun m => if m ≤ early then start else if m < l then middle else finish
  have h01 : ∀ m, m ≤ early → h m = start := fun m hm => by simp only [h, hm, ite_true]
  have h02 : ∀ m, early < m → m < l → h m = middle := fun m hm hm' => by
    simp only [h, not_le.2 hm, hm', ite_true, ite_false]
  have h03 : h l = finish := by simp only [h, show ¬l ≤ early by omega, lt_irrefl, ite_false]
  refine ⟨h, fun m => ?_, h01, h02, h03⟩
  dsimp [h]
  split_ifs <;> assumption

theorem pieces (A : Rz.Acc n t t' pr τ e x a) {θ C C₀ : ℝ} (hθ : 0 < θ) :
    ∃ y₁ : ℝ,
      0 < y₁ ∧
        ∀ ya yO yI ye : ℝ,
          0 < ya →
            ya < yO →
              0 < yI →
                yI < ye →
                  yO ≤ y₁ →
                    ye ≤ y₁ →
                      ∃ l₁ : ℕ,
                        ∀ l ≥ l₁,
                          ∃ (h : ℕ → ℝ) (Lb : ℝ),
                            0 ≤ Lb ∧
                              (∀ m, h m ∈ Ioo 0 θ) ∧
                                h 0 = ya ∧
                                  h l = ye ∧
                                    ∀ φ Θ : ℕ → ℕ → ℂ → ℂ,
                                      Exs c n φ Θ →
                                        ∀ (W : Tw K θ C c n y pr a φ) (B₀ : ℕ → ℂ → ℂ),
                                          W.Zr B₀ C₀ →
                                            W.Good →
                                              W.ZOn B₀ →
                                                ∀ N m,
                                                  m < l →
                                                    ∀ lam ∈ Icc 1 (n (N + m + 2)),
                                                      ∀ O,
                                                        Ot c n φ N lam l yO yI ⊆ O →
                                                          Br (W.pj (N + m) lam) O Lb
                                                            (W.bk B₀ (N + m)
                                                              (pr (N + m) lam) (h m * I))
                                                            (W.T (N + m)
                                                              (Rz.ptl (n (N + m + 1)) lam)
                                                              (h (m + 1) * I)) :=
  by
  have K0 := F.Kpos
  set s₀ := 1 / (4 * K) with hs₀
  have s00 : 0 < s₀ := by positivity
  have s01 : s₀ < 1 / (2 * K) := one_div_lt_one_div_of_lt (by positivity) (by linarith)
  obtain ⟨at', at0, hat⟩ := dt_of_dn F (s := s₀ / 2) (by positivity) (by linarith)
  have hat' :
    ∀ φ Θ : ℕ → ℕ → ℂ → ℂ,
      Exs c n φ Θ →
        ∀ N i PX, IsRing c n N i PX → DN c n φ N i at' ⊆ D (Bs c n N i) PX (1 / (4 * K)) :=
    fun φ Θ X N i PX R => (hat φ Θ X N i PX R).trans (D_mono (by linarith))
  obtain ⟨yM, M0, hyM⟩ := dn_of_dt' F s00 s01
  set Cm := max (max C₀ (C + C)) C with hCm
  set w := min at' θ with hw
  have w0 : 0 < w := lt_min at0 hθ
  have wa : w ≤ at' := min_le_left _ _
  have wθ : w ≤ θ := min_le_right _ _
  set hs := w / 2 with hhs
  have hs0 : 0 < hs := by positivity
  have hsw : hs < w := by linarith
  obtain ⟨D₁, hD₁⟩ := strip_dd (θ := θ) (a := hs) (b := hs) hθ hs0 (by linarith)
  obtain ⟨L₁, L10, a₅, p5, hP₁⟩ :=
    Tw.push_br F (C := C) (pr := pr) (a := a) hθ s00 s01 (Cm + D₁)
  refine ⟨min hs a₅, lt_min hs0 p5, fun ya yO yI ye a0 aO i0 ie hO he => ?_⟩
  have Os : yO ≤ hs := hO.trans (min_le_left _ _)
  have es : ye ≤ hs := he.trans (min_le_left _ _)
  have e5 : ye ≤ a₅ := he.trans (min_le_right _ _)
  obtain ⟨l₂, hl₂⟩ :=
    dn_deep F M0
      (a0.trans aO)
        -- the thin collar
  obtain ⟨st, st0, hst⟩ := dn_of_dt F (a0.trans aO)
  set s := min st s₀ with hsd
  have sp : 0 < s := lt_min st0 s00
  have ss : s ≤ s₀ := min_le_right _ _
  obtain ⟨a₂, p2, h2⟩ := dt_of_dn F (s := s / 2) (by positivity) (by linarith)
  let hl := min (min a₂ ya) θ / 2
  obtain ⟨hl0, hla, hly⟩ : 0 < hl ∧ hl < a₂ ∧ hl < ya := small_collar_heights p2 a0 hθ
  obtain ⟨L₂, L20, hL₂⟩ :=
    strip_br (θ := θ) (a₀ := hl / 2) (b₀ := yO) (a := hl) (b := ya) (x₀ := 0)
      (by positivity) (by linarith) aO (by linarith) hly.le
  obtain ⟨L₃, L30, hL₃⟩ :=
    strip_br (θ := θ) (a₀ := hl / 2) (b₀ := w) (a := ya) (b := hs) (x₀ := 0) (by positivity)
      (by linarith) hsw wθ (by linarith)
  obtain ⟨L₄, L40, hL₄⟩ :=
    strip_br (θ := θ) (a₀ := yI) (b₀ := w) (a := ye) (b := hs) (x₀ := 0) i0.le ie hsw wθ es
  obtain ⟨D₂, hD₂⟩ := strip_dd (θ := θ) (a := hl) (b := hl) hθ hl0 (by linarith)
  obtain ⟨L₅, L50, a₆, p6, hP₂⟩ :=
    Tw.push_br F (C := C) (pr := pr) (a := a) hθ sp (by linarith) (Cm + D₂)
  obtain ⟨l₃, hl₃⟩ := dn_deep F i0 (lt_min p6 (half_pos hl0))
  refine ⟨l₂ + l₃ + 2, fun l hll => ?_⟩
  obtain ⟨h, hh, h01, h02, h03⟩ := piece_heights (by omega : l₂ < l)
    (⟨a0, by linarith⟩ : ya ∈ Ioo 0 θ) (⟨hs0, by linarith⟩ : hs ∈ Ioo 0 θ)
    (⟨i0.trans ie, by linarith⟩ : ye ∈ Ioo 0 θ)
  refine ⟨h, L₁ + L₂ + L₃ + L₄ + L₅ + L₂, by positivity, hh, h01 0 (Nat.zero_le _), h03,
    fun φ Θ X W B₀ Z gd zo N m hm lam hlam O hO' => ?_⟩
  -- The two rings.
  obtain ⟨q1, q2⟩ := A.mem (N + m) lam hlam
  obtain ⟨b1, b2, b3, b4⟩ := W.bk_ok F Z hθ (N + m) _ q1
  obtain ⟨d1, d2, d3, d4⟩ := W.tt_ok F (N := N + m) hlam
  have ej : W.pj (N + m) (pr (N + m) lam) = W.pj (N + m) lam := W.pj_congr q1.1 hlam.1 q2
  have ob : ∀ ζ ∈ S θ, W.OnR (N + m) lam (W.bk B₀ (N + m) (pr (N + m) lam) ζ) := fun ζ hζ =>
    by
    have := W.bk_on F gd zo (N + m) _ q1 ζ hζ
    rwa [Tw.OnR, ptl_congr q1.1 hlam.1 q2] at this
  have P1 := (W.pj_maps F (N + m) (κ := lam)).1
  have bm :
    ∀ ζ ∈ S θ,
      ∀ r : ℝ,
        W.pj (N + m) lam (W.bk B₀ (N + m) (pr (N + m) lam) ζ) ∈ DN c n φ (N + m) lam r ↔
          ζ.im < r :=
    fun ζ hζ r =>
    by
    rw [← ej, b3 ζ hζ, ←
      dn_congr X
        (show Rz.ptl (n (N + m)) (pr (N + m) lam) % n (N + m) = lam % n (N + m) from
          (Rz.ptl_mod q1.1).trans q2)]
    exact px_mem (X.ext _ _) hζ.1
  have dm :
    ∀ ζ ∈ S θ,
      ∀ r : ℝ,
        W.pj (N + m) lam (W.T (N + m) (Rz.ptl (n (N + m + 1)) lam) ζ) ∈
            DN c n φ (N + m + 1) lam r ↔
          ζ.im < r :=
    fun ζ hζ r =>
    by
    rw [d3 ζ hζ, ← dn_congr X (Rz.ptl_mod (m := n (N + m + 1)) hlam.1)]
    exact px_mem (X.ext _ _) hζ.1
  have R₁ := W.ring F (N + m) hlam.1
  have mem_at (k : ℕ) (hk : k ≤ l) (z : ℂ) (hz : z ∈ DN c n φ N lam yO)
      (hD : z ∈ W.DT (N + k) lam s₀)
      (havoid : ∀ κ', κ' % n (N + k) = lam % n (N + k) → z ∉ DN c n φ (N + l) κ' yI) :
      z ∈ O :=
    hO' ⟨hz, fun i' _ => other_off F hat' X (by linarith)
      (show N + l = N + k + (l - k) by omega) (W.ring F (N + k) hlam.1) hD havoid i'⟩
  have up₁ : ∀ z r, r ≤ yO → z ∈ DN c n φ (N + m) lam r → z ∈ DN c n φ N lam yO :=
    fun z r hr h => dn_sub F X N m rfl _ (dn_le hr h)
  have dp_at (k : ℕ) (z : ℂ) (hk : l₂ ≤ k) (hD : z ∈ W.DT (N + k) lam s₀) :
      z ∈ DN c n φ N lam yO :=
    hl₂ k hk φ Θ X N lam lam rfl (hyM φ Θ X _ _ _ (W.ring F (N + k) hlam.1) hD)
  have dt_at (k : ℕ) (z : ℂ) (hz : z ∈ DN c n φ (N + k) lam w) :
      z ∈ W.DT (N + k) lam s₀ := hat' φ Θ X _ _ _ (W.ring F (N + k) hlam.1) (dn_le wa hz)
  have no_at (k : ℕ) (hk : k ≤ l) (z : ℂ) (hd : l₃ ≤ l - k)
      (hz : z ∉ DN c n φ (N + k) lam (hl / 2)) :
      ∀ κ', κ' % n (N + k) = lam % n (N + k) → z ∉ DN c n φ (N + l) κ' yI := by
    intro κ' hκ h1
    rw [show N + l = N + k + (l - k) by omega] at h1
    exact hz (dn_le (min_le_right _ _) (hl₃ _ hd φ Θ X _ _ _ hκ h1))
  have hC1 : dd 0 (W.bk B₀ (N + m) (pr (N + m) lam) ((θ / 2 : ℝ) * I)) ≤ Cm :=
    b4.trans (le_max_left _ _)
  have hC2 : dd 0 (W.T (N + m) (Rz.ptl (n (N + m + 1)) lam) ((θ / 2 : ℝ) * I)) ≤ Cm :=
    d4.trans (le_max_right _ _)
  have imh : ∀ r : ℝ, ((r : ℂ) * I).im = r := fun r => by simp
  have reh : ∀ r r' : ℝ, |((r : ℂ) * I).re - ((r' : ℂ) * I).re| ≤ 0 := fun r r' => by
    simp
  -- The push at the fixed height.
  have late :
    l₂ ≤ m →
      Br (W.pj (N + m) lam) O L₁ (W.bk B₀ (N + m) (pr (N + m) lam) (hs * I))
        (W.T (N + m) (Rz.ptl (n (N + m + 1)) lam) (hs * I)) :=
    fun hm2 => by
    have mh := im_mem (θ := θ) ⟨hs0, by linarith⟩
    refine
      hP₁ φ Θ X W (N + m) lam hlam.1 _ (fun z hz h4 => ?_) _ _ (mem_ball1.1 (b2 mh))
        (mem_ball1.1 (d2 mh)) (hD₁ _ b1 b2 _ hC1 _ ⟨le_rfl, le_rfl⟩)
        (hD₁ _ d1 d2 _ hC2 _ ⟨le_rfl, le_rfl⟩) (ob _ mh) (gd.t _ _ hlam _ mh) ?_ ?_
    · refine mem_at m hm.le z (dp_at m z hm2 hz) hz fun κ' hκ' h5 => h4 κ' hκ' ?_
      rw [show N + l = N + m + 1 + (l - m - 1) by omega] at h5
      exact dn_le (by linarith) (dn_sub F X _ _ rfl _ h5)
    · exact hat φ Θ X _ _ _ R₁ ((bm _ mh _).2 (by rw [imh]; linarith))
    · exact
        hat φ Θ X _ _ _ R₁
          (dn_sub F X (N + m) 1 rfl _ ((dm _ mh _).2 (by rw [imh]; linarith)))
  rcases lt_trichotomy m l₂ with hm2 | hm2 | hm2
  · -- The first pieces.
    rw [h01 m hm2.le, h01 (m + 1) hm2]
    have mh := im_mem (θ := θ) ⟨hl0, by linarith⟩
    have p1 :=
      hL₂ (W.pj (N + m) lam) _ O P1 b1 b2
        (fun ζ hζ z1 z2 =>
          by
          refine
            mem_at m hm.le _ (up₁ _ yO le_rfl ((bm ζ hζ _).2 z2))
              (dt_at m _ ((bm ζ hζ _).2 (by linarith))) (no_at m hm.le _ (by omega) fun h5 => ?_)
          have := (bm ζ hζ _).1 h5; linarith)
        (ya * I) (hl * I) (by rw [imh]; exact ⟨hly.le, le_rfl⟩)
        (by rw [imh]; exact ⟨le_rfl, hly.le⟩) (reh _ _)
    have p3 :=
      hL₂ (W.pj (N + m) lam) _ O P1 d1 d2
        (fun ζ hζ z1 z2 =>
          by
          refine
            mem_at (m + 1) hm _ (up₁ _ yO le_rfl (dn_sub F X (N + m) 1 rfl _ ((dm ζ hζ _).2 z2)))
              (dt_at (m + 1) _ ((dm ζ hζ _).2 (by linarith)))
              (no_at (m + 1) hm _ (by omega) fun h5 => ?_)
          have := (dm ζ hζ _).1 h5; linarith)
        (hl * I) (ya * I) (by rw [imh]; exact ⟨le_rfl, hly.le⟩)
        (by rw [imh]; exact ⟨hly.le, le_rfl⟩) (reh _ _)
    have p2 :=
      hP₂ φ Θ X W (N + m) lam hlam.1 O
        (fun z hz h4 =>
          by
          refine
            mem_at m hm.le z (up₁ z yO le_rfl (hst φ Θ X _ _ _ R₁ (D_mono (min_le_left _ _) hz)))
              (D_mono ss hz) fun κ' hκ' h5 => h4 κ' hκ' ?_
          rw [show N + l = N + m + 1 + (l - m - 1) by omega] at h5
          exact dn_le (min_le_left _ _) (hl₃ _ (by omega) φ Θ X _ _ _ rfl h5))
        _ _ (mem_ball1.1 (b2 mh)) (mem_ball1.1 (d2 mh))
        (hD₂ _ b1 b2 _ hC1 _ ⟨le_rfl, le_rfl⟩) (hD₂ _ d1 d2 _ hC2 _ ⟨le_rfl, le_rfl⟩)
        (ob _ mh) (gd.t _ _ hlam _ mh)
        (h2 φ Θ X _ _ _ R₁ ((bm _ mh _).2 (by rw [imh]; exact hla)))
        (h2 φ Θ X _ _ _ R₁
          (dn_sub F X (N + m) 1 rfl _ ((dm _ mh _).2 (by rw [imh]; exact hla))))
    exact ((p1.trans p2).trans p3).le (by linarith)
  · -- Move to the fixed height.
    rw [h01 m hm2.le, h02 (m + 1) (by omega) (by omega)]
    have p1 :=
      hL₃ (W.pj (N + m) lam) _ O P1 b1 b2
        (fun ζ hζ z1 z2 => by
          have h6 := dt_at m _ ((bm ζ hζ _).2 z2)
          refine mem_at m hm.le _ (dp_at m _ hm2.ge h6) h6 (no_at m hm.le _ (by omega) fun h5 => ?_)
          have := (bm ζ hζ _).1 h5; linarith)
        (ya * I) (hs * I) (by rw [imh]; exact ⟨le_rfl, by linarith⟩)
        (by rw [imh]; exact ⟨by linarith, le_rfl⟩) (reh _ _)
    exact (p1.trans (late hm2.ge)).le (by linarith)
  · rw [h02 m hm2 hm]
    rcases (show m + 1 ≤ l from hm).lt_or_eq with hm3 | hm3
    · rw [h02 (m + 1) (by omega) hm3]
      exact (late hm2.le).le (by linarith)
    · -- The last piece.
      rw [hm3, h03]
      have p2 :=
        hL₄ (W.pj (N + m) lam) _ O P1 d1 d2
          (fun ζ hζ z1 z2 => by
            have h6 := dt_at (m + 1) _ ((dm ζ hζ _).2 z2)
            refine mem_at (m + 1) hm _ (dp_at (m + 1) _ (by omega) h6) h6 fun κ' hκ' h5 => ?_
            rw [show N + l = N + (m + 1) by omega, dn_congr X hκ'] at h5
            have := (dm ζ hζ _).1 h5; linarith)
          (hs * I) (ye * I) (by rw [imh]; exact ⟨es, le_rfl⟩)
          (by rw [imh]; exact ⟨le_rfl, es⟩) (reh _ _)
      exact ((late hm2.le).trans p2).le (by linarith)

/-- the exterior ring of the bush at the height `ya` is in this set -/
theorem ring_ot {ya yO yI : ℝ} (a0 : 0 < ya) (i0 : 0 < yI) :
    ∃ l₁ : ℕ,
      ∀ l ≥ l₁,
        ∀ φ Θ : ℕ → ℕ → ℂ → ℂ,
          Exs c n φ Θ →
            ∀ N κ,
              ∀ z : ℂ, ya / 2 < z.im → z.im < yO → Px (φ N κ) z ∈ Ot c n φ N κ l yO yI :=
  by
  obtain ⟨l₁, h⟩ := dn_deep F i0 (half_pos a0)
  refine ⟨l₁, fun l hl φ Θ X N κ z h1 h2 => ?_⟩
  have hz : 0 < z.im := by linarith
  refine ⟨(px_mem (X.ext N κ) hz).2 h2, fun i' hi h3 => ?_⟩
  have := (px_mem (X.ext N κ) hz).1 (h l hl φ Θ X N κ i' hi h3)
  linarith

end MLC.Bus
