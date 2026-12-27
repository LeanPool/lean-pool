/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.BuW
public import LeanPool.MandelbrotLocalConnectivity.BuV

/-! # True arcs, XIV: the marks of all accesses, and paths through the levels

* `Tw.pj`: the covering map of the disk of a bush to the plane; `Tw.bk`: **the exterior ring of
  the bush, in its own disk, seen through the access `κ`** (for the level `0` it is given: `Zr`);
* `Tw.up`: the path from the base point of the petal `κ` to the point `Px φ (h * I)` of this ring;
* `cls_L`: two accesses of one bush (the field `L` of `Rz.Arms`);
* `chain_paths`: **bounded pieces in the disks of `l` levels give one path with the class of
  `Rz.DD`** (the field `T`). -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real
open MLC.ArmLoop hiding cat
open MLC.Funnel MLC.Cusp MLC.CoverFacts MLC.Pt MLC.Rd MLC.PBw MLC.Re MLC.Fl
open MLC.HC MLC.FinOrb MLC.LitRen
open MLC.Delay (Om)
open MLC.Nc (Chain)
open MLC.Btt (Rb)

noncomputable section
namespace MLC.Bus

lemma ptl_congr {m a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (h : a % m = b % m) :
    Rz.ptl m a = Rz.ptl m b :=
  by
  have h4 : a - 1 ≡ b - 1 [MOD m] :=
    Nat.ModEq.add_right_cancel' 1
      (by rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb]; exact h)
  exact congrArg (· + 1) h4

/-- the segment in the disk -/
def sg (x x' : ℂ) (s : ℝ) : ℂ := ((1 - s : ℝ) : ℂ) * x + (s : ℝ) * x'
lemma sg_pth {x x' : ℂ} (hx : ‖x‖ < 1) (hx' : ‖x'‖ < 1) : Pth (ball 0 1) x x' (sg x x') :=
  seg_pth (mem_ball1.2 hx) (mem_ball1.2 hx')

lemma bp_const {O : Set ℂ} {z : ℂ} (hz : z ∈ O) {L : ℝ} (h0 : 0 ≤ L) : Bp O L fun _ => z :=
  bp_map (L := L) (G := fun _ => z) (g := fun _ => (0 : ℂ)) (differentiableOn_const _)
    (fun _ _ => hz) continuousOn_const (fun _ _ => mem_ball_self one_pos)
    (by rw [dd_self]; exact h0)

lemma im_mem {θ h : ℝ} (hh : h ∈ Ioo 0 θ) : ((h : ℂ) * I) ∈ S θ := by
  constructor <;> simp [hh.1, hh.2]

namespace Tw
variable {K θ C : ℝ} {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y y' : ℕ → ℂ}
  {Kf : ℕ → Set ℂ} {pr : ℕ → ℕ → ℕ} {τ e x a : ℕ → ℕ → ℝ} {φ : ℕ → ℕ → ℂ → ℂ}

/-- the covering map of the disk of the bush of the level `N` that contains the petal `κ` -/
def pj (W : Tw K θ C c n y pr a φ) (N κ : ℕ) (z : ℂ) : ℂ :=
  W.σ N (Rz.ptl (n N) κ) (W.u N (Rz.ptl (n N) κ) z)

/-- the exterior ring of the bush in its own disk, through the access `κ` -/
def bk (W : Tw K θ C c n y pr a φ) (B₀ : ℕ → ℂ → ℂ) : ℕ → ℕ → ℂ → ℂ
  | 0, κ => B₀ κ
  | N + 1, κ => fun z => W.G N κ (W.T N (Rz.ptl (n (N + 1)) κ) z)

/-- the path from the base point to the ring -/
def up (W : Tw K θ C c n y pr a φ) (B₀ : ℕ → ℂ → ℂ) (N κ : ℕ) (z : ℂ) : ℝ → ℂ :=
  W.pj N κ ∘ sg 0 (W.bk B₀ N κ z)

/-- the rings for the level `0` -/
structure Zr (W : Tw K θ C c n y pr a φ) (B₀ : ℕ → ℂ → ℂ) (C₀ : ℝ) : Prop where
  diff : ∀ κ ∈ Icc 1 (n 1), DifferentiableOn ℂ (B₀ κ) (S θ) ∧ MapsTo (B₀ κ) (S θ) (ball 0 1)
  eq : ∀ κ ∈ Icc 1 (n 1), ∀ z ∈ S θ, W.pj 0 κ (B₀ κ z) = Px (φ 0 (Rz.ptl (n 0) κ)) z
  near : ∀ κ ∈ Icc 1 (n 1), dd 0 (B₀ κ ((θ / 2 : ℝ) * I)) ≤ C₀

variable (W : Tw K θ C c n y pr a φ) {B₀ : ℕ → ℂ → ℂ} {C₀ : ℝ}

lemma pj_congr {N κ κ' : ℕ} (h1 : 1 ≤ κ) (h1' : 1 ≤ κ') (h : κ % n N = κ' % n N) :
    W.pj N κ = W.pj N κ' := by unfold pj; rw [ptl_congr h1 h1' h]

section
variable (F : Fam K b c n t t' ρ y)
include F

lemma pj_maps (N : ℕ) {κ : ℕ} :
    DifferentiableOn ℂ (W.pj N κ) (ball 0 1) ∧ MapsTo (W.pj N κ) (ball 0 1) (Orb c)ᶜ :=
  (W.nf N _ (Rz.ptl_mem (F.pos N) κ)).maps F

lemma pj_zero (N κ : ℕ) (h : 1 ≤ κ) : W.pj N κ 0 = Rz.al c n y N κ :=
  by
  obtain ⟨q, _, h, P, h₀, P₀, v, a, ι, e, -, B⟩ := W.nf N _ (Rz.ptl_mem (F.pos N) κ)
  rw [pj, B.wd.base, B.cusp];
  exact cu_eq (F.chain (N + 1) (by omega)) (by rw [Nat.add_sub_cancel, Rz.ptl_mod ‹1 ≤ κ›])

lemma pj_ptl (N : ℕ) {lam : ℕ} (h : 1 ≤ lam) :
    W.pj N (Rz.ptl (n (N + 1)) lam) = W.pj N lam := by unfold pj; rw [F.ptl_ptl h]

lemma tt_ok {N lam : ℕ} (h : lam ∈ Icc 1 (n (N + 2))) :
    DifferentiableOn ℂ (W.T N (Rz.ptl (n (N + 1)) lam)) (S θ) ∧
      MapsTo (W.T N (Rz.ptl (n (N + 1)) lam)) (S θ) (ball 0 1) ∧
        (∀ z ∈ S θ,
            W.pj N lam (W.T N (Rz.ptl (n (N + 1)) lam) z) =
              Px (φ (N + 1) (Rz.ptl (n (N + 1)) lam)) z) ∧
          dd 0 (W.T N (Rz.ptl (n (N + 1)) lam) ((θ / 2 : ℝ) * I)) ≤ C :=
  by
  have hk := Rz.ptl_mem (F.pos (N + 1)) lam
  refine ⟨(W.T_diff N _ hk).1, (W.T_diff N _ hk).2, fun z hz => ?_, W.T_near N _ hk⟩
  rw [← W.pj_ptl F N h.1]; exact W.T_eq N _ hk z hz

/-- the rings of all levels -/
theorem bk_ok (Z : W.Zr B₀ C₀) (hθ : 0 < θ) :
    ∀ N,
      ∀ κ ∈ Icc 1 (n (N + 1)),
        DifferentiableOn ℂ (W.bk B₀ N κ) (S θ) ∧
          MapsTo (W.bk B₀ N κ) (S θ) (ball 0 1) ∧
            (∀ z ∈ S θ, W.pj N κ (W.bk B₀ N κ z) = Px (φ N (Rz.ptl (n N) κ)) z) ∧
              dd 0 (W.bk B₀ N κ ((θ / 2 : ℝ) * I)) ≤ max C₀ (C + C)
  | 0, κ, h =>
    ⟨(Z.diff κ h).1, (Z.diff κ h).2, Z.eq κ h, (Z.near κ h).trans (le_max_left _ _)⟩
  | N + 1, κ, h => by
    obtain ⟨h1, h2, h3, h4⟩ := W.tt_ok F h
    have g := W.G_self N κ h
    have m := mid_mem hθ
    refine ⟨g.1.comp h1 h2, g.2.comp h2, fun z hz => ?_, le_trans ?_ (le_max_right _ _)⟩
    · exact (W.G_eq N κ h _ (mem_ball1.1 (h2 hz))).trans (h3 z hz)
    · have z0 : ‖(0 : ℂ)‖ < 1 := by simp
      have hT := mem_ball1.1 (h2 m)
      exact
        (dd_tri z0 (g.lt z0) (g.lt hT)).trans
          (add_le_add (W.G_near N κ h) ((g.dd z0 hT).trans h4))

variable (L : Lvs c n t t' ρ y y' Kf) (A : Rz.Acc n t t' pr τ e x a)

lemma up_pth (Z : W.Zr B₀ C₀) (hθ : 0 < θ) {N κ : ℕ} (h : κ ∈ Icc 1 (n (N + 1))) {z : ℂ}
    (hz : z ∈ S θ) :
    Pth (Orb c)ᶜ (Rz.al c n y N κ) (Px (φ N (Rz.ptl (n N) κ)) z) (W.up B₀ N κ z) :=
  by
  obtain ⟨-, h2, h3, -⟩ := W.bk_ok F Z hθ N κ h
  have M := W.pj_maps F N (κ := κ)
  have := pth_map M.1.continuousOn M.2 (sg_pth (x := 0) (by simp) (mem_ball1.1 (h2 hz)))
  rwa [W.pj_zero F N κ h.1, h3 z hz] at this

omit F in
/-- the class of an access, for the ring of the hole -/
lemma cls_one (Z : W.Zr B₀ C₀) (hθ : 0 < θ) (F : Fam K b c n t t' ρ y) {N lam : ℕ}
    (h : lam ∈ Icc 1 (n (N + 2))) {z : ℂ} (hz : z ∈ S θ) {γ : ℝ → ℂ}
    (hγ : Pth (ball 0 1) 0 (W.T N (Rz.ptl (n (N + 1)) lam) z) γ) :
    Lnd (Orb c)ᶜ (W.pj N lam ∘ γ) (cat (Rz.dd' c n y pr a N lam) (W.up B₀ (N + 1) lam z)) :=
  W.G_cls N lam h _ _ _ hγ
    (sg_pth (by simp) (mem_ball1.1 ((W.bk_ok F Z hθ (N + 1) lam h).2.1 hz)))

omit F in
/-- **two accesses of one bush** -/
theorem cls_L (Z : W.Zr B₀ C₀) (hθ : 0 < θ) (F : Fam K b c n t t' ρ y) {N κ κ' : ℕ}
    (h : κ ∈ Icc 1 (n (N + 2))) (h' : κ' ∈ Icc 1 (n (N + 2)))
    (e : κ % n (N + 1) = κ' % n (N + 1)) {z : ℂ} (hz : z ∈ S θ) :
    Lnd (Orb c)ᶜ (cat (Rz.dd' c n y pr a N κ) (W.up B₀ (N + 1) κ z))
      (cat (Rz.dd' c n y pr a N κ') (W.up B₀ (N + 1) κ' z)) :=
  by
  have hm := mem_ball1.1 ((W.tt_ok F h).2.1 hz)
  have h1 := W.cls_one Z hθ F h hz (sg_pth (by simp) hm)
  rw [ptl_congr h.1 h'.1 e] at h1 hm
  have h2 := W.cls_one Z hθ F h' hz (sg_pth (by simp) hm)
  have e2 : κ % n N = κ' % n N := by
    have := congrArg (· % n N) e
    simpa only [Nat.mod_mod_of_dvd _ (F.dvd N)] using this
  rw [W.pj_congr h.1 h'.1 e2] at h1
  exact h1.symm.trans h2

omit F in
/-- to another point of the ring -/
lemma up_move (Z : W.Zr B₀ C₀) (hθ : 0 < θ) (F : Fam K b c n t t' ρ y) {N κ : ℕ}
    (h : κ ∈ Icc 1 (n (N + 1))) {z z' : ℂ} (hz : z ∈ S θ) (hz' : z' ∈ S θ) {γ : ℝ → ℂ}
    (hγ : Pth (S θ) z z' γ) :
    Lnd (Orb c)ᶜ (cat (W.up B₀ N κ z) (Px (φ N (Rz.ptl (n N) κ)) ∘ γ)) (W.up B₀ N κ z') :=
  by
  obtain ⟨h1, h2, h3, -⟩ := W.bk_ok F Z hθ N κ h
  have M := W.pj_maps F N (κ := κ)
  have p1 := sg_pth (x := 0) (by simp) (mem_ball1.1 (h2 hz))
  have p2 : Pth (ball 0 1) (W.bk B₀ N κ z) (W.bk B₀ N κ z') (W.bk B₀ N κ ∘ γ) :=
    ⟨h1.continuousOn.comp hγ.1 hγ.2.1, h2.comp hγ.2.1, by simp [hγ.2.2.1], by
      simp [hγ.2.2.2]⟩
  have :=
    lnd_ball (P := (Orb c)ᶜ) M.1.continuousOn M.2 (Rz.pth_cat p1 p2)
      (sg_pth (by simp) (mem_ball1.1 (h2 hz')))
  rw [comp_cat] at this
  refine this.congr (fun s hs => ?_) fun _ _ => rfl
  simp only [PBw.cat]
  split_ifs with h0
  · rfl
  · exact h3 _ (hγ.2.1 ⟨by linarith, by linarith [hs.2]⟩)

include L A in
/--
**paths through the levels**: bounded pieces in the disks give one path, with the class of the arcs
-/
theorem chain_paths (Z : W.Zr B₀ C₀) (hθ : 0 < θ) {O : Set ℂ} {Lb : ℝ} {ζ : ℕ → ℂ}
    (hh : ∀ m, ζ m ∈ S θ) {N i l : ℕ}
    (h0 : ∀ κ, 1 ≤ κ → κ % n N = i → Px (φ N (Rz.ptl (n N) κ)) (ζ 0) ∈ O)
    (hb :
      ∀ m < l,
        ∀ lam ∈ Icc 1 (n (N + m + 2)),
          lam % n N = i →
            Br (W.pj (N + m) lam) O Lb (W.bk B₀ (N + m) (pr (N + m) lam) (ζ m))
              (W.T (N + m) (Rz.ptl (n (N + m + 1)) lam) (ζ (m + 1)))) :
    ∀ m ≤ l,
      ∀ κ ∈ Icc 1 (n (N + m + 1)),
        κ % n N = i →
          ∃ τ₁ : ℝ → ℂ,
            Pth O (Px (φ N (Rz.ptl (n N) κ)) (ζ 0))
                (Px (φ (N + m) (Rz.ptl (n (N + m)) κ)) (ζ m)) τ₁ ∧
              Bp O (m * Lb) τ₁ ∧
                MapsTo τ₁ (Icc 0 1) (Orb c)ᶜ ∧
                  Lnd (Orb c)ᶜ (cat (W.up B₀ N (Rz.prs pr N m κ) (ζ 0)) τ₁)
                    (cat (Rz.DD c n y pr a N m κ) (W.up B₀ (N + m) κ (ζ m))) :=
  fun m => by
  induction m with
  | zero =>
    intro _ κ hκ hi
    have p := W.up_pth F Z hθ hκ (hh 0)
    have h1 := h0 κ hκ.1 hi
    refine
      ⟨fun _ => Px (φ N (Rz.ptl (n N) κ)) (ζ 0),
        ⟨continuousOn_const, fun _ _ => h1, rfl, rfl⟩, bp_const h1 (by simp), fun _ _ => ?_,
        ?_⟩
    · have := p.2.1 i1; rwa [p.2.2.2] at this
    · have a1 := Rz.cat_const p.1 p.2.1
      have a2 := Rz.const_cat p.1 (Rz.ico p.2.1)
      rw [p.2.2.2] at a1
      rw [p.2.2.1] at a2
      exact a1.trans a2.symm
  | succ m ih =>
    intro hm lam hlam hi
    obtain ⟨q1, q2⟩ := A.mem (N + m) lam hlam
    have dv : n N ∣ n (N + m) := by
      clear * - F
      induction m with
      | zero => exact dvd_rfl
      | succ m ih => exact ih.trans (F.dvd (N + m))
    have hi' : pr (N + m) lam % n N = i := by
      rw [← hi, ← Nat.mod_mod_of_dvd _ dv, q2, Nat.mod_mod_of_dvd _ dv]
    obtain ⟨τ₁, t1, t2, t3, t4⟩ := ih (by omega) _ q1 hi'
    obtain ⟨g, g1, g2⟩ := hb m (by omega) lam hlam hi
    obtain ⟨-, b2, b3, -⟩ := W.bk_ok F Z hθ (N + m) _ q1
    obtain ⟨-, d2, d3, -⟩ := W.tt_ok F (N := N + m) hlam
    have ej : W.pj (N + m) (pr (N + m) lam) = W.pj (N + m) lam := W.pj_congr q1.1 hlam.1 q2
    have M := W.pj_maps F (N + m) (κ := lam)
    have pg := pth_map M.1.continuousOn M.2 g1
    have pO :
      Pth O (Px (φ (N + m) (Rz.ptl (n (N + m)) (pr (N + m) lam))) (ζ m))
        (Px (φ (N + m + 1) (Rz.ptl (n (N + m + 1)) lam)) (ζ (m + 1)))
        (W.pj (N + m) lam ∘ g) :=
      ⟨g2.1, g2.2.1, by simp only [Function.comp, g1.2.2.1]; rw [← ej, b3 _ (hh m)], by
        simp only [Function.comp, g1.2.2.2]; rw [d3 _ (hh _)]⟩
    rw [← ej, b3 _ (hh m), ej, d3 _ (hh _)] at pg
    rw [ptl_congr (m := n N) q1.1 hlam.1 (hi'.trans hi.symm)] at t1
    have pt : Pth (Orb c)ᶜ _ _ τ₁ := ⟨t1.1, t3, t1.2.2⟩
    have hd : ∀ k, n k ∣ n (k + 1) := F.dvd
    have hpr := A.prs_mem hd N m _ q1
    have pu := W.up_pth F Z hθ (N := N) hpr.1 (hh 0)
    rw [ptl_congr (m := n N) hpr.1.1 hlam.1 (hpr.2.trans (hi'.trans hi.symm))] at pu
    have pD := Rz.DD_fac F.chain L A N m _ q1
    have pm := W.up_pth F Z hθ q1 (hh m)
    have pd := Rz.dd_fac F.chain L A (N := N + m) hlam
    have pn := W.up_pth F Z hθ (N := N + m + 1) hlam (hh (m + 1))
    have ps := sg_pth (x := 0) (by simp) (mem_ball1.1 (b2 (hh m)))
    refine ⟨cat τ₁ (W.pj (N + m) lam ∘ g), Rz.pth_cat t1 pO, ?_, cat_maps t3 pg.2.1, ?_⟩
    · have := t2.cat g2 (t1.2.2.2.trans pO.2.2.1.symm)
      rwa [show ((m + 1 : ℕ) : ℝ) * Lb = m * Lb + Lb by push_cast; ring]
    · have c1 := W.cls_one Z hθ F hlam (hh (m + 1)) (Rz.pth_cat ps g1)
      rw [comp_cat] at c1
      have c2 :
        Lnd (Orb c)ᶜ (cat (W.up B₀ (N + m) (pr (N + m) lam) (ζ m)) (W.pj (N + m) lam ∘ g))
          (cat (Rz.dd' c n y pr a (N + m) lam) (W.up B₀ (N + m + 1) lam (ζ (m + 1)))) :=
        by rw [up, ej]; exact c1
      exact
        (((Rz.p_as pu pt pg).symm.trans (Rz.p_l (Rz.pth_cat pu pt) pg t4)).trans
              (Rz.p_as pD pm pg)).trans
          ((Rz.p_r pD (Rz.pth_cat pm pg) c2).trans (Rz.p_as pD pd pn).symm)
end
end Tw

end MLC.Bus
