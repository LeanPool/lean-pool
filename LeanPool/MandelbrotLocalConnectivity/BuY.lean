/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.BvG
public import LeanPool.MandelbrotLocalConnectivity.BuU
public import LeanPool.MandelbrotLocalConnectivity.PtZR

/-! # True arcs, XV: where the pieces are

`DN N i y` = the bush `i` of the level `N` with the part `|w| < e^{2π y}` of its exterior
(exterior map `φ N i`).

* `strip_br`: along a strip;
* `away`: **points at bounded distance from `0` in the disk of a bush are not near the holes**, in
  the exterior coordinate of the hole;
* `push_br`: two points at bounded distance over the ring of the bush are joined over the ring,
  not near the holes, with a uniform bound.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real
open MLC.ArmLoop hiding cat
open MLC.Funnel MLC.Cusp MLC.CoverFacts MLC.Pt MLC.Rd MLC.PBw MLC.Re MLC.Fl
open MLC.HC MLC.FinOrb MLC.LitRen
open MLC.Delay (Om)
open MLC.Nc (Chain)
open MLC.Rg (Bsh)

noncomputable section
namespace MLC.Bus

/-! ## 1. Along a strip -/

/-- **a path along a strip that is mapped to the disk** -/
theorem strip_br {θ a₀ b₀ a b x₀ : ℝ} (h0 : 0 ≤ a₀) (h1 : a₀ < a) (h2 : b < b₀)
    (h3 : b₀ ≤ θ) (hab : a ≤ b) :
    ∃ Lb ≥ (0 : ℝ),
      ∀ (Φ B : ℂ → ℂ) (O : Set ℂ),
        DifferentiableOn ℂ Φ (ball 0 1) →
          DifferentiableOn ℂ B (S θ) →
            MapsTo B (S θ) (ball 0 1) →
              (∀ z ∈ S θ, a₀ < z.im → z.im < b₀ → Φ (B z) ∈ O) →
                ∀ z z' : ℂ,
                  z.im ∈ Icc a b →
                    z'.im ∈ Icc a b → |z.re - z'.re| ≤ x₀ → Br Φ O Lb (B z) (B z') :=
  by
  set H := b₀ - a₀ with hH
  have H0 : 0 < H := by rw [hH]; linarith
  obtain ⟨D₁, hD⟩ :=
    sd_bdd (τ := H) (x₀ := x₀) (a := a - a₀) (b := b - a₀) H0 (by linarith) (by linarith)
  refine ⟨max D₁ 0, le_max_right _ _, fun Φ B O hΦ hB hm hO z z' hz hz' hr => ?_⟩
  have ima : ∀ w : ℂ, (w - a₀ * I).im = w.im - a₀ := fun w => by simp
  have imp : ∀ w : ℂ, (w + a₀ * I).im = w.im + a₀ := fun w => by simp
  have low : ∀ {w : ℂ}, w.im ∈ Icc a b → w - a₀ * I ∈ S H := fun {w} hw =>
    ⟨by rw [ima]; linarith [hw.1], by rw [ima]; linarith [hw.2]⟩
  have hi : ∀ {w : ℂ}, w ∈ S H → a₀ < (w + a₀ * I).im ∧ (w + a₀ * I).im < b₀ :=
    fun {w} hw => by rw [imp]; exact ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have hiS : ∀ {w : ℂ}, w ∈ S H → w + a₀ * I ∈ S θ := fun hw =>
    ⟨h0.trans_lt (hi hw).1, (hi hw).2.trans_le h3⟩
  have cv : ∀ t ∈ Icc (0 : ℝ) 1, (z + (t : ℝ) * (z' - z)).im ∈ Icc a b := fun t ht =>
    by
    have : (z + (t : ℝ) * (z' - z)).im = z.im + t * (z'.im - z.im) := by simp
    rw [this]; constructor <;> nlinarith [ht.1, ht.2, hz.1, hz.2, hz'.1, hz'.2]
  have inS : ∀ {w : ℂ}, w.im ∈ Icc a b → w ∈ S θ := fun hw =>
    ⟨by linarith [hw.1], by linarith [hw.2]⟩
  have cg : ContinuousOn (fun t : ℝ => z + (t : ℝ) * (z' - z)) (Icc 0 1) := by fun_prop
  refine
    ⟨fun t => B (z + (t : ℝ) * (z' - z)),
      ⟨hB.continuousOn.comp cg fun t ht => inS (cv t ht), fun t ht => hm (inS (cv t ht)), by
        simp, by simp⟩,
      ?_⟩
  have key :=
    bp_map (O := O) (L := max D₁ 0) (G := fun u => Φ (B (ds H u + a₀ * I))) (g :=
      fun t : ℝ => cs H (z + (t : ℝ) * (z' - z) - a₀ * I))
      (hΦ.comp (hB.comp ((ds_diff H).add_const _) fun u hu => hiS (ds_mem H0 hu))
        fun u hu => hm (hiS (ds_mem H0 hu)))
      (fun u hu => hO _ (hiS (ds_mem H0 hu)) (hi (ds_mem H0 hu)).1 (hi (ds_mem H0 hu)).2)
      ((cs_diff H0).continuousOn.comp (cg.sub continuousOn_const) fun t ht => low (cv t ht))
      (fun t ht => cs_mem H0 (low (cv t ht)))
      (by
        refine le_trans ?_ (le_max_left _ _)
        have :=
          hD (z - a₀ * I) (z' - a₀ * I)
            (by rw [ima]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩)
            (by rw [ima]; exact ⟨by linarith [hz'.1], by linarith [hz'.2]⟩)
            (by simpa using hr)
        simpa [sd] using this)
  refine key.congr fun t ht => ?_
  simp only [Function.comp]
  rw [ds_cs H0 (low (cv t ht)), sub_add_cancel]

/-- distances in a strip that is mapped to the disk -/
lemma strip_dd {θ a b : ℝ} (hθ : 0 < θ) (ha : 0 < a) (hb : b < θ) :
    ∃ D₁ : ℝ,
      ∀ B : ℂ → ℂ,
        DifferentiableOn ℂ B (S θ) →
          MapsTo B (S θ) (ball 0 1) →
            ∀ C : ℝ,
              dd 0 (B ((θ / 2 : ℝ) * I)) ≤ C → ∀ h ∈ Icc a b, dd 0 (B (h * I)) ≤ C + D₁ :=
  by
  obtain ⟨D₁, hD⟩ :=
    sd_bdd (τ := θ) (x₀ := 0) (a := min a (θ / 2)) (b := max b (θ / 2)) hθ (by positivity)
      (max_lt hb (by linarith))
  refine ⟨D₁, fun B h1 h2 C hC h hh => ?_⟩
  have m1 := mid_mem hθ
  have m2 : ((h : ℂ) * I) ∈ S θ := im_mem ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have e : dd (B ((θ / 2 : ℝ) * I)) (B (h * I)) ≤ sd θ ((θ / 2 : ℝ) * I) (h * I) :=
    by
    have G : Self fun u => B (ds θ u) :=
      ⟨h1.comp (ds_diff θ) fun u hu => ds_mem hθ hu, h2.comp fun u hu => ds_mem hθ hu⟩
    have := G.dd (cs_lt hθ m1) (cs_lt hθ m2)
    rwa [ds_cs hθ m1, ds_cs hθ m2] at this
  have f :=
    hD ((θ / 2 : ℝ) * I) (h * I) (by simp)
      (by
        have : ((h : ℂ) * I).im = h := by simp
        rw [this]; exact ⟨(min_le_left _ _).trans hh.1, hh.2.trans (le_max_left _ _)⟩)
      (by simp)
  exact
    (dd_tri (by simp) (mem_ball1.1 (h2 m1)) (mem_ball1.1 (h2 m2))).trans
      (add_le_add hC (e.trans f))

/-! ## 2. The exterior collars -/

lemma px_mem {X : Set ℂ} {φ Θ : ℂ → ℂ} (E : Annul.Ext X φ Θ) {z : ℂ} (hz : 0 < z.im)
    {y : ℝ} : Px φ z ∈ D X (Px φ) y ↔ z.im < y :=
  by
  have h1 := ex_one.2 hz
  rw [mem_ext E, Px, E.Θ_φ _ h1, ex_lt]
  exact ⟨fun h => h (E.φ_notMem _ h1), fun h _ => h⟩

/-- the bush with a part of its exterior -/
def DN (c : ℂ) (n : ℕ → ℕ) (φ : ℕ → ℕ → ℂ → ℂ) (N i : ℕ) (y : ℝ) : Set ℂ :=
  D (Bs c n N i) (Px (φ N i)) y

/-- exterior maps of all bushes, the same for all indices of a bush -/
structure Exs (c : ℂ) (n : ℕ → ℕ) (φ Θ : ℕ → ℕ → ℂ → ℂ) : Prop where
  ext : ∀ N i, Annul.Ext (Bs c n N i) (φ N i) (Θ N i)
  per : ∀ N i i', i % n N = i' % n N → φ N i = φ N i'

section
variable {K : ℝ} {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y y' : ℕ → ℂ}
  (F : Fam K b c n t t' ρ y)

lemma dn_le {φ : ℕ → ℕ → ℂ → ℂ} {N i : ℕ} {a b : ℝ} (h : a ≤ b) :
    DN c n φ N i a ⊆ DN c n φ N i b :=
  D_mono h

lemma dn_congr {φ Θ : ℕ → ℕ → ℂ → ℂ} (X : Exs c n φ Θ) {N i i' : ℕ} (h : i % n N = i' % n N)
    (a : ℝ) : DN c n φ N i a = DN c n φ N i' a := by
  rw [DN, DN, X.per N i i' h, Fam.congr h]

include F

lemma dn_sub {φ Θ : ℕ → ℕ → ℂ → ℂ} (X : Exs c n φ Θ) (N l : ℕ) {i i' : ℕ}
    (h : i' % n N = i % n N) (a : ℝ) : DN c n φ (N + l) i' a ⊆ DN c n φ N i a :=
  by
  rw [← dn_congr X h]
  intro z hz
  refine (mem_ext (X.ext N i')).2 fun h1 => ?_
  have h2 : z ∉ Bs c n (N + l) i' := fun h3 => h1 (F.sub' N l i' h3)
  exact
    (ext_schwarz (X.ext (N + l) i') (X.ext N i') (F.cont (N + l) i').cpt.isClosed
          (F.sub' N l i') h1).trans_lt
      ((mem_ext (X.ext (N + l) i')).1 hz h2)

/-- far levels are deep -/
theorem dn_deep {a₁ a₂ : ℝ} (h1 : 0 < a₁) (h2 : 0 < a₂) :
    ∃ l₁ : ℕ,
      ∀ l ≥ l₁,
        ∀ φ Θ : ℕ → ℕ → ℂ → ℂ,
          Exs c n φ Θ →
            ∀ N i i', i' % n N = i % n N → DN c n φ (N + l) i' a₁ ⊆ DN c n φ N i a₂ :=
  by
  have e1 : 1 < Real.exp (2 * π * a₁) := Real.one_lt_exp_iff.2 (by positivity)
  have e2 : 1 < Real.exp (2 * π * a₂) := Real.one_lt_exp_iff.2 (by positivity)
  obtain ⟨l₁, h⟩ := F.coll_deep e1 (sub_pos.2 e2)
  refine ⟨l₁, fun l hl φ Θ X N i i' hi z hz => ?_⟩
  rw [← dn_congr X hi]
  refine (mem_ext (X.ext N i')).2 fun h3 => ?_
  have := h l hl φ Θ X.ext N i' z (fun h4 => ((mem_ext (X.ext (N + l) i')).1 hz h4).le) h3
  linarith

/-- the exterior collar is in the collar of the ring -/
theorem dt_of_dn {s : ℝ} (s0 : 0 < s) (hs : s < 1 / (2 * K)) :
    ∃ a : ℝ,
      0 < a ∧
        ∀ φ Θ : ℕ → ℕ → ℂ → ℂ,
          Exs c n φ Θ →
            ∀ N i PX, IsRing c n N i PX → DN c n φ N i a ⊆ D (Bs c n N i) PX s :=
  by
  have K0 := F.Kpos
  obtain ⟨a, a0, h⟩ := ext_low (h₁ := 1 / K) s0 (by rw [div_div, mul_comm K]; exact hs)
  exact
    ⟨a, a0, fun φ Θ X N i PX ⟨g, A⟩ =>
      h _ _ _ (X.ext N i) (F.cont N i).cpt (F.cont N i).conn _ _ _ A
        (bsh_off (F.chain (N + 1) (by omega)) i) (F.ring_h A)⟩

theorem dn_of_dt {a : ℝ} (a0 : 0 < a) :
    ∃ s : ℝ,
      0 < s ∧
        ∀ φ Θ : ℕ → ℕ → ℂ → ℂ,
          Exs c n φ Θ →
            ∀ N i PX, IsRing c n N i PX → D (Bs c n N i) PX s ⊆ DN c n φ N i a :=
  by
  obtain ⟨s, s0, h⟩ :=
    F.coll_thin (sub_pos.2 (Real.one_lt_exp_iff.2 (show 0 < 2 * π * a by positivity)))
  refine ⟨s, s0, fun φ Θ X N i PX R z hz => (mem_ext (X.ext N i)).2 fun h1 => ?_⟩
  have := h φ Θ X.ext N i PX R z hz h1; linarith

theorem dn_of_dt' {s : ℝ} (s0 : 0 < s) (hs : s < 1 / (2 * K)) :
    ∃ a : ℝ,
      0 < a ∧
        ∀ φ Θ : ℕ → ℕ → ℂ → ℂ,
          Exs c n φ Θ →
            ∀ N i PX, IsRing c n N i PX → D (Bs c n N i) PX s ⊆ DN c n φ N i a :=
  by
  obtain ⟨M, M1, h⟩ := F.coll_le s0 hs
  have l0 : 0 < Real.log (M + 1) := Real.log_pos (by linarith)
  refine
    ⟨Real.log (M + 1) / (2 * π), by positivity, fun φ Θ X N i PX R z hz =>
      (mem_ext (X.ext N i)).2 fun h1 => ?_⟩
  rw [mul_div_cancel₀ _ (by positivity), Real.exp_log (by linarith)]
  have := h φ Θ X.ext N i PX R z hz h1; linarith

/-- the height of the ring is bounded -/
theorem hx_le :
    ∃ Cx : ℝ,
      ∀ N i,
        ∀ {X : Set ℂ} {σ E : ℂ → ℂ} {hX : ℝ} {PX u : ℂ → ℂ},
          Nf K c n y N i X σ E hX PX u → hX ≤ Cx :=
  by
  obtain ⟨C, _, -, -, -, h⟩ := oneBush b K F.Kpos
  refine ⟨C, fun N i X σ E hX PX u ⟨q, _, hh, P, h₀, P₀, v, a, ι, e, hq, B⟩ => ?_⟩
  have hqb : q ≤ b := by have := F.bdd N; rw [hq, mul_comm b] at this; exact
      Nat.le_of_mul_le_mul_left this (F.pos N)
  have H := B.wd
  obtain ⟨Λ, l1, l2, l3, l4, -⟩ := H.out_lift one_pos
  exact
    (equi_le H.ring.pos H.bd.outer.pos l1 l2 l4).trans
      (h q X _ hh P h₀ P₀ u hX _ v a (-1) ι e hqb H).2.1

namespace Tw
variable {θ C : ℝ} {pr : ℕ → ℕ → ℕ} {a : ℕ → ℕ → ℝ} {φ Θ : ℕ → ℕ → ℂ → ℂ}

omit F in
/-- the collar of the ring -/
def DT (W : Tw K θ C c n y pr a φ) (N κ : ℕ) (s : ℝ) : Set ℂ :=
  D (Bs c n N κ) (W.PX N (Rz.ptl (n N) κ)) s

omit F in
lemma ring (W : Tw K θ C c n y pr a φ) (F : Fam K b c n t t' ρ y) (N : ℕ) {κ : ℕ}
    (h : 1 ≤ κ) : IsRing c n N κ (W.PX N (Rz.ptl (n N) κ)) :=
  by
  obtain ⟨q, _, hh, P, h₀, P₀, v, a, ι, e, hq, B⟩ := W.nf N _ (Rz.ptl_mem (F.pos N) κ)
  have := B.fill.ac
  rw [show Bsh c (n N) (n (N + 1)) (Rz.ptl (n N) κ) = Bsh c (n N) (n (N + 1)) κ from
      Fam.congr (N := N) (Rz.ptl_mod h)] at this
  exact ⟨_, this⟩

/-- **points at bounded distance are not near the holes** -/
theorem away (hθ : 0 < θ) (C₁ : ℝ) :
    ∃ a₃ : ℝ,
      0 < a₃ ∧
        ∀ φ Θ : ℕ → ℕ → ℂ → ℂ,
          Exs c n φ Θ →
            ∀ W : Tw K θ C c n y pr a φ,
              ∀ N,
                ∀ κ ∈ Icc 1 (n (N + 1)),
                  ∀ x, ‖x‖ < 1 → dd 0 x ≤ C₁ → W.pj N κ x ∉ DN c n φ (N + 1) κ a₃ :=
  by
  have e1 : Real.exp (-(π * θ)) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by
      have := mul_pos Real.pi_pos hθ; linarith)
  obtain ⟨R, R1, hR⟩ := norm_le_of_dd (R := Real.exp (-(π * θ))) (S := C + C₁) e1
  set r := max R (1 / 2) with hr
  have r0 : 0 < r := lt_max_of_lt_right (by norm_num)
  have r1 : r < 1 := max_lt R1 (by norm_num)
  have l0 : 0 < Real.log (1 / r) := Real.log_pos (by rw [lt_div_iff₀ r0]; linarith)
  refine ⟨Real.log (1 / r) / (2 * π), by positivity, fun φ Θ X W N κ hκ x hx hd hm => ?_⟩
  obtain ⟨q, _, hh, P, h₀, P₀, v, a', ι, e, hq, B⟩ := W.nf N _ (Rz.ptl_mem (F.pos N) κ)
  have ub := B.wd.bd.univ.maps
  have hE := X.ext (N + 1) κ
  have off : ∀ z ∈ ball (0 : ℂ) 1, W.pj N κ z ∈ (Bs c n (N + 1) κ)ᶜ := fun z hz h =>
    (B.off (ub hz)).2 (F.lit (N + 1) κ h)
  have hN : ∀ z ∈ ball (0 : ℂ) 1, 1 < ‖Θ (N + 1) κ (W.pj N κ z)‖ := fun z hz =>
    hE.Θ_norm _ (off z hz)
  have G : Self fun z => (Θ (N + 1) κ (W.pj N κ z))⁻¹ :=
    by
    refine
      ⟨DifferentiableOn.inv
          ((hE.Θ_diff (F.cont (N + 1) κ).cpt.isClosed).comp (W.pj_maps F N).1 off)
          fun z hz h => ?_,
        fun z hz => mem_ball1.2 ?_⟩
    · have := hN z hz; rw [h, norm_zero] at this; linarith
    · rw [norm_inv]; exact inv_lt_one_of_one_lt₀ (hN z hz)
  have m := mid_mem hθ
  have mT := (W.T_diff N κ hκ).2 m
  have h1 :
    ‖(Θ (N + 1) κ (W.pj N κ (W.T N κ ((θ / 2 : ℝ) * I))))⁻¹‖ = Real.exp (-(π * θ)) :=
    by
    have e2 : W.pj N κ (W.T N κ ((θ / 2 : ℝ) * I)) = Px (φ (N + 1) κ) ((θ / 2 : ℝ) * I) :=
      W.T_eq N κ hκ _ m
    rw [e2, Px, hE.Θ_φ _ (ex_one.2 m.1), norm_inv, CoverFacts.ex_norm, ← Real.exp_neg]
    congr 1; simp; ring
  have z0 : ‖(0 : ℂ)‖ < 1 := by simp
  have h2 :=
    hR _ _ h1.le (G.lt hx)
      ((G.dd (mem_ball1.1 mT) hx).trans
        ((dd_tri (mem_ball1.1 mT) z0 hx).trans
          (add_le_add (by rw [dd_comm]; exact W.T_near N κ hκ) hd)))
  have h3 := (mem_ext hE).1 hm (off x (mem_ball1.2 hx))
  rw [mul_div_cancel₀ _ (by positivity), Real.exp_log (by positivity)] at h3
  have h4 := hN x (mem_ball1.2 hx)
  rw [norm_inv] at h2
  have h5 : ‖Θ (N + 1) κ (W.pj N κ x)‖⁻¹ ≤ r := h2.trans (le_max_left _ _)
  rw [inv_le_comm₀ (by linarith) r0, ← one_div] at h5
  linarith

/-- **the bounded path over the ring of the bush**, not near the holes -/
theorem push_br (hθ : 0 < θ) {s : ℝ} (s0 : 0 < s) (hs : s < 1 / (2 * K)) (C₁ : ℝ) :
    ∃ Lb ≥ (0 : ℝ),
      ∃ a₅ : ℝ,
        0 < a₅ ∧
          ∀ φ Θ : ℕ → ℕ → ℂ → ℂ,
            Exs c n φ Θ →
              ∀ W : Tw K θ C c n y pr a φ,
                ∀ N κ,
                  1 ≤ κ →
                    ∀ O : Set ℂ,
                      (∀ z ∈ W.DT N κ s,
                          (∀ κ', κ' % n N = κ % n N → z ∉ DN c n φ (N + 1) κ' a₅) → z ∈ O) →
                        ∀ x x',
                          ‖x‖ < 1 →
                            ‖x'‖ < 1 →
                              dd 0 x ≤ C₁ →
                                dd 0 x' ≤ C₁ →
                                  W.OnR N κ x →
                                    W.OnR N κ x' →
                                      W.pj N κ x ∈ W.DT N κ (s / 2) →
                                        W.pj N κ x' ∈ W.DT N κ (s / 2) →
                                          Br (W.pj N κ) O Lb x x' :=
  by
  have K0 := F.Kpos
  have q1 : 1 / (2 * K) < 1 / K := one_div_lt_one_div_of_lt K0 (by linarith)
  obtain ⟨Cx, hCx⟩ := hx_le F
  obtain ⟨q₀, q00, hq₀⟩ := F.quot 0
  have : NeZero q₀ := ⟨q00.ne'⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, B₁⟩ :=
    F.bush 0 1 le_rfl (F.pos 0) q₀ hq₀
  obtain ⟨Lb, L0, hL⟩ := push (Cx := Cx) K0 s0 C₁
  obtain ⟨a₃, p3, h3⟩ := away F (C := C) (pr := pr) (a := a) hθ (C₁ + 1)
  obtain ⟨a₄, p4, h4⟩ := dt_of_dn F (s := s / 8) (by positivity) (by linarith)
  refine
    ⟨Lb, L0, min a₃ a₄, lt_min p3 p4,
      fun φ Θ X W N κ hκ O hO x x' hx hx' hd hd' ho ho' hp hp' => ?_⟩
  have nf := W.nf N _ (Rz.ptl_mem (F.pos N) κ)
  have hCX := hCx N _ nf
  obtain ⟨q, _, hh, P, h₀, P₀, v, a', ι, e, hq, B⟩ := nf
  have hB : Bsh c (n N) (n (N + 1)) (Rz.ptl (n N) κ) = Bsh c (n N) (n (N + 1)) κ :=
    Fam.congr (N := N) (Rz.ptl_mod hκ)
  have fil := B.fill
  rw [hB] at fil
  have hhX := B.wd.ringh
  have hsX : s < W.hX N (Rz.ptl (n N) κ) / 2 :=
    by
    have : 1 / (2 * K) = 1 / K / 2 := by rw [div_div, mul_comm]
    linarith
  have ub := B.wd.bd.univ.maps
  have ub' : ∀ z, ‖z‖ < 1 → W.u N (Rz.ptl (n N) κ) z ∈ ball (0 : ℂ) 1 := fun z hz =>
    (ub (mem_ball1.2 hz)).1
      -- up and down
  have up :
    ∀
      w ∈
        W.X N (Rz.ptl (n N) κ) ∪ W.E N (Rz.ptl (n N) κ) '' S (W.hX N (Rz.ptl (n N) κ) / 2),
      ∀ r,
        r ≤ W.hX N (Rz.ptl (n N) κ) / 2 →
          W.σ N (Rz.ptl (n N) κ) w ∈ D (Bs c n N κ) (W.PX N (Rz.ptl (n N) κ)) r →
            w ∈ D (W.X N (Rz.ptl (n N) κ)) (W.E N (Rz.ptl (n N) κ)) r :=
    fun w hw r hr h =>
    by
    obtain ⟨w', h1, h2⟩ :
      ∃ w' ∈ D (W.X N (Rz.ptl (n N) κ)) (W.E N (Rz.ptl (n N) κ)) r,
        W.σ N (Rz.ptl (n N) κ) w' = W.σ N (Rz.ptl (n N) κ) w :=
      by
      rcases h with h | ⟨z, hz, h⟩
      · obtain ⟨w', h1, h2⟩ : _ ∈ W.σ N (Rz.ptl (n N) κ) '' W.X N (Rz.ptl (n N) κ) := by
          rw [fil.img]; exact h
        exact ⟨w', .inl h1, h2⟩
      · exact ⟨_, .inr ⟨z, hz, rfl⟩, by rw [fil.e_lift z (S_mono (by linarith) hz), h]⟩
    exact B.inj (D_mono hr h1) hw h2 ▸ h1
  have down :
    ∀ w,
      ∀ r,
        r ≤ W.hX N (Rz.ptl (n N) κ) →
          w ∈ D (W.X N (Rz.ptl (n N) κ)) (W.E N (Rz.ptl (n N) κ)) r →
            W.σ N (Rz.ptl (n N) κ) w ∈ D (Bs c n N κ) (W.PX N (Rz.ptl (n N) κ)) r :=
    fun w r hr h => by
    rcases h with h | ⟨z, hz, rfl⟩
    · have h1 := mem_image_of_mem (W.σ N (Rz.ptl (n N) κ)) h
      rw [fil.img] at h1; exact .inl h1
    · exact .inr ⟨z, hz, (fil.e_lift z (S_mono hr hz)).symm⟩
  refine
    hL _ _ _ _ _ B.ecv hCX (by linarith) B.wd.big (W.pj N κ) O (W.pj_maps F N).1
      (fun z hz hzt h => ?_) x x' hx hx' hd hd' (up _ ho _ (by linarith) hp)
      (up _ ho' _ (by linarith) hp')
  refine hO _ (down _ _ (by linarith) hzt) fun κ' hκ' h1 => ?_
  rcases h with h | ⟨w, hw, h6, h7⟩
  · -- the representative of `κ'`
    obtain ⟨k, k1, k2, k3⟩ := F.rep (N + 1) κ'
    have ek : k % n N = κ % n N :=
      by
      have := congrArg (· % n N) k3
      simp only [Nat.mod_mod_of_dvd _ (F.dvd N)] at this; exact this.trans hκ'
    have := h3 φ Θ X W N k ⟨k1, k2⟩ z hz h
    rw [W.pj_congr k1 hκ ek] at this
    have h2 := dn_le (min_le_left a₃ a₄) h1
    rw [← dn_congr X k3] at h2
    exact this h2
  · have h9 :=
      h4 φ Θ X N κ _ (W.ring F N hκ) (dn_le (min_le_right _ _) (dn_sub F X N 1 hκ' _ h1))
    have h10 := up _ (D_mono (by linarith) hzt) _ (by linarith) h9
    rw [h7] at h10
    rcases h10 with h10 | ⟨w', hw', h10⟩
    · have : W.E N (Rz.ptl (n N) κ) w ∈ ball 0 1 \ W.X N (Rz.ptl (n N) κ) := by
        rw [← fil.e_img]; exact mem_image_of_mem _ hw
      exact this.2 h10
    · obtain ⟨k, rfl⟩ := fil.e_inj w' (S_mono (by linarith) hw') w hw h10
      have : (w' + (k : ℂ)).im = w'.im := by simp
      rw [this] at h6; exact absurd hw'.2 (not_lt.2 h6)
end Tw
end

end MLC.Bus
