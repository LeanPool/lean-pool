/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WvQ
public import LeanPool.MandelbrotLocalConnectivity.WvO
public import LeanPool.MandelbrotLocalConnectivity.WzB
public import LeanPool.MandelbrotLocalConnectivity.FlP
public import LeanPool.MandelbrotLocalConnectivity.BuR

/-!
# Waves, X: the end point of the first part of a good leaf (E4)

`notes-review/WaveBd-blueprint.md`, package E4 = (6.2), (6.3). Let `s = s₀(q)`, `G = pr (s p) ∘
Pt`. The curve `g = Pt ∘ k` begins at an end `ξ` of the strip with `|ξ - a₀| ≤ 6`. Then `pr (s p)
z`, `z` the start of `g`, is not before the place `2q + 2`.

*Proof.* The rays of the words of `s` digits are a fan at the island (`Cx.fan`). `f^{s n_l}` maps
all of them to one ray, and `f^{s n_l} ∘ G = pr 0 ∘ P` is injective modulo 1 near the lower line.
So all points that `G` maps to the fan are on the
translates of ONE curve, the lift of the ray `α 0` that ends at `a₀` (`Fan.low`). By `Fan.boxes`,
`G` maps the boxes around `a₀ + n`, `|n| ≤ 6`, into the region between the rays with the numbers
`-7` and `7`. These two rays are after the place
`2q + 2`, because `2^s` and `s - 3 ≥ 3q + 2` are large (`pos`), so the closure of the region does
not meet the sector at this place (`behind`).
-/

public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Wv
open MLC.Funnel MLC.CoverFacts MLC.CanonProof MLC.Delay MLC.FinOrb MLC.Rg MLC.PBw MLC.Fl MLC.Wd
open MLC.Btt (Rb)
open MLC.Prim (fill)
open MLC.HC MLC.StarRot

/-- a point that an iterate maps into the filled Julia set is in it -/
lemma fill_back {c : ℂ} (hc : c ∈ M) {k : ℕ} {w : ℂ} (h : (f c)^[k] w ∈ fill c) : w ∈ fill c := by
  by_contra h1
  obtain ⟨θ, u, hu, rfl⟩ := ray_pt hc h1
  rw [(dynM hc).step_iter k θ u hu] at h
  exact (dynM hc).esc _ _ (by positivity) h

/-- **The boxes, for a map that is injective modulo 1 after an iterate.** -/
theorem Fan.low {c : ℂ} {E : Set ℂ} {N : ℤ} {α : ℤ → ℝ} {z : ℤ → ℂ} (F : Fan c E N α z)
    {G : ℂ → ℂ} {h β a₀ : ℝ} {M₀ : ℕ} (hh : 0 < h) (hG : ContinuousOn G (S h)) (hE : ∀ w ∈ S h,
    G w ∉ E) (turn : ∀ m, ∃ k : ℤ, 2 ^ M₀ * α m = β + k)
    (inj : ∃ ε > 0, ∀ w ∈ S h, ∀ w' ∈ S h, w.im < ε → w'.im < ε → (f c)^[M₀] (G w) = (f c)^[M₀]
        (G w') → ∃ n : ℤ, w' = w + n) (per : ∀ w ∈ S h, ∀ n : ℤ, (f c)^[M₀] (G (w + n)) =
        (f c)^[M₀] (G w))
    (low : ∀ v > 0, ∃ ε > 0, ∀ w ∈ S h, w.im < ε → Gr c (G w) < v) (mark : Rm c id G h (α 0) a₀) :
    ∃ δ > 0, δ ≤ h ∧ ∀ j : ℕ, 2 * (j + 1 : ℤ) < N → ∀ n : ℤ, |n| ≤ j → G '' Fan.Bo a₀ δ n ⊆ F.R
        (-(j + 1)) (j + 1) := by
  have X := dynM F.hc
  obtain ⟨ε, hε, inj⟩ := inj
  obtain ⟨σ, hσ, g, gc, gm, gl⟩ := mark
  have gl' : ∀ η > 0, ∀ᶠ v in 𝓝[>] (0 : ℝ), (g v).im < η ∧ |(g v).re - a₀| < 1 / 10 :=
      fun η hη => by
    have h1 := (continuous_im.tendsto _).comp gl
    have h2 := (Continuous.tendsto' (by fun_prop) _ _ (by simp) : Tendsto (fun w : ℂ => |w.re -
        a₀|) (𝓝 (a₀ : ℂ)) (𝓝 0)).comp gl
    rw [ofReal_im] at h1
    exact (h1.eventually (gt_mem_nhds hη)).and (h2.eventually (gt_mem_nhds (by norm_num)))
  obtain ⟨v₀, hv₀, gs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ((gl' ε hε).and (Ioo_mem_nhdsGT hσ))
  have hv₀ : 0 < v₀ := hv₀
  have gS : ∀ v ∈ Ioo 0 v₀, g v ∈ S h := fun v hv => (gm v (gs hv).2).1
  obtain ⟨ε', hε', low⟩ := low v₀ hv₀
  -- all rays of the fan are mapped to one ray
  have T : ∀ m v, 0 < v → (f c)^[M₀] (Rb c (α m) v) = Rb c β (2 ^ M₀ * v) := fun m v hv => by
    obtain ⟨k, hk⟩ := turn m
    rw [X.step_iter M₀ _ _ hv, hk, X.add _ _ (by positivity)]
  have Tg : ∀ v ∈ Ioo 0 v₀, ∀ n : ℤ, (f c)^[M₀] (G (g v + n)) = Rb c β (2 ^ M₀ * v) :=
      fun v hv n => by
    rw [per _ (gS v hv) n, show G (g v) = Rb c (α 0) v from (gm v (gs hv).2).2, T 0 v hv.1]
  set δ := min h (min ε ε') with hδ
  have d0 : 0 < δ := lt_min hh (lt_min hε hε')
  have low' : ∀ w : ℂ, w.im ∈ Ioo 0 δ → w ∈ S h ∧ w.im < ε ∧ w.im < ε' := fun w hw => ⟨⟨hw.1,
      hw.2.trans_le (min_le_left _ _)⟩, hw.2.trans_le ((min_le_right _ _).trans (min_le_left _
      _)), hw.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  -- the points over the fan
  have hit : ∀ w : ℂ, w.im ∈ Ioo 0 δ → ∀ m v, 0 < v → G w = Rb c (α m) v → v ∈ Ioo 0 v₀ ∧ ∃ n : ℤ,
      w = g v + n := fun w hw m v hv e => by
    obtain ⟨w1, w2, w3⟩ := low' w hw
    have h1 := low w w1 w3
    rw [e, X.gr _ _ hv] at h1
    refine ⟨⟨hv, h1⟩, inj _ (gS v ⟨hv, h1⟩) _ w1 (gs ⟨hv, h1⟩).1.1 w2 ?_⟩
    have := Tg v ⟨hv, h1⟩ 0
    rw [Int.cast_zero, add_zero] at this
    rw [this, e, T m v hv]
  have num : ∀ v ∈ Ioo 0 v₀, ∀ n n' : ℤ, |(g v + n').re - (a₀ + n)| < 1 / 10 → n' = n :=
      fun v hv n n' h1 => by
    have h2 := abs_lt.1 (gs hv).1.2
    have h1 := abs_lt.1 h1
    simp only [add_re, intCast_re] at h1
    have h3 : (-1 : ℝ) < ((n' - n : ℤ) : ℝ) := by push_cast; linarith [h1.1, h2.2]
    have h4 : ((n' - n : ℤ) : ℝ) < 1 := by push_cast; linarith [h1.2, h2.1]
    have h3 : (-1 : ℤ) < n' - n := by exact_mod_cast h3
    have h4 : n' - n < (1 : ℤ) := by exact_mod_cast h4
    omega
  -- the ray over a translate of the curve
  have uni : ∀ m, ∀ n : ℤ, ∀ v ∈ Ioo 0 v₀, G (g v + n) = Rb c (α m) v → ∀ u ∈ Ioo 0 v₀,
      G (g u + n) = Rb c (α m) u := fun m n v hv e => by
    refine ArmLoop.lift_eq (q := (f c)^[M₀]) isPreconnected_Ioo (hG.comp ((gc.mono fun u hu => (gs
        hu).2).add continuousOn_const) fun u hu => add_mem (gS u hu) n) ((X.cray _).mono fun u hu
        => hu.1) (fun u hu => ?_) (fun u hu => ?_) hv e
    · refine Bus.inj_iter M₀ (iter_deriv_ne fun i hi h0 => ?_)
      have h1 : (f c)^[i] (G (g u + n)) ∈ fill c := h0 ▸ StarRot.zero_fill F.hc
      have h2 := X.mem_iter h1 (M₀ - i)
      rw [iter_add, Nat.sub_add_cancel hi.le, Tg u hu n] at h2
      exact X.esc _ _ (by have := hu.1; positivity) h2
    · rw [Tg u hu n, T m u hu.1]
  have hS : {w : ℂ | w.im ∈ Ioo 0 δ} ⊆ S h := fun w hw => (low' w hw).1
  refine ⟨δ, d0, min_le_left _ _, F.boxes d0 (hG.mono hS) (fun w hw => hE w (hS hw))
      (fun w hw m v hv e => ?_) (fun w w' hw hw' m m' v v' hv hv' e e' n h1 h2 => ?_) ?_⟩
  · obtain ⟨h1, n, rfl⟩ := hit w hw m v hv e
    refine ⟨n, ?_⟩
    have := (gs h1).1.2
    rwa [add_re, intCast_re, show (g v).re + n - (a₀ + n) = (g v).re - a₀ by ring]
  · obtain ⟨h3, n₁, rfl⟩ := hit w hw m v hv e
    obtain ⟨h4, n₂, rfl⟩ := hit w' hw' m' v' hv' e'
    obtain rfl := num v h3 n n₁ h1
    obtain rfl := num v' h4 _ n₂ h2
    have h5 := (uni m _ v h3 e v' h4).symm.trans e'
    obtain ⟨-, k, hk⟩ := (X.inj _ _ _ _ hv' hv').1 h5
    rw [← F.per] at hk
    rw [F.mono.injective hk]
    exact (Int.modEq_iff_dvd.2 ⟨k, by ring⟩)
  · obtain ⟨v, ⟨h1, h2⟩, h3⟩ := ((gl' δ d0).and (Ioo_mem_nhdsGT hσ)).exists
    exact ⟨g v, v, ⟨(gm v h3).1.1, h1⟩, h2, h3.1, (gm v h3).2⟩

section stage2
variable {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y y' : ℕ → ℂ} {K : ℕ → Set ℂ}
  {x : ℕ → ℂ} {J l p : ℕ} [NeZero p] {U : ℕ → Set ℂ} {C L : ℕ → ZMod p → Set ℂ}
  {Y : ℕ → Set ℂ} {pr fs is : ℕ → ℂ → ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} {a : Arc P h}
  {W δ : ℝ} {Φ : ℂ → ℂ} {X : Set ℝ} {i : ℕ}

/-- the projection at the time `s p`, after `f^{s n_l}` -/
lemma Stg.turn (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i)
    (s : ℕ) {w : ℂ} (hw : w ∈ U (s * p)) :
    (f c)^[s * n l] (pr (s * p) w) = pr 0 (Tw.ft fs 0 (s * p) w) := by
  rw [pr_ft H.stage.tower H.stage.proj _ w hw, ← Function.iterate_mul, ← H.stage.per,
    show s * (p * n (J - 1)) = n (J - 1) * (s * p) by ring]

/-- the flower of the arc in the disk of the tower -/
lemma Stg.fl (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i) {w : ℂ}
    (hw : w ∈ U 0) : w ∈ C 0 a.e ↔ pr 0 w ∈ Bsh c (n l) (n (l + 1)) (i + 1) :=
  by
  obtain ⟨_, _, _, V₀⟩ := H.stage.proj.cover 0
  have hC := H.lvs.ch (l + 1) (by omega)
  rw [H.stage.fl, ← Pt.bsh_congr H.i_eq]
  exact
    ⟨fun h => h.2, fun h =>
      ⟨V₀.mem_k hw (lit_base H.lvs (H.stage.le.trans (Nat.le_succ l)) (Pt.bsh_lit hC _ h)),
        h⟩⟩

/-- the start of a curve that is over the lower line is in the island -/
lemma Stg.start (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i)
    {m : ℕ} {Pt : ℂ → ℂ} (HP : Lifted U C L fs m a Pt) {γ k : ℝ → ℂ} {u v ξ : ℝ}
    (huv : u < v) (km : MapsTo k (Ioo u v) (S (h a.e))) (kg : ∀ y ∈ Ioo u v, γ y = Pt (k y))
    (kl : Tendsto k (𝓝[>] u) (𝓝 (ξ : ℂ))) {z : ℂ} (hz : Tendsto γ (𝓝[>] u) (𝓝 z)) :
    z ∈ Isl U C fs m a.e :=
  by
  have uv : ∀ᶠ w in 𝓝[>] u, w ∈ Ioo u v := Ioo_mem_nhdsGT huv
  by_contra hcon
  obtain ⟨O, O', o1, o2, o3, o4, o5⟩ :=
    SeparatedNhds.of_isCompact_isCompact (Fl.isl_cpt H.stage.tower H.stage.little m a.e)
      isCompact_singleton (disjoint_singleton_right.2 hcon)
  obtain ⟨ε, e1, e2⟩ := HP.low O o1 o3
  have h1 := (continuous_im.tendsto _).comp kl
  rw [ofReal_im] at h1
  obtain ⟨w, w1, w2, w3⟩ :=
    (uv.and
        ((h1.eventually (gt_mem_nhds e1)).and
          (hz.eventually (o2.mem_nhds (o4 rfl))))).exists
  exact disjoint_left.1 o5 (e2 _ (km w1) w2) (kg w w1 ▸ w3)

/-- **The boxes of the lift at the time `s p`.** -/
theorem Stg.boxes (H : Stg b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i)
    {s : ℕ} {Pt : ℂ → ℂ} (HP : Lifted U C L fs (s * p) a Pt) {a₀ : ℝ}
    (HG : Rm c (pr (s * p)) Pt (h a.e) (e1 l n t t' i (s + 1)) a₀) {ζ : ℤ → ℂ}
    (F :
      Fan c (Il c (n l) (n (l + 1)) (K l) i s) (2 ^ s)
        (Fa (n l) (t l) (t' l) (hh (t l) (2 * n l) (t' (l + 1))) i s) ζ)
    (Hx :
      Cx c (y l) (y' l) (y (l + 1)) (y' (l + 1)) (n l) (n (l + 1)) (t l) (t' l) (t (l + 1))
        (t' (l + 1)) (K l) (K (l + 1)) x) :
    ∃ δ' > 0,
      δ' ≤ h a.e ∧
        ∀ j : ℕ,
          2 * (j + 1 : ℤ) < 2 ^ s →
            ∀ m : ℤ,
              |m| ≤ j →
                (fun w => pr (s * p) (Pt w)) '' Fan.Bo a₀ δ' m ⊆ F.R (-(j + 1)) (j + 1) :=
  by
  have Z := H.stage
  have T := Z.tower
  have hc := H.lvs.mem
  have D := dynM hc
  obtain ⟨_, _, _, V₀⟩ := Z.proj.cover 0
  obtain ⟨_, _, _, V₁⟩ := Z.proj.cover (s * p)
  have A := Sd.ac_of (T.holes 0) H.cov a.e
  have key : ∀ w ∈ S (h a.e), (f c)^[s * n l] (pr (s * p) (Pt w)) = pr 0 (P a.e w) :=
    fun w hw => by rw [H.turn s (HP.maps hw).1, HP.comp w hw]
  have islU := Fl.isl_sub T Z.little (s * p) a.e
  have hG : ContinuousOn (fun w => pr (s * p) (Pt w)) (S (h a.e)) :=
    V₁.holo.continuousOn.comp HP.hol.continuousOn fun w hw => (HP.maps hw).1
  refine
    F.low (β := 2 ^ i * hh (t l) (2 * n l) (t' (l + 1))) (M₀ := s * n l) A.h_pos hG
      (fun w hw hw' => ?_) (fun m => ?_) ?_ (fun w hw m => ?_) (fun v hv => ?_) ?_
  · have h1 : (f c)^[s * n l] (pr (s * p) (Pt w)) ∈ Bsh c (n l) (n (l + 1)) (i + 1) := hw'.2
    rw [key w hw] at h1
    exact (A.maps hw).2 (mem_iUnion.2 ⟨_, (H.fl (A.maps hw).1).2 h1⟩)
  · rw [Nat.mul_comm s]; exact fa_turn Hx.L _ i s m
  · obtain ⟨O, o1, o2, -, o4⟩ := V₀.near
    obtain ⟨ε₁, e1, e1'⟩ := A.low O o1 (((Z.fl 0 a.e).le.trans inter_subset_left).trans o2)
    obtain ⟨ε₂, e2, e2'⟩ := A.inj
    refine ⟨min ε₁ ε₂, lt_min e1 e2, fun w hw w' hw' h1 h2 h3 => ?_⟩
    rw [key w hw, key w' hw'] at h3
    exact
      e2' w hw w' hw' (h1.trans_le (min_le_right _ _)) (h2.trans_le (min_le_right _ _))
        (o4 (e1' w hw (h1.trans_le (min_le_left _ _)))
          (e1' w' hw' (h2.trans_le (min_le_left _ _))) h3)
  · rw [key w hw, key _ (CanonProof.add_mem hw m), Pw.per_int A.period m w hw]
  · obtain ⟨ε, e1, e2⟩ :=
      HP.low (U (s * p) ∩ pr (s * p) ⁻¹' {w | Gr c w < v})
        (V₁.holo.continuousOn.isOpen_inter_preimage (T.opn _)
          (isOpen_lt D.gc continuous_const))
        fun w hw =>
        ⟨islU hw, by
          have h1 := Fl.isl_maps T (s * p) a.e hw
          rw [Z.fl] at h1
          have h2 := bsh_sub_fill Hx.L₂ _ _ h1.2
          rw [← H.turn s (islU hw)] at h2
          change Gr c _ < v
          rw [D.gK _ (fill_back hc h2)]; exact hv⟩
    exact ⟨ε, e1, fun w hw h => (e2 w hw h).2⟩
  · rw [Cx.fa_zero]; exact HG

/-- **The region around the numbers `-7 … 7` is after the place `2q + 2`.** -/
theorem last_off {N : ℕ} (S₂ : Nst c (N + 2) n t t' y y' K) (hN : 1 ≤ N)
    (Cn : Chn c N n t t' y K x) {i q s : ℕ} (hq : n (N + 1) = n N * q) (hi : i < n N)
    (hs : 3 * q + 5 ≤ s) {ζ : ℤ → ℂ}
    (F :
      Fan c (Il c (n N) (n (N + 1)) (K N) i s) (2 ^ s)
        (Fa (n N) (t N) (t' N) (hh (t N) (2 * n N) (t' (N + 1))) i s) ζ) :
    Disjoint (closure (F.R (2 ^ s - 7) (7 + 1 * 2 ^ s))) (Gs c N n t t' x i (2 * q + 2)) :=
  by
  have Hx := cx_of S₂ hN Cn
  have D := dynM F.hc
  obtain ⟨-, i2, i3⟩ := Hx.isl_conn hq hi s
  obtain ⟨κ, k1, k2, -, k4, -, k6, k7, -⟩ := Hx.gi_ang hi (2 * q + 2)
  obtain ⟨-, x1, x2⟩ := Hx.gi_ld i (2 * q + 2)
  have p2 : (0 : ℝ) < 2 ^ i := by positivity
  have hq' : n (N + 1) / n N = q := by rw [hq]; exact Nat.mul_div_cancel_left _ Hx.L.hn
  have Po := pos c N n t t' y y' K S₂ hN (2 * q + 2) (s - 3) (by rw [hq']; omega)
  obtain ⟨ρ₁, h1, e1⟩ := Hx.fa_low i (r := s) (by omega)
  obtain ⟨ρ₂, h2, e2⟩ := Hx.fa_high i (r := s) (by omega)
  have P1 := mul_lt_mul_of_pos_left (Po ρ₁ (Ioo_subset_Icc_self h1)).1 p2
  have P2 := mul_lt_mul_of_pos_left (Po ρ₂ (Ioo_subset_Icc_self h2)).2 p2
  rw [← e1] at P1
  rw [← k2] at e2
  rw [k1] at x2
  unfold Gs Wv.e1 Wv.e2 Fan.R
  rw [k1]
  generalize Fa (n N) (t N) (t' N) (hh (t N) (2 * n N) (t' (N + 1))) i s = α at *
  have e7 := F.per 7 1
  rw [Int.cast_one] at e7
  have o7 := F.mono (show (2 ^ s - 7 : ℤ) < 7 + 1 * 2 ^ s by linarith)
  have la : Ld (Rb c) (α 7) (ζ (7 + 1 * 2 ^ s)) := by
    have := D.ld_add (-1) (F.land (7 + 1 * 2 ^ s)); rw [e7] at this; simpa using this
  rw [e7] at o7 ⊢
  have hx : (f c)^[i] (x (2 * q + 2)) ∈ Il c (n N) (n (N + 1)) (K N) i s := by
    rw [Hx.isl_eq hq hi]; exact mem_image_of_mem _ (Hx.x_es hq (by omega))
  exact
    behind c _ _ _ _ _ _ _ _ F.hc F.cpt i2 i3 hx (F.mem _) (F.mem _) P1 (by linarith)
      (by rw [e2]; linarith) o7 la (F.land _) x1 x2

/-- **E4.** -/
theorem endPos : EndPos b c n t t' ρ y y' K x J l p U C L Y pr fs is h P a W δ Φ X i := by
  intro H Pt HP a₀ HG g u v k _ huv _ _ km kg ξ hξ kl z hz
  have Z := H.stage
  have hl := Z.one_le
  have hC := H.lvs.ch (l + 1) (by omega)
  have S₂ : Nst c (l + 2) n t t' y y' K := nst_cut H.nst (by omega) (by omega)
  have Hx := cx_of S₂ hl H.chn
  set q := n (l + 1) / n l with hqd
  have hq : n (l + 1) = n l * q := by rw [hqd, Nat.mul_div_cancel' (S₂.dvd l (by omega))]
  obtain ⟨-, hs, -⟩ := s0_spec (Hx.q_pos hq)
  set s := s0 q with hsd
  have h14 : (14 : ℤ) < 2 ^ s := by
    have : 2 ^ 4 ≤ 2 ^ s := Nat.pow_le_pow_right two_pos (by omega)
    have : 14 < 2 ^ s := by omega
    exact_mod_cast this
  obtain ⟨ζ, F⟩ := Hx.fan hq (r := s) H.i_lt (by omega) (lit_full hC) (_root_.MLC.Pt.lit_cpt hC)
  obtain ⟨δ', d0, -, hb⟩ := H.boxes HP HG.1 F Hx
  -- the box of `ξ`
  set n₀ := round (ξ - a₀) with hn₀
  have r1 := abs_le.1 (abs_sub_round (ξ - a₀))
  rw [← hn₀] at r1
  have r2 : |n₀| ≤ (6 : ℕ) := by
    have h1 : (-7 : ℝ) < n₀ := by linarith [r1.2, hξ.1]
    have h2 : (n₀ : ℝ) < 7 := by linarith [r1.1, hξ.2]
    have h1 : (-7 : ℤ) < n₀ := by exact_mod_cast h1
    have h2 : n₀ < (7 : ℤ) := by exact_mod_cast h2
    rw [abs_le]; constructor <;> push_cast <;> omega
  have hR := hb 6 (by push_cast; linarith) n₀ r2
  have uv : ∀ᶠ w in 𝓝[>] u, w ∈ Ioo u v := Ioo_mem_nhdsGT huv
  have hzU := Fl.isl_sub Z.tower Z.little (s * p) a.e (H.start HP huv km kg kl hz)
  obtain ⟨_, _, _, V₁⟩ := Z.proj.cover (s * p)
  have hzc : Tendsto (fun w => pr (s * p) (g.γ w)) (𝓝[>] u) (𝓝 (pr (s * p) z)) :=
      ((V₁.holo.continuousOn.continuousAt ((Z.tower.opn _).mem_nhds hzU)).tendsto).comp hz
  have hzR : pr (s * p) z ∈ closure (F.R (2 ^ s - 7) (7 + 1 * 2 ^ s)) := by
    refine mem_closure_of_tendsto hzc ?_
    have h1 := (continuous_im.tendsto _).comp kl
    have h2 := (continuous_re.tendsto _).comp kl
    rw [ofReal_im] at h1; rw [ofReal_re] at h2
    filter_upwards [uv, h1.eventually (gt_mem_nhds d0), h2.eventually (Ioo_mem_nhds (a :=
        a₀ + n₀ - 9 / 10) (b := a₀ + n₀ + 9 / 10) (by linarith [r1.1]) (by linarith [r1.2]))]
        with w w1 w2 w3
    have h3 := hR (mem_image_of_mem _ (mem_reProdIm.2 ⟨w3, (km w1).1, w2⟩ : k w ∈ Fan.Bo a₀ δ' n₀))
    rw [kg w w1]
    refine F.R_mono (k := 1) ?_ ?_ ?_ ?_ h3 <;> push_cast <;> linarith
  exact disjoint_left.1 (last_off S₂ hl H.chn hq H.i_lt hs F) hzR
end stage2

end MLC.Wv
