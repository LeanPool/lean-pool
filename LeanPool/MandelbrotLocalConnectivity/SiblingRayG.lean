/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SiblingRayF
public import LeanPool.MandelbrotLocalConnectivity.Sibling21A
public import LeanPool.MandelbrotLocalConnectivity.SiblingRayB
public import LeanPool.MandelbrotLocalConnectivity.SiblingRayE

/-!
# Landing points at the center of an actual component

This supplies the hypothesis `hland` of `Sib21.exists_sb`.

* `hyp_of`: `SibRays.Hyp` (the structures `Center`, `Portrait`, `Arms`, `Plane` of [Jas26b, Lemma
  14.2]) from the setting `ArmLoop.Rays` of Section 11 at the same center.
* `landC_word`: `Sib21.LandC` for every satellite component in a chain, for the words of its root
  (`landC_core`: for the characteristic arc of its root).
* `exists_sb_word`: `Sib21.exists_sb` for the words, with its hypotheses `hland`, `hw`, `hsh`
  proved.

Hypotheses. NEW: `h107` (Proposition 10.7), as in `Sib21.exists_cl`. ACCEPTED, and not used before
in this form: `DouadyFact`. All others are ACCEPTED and used before.
In particular the NEW structure `SibRays.Arms` ([Jas26b, Lemma 5.2(a)]) is proved here for the
actual centers.
-/

@[expose] public section

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.SibRay
open MLC.ArmLoop (Dyn Rays ex norm_ex ex_zero ex_eq)
open MLC.ArmLoop.Rays (exp_ray_norm exp_ray_zero)

/-- **PROVED** (`TnI.douadyFact`) [Dou86, §7, Proposition 1]: tuning of the angles of the dynamic
rays at the boundary of the Fatou component of the critical value, for every center; see
`SibRays.Douady`.
The two assumptions of holomorphy are needed: the fields of `SibRays.Center` also hold for `β i ∘
conj` in place of `β i`, and for these the internal angles have the wrong sign. With them `φ` is
the inverse Böttcher map and
`β i` the inverse internal coordinate, by uniqueness. -/
def DouadyFact : Prop := ∀ (c : ℂ) (n : ℕ) (φ : ℂ → ℂ) (β : ℕ → ℂ → ℂ), SibRays.Center c n φ β →
    DifferentiableOn ℂ φ {w | 1 < ‖w‖} → (∀ i < n, DifferentiableOn ℂ (β i) (ball 0 1)) →
  SibRays.Douady n φ β

section
variable {C p : ℝ} (G : Rays C p)

lemma e_eq_ex (x : ℝ) : SibRays.e x = ex x := by rw [SibRays.e, ex]; congr 1; ring

lemma lands_iff {x : ℝ} {z : ℂ} : SibRays.Lands G.ψ x z ↔ G.ψ (ex x) = z :=
  by
  refine ⟨Sib19.of_lands G, fun h => ?_⟩
  have h2 : ContinuousOn (fun s : ℝ => G.ψ (s * SibRays.e x)) (Ici 1) :=
    G.ψ_cont.comp (by fun_prop) fun s hs => by
      rw [mem_ofPred_eq, SibRays.norm_se (zero_le_one.trans hs)]; exact hs
  have h3 :
    Tendsto (fun s : ℝ => G.ψ (s * SibRays.e x)) (𝓝[>] 1)
      (𝓝 (G.ψ (((1 : ℝ) : ℂ) * SibRays.e x))) :=
    (h2 1 (mem_Ici.2 le_rfl)).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have h4 : G.ψ (((1 : ℝ) : ℂ) * SibRays.e x) = z := by rw [ofReal_one, one_mul, e_eq_ex, h]
  rw [h4] at h3
  exact h3

lemma ray_pt {s : ℝ} (hs : 0 < s) (x : ℝ) :
    G.ψ (s * SibRays.e x) = G.ψ (exp ((Real.log s : ℝ) + 2 * π * x * I)) := by
  rw [ArmLoop.exp_ray, Real.exp_log hs, e_eq_ex]

lemma Ray_eq_ray (x : ℝ) : G.Ray x = SibRays.ray G.ψ x ∪ {G.ψ (ex x)} :=
  by
  ext z; constructor
  · rintro ⟨s, hs, rfl⟩
    rcases hs.eq_or_lt with h | h
    · right; rw [← h, exp_ray_zero]; rfl
    · left
      refine ⟨Real.exp s, Real.one_lt_exp_iff.2 h, ?_⟩
      simp only []
      rw [ray_pt G (Real.exp_pos s), Real.log_exp]
  · rintro (⟨s, hs, rfl⟩ | h)
    · exact ⟨Real.log s, Real.log_nonneg (le_of_lt hs), ray_pt G (one_pos.trans hs) x⟩
    · exact ⟨0, le_rfl, by rw [exp_ray_zero]; exact h⟩

lemma cut_eq {v : ℤ} {a b : ℝ} (ha : G.ψ (ex a) = G.β v 1) (hb : G.ψ (ex b) = G.β v 1) :
    SibRays.cut G.ψ a b (G.β v 1) = G.Ray a ∪ G.Ray b :=
  by
  rw [Ray_eq_ray, Ray_eq_ray, ha, hb, SibRays.cut]
  ext z; simp only [mem_union, mem_singleton_iff]; tauto

/-- the two definitions of the sector agree -/
lemma sector_eq {v : ℤ} {a b : ℝ} (hc : G.Cons v a b) :
    SibRays.sector G.ψ a b (G.β v 1) = G.Sec a b :=
  by
  have h1 :=
    pt_mem G hc (ϑ := (a + b) / 2) ⟨by linarith [hc.lt], by linarith [hc.lt]⟩
      (Real.log_nonneg one_le_two)
  rw [← ray_pt G two_pos] at h1
  rw [SibRays.sector, cut_eq G hc.land_a hc.land_b, ArmLoop.Rays.Sec,
    connectedComponentIn_eq h1]

lemma cons_of {v : ℤ} {a b : ℝ} (h : SibRays.Consec G.ψ a b (G.β v 1)) (hab : b < a + 1) :
    G.Cons v a b :=
  ⟨h.1, hab, (lands_iff G).1 h.2.1, (lands_iff G).1 h.2.2.1, fun θ hθ h1 =>
    h.2.2.2 θ hθ ((lands_iff G).2 h1)⟩

/-- **the hypotheses of [Jas26b, Lemma 14.2] at an actual center** -/
theorem hyp_of (hRM : Ident.RiemannMapping) (P : G.Portrait)
    (Cen : SibRays.Center G.c G.n G.ψ (fun i => G.β i)) {A B k : ℕ} (hk : 2 ≤ k)
    (hA : 0 < A) (hAB : A < B) (hB : B < 2 ^ G.n - 1)
    (hc : G.Cons 1 (SibRays.th G.n A) (SibRays.th G.n B))
    (hw : G.w 1 ∈ G.Sec (SibRays.th G.n A) (SibRays.th G.n B))
    (hmin :
      ∀ v x y,
        x < y →
          y < x + 1 →
            G.ψ (ex x) = G.β v 1 →
              G.ψ (ex y) = G.β v 1 → SibRays.th G.n B - SibRays.th G.n A ≤ y - x)
    (hcard : ∀ v : ℤ, {x ∈ Ico (0 : ℝ) 1 | G.ψ (ex x) = G.β v 1}.ncard = k) :
    SibRays.Hyp G.c G.n k A B G.ψ (fun i => G.β i) (G.β 1 1) :=
  by
  have hit : ∀ (m : ℕ) (i : ℤ), (f G.c)^[m] (G.β i 1) = G.β (i + m) 1 := fun m => by
    induction m with
    | zero => intro i; simp
    | succ m ih =>
      intro i
      rw [iterate_succ_apply', ih, ← ArmWire.f_eq, P.β_f]; congr 1; push_cast; ring
  have hper : ∀ i : ℤ, G.β (i + G.n) 1 = G.β i 1 := fun i => by
    rw [← hit]; have := G.β_F i 1 (by simp); rw [one_pow] at this; exact this
  have hv : ∀ v ∈ SibRays.verts G.c (G.β 1 1), ∃ i : ℤ, v = G.β i 1 := by
    rintro _ ⟨m, rfl⟩
    exact ⟨1 + m, hit m 1⟩
  have hwc : G.c ∈ G.Sec (SibRays.th G.n A) (SibRays.th G.n B) := by
    rwa [← G.w_one]
  have hsec :
    ∀ θ s : ℝ,
      0 ≤ s →
        G.ψ (exp (s + 2 * π * θ * I)) ∈ G.Sec (SibRays.th G.n A) (SibRays.th G.n B) →
          ∃ θ' ∈ Ioo (SibRays.th G.n A) (SibRays.th G.n B), ex θ' = ex θ :=
    P.sec_ray 1 _ _ hc
  refine
    ⟨Cen,
      ⟨hk, hA, hAB, hB, (lands_iff G).2 hc.land_a, (lands_iff G).2 hc.land_b, fun v h => ?_,
        fun v h s t hst => ?_, by rw [sector_eq G hc]; exact hwc⟩,
      ⟨fun i hi => ?_, fun v h s t hst hlt i hi j hj hiv hjv h1 h2 => ?_⟩,
      ⟨fun s x hs h => ?_, fun _ _ => ?_⟩⟩
  · obtain ⟨i, rfl⟩ := hv v h
    simp only [lands_iff]; exact hcard i
  · obtain ⟨i, rfl⟩ := hv v h
    rcases lt_or_ge t (s + 1) with h1 | h1
    · exact hmin i s t hst.1 h1 ((lands_iff G).1 hst.2.1) ((lands_iff G).1 hst.2.2.1)
    · linarith [hc.lt']
  · refine ⟨i + (G.n - 1), ?_⟩
    have h1 := G.n_pos
    simp only []
    rw [hit, ← hper i]; congr 1; push_cast [Nat.cast_sub (show 1 ≤ G.n from h1)]; ring
  · obtain ⟨l, rfl⟩ := hv v h
    have hc' := cons_of G hst hlt
    rw [sector_eq G hc'] at h1 h2
    have key : ∀ i : ℕ, SibRays.arm (G.β i) ⊆ G.Sec s t → G.w i ∈ G.Sec s t := fun i h =>
      h ⟨0, by simp, by simp only [ofReal_zero]; exact G.β_zero i⟩
    have h3 := (G.w_eq _ _).1 ((P.arm_sec l s t hc').2 i j hiv hjv (key i h1) (key j h2))
    have h4 : (i : ℤ) - j = 0 :=
      Int.eq_zero_of_abs_lt_dvd h3
        (by
          have a1 : (i : ℤ) < G.n := by exact_mod_cast hi
          have a2 : (j : ℤ) < G.n := by exact_mod_cast hj
          have a3 : |(i : ℤ) - j| < ((G.n : ℕ) : ℤ) := by rw [abs_lt]; constructor <;> omega
          exact a3)
    omega
  · rw [sector_eq G hc, ray_pt G (one_pos.trans hs)] at h
    obtain ⟨θ', h1, h2⟩ := hsec x _ (Real.log_pos hs).le h
    obtain ⟨m, hm⟩ := ex_eq.1 h2
    exact ⟨m, hm ▸ h1⟩
  · rw [sector_eq G hc]
    have := slit_simply G Cen hc hw hRM hsec
    simpa only [Nat.cast_one] using this

end

section
open MLC.FinOrb MLC.SatRoot MLC.SatAll MLC.SatConf MLC.SatFam MLC.RecordWire MLC.ParamFacts
open MLC.ArcOrder (Boettcher)
open MLC.ArmWire (At Center113)
variable {T : TuningData} {rot : T.P → ℝ} {R : ℂ → ℝ → ℝ → ℂ} {Φ : ℂ → ℂ} {Y : ℂ → ℂ → ℂ}

/-- `Center` for the setting `G` that belongs to a configuration `K` of Section 5 -/
lemma center_at {C C₀ p : ℝ} {K : Config C₀} {G : Rays C p} {P : ℂ → ℂ} {th : ℤ → ℤ → ℝ}
    (S : At K G P th) (hY : Boe Y) (hG : EqOn G.ψ (fun w => Y w G.c) {w | 1 < ‖w‖}) :
    SibRays.Center G.c G.n G.ψ (fun i => G.β i) ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → ArmLoop.f G.c (G.β 0 z) = G.β 1 (z ^ 2) :=
  by
  have hn : G.n = K.k * K.nm := S.n
  have hst :
    ∀ i : ℤ,
      ∀ z : ℂ,
        ‖z‖ < 1 →
          f G.c (G.β i z) = G.β (i + 1) (if ((G.n : ℕ) : ℤ) ∣ i then z ^ 2 else z) :=
    fun i z hz =>
    by
    have h1 : ‖if ((G.n : ℕ) : ℤ) ∣ i then z ^ 2 else z‖ < 1 :=
      by
      split_ifs
      · rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz two_ne_zero
      · exact hz
    rw [S.β i (mem_ball_zero_iff.2 hz), S.β (i + 1) (mem_ball_zero_iff.2 h1), S.c, hn];
    exact K.B_step i z hz
  refine ⟨center_of G hY hG (fun i z hz => ?_) hst, fun z hz => ?_⟩
  · rw [S.β _ (mem_ball_zero_iff.2 hz), S.β _ (mem_ball_zero_iff.2 hz), hn, K.B_per]
  · have h1 : EqOn (fun z => f G.c (G.β 0 z)) (fun z => G.β 1 (z ^ 2)) (ball 0 1) :=
      fun z hz => by
      have := hst 0 z (mem_ball_zero_iff.1 hz)
      rwa [ite_eq_left (dvd_zero _), zero_add] at this
    exact
      h1.of_subset_closure
        ((FinOrb.differentiable_f G.c).continuous.comp_continuousOn (G.β_cont 0))
        ((G.β_cont 1).comp (by fun_prop) fun z hz => by
          rw [mem_closedBall_zero_iff, norm_pow];
          exact pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hz))
        ball_subset_closedBall (by rw [closure_ball _ one_ne_zero])
        (mem_closedBall_zero_iff.2 hz)

/-- the points of the wake orbit at the center are the vertices, and conversely -/
lemma vertex_orbit {C₀ : ℝ} {K : Config C₀} {κ εF : ℝ} (S : SatComp κ εF) {s : ℕ}
    (hv : ∀ i, K.v i = lab (S.ψ 0) S.nm (S.V 0) (i + s)) {y : ℂ}
    (hy : (f (S.ψ 0))^[S.nm] y = y) {j : ℕ} (hj : S.V 0 = (f (S.ψ 0))^[j] y) :
    (∀ v : ℤ, ∃ l : ℕ, K.v v = (f (S.ψ 0))^[l] y) ∧
      ∀ l : ℕ, ∃ v : ℤ, (f (S.ψ 0))^[l] y = K.v v :=
  by
  have hnm := S.core.nm_pos
  refine
    ⟨fun v => ⟨_, by rw [hv, lab, hj, ← iterate_add_apply]⟩, fun l =>
      ⟨((l + (S.nm - 1) * j : ℕ) : ℤ) - s, ?_⟩⟩
  have hV : (f (S.ψ 0))^[S.nm] (S.V 0) = S.V 0 := by
    rw [hj, ← iterate_add_apply, add_comm, iterate_add_apply, hy]
  rw [hv, sub_add_cancel, lab,
    show (((l + (S.nm - 1) * j : ℕ) : ℤ) % S.nm).toNat = (l + (S.nm - 1) * j) % S.nm by
      exact_mod_cast Int.toNat_natCast _,
    show (f (S.ψ 0))^[(l + (S.nm - 1) * j) % S.nm] (S.V 0) = _ from
      IsPeriodicPt.iterate_mod_apply hV _,
    hj, ← iterate_add_apply,
    show l + (S.nm - 1) * j + j = l + S.nm * j
      by
      obtain ⟨n, hn⟩ : ∃ n, S.nm = n + 1 := ⟨S.nm - 1, by omega⟩
      rw [hn]; simp only [Nat.add_sub_cancel]; ring,
    iterate_add_apply, iterate_mul, iterate_fixed hy]

/-- **the landing points at the center of a satellite component**, for the portrait at its root:
`(t, t') = (A/(2^n - 1), B/(2^n - 1))` is the characteristic arc. All constants before the
component. -/
theorem landC_core (F : ArmWire.CenterFacts) (hRM : Ident.RiemannMapping) (hDou : DouadyFact)
    (hY : Boe Y) (N : Mil00b Φ R) (N' : Mil00bOrbit Φ R) (hR : Pseudo.Rays R)
    (hRY : ∀ c ∈ M, ∀ θ t : ℝ, 0 < t → R c θ t = Crossing.rayG (fun w => Y w c) θ t) {κ εF : ℝ}
        (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hεF : 0 < εF) (hFκ : εF ≤ κ)
    (h107 : ∀ C₁ : ℝ, 1 ≤ C₁ → ArmWire.Prop107 κ C₁) {C₁ : ℝ} (hC₁ : 1 ≤ C₁) :
    ∃ p₀ : ℕ, ∀ p : ℕ, p₀ ≤ p → ∀ S : SatComp κ εF, Delay.Chain κ C₁ p S.ψ (S.k * S.nm)
        → S.k ≤ p → S.ψ '' ball 0 1 ⊆ M → ∀ (z : ℂ) (a A B : ℕ), SatPar (S.ψ 1) S.nm S.k z a →
      CharArc R (S.ψ 1) z (SibRays.th (S.k * S.nm) A) (SibRays.th (S.k * S.nm) B)
          → S.ψ '' ball 0 1 ⊆ WP Φ (SibRays.th (S.k * S.nm) A) (SibRays.th (S.k * S.nm) B) (S.ψ 1) →
        ∀ q : ℕ, 2 ≤ q → Sib21.LandC Y S A B q := by
  obtain ⟨C₀, C₂, C, p₀, -, H⟩ := ArmWire.exists_center113 F.schottky F.basin F.parabolic F.jordan
      F.cusp F.unif F.gauss F.blaschke F.centers F.omega F.motion F.julia F.rays hκ hεF hFκ
    (by linarith) (h107 C₁ hC₁)
  refine ⟨p₀, fun p hp S hch hkp hSM z a A B Q Ch hsub q hq Cc p' G' c1 c2 c3 c4 => ?_⟩
  obtain ⟨K, th, D, Z, G, g⟩ := H p hp S hch hkp
  have hcM : S.ψ 0 ∈ M := hSM ⟨0, mem_ball_self one_pos, rfl⟩
  have hrM : S.ψ 1 ∈ M := by
    have h1 : Tendsto S.ψ (𝓝[ball 0 1] 1) (𝓝 (S.ψ 1)) :=
      ((S.core.chart.diff.differentiableAt (isOpen_ball.mem_nhds (by
        rw [mem_ball_zero_iff, norm_one]; linarith
        [hκ.1]))).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have h2 : (𝓝[ball (0 : ℂ) 1] 1).NeBot := by rw [←
        mem_closure_iff_nhdsWithin_neBot, closure_ball _ one_ne_zero]; simp
    exact isClosed_M.mem_of_tendsto h1 (by
      filter_upwards [self_mem_nhdsWithin] with μ hμ using hSM ⟨μ, hμ, rfl⟩)
  have hGc : G.c = S.ψ 0 := by rw [g.at_.c, g.c]
  have hGn : G.n = S.k * S.nm := by rw [g.at_.n, g.k, g.nm]
  have hP := ArmWire.portrait g.at_ g.all (ArmWire.topo F.riemann F.index G)
  have hG : EqOn G.ψ (fun w => Y w (S.ψ 0)) {w | 1 < ‖w‖} := fun w hw => by
    rw [g.at_.ext hw]
    exact ArmWire.boettcher_unique (c := S.ψ 0) (by rw [← g.c]; exact g.at_.boett)
        (ArmWire.boe_boettcher hY (Gr_eq_zero hcM)) hw
  obtain ⟨Cen, h0⟩ := center_at g.at_ hY (by rw [hGc]; exact hG)
  -- the wake orbit
  obtain ⟨x, x1, ⟨i, x2⟩, x3⟩ := N' Q Ch
  have hcW := hsub ⟨0, mem_ball_self one_pos, rfl⟩
  have hfix : ∀ c ∈ WP Φ (SibRays.th (S.k * S.nm) A) (SibRays.th (S.k * S.nm) B) (S.ψ 1),
      (f c)^[S.nm] (x c) = x c := fun c hc => by
    obtain ⟨m, h1, -⟩ := (x3 c hc).1; exact h1.fix
  obtain ⟨j, hj⟩ := wake_vertex F.parabolic hκ.1 S Q hsub x1 x2 hfix
  obtain ⟨s, hs⟩ := g.v
  obtain ⟨hv1, hv2⟩ := vertex_orbit S hs (hfix _ hcW) hj
  -- the rays at the vertices
  have hL : ∀ (θ : ℝ) (w : ℂ), G.ψ (ex θ) = w ↔ Pseudo.Lands R (S.ψ 0) θ w := fun θ w => by
    rw [← g.at_.lands]
    refine tendsto_congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h1 : 1 < ‖exp (t + 2 * π * I * θ : ℂ)‖ :=
      by rw [Crossing.norm_exp_ray]; exact Real.one_lt_exp_iff.2 ht
    rw [hRY _ hcM _ _ ht]
    exact (g.at_.ext h1).symm.trans (hG h1)
  have hLv : ∀ v : ℤ, ∃ l : ℕ, ∀ θ : ℝ, G.ψ (ex θ) = G.β v 1 ↔ Pseudo.Lands R (S.ψ 1)
      θ ((f (S.ψ 1))^[l] z) := fun v => by
    obtain ⟨l, hl⟩ := hv1 v
    exact ⟨l, fun θ => by rw [g.at_.v, hl, hL]; exact (x3 _ hcW).2 hcM l θ⟩
  have hmin : ∀ v x y, x < y → y < x + 1 → G.ψ (ex x) = G.β v 1 → G.ψ (ex y) = G.β v 1 →
      SibRays.th (S.k * S.nm) B - SibRays.th (S.k * S.nm) A ≤ y - x := fun v x y h1 _ h3 h4 => by
    obtain ⟨l, hl⟩ := hLv v
    have := arc_far hR hrM Ch ((hl x).1 h3) ((hl y).1 h4) 0 (by push_cast; linarith)
    rwa [Int.cast_zero, sub_zero, abs_of_pos (by linarith)] at this
  obtain ⟨j', p1, p2⟩ := Ch.pair
  obtain ⟨v, hv⟩ := hv2 j'
  have hland : ∀ θ : ℝ, Pseudo.Lands R (S.ψ 1) θ ((f (S.ψ 1))^[j'] z) → G.ψ (ex θ) = G.β v 1 :=
      fun θ h => by
    rw [g.at_.v, ← hv, hL]; exact ((x3 _ hcW).2 hcM j' θ).2 h
  obtain ⟨hc, hw, hv1'⟩ := crit_arc G hP h0 Ch.lt (by linarith [Ch.pos, Ch.lt_one]) (hland _ p1)
      (hland _ p2) hmin
  have hc1 : G.Cons 1 (SibRays.th (S.k * S.nm) A) (SibRays.th (S.k * S.nm) B) := ⟨hc.lt, hc.lt',
      hc.land_a.trans hv1', hc.land_b.trans hv1', fun θ hθ => by rw [← hv1']; exact hc.no θ hθ⟩
  have hcard : ∀ v : ℤ, {x ∈ Ico (0 : ℝ) 1 | G.ψ (ex x) = G.β v 1}.ncard = S.k := fun v => by
    obtain ⟨l, hl⟩ := hLv v
    obtain ⟨σ, s1, s2, s3, -⟩ := N.rotation (c := S.ψ 1) (z := (f (S.ψ 1))^[l] z) (p := S.nm)
        (q := S.k) (a := a) ⟨isCycle_shift Q.cyc l, Q.cop, Q.lt, Q.two_le⟩
    have h1 : {x ∈ Ico (0 : ℝ) 1 | G.ψ (ex x) = G.β v 1} = σ '' (Finset.range S.k : Set ℕ) := by
      ext x; constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨j, h3, h4⟩ := (s3 x h1.1 h1.2).1 ((hl x).1 h2)
        exact ⟨j, by simpa using h3, h4.symm⟩
      · rintro ⟨j, h3, rfl⟩
        have h3 : j < S.k := by simpa using h3
        exact ⟨s1 j h3, (hl _).2 ((s3 _ (s1 j h3).1 (s1 j h3).2).2 ⟨j, h3, rfl⟩)⟩
    have hinj : InjOn σ (Finset.range S.k : Set ℕ) := fun i hi j hj h => by
      have hi : i < S.k := by simpa using hi
      have hj : j < S.k := by simpa using hj
      rcases lt_trichotomy i j with h4 | h4 | h4
      · exact absurd h (s2 i j h4 hj).ne
      · exact h4
      · exact absurd h (s2 j i h4 hi).ne'
    rw [h1, hinj.ncard_image, ncard_coe_finset, Finset.card_range]
  have hD1 : (0 : ℝ) < 2 ^ (S.k * S.nm) - 1 := by
    have h1 := S.core.two_le; have h2 := S.core.nm_pos
    have := one_lt_pow₀ (one_lt_two (α := ℝ)) (show S.k * S.nm ≠ 0 from Nat.mul_ne_zero (by omega)
        h2.ne'); linarith
  have hA : 0 < A := by
    have h1 := Ch.pos; rw [SibRays.th, div_pos_iff_of_pos_right hD1] at h1; exact_mod_cast h1
  have hAB : A < B := by
    have h1 := Ch.lt; rw [SibRays.th, SibRays.th, div_lt_div_iff_of_pos_right hD1]
        at h1; exact_mod_cast h1
  have hB : B < 2 ^ (S.k * S.nm) - 1 := by
    have h1 := Ch.lt_one; rw [SibRays.th, div_lt_one hD1] at h1
    have h2 : B + 1 < 2 ^ (S.k * S.nm) := by
      have : (B : ℝ) + 1 < 2 ^ (S.k * S.nm) := by linarith
      exact_mod_cast this
    omega
  rw [← hGn] at hc1 hw hmin hB
  have hyp := hyp_of G hRM hP Cen S.core.two_le hA hAB hB hc1 hw hmin hcard
  have hLG : Sib19.LandGam G A B q := Sib19.landGam_of G hq rfl (b := fun z => G.β ((1 : ℕ) : ℤ)
      z) (fun z _ => by rw [Nat.cast_one]) fun q hq j h1 h2 => hyp.land_gam (hDou _ _ _ _ Cen
      G.ψ_diff fun i _ => G.β_diff i) hq h1 h2
  -- any other setting at the same center
  have hn' : G'.n = G.n := by rw [hGn, ← c2, ← c3]
  have hψ : ∀ z : ℂ, 1 ≤ ‖z‖ → G'.ψ z = G.ψ z := ArmWire.ext_eq G'.ψ_cont G.ψ_cont fun z hz => (c4
      hz).trans (hG hz).symm
  have hβ : ∀ b : ℂ, ‖b‖ ≤ 1 → G'.β 1 b = G.β 1 b := fun b hb => by
    have := β_unique G.toDyn G'.toDyn (c1.trans hGc.symm) hn' 1 hb; rwa [Nat.cast_one] at this
  intro d h1 h2
  rw [hψ _ (norm_ex _).ge, hβ _ (norm_ex _).le, hn']
  exact hLG d h1 h2

/--
**the hypothesis `hland` of `Sib21.exists_sb`** for the component of a satellite word `w ≠ []`:
`Sib21.LandC` with the words `A w`, `B w` of its root.
-/
theorem landC_word [T.Quarter] (F : ArmWire.CenterFacts) (hRM : Ident.RiemannMapping)
    (hDou : DouadyFact) (hY : Boe Y) (N : Mil00b Φ R) (N' : Mil00bOrbit Φ R)
    (hR : Pseudo.Rays R)
    (hRY : ∀ c ∈ M, ∀ θ t : ℝ, 0 < t → R c θ t = Crossing.rayG (fun w => Y w c) θ t)
    (H : HybHol) (St : SatTuning T rot R) (Sz : SizeFacts T) {A B : List T.P → ℕ}
    (W : Words T R A B) {κ εF : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hεF : 0 < εF)
    (hFκ : εF ≤ κ) (h107 : ∀ C₁ : ℝ, 1 ≤ C₁ → ArmWire.Prop107 κ C₁) {C₁ : ℝ}
    (hC₁ : 1 ≤ C₁) :
    ∃ p₀ : ℕ,
      ∀ p : ℕ,
        p₀ ≤ p →
          ∀ (S : SatComp κ εF) (v : List T.P) (i : T.P),
            (∀ j ∈ v ++ [i], T.satellite j) →
              Delay.Chain κ C₁ p S.ψ (S.k * S.nm) →
                S.k ≤ p →
                  S.nm = T.wordPeriod v →
                    S.k = T.period i →
                      S.ψ 1 = T.root (v ++ [i]) →
                        S.ψ '' ball 0 1 = T.main (v ++ [i]) →
                          ∀ q : ℕ,
                            2 ≤ q → Sib21.LandC Y S (A (v ++ [i])) (B (v ++ [i])) q :=
  by
  obtain ⟨p₀, h⟩ := landC_core F hRM hDou hY N N' hR hRY hκ hεF hFκ h107 hC₁
  refine ⟨p₀, fun p hp S v i hw hch hkp hnm hk h1 hi => ?_⟩
  obtain ⟨z, a, Q, Ch⟩ := W v i hw
  have hn : T.wordPeriod (v ++ [i]) = S.k * S.nm := by
    rw [Prim.wordPeriod_snoc, hnm, hk, mul_comm]
  have hv := neZero_word T v
  have : NeZero (T.wordPeriod v * T.period i) :=
    ⟨mul_ne_zero hv.out (by have := T.two_le_period i; omega)⟩
  have hsub :
    S.ψ '' ball 0 1 ⊆ WP Φ (tA T A (v ++ [i])) (tA T B (v ++ [i])) (T.root (v ++ [i])) :=
    by
    rw [hi]
    obtain ⟨ψ'', k1, k2, -⟩ := exists_child Sz H hR St hw
    have := N.inside Q Ch ψ'' k1
    rwa [k2] at this
  have e : ∀ X : List T.P → ℕ, tA T X (v ++ [i]) = SibRays.th (S.k * S.nm) (X (v ++ [i])) :=
    fun X => by rw [tA, SibRays.th, hn]
  rw [e, e] at Ch hsub
  rw [← hnm, ← hk, ← h1] at Q
  rw [← h1] at Ch hsub
  exact h p hp S hch hkp (by rw [hi]; exact T.main_subset_M _) z a _ _ Q Ch hsub

/--
**`Sib19.Sb` for the actual components**, from `Sib21.exists_sb`: `hland` by `landC_word`, `hw` by
`hw_word`, `hsh` by `short_word`. `p₀` is chosen before the component and before `q`. What is left
is the choice of `q`:
`2 ≤ q` and `q² ≤ k`. -/
theorem exists_sb_word [T.Quarter] (F : ArmWire.CenterFacts) (hRM : Ident.RiemannMapping)
    (hDou : DouadyFact) (hY : Boe Y) (hΦ : Crossing.ExtMap Φ)
    (hYΦ : ∀ z : ℂ, 1 < ‖z‖ → Y z (Φ z) = Φ z) (N : Mil00b Φ R) (N' : Mil00bOrbit Φ R)
    (hR : Pseudo.Rays R)
    (hRY : ∀ c ∈ M, ∀ θ t : ℝ, 0 < t → R c θ t = Crossing.rayG (fun w => Y w c) θ t)
    (H : HybHol) (St : SatTuning T rot R) (Sz : SizeFacts T) {A B : List T.P → ℕ}
    (W : Words T R A B) (P : Param T rot Φ A B) {εA CA : ℝ} (hA : A6 εA CA) {κ εF : ℝ}
    (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hεF : 0 < εF) (hFκ : εF ≤ κ)
    (h107 : ∀ C₁ : ℝ, 1 ≤ C₁ → ArmWire.Prop107 κ C₁) {C₁ : ℝ} (hC₁ : 1 ≤ C₁) :
    ∃ p₀ : ℕ,
      1 ≤ p₀ ∧
        ∀ {C Cc a₀ Cδ ε : ℝ} {k₁ : ℕ},
          0 < ε →
            ε < 1 →
              ε ≤ κ →
                ∀ (p : ℕ),
                  p₀ ≤ p →
                    ∀ (X : ParamRays.Full Cδ (Real.log ε)) (D : Near.Cyc.Disks X.sat),
                      Sib21.Cl Y κ εF C₁ C Cc a₀ k₁ X.sat D →
                        ∀ (S : SatComp κ εF) (v : List T.P) (i : T.P),
                          (∀ j ∈ v ++ [i], T.satellite j) →
                            Delay.Chain κ C₁ p S.ψ (S.k * S.nm) →
                              S.k ≤ p →
                                S.nm = T.wordPeriod v →
                                  S.k = T.period i →
                                    S.ψ 1 = T.root (v ++ [i]) →
                                      S.ψ '' ball 0 1 = T.main (v ++ [i]) →
                                        X.Y.ψ = S.ψ →
                                          X.n = S.k * S.nm →
                                            X.k = S.k →
                                              X.U = Crossing.Up p →
                                                (X.B = fun v ζ => Y (exp ζ) (S.ψ (exp v))) →
                                                  ∀ q : ℕ,
                                                    2 ≤ q →
                                                      q ^ 2 ≤ X.k →
                                                        ∃ V : Sib19.Sb X D Cc,
                                                          V.p = p ∧
                                                            V.q = q ∧
                                                              V.A = A (v ++ [i]) ∧
                                                                V.B = B (v ++ [i]) :=
  by
  obtain ⟨p₀, h⟩ := landC_word F hRM hDou hY N N' hR hRY H St Sz W hκ hεF hFκ h107 hC₁
  refine
    ⟨max p₀ 1, le_max_right _ _,
      fun {C Cc a₀ Cδ ε k₁} hε hε1 hεκ p hp X D hD S v i hw hch hkp hnm hk h1 hi x1 x2 x3 x4
        x5 q hq hkq =>
      ?_⟩
  have hw0 : v ++ [i] ≠ [] := by simp
  have hn : X.n = T.wordPeriod (v ++ [i]) := by
    rw [x2, Prim.wordPeriod_snoc, hnm, hk, mul_comm]
  refine
    Sib21.exists_sb hA hY hκ.1 hε hε1 hεκ hD ((le_max_right _ _).trans hp) x1 x2 x3 x4 x5 hq
      (P.lt _ hw0 hw) (by rw [hn]; exact P.lt_max _ hw0 hw)
      (h p ((le_max_left _ _).trans hp) S v i hw hch hkp hnm hk h1 hi q hq)
      (hw_word P hΦ hYΦ hκ.1 hε hεκ hw0 hw S.core.chart h1 hi X x1 hn x5) hkq fun m hm => ?_
  rw [hn] at hm ⊢
  exact short_word hR W hw0 hw m hm

end

end MLC.SibRay
