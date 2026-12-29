/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Sectors
public import LeanPool.MandelbrotLocalConnectivity.SatWordComp
public import LeanPool.MandelbrotLocalConnectivity.OuterB
public import LeanPool.MandelbrotLocalConnectivity.RecordWire
public import LeanPool.MandelbrotLocalConnectivity.AnnulD

/-!
# Sections 5-9 and Section 11: the setting of Section 11 at the centers of the satellite components

`exists_setting`, `exists_center113`: from a configuration of Section 5 at the center of a
satellite component in a chain with denominators at most `p`, the structure `ArmLoop.Rays C p` of
Section 11, with `C` chosen before `p` and the component.
Its length `plen` is the length of Definition 9.1, `Short.Dyn.len` (`plenOf`, `ofReal_plenOf`),
and its pairs and ends are those of Section 9 (`isPair_iff`, `isEnd_eq`).
`input`: `Rays.Input`, from Propositions 9.5(a), 9.3(a) (proved in `MLC/Sectors.lean`) and
Proposition 10.7. `portrait`: all fields of `Rays.Portrait`.

Results, for every satellite component `S` in a chain, with constants chosen before `p` and `S`:
* `prop_11_6`: [Jas26b, Proposition 11.6];
* `prop113b`: [Jas26b, Proposition 11.3(b)] in the form `RecordWire.Prop113b`, the hypothesis
  `h113` of `mlc₈`;
* `loop_center`, `ell_center`: the bound for the loop length (Definition 3.2) at the center, the
  input of Section 12.

Hypotheses. NEW: `Prop107`, Proposition 10.7 for the length of Section 9. ACCEPTED: the fields of
`CenterFacts`; in `ell_center` also the small filled Julia sets `S` and `hsep`. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate UpperHalfPlane ENNReal

namespace MLC.ArmWire
open MLC.FinOrb MLC.ArcOrder MLC.ArmLoop MLC.Cusp

/-! ## The Böttcher map on the closed exterior -/

/--
**PROVED** (`HypJ.juliaExt`; Carathéodory; Douady-Hubbard; Milnor, *Dynamics in One Complex
Variable*, 3rd ed., Theorems 17.14, 18.3, 19.2): if `0` is periodic under `f_c`, then `f_c` is
hyperbolic with connected Julia set `J_c = ∂K_c`, so `J_c` is locally connected, and the inverse
Böttcher map `Φ` extends continuously to `|z| ≥ 1`; the extension
maps the circle onto `J_c`. -/
def JuliaExt : Prop :=
  ∀ (c : ℂ) (n : ℕ) (Φ : ℂ → ℂ),
    0 < n →
      (MLC.f c)^[n] 0 = 0 →
        Boettcher c Φ →
          ∃ ψ : ℂ → ℂ,
            ContinuousOn ψ {z | 1 ≤ ‖z‖} ∧
              EqOn ψ Φ {z | 1 < ‖z‖} ∧ frontier {z | Gr c z = 0} ⊆ ψ '' sphere 0 1

lemma ext_sub : {z : ℂ | 1 ≤ ‖z‖} ⊆ closure {z : ℂ | 1 < ‖z‖} := fun z hz =>
  by
  have h1 : {z : ℂ | 1 < ‖z‖} = (closedBall (0 : ℂ) 1)ᶜ := by ext w; simp
  rw [h1, closure_compl, interior_closedBall _ one_ne_zero, mem_compl_iff,
    mem_ball_zero_iff, not_lt];
  exact hz

lemma ext_sub' : {z : ℂ | 1 < ‖z‖} ⊆ {z : ℂ | 1 ≤ ‖z‖} := fun z hz => by
  change 1 < ‖z‖ at hz; exact hz.le

lemma ext_eq {g h : ℂ → ℂ} (hg : ContinuousOn g {z | 1 ≤ ‖z‖})
    (hh : ContinuousOn h {z | 1 ≤ ‖z‖}) (e : ∀ z : ℂ, 1 < ‖z‖ → g z = h z) :
    ∀ z : ℂ, 1 ≤ ‖z‖ → g z = h z :=
  Set.EqOn.of_subset_closure (s := {z : ℂ | 1 < ‖z‖}) (t := {z : ℂ | 1 ≤ ‖z‖}) e hg hh
    ext_sub' ext_sub

variable {c : ℂ} {Φ ψ : ℂ → ℂ}

lemma ext_step (hΦ : Boettcher c Φ) (hc : ContinuousOn ψ {z | 1 ≤ ‖z‖})
    (he : EqOn ψ Φ {z | 1 < ‖z‖}) : ∀ z : ℂ, 1 ≤ ‖z‖ → ψ (z ^ 2) = MLC.f c (ψ z) :=
  by
  refine
    ext_eq (hc.comp (by fun_prop) fun z hz => ?_)
      ((differentiable_f c).continuous.comp_continuousOn hc) fun z hz => ?_
  · change 1 ≤ ‖z ^ 2‖; rw [norm_pow]; exact one_le_pow₀ hz
  · rw [he hz, he (show 1 < ‖z ^ 2‖ by rw [norm_pow]; exact one_lt_pow₀ hz two_ne_zero),
      hΦ.step z hz]

lemma ext_Gr (hΦ : Boettcher c Φ) (hc : ContinuousOn ψ {z | 1 ≤ ‖z‖})
    (he : EqOn ψ Φ {z | 1 < ‖z‖}) : ∀ z : ℂ, 1 ≤ ‖z‖ → Gr c (ψ z) = Real.log ‖z‖ :=
  by
  refine
    Set.EqOn.of_subset_closure (s := {z : ℂ | 1 < ‖z‖}) (t := {z : ℂ | 1 ≤ ‖z‖})
      (fun z hz => ?_) ((MLC.Delay.Gr_continuous c).comp_continuousOn hc)
      (Real.continuousOn_log.comp continuous_norm.continuousOn fun z hz => ?_) ext_sub'
      ext_sub
  · rw [he hz]; exact Gr_boettcher hΦ hz
  · exact (lt_of_lt_of_le one_pos hz).ne'

lemma ext_notMem (hΦ : Boettcher c Φ) (hc : ContinuousOn ψ {z | 1 ≤ ‖z‖})
    (he : EqOn ψ Φ {z | 1 < ‖z‖}) {O : Set ℂ} (hO : IsOpen O) (h0 : ∀ z ∈ O, Gr c z = 0)
    {z : ℂ} (hz : 1 ≤ ‖z‖) : ψ z ∉ O := fun h =>
  by
  have h1 : (𝓝[{z : ℂ | 1 < ‖z‖}] z).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (ext_sub hz)
  have h2 : ∀ᶠ w in 𝓝[{z : ℂ | 1 < ‖z‖}] z, ψ w ∈ O :=
    ((hc z hz).mono ext_sub').eventually (hO.mem_nhds h)
  obtain ⟨w, h3, h4⟩ := (h2.and self_mem_nhdsWithin).exists
  have h5 := ext_Gr hΦ hc he w (le_of_lt h4)
  rw [h0 _ h3] at h5
  exact (Real.log_pos h4).ne h5

/-! ## Boundary points of the basins are in the Julia set -/

variable {C : ℝ} (G : ArmLoop.Dyn C)

lemma f_eq : ArmLoop.f = MLC.f := rfl

lemma Gr_β (h0 : ∀ i, ∀ b : ℂ, ‖b‖ < 1 → Gr G.c (G.β i b) = 0) (i : ℤ) {b : ℂ}
    (hb : ‖b‖ ≤ 1) : Gr G.c (G.β i b) = 0 :=
  Config.closedBall_sub (G.β_cont i) (s := {z | Gr G.c z = 0})
    (isClosed_eq (MLC.Delay.Gr_continuous G.c) continuous_const)
    (fun b hb => h0 i b (mem_ball_zero_iff.1 hb)) b (mem_closedBall_zero_iff.2 hb)

lemma norm_le_of_Gr {c z : ℂ} (h : Gr c z ≤ 0) : ‖z‖ ≤ 1 + ‖c‖ := by
  have h1 := dist_le_of_le_geometric_two_of_tendsto₀ (Gr_dist c z) (Gr_tendsto c z)
  simp only [Function.iterate_zero, id, pow_zero, div_one, Real.dist_eq] at h1
  have h2 := (le_abs_self _).trans h1
  have h4 : Real.log ‖z‖ ≤ FinOrb.Lp z := by
    rcases (norm_nonneg z).eq_or_lt with h5 | h5
    · rw [← h5, Real.log_zero]; exact Lp_nonneg z
    · exact Real.log_le_log h5 (le_max_right _ _)
  rcases (norm_nonneg z).eq_or_lt with h5 | h5
  · rw [← h5]; positivity
  · exact (Real.log_le_log_iff h5 (by positivity)).1 (by linarith)

theorem β_frontier (h0 : ∀ i, ∀ b : ℂ, ‖b‖ < 1 → Gr G.c (G.β i b) = 0) (i : ℤ) {b₀ : ℂ}
    (hb₀ : ‖b₀‖ = 1) : G.β i b₀ ∈ frontier {z | Gr G.c z = 0} :=
  by
  have hcl : IsClosed {z | Gr G.c z = 0} :=
    isClosed_eq (MLC.Delay.Gr_continuous G.c) continuous_const
  rw [hcl.frontier_eq]
  refine ⟨Gr_β G h0 i hb₀.le, fun hint => ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior _ hint
  have hK : ∀ z ∈ ball (G.β i b₀) r, Gr G.c z = 0 := fun z hz =>
    interior_subset
      (hball hz)
        -- the center stays away from the circle
  obtain ⟨ε, hε, hεs⟩ : ∃ ε > 0, ∀ b : ℂ, ‖b‖ = 1 → ε ≤ dist (G.β i b) (G.w i) :=
    by
    obtain ⟨b, hb, hmin⟩ :=
      (isCompact_sphere (0 : ℂ) 1).exists_isMinOn ⟨1, by simp⟩
        (((G.β_cont i).mono sphere_subset_closedBall).sub
            (continuousOn_const (c := G.w i))).norm
    refine
      ⟨‖G.β i b - G.w i‖, norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_), fun b' hb' => by
        rw [dist_eq_norm]; exact isMinOn_iff.1 hmin b' (mem_sphere_zero_iff_norm.2 hb')⟩
    rw [← G.β_zero] at h
    have := G.β_inj i (sphere_subset_closedBall hb) (by simp) h
    rw [this] at hb; simp at hb
  set R := 2 * (1 + ‖G.c‖) + 1 with hR
  have hR0 : 0 < R := by positivity
  have hFGr : ∀ (m : ℕ) (z : ℂ), Gr G.c z = 0 → Gr G.c ((MLC.f G.c)^[m] z) = 0 :=
    fun m z h => by rw [Gr_iter, h, mul_zero]
  have hlip :
    ∀ (m : ℕ),
      ∀ z ∈ ball (G.β i b₀) r,
        dist ((MLC.f G.c)^[m] z) ((MLC.f G.c)^[m] (G.β i b₀)) ≤ R / r * dist z (G.β i b₀) :=
    fun m z hz =>
    by
    refine
      Complex.dist_le_div_mul_dist_of_mapsTo_ball
        ((differentiable_f G.c).iterate m).differentiableOn (fun x hx => ?_) hz
    have h1 := norm_le_of_Gr (hFGr m x (hK x hx)).le
    have h2 := norm_le_of_Gr (hFGr m _ (hK _ (mem_ball_self hr))).le
    have h3 := dist_le_norm_add_norm ((MLC.f G.c)^[m] x) ((MLC.f G.c)^[m] (G.β i b₀))
    rw [mem_closedBall];
    linarith
      -- a point of the basin near the boundary point
  have hb0 : b₀ ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff]; exact hb₀.le
  have hnb : (𝓝[ball (0 : ℂ) 1] b₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hb0
  have hlim : Tendsto (G.β i) (𝓝[ball (0 : ℂ) 1] b₀) (𝓝 (G.β i b₀)) :=
    ((G.β_cont i) b₀ (mem_closedBall_zero_iff.2 hb₀.le)).mono ball_subset_closedBall
  have hδ : 0 < min r (r / R * (ε / 2)) := lt_min hr (by positivity)
  obtain ⟨b, hbd, hb⟩ :=
    ((hlim.eventually (ball_mem_nhds _ hδ)).and self_mem_nhdsWithin).exists
  have hb1 : ‖b‖ < 1 := mem_ball_zero_iff.1 hb
  have hbr : G.β i b ∈ ball (G.β i b₀) r := ball_subset_ball (min_le_left _ _) hbd
  have hmain : ∀ h : ℕ, ε / 2 ≤ dist (G.β i (b ^ 2 ^ h)) (G.w i) := fun h =>
    by
    have h1 := hlip (h * G.n) _ hbr
    rw [← f_eq, G.F_iter h i hb1.le, G.F_iter h i hb₀.le] at h1
    have h2 := hεs (b₀ ^ 2 ^ h) (by rw [norm_pow, hb₀, one_pow])
    have h3 : dist (G.β i b) (G.β i b₀) < r / R * (ε / 2) :=
      lt_of_lt_of_le (mem_ball.1 hbd) (min_le_right _ _)
    have h4 : R / r * dist (G.β i b) (G.β i b₀) ≤ ε / 2 := by
      calc
        _ ≤ R / r * (r / R * (ε / 2)) := by gcongr
        _ = _ := by field_simp
    have h5 := dist_triangle_left (G.β i (b₀ ^ 2 ^ h)) (G.w i) (G.β i (b ^ 2 ^ h))
    linarith
  have hc0 : Tendsto (fun h : ℕ => G.β i (b ^ 2 ^ h)) atTop (𝓝 (G.w i)) :=
    by
    have h1 : Tendsto (fun j : ℕ => b ^ 2 ^ j) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hb1).comp
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    have h2 :=
      (((G.β_diff i).differentiableAt (ball_mem_nhds _ one_pos)).continuousAt.tendsto).comp
        h1
    rwa [G.β_zero] at h2
  have := ge_of_tendsto' (hc0.dist (tendsto_const_nhds (x := G.w i))) hmain
  rw [dist_self] at this; linarith

/--
**The structure `ArmLoop.Rays`** from the setting `G` of Section 11 without rays, the Böttcher
map, and any function `plen`.
-/
theorem exists_rays (hJE : JuliaExt) (h0 : ∀ i, ∀ b : ℂ, ‖b‖ < 1 → Gr G.c (G.β i b) = 0)
    {Φ : ℂ → ℂ} (hΦ : Boettcher G.c Φ) {p : ℝ} (hp : (G.D.k : ℝ) ≤ p) :
    ∃ ψ : ℂ → ℂ,
      EqOn ψ Φ {z | 1 < ‖z‖} ∧
        ∀ plen : ℤ → ℝ → ℝ → ℝ → ℝ,
          ∃ R : ArmLoop.Rays C p, R.toDyn = G ∧ R.ψ = ψ ∧ R.plen = plen :=
  by
  have hper : (MLC.f G.c)^[G.n] 0 = 0 :=
    by
    have h1 := G.iter_w G.n 0
    rw [G.w_zero] at h1
    rw [← f_eq, h1, ← G.w_zero, G.w_eq]; exact ⟨1, by simp⟩
  obtain ⟨ψ, h1, h2, h3⟩ := hJE G.c G.n Φ G.n_pos hper hΦ
  have hGr := ext_Gr hΦ h1 h2
  have hpos : ∀ z : ℂ, 1 < ‖z‖ → 0 < Gr G.c (ψ z) := fun z hz => by
    rw [hGr z hz.le]
    exact Real.log_pos hz
  refine
    ⟨ψ, h2, fun plen =>
      ⟨{  toDyn := G, k_le := hp, ψ := ψ, ψ_cont := h1
          ψ_diff := hΦ.diff.congr h2
          ψ_inj := fun x hx y hy h => hΦ.inj hx hy (by rwa [h2 hx, h2 hy] at h)
          ψ_f := ext_step hΦ h1 h2
          ψ_J := fun z hz i b hb he =>
            ext_notMem hΦ h1 h2 (O := G.β i '' ball 0 1)
              (MLC.Chart.isOpen_image_disk (G.β_diff i)
                ((G.β_inj i).mono ball_subset_closedBall))
              (by rintro _ ⟨x, hx, rfl⟩; exact h0 i x (mem_ball_zero_iff.1 hx)) hz
              ⟨b, mem_ball_zero_iff.2 hb, he.symm⟩
          ψ_out := fun z hz =>
            ⟨fun y hy he => by
              have := hpos z hz
              rw [he, hGr y hy.ge, hy, Real.log_one] at this; exact lt_irrefl _ this,
              fun i b hb he => by
              have := hpos z hz
              rw [he, Gr_β G h0 i hb] at this; exact lt_irrefl _ this⟩
          land := fun i φ =>
            by
            obtain ⟨y, hy, he⟩ := h3 (β_frontier G h0 i (norm_ex φ))
            obtain ⟨t, rfl⟩ := exists_ex (mem_sphere_zero_iff_norm.1 hy)
            exact ⟨t, he⟩
          plen := plen }, rfl, rfl, rfl⟩⟩

end MLC.ArmWire

namespace MLC.ArmWire
open MLC.FinOrb MLC.ArcOrder MLC.ArmLoop MLC.Cusp MLC.Short

lemma norm_of_dd {u v : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) (h : dd 0 u = dd 0 v) : ‖u‖ = ‖v‖ := by
  have h1 := exp_dd_zero hu
  rw [h, exp_dd_zero hv, Pick.E, Pick.E, div_eq_div_iff (by linarith) (by linarith)] at h1
  linarith

lemma dd_of_norm {u v : ℂ} (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) (h : ‖u‖ = ‖v‖) : dd 0 u = dd 0 v := by
  refine Real.exp_injective ?_
  rw [exp_dd_zero hu, exp_dd_zero hv, Pick.E, Pick.E, h]

/-- two universal coverings with the same base point differ by a rotation -/
theorem exists_rot {X : Set ℂ} {P Q : ℂ → ℂ} (hP : Univ X P) (hQ : Univ X Q)
    (h : Q 0 = P 0) : ∃ ω : ℂ, ‖ω‖ = 1 ∧ ∀ z : ℂ, ‖z‖ < 1 → Q (ω * z) = P z :=
  by
  obtain ⟨T, h1, h2, h3, h4, h5⟩ := transfer hP hQ (a := 0) (b := 0) (by simp) (by simp) h
  have hn : ∀ z : ℂ, ‖z‖ < 1 → ‖T z‖ = ‖z‖ := fun z hz =>
    by
    have h6 := h5 0 z (by simp) hz
    rw [h4] at h6
    exact norm_of_dd (mem_ball1.1 (h2 (mem_ball1.2 hz))) hz h6
  have hh : ((1 / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, norm_real]; norm_num
  have hs : ‖dslope T 0 ((1 / 2 : ℝ) : ℂ)‖ = 1 :=
    by
    rw [dslope_of_ne _ (by norm_num), slope_def_field, h4, sub_zero, sub_zero, norm_div,
      hn _ (mem_ball_zero_iff.1 hh), div_self]
    rw [norm_real]; norm_num
  have h6 :=
    Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div h1
      (by rw [h4]; exact h2.mono_right ball_subset_closedBall) hh (by rw [hs, div_one])
  refine ⟨dslope T 0 ((1 / 2 : ℝ) : ℂ), hs, fun z hz => ?_⟩
  have h7 := h6 (mem_ball1.2 hz)
  simp only [h4, sub_zero, zero_add, smul_eq_mul] at h7
  rw [mul_comm, ← h7, h3 z hz]

/-! ## The settings of Section 9 and Section 11 -/

variable {C C' : ℝ} {D : Center.Data C'}

/-- the setting `G` of Section 11 and the setting `Z` of Section 9 belong to the same center -/
structure Link (G : ArmLoop.Dyn C) (Z : Short.Dyn D) : Prop where
  c : G.c = Z.c
  w : G.w = Z.w
  k : G.D.k = D.k
  nm : G.D.nm = D.nm
  β : ∀ i, EqOn (G.β i) (Z.B i) (ball 0 1)
  v : ∀ i, G.β i 1 = Z.p i o

variable {G : ArmLoop.Dyn C} {Z : Short.Dyn D}

/-- the based disks at the vertex of `D₁` agree up to a rotation -/
theorem Link.exists_rot (L : Link G Z) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ ∀ z : ℍ, G.pr (ω * ycay o z) = Z.p 1 z :=
  by
  have h1 : Univ (range G.w)ᶜ (disk (Z.p 1) o) := by rw [L.w]; exact (Z.p_cov 1).univ o
  obtain ⟨ω, h2, h3⟩ :=
    ArmWire.exists_rot h1 G.pr_univ (by rw [G.pr_zero, L.v, ← ycay_self o, disk_ycay])
  exact ⟨ω, h2, fun z => by rw [h3 _ (norm_ycay_lt o z), disk_ycay]⟩

lemma arg_Hr (z : ℍ) : (-(2 * π * I * (z : ℂ)) : ℂ) ∈ Hr :=
  by
  change 0 ≤ (-(2 * π * I * (z : ℂ)) : ℂ).re
  have h1 : (-(2 * π * I * (z : ℂ)) : ℂ).re = 2 * π * z.im := by
    rw [show (-(2 * π * I * (z : ℂ)) : ℂ) = ((-(2 * π) : ℝ) : ℂ) * (I * z) by push_cast; ring,
      re_ofReal_mul, I_mul_re, UpperHalfPlane.coe_im];
    ring
  rw [h1]; have := Real.pi_pos; have := z.im_pos; positivity

section
variable {ω : ℂ} (L : Link G Z) (hr : ∀ z : ℍ, G.pr (ω * ycay o z) = Z.p 1 z)

lemma rot_lt {ω : ℂ} (hω : ‖ω‖ = 1) (z : ℍ) : ‖ω * ycay o z‖ < 1 := by
  rw [norm_mul, hω, one_mul]; exact norm_ycay_lt o z

lemma rot_dd {ω : ℂ} (hω : ‖ω‖ = 1) (z : ℍ) : dd 0 (ω * ycay o z) = dist o z := by
  rw [dist_comm, ← dd_ycay]
  exact dd_of_norm (rot_lt hω z) (norm_ycay_lt o z) (by rw [norm_mul, hω, one_mul])

include L hr

lemma arm_rot {s : ℝ} (hs : 0 < s) : G.D.arm 1 s = ω * D.arm 1 s :=
  by
  have hB : ∀ t : ℝ, 0 < t → G.pr (ω * D.arm 1 t) = G.β 1 (exp (-((2 * π * t : ℝ) : ℂ))) :=
    fun t ht => by
    rw [← Z.Φ_arm 1 t ht, hr, Z.Φ_p, Sect.ee_pt ht]
    have hb :
      ((Real.exp (-(2 * π * t)) : ℝ) * exp (2 * π * (0 : ℝ) * I) : ℂ) =
        exp (-((2 * π * t : ℝ) : ℂ)) :=
      by push_cast; simp
    rw [hb]; refine (L.β 1 ?_).symm
    rw [mem_ball_zero_iff, norm_exp, neg_re, ofReal_re, Real.exp_lt_one_iff]
    have := Real.pi_pos; have : 0 < 2 * π * t := by positivity
    linarith
  classical
  set a : ℝ → ℂ := fun t => if t ≤ 0 then 0 else ω * D.arm 1 t with ha
  have ha0 : ∀ t, 0 < t → a t = ω * D.arm 1 t := fun t ht => ite_eq_right (not_le.2 ht)
  have ha1 : a 0 = 0 := ite_eq_left le_rfl
  have hac : ContinuousOn a (Ici 0) := fun t ht =>
    by
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ t from ht) with h | h
    · rw [← h, ← insert_Ioi, continuousWithinAt_insert_self, ContinuousWithinAt, ha1]
      have h1 :
        Tendsto (fun s : ℝ => ω * ycay o (Z.Φ 1 (pt 0 s))) (𝓝[>] 0) (𝓝 (ω * ycay o o)) :=
        ((Sect.ycay_cont.tendsto o).comp (Z.Φ_zero 1)).const_mul ω
      rw [ycay_self, mul_zero] at h1
      exact
        h1.congr'
          (by
            filter_upwards [self_mem_nhdsWithin] with t ht using by
              rw [ha0 t ht, Z.Φ_arm 1 t ht])
    · have h1 : ContinuousAt (fun t => ω * D.arm 1 t) t :=
        ((D.arm_deriv 1 h).continuousAt).const_mul ω
      exact
        (h1.congr
            (by
              filter_upwards [lt_mem_nhds h] with x hx using
                (ha0 x hx).symm)).continuousWithinAt
  have hm : ∀ t : ℝ, 0 ≤ t → ((2 * π * t : ℝ) : ℂ) ∈ Hr := fun t ht =>
    real_Hr (by have := Real.pi_pos; positivity)
  have key :=
    lift_eq (S := Ici (0 : ℝ)) isPreconnected_Ici (q := G.pr) (f := fun t =>
      G.A ((2 * π * t : ℝ) : ℂ)) (g := a) (G.A_cont.comp (by fun_prop) hm) hac
      (fun t ht => G.pr_univ.inj_near (G.A_lt (hm t ht)))
      (fun t ht => by
        rw [G.A_pr (hm t ht)]
        rcases eq_or_lt_of_le (show (0 : ℝ) ≤ t from ht) with h | h
        · rw [← h, ha1, G.pr_zero]; simp
        · rw [ha0 t h, hB t h])
      (mem_Ici.2 le_rfl) (by rw [ha1]; simp only [mul_zero, ofReal_zero]; exact G.A_zero)
  rw [← G.A_arm hs, ← ha0 s hs]; exact key s hs.le

lemma η_rot : G.D.η 1 = ω * D.η 1 :=
  tendsto_nhds_unique (Sect.arm_tendsto G.D 1) (((Sect.arm_tendsto D 1).const_mul ω).congr' (by
    filter_upwards [eventually_gt_atTop 0] with s hs using (arm_rot L hr hs).symm))

/-- the lifts of the closed basin agree -/
lemma A_rot (z : ℍ) : G.A (-(2 * π * I * z)) = ω * ycay o (Z.Φ 1 z) :=
  by
  have h1 : Continuous fun z : ℍ => (-(2 * π * I * (z : ℂ)) : ℂ) := by
    have := UpperHalfPlane.continuous_coe; fun_prop
  refine
    lift_eq (S := (univ : Set ℍ)) isPreconnected_univ (q := G.pr) (f := fun z : ℍ =>
      G.A (-(2 * π * I * z))) (g := fun z => ω * ycay o (Z.Φ 1 z))
      (G.A_cont.comp h1.continuousOn fun z _ => arg_Hr z)
      ((Sect.ycay_cont.comp (Z.Φ_cont 1)).const_mul ω |>.continuousOn)
      (fun z _ => G.pr_univ.inj_near (G.A_lt (arg_Hr z))) (fun z _ => ?_)
      (mem_univ (pt 0 1)) ?_ z (mem_univ z)
  · rw [G.A_pr (arg_Hr z), hr, Z.Φ_p, neg_neg, ← L.β 1 (by simpa using ee_mem z)]; rfl
  · have e : (-(2 * π * I * (pt 0 1 : ℂ)) : ℂ) = ((2 * π * 1 : ℝ) : ℂ) :=
      by
      rw [pt_coe one_pos]
      have : (⟨0, 1⟩ : ℂ) = I := rfl
      rw [this]; push_cast; linear_combination (-(2 * π) : ℂ) * I_mul_I
    simp only [e]
    rw [G.A_arm one_pos, arm_rot L hr one_pos, Z.Φ_arm 1 1 one_pos]

end

/-! ## Pairs and ends -/

/-- the external ray, up to its landing point -/
lemma ray_eq {p : ℝ} (R : ArmLoop.Rays C p) {Φ : ℂ → ℂ} (he : EqOn R.ψ Φ {z | 1 < ‖z‖})
    (hray : Z.ray = eray Φ) (ϑ d : ℝ) :
    Z.ray ϑ d = R.ψ (exp (((2 : ℝ) ^ (-d) : ℝ) + 2 * π * ϑ * I)) := by
  rw [hray, eray, he (eray_lt ϑ d)]

lemma ray_tendsto {p : ℝ} (R : ArmLoop.Rays C p) {Φ : ℂ → ℂ} (he : EqOn R.ψ Φ {z | 1 < ‖z‖})
    (hray : Z.ray = eray Φ) (ϑ : ℝ) : Tendsto (Z.ray ϑ) atTop (𝓝 (R.ψ (ex ϑ))) :=
  by
  have h1 :
    Tendsto (fun d : ℝ => exp ((((2 : ℝ) ^ (-d) : ℝ) : ℂ) + 2 * π * ϑ * I)) atTop
      (𝓝[{z | 1 ≤ ‖z‖}] ex ϑ) :=
    by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun d => (eray_lt ϑ d).le⟩
    have h2 : Tendsto (fun d : ℝ => (2 : ℝ) ^ (-d)) atTop (𝓝 0) :=
      by
      simp only [Real.rpow_def_of_pos two_pos]
      exact
        Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.const_mul_atBot (Real.log_pos one_lt_two))
    have h3 :=
      (continuous_exp.tendsto _).comp
        (((continuous_ofReal.tendsto (0 : ℝ)).comp h2).add_const (2 * π * ϑ * I : ℂ))
    rw [ofReal_zero, zero_add] at h3; exact h3
  exact
    ((R.ψ_cont _ (norm_ex ϑ).ge).tendsto.comp h1).congr fun d => (ray_eq R he hray ϑ d).symm

/-- the internal ray lands at the boundary point of the same angle -/
lemma int_tendsto (L : Link G Z) (i : ℤ) (φ : ℝ) :
    Tendsto (fun s : ℝ => Z.B i (ee (pt φ s))) (𝓝[>] 0) (𝓝 (G.β i (ex φ))) :=
  by
  have h1 :
    Tendsto (fun s : ℝ => ((Real.exp (-(2 * π * s)) : ℝ) * exp (2 * π * φ * I) : ℂ))
      (𝓝[>] 0) (𝓝[closedBall 0 1] ex φ) :=
    by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have :
        Continuous fun s : ℝ => ((Real.exp (-(2 * π * s)) : ℝ) * exp (2 * π * φ * I) : ℂ) :=
        by fun_prop
      have h2 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [ex] using h2
    · filter_upwards [self_mem_nhdsWithin] with s hs
      rw [← Sect.ee_pt hs]; exact mem_closedBall_zero_iff.2 (Sect.ee_ball _).le
  refine
    ((G.β_cont i _ (mem_closedBall_zero_iff.2 (norm_ex φ).le)).tendsto.comp h1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Function.comp_apply, ← Sect.ee_pt hs];
  exact L.β i (mem_ball_zero_iff.2 (Sect.ee_ball _))

/-- **Definition 9.1 in the two settings**: for `φ` in `(-1/2, 1/2)` the pairs are the same.
-/
theorem isPair_iff {p : ℝ} {R : ArmLoop.Rays C p} (L : Link R.toDyn Z) {Φ : ℂ → ℂ}
    (he : EqOn R.ψ Φ {z | 1 < ‖z‖}) (hray : Z.ray = eray Φ) {i : ℤ} {φ ϑ : ℝ}
    (hφ : φ ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) : R.IsPair i φ ϑ ↔ Z.IsPair i φ ϑ :=
  by
  have h1 := int_tendsto L i φ
  have h2 := ray_tendsto R he hray ϑ
  constructor
  · rintro ⟨⟨q, hq, m, hm⟩, hne, heq⟩
    exact
      ⟨hφ.1, hφ.2, fun h => hne 0 (by simpa using h), ⟨q, hq, m, by linarith⟩, _, h1,
        heq ▸ h2⟩
  · rintro ⟨-, -, hne, ⟨q, hq, m, hm⟩, z₀, k1, k2⟩
    refine
      ⟨⟨q, hq, m, by linarith⟩, fun l hl => ?_,
        (tendsto_nhds_unique h2 k2).trans (tendsto_nhds_unique h1 k1).symm⟩
    obtain ⟨g1, g2⟩ := hφ
    rw [hl] at g1 g2 hne
    have g3 : -1 < l := by exact_mod_cast (show (-1 : ℝ) < l by linarith)
    have g4 : l < 1 := by exact_mod_cast (show (l : ℝ) < 1 by linarith)
    exact hne (by exact_mod_cast (show l = 0 by omega))

/-- **Definition 9.2 in the two settings**: the end `u` of the lifted path in `𝔻` is the end in
`ℍ`, up to the rotation. -/
theorem isEnd_eq {p : ℝ} {R : ArmLoop.Rays C p} (L : Link R.toDyn Z) {Φ : ℂ → ℂ} (he : EqOn R.ψ Φ
    {z | 1 < ‖z‖}) (hray : Z.ray = eray Φ) {ω : ℂ}
    (hr : ∀ z : ℍ, R.pr (ω * ycay o z) = Z.p 1 z) {φ ϑ d : ℝ} {u : ℝ → ℍ} (hu : Z.IsEnd 1 φ ϑ u)
        {x : ℂ} (hx : R.IsEnd φ ϑ (2 ^ (-d)) x) :
    x = ω * ycay o (u d) := by
  obtain ⟨B, b1, b2, b3, b4, rfl⟩ := hx
  obtain ⟨v, v1, v2⟩ := hu.lim
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- the start
  have h0 : B (2 * π * ϑ * I) = ω * ycay o v := by
    rw [b4]
    have h1 : Tendsto (fun s : ℝ => R.A (-(2 * π * I * (pt φ s : ℂ)))) (𝓝[>] 0) (𝓝 (R.A (-(2 * π *
        φ * I)))) := by
      refine (R.A_cont _ (ArmLoop.Rays.A_ray φ).1).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_,
          Eventually.of_forall fun s => arg_Hr _⟩)
      have h2 : Continuous fun s : ℝ => (-(2 * π * φ * I) + 2 * π * s : ℂ) := by fun_prop
      have h3 := (h2.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simp only [ofReal_zero, mul_zero, add_zero] at h3
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [pt_coe hs, show (⟨φ, s⟩ : ℂ) = φ + s * I by apply Complex.ext <;> simp]
      linear_combination (2 * π * s : ℂ) * I_mul_I
    refine tendsto_nhds_unique h1 ?_
    simp only [A_rot L hr]
    exact ((Sect.ycay_cont.tendsto v).comp v1).const_mul ω
  classical
  set g : ℝ → ℂ := fun s => if s ≤ 0 then ω * ycay o v else ω * ycay o (u (-Real.log s / Real.log
      2)) with hg
  have hg0 : g 0 = ω * ycay o v := ite_eq_left le_rfl
  have hg1 : ∀ s, 0 < s → g s = ω * ycay o (u (-Real.log s / Real.log 2)) := fun s hs =>
      ite_eq_right (not_le.2 hs)
  have hgc : ContinuousOn g (Ici 0) := fun s hs => by
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ s from hs) with h | h
    · rw [← h, ← insert_Ioi, continuousWithinAt_insert_self, ContinuousWithinAt, hg0]
      have h1 : Tendsto (fun s : ℝ => u (-Real.log s / Real.log 2)) (𝓝[>] 0) (𝓝 v) :=
        v2.comp ((tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).atTop_div_const hl2)
      exact (((Sect.ycay_cont.tendsto v).comp h1).const_mul ω).congr' (by
          filter_upwards [self_mem_nhdsWithin] with t ht using (hg1 t ht).symm)
    · have h1 : ContinuousAt (fun s : ℝ => ω * ycay o (u (-Real.log s / Real.log 2))) s :=
        (Sect.ycay_cont.continuousAt.comp (hu.cont.continuousAt.comp ((Real.continuousAt_log
            h.ne').neg.div_const _))).const_mul ω
      exact (h1.congr (by filter_upwards [lt_mem_nhds h] with x hx using (hg1 x
          hx).symm)).continuousWithinAt
  have hray' : ∀ s : ℝ, 0 < s → Z.ray ϑ (-Real.log s / Real.log 2) = R.ψ (exp (s + 2 * π * ϑ * I))
      := fun s hs => by
    rw [ray_eq R he hray]
    have e : (2 : ℝ) ^ (-(-Real.log s / Real.log 2)) = s := by
      rw [Real.rpow_def_of_pos two_pos, show Real.log 2 * -(-Real.log s / Real.log 2) =
          Real.log s by field_simp, Real.exp_log hs]
    rw [e]
  have key := lift_eq (S := Ici (0 : ℝ)) isPreconnected_Ici (q := R.pr) (f := fun s : ℝ => B (s +
      2 * π * ϑ * I)) (g := g)
    (b1.comp (by fun_prop) fun s hs => ArmLoop.Rays.ray_Hr hs ϑ) hgc (fun s hs =>
        R.pr_univ.inj_near (b2 _ (ArmLoop.Rays.ray_Hr hs ϑ))) (fun s hs => by
      rw [b3 _ (ArmLoop.Rays.ray_Hr hs ϑ)]
      rcases eq_or_lt_of_le (show (0 : ℝ) ≤ s from hs) with h | h
      · rw [← h, hg0, ← h0, b3 _ (by have := ArmLoop.Rays.ray_Hr le_rfl ϑ; simpa using this)]; simp
      · rw [hg1 s h, hr, hu.lift, hray' s h]) (mem_Ici.2 le_rfl)
          (by simp only [ofReal_zero, zero_add]; rw [h0, hg0])
  have h2 : (0 : ℝ) < 2 ^ (-d) := by positivity
  have h3 := key _ (mem_Ici.2 h2.le)
  rw [h3, hg1 _ h2, Real.log_rpow two_pos]
  congr 3; field_simp

end MLC.ArmWire

namespace MLC.ArmWire
open MLC.FinOrb MLC.ArcOrder MLC.ArmLoop MLC.Cusp MLC.Short

/-! ## The length of a pair is finite -/

variable {C C' : ℝ} {D : Center.Data C'} {Z : Short.Dyn D}

/--
the lifts of the external rays: a change of the depth by `x` moves the end by at most `x log 2`
-/
lemma ray_lip {Φ : ℂ → ℂ} (hΦ : Boettcher Z.c Φ) (hray : Z.ray = eray Φ) {i : ℤ} {ϑ : ℝ}
    {u : ℝ → ℍ} (hu : Continuous u) (hp : ∀ d, Z.p i (u d) = Z.ray ϑ d) (d d' : ℝ) :
    dist (u d) (u d') ≤ Real.log 2 * |d - d'| :=
  by
  have hpi := Real.pi_pos
  set H : ℍ → ℂ := fun z => Φ (exp (-(2 * π * I * z))) with hH
  have hgt : ∀ z : ℍ, 1 < ‖exp (-(2 * π * I * (z : ℂ)) : ℂ)‖ := fun z =>
    by
    rw [norm_exp, Real.one_lt_exp_iff,
      show (-(2 * π * I * (z : ℂ)) : ℂ) = ((-(2 * π) : ℝ) : ℂ) * (I * z) by push_cast; ring,
      re_ofReal_mul, I_mul_re, UpperHalfPlane.coe_im]
    have := z.im_pos; nlinarith [mul_pos hpi this]
  have hpt : ∀ e : ℝ, H (Short.pt (-ϑ) (2 ^ (-e) / (2 * π))) = Z.ray ϑ e := fun e =>
    by
    have h0 : (0 : ℝ) < 2 ^ (-e) / (2 * π) := by positivity
    rw [hH, hray, eray]; simp only
    congr 2
    rw [pt_coe h0,
      show (⟨-ϑ, 2 ^ (-e) / (2 * π)⟩ : ℂ) = -ϑ + ((2 ^ (-e) / (2 * π) : ℝ) : ℂ) * I
        by
        apply Complex.ext
        · rw [add_re, re_ofReal_mul]; simp
        · rw [add_im, im_ofReal_mul]; simp]
    have hpc : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    rw [ofReal_div]
    have : (((2 * π : ℝ)) : ℂ) = 2 * π := by push_cast; rfl
    rw [this]; field_simp; linear_combination (-(((2 : ℝ) ^ (-e) : ℝ) : ℂ)) * I_sq
  have hol : Hol H :=
    hol_of (g := fun z => Φ (exp (-(2 * π * I * z))))
      (fun z =>
        by
        have h1 : DifferentiableAt ℂ Φ (exp (-(2 * π * I * (z : ℂ)))) :=
          hΦ.diff.differentiableAt
            ((isOpen_lt continuous_const continuous_norm).mem_nhds (hgt z))
        exact DifferentiableAt.comp (z : ℂ) h1 (by fun_prop))
      fun z => rfl
  have hHY : ∀ z, H z ∈ (range Z.w)ᶜ := fun z =>
    by
    rintro ⟨j, hj⟩
    have h1 := Gr_boettcher hΦ (hgt z)
    have h2 : Gr Z.c (H z) = 0 := by rw [← hj, ← Z.B_zero, Z.B_Gr j 0 (by simp)]
    have h3 := Real.log_pos (hgt z)
    rw [← h1] at h3; exact h3.ne h2.symm
  obtain ⟨Ψ, h1, h2, h3⟩ :=
    (Z.p_cov i).lift hol hHY (a := Short.pt (-ϑ) (2 ^ (-(0 : ℝ)) / (2 * π))) (b := u 0)
      (by rw [hp, hpt])
  have hdiv : ∀ e : ℝ, (0 : ℝ) < 2 ^ (-e) / (2 * π) := fun e => by positivity
  have hc : Continuous fun e : ℝ => Short.pt (-ϑ) (2 ^ (-e) / (2 * π)) :=
    by
    refine (continuousOn_pt (-ϑ)).comp_continuous ?_ hdiv
    have : Continuous fun d : ℝ => (2 : ℝ) ^ (-d) :=
      continuous_const.rpow continuous_neg fun _ => Or.inl two_ne_zero
    fun_prop
  have key : ∀ e, u e = Ψ (Short.pt (-ϑ) (2 ^ (-e) / (2 * π))) := fun e =>
    eq_of_locInj (q := Z.p i) hu (h1.upc.comp hc)
      (fun e => by rw [hp, Function.comp_apply, h2, hpt]) (fun e => Z.locInj_p i _) (a := 0)
      h3.symm e
  rw [key, key]
  refine
    (schwarz_pick h1 _ _).trans ((dist_pt_vert _ (hdiv d) (hdiv d')).trans (le_of_eq ?_))
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_rpow two_pos,
    Real.log_rpow two_pos]
  rw [show
      -d * Real.log 2 - Real.log (2 * π) - (-d' * Real.log 2 - Real.log (2 * π)) =
        -((d - d') * Real.log 2)
      by ring,
    abs_neg, abs_mul, abs_of_pos (Real.log_pos one_lt_two), mul_comm]

lemma ray_adm {ϑ d : ℝ} (hd : 0 ≤ d) : Z.Adm (Z.ray ϑ d) := by
  refine ⟨?_, fun j b hb h => absurd h.symm (Sect.ray_ne_B Z ϑ d j hb)⟩
  rw [Z.ray_Gr]; exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)

/--
**Definition 9.1, change of the depth**: the lengths at two depths differ by at most `log 2` times
the difference of the depths
-/
theorem len_depth {Φ : ℂ → ℂ} (hΦ : Boettcher Z.c Φ) (hray : Z.ray = eray Φ) {i : ℤ}
    {φ ϑ : ℝ} {u : ℝ → ℍ} (hu : Z.IsEnd i φ ϑ u) {d d' : ℝ} (hd : 0 ≤ d) (hd' : 0 ≤ d') :
    Z.len i φ u d ≤ Z.len i φ u d' + ENNReal.ofReal (Real.log 2 * |d - d'|) :=
  by
  set γ' : Path (u d') (u d) :=
    ⟨⟨fun t => u (d' + t * (d - d')), hu.cont.comp (by fun_prop)⟩, by simp, by simp⟩ with hγ
  have hv : eVariationOn γ' univ ≤ ENNReal.ofReal (Real.log 2 * |d - d'|) :=
    var_le_of_lip fun s t =>
      by
      refine (ray_lip hΦ hray hu.cont hu.lift _ _).trans (le_of_eq ?_)
      rw [show d' + (s : ℝ) * (d - d') - (d' + t * (d - d')) = (s - t) * (d - d') by ring,
        abs_mul];
      ring
  have ha : ∀ t, Z.Adm (Z.p i (γ' t)) := fun t =>
    by
    change Z.Adm (Z.p i (u _))
    rw [hu.lift]
    refine ray_adm ?_
    have h1 := t.property.1; have h2 := t.property.2
    nlinarith [mul_nonneg h1 hd, mul_nonneg (sub_nonneg.2 h2) hd']
  rw [Short.Dyn.len, Short.Dyn.len, ENNReal.iInf₂_add]
  refine le_iInf₂ fun γ hγ => ?_
  refine
    (iInf₂_le (γ.trans γ') fun t => ?_).trans ((var_trans _ _).trans (add_le_add le_rfl hv))
  have : (γ.trans γ') t ∈ range (γ.trans γ') := ⟨t, rfl⟩
  rw [Path.trans_range] at this
  rcases this with ⟨s, hs⟩ | ⟨s, hs⟩ <;> rw [← hs]
  · exact hγ s
  · exact ha s

/-! ## The function `plen` -/

/--
**Definition 9.1**: the length of the pair `(i, φ, ϑ)` at depth `d`, as defined in Section 9
(`Short.Dyn.len`), for the representative of `φ` in `[-1/2, 1/2]`. It is a real number, since the
lengths
are finite (`len_depth` and Proposition 10.7). -/
noncomputable def plenOf (Z : Short.Dyn D) (i : ℤ) (φ ϑ d : ℝ) : ℝ :=
  open Classical in
    if h : ∃ u, Z.IsEnd i (φ - round φ) ϑ u then (Z.len i (φ - round φ) h.choose d).toReal
    else 0

lemma round_zero {φ : ℝ} (hφ : φ ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) : round φ = 0 := by
  rw [round_eq_zero_iff]; exact ⟨by have := hφ.1; linarith, by have := hφ.2; linarith⟩

lemma plenOf_eq {i : ℤ} {φ ϑ d : ℝ} {u : ℝ → ℍ} (hu : Z.IsEnd i (φ - round φ) ϑ u) :
    plenOf Z i φ ϑ d = (Z.len i (φ - round φ) u d).toReal := by
  have h : ∃ u, Z.IsEnd i (φ - round φ) ϑ u := ⟨u, hu⟩
  rw [plenOf, dite_eq_left h, h.choose_spec.unique Z hu]

lemma pair_repr {p : ℝ} {R : ArmLoop.Rays C p} {i : ℤ} {φ ϑ : ℝ} (h : R.IsPair i φ ϑ) :
    φ - round φ ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) ∧ R.IsPair i (φ - round φ) ϑ := by
  obtain ⟨φ', h1, h2, h3⟩ := (show Per φ from ⟨h.per, h.ne⟩).repr
  obtain ⟨m, hm⟩ := ex_eq.1 h3
  have h4 : φ - round φ = φ' := by
    have h5 := round_zero h1
    rw [hm, round_add_intCast] at h5
    have h6 : (round φ : ℝ) = -m := by exact_mod_cast (show round φ = -m by omega)
    rw [h6, hm]; ring
  rw [h4]; exact ⟨h1, h2.1, h2.2, by rw [h3]; exact h.eq⟩

/--
**The inputs of Section 11 from the results of Sections 9 and 10** for the same component.
-/
theorem input {p : ℝ} {R : ArmLoop.Rays C p} (L : Link R.toDyn Z) {Φ : ℂ → ℂ}
    (hΦ : Boettcher Z.c Φ) (he : EqOn R.ψ Φ {z | 1 < ‖z‖}) (hray : Z.ray = eray Φ)
    (hpl : R.plen = plenOf Z) (hp : 1 ≤ p) {D₁ B₀ C₁₁ C₁₄ A : ℝ} (hD₁0 : 0 ≤ D₁)
    (hD₁ : D₁ ≤ C) (hB₀ : B₀ ≤ C) (hC₁₁ : C₁₁ ≤ C) (hA : A ≤ C)
    (h107 :
      ∀ i φ ϑ u,
        Z.IsPair i φ ϑ →
          Z.IsEnd i φ ϑ u →
            ∀ d : ℝ,
              (D.k * D.nm : ℕ) * LoopLength.Lp p ^ 2 ≤ d →
                Z.len i φ u d ≤ ENNReal.ofReal (D₁ * LoopLength.Lp p))
    (h95 : Sect.Prop95 Z B₀ C₁₁ C₁₄ (LoopLength.Lp p))
    (h93 :
      ∀ i φ ϑ u,
        Z.IsPair i φ ϑ →
          Z.IsEnd i φ ϑ u →
            ∀ z, Z.OnPath i φ u z → ‖ycay o z - D.η i‖ ≤ A * (1 / D.k + (1 - ‖ycay o z‖))) :
    R.Input :=
  by
  have hL1 : 1 ≤ LoopLength.Lp p :=
    by
    have := Real.exp_one_lt_d9
    rw [LoopLength.Lp, Real.le_log_iff_exp_le (by linarith)]; linarith
  have hn : R.n = D.k * D.nm := by rw [ArmLoop.Dyn.n, L.k, L.nm]
  obtain ⟨ω, hω, hr⟩ := L.exists_rot
  have hk0 : (0 : ℝ) ≤ 1 / D.k := by positivity
  refine
    ⟨fun i φ ϑ hP d hd => ?_, fun K x₁ x₂ hK hx₁ hx hlen φ ϑ hP hφ d hd1 hd2 x hx' => ?_,
      fun φ ϑ hP hφ d hd x hx' => ?_⟩
  · obtain ⟨hφ, hP'⟩ := pair_repr hP
    have hZ := (isPair_iff L he hray hφ).1 hP'
    obtain ⟨u, hu⟩ := hZ.exists_end Z
    rw [hpl, plenOf_eq hu]
    rw [hn] at hd
    refine
      (ENNReal.toReal_le_of_le_ofReal (by positivity) (h107 i _ ϑ u hZ hu d hd)).trans ?_
    exact mul_le_mul_of_nonneg_right hD₁ (by linarith)
  · have hZ := (isPair_iff L he hray hφ).1 hP
    obtain ⟨u, hu⟩ := hZ.exists_end Z
    rw [isEnd_eq L he hray hr hu hx', rot_dd hω, L.k]
    rw [hn] at hd1 hd2 hlen
    set S := Real.log (2 * K) + Real.log (LoopLength.Lp p) with hS
    have hS0 : 0 ≤ S := add_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg hL1)
    have hceil : (⌈B₀ * S⌉₊ : ℝ) ≤ ⌈C * S⌉₊ := by
      exact_mod_cast Nat.ceil_mono (mul_le_mul_of_nonneg_right hB₀ hS0)
    have hlen' :
      ∀ i φ ϑ u d,
        Z.IsPair i φ ϑ →
          Z.IsEnd i φ ϑ u →
            ((D.k * D.nm : ℕ) : ℝ) * x₁ ≤ d →
              d ≤ (D.k * D.nm : ℕ) * x₂ → Z.len i φ u d ≤ ENNReal.ofReal K :=
      by
      intro i φ ϑ u d hP hE h1 h2
      have hφ : φ ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := ⟨hP.lo, hP.hi⟩
      have h3 := hlen i φ ϑ ((isPair_iff L he hray hφ).2 hP) d h1 h2
      have h4 : φ - round φ = φ := by rw [round_zero hφ]; simp
      rw [hpl, plenOf_eq (by rw [h4]; exact hE), h4] at h3
      have hd0 : 0 ≤ d := le_trans (by positivity) h1
      have h5 :=
        len_depth hΦ hray hE hd0 (d' := (D.k * D.nm : ℕ) * LoopLength.Lp p ^ 2)
          (by positivity)
      have h6 := h107 i φ ϑ u hP hE _ le_rfl
      have h7 : Z.len i φ u d ≠ ⊤ :=
        (h5.trans_lt
            (ENNReal.add_lt_top.2
              ⟨h6.trans_lt ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)).ne
      rw [← ENNReal.ofReal_toReal h7]; exact ENNReal.ofReal_le_ofReal h3
    have hn0 : (0 : ℝ) ≤ (D.k * D.nm : ℕ) := Nat.cast_nonneg _
    have h1 :=
      ((h95 K _ hK rfl x₁ x₂ hx₁ hlen' 1 φ ϑ u d hZ hu hd2).1
            (le_trans (mul_le_mul_of_nonneg_left (by linarith) hn0) hd1)).2
        (by simp)
    refine h1.trans ?_
    have h2 : 0 ≤ √K := Real.sqrt_nonneg K
    have h3 : C₁₁ * (1 + ⌈B₀ * S⌉₊ + √K) ≤ C * (1 + ⌈C * S⌉₊ + √K) := by gcongr; linarith
    linarith
  · have hZ := (isPair_iff L he hray hφ).1 hP
    obtain ⟨u, hu⟩ := hZ.exists_end Z
    rw [isEnd_eq L he hray hr hu hx', η_rot L hr, ← mul_sub, norm_mul, norm_mul, hω,
      one_mul, one_mul, L.k]
    refine
      (h93 1 φ ϑ u hZ hu (u d) (Or.inr (Or.inr (Or.inr (Or.inr ⟨d, hd, rfl⟩))))).trans ?_
    have := norm_ycay_lt o (u d)
    exact mul_le_mul_of_nonneg_right hA (by linarith)

end MLC.ArmWire

namespace MLC.ArmWire
open MLC.FinOrb MLC.ArcOrder MLC.ArmLoop MLC.Cusp

/-! ## The arms and the rays at a vertex -/

/-- a logarithm along a path that follows the external ray of angle `θ` at the end -/
lemma log_asym {c v : ℂ} {Φ : ℂ → ℂ} (hΦ : Boettcher c Φ) {q g : ℝ → ℂ} (hg : IsLog v q g)
    {ρ : ℝ → ℝ} (hρ : Continuous ρ) (hρt : Tendsto ρ atTop atTop) {θ : ℝ}
    (hq : ∀ᶠ s in atTop, q s = Φ (exp (ρ s + 2 * π * I * θ))) :
    ∃ n : ℤ,
      Tendsto (fun s => (g s).im) atTop (𝓝 (2 * π * (θ + n))) ∧
        Tendsto (fun s => (g s).re) atTop atTop :=
  by
  set W : ℝ → ℂ := fun s => exp (ρ s + 2 * π * I * θ) with hW
  have hWn : ∀ s, ‖W s‖ = Real.exp (ρ s) := fun s => Crossing.norm_exp_ray _ _
  have hinf : Tendsto W atTop (Bornology.cobounded ℂ) :=
    by
    rw [← tendsto_norm_atTop_iff_cobounded]
    simp only [hWn]; exact Real.tendsto_exp_atTop.comp hρt
  have h2 : Tendsto (fun s => exp (g s - (ρ s + 2 * π * I * θ))) atTop (𝓝 1) :=
    by
    have h3 := (hΦ.norm.comp hinf).sub ((tendsto_inv₀_cobounded.comp hinf).const_mul v)
    rw [mul_zero, sub_zero] at h3
    refine h3.congr' ?_
    filter_upwards [hq] with s hs
    rw [exp_sub, hg.eq, sub_div, hs]; rfl
  obtain ⟨l, hl, h4⟩ := log_tendsto (by have := hg.arc.cont; fun_prop) one_ne_zero h2
  obtain ⟨n, rfl⟩ := Complex.exp_eq_one_iff.1 hl
  refine ⟨n, ?_, ?_⟩
  · have h5 := ((continuous_im.tendsto _).comp h4).add_const (2 * π * θ)
    have e : (n * (2 * π * I) : ℂ).im + 2 * π * θ = 2 * π * (θ + n) := by simp; ring
    rw [e] at h5
    refine h5.congr fun s => ?_
    simp
  · have h5 := (continuous_re.tendsto _).comp h4
    refine (h5.add_atTop hρt).congr fun s => ?_
    simp

variable {C C₀ : ℝ} {p : ℝ}

/--
the configuration `K` and the setting `R` of Section 11 belong to the same center; `Φ` is the
Böttcher map and `th i` are the angles of the rays at `v i`
-/
structure At (K : Config C₀) (R : ArmLoop.Rays C p) (Φ : ℂ → ℂ) (th : ℤ → ℤ → ℝ) :
    Prop where
  c : R.c = K.c
  w : R.w = K.w
  k : R.D.k = K.k
  nm : R.D.nm = K.nm
  β : ∀ i, EqOn (R.β i) (K.B i) (ball 0 1)
  v : ∀ i, R.β i 1 = K.v i
  ext : EqOn R.ψ Φ {z | 1 < ‖z‖}
  boett : Boettcher K.c Φ
  rays : ∀ i, VertexRays K.k K.nm K.ν (K.v i) Φ (th i)

variable {K : Config C₀} {R : ArmLoop.Rays C p} {Φ : ℂ → ℂ} {th : ℤ → ℤ → ℝ}

lemma At.n (S : At K R Φ th) : R.n = K.k * K.nm := by rw [ArmLoop.Dyn.n, S.k, S.nm]

/-- **[Jas26b, Lemma 5.2(a)]**: `f` maps the vertex of `D_i` to that of `D_{i+1}` -/
lemma At.β_f (S : At K R Φ th) (i : ℤ) : ArmLoop.f R.c (R.β i 1) = R.β (i + 1) 1 := by
  rw [S.v, S.v, S.c]; exact K.v_step i

/-- **[Jas26b, Lemma 5.2(a)]**: the vertex of `D_v` is the only vertex on `∂D_i` -/
lemma At.vertex_only (S : At K R Φ th) (i v : ℤ) (b : ℂ) (hb : ‖b‖ ≤ 1)
    (h : R.β i b = R.β v 1) : b = 1 :=
  by
  have h1 := R.β_F i b hb
  have h2 := R.β_F v 1 (by simp)
  rw [h, h2, one_pow, ← h] at h1
  have h3 :=
    R.β_inj i (mem_closedBall_zero_iff.2 hb)
      (mem_closedBall_zero_iff.2 (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hb))
      h1
  have h4 : b * (b - 1) = 0 := by linear_combination -h3
  rcases mul_eq_zero.1 h4 with h5 | h5
  · rw [h5, R.β_zero, S.v, S.w] at h; exact absurd h.symm (K.v_ne _ _)
  · exact sub_eq_zero.1 h5

lemma At.rayG_eq (S : At K R Φ th) {θ t : ℝ} (ht : 0 < t) :
    Crossing.rayG Φ θ t = R.ψ (exp (t + 2 * π * θ * I)) :=
  by
  rw [Crossing.rayG, show (2 * π * I * θ : ℂ) = 2 * π * θ * I by ring, S.ext]
  change (1 : ℝ) < ‖(_ : ℂ)‖; rw [ArmLoop.Rays.exp_ray_norm]; exact Real.one_lt_exp_iff.2 ht

lemma At.rayG_tendsto (S : At K R Φ th) (θ : ℝ) :
    Tendsto (Crossing.rayG Φ θ) (𝓝[>] 0) (𝓝 (R.ψ (ex θ))) :=
  by
  have h1 :
    Tendsto (fun t : ℝ => exp (t + 2 * π * θ * I)) (𝓝[>] 0) (𝓝[{z | 1 ≤ ‖z‖}] ex θ) :=
    by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun t : ℝ => exp (t + 2 * π * θ * I) := by fun_prop
      have h2 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [ArmLoop.Rays.exp_ray_zero] at h2
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [ArmLoop.Rays.exp_ray_norm]; exact Real.one_le_exp (le_of_lt ht)
  refine ((R.ψ_cont _ (norm_ex θ).ge).tendsto.comp h1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht using (S.rayG_eq ht).symm

lemma At.lands (S : At K R Φ th) {θ : ℝ} {z : ℂ} :
    Tendsto (Crossing.rayG Φ θ) (𝓝[>] 0) (𝓝 z) ↔ R.ψ (ex θ) = z :=
  ⟨fun h => tendsto_nhds_unique (S.rayG_tendsto θ) h, fun h => h ▸ S.rayG_tendsto θ⟩

lemma At.land_th (S : At K R Φ th) (i r : ℤ) : R.ψ (ex (th i r)) = R.β i 1 := by
  rw [S.v]; exact S.lands.1 ((S.rays i).land r)

lemma th_add (S : At K R Φ th) (i r n : ℤ) : th i (r + K.k * n) = th i r + n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show r + (K.k : ℤ) * (n + 1) = r + K.k * n + K.k by ring, (S.rays i).per, ih];
    push_cast; ring
  | pred n ih =>
    have := (S.rays i).per (r + K.k * (-n - 1))
    rw [show r + (K.k : ℤ) * (-n - 1) + K.k = r + K.k * (-n) by ring, ih] at this
    push_cast at this ⊢; linarith

/-- the landing points on `∂D_i` off the vertex are not vertices -/
lemma At.land_ne (S : At K R Φ th) {i j : ℤ} {b : ℂ} (hb : ‖b‖ ≤ 1) (hb1 : b ≠ 1) :
    R.β j b ≠ R.β i 1 := fun h => hb1 (S.vertex_only j i b hb h)

/-- the path of the angle `-1` in `D_j`, continued by an external ray: the radius -/
noncomputable def xr (s : ℝ) : ℝ := max (E (min s 0) - max s 0 * (1 + E 0)) (-1)

lemma xr_cont : Continuous xr := by have := continuous_E; unfold xr; fun_prop
lemma xr_neg {s : ℝ} (hs : s ≤ 0) : xr s = E s := by
  rw [xr, min_eq_left hs, max_eq_right hs, zero_mul, sub_zero, max_eq_left]; linarith [(E_mem s).1]
lemma xr_one : xr 1 = -1 := by
  rw [xr, min_eq_right zero_le_one, max_eq_left zero_le_one, one_mul, max_eq_right]; linarith
lemma xr_ge (s : ℝ) : -1 ≤ xr s := le_max_right _ _
lemma xr_lt (s : ℝ) : xr s < 1 := by
  refine max_lt ?_ (by norm_num)
  have h1 := (E_mem (min s 0)).2
  have h2 : 0 ≤ max s 0 * (1 + E 0) := mul_nonneg (le_max_right _ _) (by linarith [(E_mem 0).1])
  linarith
lemma xr_norm (s : ℝ) : ‖(xr s : ℂ)‖ ≤ 1 := by
  rw [norm_real, Real.norm_eq_abs, abs_le]; exact ⟨xr_ge s, (xr_lt s).le⟩
lemma xr_ne (s : ℝ) : (xr s : ℂ) ≠ 1 := fun h => (xr_lt s).ne (by exact_mod_cast h)

/-- the arm of `D_j`, the internal ray of angle `1/2`, and the external ray of angle `ϑ` -/
noncomputable def pth (R : ArmLoop.Rays C p) (j : ℤ) (ϑ s : ℝ) : ℂ :=
  if s ≤ 1 then R.β j (xr s) else R.ψ (exp ((max (s - 1) 0 : ℝ) + 2 * π * ϑ * I))

lemma pth_cont {j : ℤ} {ϑ : ℝ} (h : R.ψ (ex ϑ) = R.β j (-1)) : Continuous (pth R j ϑ) :=
  by
  refine Continuous.if_le ?_ ?_ continuous_id continuous_const fun s hs => ?_
  · exact
      (R.β_cont j).comp_continuous (continuous_ofReal.comp xr_cont) fun s =>
        mem_closedBall_zero_iff.2 (xr_norm s)
  · refine R.ψ_cont.comp_continuous (by fun_prop) fun s => ?_
    change (1 : ℝ) ≤ ‖(_ : ℂ)‖; rw [ArmLoop.Rays.exp_ray_norm];
    exact Real.one_le_exp (le_max_right _ _)
  · rw [show s = 1 from hs, xr_one, sub_self, max_self, ArmLoop.Rays.exp_ray_zero, h];
    push_cast; rfl

/-- a point of the path is not on the external rays that land at vertices -/
lemma pth_ne (S : At K R Φ th) {i j : ℤ} {ϑ : ℝ} (h : R.ψ (ex ϑ) = R.β j (-1)) {θ : ℝ}
    (hθ : R.ψ (ex θ) = R.β i 1) {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    R.ψ (exp (t + 2 * π * θ * I)) ≠ pth R j ϑ s :=
  by
  have hm1 : (-1 : ℂ) ≠ 1 := by norm_num
  have hne : R.β j (-1) ≠ R.β i 1 := S.land_ne (by simp) hm1
  rw [pth]
  split_ifs with hs
  · rcases ht.eq_or_lt with h0 | h0
    · rw [← h0, ArmLoop.Rays.exp_ray_zero, hθ];
      exact (S.land_ne (xr_norm s) (xr_ne s)).symm
    · exact
        (R.ψ_out _
              (by rw [ArmLoop.Rays.exp_ray_norm]; exact Real.one_lt_exp_iff.2 h0)).2
          j _ (xr_norm s)
  · have h1 : 0 < s - 1 := by linarith [not_le.1 hs]
    rw [max_eq_left h1.le]
    have hs1 : 1 < ‖exp ((s - 1 : ℝ) + 2 * π * ϑ * I : ℂ)‖ := by
      rw [ArmLoop.Rays.exp_ray_norm]; exact Real.one_lt_exp_iff.2 h1
    rcases ht.eq_or_lt with h0 | h0
    · rw [← h0, ArmLoop.Rays.exp_ray_zero];
      exact ((R.ψ_out _ hs1).1 _ (norm_ex θ)).symm
    · intro he
      have ht1 : 1 < ‖exp (t + 2 * π * θ * I : ℂ)‖ := by
        rw [ArmLoop.Rays.exp_ray_norm]; exact Real.one_lt_exp_iff.2 h0
      have h2 := R.ψ_inj ht1 hs1 he
      have h3 := congrArg norm h2
      rw [ArmLoop.Rays.exp_ray_norm, ArmLoop.Rays.exp_ray_norm] at h3
      rw [exp_ray, exp_ray, h3] at h2
      have h4 := mul_left_cancel₀ (by exact_mod_cast (Real.exp_pos _).ne') h2
      exact hne (by rw [← h, ← h4, hθ])

/-- integers `n r` that make `r ↦ r + k n r` monotone are constant -/
lemma shift_const {k : ℕ} (hk : 0 < k) {n : ℤ → ℤ} (hper : ∀ r, n (r + k) = n r)
    (hmono : ∀ r, r + k * n r < r + 1 + k * n (r + 1)) (r : ℤ) : n (r + 1) = n r :=
  by
  have hge : ∀ (r : ℤ) (m : ℕ), r + k * n r + m ≤ r + m + k * n (r + m) := fun r m => by
    induction m with
    | zero => simp
    | succ m ih =>
      have := hmono (r + m)
      push_cast at this ⊢
      rw [← add_assoc r (m : ℤ) 1]
      omega
  have h1 := hmono r
  have h2 := hge (r + 1) (k - 1)
  rw [show r + 1 + ((k - 1 : ℕ) : ℤ) = r + k by omega, hper] at h2
  have h3 : ((k - 1 : ℕ) : ℤ) = k - 1 := by omega
  have h4 : (k : ℤ) * (n (r + 1) - n r) = 0 := by rw [mul_sub]; omega
  rcases mul_eq_zero.1 h4 with h | h <;> omega

/--
**The arms continue between the rays** ([Jas26b, Lemma 5.2(a), (b)]): the external ray that lands
at the end of the internal ray of angle `1/2` of the `r`-th
basin at the vertex has its angle between those of the two rays adjacent to the arm. -/
theorem exists_between (S : At K R Φ th) (v : ℤ) :
    ∃ r₀ : ℤ,
      ∀ r : ℤ,
        ∃ ϑ ∈ Ioo (th v (r₀ + r)) (th v (r₀ + r + 1)),
          R.ψ (ex ϑ) = R.β (v + r * K.ν' * K.nm) (-1) :=
  by
  have hpi := Real.pi_pos
  have hR := S.rays v
  obtain ⟨Q, P, hQl⟩ :=
    ArcOrder.exists_fan K.two_le K.nm_pos K.v_per K.B_per K.v_step K.B_diff K.B_inj K.B_disj
      K.B_step K.B_lim K.mult K.μ_ne S.boett v hR
  obtain ⟨U, r₀, hUl, -, hUR⟩ := P.alternate K.inv
  have hexp : Tendsto Real.exp atTop atTop := Real.tendsto_exp_atTop
  choose n hn hnr using fun r =>
    log_asym S.boett (hQl r) Real.continuous_exp hexp
      (Eventually.of_forall fun s => rfl)
        -- the two rays adjacent to an arm have the same integer
  have hfar :
    ∀ {g d : ℝ → ℂ},
      Tendsto (fun s => (g s).re) atTop atTop →
        Tendsto (fun s => (d s).re) atTop atTop →
          ∀ s,
            ∀ᶠ t in atTop,
              (g s).re < (g t).re ∧
                (d s).re < (g t).re ∧ (g s).re < (d t).re ∧ (d s).re < (d t).re :=
    fun h1 h2 s => by
    filter_upwards [h1.eventually_gt_atTop _, h1.eventually_gt_atTop _,
      h2.eventually_gt_atTop _, h2.eventually_gt_atTop _] with t a b c d using ⟨a, b, c, d⟩
  have e1 : ∀ r, th v r + n r = th v (r + K.k * n r) := fun r => (th_add S v r (n r)).symm
  have hle : ∀ r, th v r + n r ≤ th v (r + 1) + n (r + 1) := fun r =>
    by
    have :=
      (P.R_succ r).le_end (P.R_arc _) (P.R_arc _) (P.R_dis _ _ (by omega))
        (hfar (hnr _) (hnr _)) (hn r) (hn (r + 1))
    exact le_of_mul_le_mul_left this (by positivity)
  have hk0 : 0 < K.k := P.k_pos
  have hper : ∀ r, n (r + K.k) = n r := fun r =>
    by
    have h1 := (hn r).add_const (2 * π)
    have h2 := tendsto_nhds_unique (h1.congr fun s => by rw [P.R_per]; simp) (hn (r + K.k))
    rw [hR.per] at h2
    have h3 : (2 * π) * ((n (r + K.k) : ℝ) - n r) = 0 := by linear_combination -h2
    have h4 := (mul_eq_zero.1 h3).resolve_left (by positivity)
    exact_mod_cast sub_eq_zero.1 h4
  have hconst : ∀ r, n (r + 1) = n r :=
    shift_const hk0 hper fun r => by
      have h1 := hle r
      rw [e1, e1, hR.mono.le_iff_le] at h1
      refine lt_of_le_of_ne h1 fun h2 => ?_
      have h3 : (K.k : ℤ) * (n r - n (r + 1)) = 1 := by linear_combination h2
      have h4 := Int.le_of_dvd one_pos ⟨_, h3.symm⟩
      have := K.two_le; omega
  refine ⟨r₀, fun r => ?_⟩
  set j := v + r * K.ν' * K.nm with hj
  obtain ⟨ϑ, hϑ⟩ := R.land j (1 / 2)
  rw [show ex (1 / 2) = -1 by
      rw [ex, show (2 * π * ((1 / 2 : ℝ) : ℂ) * I : ℂ) = π * I by push_cast; ring,
        exp_pi_mul_I]] at hϑ
  have hvj : R.β v 1 = K.v v := S.v v
  have hvj' : R.β j 1 = K.v v := by rw [S.v]; exact Config.per K.v_per ⟨r * K.ν', by rw [hj]; ring⟩
  have hne : ∀ s, pth R j ϑ s ≠ K.v v := fun s h =>
    by
    have h1 := pth_ne S hϑ (S.land_th v 0) le_rfl s
    rw [ArmLoop.Rays.exp_ray_zero, S.land_th, hvj] at h1; exact h1 h.symm
  have hxE : ∀ s : ℝ, s ≤ 0 → pth R j ϑ s = armPath K.B K.nm v (r * K.ν') s := fun s hs =>
    by
    rw [pth, ite_eq_left (hs.trans zero_le_one), xr_neg hs, armPath]
    exact
      S.β _
        (by
          rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_lt]
          exact ⟨by linarith [(E_mem s).1], (E_mem s).2⟩)
  obtain ⟨g₀, hg₀⟩ :=
    exists_isLog (pth_cont hϑ) hne
      ((P.a_lim (r * K.ν')).congr'
        (by filter_upwards [eventually_le_atBot 0] with s hs using (hxE s hs).symm))
  -- the logarithm that agrees with that of the arm
  obtain ⟨m, hm⟩ :=
    log_unique (S := Iic (0 : ℝ)) isPreconnected_Iic ⟨0, self_mem_Iic⟩
      (hUl r).arc.cont.continuousOn hg₀.arc.cont.continuousOn fun s hs => by
      rw [(hUl r).eq, hg₀.eq, hxE s hs]
  set g : ℝ → ℂ := fun s => g₀ s + (2 * π * m : ℝ) * I with hg'
  have hg : IsLog (K.v v) (pth R j ϑ) g := hg₀.add m
  have hgU : ∀ᶠ s in atBot, g s = U r s := by
    filter_upwards [eventually_le_atBot 0] with s hs using (hm s hs).symm
  obtain ⟨l, hl, hlr⟩ :=
    log_asym (ρ := fun s => max (s - 1) 0) (θ := ϑ) S.boett hg (by fun_prop)
      (tendsto_atTop_mono (fun s => le_max_left _ _)
        (tendsto_atTop_add_const_right _ (-1) tendsto_id))
      (by
        filter_upwards [eventually_gt_atTop 1] with s hs
        rw [pth, ite_eq_right (not_le.2 hs), S.ext,
          show (2 * π * I * ϑ : ℂ) = 2 * π * ϑ * I by ring]
        change (1 : ℝ) < ‖(_ : ℂ)‖
        rw [ArmLoop.Rays.exp_ray_norm, max_eq_left (by linarith)];
        exact Real.one_lt_exp_iff.2 (by linarith))
  have hdis : ∀ q, Dis (Q q) g := fun q s t h =>
    by
    have h1 := congrArg exp h
    rw [(hQl q).eq, hg.eq, sub_left_inj,
      show (2 * π * I * th v q : ℂ) = 2 * π * th v q * I by ring] at h1
    refine pth_ne S hϑ (S.land_th v q) (Real.exp_pos s).le t ?_
    rw [← h1, S.ext]
    change (1 : ℝ) < ‖(_ : ℂ)‖
    rw [ArmLoop.Rays.exp_ray_norm]; exact Real.one_lt_exp_iff.2 (Real.exp_pos s)
  have b1 : Below (Q (r₀ + r)) g :=
    Sect.below_congr (P.R_arc _) (hUl r).arc (P.R_arc _) hg.arc (P.dis_log (hUl r) _)
      (Eventually.of_forall fun s => rfl) hgU (hUR r).1
  have b2 : Below g (Q (r₀ + r + 1)) :=
    Sect.below_congr (hUl r).arc (P.R_arc _) hg.arc (P.R_arc _) (P.dis_log (hUl r) _).symm
      hgU (Eventually.of_forall fun s => rfl) (hUR r).2
  have c1 := b1.le_end (P.R_arc _) hg.arc (hdis _) (hfar (hnr _) hlr) (hn _) hl
  have c2 := b2.le_end hg.arc (P.R_arc _) (hdis _).symm (hfar hlr (hnr _)) hl (hn _)
  have c1' := le_of_mul_le_mul_left c1 (by positivity)
  have c2' := le_of_mul_le_mul_left c2 (by positivity)
  rw [hconst] at c2'
  set ϑ' : ℝ := ϑ + (l - n (r₀ + r) : ℤ) with hϑ'
  have hex : ex ϑ' = ex ϑ := ex_eq.2 ⟨_, hϑ'⟩
  have hn1 : ∀ q, ϑ' ≠ th v q := fun q h =>
    by
    have h1 := S.land_th v q
    rw [← h, hex, hϑ] at h1
    exact S.land_ne (by simp) (by norm_num) h1
  refine
          ⟨ϑ', ⟨lt_of_le_of_ne ?_ (hn1 _).symm, lt_of_le_of_ne ?_ (hn1 _)⟩, by
            rw [hex, hϑ]⟩ <;>
        rw [hϑ'] <;>
      push_cast <;>
    linarith

/-! ## The sectors at a vertex -/

/-- the rays of the vertex `v` that are used: all rays that land there -/
def AllAt (R : ArmLoop.Rays C p) (th : ℤ → ℤ → ℝ) : Prop :=
  ∀ v θ, R.ψ (ex θ) = R.β v 1 → ∃ r, θ = th v r

/-- consecutive rays at a vertex have consecutive indices -/
lemma cons_index (S : At K R Φ th) (hall : AllAt R th) {v : ℤ} {a b : ℝ}
    (h : R.Cons v a b) : ∃ q, a = th v q ∧ b = th v (q + 1) :=
  by
  obtain ⟨q, rfl⟩ := hall v a h.land_a
  obtain ⟨q', rfl⟩ := hall v b h.land_b
  have hm := (S.rays v).mono
  have h1 : q < q' := hm.lt_iff_lt.1 h.lt
  refine ⟨q, rfl, ?_⟩
  rcases eq_or_lt_of_le (Int.add_one_le_iff.2 h1) with h2 | h2
  · rw [h2]
  · exact absurd (S.land_th v (q + 1)) (h.no _ ⟨hm (by omega), hm h2⟩)

/--
the path through `D_j` and along the ray of angle `ϑ` is in the complement of the two rays
-/
lemma range_pth_sub (S : At K R Φ th) {j v : ℤ} {ϑ a b : ℝ} (h : R.ψ (ex ϑ) = R.β j (-1))
    (hc : R.Cons v a b) : range (pth R j ϑ) ⊆ (R.Ray a ∪ R.Ray b)ᶜ :=
  by
  rintro _ ⟨s, rfl⟩ (⟨t, ht, he⟩ | ⟨t, ht, he⟩)
  · exact pth_ne S h hc.land_a ht s he.symm
  · exact pth_ne S h hc.land_b ht s he.symm

lemma w_mem_pth (R : ArmLoop.Rays C p) (j : ℤ) (ϑ : ℝ) : R.w j ∈ range (pth R j ϑ) :=
  by
  have h1 : (0 : ℝ) ∈ xr '' Icc 0 1 :=
    intermediate_value_Icc' zero_le_one xr_cont.continuousOn
      ⟨by rw [xr_one]; norm_num, by rw [xr_neg le_rfl]; exact (E_mem 0).1.le⟩
  obtain ⟨s, hs, h2⟩ := h1
  exact ⟨s, by rw [pth, ite_eq_left hs.2, h2, ofReal_zero, R.β_zero]⟩

lemma ray_mem_pth (R : ArmLoop.Rays C p) (j : ℤ) (ϑ : ℝ) :
    R.ψ (exp ((1 : ℝ) + 2 * π * ϑ * I)) ∈ range (pth R j ϑ) :=
  ⟨2, by rw [pth, ite_eq_right (by norm_num)]; norm_num⟩

/-- the points of height `1` between the two rays are in the sector -/
lemma arc_sub {v : ℤ} {a b ϑ : ℝ} (hc : R.Cons v a b) (hϑ : ϑ ∈ Ioo a b) :
    R.ψ (exp ((1 : ℝ) + 2 * π * ϑ * I)) ∈ R.Sec a b :=
  by
  have hn : ∀ t : ℝ, 1 < ‖exp ((1 : ℝ) + 2 * π * t * I : ℂ)‖ := fun t => by
    rw [ArmLoop.Rays.exp_ray_norm]; exact Real.one_lt_exp_iff.2 one_pos
  have hcont :
    ContinuousOn (fun t : ℝ => R.ψ (exp ((1 : ℝ) + 2 * π * t * I))) (Ioo a b) :=
    R.ψ_cont.comp (by fun_prop) fun t _ => (hn t).le
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith [hc.lt], by linarith [hc.lt]⟩
  have hoff :
    ∀ t ∈ Ioo a b,
      ∀ θ : ℝ,
        (∀ n : ℤ, t ≠ θ + n) →
          ∀ s : ℝ,
            0 ≤ s →
              R.ψ (exp ((1 : ℝ) + 2 * π * t * I)) ≠ R.ψ (exp (s + 2 * π * θ * I)) :=
    by
    intro t ht θ hθ s hs he
    rcases hs.eq_or_lt with h0 | h0
    · rw [← h0, ArmLoop.Rays.exp_ray_zero] at he;
      exact (R.ψ_out _ (hn t)).1 _ (norm_ex θ) he
    · have h1 : 1 < ‖exp (s + 2 * π * θ * I : ℂ)‖ := by
        rw [ArmLoop.Rays.exp_ray_norm]; exact Real.one_lt_exp_iff.2 h0
      have h2 := R.ψ_inj (hn t) h1 he
      have h3 := congrArg norm h2
      rw [ArmLoop.Rays.exp_ray_norm, ArmLoop.Rays.exp_ray_norm] at h3
      rw [exp_ray, exp_ray, h3] at h2
      obtain ⟨n, hn⟩ :=
        ex_eq.1 (mul_left_cancel₀ (by exact_mod_cast (Real.exp_pos _).ne') h2)
      exact hθ n hn
  refine
    (isPreconnected_Ioo.image _ hcont).subset_connectedComponentIn ⟨_, hmid, rfl⟩ ?_
      ⟨ϑ, hϑ, rfl⟩
  rintro _ ⟨t, ht, rfl⟩ (⟨s, hs, he⟩ | ⟨s, hs, he⟩)
  · refine hoff t ht a (fun n hn => ?_) s hs he
    have h1 := ht.1; have h2 := ht.2; have h3 := hc.lt'
    rw [hn] at h1 h2
    have h4 : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
    have h5 : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
    omega
  · refine hoff t ht b (fun n hn => ?_) s hs he
    have h1 := ht.1; have h2 := ht.2; have h3 := hc.lt'
    rw [hn] at h1 h2
    have h4 : n < 0 := by exact_mod_cast (show (n : ℝ) < 0 by linarith)
    have h5 : -1 < n := by exact_mod_cast (show (-1 : ℝ) < n by linarith)
    omega

/--
**[Jas26b, Lemma 5.2(a), (b)]**: each sector at a vertex contains exactly one of the arms there.
-/
theorem arm_sec (S : At K R Φ th) (hall : AllAt R th)
    (sec_ray :
      ∀ v a b,
        R.Cons v a b →
          ∀ θ s : ℝ,
            0 ≤ s →
              R.ψ (exp (s + 2 * π * θ * I)) ∈ R.Sec a b → ∃ θ' ∈ Ioo a b, ex θ' = ex θ)
    {v : ℤ} {a b : ℝ} (hc : R.Cons v a b) :
    (∃ i, R.β i 1 = R.β v 1 ∧ R.w i ∈ R.Sec a b) ∧
      ∀ i j,
        R.β i 1 = R.β v 1 →
          R.β j 1 = R.β v 1 → R.w i ∈ R.Sec a b → R.w j ∈ R.Sec a b → R.w i = R.w j :=
  by
  obtain ⟨r₀, H⟩ := exists_between S v
  obtain ⟨q, rfl, rfl⟩ := cons_index S hall hc
  have hm := (S.rays v).mono
  have hsub :
    ∀ {j : ℤ} {ϑ : ℝ},
      R.ψ (ex ϑ) = R.β j (-1) →
        ∀ {x y : ℂ},
          x ∈ range (pth R j ϑ) →
            y ∈ range (pth R j ϑ) →
              x ∈ R.Sec (th v q) (th v (q + 1)) → y ∈ R.Sec (th v q) (th v (q + 1)) :=
    fun {j ϑ} h {x y} hx hy hxS =>
    by
    have h1 :=
      (isPreconnected_range (pth_cont h)).subset_connectedComponentIn hx
        (range_pth_sub S h hc)
    rw [ArmLoop.Rays.Sec, connectedComponentIn_eq hxS]; exact h1 hy
  constructor
  · obtain ⟨ϑ, h1, h2⟩ := H (q - r₀)
    rw [show r₀ + (q - r₀) = q by ring] at h1
    refine ⟨_, ?_, hsub h2 (ray_mem_pth R _ ϑ) (w_mem_pth R _ ϑ) (arc_sub hc h1)⟩
    rw [S.v, S.v]; exact Config.per K.v_per ⟨(q - r₀) * K.ν', by ring⟩
  · -- the index of an arm in the sector
    have key :
      ∀ i,
        R.β i 1 = R.β v 1 →
          R.w i ∈ R.Sec (th v q) (th v (q + 1)) →
            ∃ r n : ℤ, r₀ + r + K.k * n = q ∧ R.w i = K.w (v + r * K.ν' * K.nm) :=
      by
      intro i hi hw
      rw [S.v, S.v] at hi
      obtain ⟨m, hm'⟩ := K.v_inj _ _ hi
      obtain ⟨x, hx⟩ := K.inv
      have e : R.w i = R.w (v + (m * K.ν) * K.ν' * K.nm) := by
        rw [S.w]; exact
          Config.per K.w_per
            ⟨-(m * x), by push_cast; linear_combination hm' - m * K.nm * hx⟩
      obtain ⟨ϑ, h1, h2⟩ := H (m * K.ν)
      rw [e] at hw
      obtain ⟨θ', h3, h4⟩ :=
        sec_ray v _ _ hc ϑ 1 zero_le_one (hsub h2 (w_mem_pth R _ ϑ) (ray_mem_pth R _ ϑ) hw)
      obtain ⟨n, hn⟩ := ex_eq.1 h4
      refine ⟨m * K.ν, n, ?_, by rw [e, S.w]⟩
      have g1 : th v (r₀ + m * K.ν + K.k * n) < th v (q + 1) := by
        rw [th_add S]
        linarith [h1.1, h3.2]
      have g2 : th v q < th v (r₀ + m * K.ν + 1 + K.k * n) := by
        rw [th_add S]
        linarith [h1.2, h3.1]
      have g3 := hm.lt_iff_lt.1 g1; have g4 := hm.lt_iff_lt.1 g2
      omega
    intro i j hi hj h1 h2
    obtain ⟨r, n, e1, e2⟩ := key i hi h1
    obtain ⟨r', n', e3, e4⟩ := key j hj h2
    rw [e2, e4]
    exact
      Config.per K.w_per
        ⟨(n' - n) * K.ν', by push_cast; linear_combination (K.ν' * K.nm : ℤ) * (e1 - e3)⟩

/-- at least two rays land at a vertex -/
lemma two (S : At K R Φ th) (hall : AllAt R th) (v : ℤ) (θ : ℝ) (h : R.ψ (ex θ) = R.β v 1) :
    ∃ θ' ∈ Ioo θ (θ + 1), R.ψ (ex θ') = R.β v 1 :=
  by
  obtain ⟨r, rfl⟩ := hall v θ h
  have hm := (S.rays v).mono
  have := K.two_le
  exact
    ⟨th v (r + 1), ⟨hm (by omega), by rw [← (S.rays v).per]; exact hm (by omega)⟩,
      S.land_th v _⟩

/-- **[Jas26b, Lemma 5.2(b)]**: the return map fixes the rays at the vertices -/
lemma fix (S : At K R Φ th) (hall : AllAt R th) (v : ℤ) (θ : ℝ) (h : R.ψ (ex θ) = R.β v 1) :
    ∃ m : ℤ, (2 ^ R.n - 1) * θ = m :=
  by
  obtain ⟨r, rfl⟩ := hall v θ h
  have h1 : ∀ j : ℕ, ∃ m : ℤ, 2 ^ (j * K.nm) * th v r = th v (r + j * K.ν) + m := fun j =>
    by
    induction j with
    | zero => exact ⟨0, by simp⟩
    | succ j ih =>
      obtain ⟨m, hm⟩ := ih
      obtain ⟨m', hm'⟩ := (S.rays v).rot (r + j * K.ν)
      refine ⟨m' + 2 ^ K.nm * m, ?_⟩
      rw [show (j + 1) * K.nm = K.nm + j * K.nm by ring, pow_add, mul_assoc, hm, mul_add,
        hm', show r + ((j + 1 : ℕ) : ℤ) * K.ν = r + j * K.ν + K.ν by push_cast; ring]
      push_cast; ring
  obtain ⟨m, hm⟩ := h1 K.k
  rw [th_add S] at hm
  exact ⟨K.ν + m, by rw [S.n]; push_cast; linear_combination hm⟩

/--
the three fields of `Rays.Portrait` that are plane topology for the external rays and the Jordan
curve `∂D₁`; see the labels there (PROVED where used (`ArmWire.topo`))
-/
structure Topo (G : ArmLoop.Rays C p) : Prop where
  sec_ray :
    ∀ v a b,
      G.Cons v a b →
        ∀ θ s : ℝ,
          0 ≤ s → G.ψ (exp (s + 2 * π * θ * I)) ∈ G.Sec a b → ∃ θ' ∈ Ioo a b, ex θ' = ex θ
  sec_log :
    ∀ v a b,
      G.Cons v a b →
        ∀ q ∉ G.Sec a b ∪ (G.Ray a ∪ G.Ray b),
          ∃ L : ℂ → ℂ,
            ContinuousOn L (G.Sec a b ∪ (G.Ray a ∪ G.Ray b)) ∧
              ∀ z ∈ G.Sec a b ∪ (G.Ray a ∪ G.Ray b), exp (L z) = z - q
  order :
    ∀ a b,
      G.Cons 1 a b →
        G.w 1 ∈ G.Sec a b →
          ∀ φ φ' θ θ' : ℝ,
            0 < φ →
              φ < φ' →
                φ' < 1 →
                  θ ∈ Ioo a b →
                    θ' ∈ Ioo a b →
                      G.ψ (ex θ) = G.β 1 (ex φ) → G.ψ (ex θ') = G.β 1 (ex φ') → θ < θ'

/-- **the portrait of Section 11 from Section 5** -/
theorem portrait (S : At K R Φ th) (hall : AllAt R th) (T : Topo R) : R.Portrait where
  sec_ray := T.sec_ray
  sec_log := T.sec_log
  order := T.order
  vertex_only := S.vertex_only
  two := two S hall
  arm_sec := fun _ _ _ hc => arm_sec S hall T.sec_ray hc
  β_f := S.β_f
  fix := fix S hall

end MLC.ArmWire

namespace MLC.ArmWire
open MLC.FinOrb MLC.ArcOrder MLC.ArmLoop MLC.Cusp MLC.SatAll MLC.SatConf MLC.Vertex MLC.AMap
  MLC.SatFam

/-! ## The hypotheses -/

/--
**All rays at the vertex.** PROVED (`HypJ.allRays`; [Mil00b, Lemma 2.7]; Douady-Hubbard, see
[Mil06, Theorem 18.11, Lemma 18.12]). Let `v` have exact period `nm` under `f_c`, and let `k ≥ 2`
external rays, which the
return map permutes with rotation number `ν / k`, `ν` prime to `k`, land at `v`. Then no other ray
lands at `v`: the rays at `v` have the same period, and if there are more than two of them they
form one cycle.
-/
def AllRays : Prop :=
  ∀ (c : ℂ) (k nm : ℕ) (ν ν' : ℤ) (v : ℂ) (Φ : ℂ → ℂ) (th : ℤ → ℝ),
    2 ≤ k →
      0 < nm →
        (k : ℤ) ∣ ν * ν' - 1 →
          Boettcher c Φ →
            (MLC.f c)^[nm] v = v →
              (∀ m, 0 < m → m < nm → (MLC.f c)^[m] v ≠ v) →
                VertexRays k nm ν v Φ th →
                  ∀ θ, Tendsto (Crossing.rayG Φ θ) (𝓝[>] 0) (𝓝 v) → ∃ r, θ = th r

/--
**[Jas26b, Proposition 10.7]**, NEW, PROVED where used (`ArmTen.prop107_of`), in terms of the
length of Section 9 (`Short.Dyn.len`): for the component with chart `ψ` and period `n` in a chain
with denominators at most `p`, every pair has length at most
`D₁ L` at every depth `d ≥ n L²`, `L = log (10 p)`. The constants `D₁`, `p₀` depend only on the
constants `κ`, `C₁` of the chain.
-/
def Prop107 (κ C₁ : ℝ) : Prop :=
  ∃ (D₁ : ℝ) (p₀ : ℕ),
    ∀ p : ℕ,
      p₀ ≤ p →
        ∀ (ψ : ℂ → ℂ) (n : ℕ),
          1 < n →
            Delay.Chain κ C₁ p ψ n →
              ∀ {C' : ℝ} (D : Center.Data C') (Z : Short.Dyn D) (Φ : ℂ → ℂ),
                Boettcher (ψ 0) Φ →
                  Z.c = ψ 0 →
                    Z.ray = eray Φ →
                      D.k * D.nm = n →
                        ∀ i φ ϑ u,
                          Z.IsPair i φ ϑ →
                            Z.IsEnd i φ ϑ u →
                              ∀ d : ℝ,
                                n * Delay.LL p ^ 2 ≤ d →
                                  Z.len i φ u d ≤ ENNReal.ofReal (D₁ * Delay.LL p)

/--
the components obtained from the main cardioid by successive satellite components with
denominators at most `p`
-/
inductive SatChain (κ εF : ℝ) (p : ℕ) : (ℂ → ℂ) → ℕ → Prop
  | card : SatChain κ εF p Chart.cardioid 1
  |
  sat (S : SatComp κ εF) :
    SatChain κ εF p S.ψp S.nm → S.k ≤ p → SatChain κ εF p S.ψ (S.k * S.nm)

/-! ## The construction -/

/-- the boundary point `1` of `D_i` is the vertex -/
lemma vertex_eq {C C₀ : ℝ} {K : Config C₀} {G : ArmLoop.Dyn C}
    (β : ∀ i, EqOn (G.β i) (K.B i) (ball 0 1)) (i : ℤ) : G.β i 1 = K.v i :=
  by
  have h1 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[<] 1) (𝓝[closedBall 0 1] 1) :=
    by
    refine
      tendsto_nhdsWithin_iff.2
        ⟨by
          have :=
            (continuous_ofReal.tendsto (1 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Iio 1));
          simpa using this, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    rw [mem_closedBall_zero_iff, norm_real, Real.norm_eq_abs, abs_of_pos ht.1];
    exact ht.2.le
  refine
    tendsto_nhds_unique (((G.β_cont i 1 (by simp)).tendsto.comp h1).congr' ?_) (K.B_lim i)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  exact
    β i
      (by rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_of_pos ht.1]; exact ht.2)

lemma At.of_config {C C₀ p : ℝ} {K : Config C₀} {R : ArmLoop.Rays C p} {Φ : ℂ → ℂ}
    {th : ℤ → ℤ → ℝ} (c : R.c = K.c) (w : R.w = K.w) (k : R.D.k = K.k) (nm : R.D.nm = K.nm)
    (β : ∀ i, EqOn (R.β i) (K.B i) (ball 0 1)) (ext : EqOn R.ψ Φ {z | 1 < ‖z‖})
    (boett : Boettcher K.c Φ) (rays : ∀ i, VertexRays K.k K.nm K.ν (K.v i) Φ (th i)) :
    At K R Φ th :=
  ⟨c, w, k, nm, β, vertex_eq β, ext, boett, rays⟩

lemma iter_v {C : ℝ} (K : Config C) (i : ℤ) (m : ℕ) : (MLC.f K.c)^[m] (K.v i) = K.v (i + m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', ih, K.v_step]; congr 1; push_cast; ring

lemma At.allAt {C C₀ p : ℝ} {K : Config C₀} {R : ArmLoop.Rays C p} {Φ : ℂ → ℂ}
    {th : ℤ → ℤ → ℝ} (S : At K R Φ th) (hA : AllRays) : AllAt R th := fun v θ h =>
  hA K.c K.k K.nm K.ν K.ν' (K.v v) Φ (th v) K.two_le K.nm_pos K.inv S.boett
    (by rw [iter_v, K.v_per])
    (fun m h1 h2 h3 => by
      rw [iter_v] at h3
      have h4 := Int.le_of_dvd (by omega) (K.v_inj _ _ h3)
      omega)
    (S.rays v) θ (S.lands.2 (by rw [h, S.v]))

/--
**Sections 5 to 9 give the setting of Section 11.** The configuration `K` at the center of a
component in a chain gives `R : ArmLoop.Rays C' p`, with `C'` chosen before `p`, the chain and
`K`. The function `plen` of
`R` is the length of Definition 9.1 in the setting `Z` of Section 9 for the same center, and
`R.Input` holds.
-/
theorem exists_setting (hS : Near.Schottky) (hU : CuspUniformization)
    (hU' : _root_.MLC.Cusp.Uniformization) (hGB : GaussBonnet) (hBl : Delay.BlaschkeModel)
    (hB : Delay.CenterBasins) (hΩ : Delay.OmegaRiemann) (hBm : Delay.BoettcherMotion)
    (hJE : JuliaExt) {κ C₁ : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hC₁ : 0 < C₁)
    (h107 : Prop107 κ C₁) {C : ℝ} (hC : 1 ≤ C) :
    ∃ (C₂ C' : ℝ) (p₀ : ℕ),
      1 ≤ C' ∧
        ∀ p : ℕ,
          p₀ ≤ p →
            ∀ (ψ : ℂ → ℂ) (K : Config C) (Φ : ℂ → ℂ),
              K.ClosedBasins →
                Boettcher K.c Φ →
                  Delay.Chain κ C₁ p ψ (K.k * K.nm) →
                    K.c = ψ 0 →
                      K.k ≤ p →
                        ∃ (D : Center.Data C₂) (Z : Short.Dyn D) (R : ArmLoop.Rays C' p),
                          (R.c = K.c ∧
                              R.w = K.w ∧
                                R.D.k = K.k ∧
                                  R.D.nm = K.nm ∧
                                    (∀ i, EqOn (R.β i) (K.B i) (ball 0 1)) ∧
                                      EqOn R.ψ Φ {z | 1 < ‖z‖}) ∧
                            (Link R.toDyn Z ∧ Z.ray = eray Φ ∧ R.plen = plenOf Z) ∧
                              R.Input :=
  by
  obtain ⟨C₂, C₈, B₁, C₉, B₀, C₁₁, C₁₄, hCC, -, -, ⟨-, hC₁₁, -⟩, h9⟩ :=
    Sect.section_9_center hS hU hU' hGB hBl hB hΩ hBm hκ hC₁ hC
  obtain ⟨A, -, h93⟩ := Sect.lemma_9_3a' (hC.trans hCC)
  obtain ⟨D₁, p₀, h107⟩ := h107
  set C₀ := max C (max (max B₀ C₁₁) (max A (max D₁ 0))) with hC₀
  have hC0 : C ≤ C₀ := le_max_left _ _
  have k1 : B₀ ≤ C₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have k2 : C₁₁ ≤ C₀ :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have k3 : A ≤ C₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have k4 : max D₁ 0 ≤ C₀ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  obtain ⟨C', hC', hG⟩ := Config.exists_armDyn hU hU' hGB (hC.trans hC0)
  refine
    ⟨C₂, C', max p₀ 2, (hC.trans hC0).trans hC', fun p hp ψ K Φ hcl hΦ hch hKc hkp => ?_⟩
  have hp2 : 2 ≤ p := (le_max_right _ _).trans hp
  obtain ⟨D, Z, a1, a2, -, -, a5, a6, a7, a8, a9, -, h9'⟩ := h9 K Φ hΦ
  obtain ⟨-, -, h95⟩ := h9' p ψ _ hp2 hch hKc hkp
  obtain ⟨G, b1, b2, -, -, b5, b6, b7, -⟩ := hG (K.mono hC hC0) hcl
  have b1' : G.D.k = K.k := b1
  have b5' : G.c = K.c := b5
  have b7' : ∀ i, EqOn (G.β i) (K.B i) (ball 0 1) := b7
  obtain ⟨ψ', e1, e2⟩ :=
    exists_rays (G := G) hJE
      (fun i b hb => by rw [b5', b7' i (mem_ball_zero_iff.2 hb)]; exact K.Gr_B i hb) (Φ :=
      Φ) (by rw [b5']; exact hΦ) (p := p) (by rw [b1']; exact_mod_cast hkp)
  obtain ⟨R, r1, r2, r3⟩ := e2 (plenOf Z)
  have he : EqOn R.ψ Φ {z | 1 < ‖z‖} := by rw [r2]; exact e1
  have c1 : R.c = K.c := by rw [r1]; exact b5
  have c2 : R.w = K.w := by rw [r1]; exact b6
  have c3 : R.D.k = K.k := by rw [r1]; exact b1
  have c4 : R.D.nm = K.nm := by rw [r1]; exact b2
  have c5 : ∀ i, EqOn (R.β i) (K.B i) (ball 0 1) := by rw [r1]; exact b7
  have hv := vertex_eq c5
  have L : Link R.toDyn Z :=
    ⟨by rw [c1, a5], by rw [c2, a6], by rw [c3, a1], by rw [c4, a2], fun i => by
      rw [a7]
      exact c5 i, fun i => by rw [hv, a9]⟩
  refine ⟨D, Z, R, ⟨c1, c2, c3, c4, c5, he⟩, ⟨L, a8, r3⟩, ?_⟩
  have hΦZ : Boettcher Z.c Φ := by rw [a5]; exact hΦ
  refine
    input L hΦZ he a8 r3 (by exact_mod_cast (by omega : 1 ≤ p)) (D₁ := max D₁ 0)
      (le_max_right _ _) (k4.trans hC') (k1.trans hC') (k2.trans hC') (k3.trans hC') ?_ h95
      (h93 D Z)
  intro i φ ϑ u hP hE d hd
  have hn : D.k * D.nm = K.k * K.nm := by rw [a1, a2]
  have h1 :=
    h107 p ((le_max_left _ _).trans hp) ψ (K.k * K.nm) K.two_le_n hch D Z Φ
      (by rw [← hKc]; exact hΦ) (a5.trans hKc) a8 hn i φ ϑ u hP hE d
      (by rw [hn] at hd; exact hd)
  refine
    h1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_))
  exact
    Real.log_nonneg
      (by
        have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
        linarith)

end MLC.ArmWire

namespace MLC.ArmWire
open MLC.FinOrb MLC.ArcOrder MLC.ArmLoop MLC.Cusp MLC.SatAll MLC.SatConf MLC.Vertex MLC.AMap
  MLC.SatFam MLC.SatRoot

/-! ## The components in chains -/

/-- a chain of satellite components is a chain in the sense of Section 8 -/
theorem exists_chain (hS : Near.Schottky) (hB : BasinFact) (hP : ParabolicFact) {κ εF : ℝ}
    (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hεF : 0 < εF) (hFκ : εF ≤ κ) :
    ∃ C₁ : ℝ,
      1 ≤ C₁ ∧
        ∀ (p : ℕ) (ψ : ℂ → ℂ) (n : ℕ), SatChain κ εF p ψ n → Delay.Chain κ C₁ p ψ n :=
  by
  obtain ⟨C₁, hC₁, H⟩ := exists_delaySat hS hB hP hκ hεF hFκ
  refine ⟨C₁, hC₁, fun p ψ n h => ?_⟩
  induction h with
  | card => exact .cardioid
  | sat S _ hk ih => exact .sat ih (H _ _ _ _ _ _ S.core S.par S.comp S.wake) hk

/--
the components of the satellite words with letters of period at most `p` are in chains with
denominators at most `p`
-/
theorem satChain_word {T : TuningData} {rot : T.P → ℝ} {κ εF : ℝ} {ψ : List T.P → ℂ → ℂ}
    (h0 : ψ [] = Chart.cardioid)
    (H :
      ∀ w i,
        (∀ j ∈ w, T.satellite j) →
          T.satellite i → ∃ X : SatComp κ εF, IsSatComp T rot ψ w i X)
    {p : ℕ} (w : List T.P) (hw : ∀ j ∈ w, T.satellite j) (hp : ∀ j ∈ w, T.period j ≤ p) :
    SatChain κ εF p (ψ w) (T.wordPeriod w) := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [h0]; have : T.wordPeriod [] = 1 := by simp [TuningData.wordPeriod]
    rw [this]; exact .card
  | append_singleton w i
    ih =>
    have h1 : ∀ j ∈ w, j ∈ w ++ [i] := fun j hj => List.mem_append_left _ hj
    have h2 : i ∈ w ++ [i] := by simp
    obtain ⟨X, hX⟩ := H w i (fun j hj => hw j (h1 j hj)) (hw i h2)
    have h3 := ih (fun j hj => hw j (h1 j hj)) fun j hj => hp j (h1 j hj)
    rw [← hX.ψp, ← hX.nm] at h3
    have h4 := SatChain.sat X h3 (by rw [hX.k]; exact hp i h2)
    rwa [hX.ψ, hX.k, hX.nm, mul_comm, ← Prim.wordPeriod_snoc] at h4

/-! ## Proposition 11.6 -/

/-- the sector at the vertex of `D₁` that contains `w₁` -/
lemma exists_sector {C C₀ p : ℝ} {K : Config C₀} {R : ArmLoop.Rays C p} {Φ : ℂ → ℂ}
    {th : ℤ → ℤ → ℝ} (S : At K R Φ th) (hall : AllAt R th) :
    ∃ q : ℤ, R.Cons 1 (th 1 q) (th 1 (q + 1)) ∧ R.w 1 ∈ R.Sec (th 1 q) (th 1 (q + 1)) :=
  by
  obtain ⟨r₀, H⟩ := exists_between S 1
  obtain ⟨ϑ, h1, h2⟩ := H 0
  rw [add_zero] at h1
  rw [zero_mul, zero_mul, add_zero] at h2
  have hm := (S.rays 1).mono
  have hk := K.two_le
  have hc : R.Cons 1 (th 1 r₀) (th 1 (r₀ + 1)) :=
    by
    refine
      ⟨hm (by omega), by rw [← (S.rays 1).per]; exact hm (by omega), S.land_th _ _,
        S.land_th _ _, fun θ hθ h => ?_⟩
    obtain ⟨r, rfl⟩ := hall 1 θ h
    have g1 := hm.lt_iff_lt.1 hθ.1; have g2 := hm.lt_iff_lt.1 hθ.2
    omega
  refine ⟨r₀, hc, ?_⟩
  have h3 :=
    (isPreconnected_range (pth_cont h2)).subset_connectedComponentIn (ray_mem_pth R 1 ϑ)
      (range_pth_sub S h2 hc)
  rw [ArmLoop.Rays.Sec, connectedComponentIn_eq (arc_sub hc h1)]; exact h3 (w_mem_pth R 1 ϑ)

/--
**The setting of Section 11 at the center of the satellite component `S`.** `K` is the
configuration at the center, `Z` the setting of Section 9 and `R` that of Section 11, with the
same critical cycle, basins and
vertices, the external rays of the Böttcher map `S.P`, and the length `plen` of Definition 9.1.
-/
structure Center113 {κ εF C₀ C₂ C : ℝ} {p : ℕ} (S : SatComp κ εF) (K : Config C₀)
    (th : ℤ → ℤ → ℝ) {D : Center.Data C₂} (Z : Short.Dyn D) (R : ArmLoop.Rays C p) :
    Prop where
  c : K.c = S.ψ 0
  k : K.k = S.k
  nm : K.nm = S.nm
  v : ∃ s : ℕ, ∀ i, K.v i = lab (S.ψ 0) S.nm (S.V 0) (i + s)
  at_ : At K R S.P th
  all : AllAt R th
  link : Link R.toDyn Z
  ray : Z.ray = eray S.P
  plen : R.plen = plenOf Z
  input : R.Input

/--
the setting of Section 11 exists at the center of every satellite component in a chain, with
constants chosen before the component
-/
theorem exists_center113 (hS : Near.Schottky) (hB : BasinFact) (hP : ParabolicFact)
    (hJ : AMap.JordanFact) (hU : CuspUniformization) (hU' : _root_.MLC.Cusp.Uniformization)
    (hGB : GaussBonnet) (hBl : Delay.BlaschkeModel) (hCB : Delay.CenterBasins)
    (hΩ : Delay.OmegaRiemann) (hBm : Delay.BoettcherMotion) (hJE : JuliaExt)
    (hAll : AllRays) {κ εF : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hεF : 0 < εF) (hFκ : εF ≤ κ)
    {C₁ : ℝ} (hC₁ : 0 < C₁) (h107 : Prop107 κ C₁) :
    ∃ (C₀ C₂ C : ℝ) (p₀ : ℕ),
      1 ≤ C ∧
        ∀ p : ℕ,
          p₀ ≤ p →
            ∀ S : SatComp κ εF,
              Delay.Chain κ C₁ p S.ψ (S.k * S.nm) →
                S.k ≤ p →
                  ∃ (K : Config C₀) (th : ℤ → ℤ → ℝ) (D : Center.Data C₂) (Z : Short.Dyn D)
                    (R : ArmLoop.Rays C p), Center113 S K th Z R :=
  by
  obtain ⟨C₀, hC₀, H⟩ := exists_config hS hB hP hJ hU hκ hεF hFκ
  obtain ⟨C₂, C, p₀, hC, H'⟩ :=
    exists_setting hS hU hU' hGB hBl hCB hΩ hBm hJE hκ hC₁ h107 hC₀
  refine ⟨C₀, C₂, C, p₀, hC, fun p hp S hch hkp => ?_⟩
  obtain ⟨ν, ν', h1, -, h3⟩ := exists_ν S.core.two_le S.core.prim
  have hR := S.rays ν h1
  obtain ⟨K, s, a1, a2, a3, a4, -, -, -, a8, a9⟩ :=
    H S.ψp S.ψ S.nm S.k S.ξ S.V S.core ν ν' S.P h3 hR
  have hΦ : Boettcher K.c S.P := by rw [a1]; exact hR.1
  choose th hth using fun i => hR.2 (i + s)
  obtain ⟨D, Z, R, ⟨b1, b2, b3, b4, b5, b6⟩, ⟨b7, b8, b9⟩, b10⟩ :=
    H' p hp S.ψ K S.P a9 hΦ (by rw [a2, a3]; exact hch) a1 (by rw [a2]; exact hkp)
  have A : At K R S.P th :=
    At.of_config b1 b2 b3 b4 b5 b6 hΦ fun i => by rw [a2, a3, a4, a8]; exact hth i
  exact ⟨K, th, D, Z, R, a1, a2, a3, ⟨s, a8⟩, A, A.allAt hAll, b7, b8, b9, b10⟩

/-- the plane topology of Section 11, from the Jordan curve theorem -/
theorem topo (hJR : OuterB.JordanRiemann) (hJI : JordanIndex) {C p : ℝ}
    (G : ArmLoop.Rays C p) : Topo G
    where
  sec_ray _ _ _ hc _ _ hs h := (OuterB.Two.of_cons G hc).sec_ray hs h
  sec_log _ _ _ hc _ hq := (OuterB.Two.of_cons G hc).sec_log hJR hq
  order _ _ hc _ _ _ _ _ h0 h1 h2 hθ hθ' hl
    hl' := OuterB.order_of hJI G hc h0 h1 h2 hθ hθ' hl hl'

/--
the accepted theorems that Sections 5 to 11 use at the centers. ALL FIELDS ARE ACCEPTED; see the
label of each.
PROVED where used (`CenterRest.full`); the labels give the origin. -/
structure CenterFacts : Prop where
  schottky : Near.Schottky
  basin : BasinFact
  parabolic : ParabolicFact
  jordan : AMap.JordanFact
  cusp : CuspUniformization
  unif : _root_.MLC.Cusp.Uniformization
  gauss : GaussBonnet
  blaschke : Delay.BlaschkeModel
  centers : Delay.CenterBasins
  omega : Delay.OmegaRiemann
  motion : Delay.BoettcherMotion
  julia : JuliaExt
  rays : AllRays
  index : JordanIndex
  riemann : OuterB.JordanRiemann

/--
**[Jas26b, Proposition 11.6] at the center of every satellite component in a chain with
denominators at most `p`.** All constants are chosen before `p` and the component. `F` is
ACCEPTED. NEW: `h107`, Proposition 10.7 for the
length of Section 9. -/
theorem prop_11_6 (F : CenterFacts) {κ εF : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hεF : 0 < εF)
    (hFκ : εF ≤ κ) (h107 : ∀ C₁ : ℝ, 1 ≤ C₁ → Prop107 κ C₁) :
    ∃ (C₀ C₂ C C' : ℝ) (p₀ : ℕ),
      1 ≤ C ∧
        1 ≤ C' ∧
          ∀ p : ℕ,
            p₀ ≤ p →
              ∀ S : SatComp κ εF,
                SatChain κ εF p S.ψp S.nm →
                  S.k ≤ p →
                    ∃ (K : Config C₀) (th : ℤ → ℤ → ℝ) (D : Center.Data C₂) (Z :
                      Short.Dyn D) (R : ArmLoop.Rays C p),
                      Center113 S K th Z R ∧
                        R.Portrait ∧
                          ∃ a b : ℝ,
                            R.Cons 1 a b ∧
                              R.w 1 ∈ R.Sec a b ∧
                                ∃ J : ℝ → ℂ,
                                  PwSmooth J ∧
                                    J 0 = J 1 ∧
                                      InjOn J (Ico 0 1) ∧
                                        (∀ t ∈ Icc (0 : ℝ) 1,
                                            J t ∈
                                              (closure
                                                    (R.Pl a b ⌈4 * LoopLength.Lp p ^ 2⌉₊) ∪
                                                  ⋃ i : { i : ℤ // ¬(R.n : ℤ) ∣ i - 1 },
                                                    R.Δ i)ᶜ) ∧
                                          (∀
                                              z ∈
                                                closure
                                                  (R.Pl a b ⌈4 * LoopLength.Lp p ^ 2⌉₊),
                                              wind J z = 1 ∨ wind J z = -1) ∧
                                            (∀ i : { i : ℤ // ¬(R.n : ℤ) ∣ i - 1 },
                                                ∀ z ∈ R.Δ i, wind J z = 0) ∧
                                              len
                                                  (closure
                                                        (R.Pl a b
                                                          ⌈4 * LoopLength.Lp p ^ 2⌉₊) ∪
                                                      ⋃ i : { i : ℤ // ¬(R.n : ℤ) ∣ i - 1 },
                                                        R.Δ i)ᶜ
                                                  J ≤
                                                ENNReal.ofReal (LoopLength.Bp p ^ C') :=
  by
  obtain ⟨C₁, hC₁, hch⟩ := exists_chain F.schottky F.basin F.parabolic hκ hεF hFκ
  obtain ⟨C₀, C₂, C, p₀, hC, H⟩ :=
    exists_center113 F.schottky F.basin F.parabolic F.jordan F.cusp F.unif F.gauss
      F.blaschke F.centers F.omega F.motion F.julia F.rays hκ hεF hFκ (by linarith)
      (h107 C₁ hC₁)
  obtain ⟨C', ps, hC', -, H'⟩ :=
    ArmLoop.Rays.prop_11_6 F.unif F.index OuterB.outerBoundary hC
  refine ⟨C₀, C₂, C, C', max p₀ ⌈ps⌉₊, hC, hC', fun p hp S hSc hk => ?_⟩
  obtain ⟨K, th, D, Z, R, X⟩ :=
    H p ((le_max_left _ _).trans hp) S (hch p _ _ (.sat S hSc hk)) hk
  obtain ⟨q, hc, hw⟩ := exists_sector X.at_ X.all
  have hPo := portrait X.at_ X.all (topo F.riemann F.index R)
  obtain ⟨g, hg⟩ := OuterB.exists_isCap F.riemann hPo hc hw
  exact
    ⟨K, th, D, Z, R, X, hPo, _, _, hc, hw,
      H' p ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hp)) R X.input
        hPo _ _ hc hw g hg⟩

end MLC.ArmWire

namespace MLC.ArmWire
open MLC.FinOrb MLC.ArcOrder MLC.ArmLoop MLC.Cusp MLC.SatAll MLC.SatConf MLC.Vertex MLC.AMap
  MLC.SatFam MLC.SatRoot

/-! ## The Böttcher map is unique -/

lemma ext_preconn : IsPreconnected {w : ℂ | 1 < ‖w‖} := by
  have h1 : {w : ℂ | 1 < ‖w‖} = exp '' {z : ℂ | 0 < z.re} := by
    ext w; constructor
    · intro hw
      have h0 : w ≠ 0 := fun h => by rw [h, mem_ofPred_eq, norm_zero] at hw; linarith
      exact ⟨log w, by change 0 < (log w).re; rw [log_re]; exact Real.log_pos hw, exp_log h0⟩
    · rintro ⟨z, hz, rfl⟩; change 1 < ‖exp z‖; rw [norm_exp]; exact Real.one_lt_exp_iff.2 hz
  rw [h1]
  exact (convex_halfSpace_re_gt 0).isPreconnected.image _ continuous_exp.continuousOn

theorem boettcher_unique {c : ℂ} {Φ Φ' : ℂ → ℂ} (h : Boettcher c Φ) (h' : Boettcher c Φ') :
    EqOn Φ Φ' {w | 1 < ‖w‖} := by
  -- near `∞` the ratio is near `1` and the points are large
  have hr :
    ∀ᶠ w in Bornology.cobounded ℂ,
      1 < ‖w‖ ∧ ‖Φ w - Φ' w‖ ≤ 1 / 10 * ‖Φ' w‖ ∧ 10 * (‖c‖ + 1) ≤ ‖Φ' w‖ :=
    by
    have h1 := (Metric.tendsto_nhds.1 h.norm) (1 / 100) (by norm_num)
    have h2 := (Metric.tendsto_nhds.1 h'.norm) (1 / 100) (by norm_num)
    have h3 := tendsto_norm_cobounded_atTop (E := ℂ) |>.eventually_ge_atTop (20 * (‖c‖ + 1))
    filter_upwards [h1, h2, h3] with w a1 a2 a3
    have hc := norm_nonneg c
    have hw : 0 < ‖w‖ := by linarith
    have hw0 : w ≠ 0 := norm_pos_iff.1 hw
    have key : ∀ x : ℂ, dist (x / w) 1 < 1 / 100 → ‖x - w‖ ≤ 1 / 100 * ‖w‖ := fun x hx => by
      rw [dist_eq_norm, show x / w - 1 = (x - w) / w by field_simp, norm_div,
        div_lt_iff₀ hw] at hx;
      exact hx.le
    have b1 := key _ a1
    have b2 := key _ a2
    have b3 : ‖Φ w - Φ' w‖ ≤ 1 / 50 * ‖w‖ :=
      by
      have := norm_sub_le (Φ w - w) (Φ' w - w)
      rw [sub_sub_sub_cancel_right] at this; linarith
    have b4 : 99 / 100 * ‖w‖ ≤ ‖Φ' w‖ :=
      by
      have := norm_sub_norm_le w (Φ' w)
      rw [norm_sub_rev] at this; linarith
    exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨M, hM⟩ :
    ∃ M : ℝ,
      ∀ w : ℂ,
        M ≤ ‖w‖ → 1 < ‖w‖ ∧ ‖Φ w - Φ' w‖ ≤ 1 / 10 * ‖Φ' w‖ ∧ 10 * (‖c‖ + 1) ≤ ‖Φ' w‖ :=
    by
    rw [← comap_norm_atTop, eventually_comap] at hr
    obtain ⟨M, hM⟩ := eventually_atTop.1 hr
    exact ⟨M, fun w hw => hM _ hw w rfl⟩
  have heq : ∀ w : ℂ, max M 1 ≤ ‖w‖ → Φ w = Φ' w := fun w hw =>
    by
    have hit : ∀ n : ℕ, max M 1 ≤ ‖w ^ 2 ^ n‖ := fun n => by
      rw [norm_pow]
      exact hw.trans (le_self_pow₀ ((le_max_right _ _).trans hw) (by positivity))
    set δ : ℕ → ℝ := fun n => ‖Φ (w ^ 2 ^ n) - Φ' (w ^ 2 ^ n)‖ / ‖Φ' (w ^ 2 ^ n)‖ with hδ
    have hpos : ∀ n, 0 < ‖Φ' (w ^ 2 ^ n)‖ := fun n => by
      have := (hM _ ((le_max_left _ _).trans (hit n))).2.2; have := norm_nonneg c; linarith
    have hstep : ∀ n, 3 / 2 * δ n ≤ δ (n + 1) := fun n =>
      by
      obtain ⟨a1, a2, a3⟩ := hM _ ((le_max_left _ _).trans (hit n))
      have hp := hpos n; have hp' := hpos (n + 1)
      have e : ∀ {Ψ : ℂ → ℂ}, Boettcher c Ψ → Ψ (w ^ 2 ^ (n + 1)) = Ψ (w ^ 2 ^ n) ^ 2 + c :=
        fun hΨ => by rw [pow_succ 2 n, pow_mul]; exact (hΨ.step _ a1).symm
      simp only [hδ]
      rw [e h, e h', mul_div_assoc', div_le_div_iff₀ hp (by rw [← e h']; exact hp')]
      set x := Φ (w ^ 2 ^ n); set y := Φ' (w ^ 2 ^ n)
      have hc := norm_nonneg c
      have c1 : ‖y ^ 2 + c‖ ≤ 11 / 10 * ‖y‖ ^ 2 :=
        by
        refine (norm_add_le _ _).trans ?_
        rw [norm_pow]; nlinarith
      have c2 : 19 / 10 * ‖y‖ ≤ ‖x + y‖ :=
        by
        have h1 : ‖(2 : ℂ) * y‖ = 2 * ‖y‖ := by rw [norm_mul, Complex.norm_two]
        have h2 := norm_sub_norm_le (2 * y) (-(x - y))
        rw [norm_neg, sub_neg_eq_add, show 2 * y + (x - y) = x + y by ring, h1] at h2;
        linarith
      rw [show x ^ 2 + c - (y ^ 2 + c) = (x - y) * (x + y) by ring, norm_mul]
      have hd := norm_nonneg (x - y)
      calc
        3 / 2 * ‖x - y‖ * ‖y ^ 2 + c‖ ≤ 3 / 2 * ‖x - y‖ * (11 / 10 * ‖y‖ ^ 2) := by gcongr
        _ ≤ ‖x - y‖ * (19 / 10 * ‖y‖) * ‖y‖ := by nlinarith [mul_nonneg hd (sq_nonneg ‖y‖)]
        _ ≤ _ := by gcongr
    have hgrow : ∀ n, (3 / 2 : ℝ) ^ n * δ 0 ≤ δ n := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ]; linarith [hstep n]
    have hbd : ∀ n, δ n ≤ 1 / 10 := fun n => by
      rw [hδ]; simp only
      rw [div_le_iff₀ (hpos n)]; exact (hM _ ((le_max_left _ _).trans (hit n))).2.1
    have h0 : δ 0 ≤ 0 := by
      by_contra! hlt
      obtain ⟨n, hn⟩ :=
        (((tendsto_pow_atTop_atTop_of_one_lt
                    (by norm_num : (1 : ℝ) < 3 / 2)).atTop_mul_const
                hlt).eventually_gt_atTop
            (1 / 10)).exists
      linarith [hgrow n, hbd n]
    have h1 : ‖Φ (w ^ 2 ^ 0) - Φ' (w ^ 2 ^ 0)‖ ≤ 0 := by
      by_contra! hlt; exact absurd (div_pos hlt (hpos 0)) (not_lt.2 h0)
    have h2 := norm_le_zero_iff.1 h1
    simpa using sub_eq_zero.1 h2
  have hopen : IsOpen {w : ℂ | 1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have hx : (((max M 1 + 1 : ℝ)) : ℂ) ∈ {w : ℂ | max M 1 < ‖w‖} :=
    by
    have := le_max_right M 1
    rw [mem_ofPred_eq, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  refine
    (h.diff.analyticOnNhd hopen).eqOn_of_preconnected_of_eventuallyEq
      (h'.diff.analyticOnNhd hopen) ext_preconn (lt_of_le_of_lt (le_max_right M 1) hx) ?_
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with w hw using
    heq w (le_of_lt hw)

/-! ## Proposition 11.3(b) -/

/-- the critical cycle -/
lemma range_w {C : ℝ} (K : Config C) : range K.w = range fun m : ℕ => (MLC.f K.c)^[m] 0 := by
  have h1 : ∀ m : ℕ, (MLC.f K.c)^[m] 0 = K.w m := fun m => by
    induction m with
    | zero => simpa using K.w_zero.symm
    | succ m ih => rw [Function.iterate_succ_apply', ih, K.w_step]; push_cast; rfl
  ext z; constructor
  · rintro ⟨i, rfl⟩
    have hn : (0 : ℤ) < ((K.k * K.nm : ℕ) : ℤ) := by exact_mod_cast K.n_pos
    refine ⟨(i % ((K.k * K.nm : ℕ) : ℤ)).toNat, ?_⟩
    change (MLC.f K.c)^[_] 0 = _
    rw [h1, Int.toNat_of_nonneg (Int.emod_nonneg _ hn.ne')]
    exact Config.per K.w_per ⟨-(i / ((K.k * K.nm : ℕ) : ℤ)), by rw [Int.emod_def]; ring⟩
  · rintro ⟨m, rfl⟩; exact ⟨m, (h1 m).symm⟩

/--
**The external angles of the portrait rays at the center** of the component `S`, for the Böttcher
map `Φ`: the ray `θ j` lands at the point `j` of the cycle of vertices, and doubling takes `θ j`
to `θ (j + 1)`.
ACCEPTED ([Mil00b, Theorem 1.2, Lemma 2.7]) for the portrait of a satellite component. -/
structure Angles {κ εF : ℝ} (S : SatComp κ εF) (Φ : ℂ → ℂ) (θ : ℤ → ℝ) : Prop where
  boett : Boettcher (S.ψ 0) Φ
  dyn : ∀ j, ∃ m : ℤ, 2 * θ j = θ (j + 1) + m
  land :
    ∀ j,
      Tendsto (fun d : ℝ => Φ (exp ((((2 : ℝ) ^ (-d) : ℝ) : ℂ) + 2 * π * I * θ j))) atTop
        (𝓝 (lab (S.ψ 0) S.nm (S.V 0) j))

/-- a portrait ray is each given ray at the vertex `K.v 1`, for a suitable index -/
lemma exists_index {κ εF C₀ C₂ C : ℝ} {p : ℕ} {S : SatComp κ εF} {K : Config C₀}
    {th : ℤ → ℤ → ℝ} {D : Center.Data C₂} {Z : Short.Dyn D} {R : ArmLoop.Rays C p}
    (X : Center113 S K th Z R) {Φ : ℂ → ℂ} {θ : ℤ → ℝ} (A : Angles S Φ θ) (q : ℤ) :
    ∃ j z : ℤ, θ j = th 1 q + z ∧ K.v 1 = lab (S.ψ 0) S.nm (S.V 0) j :=
  by
  obtain ⟨s, hs⟩ := X.v
  have hΦ : EqOn Φ S.P {w | 1 < ‖w‖} :=
    boettcher_unique A.boett
      (by rw [← X.c]; exact X.at_.boett)
        -- the first ray
  have h0 : R.ψ (ex (θ (1 + s))) = R.β 1 1 :=
    by
    have h1 := ray_tendsto R X.at_.ext X.ray (θ (1 + s))
    have h2 := A.land (1 + s)
    rw [← hs] at h2
    rw [X.at_.v]
    refine tendsto_nhds_unique h1 (h2.congr fun d => ?_)
    rw [ray_eq R X.at_.ext X.ray,
      show (2 * π * I * θ (1 + s) : ℂ) = 2 * π * θ (1 + s) * I by ring]
    have h3 : 1 < ‖exp ((((2 : ℝ) ^ (-d) : ℝ) : ℂ) + 2 * π * θ (1 + s) * I)‖ := by
      rw [ArmLoop.Rays.exp_ray_norm]; exact Real.one_lt_exp_iff.2 (by positivity)
    rw [hΦ h3, X.at_.ext h3]
  obtain ⟨r, hr⟩ := X.all 1 _ h0
  have hdbl : ∀ (j : ℤ) (m : ℕ), ∃ z : ℤ, 2 ^ m * θ j = θ (j + m) + z := fun j m => by
    induction m with
    | zero => exact ⟨0, by simp⟩
    | succ m ih =>
      obtain ⟨z, hz⟩ := ih
      obtain ⟨z', hz'⟩ := A.dyn (j + m)
      refine ⟨z' + 2 * z, ?_⟩
      rw [pow_succ, mul_comm (2 ^ m : ℝ) 2, mul_assoc, hz, mul_add, hz']; push_cast;
      rw [← add_assoc j (m : ℤ) 1]; ring
  have hstep : ∀ l : ℕ, ∃ z : ℤ, θ (1 + s + l * K.nm) = th 1 (r + l * K.ν) + z := fun l =>
    by
    induction l with
    | zero => exact ⟨0, by simpa using hr⟩
    | succ l ih =>
      obtain ⟨z, hz⟩ := ih
      obtain ⟨m, hm⟩ := (X.at_.rays 1).rot (r + l * K.ν)
      obtain ⟨z', hz'⟩ := hdbl (1 + s + l * K.nm) K.nm
      refine ⟨m + 2 ^ K.nm * z - z', ?_⟩
      rw [hz, mul_add, hm] at hz'
      rw [show (1 + s + ((l + 1 : ℕ) : ℤ) * K.nm : ℤ) = 1 + s + l * K.nm + K.nm by
          push_cast; ring,
        show r + ((l + 1 : ℕ) : ℤ) * K.ν = r + l * K.ν + K.ν by push_cast; ring]
      push_cast; linarith
  have hk : (0 : ℤ) < K.k := by have := K.two_le; omega
  set l := (((q - r) * K.ν') % K.k).toNat with hl
  have hl' : (l : ℤ) = (q - r) * K.ν' - K.k * ((q - r) * K.ν' / K.k) := by
    rw [hl, Int.toNat_of_nonneg (Int.emod_nonneg _ hk.ne'), Int.emod_def]
  obtain ⟨z, hz⟩ := hstep l
  obtain ⟨x, hx⟩ := K.inv
  have e : r + l * K.ν = q + K.k * ((q - r) * x - (q - r) * K.ν' / K.k * K.ν) := by
    rw [hl']; linear_combination (q - r) * hx
  rw [e, th_add X.at_] at hz
  refine ⟨_, _, by rw [hz, add_assoc, ← Int.cast_add], ?_⟩
  rw [hs, ← X.nm]
  exact
    (Center.Data.per_congr (F := lab (S.ψ 0) K.nm (S.V 0)) (fun i => lab_per _ _ _ i)
        ⟨l, by ring⟩).symm

/--
**[Jas26b, Proposition 11.3(b)] at the center of every satellite component in a chain**, for one
of the two rays at the vertex of `D₁` that are adjacent to its arm. For every `a ≥ 1` there are
`A` and `N`, chosen before `p` and the
component, such that for `k ≥ N` the lift of a portrait ray `θ j`, from its landing point `0` on,
to the based disk `Q` at the vertex is in `D_a = {|u| < 1 - a / k}` from the depth `n A L²` on, `L
= log (10 p)`. (The paper has the
smaller depth `n (2 L² + C √L + C a)`.) NEW: `h107`. ACCEPTED: `F`. -/
theorem prop_11_3b (F : CenterFacts) {κ εF : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2))
    (hεF : 0 < εF) (hFκ : εF ≤ κ) {C₁ : ℝ} (hC₁ : 0 < C₁) (h107 : Prop107 κ C₁) {a : ℝ}
    (ha : 1 ≤ a) :
    ∃ (A : ℝ) (N : ℕ),
      0 ≤ A ∧
        ∀ (p : ℕ) (S : SatComp κ εF),
          Delay.Chain κ C₁ p S.ψ (S.k * S.nm) →
            S.k ≤ p →
              N ≤ S.k →
                ∀ (Φ : ℂ → ℂ) (θ : ℤ → ℝ),
                  Angles S Φ θ →
                    ∃ j : ℤ,
                      ∀ Q : ℂ → ℂ,
                        Univ (range fun m : ℕ => (MLC.f (S.ψ 0))^[m] 0)ᶜ Q →
                          Q 0 = lab (S.ψ 0) S.nm (S.V 0) j →
                            ∃ L : ℝ → ℂ,
                              ContinuousOn L univ ∧
                                Tendsto L atTop (𝓝 0) ∧
                                  (∀ d,
                                      ‖L d‖ < 1 ∧
                                        Q (L d) =
                                          Φ
                                            (exp
                                              ((((2 : ℝ) ^ (-d) : ℝ) : ℂ) +
                                                2 * π * I * θ j))) ∧
                                    ∀ d : ℝ,
                                      (S.k * S.nm : ℕ) * (A * LoopLength.Lp p ^ 2) ≤ d →
                                        ‖L d‖ < 1 - a / S.k :=
  by
  obtain ⟨C₀, C₂, C, p₀, hC, H⟩ :=
    exists_center113 F.schottky F.basin F.parabolic F.jordan F.cusp F.unif F.gauss
      F.blaschke F.centers F.omega F.motion F.julia F.rays hκ hεF hFκ hC₁ h107
  obtain ⟨C₁₇, ps, hC₁₇, hps, H'⟩ := ArmLoop.Rays.prop_11_3 F.unif hC
  refine
    ⟨2 + C₁₇ + C₁₇ * a, max (max p₀ ⌈ps⌉₊) (⌈2 * a⌉₊ + 1), by positivity,
      fun p S hch hk hN Φ θ hA => ?_⟩
  have hN1 : max p₀ ⌈ps⌉₊ ≤ p := ((le_max_left _ _).trans hN).trans hk
  have hpp : ps ≤ p :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN1)
  have hka : 2 * a < S.k :=
    (Nat.le_ceil _).trans_lt
      (by exact_mod_cast (Nat.lt_succ_self _).trans_le ((le_max_right _ _).trans hN))
  obtain ⟨K, th, D, Z, R, X⟩ := H p ((le_max_left _ _).trans hN1) S hch hk
  obtain ⟨q, hc, hw⟩ := exists_sector X.at_ X.all
  obtain ⟨j, z, hj, hvj⟩ := exists_index X hA q
  refine ⟨j, fun Q hQ hQ0 => ?_⟩
  have hΦ : EqOn Φ S.P {w | 1 < ‖w‖} :=
    boettcher_unique hA.boett
      (by rw [← X.c]; exact X.at_.boett)
        -- the based disks
  have hX : Univ (range R.w)ᶜ Q := by rw [X.at_.w, range_w, X.c]; exact hQ
  obtain ⟨ω, hω, hr⟩ :=
    exists_rot R.pr_univ hX
      (by rw [hQ0, ← hvj, R.pr_zero, X.at_.v])
        -- the lift of the ray
  set σ := th 1 q
  have hσ : R.ψ (ex σ) = R.β 1 (ex 0) := by rw [ArmLoop.ex_zero]; exact hc.land_a
  obtain ⟨B, b1, b2, b3, b4⟩ := R.exists_B hσ
  have hs : ∀ d : ℝ, (0 : ℝ) < 2 ^ (-d) := fun d => by positivity
  have hm := fun d : ℝ => ArmLoop.Rays.ray_Hr (hs d).le σ
  have hcont : Continuous fun d : ℝ => (2 : ℝ) ^ (-d) :=
    continuous_const.rpow continuous_neg fun _ => Or.inl two_ne_zero
  have hB0 : B (2 * π * σ * I) = 0 := by rw [b4]; simpa using R.A_zero
  refine
    ⟨fun d => ω * B ((((2 : ℝ) ^ (-d) : ℝ) : ℂ) + 2 * π * σ * I), ?_, ?_, fun d => ⟨?_, ?_⟩,
      fun d hd => ?_⟩
  · exact continuousOn_const.mul (b1.comp (by fun_prop) fun d _ => hm d)
  · have h2 : Tendsto (fun d : ℝ => (2 : ℝ) ^ (-d)) atTop (𝓝 0) :=
      by
      simp only [Real.rpow_def_of_pos two_pos]
      exact
        Real.tendsto_exp_atBot.comp
          (tendsto_neg_atTop_atBot.const_mul_atBot (Real.log_pos one_lt_two))
    have h3 :
      Tendsto (fun d : ℝ => (((2 : ℝ) ^ (-d) : ℝ) : ℂ) + 2 * π * σ * I) atTop
        (𝓝[Hr] (2 * π * σ * I)) :=
      by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hm⟩
      have := ((continuous_ofReal.tendsto (0 : ℝ)).comp h2).add_const (2 * π * σ * I : ℂ)
      simpa using this
    have h4 :=
      ((b1 _ (by have := ArmLoop.Rays.ray_Hr (le_refl (0 : ℝ)) σ;
                  simpa using this)).tendsto.comp
            h3).const_mul
        ω
    rw [hB0, mul_zero] at h4; exact h4
  · rw [norm_mul, hω, one_mul]; exact b2 _ (hm d)
  · rw [hr _ (b2 _ (hm d)), b3 _ (hm d)]
    have h3 : 1 < ‖exp ((((2 : ℝ) ^ (-d) : ℝ) : ℂ) + 2 * π * σ * I)‖ := by
      rw [ArmLoop.Rays.exp_ray_norm]; exact Real.one_lt_exp_iff.2 (hs d)
    have h4 :
      exp ((((2 : ℝ) ^ (-d) : ℝ) : ℂ) + 2 * π * I * θ j) =
        exp ((((2 : ℝ) ^ (-d) : ℝ) : ℂ) + 2 * π * σ * I) :=
      by
      rw [show (2 * π * I * θ j : ℂ) = 2 * π * θ j * I by ring, exp_ray, exp_ray,
        ex_eq.2 ⟨z, hj⟩]
    rw [h4, X.at_.ext h3, hΦ h3]
  · have h1 :=
      (H' p hpp R X.input (portrait X.at_ X.all (topo F.riemann F.index R)) _ _ hc hw σ
              (Or.inl rfl) d _ ⟨B, b1, b2, b3, by rw [b4], rfl⟩).2.1
        a ha (by rw [X.at_.k, X.k]; linarith) ?_
    · rw [X.at_.k, X.k] at h1; rw [norm_mul, hω, one_mul]; exact h1
    · refine le_trans ?_ hd
      rw [X.at_.n, X.k, X.nm]
      have hp1 : (1 : ℝ) ≤ p := hps.trans hpp
      have hL1 : 1 ≤ LoopLength.Lp p :=
        by
        have := Real.exp_one_lt_d9
        rw [LoopLength.Lp, Real.le_log_iff_exp_le (by linarith)]; linarith
      have hL2 : 1 ≤ LoopLength.Lp p ^ 2 := one_le_pow₀ hL1
      have hsq : √(LoopLength.Lp p) ≤ LoopLength.Lp p ^ 2 := by
        rw [Real.sqrt_le_left (by positivity)];
        nlinarith [pow_nonneg (zero_le_one.trans hL1) 3]
      gcongr
      nlinarith [mul_le_mul_of_nonneg_left hsq (zero_le_one.trans hC₁₇),
        mul_le_mul_of_nonneg_left hL2 (show 0 ≤ C₁₇ * a by positivity)]

lemma Based.univ {Y : Set ℂ} {α : ℂ} {q : ℂ → ℂ} (B : MLC.Moving.Based Y α q) : Univ Y q :=
  by
  refine
    ⟨B.diff, fun z hz => B.maps z hz, fun z hz => B.deriv_ne hz,
      fun g hg hgY a ha b hb hab => ?_⟩
  obtain ⟨F, h1, h2, h3, h4⟩ :=
    B.lift isOpen_ball (convex_ball (0 : ℂ) 1) hg.continuousOn hgY ha hb hab
  exact
    ⟨F,
      Moving.hol_of_comp isOpen_ball h1 hg
        (fun t ht => ⟨_, B.deriv_ne (h2 t ht), B.hasDerivAt (h2 t ht)⟩) h3,
      h2, h3, h4⟩

/-! ## The form of `MLC/RecordWire.lean` -/

open MLC.RecordWire (Boe Ang Prop113b)

/--
The Böttcher coordinate `Boe` for connected `K_c` is tangent to the identity at `∞`: `Y w / w` has
a limit `l ≠ 0`, and `l = l²` by the functional equation.
-/
theorem boe_boettcher {Y : ℂ → ℂ → ℂ} (hY : Boe Y) {c : ℂ} (h0 : Gr c 0 = 0) :
    Boettcher c fun w => Y w c :=
  by
  have hg : ∀ {w : ℂ}, 1 < ‖w‖ → Gr c 0 < Real.log ‖w‖ := fun hw => by
    rw [h0]
    exact Real.log_pos hw
  have hd : ∀ w : ℂ, 1 < ‖w‖ → DifferentiableAt ℂ (fun w => Y w c) w := fun w hw =>
    (AnalyticAt.comp (g := fun p : ℂ × ℂ => Y p.1 p.2) (f := fun w : ℂ => (w, c))
        (hY.an w c hw (hg hw)) (analyticAt_id.prod analyticAt_const)).differentiableAt
  refine
    ⟨fun w hw => (hd w hw).differentiableWithinAt, fun w hw w' hw' h =>
      hY.inj w w' c hw (hg hw) hw' (hg hw') h, fun w hw => hY.dyn w c hw (hg hw), ?_⟩
  have hc := norm_nonneg c
  have hdist : ∀ z, |Lp z - Gr c z| ≤ Real.log (1 + ‖c‖) := fun z =>
    by
    have := dist_le_of_le_geometric_two_of_tendsto₀ (Gr_dist c z) (Gr_tendsto c z)
    simpa [Real.dist_eq] using this
  have hup :
    ∀ w : ℂ, 1 < ‖w‖ → max 1 ‖Y w c‖ ≤ (1 + ‖c‖) * ‖w‖ ∧ ‖w‖ ≤ (1 + ‖c‖) * max 1 ‖Y w c‖ :=
    fun w hw => by
    have h1 := abs_le.1 (hdist (Y w c))
    rw [hY.gr w c hw (hg hw), Lp] at h1
    have hm : 0 < max 1 ‖Y w c‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
    constructor
    · rw [← Real.log_le_log_iff hm (by positivity),
        Real.log_mul (by positivity) (by positivity)];
      linarith
    · rw [← Real.log_le_log_iff (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)];
      linarith
        -- the limit at `∞`
  have hlim : ∃ l : ℂ, Tendsto (fun w => Y w c / w) (Bornology.cobounded ℂ) (𝓝 l) :=
    by
    have h1 :
      Tendsto (fun u : ℂ => Y u⁻¹ c * u) (𝓝[≠] 0)
        (𝓝 (limUnder (𝓝[≠] 0) fun u : ℂ => Y u⁻¹ c * u)) :=
      by
      have hev : ∀ᶠ u : ℂ in 𝓝[≠] 0, u ≠ 0 ∧ 1 < ‖u⁻¹‖ :=
        by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos)] with u hu hu'
        have hu0 : u ≠ 0 := hu
        refine ⟨hu0, ?_⟩
        rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.2 hu0)).2 (mem_ball_zero_iff.1 hu')
      refine
        Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under
          (hev.mono fun u hu => ?_) ⟨1 + ‖c‖, ?_⟩
      · exact
          (DifferentiableAt.comp u (hd _ hu.2) (differentiableAt_inv hu.1)).mul
            differentiableAt_id
      · refine eventually_map.2 (hev.mono fun u hu => ?_)
        rw [mul_zero, sub_zero, norm_mul]
        have h2 := (le_max_right _ _).trans (hup _ hu.2).1
        have h3 := norm_pos_iff.2 hu.1
        calc
          _ ≤ (1 + ‖c‖) * ‖u⁻¹‖ * ‖u‖ := by gcongr
          _ = _ := by rw [norm_inv]; field_simp
    refine
      ⟨_,
        (h1.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_inv₀_cobounded, ?_⟩)).congr fun w => by
          simp [div_eq_mul_inv]⟩
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_gt_atTop 0] with w hw using
      inv_ne_zero (norm_pos_iff.1 hw)
  obtain ⟨l, hl⟩ := hlim
  have hbig := fun x : ℝ => (tendsto_norm_cobounded_atTop (E := ℂ)).eventually_gt_atTop x
  have hl0 : l ≠ 0 :=
    by
    have h1 : 1 / (1 + ‖c‖) ≤ ‖l‖ :=
      by
      refine ge_of_tendsto hl.norm ?_
      filter_upwards [hbig 1, hbig (1 + ‖c‖)] with w h1 h2
      obtain ⟨-, h3⟩ := hup w h1
      have h4 : 1 ≤ ‖Y w c‖ := by
        by_contra! h5
        rw [max_eq_left h5.le, mul_one] at h3; linarith
      rw [max_eq_right h4] at h3
      rw [norm_div, div_le_div_iff₀ (by positivity) (by linarith)]; linarith
    have h2 : 0 < 1 / (1 + ‖c‖) := by positivity
    exact norm_pos_iff.1 (h2.trans_le h1)
  have hsq : Tendsto (fun w : ℂ => w ^ 2) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) :=
    by
    rw [← tendsto_norm_atTop_iff_cobounded]
    simp only [norm_pow];
    exact (tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cobounded_atTop
  have h1 :
    Tendsto (fun w : ℂ => (Y w c / w) ^ 2 + c * (w⁻¹) ^ 2) (Bornology.cobounded ℂ)
      (𝓝 (l ^ 2 + c * 0 ^ 2)) :=
    (hl.pow 2).add ((tendsto_inv₀_cobounded.pow 2).const_mul c)
  have h2 :=
    tendsto_nhds_unique (hl.comp hsq)
      (h1.congr'
        (by
          filter_upwards [hbig 1] with w hw
          have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
          rw [Function.comp_apply, ← hY.dyn w c hw (hg hw), MLC.f]; field_simp))
  have h3 : l * (l - 1) = 0 := by linear_combination -h2
  rw [sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hl0)] at hl
  exact hl

/-- `L² ≤ 6 U` for `L = log (10 p)`, `U = 1 + log² (2 p)` -/
lemma Lp_sq_le {p : ℕ} (hp : 1 ≤ p) : LoopLength.Lp p ^ 2 ≤ 6 * Crossing.Up p := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : LoopLength.Lp p = Real.log (2 * p) + Real.log 5 := by
    rw [LoopLength.Lp, ← Real.log_mul (by positivity) (by norm_num)]; congr 1; ring
  have h2 : Real.log 5 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num), show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  have h3 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have h4 : 0 ≤ Real.log (2 * p) := Real.log_nonneg (by linarith)
  rw [h1, Crossing.Up]
  nlinarith [sq_nonneg (5 * Real.log (2 * p) - 2), mul_nonneg h4 (sub_nonneg.2 h2)]

/--
**`RecordWire.Prop113b`**, the hypothesis of `mlc₈`, from Proposition 10.7 (NEW) and accepted
theorems.
-/
theorem prop113b (F : CenterFacts) {Y : ℂ → ℂ → ℂ} (hY : Boe Y) {κ εF : ℝ}
    (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2)) (hεF : 0 < εF) (hFκ : εF ≤ κ)
    (h107 : ∀ C₁ : ℝ, 1 ≤ C₁ → Prop107 κ C₁) : Prop113b Y κ εF :=
  by
  intro C₁ C hC₁ _ a ha
  obtain ⟨A, N, hA, H⟩ := prop_11_3b F hκ hεF hFκ (by linarith : 0 < C₁) (h107 C₁ hC₁) ha
  refine ⟨6 * A, N, fun p S θ hch hk hN hθ E M s e1 e2 e3 _ e5 => ?_⟩
  have h0 : Gr (S.ψ 0) 0 = 0 :=
    by
    have := E.Gr_B 0 (b := 0) (by norm_num)
    rwa [E.B_zero, E.w_zero, e1] at this
  have hp : 1 ≤ p := by have := S.core.two_le; omega
  obtain ⟨j, hj⟩ :=
    H p S hch hk hN (fun w => Y w (S.ψ 0)) θ
      ⟨boe_boettcher hY h0, hθ.dyn, fun j => hθ.land j 0 (by simp)⟩
  have hD := M.diskCov (j - s)
  have hY' : E.Y = (range fun m : ℕ => (MLC.f (S.ψ 0))^[m] 0)ᶜ := by
    rw [Config.Y, E.S_eq, range_w, e1]
  have hB : MLC.Moving.Based E.Y (E.v (j - s)) (M.P (j - s)) :=
    ⟨hD.diff, hD.cov, fun u hu => hD.maps u (mem_ball_zero_iff.1 hu), hD.zero⟩
  obtain ⟨L, l1, l2, l3, l4⟩ :=
    hj (M.P (j - s)) (by rw [← hY']; exact Based.univ hB)
      (by rw [hD.zero, e5, sub_add_cancel])
  refine ⟨j, L, l1.mono (subset_univ _), l2, fun d hd => ⟨?_, (l3 d).2⟩⟩
  rw [mem_ball_zero_iff]
  refine l4 d (le_trans ?_ hd)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left (Lp_sq_le hp) hA]

end MLC.ArmWire

namespace MLC.ArmWire
open MLC.FinOrb MLC.ArcOrder MLC.ArmLoop MLC.Cusp MLC.SatAll MLC.SatConf MLC.Vertex MLC.AMap
  MLC.SatFam MLC.SatRoot
open MLC.LoopLength (Bp)

/-! ## The loop at the center, for Section 12

In `ArmLoop.Rays.prop_11_6` the open disks `Δ_i` are removed from the plane, so `Ω_l` is not open,
and the density `lam` is `0` at the points of its boundary: the bound for the length there does
not give a bound in a larger domain.
Section 12 needs the plane without the closed piece and the points `w_i`, `i ≠ 1`. The same proof
gives the bound there. -/

/-- `ArmLoop.loop_quant`, with the points `w_i` in place of the disks `Δ_i`; the same proof -/
theorem loop_quant_pts (hU : Uniformization) (hJI : JordanIndex) (hO : OuterBoundary)
    {C : ℝ} (hC : 1 ≤ C) {C₁₉ : ℝ} (hC₁₉ : 1 ≤ C₁₉) :
    ∃ C₁₈ C' : ℝ, 1 ≤ C₁₈ ∧ 1 ≤ C' ∧
      ∀ (p : ℝ) (G : ArmLoop.Dyn C), 1 ≤ p → (G.D.k : ℝ) ≤ p → ∀ (P : ℂ → ℂ),
      Univ (G.Wm (⌈C₁₈ * √(LoopLength.Lp p)⌉₊ * G.n))ᶜ P →
      ∀ Pl : Set ℂ, IsOpen Pl → Bornology.IsBounded Pl → IsConnected Pl →
        (∀ z ∈ frontier Pl, ∃ b ∈ Sh (2 ^ ⌈C₁₈ * √(LoopLength.Lp p)⌉₊),
          Near P (C₁₉ * √(LoopLength.Lp p)) z (G.β 1 b)) →
      ∃ J : ℝ → ℂ, PwSmooth J ∧ J 0 = J 1 ∧ InjOn J (Ico 0 1) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, J t ∈ (closure Pl ∪ ⋃ i : {i : ℤ // ¬ (G.n : ℤ) ∣ i - 1}, {G.w i})ᶜ) ∧
        (∀ z ∈ closure Pl, wind J z = 1 ∨ wind J z = -1) ∧
        (∀ i : {i : ℤ // ¬ (G.n : ℤ) ∣ i - 1}, ∀ z ∈ ({G.w i} : Set ℂ), wind J z = 0) ∧
        len (closure Pl ∪ ⋃ i : {i : ℤ // ¬ (G.n : ℤ) ∣ i - 1}, {G.w i})ᶜ J ≤
          ENNReal.ofReal (Bp p ^ C') := by
  obtain ⟨A₀, hA₀, hvar⟩ := ArmLoop.Dyn.var_S₀ hC
  obtain ⟨K₁, hK₁, hnet⟩ := ArmLoop.Dyn.net hC
  have hC0 : 0 < C := by linarith
  have hπ := Real.pi_pos
  set Λ : ℝ := 128 * C * Real.exp 7 + 2 * A₀ + 8 * π * C * Real.exp 5 with hΛ
  have hΛ1 : 1 ≤ Λ := by
    have : 0 ≤ 128 * C * Real.exp 7 + 8 * π * C * Real.exp 5 := by positivity
    linarith
  set c₀ := Real.log Λ with hc₀
  have hc₀0 : 0 ≤ c₀ := Real.log_nonneg hΛ1
  set C₁₈ := 2 * (2 * C₁₉ + 1 + c₀) with hC₁₈
  set c₂ := Real.log (32 * π * Real.exp 3 * K₁) with hc₂
  have hc₂0 : 0 ≤ c₂ := by
    refine Real.log_nonneg ?_
    have h1 : 1 ≤ Real.exp 3 := Real.one_le_exp (by norm_num)
    have h2 : 1 ≤ 32 * π := by linarith [Real.pi_gt_three]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2 h1) hK₁
  refine ⟨C₁₈, C₁₈ + 1 + C₁₉ + c₂, by linarith, by linarith,
    fun p G hp hkp P hP Pl hPo hPb hPc hΓ => ?_⟩
  set x := √(LoopLength.Lp p) with hx
  have hk2 : (2 : ℝ) ≤ G.D.k := by exact_mod_cast G.D.two_le
  have hL1 : 1 ≤ LoopLength.Lp p := by
    change 1 ≤ Real.log (10 * p)
    rw [Real.le_log_iff_exp_le (by positivity)]; linarith [Real.exp_one_lt_d9]
  have hx1 : 1 ≤ x := by rw [hx]; exact Real.one_le_sqrt.2 hL1
  have hx0 : 0 ≤ x := by linarith
  have hxL : x ^ 2 = LoopLength.Lp p := Real.sq_sqrt (by linarith)
  have hlogk : Real.log (10 * G.D.k) ≤ 2 * Real.exp x := by
    refine le_trans ?_ (sq_le_exp hx0)
    rw [hxL]; exact Real.log_le_log (by positivity) (by gcongr)
  have hlogk0 : 0 ≤ Real.log (10 * G.D.k) := Real.log_nonneg (by linarith)
  set h := ⌈C₁₈ * x⌉₊ with hh
  obtain ⟨hM1, hM2⟩ := pow_two_bounds (show 0 ≤ C₁₈ by linarith) hx0
  rw [← hh] at hM1 hM2
  -- the main lower bound for `2^h`
  have hΛM : Λ * Real.exp ((2 * C₁₉ + 1) * x) ≤ 2 ^ h := by
    refine le_trans ?_ hM1
    rw [← Real.exp_log (lt_of_lt_of_le one_pos hΛ1), ← Real.exp_add, Real.exp_le_exp, hC₁₈, ← hc₀]
    nlinarith
  obtain ⟨hcond, hsepc⟩ := numeric₁ hC hA₀ hC₁₉ hx1 hlogk hΛM
  obtain ⟨N, hN, hNc, hNn⟩ := hnet G h
  obtain ⟨J, j1, j2, j3, j4, j5, j6, j7⟩ := loop_of_net hO (G.Wm_finite _)
    (G.Wm_nontrivial _) hP (g := G.β 1) (M := 2 ^ h) (by positivity)
    (G.β_cont 1) (fun b hb => G.Sh_mem hb) (ρ := C₁₉ * x) (by positivity)
    hN (hNn P hP) hPo hPb hPc hΓ
    (ι := {i : ℤ // ¬ (G.n : ℤ) ∣ i - 1}) (w := fun i => G.w i)
    (Δ := fun i => {G.w i}) (fun i => G.W_sub _ ⟨i, rfl⟩)
    (fun i => (G.windData h i.property).gw) (fun i => isPreconnected_singleton)
    (fun i => rfl)
    (fun i z hz b hb hnear => by
      have hzΔ : z ∈ G.Δ i := by
        rw [mem_singleton_iff.1 hz]
        exact mem_ball_self (div_pos (spacing_pos G.W_finite G.W_nontrivial _) hC0)
      exact hsepc (G.sep hU hC hP hzΔ hb hnear))
    (fun i Φ ℓ hΦ hΦe hℓ hℓe u v b b' hu hv hb hb' e1 e2 hd =>
      no_winding hJI (G.windData h i.property) (r := 1 / (4 * C)) (by positivity)
        (by rw [div_le_one (by positivity)]; linarith)
        (fun b hb P hP h0 => G.inj_at_arm hC hb hP h0) hP hΦ hΦe hℓ hℓe
        (hvar G i i.property ℓ hℓ hℓe) (by push_cast; exact hcond) hu hv hb hb' e1 e2 hd)
  refine ⟨J, j1, j2, j3, j4, j5, j6, j7.trans ?_⟩
  rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  exact numeric₂ hC₁₉ hK₁ hx1 hlogk0 hlogk (by positivity) hM2 hNc hc₂0

/-- `ArmLoop.Rays.prop_11_6` with the points `w_i` in place of the disks `Δ_i` -/
theorem prop_11_6_pts (hU : Uniformization) (hJI : JordanIndex) {C : ℝ} (hC : 1 ≤ C) :
    ∃ C' ps : ℝ,
      1 ≤ C' ∧
        1 ≤ ps ∧
          ∀ p : ℝ,
            ps ≤ p →
              ∀ G : ArmLoop.Rays C p,
                G.Input →
                  G.Portrait →
                    ∀ a b : ℝ,
                      G.Cons 1 a b →
                        G.w 1 ∈ G.Sec a b →
                          ∀ g,
                            G.IsCap a b g →
                              ∃ J : ℝ → ℂ,
                                PwSmooth J ∧
                                  J 0 = J 1 ∧
                                    InjOn J (Ico 0 1) ∧
                                      (∀ t ∈ Icc (0 : ℝ) 1,
                                          J t ∈
                                            (closure (G.Pl a b ⌈4 * LoopLength.Lp p ^ 2⌉₊) ∪
                                                ⋃ i : { i : ℤ // ¬(G.n : ℤ) ∣ i - 1 },
                                                  {G.w i})ᶜ) ∧
                                        (∀
                                            z ∈
                                              closure (G.Pl a b ⌈4 * LoopLength.Lp p ^ 2⌉₊),
                                            wind J z = 1 ∨ wind J z = -1) ∧
                                          (∀ i : { i : ℤ // ¬(G.n : ℤ) ∣ i - 1 },
                                              ∀ z ∈ ({G.w i} : Set ℂ), wind J z = 0) ∧
                                            len
                                                (closure
                                                      (G.Pl a b
                                                        ⌈4 * LoopLength.Lp p ^ 2⌉₊) ∪
                                                    ⋃ i : { i : ℤ // ¬(G.n : ℤ) ∣ i - 1 },
                                                      {G.w i})ᶜ
                                                J ≤
                                              ENNReal.ofReal (Bp p ^ C') :=
  by
  obtain ⟨C₁₉, ps, hC₁₉, hps, hnear⟩ := ArmLoop.Rays.gamma_near hU hC
  obtain ⟨C₁₈, C', hC₁₈, hC', hloop⟩ := loop_quant_pts hU hJI OuterB.outerBoundary hC hC₁₉
  obtain ⟨ps', hps', hpL⟩ := exists_pstar (C₁₈ + 1)
  refine
    ⟨C', max ps ps', hC', hps.trans (le_max_left _ _), fun p hp G hI hP a b hc hw g hg =>
      ?_⟩
  have hp1 : 1 ≤ p := (hps.trans (le_max_left _ _)).trans hp
  have hx := hpL p ((le_max_right _ _).trans hp)
  obtain ⟨gl, H, hPl⟩ := ArmLoop.Rays.exists_Pl hU hP hc hw hg ⌈4 * LoopLength.Lp p ^ 2⌉₊
  obtain ⟨P, hPu⟩ := G.exists_Y hU (⌈C₁₈ * √(LoopLength.Lp p)⌉₊ * G.n)
  have hL0 : 0 ≤ LoopLength.Lp p := Real.log_nonneg (by linarith)
  have hxL : √(LoopLength.Lp p) ^ 2 = LoopLength.Lp p := Real.sq_sqrt hL0
  have hhl :
    (⌈C₁₈ * √(LoopLength.Lp p)⌉₊ : ℝ) + 2 * LoopLength.Lp p ^ 2 ≤
      ⌈4 * LoopLength.Lp p ^ 2⌉₊ :=
    by
    have h1 := (Nat.ceil_lt_add_one (show 0 ≤ C₁₈ * √(LoopLength.Lp p) by positivity)).le
    have h2 := Nat.le_ceil (4 * LoopLength.Lp p ^ 2)
    set x := √(LoopLength.Lp p)
    have h0 : 2 ≤ x := by linarith
    have h4 : (C₁₈ + 1) * x ≤ x * x := by gcongr
    have h5 : 1 ≤ x ^ 2 := by nlinarith
    have h3 : x ^ 2 ≤ LoopLength.Lp p ^ 2 := by rw [← hxL]; nlinarith
    linarith
  exact
    hloop p G.toDyn hp1 G.k_le P hPu _ hPl.opn hPl.bdd hPl.conn
      (hnear p ((le_max_left _ _).trans hp) G hI hP a b hc hw g hg _ _ hhl gl H hPl P hPu)

/-- a continuous branch of the `N`-th root near `z ^ N` -/
lemma root_near {z : ℂ} (hz : z ≠ 0) {N : ℕ} (hN : 0 < N) :
    ∃ ξ : ℂ → ℂ, ContinuousAt ξ (z ^ N) ∧ ξ (z ^ N) = z ∧ ∀ ζ : ℂ, ζ ≠ 0 → ξ ζ ^ N = ζ :=
  by
  have h0 : z ^ N ≠ 0 := pow_ne_zero _ hz
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  refine ⟨fun ζ => z * exp (log (ζ / z ^ N) / N), ?_, by simp [div_self h0], fun ζ hζ => ?_⟩
  · have h1 : ContinuousAt (fun ζ : ℂ => log (ζ / z ^ N)) (z ^ N) :=
      (continuousAt_id.div_const _).clog (by simp [div_self h0])
    exact continuousAt_const.mul (continuous_exp.continuousAt.comp (h1.div_const _))
  · simp only
    rw [mul_pow, ← Complex.exp_natCast_mul, mul_div_cancel₀ _ hN0, exp_log (div_ne_zero hζ h0),
      mul_div_cancel₀ _ h0]

/--
near a boundary point where `T` is injective, the preimage of a closed piece is the closed piece
-/
lemma piece_near {T g gl : ℂ → ℂ} {K : Set ℂ} (hT : Continuous T)
    (hTK : MapsTo T K (g '' closedBall 0 1)) (hg : ContinuousOn g (closedBall 0 1))
    (hgi : InjOn g (closedBall 0 1)) (hgl : ContinuousOn gl (closedBall 0 1)) {N : ℕ}
    (hN : 0 < N) (hm : ∀ z : ℂ, ‖z‖ ≤ 1 → T (gl z) = g (z ^ N)) {z : ℂ} (hz : ‖z‖ = 1)
    (hzK : gl z ∈ K) {V : Set ℂ} (hV : V ∈ 𝓝 (gl z)) (hVi : InjOn T V) :
    ∀ᶠ y in 𝓝[K] gl z, y ∈ gl '' closedBall 0 1 :=
  by
  obtain ⟨s, hsc, hsi⟩ := inv_cont (isCompact_closedBall 0 1) hg hgi
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by rw [hz]; exact one_pos)
  obtain ⟨ξ, hξc, hξ0, hξp⟩ := root_near hz0 hN
  have hζ1 : z ^ N ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_pow, hz, one_pow]
  have hs1 : Tendsto (fun y => s (T y)) (𝓝[K] gl z) (𝓝 (z ^ N)) :=
    by
    have h1 : s (T (gl z)) = z ^ N := by rw [hm z hz.le]; exact hsi _ hζ1
    rw [← h1]
    exact
      (hsc _ (hTK hzK)).tendsto.comp
        (tendsto_nhdsWithin_iff.2
          ⟨hT.continuousAt.continuousWithinAt,
            eventually_mem_nhdsWithin.mono fun y hy => hTK hy⟩)
  have hs2 : ∀ᶠ y in 𝓝[K] gl z, ‖ξ (s (T y))‖ ≤ 1 ∧ T (gl (ξ (s (T y)))) = T y :=
    by
    filter_upwards [hs1.eventually_ne (pow_ne_zero N hz0), self_mem_nhdsWithin] with y h1 h2
    obtain ⟨ζ, h3, h4⟩ := hTK h2
    have h5 : s (T y) = ζ := by rw [← h4]; exact hsi _ h3
    rw [h5] at h1 ⊢
    have h6 : ‖ξ ζ‖ ≤ 1 := by
      have h7 := congrArg norm (hξp ζ h1)
      rw [norm_pow] at h7
      by_contra! h8
      have := one_lt_pow₀ h8 hN.ne'
      rw [h7] at this; exact absurd (mem_closedBall_zero_iff.1 h3) (not_le.2 this)
    exact ⟨h6, by rw [hm _ h6, hξp ζ h1, h4]⟩
  have hs3 : Tendsto (fun y => gl (ξ (s (T y)))) (𝓝[K] gl z) (𝓝 (gl z)) :=
    by
    have h1 : Tendsto (fun y => ξ (s (T y))) (𝓝[K] gl z) (𝓝[closedBall 0 1] z) :=
      tendsto_nhdsWithin_iff.2
        ⟨by have := hξc.tendsto.comp hs1; rwa [hξ0] at this,
          hs2.mono fun y hy => mem_closedBall_zero_iff.2 hy.1⟩
    exact (hgl z (mem_closedBall_zero_iff.2 hz.le)).tendsto.comp h1
  filter_upwards [hs2, hs3.eventually hV, nhdsWithin_le_nhds hV] with y h1 h2 h3
  exact ⟨_, mem_closedBall_zero_iff.2 h1.1, hVi h2 h3 h1.2⟩

/-- **An invariant continuum between the two rays is in the closed piece `P_l`.** `K` is
connected, contains `w₁`, is mapped into itself by the return map, contains no point of an open
external ray, and lies in the closure of
`P₀`. (For the small filled Julia set at `w₁` these are the properties of the renormalization.) -/
theorem sub_closure_Pl {C p : ℝ} {G : ArmLoop.Rays C p} {a b : ℝ} (hc : G.Cons 1 a b) {g : ℂ → ℂ}
    (hg : G.IsCap a b g) {l : ℕ} {gl H : ℂ → ℂ} (h : G.IsPl a b g l gl H) {K : Set ℂ}
    (hK : IsPreconnected K) (hw : G.w 1 ∈ K) (hF : MapsTo (MLC.f G.c)^[G.n] K K) (hout : ∀ y : ℂ,
        1 < ‖y‖ → G.ψ y ∉ K) (hP₀ : K ⊆ closure (G.P₀ a b)) : K ⊆ closure (G.Pl a b l) := by
  set T := (MLC.f G.c)^[l * G.n] with hT
  have hTc : Continuous T := Continuous.iterate (by unfold MLC.f; fun_prop) _
  have hTK : MapsTo T K K := by rw [hT, mul_comm, Function.iterate_mul]; exact hF.iterate l
  have hgcl : closure (G.P₀ a b) ⊆ g '' closedBall 0 1 := by
    rw [← hg.ball]
    exact closure_minimal (image_mono ball_subset_closedBall) ((isCompact_closedBall 0
        1).image_of_continuousOn hg.cont).isClosed
  -- the closed piece is open in `K`
  have key : ∀ x ∈ K, x ∈ closure (G.Pl a b l) → ∀ᶠ y in 𝓝[K] x, y ∈ closure (G.Pl a b l) := by
    intro x hxK hx
    rw [← h.closed] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    have hz1 := mem_closedBall_zero_iff.1 hz
    rcases hz1.lt_or_eq with hlt | heq
    · have h1 : gl z ∈ G.Pl a b l := by rw [← h.int]; exact ⟨z, mem_ball_zero_iff.2 hlt, rfl⟩
      exact nhdsWithin_le_nhds (mem_of_superset (h.opn.mem_nhds h1) subset_closure)
    have hTx : T (gl z) = g (z ^ 2 ^ l) := h.model z hz1
    -- the point is over the vertex
    have hv : T (gl z) = G.β 1 1 := by
      have h1 : g (z ^ 2 ^ l) ∈ g '' sphere 0 1 := ⟨_, by rw [mem_sphere_zero_iff_norm, norm_pow,
          heq, one_pow], rfl⟩
      rw [hg.sphere] at h1
      obtain ⟨t, ht, θ, -, h2, h3⟩ := h1
      rcases ht.1.eq_or_lt with h4 | h4
      · rw [← h4, ArmLoop.Rays.exp_ray_zero] at h3
        rw [hTx, h3]
        rcases h2 with rfl | rfl | h2
        · exact hc.land_a
        · exact hc.land_b
        · linarith
      · refine absurd (hTK hxK) ?_
        rw [hTx, h3]; exact hout _ (by rw
          [ArmLoop.Rays.exp_ray_norm]; exact Real.one_lt_exp_iff.2 h4)
    have hcrit : ∀ j < l * G.n, (MLC.f G.c)^[j] (gl z) ≠ 0 := fun j hj h0 => by
      have h1 : T (gl z) = (MLC.f G.c)^[l * G.n - j] 0 := by
        rw [hT, ← h0, ← Function.iterate_add_apply, Nat.sub_add_cancel hj.le]
      have h2 : (MLC.f G.c)^[l * G.n - j] 0 = G.w (0 + (l * G.n - j : ℕ)) :=
          by rw [← G.w_zero]; exact G.iter_w _ 0
      rw [hv, h2, ← hc.land_a, ← G.β_zero] at h1
      exact G.ψ_J _ (norm_ex a).ge _ 0 (by simp) h1
    obtain ⟨V, hV, hVi⟩ := Near.iter_locInj G.c (l * G.n) hcrit
    rw [← h.closed]
    exact piece_near hTc (fun y hy => hgcl (hP₀ (hTK hy))) hg.cont hg.inj h.cont
        (Nat.pos_of_ne_zero (by positivity)) (fun z hz => h.model z hz) heq hxK hV hVi
  -- connectedness
  have := isPreconnected_iff_preconnectedSpace.1 hK
  have hclopen : IsClopen {x : K | (x : ℂ) ∈ closure (G.Pl a b l)} := by
    refine ⟨isClosed_closure.preimage continuous_subtypeVal, isOpen_iff_mem_nhds.2 fun x hx => ?_⟩
    have h1 := key x x.property hx
    rwa [nhdsWithin_eq_map_subtypeVal x.property, eventually_map] at h1
  have huniv := hclopen.eq_univ ⟨⟨G.w 1, hw⟩, subset_closure (h.W.symm.subset rfl).2⟩
  exact fun x hx => (huniv.symm.subset (mem_univ (⟨x, hx⟩ : K)) : _)

/--
a connected set of points of potential `0` that the vertex does not separate is between the two
rays at the vertex
-/
theorem sub_closure_P₀ {C p : ℝ} {G : ArmLoop.Rays C p} {a b : ℝ} (hc : G.Cons 1 a b)
    (hw : G.w 1 ∈ G.Sec a b) {g : ℂ → ℂ} (hg : G.IsCap a b g) {K : Set ℂ} (hwK : G.w 1 ∈ K)
    (hK : IsPreconnected (K \ {G.β 1 1})) (hout : ∀ y : ℂ, 1 < ‖y‖ → G.ψ y ∉ K) :
    K ⊆ closure (G.P₀ a b) :=
  by
  have hv : G.β 1 1 ∈ closure (G.P₀ a b) :=
    by
    have h1 : G.β 1 1 ∈ g '' sphere 0 1 := by
      rw [hg.sphere]; exact
        ⟨0, ⟨le_rfl, zero_le_one⟩, a, ⟨le_rfl, hc.lt.le⟩, Or.inl rfl, by
          rw [ArmLoop.Rays.exp_ray_zero, hc.land_a]⟩
    obtain ⟨ζ, hζ, h2⟩ := h1
    rw [← h2, ← hg.ball]
    have h3 := hg.cont
    rw [← closure_ball (0 : ℂ) one_ne_zero] at h3
    exact
      h3.image_closure
        ⟨ζ, by rw [closure_ball (0 : ℂ) one_ne_zero]; exact sphere_subset_closedBall hζ,
          rfl⟩
  have hray : ∀ θ : ℝ, G.ψ (ex θ) = G.β 1 1 → Disjoint (K \ {G.β 1 1}) (G.Ray θ) :=
    fun θ hθ => by
    refine disjoint_left.2 ?_
    rintro _ ⟨h1, h2⟩ ⟨s, hs, rfl⟩
    rcases hs.eq_or_lt with h3 | h3
    · rw [← h3, ArmLoop.Rays.exp_ray_zero] at h2; exact h2 hθ
    · exact hout _ (by rw [ArmLoop.Rays.exp_ray_norm]; exact Real.one_lt_exp_iff.2 h3) h1
  have hw1 : G.w 1 ∈ K \ {G.β 1 1} :=
    ⟨hwK, fun h =>
      G.ψ_J _ (norm_ex a).ge 1 0 (by simp)
        (by rw [hc.land_a, G.β_zero]; exact (mem_singleton_iff.1 h).symm)⟩
  have hsub : K \ {G.β 1 1} ⊆ G.Sec a b :=
    by
    have h1 :=
      hK.subset_connectedComponentIn hw1 (F := (G.Ray a ∪ G.Ray b)ᶜ) fun z hz h =>
        h.elim (disjoint_left.1 (hray a hc.land_a) hz)
          (disjoint_left.1 (hray b hc.land_b) hz)
    rwa [← connectedComponentIn_eq hw] at h1
  intro z hz
  by_cases h : z = G.β 1 1
  · rw [h]; exact hv
  · refine subset_closure ⟨hsub ⟨hz, h⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    exact hout y ((Real.one_lt_exp_iff.2 one_pos).trans_le hy) hz

/--
**The loop at the center** ([Jas26b, Proposition 11.6] with Definition 3.2), the input of Section
12: at the center `c = S.ψ 0` of a satellite component of period `n = k n₋` in a chain with
denominators at most `p`, the loop length of
`K` in the plane without `K` and the points `f^j(0)`, `2 ≤ j ≤ n`, is at most `B^{C'}`, `B = exp
√(log (10 p))`. Here `K` is any connected set of points with bounded orbit that contains `c`, is
mapped into itself by `f^n`, and is not
separated by a vertex: the small filled Julia set at `c` has these properties. `C'` and `p₀` are
chosen before `p`, the component and `K`. NEW: `h107`, Proposition 10.7. ACCEPTED: `F`.
-/
theorem loop_center (F : CenterFacts) {κ εF : ℝ} (hκ : κ ∈ Ioo (0 : ℝ) (1 / 2))
    (hεF : 0 < εF) (hFκ : εF ≤ κ) (h107 : ∀ C₁ : ℝ, 1 ≤ C₁ → Prop107 κ C₁) :
    ∃ (C' : ℝ) (p₀ : ℕ),
      1 ≤ C' ∧
        ∀ p : ℕ,
          p₀ ≤ p →
            ∀ S : SatComp κ εF,
              SatChain κ εF p S.ψp S.nm →
                S.k ≤ p →
                  ∀ K : Set ℂ,
                    IsPreconnected K →
                      S.ψ 0 ∈ K →
                        MapsTo (MLC.f (S.ψ 0))^[S.k * S.nm] K K →
                          (∀ z ∈ K, Gr (S.ψ 0) z = 0) →
                            (∀ j : ℤ, IsPreconnected (K \ {lab (S.ψ 0) S.nm (S.V 0) j})) →
                              Annul.loopLen K
                                  ((fun j => (MLC.f (S.ψ 0))^[j] 0) '' Icc 2 (S.k * S.nm)) ≤
                                Bp p ^ C' :=
  by
  obtain ⟨C₁, hC₁, hch⟩ := exists_chain F.schottky F.basin F.parabolic hκ hεF hFκ
  obtain ⟨C₀, C₂, C, p₀, hC, H⟩ :=
    exists_center113 F.schottky F.basin F.parabolic F.jordan F.cusp F.unif F.gauss
      F.blaschke F.centers F.omega F.motion F.julia F.rays hκ hεF hFκ (by linarith)
      (h107 C₁ hC₁)
  obtain ⟨C', ps, hC', -, H'⟩ := prop_11_6_pts F.unif F.index hC
  refine ⟨C', max p₀ ⌈ps⌉₊, hC', fun p hp S hSc hk K k1 k2 k3 k4 k5 => ?_⟩
  obtain ⟨E, th, D, Z, R, X⟩ :=
    H p ((le_max_left _ _).trans hp) S (hch p _ _ (.sat S hSc hk)) hk
  obtain ⟨q, hc, hw⟩ := exists_sector X.at_ X.all
  have hPo := portrait X.at_ X.all (topo F.riemann F.index R)
  obtain ⟨g, hg⟩ := OuterB.exists_isCap F.riemann hPo hc hw
  obtain ⟨J, j1, j2, j3, j4, j5, j6, j7⟩ :=
    H' p ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hp)) R X.input
      hPo _ _ hc hw g hg
  obtain ⟨gl, Hl, hPl⟩ :=
    ArmLoop.Rays.exists_Pl F.unif hPo hc hw hg ⌈4 * LoopLength.Lp p ^ 2⌉₊
  have hRc : R.c = S.ψ 0 := X.at_.c.trans X.c
  have hn : R.n = S.k * S.nm := by rw [X.at_.n, X.k, X.nm]
  have hwj : ∀ j : ℕ, (MLC.f (S.ψ 0))^[j] 0 = R.w j := fun j => by
    rw [← hRc, ← R.w_zero]; have := R.iter_w j 0; rwa [zero_add] at this
  have hw1 : R.w 1 = S.ψ 0 := by have := hwj 1; simpa [MLC.f] using this.symm
  have hout : ∀ y : ℂ, 1 < ‖y‖ → R.ψ y ∉ K := fun y hy h =>
    by
    have h1 := k4 _ h
    rw [X.at_.ext hy, ← X.c, Gr_boettcher X.at_.boett hy] at h1
    exact (Real.log_pos hy).ne' h1
  obtain ⟨s, hs⟩ := X.v
  have hsub : K ⊆ closure (R.Pl (th 1 q) (th 1 (q + 1)) ⌈4 * LoopLength.Lp p ^ 2⌉₊) :=
    by
    refine
      sub_closure_Pl hc hg hPl k1 (by rw [hw1]; exact k2) (by rw [hRc, hn]; exact k3) hout
        (sub_closure_P₀ hc hw hg (by rw [hw1]; exact k2) ?_ hout)
    rw [X.at_.v, hs]; exact k5 _
  have hE :
    ((fun j => (MLC.f (S.ψ 0))^[j] 0) '' Icc 2 (S.k * S.nm)) ⊆
      ⋃ i : { i : ℤ // ¬(R.n : ℤ) ∣ i - 1 }, {R.w i} :=
    by
    rintro _ ⟨j, hj, rfl⟩
    refine mem_iUnion.2 ⟨⟨j, fun h => ?_⟩, hwj j⟩
    have h1 := Int.le_of_dvd (by have := hj.1; omega) h
    have := hj.2; rw [hn] at h1; omega
  have hss := union_subset_union hsub hE
  have hopen :
    IsOpen
      (closure (R.Pl (th 1 q) (th 1 (q + 1)) ⌈4 * LoopLength.Lp p ^ 2⌉₊) ∪
          ⋃ i : { i : ℤ // ¬(R.n : ℤ) ∣ i - 1 }, {R.w i})ᶜ :=
    by
    refine (isClosed_closure.union (R.W_finite.subset ?_).isClosed).isOpen_compl
    exact iUnion_subset fun i => singleton_subset_iff.2 ⟨i, rfl⟩
  refine
    Annul.loopLen_le (γ := J)
      ⟨j1.1, j2, j3, fun t ht => compl_subset_compl.2 hss (j4 t ht), fun x hx =>
        j5 x (hsub hx), fun x hx => ?_⟩
      j1 (Real.rpow_nonneg (Real.exp_pos _).le _) (le_trans ?_ j7)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hE hx); exact j6 i x hi
  · refine
      MeasureTheory.setLIntegral_mono' measurableSet_Icc fun t ht =>
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact lam_anti hopen (compl_subset_compl.2 hss) (j4 t ht)

/-- the points of a compact set that `f^n` maps into itself have bounded orbits -/
lemma Gr_zero_of_inv {c : ℂ} {n : ℕ} (hn : 0 < n) {K : Set ℂ} (hK : IsCompact K)
    (h : MapsTo (MLC.f c)^[n] K K) : ∀ z ∈ K, Gr c z = 0 :=
  by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  intro z hz
  set M := Real.log (max 1 R) + Real.log (1 + ‖c‖) with hM
  have h1 : ∀ m : ℕ, Gr c z ≤ M * (1 / 2) ^ m := fun m =>
    by
    have h2 : (MLC.f c)^[n * m] z ∈ K := by rw [Function.iterate_mul]; exact h.iterate m hz
    have h3 := Gr_le c ((MLC.f c)^[n * m] z)
    rw [Gr_iter] at h3
    have h4 : FinOrb.Lp ((MLC.f c)^[n * m] z) ≤ Real.log (max 1 R) :=
      Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
        (max_le_max le_rfl (hR _ h2))
    have h5 : (2 : ℝ) ^ m * Gr c z ≤ 2 ^ (n * m) * Gr c z :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ one_le_two (Nat.le_mul_of_pos_left m hn)) (Gr_nonneg c z)
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
  have h6 :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
          (by norm_num)).const_mul
      M
  rw [mul_zero] at h6
  exact le_antisymm (ge_of_tendsto' h6 h1) (Gr_nonneg c z)

end MLC.ArmWire
