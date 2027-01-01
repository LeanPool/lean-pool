/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.MilSB

/-!
# The attached component lies in the wake

* `mem_WP`: a parameter for which the rays `t`, `t'` land together at a repelling point is in the
  wake `WP Φ t t' r` ([Mil00b, Theorem 1.2], in full: the component of `WakeD.core` contains
  exterior parameters, so it is the wake);
* `Itf.mil_inside`: **[Mil00b, Lemma 6.1]**: `Orbit.Mil00bL.inside`.
Proof. For the multiplier `1 - τ`, `τ → 0`, the parameter `c'` of the attached component has a
point of period `p` near the parabolic point, of multiplier `μ` with `μ^q = 1 + τ/q + o(τ)`
(`SatRoot.NewCycle.germ`). So `(c', z')` is in the family `RootP.Lf`, the two rays land at `z'`
(`RootP.gate`), and `c'` is in the wake. The component is connected and does not meet the two rays
or the root.
-/

public section

open Set Filter Topology Metric Asymptotics

namespace MLC.MilS
open MLC.FinOrb MLC.RecordWire MLC.DynR MLC.StarRot MLC.LitRen MLC.ParamFacts MLC.SatRoot MLC.Quad
open MLC.Crossing (rayG cut)
open MLC.Pseudo (Lands)
open MLC.Prim (fill)
open MLC.Fib (PLands)
open MLC.WakeD (To Pb Pair)

variable {Φ : ℂ → ℂ} {Y : ℂ → ℂ → ℂ} {R : ℂ → ℝ → ℝ → ℂ} {c y z l r : ℂ} {p q n a : ℕ} {t t' : ℝ}

lemma cut_eq (Φ : ℂ → ℂ) (t t' : ℝ) (r : ℂ) : cut Φ t t' r = ry (rayG Φ) r t ∪ ry (rayG Φ) r t' :=
    by
  ext z; simp only [ry, cut, mem_union, mem_singleton_iff]; tauto

/-- the parameter rays with angles in `(t, t')` are in the wake -/
lemma ray_WP (hΦ : Crossing.ExtMap Φ) (hr : r ∈ M) (h0 : t < t') (h1 : t' < t + 1) {θ g : ℝ}
    (hθ : θ ∈ Ioo t t') (hg : 0 < g) : rayG Φ θ g ∈ WP Φ t t' r :=
  by
  have X := WakeD.param_ex hΦ
  have noint : ∀ {x x' : ℝ}, x < x' → x' < x + 1 → ∀ m : ℤ, x' ≠ x + m :=
    fun {x x'} h h' m e => by
    have h3 : (0 : ℝ) < m := by linarith
    have h4 : (m : ℝ) < 1 := by linarith
    have : (0 : ℤ) < m := by exact_mod_cast h3
    have : m < (1 : ℤ) := by exact_mod_cast h4
    omega
  have hc : IsPreconnected ((fun q : ℝ × ℝ => rayG Φ q.1 q.2) '' (Ioo t t' ×ˢ Ioi 0)) :=
    (isPreconnected_Ioo.prod isPreconnected_Ioi).image _
      (X.cont.mono (prod_mono_left (subset_univ _)))
  refine
    hc.subset_connectedComponentIn
      ⟨((t + t') / 2, 1),
        ⟨⟨by simp only; linarith, by simp only; linarith⟩, mem_Ioi.2 one_pos⟩, rfl⟩
      ?_ ⟨(θ, g), ⟨hθ, hg⟩, rfl⟩
  rintro _ ⟨⟨x, u⟩, ⟨hx, hu⟩, rfl⟩ h
  have hx : x ∈ Ioo t t' := hx
  have hu : 0 < u := hu
  rcases h with (⟨v, hv, h⟩ | ⟨v, hv, h⟩) | h
  · obtain ⟨-, m, hm⟩ := (X.inj _ _ _ _ hv hu).1 h;
    exact noint hx.1 (by linarith [hx.2]) m hm
  · obtain ⟨-, m, hm⟩ := (X.inj _ _ _ _ hu hv).1 h.symm;
    exact noint hx.2 (by linarith [hx.1]) m hm
  · exact X.esc _ _ hu (by rw [show rayG Φ x u = r from h]; exact hr)

/-- a component of the complement of the two rays contains exterior parameters -/
lemma exists_ext (hr : r ∈ M) (l1 : PLands Φ t r) (l2 : PLands Φ t' r)
    (hΦ : Crossing.ExtMap Φ) {b : ℂ} (hb : b ∉ cut Φ t t' r) :
    ∃ w ∈ connectedComponentIn (cut Φ t t' r)ᶜ b, w ∉ M :=
  by
  by_contra! h
  have hcl := Crossing.isClosed_cut hΦ l1 l2
  set W := connectedComponentIn (cut Φ t t' r)ᶜ b
  have hWo : IsOpen W := hcl.isOpen_compl.connectedComponentIn
  have hbW : b ∈ W := mem_connectedComponentIn hb
  have hMc : IsClosed M := isClosed_M
  have hf : frontier W ⊆ { r } := fun x hx =>
    by
    have h1 : x ∈ M := closure_minimal h hMc (frontier_subset_closure hx)
    rcases Near.frontier_comp hcl b hx with (⟨v, hv, e⟩ | ⟨v, hv, e⟩) | e
    · exact absurd (by rw [e]; exact h1) (Crossing.rayG_notMem hΦ t hv)
    · exact absurd (by rw [e]; exact h1) (Crossing.rayG_notMem hΦ t' hv)
    · exact e
  have hrW : r ∉ W := fun h => connectedComponentIn_subset _ _ h (Or.inr rfl)
  have hco : IsPreconnected ({ r }ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
        (by rw [Complex.rank_real_complex]; norm_num) r).isPreconnected
  have h1 : ({ r }ᶜ : Set ℂ) ⊆ W :=
    by
    refine
      hco.subset_of_closure_inter_subset hWo
        ⟨b, fun e => hrW (by rw [← mem_singleton_iff.1 e]; exact hbW), hbW⟩ ?_
    rintro x ⟨h2, h3⟩
    by_contra h4
    exact h3 (hf ⟨h2, by rwa [hWo.interior_eq]⟩)
  have h2 : rayG Φ t 1 ∈ W :=
    h1 fun e => Crossing.rayG_notMem hΦ t one_pos (by rw [mem_singleton_iff.1 e]; exact hr)
  exact Crossing.rayG_notMem hΦ t one_pos (h _ h2)

/-- **The set `To` is in the wake.** -/
theorem mem_WP (I : Itf Φ Y R) (P : Pair n t t') (l1 : PLands Φ t r) (h : c ∈ To Y n t t') :
    c ∈ WP Φ t t' r ∧ WP Φ t t' r ⊆ To Y n t t' ∪ Pb Y n t t' :=
  by
  obtain ⟨r', hrM, h1, h2, -, h3, -, h5⟩ := WakeD.core I.boe I.ext I.dh I.jan P h
  obtain rfl : r' = r := tendsto_nhds_unique h1 l1
  obtain ⟨w, hw, hwM⟩ := exists_ext hrM h1 h2 I.ext h3
  obtain ⟨τ, g, hg, rfl⟩ := WakeD.exists_param I.ext hwM
  have h6 : rayG Φ τ g ∈ To Y n t t' := (h5 hw).resolve_right fun h => hwM h.1
  obtain ⟨m, hm⟩ := WakeD.to_angle I.boe I.ext I.dh I.jan P hg h6
  have h7 := ray_WP I.ext hrM P.lt (by linarith [P.pos, P.lt_one]) hm hg
  rw [(WakeD.param_ex I.ext).add _ _ hg] at h7
  have e : WP Φ t t' r' = connectedComponentIn (cut Φ t t' r')ᶜ c :=
    (connectedComponentIn_eq h7).trans (connectedComponentIn_eq hw).symm
  rw [e]
  exact ⟨mem_connectedComponentIn h3, h5⟩

/-- the perturbed parameters are in the wake -/
theorem gate_WP (I : Itf Φ Y R) (D : IsCycle c p y l) (hl : IsPrimitiveRoot l q)
    (hq : 0 < q) (C : Crit (R c) (fill c) (f c) (p * q) c y t t') (l1 : PLands Φ t c) :
    ∀ᶠ x in RootP.Lf c y p q,
      x.1 ∈ To Y (p * q) t t' ∧
        Lands (dyr Y) x.1 t x.2 ∧ Lands (dyr Y) x.1 t' x.2 ∧ x.1 ∈ WP Φ t t' c :=
  by
  have hc := mem_M I.flower D hl hq
  obtain ⟨a, ha, hO⟩ :=
    I.flower.leauFatou.nondeg D.pos hq D.per hl (D.hasDerivAt (hl.ne_zero hq.ne') (D.mem 0))
  obtain ⟨-, F⟩ :=
    RootP.fam D.pos hq D.fix (by rw [D.mult, hl.pow_eq_one])
      (fun j hj hjq => by rw [D.mult]; exact hl.pow_ne_one_of_pos_of_lt hj.ne' hjq) ha hO
  have hn : 0 < p * q := Nat.mul_pos D.pos hq
  filter_upwards [RootP.gate I.boe F hn C.per (def_conn I.boe (Gr_eq_zero hc) t)
      ((lands_M I.boe I.eq hc).2 C.land),
    RootP.gate I.boe F hn C.per' (def_conn I.boe (Gr_eq_zero hc) t')
      ((lands_M I.boe I.eq hc).2 C.land'),
    F.pos] with x h1 h2 h3
  have hT : x.1 ∈ To Y (p * q) t t' :=
    by
    refine ⟨h1.1, h2.1, x.2, h1.2, h2.2, ?_⟩
    have h4 := Complex.re_le_norm (deriv (f x.1)^[p * q] x.2)
    have h5 : (RootP.Ms (p * q) x).re = (deriv (f x.1)^[p * q] x.2).re - 1 := by
      rw [RootP.Ms, Complex.sub_re, Complex.one_re]
    linarith [h3.1]
  exact
    ⟨hT, h1.2, h2.2, (mem_WP I (WakeD.pair_of I.jan I.rays I.boe I.eq I.land hc C) l1 hT).1⟩

/-- a function with derivative `-1/q` at `1` and value `0`: the sector -/
lemma sector_of_deriv {h : ℂ → ℂ} (hq : 0 < q) (h1 : h 1 = 0)
    (hd : HasDerivAt h (-1 / q) 1) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, 0 < (h (1 - τ)).re ∧ |(h (1 - τ)).im| ≤ (h (1 - τ)).re / 20 :=
  by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have h2 := (hasDerivAt_iff_isLittleO.1 hd).bound (c := 1 / (40 * q)) (by positivity)
  have ht : Tendsto (fun τ : ℝ => (1 : ℂ) - τ) (𝓝[>] 0) (𝓝 1) :=
    by
    have : Continuous fun τ : ℝ => (1 : ℂ) - τ := by fun_prop
    have := this.tendsto 0; rw [Complex.ofReal_zero, sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [ht.eventually h2, self_mem_nhdsWithin] with τ h3 hτ
  have hτ : 0 < τ := hτ
  have e :
    h (1 - τ) - h 1 - ((1 : ℂ) - τ - 1) • (-1 / (q : ℂ)) = h (1 - τ) - ((τ / q : ℝ) : ℂ) :=
    by rw [h1, smul_eq_mul]; push_cast; ring
  rw [e, show (1 : ℂ) - τ - 1 = ((-τ : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_eq_abs, abs_neg, abs_of_pos hτ] at h3
  have h4 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h3)).1
  have h5 := (Complex.abs_im_le_norm _).trans h3
  rw [Complex.sub_re, Complex.ofReal_re] at h4
  rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at h5
  have e2 : 1 / (40 * (q : ℝ)) * τ = τ / q / 40 := by field_simp
  rw [e2] at h4 h5
  have h6 : 0 < τ / q := by positivity
  exact ⟨by linarith, by linarith⟩

/-- the sheet of the cycle through a parabolic parameter with multiplier `≠ 1` -/
lemma exists_sheet (hU : Cusp.Uniformization) (hS : Near.Schottky) (hDH : Quad.Charts)
    (D : IsCycle c p y l) (h1 : ‖l‖ = 1) (h2 : l ≠ 1) :
    ∃ Ψ : ℂ → ℂ, Ψ l = c ∧ AnalyticAt ℂ Ψ l ∧ deriv Ψ l ≠ 0 ∧ Good Ψ p l :=
  by
  have : NeZero p := ⟨D.pos.ne'⟩
  have hδ : 0 < ‖l - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h2)
  obtain ⟨ρ, hρ⟩ :=
    exists_rad_nine (Crit.prop26 hU) (Crit.cor42 hU hS) (Crit.prop44 hU hS) (Crit.prop51 hU)
      (Crit.prop52 hU) _ hδ
  obtain ⟨B, -, hB, -⟩ := cycle_of_isCycle D
  have hl : l ∈ ball l ρ := mem_ball_self hρ.pos
  obtain ⟨Ψ, h3, h4⟩ := (prop_9_2 hDH hρ p h1 le_rfl).1 c B (by rw [hB]; exact hl)
  rw [hB] at h4
  have han : AnalyticAt ℂ Ψ l := h3.diff.analyticAt (isOpen_ball.mem_nhds hl)
  refine
    ⟨Ψ, h4, han, Koebe.deriv_ne_zero_of_injOn isOpen_ball h3.diff h3.inj hl,
      good_of_frequently han h2 (Eventually.frequently ?_)⟩
  filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hl)] with x hx
  obtain ⟨B, hB⟩ := h3.mult x hx
  have := isCycle_of_cycle B 0; rw [hB] at this; exact ⟨_, this⟩

/-- **The attached component near its root**: for the multipliers `1 - τ` the parameter is in the
family `RootP.Lf`. -/
theorem attached_near (hF : RootMap.Flower) (hU : Cusp.Uniformization) (hS : Near.Schottky)
    (hDH : Quad.Charts) [NeZero (p * q)] (D : IsCycle c p y l) (hl : IsPrimitiveRoot l q)
    (hq : 2 ≤ q) {ψ : ℂ → ℂ} (A : Attached p q c ψ) :
    ∃ x : ℝ → ℂ × ℂ, Tendsto x (𝓝[>] 0) (RootP.Lf c y p q) ∧ ∀ᶠ τ : ℝ in 𝓝[>] 0, (x τ).1 ∈ ψ ''
        ball 0 1 := by
  have hq0 : 0 < q := by omega
  have hl0 : l ≠ 0 := hl.ne_zero hq0.ne'
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  obtain ⟨Ψ, e1, hΨ, hdΨ, hG⟩ := exists_sheet hU hS hDH D (hl.norm'_eq_one hq0.ne')
      (hl.ne_one (by omega))
  obtain ⟨α, ζ, m, N⟩ := hF.leauFatou.newCycle hq hl hΨ hG
  obtain ⟨g, hg, hg1, hdg, hgm, hmg⟩ := N.exists_inv hq0 hl
  have hA : Attached p q (Ψ l) ψ := by rw [e1]; exact A
  have hgerm := N.germ hF.leauFatou hq hl hΨ hdΨ hg hg1 hgm hmg hA
  have hgt : Tendsto g (𝓝 1) (𝓝 l) := by have := hg.continuousAt.tendsto; rwa [hg1] at this
  -- the point of the cycle at `c`
  have C0 : IsCycle c p (α l) l := by have := N.α_cyc.self_of_nhds; rwa [e1] at this
  obtain ⟨i, hi⟩ := RootMap.oneCycle hF c (α l) l p q C0 hq0 hl y p D.pos D.fix (by rw [D.mult,
      hl.norm'_eq_one hq0.ne'])
  let x : ℝ → ℂ × ℂ := fun τ => (Ψ (g (1 - τ)), (f (Ψ (g (1 - τ))))^[i] (α (g (1 - τ))))
  have ht : Tendsto (fun τ : ℝ => (1 : ℂ) - τ) (𝓝[>] 0) (𝓝 1) := by
    have : Continuous fun τ : ℝ => (1 : ℂ) - τ := by fun_prop
    have := this.tendsto 0; rw [Complex.ofReal_zero, sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hcyc : ∀ᶠ τ : ℝ in 𝓝[>] 0, IsCycle (x τ).1 p (x τ).2 (g (1 - τ)) := (ht.eventually
      (hgt.eventually N.α_cyc)).mono fun τ h => isCycle_shift h i
  refine ⟨x, tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩, ?_⟩
  · have h1 : Tendsto (fun τ : ℝ => Ψ (g (1 - τ))) (𝓝[>] 0) (𝓝 c) :=
      by rw [← e1]; exact (hΨ.continuousAt.tendsto.comp hgt).comp ht
    have h2 : Tendsto (fun τ : ℝ => α (g (1 - τ))) (𝓝[>] 0) (𝓝 (α l)) :=
        (N.α_an.continuousAt.tendsto.comp hgt).comp ht
    refine h1.prodMk_nhds ?_
    have h3 := ((contDiff_iter i).continuous.tendsto (c, α l)).comp (h1.prodMk_nhds h2)
    simp only at h3
    rw [← hi] at h3; exact h3
  · have hd : HasDerivAt (fun u => g u ^ q - 1) (-1 / q) 1 := by
      refine ((hdg.pow q).sub_const 1).congr_deriv ?_
      rw [hg1]
      have h1 : l ^ (q - 1) * l = 1 := by rw [← pow_succ, Nat.sub_add_cancel hq0, hl.pow_eq_one]
      field_simp
      linear_combination -h1
    filter_upwards [hcyc, sector_of_deriv (h := fun u => g u ^ q - 1) hq0 (by simp only [hg1]; rw
        [hl.pow_eq_one, sub_self]) hd] with τ h1 h2
    have e2 : RootP.Ms (p * q) (x τ) = g (1 - τ) ^ q - 1 := by rw [RootP.Ms, RootP.mult_pow
        h1.fix, h1.mult]
    refine ⟨h1.fix, ?_⟩
    rw [e2]; exact h2
  · filter_upwards [ht.eventually hgerm, Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with τ h1 h2
    have h3 : (1 : ℂ) - τ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, show (1 : ℂ) - τ = ((1 - τ : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [h2.1, h2.2]
    exact ⟨_, h3, h1 h3⟩

/-- a parameter with an attracting cycle is in `M` -/
lemma mem_M_of_attr (hRM : Ident.RiemannMapping) {b w m : ℂ} {n : ℕ} (h : IsCycle b n w m)
    (hm : ‖m‖ < 1) : b ∈ M :=
  by
  obtain ⟨i, -, hi⟩ := CoverFacts.exists_crit hRM h.pos h.fix (by rw [h.mult]; exact hm)
  exact Btt.mem_M_of_Gr (interior_subset (CoverFacts.cp_sub hi) :)

/-- **[Mil00b, Lemma 6.1]**: the field `inside` of `Orbit.Mil00bL` -/
theorem Itf.mil_inside (I : Itf Φ Y R) (hU : Cusp.Uniformization) (hS : Near.Schottky)
    (hDH : Quad.Charts) [NeZero (p * q)] (S : SatPar c p q z a) (A : CharArc R c z t t') : ∀ ψ,
    Attached p q c ψ → ψ '' ball 0 1 ⊆ WP Φ t t' c := by
  intro ψ hA
  have hq := S.two_le
  have hq0 : 0 < q := by omega
  have hl := satPar_prim S
  have hc := mem_M I.flower S.cyc hl hq0
  obtain ⟨j, C, -⟩ := I.crit S.cyc hl hq0 A
  obtain ⟨l1, l2⟩ := I.mil_land S A
  have D := isCycle_shift S.cyc j
  obtain ⟨x, hx, hxψ⟩ := attached_near I.flower hU hS hDH D hl hq hA
  obtain ⟨τ, h1, h2⟩ := ((hx.eventually (gate_WP I D hl hq0 C l1)).and hxψ).exists
  have hcyc : ∀ b ∈ ψ '' ball 0 1, ∃ w m, IsCycle b (p * q) w m ∧ ‖m‖ < 1 := chart_sub hA.chart
  -- the component does not meet the two rays or the root
  have hsub : ψ '' ball 0 1 ⊆ (cut Φ t t' c)ᶜ := fun b hb h => by
    obtain ⟨w, m, hw, hm⟩ := hcyc b hb
    have hbM : b ∈ M := mem_M_of_attr I.riem hw hm
    rcases h with (⟨v, hv, e⟩ | ⟨v, hv, e⟩) | e
    · exact Crossing.rayG_notMem I.ext t hv (by rw [e]; exact hbM)
    · exact Crossing.rayG_notMem I.ext t' hv (by rw [e]; exact hbM)
    · rw [mem_singleton_iff.1 e] at hw
      obtain ⟨i, hi⟩ := RootMap.oneCycle I.flower c z _ p q S.cyc hq0 hl w (p * q) (NeZero.pos _)
          hw.fix (by rw [hw.mult]; exact hm.le)
      have h3 := (mult_one (isCycle_shift S.cyc i) hl).2
      rw [← hi, hw.mult] at h3
      rw [h3, norm_one] at hm; exact lt_irrefl _ hm
  have hcon : IsPreconnected (ψ '' ball 0 1) := (convex_ball (0 : ℂ) 1).isPreconnected.image _
      hA.chart.diff.continuousOn
  have h3 := hcon.subset_connectedComponentIn h2 hsub
  rwa [WP, connectedComponentIn_eq h1.2.2.2]

end MLC.MilS
