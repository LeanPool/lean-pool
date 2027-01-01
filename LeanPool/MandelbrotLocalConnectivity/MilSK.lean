/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.MilSJ
public import LeanPool.MandelbrotLocalConnectivity.MilSC
public import LeanPool.MandelbrotLocalConnectivity.MilSD
public import LeanPool.MandelbrotLocalConnectivity.MilSE

/-!
# The repelling orbit over the wake: `ParamFacts.Mil00bOrbit` is a theorem

[Mil00b, Theorem 1.2, Section 9 and Corollary 9.2], for a satellite portrait `t, t'` with the root
`r` and the wake `W`.
* `Rd.sub_To`: for every parameter in `W` the dynamic rays `t`, `t'` land together at a repelling
  point. By `WakeD.core` there could be isolated exceptions in `M`, with a landing point of
  multiplier `1`; they are excluded by the maximum principle for the multiplier (`RootP.iso`);
* `land_fn`: the landing point `v c` is a holomorphic function on `W`;
* `Rd.near_root`: near `r`, `v` is the holomorphic continuation of the parabolic point `y`. This
  is so for some parameters near `r` (`gate_WP`), and near `r` the wake is connected
  (`near_conn`), so the identity theorem applies;
* `Rd.period`: the period of `v c` is `p`, by the identity theorem again;
* `rays_at`: the rays that land on the orbit are the images of the ray `t` under doubling, by
  [Mil00b, Lemma 2.7] (`cases_of`), at `r` as well as in `W ∩ M`;
* `Itf.mil_orbit`: `ParamFacts.Mil00bOrbit`.
-/

@[expose] public section

open Set Filter Topology Metric

namespace MLC.MilS
open MLC.FinOrb MLC.RecordWire MLC.DynR MLC.StarRot MLC.LitRen MLC.ParamFacts MLC.SatRoot MLC.WakeD
open MLC.Crossing (rayG cut)
open MLC.Pseudo (Lands)
open MLC.Prim (fill)
open MLC.Fib (PLands)

variable {Φ : ℂ → ℂ} {Y : ℂ → ℂ → ℂ} {R : ℂ → ℝ → ℝ → ℂ} {c c₀ r y w z l : ℂ} {n p q a : ℕ}
  {s t t' : ℝ}

/-! ### Local uniqueness of periodic points -/

lemma loc_uniq (hd : deriv (f c₀)^[n] w ≠ 1) :
    ∃ ρ > 0,
      ∀ c ∈ ball c₀ ρ,
        ∀ z ∈ ball w ρ, ∀ z' ∈ ball w ρ, (f c)^[n] z = z → (f c)^[n] z' = z' → z = z' :=
  by
  have h0 : 0 < ‖deriv (f c₀)^[n] w - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hd)
  obtain ⟨ρ, hρ, h⟩ :=
    lower (F := fun x : ℂ × ℂ => (f x.1)^[n] x.2 - x.2) (c₀ := c₀) (w := w)
      ((iter_an n (c₀, w)).sub analyticAt_snd) ((iter_hd n c₀ w).sub (hasDerivAt_id w))
      (half_lt_self h0)
  refine ⟨ρ, hρ, fun c hc z hz z' hz' e e' => ?_⟩
  have h1 := h c hc z hz z' hz'
  simp only [e, e', sub_self, norm_zero] at h1
  exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm (by nlinarith) (norm_nonneg _)))

lemma loc_eq {u v : ℂ → ℂ} (hu : ContinuousAt u c₀) (hv : ContinuousAt v c₀)
    (e : u c₀ = v c₀) (hd : deriv (f c₀)^[n] (v c₀) ≠ 1)
    (h1 : ∀ᶠ c in 𝓝 c₀, (f c)^[n] (u c) = u c) (h2 : ∀ᶠ c in 𝓝 c₀, (f c)^[n] (v c) = v c) :
    u =ᶠ[𝓝 c₀] v := by
  obtain ⟨ρ, hρ, h⟩ := loc_uniq hd
  filter_upwards [ball_mem_nhds c₀ hρ,
    hu.preimage_mem_nhds (by rw [e]; exact ball_mem_nhds _ hρ),
    hv.preimage_mem_nhds (ball_mem_nhds _ hρ), h1, h2] with c a1 a2 a3 a4 a5 using
    h c a1 _ a2 _ a3 a4 a5

lemma iter_comp_an (k : ℕ) {v : ℂ → ℂ} (hv : AnalyticAt ℂ v c₀) :
    AnalyticAt ℂ (fun c => (f c)^[k] (v c)) c₀ :=
  (iter_an k (c₀, v c₀)).comp₂ (f := fun c => c) (g := v) analyticAt_id hv

/-! ### The landing point as a function -/

theorem land_fn (hY : Boe Y) (P : Pair n t t') :
    ∃ v : ℂ → ℂ,
      ∀ c ∈ To Y n t t',
        Lands (dyr Y) c t (v c) ∧
          (f c)^[n] (v c) = v c ∧ 1 < ‖deriv (f c)^[n] (v c)‖ ∧ AnalyticAt ℂ v c :=
  by
  classical
  let v : ℂ → ℂ := fun b => if h : ∃ w, Lands (dyr Y) b t w then h.choose else 0
  have hv : ∀ {b w}, Lands (dyr Y) b t w → v b = w := fun {b w} h =>
    by
    have h1 : ∃ w, Lands (dyr Y) b t w := ⟨w, h⟩
    simp only [v]; rw [dite_eq_left h1]; exact tendsto_nhds_unique h1.choose_spec h
  refine ⟨v, fun c hc => ?_⟩
  obtain ⟨D, -, w, h1, -, h2⟩ := hc
  obtain ⟨u, hu, hu0, hev, -⟩ := stab_per hY P.hn P.per D h1 h2
  have e := hv h1
  exact
    ⟨by rw [e]; exact h1, by rw [e]; exact lands_fix D P.per h1, by rw [e]; exact h2,
      hu.congr (hev.mono fun x hx => (hv hx.2.2.2).symm)⟩

lemma to_symm : To Y n t t' = To Y n t' t := by
  ext c; constructor <;> rintro ⟨h1, h2, w, h3, h4, h5⟩ <;> exact ⟨h2, h1, w, h4, h3, h5⟩

/--
**No isolated exception**: a parameter for which a ray lands at a point of multiplier `1` has no
punctured neighborhood in `To`.
-/
theorem no_iso (I : Itf Φ Y R) (hc : c ∈ M) (hn : 0 < n) (hs : PerAng n s)
    (hT : ∀ᶠ b in 𝓝[≠] c, b ∈ To Y n s t') (hw : Lands (dyr Y) c s w) (h1 : (f c)^[n] w = w)
    (h2 : deriv (f c)^[n] w = 1) : False :=
  by
  obtain ⟨p, q, l, D, hq, hl⟩ := cyc_of_one hn h1 h2
  have e : p * q = n :=
    perAng_unique (Nat.mul_pos D.pos hq) hn
      (I.period D hl hq ((lands_M I.boe I.eq hc).1 hw)) hs
  subst e
  obtain ⟨a, ha, hO⟩ :=
    I.flower.leauFatou.nondeg D.pos hq D.per hl (D.hasDerivAt (hl.ne_zero hq.ne') (D.mem 0))
  obtain ⟨hne, F⟩ :=
    RootP.fam D.pos hq D.fix (by rw [D.mult, hl.pow_eq_one])
      (fun j hj hjq => by rw [D.mult]; exact hl.pow_ne_one_of_pos_of_lt hj.ne' hjq) ha hO
  have hg := RootP.gate I.boe F hn hs.1 (def_conn I.boe (Gr_eq_zero hc) s) hw
  obtain ⟨ε, hε, h3⟩ := Metric.mem_nhdsWithin_iff.1 hT
  have hfst : Tendsto Prod.fst (RootP.Lf c w p q) (𝓝 c) :=
    (continuousAt_fst (p := (c, w))).tendsto.mono_left F.le
  refine
    RootP.iso I.boe hn hs.1 hε (t' := t') (fun b hb => h3 ⟨hb.1, hb.2⟩) (l :=
      RootP.Lf c w p q) (tendsto_nhdsWithin_iff.2 ⟨hfst, ?_⟩) (hg.mono fun x hx => hx.2) ?_
  · filter_upwards [hg, F.pos] with x h4 h5 e
    have e : x.1 = c := e
    have h6 := h4.2
    rw [e] at h6
    have h7 : x = (c, w) := Prod.ext e (tendsto_nhds_unique h6 hw)
    rw [h7, RootP.Ms, h2, sub_self] at h5
    exact lt_irrefl _ h5.1
  · have h4 :=
      ((RootP.ms_an (p * q) (c, w)).continuousAt.tendsto.mono_left F.le).add_const 1
    simp only [RootP.Ms, sub_add_cancel] at h4
    rwa [h2] at h4

/-! ### The rays at the orbit -/

/-- **The rays that land on the orbit of `v`** -/
theorem rays_at (I : Itf Φ Y R) (hc : c ∈ M) (hp : 0 < p) (hq : 2 ≤ q) {v : ℂ}
    (hv : Function.minimalPeriod (f c) v = p) (ht : PerAng (p * q) t) (hl : Lands R c t v)
    (k : ℕ) (θ : ℝ) :
    Lands R c θ ((f c)^[k] v) ↔ ∃ (i : ℕ) (m : ℤ), θ = 2 ^ (p * i + k) * t + m :=
  by
  have X := I.dyn hc
  have hfix : (f c)^[p] v = v := by rw [← hv]; exact Function.iterate_minimalPeriod
  have hpi : ∀ i u : ℕ, (f c)^[p * i + u] v = (f c)^[u] v := fun i u => by
    rw [add_comm, Function.iterate_add_apply, Function.iterate_mul,
      Function.iterate_fixed hfix]
  constructor
  · intro h
    have hn : 0 < p * q := by positivity
    have hk : Function.minimalPeriod (f c) ((f c)^[k] v) = p := by
      rw [← hv]; exact Function.minimalPeriod_apply_iterate ⟨p, hp, hfix⟩ k
    have h0 : PerAng (p * q) (2 ^ k * t) := orb_per hn ht ⟨k, 0, by simp⟩
    rcases
      cases_of I.jan I.rays I.boe I.eq I.land c hc _ p (2 ^ k * t) hp hk ⟨p * q, hn, h0⟩
        (X.ld_iter hl k) with
      ⟨h1, -⟩ | h1
    · obtain ⟨m, hm⟩ := h1 _ (X.ld_iter hl k)
      exact absurd hm (h0.2 p hp (by nlinarith) m)
    · obtain ⟨j, m, rfl⟩ := h1 θ h
      have h4 : Lands R c (2 ^ j * (2 ^ k * t)) ((f c)^[k] v) := by
        have := X.ld_add (-m) h
        rwa [show 2 ^ j * (2 ^ k * t) + (m : ℝ) + ((-m : ℤ) : ℝ) = 2 ^ j * (2 ^ k * t) by
            push_cast; ring] at
          this
      have h5 : (f c)^[j] ((f c)^[k] v) = (f c)^[k] v :=
        tendsto_nhds_unique (X.ld_iter (X.ld_iter hl k) j) h4
      obtain ⟨i, rfl⟩ : p ∣ j := by rw [← hk]; exact Function.IsPeriodicPt.minimalPeriod_dvd h5
      exact ⟨i, m, by rw [pow_add]; ring⟩
  · rintro ⟨i, m, rfl⟩
    have := X.ld_iter hl (p * i + k)
    rw [hpi] at this
    exact X.ld_add m this

/-! ### The wake -/

/-- the root of a satellite portrait with its critical value sector -/
structure Rd (Φ : ℂ → ℂ) (R : ℂ → ℝ → ℝ → ℂ) (r y l : ℂ) (p q : ℕ) (t t' : ℝ) : Prop where
  D : IsCycle r p y l
  prim : IsPrimitiveRoot l q
  two : 2 ≤ q
  C : Crit (R r) (fill r) (f r) (p * q) r y t t'
  l1 : PLands Φ t r
  l2 : PLands Φ t' r

namespace Rd
variable (S : Rd Φ R r y l p q t t') (I : Itf Φ Y R)
include S I

lemma mem : r ∈ M := mem_M I.flower S.D S.prim (by have := S.two; omega)

lemma pair : Pair (p * q) t t' := pair_of I.jan I.rays I.boe I.eq I.land (S.mem I) S.C

lemma opn : IsOpen (WP Φ t t' r) :=
  (Crossing.isClosed_cut I.ext S.l1 S.l2).isOpen_compl.connectedComponentIn

lemma per : PerAng (p * q) t ∧ PerAng (p * q) t' :=
  ⟨I.period S.D S.prim (by have := S.two; omega) S.C.land,
    I.period S.D S.prim (by have := S.two; omega) S.C.land'⟩

/--
parameters in the wake near the root, for which the landing point is near `y` and has the period `p`
-/
lemma gate_ex {U : Set (ℂ × ℂ)} (hU : U ∈ 𝓝 (r, y)) :
    ∃ x ∈ U,
      (f x.1)^[p] x.2 = x.2 ∧
        x.1 ∈ To Y (p * q) t t' ∧ Lands (dyr Y) x.1 t x.2 ∧ x.1 ∈ WP Φ t t' r :=
  by
  have hq : 0 < q := by have := S.two; omega
  have D := S.D; have hl := S.prim
  obtain ⟨a, ha, hO⟩ :=
    I.flower.leauFatou.nondeg D.pos hq D.per hl (D.hasDerivAt (hl.ne_zero hq.ne') (D.mem 0))
  obtain ⟨hne, F⟩ :=
    RootP.fam D.pos hq D.fix (by rw [D.mult, hl.pow_eq_one])
      (fun j hj hjq => by rw [D.mult]; exact hl.pow_ne_one_of_pos_of_lt hj.ne' hjq) ha hO
  have h1 : ∀ᶠ x in RootP.Lf r y p q, (f x.1)^[p] x.2 = x.2 :=
    by
    have h :
      ∀ᶠ x in
        𝓟
          {x : ℂ × ℂ |
            (f x.1)^[p] x.2 = x.2 ∧
              0 < (RootP.Ms (p * q) x).re ∧
                |(RootP.Ms (p * q) x).im| ≤ (RootP.Ms (p * q) x).re / 20},
        (f x.1)^[p] x.2 = x.2 :=
      eventually_principal.2 fun x hx => hx.1
    exact h.filter_mono inf_le_right
  have h0 : ∀ᶠ x in RootP.Lf r y p q, x ∈ U := F.le hU
  obtain ⟨x, h2, h3, h4⟩ :=
    (Filter.Eventually.and h0 (h1.and (gate_WP I D hl hq S.C S.l1))).exists
  exact ⟨x, h2, h3, h4.1, h4.2.1, h4.2.2.2⟩

/-- **[Mil00b, Theorem 1.2]**: in the wake the two rays land together at a repelling point.
-/
theorem sub_To : WP Φ t t' r ⊆ To Y (p * q) t t' :=
  by
  have P := S.pair I
  obtain ⟨x, -, -, h1, -, -⟩ := S.gate_ex I univ_mem
  have h2 := (mem_WP I P S.l1 h1).2
  intro c hc
  refine (h2 hc).resolve_right fun h3 => ?_
  have hT : ∀ᶠ b in 𝓝[≠] c, b ∈ To Y (p * q) t t' :=
    by
    have h4 : (Pb Y (p * q) t t' \ { c })ᶜ ∈ 𝓝 c :=
      ((pb_finite P.hn).sdiff.isClosed.isOpen_compl).mem_nhds fun h => h.2 rfl
    filter_upwards [nhdsWithin_le_nhds h4, nhdsWithin_le_nhds ((S.opn I).mem_nhds hc),
      self_mem_nhdsWithin] with b h5 h6 h7
    exact (h2 h6).resolve_right fun h => h5 ⟨h, h7⟩
  obtain ⟨hcM, w, h5 | h5, h6, h7⟩ := h3
  · exact no_iso I hcM P.hn (S.per I).1 hT h5 h6 h7
  · rw [to_symm] at hT
    exact no_iso I hcM P.hn (S.per I).2 hT h5 h6 h7

omit I in
/-- the continuation of the parabolic point -/
lemma cont : ∃ γ : ℂ → ℂ, AnalyticAt ℂ γ r ∧ γ r = y ∧ ∀ᶠ c in 𝓝 r, (f c)^[p] (γ c) = γ c :=
  by
  have D := S.D
  have h1 : deriv (f r)^[p] y ≠ 1 := by rw [D.mult]; exact S.prim.ne_one (by have := S.two; omega)
  obtain ⟨g, g1, g2⟩ :=
    imp (F := fun x : ℂ × ℂ => (f x.1)^[p] x.2 - x.2) (c₀ := r) (w := y)
      ((iter_an p (r, y)).sub analyticAt_snd) ((iter_hd p r y).sub (hasDerivAt_id y))
      (sub_ne_zero.2 h1)
  have hfix := D.fix
  simp only [hfix, sub_self] at g1 g2
  have hline : ContinuousAt (fun c : ℂ => (c, (0 : ℂ))) r := by fun_prop
  refine
    ⟨fun c => g (c, 0), ?_, g1, (hline.eventually g2).mono fun c hc => sub_eq_zero.1 hc.2⟩
  exact
    g2.self_of_nhds.1.comp₂ (f := fun c => c) (g := fun _ => (0 : ℂ)) analyticAt_id
      analyticAt_const

/-- **The landing point near the root** is the continuation of the parabolic point. -/
theorem near_root {v γ : ℂ → ℂ}
    (hv :
      ∀ c ∈ WP Φ t t' r,
        Lands (dyr Y) c t (v c) ∧
          (f c)^[p * q] (v c) = v c ∧ 1 < ‖deriv (f c)^[p * q] (v c)‖ ∧ AnalyticAt ℂ v c)
    (hγ : AnalyticAt ℂ γ r) (hγ0 : γ r = y) (hγp : ∀ᶠ c in 𝓝 r, (f c)^[p] (γ c) = γ c) :
    ∀ᶠ c in 𝓝 r, c ∈ WP Φ t t' r → v c = γ c :=
  by
  have D := S.D
  have hcl := Crossing.isClosed_cut I.ext S.l1 S.l2
  have h1 : deriv (f r)^[p] y ≠ 1 := by rw [D.mult]; exact S.prim.ne_one (by have := S.two; omega)
  obtain ⟨ρ, hρ, hu⟩ := loc_uniq h1
  have k1 : ∀ᶠ c in 𝓝 r, c ∈ ball r ρ := ball_mem_nhds r hρ
  have k2 : ∀ᶠ c in 𝓝 r, γ c ∈ ball y ρ :=
    hγ.continuousAt.preimage_mem_nhds (by rw [hγ0]; exact ball_mem_nhds y hρ)
  obtain ⟨ε, hε, h2⟩ :=
    Metric.eventually_nhds_iff_ball.1
      (hγp.and (hγ.eventually_analyticAt.and (Filter.Eventually.and k1 k2)))
  obtain ⟨δ, hδ, -, h3⟩ := near_conn I.ext (S.mem I) S.l1 S.l2 (rayG Φ ((t + t') / 2) 1) hε
  obtain ⟨x, ⟨x1, x2⟩, x3, -, x4, x5⟩ :=
    S.gate_ex I (prod_mem_nhds (ball_mem_nhds r (lt_min hδ hε)) (ball_mem_nhds y hρ))
  have x1δ : x.1 ∈ ball r δ := ball_subset_ball (min_le_left _ _) x1
  have x1ε : x.1 ∈ ball r ε := ball_subset_ball (min_le_right _ _) x1
  obtain ⟨g1, g2, g3, g4⟩ := h2 x.1 x1ε
  obtain ⟨v1, v2, v3, v4⟩ := hv x.1 x5
  have e1 : v x.1 = x.2 := tendsto_nhds_unique v1 x4
  have e2 : v x.1 = γ x.1 := by rw [e1]; exact hu x.1 g3 _ x2 _ g4 x3 g1
  have hxc : x.1 ∉ cut Φ t t' r := connectedComponentIn_subset _ _ x5
  set K := connectedComponentIn (ball r ε \ cut Φ t t' r) x.1 with hK
  have hKo : IsOpen K := (isOpen_ball.sdiff hcl).connectedComponentIn
  have hxK : x.1 ∈ K := mem_connectedComponentIn ⟨x1ε, hxc⟩
  have hKs : K ⊆ ball r ε \ cut Φ t t' r := connectedComponentIn_subset _ _
  have hKW : K ⊆ WP Φ t t' r :=
    by
    rw [WP, connectedComponentIn_eq x5]
    exact
      isPreconnected_connectedComponentIn.subset_connectedComponentIn hxK fun c hc =>
        (hKs hc).2
  have hit : ∀ {c}, (f c)^[p] (γ c) = γ c → (f c)^[p * q] (γ c) = γ c := fun h => by
    rw [Function.iterate_mul]; exact Function.iterate_fixed h q
  have h5 : v =ᶠ[𝓝 x.1] γ :=
    by
    refine
      loc_eq (n := p * q) v4.continuousAt g2.continuousAt e2
        (by rw [← e2]; intro h; rw [h, norm_one] at v3; exact lt_irrefl _ v3) ?_ ?_
    · filter_upwards [(S.opn I).mem_nhds x5] with c hc using (hv c hc).2.1
    · filter_upwards [isOpen_ball.mem_nhds x1ε] with c hc using hit (h2 c hc).1
  have h6 : EqOn v γ K :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun c hc => (hv c (hKW hc)).2.2.2)
      (fun c hc => (h2 c (hKs hc).1).2.1) isPreconnected_connectedComponentIn hxK h5
  filter_upwards [ball_mem_nhds r hδ] with c hc hcW using h6 (h3 x.1 ⟨x5, x1δ⟩ c ⟨hcW, hc⟩)

/-- the root is in the closure of the wake -/
lemma exists_near {U : Set ℂ} (hU : U ∈ 𝓝 r) : ∃ c ∈ U, c ∈ WP Φ t t' r := by
  obtain ⟨x, h1, -, -, -, h2⟩ := S.gate_ex I (continuousAt_fst.preimage_mem_nhds hU)
  exact ⟨x.1, h1, h2⟩

/-- a holomorphic identity on the wake that holds near the root -/
lemma ident {g : ℂ → ℂ} (hg : ∀ c ∈ WP Φ t t' r, AnalyticAt ℂ g c)
    (h : ∀ᶠ c in 𝓝 r, c ∈ WP Φ t t' r → g c = 0) : ∀ c ∈ WP Φ t t' r, g c = 0 :=
  by
  obtain ⟨c, h1, h2⟩ := S.exists_near I h.eventually_nhds
  refine fun b hb =>
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero hg
      isPreconnected_connectedComponentIn h2 ?_ hb
  filter_upwards [h1, (S.opn I).mem_nhds h2] with x h3 h4 using h3 h4

/-- **The orbit has the exact period `p` over the whole wake.** -/
theorem period {v : ℂ → ℂ} (hv : ∀ c ∈ WP Φ t t' r, Lands (dyr Y) c t (v c) ∧ (f c)^[p * q] (v c)
    = v c ∧ 1 < ‖deriv (f c)^[p * q] (v c)‖ ∧ AnalyticAt ℂ v c) :
    ∀ c ∈ WP Φ t t' r, Function.minimalPeriod (f c) (v c) = p ∧ 1 < ‖deriv (f c)^[p] (v c)‖ := by
  have D := S.D
  obtain ⟨γ, hγ, hγ0, hγp⟩ := S.cont
  have hn := S.near_root I hv hγ hγ0 hγp
  have hfix : ∀ c ∈ WP Φ t t' r, (f c)^[p] (v c) = v c := fun c hc => sub_eq_zero.1 (S.ident I (g
      := fun c => (f c)^[p] (v c) - v c) (fun c hc => (iter_comp_an p (hv c hc).2.2.2).sub (hv c
      hc).2.2.2) (by
    filter_upwards [hn, hγp] with c h1 h2 h3; rw [h1 h3, h2, sub_self]) c hc)
  have hm : ∀ c ∈ WP Φ t t' r, 1 < ‖deriv (f c)^[p] (v c)‖ := fun c hc => by
    have h1 := (hv c hc).2.2.1
    rw [RootP.mult_pow (hfix c hc), norm_pow] at h1
    by_contra h2
    exact absurd (pow_le_one₀ (norm_nonneg _) (not_lt.1 h2)) (not_le.2 h1)
  refine fun c hc => ⟨?_, hm c hc⟩
  have h1 : Function.IsPeriodicPt (f c) p (v c) := hfix c hc
  set d := Function.minimalPeriod (f c) (v c) with hd
  have hd0 : 0 < d := h1.minimalPeriod_pos D.pos
  by_contra hne
  have hdp : d < p := lt_of_le_of_ne (h1.minimalPeriod_le D.pos) hne
  -- then `f^d v = v` near `c`, and on the wake
  have an := fun b (hb : b ∈ WP Φ t t' r) => (hv b hb).2.2.2
  have h2 : (fun b => (f b)^[d] (v b)) =ᶠ[𝓝 c] v := by
    refine loc_eq (n := p) (iter_comp_an d (an c hc)).continuousAt (an
      c hc).continuousAt Function.iterate_minimalPeriod (fun h => by
      have := hm c hc; rw [h, norm_one] at this; exact lt_irrefl _ this) ?_ ?_
    · filter_upwards [(S.opn I).mem_nhds hc] with b hb
      rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hfix b hb]
    · filter_upwards [(S.opn I).mem_nhds hc] with b hb using hfix b hb
  have h3 : ∀ b ∈ WP Φ t t' r, (f b)^[d] (v b) - v b = 0 := fun b hb =>
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (f := fun b => (f b)^[d] (v b)
        - v b) (fun b hb => (iter_comp_an d (an b hb)).sub (an b hb))
        isPreconnected_connectedComponentIn hc (h2.mono fun b hb => sub_eq_zero.2 hb) hb
  have hx : Tendsto (fun c => (c, γ c)) (𝓝 r) (𝓝 (r, y)) := by
    have : ContinuousAt (fun c => (c, γ c)) r := continuousAt_id.prodMk hγ.continuousAt
    rw [ContinuousAt, hγ0] at this; exact this
  have h4 : ∀ᶠ b in 𝓝 r, (f b)^[p] (γ b) = γ b → Function.minimalPeriod (f b) (γ b) = p :=
      hx.eventually (per_near D.per D.pos)
  obtain ⟨b, ⟨b1, b2, b3⟩, hb⟩ := S.exists_near I (hn.and (h4.and hγp))
  have h5 := h3 b hb
  rw [b1 hb, sub_eq_zero] at h5
  have h6 : Function.IsPeriodicPt (f b) d (γ b) := h5
  have := h6.minimalPeriod_le hd0
  rw [b2 b3] at this; omega

end Rd

/-- **[Mil00b, Theorem 1.2, Section 9 and Corollary 9.2]: the repelling orbit over the wake** -/
theorem Itf.mil_orbit (I : Itf Φ Y R) : Mil00bOrbit Φ R := by
  intro r z p q a t t' S A
  have hq2 := S.two_le
  have hq : 0 < q := by omega
  obtain ⟨j, C, -⟩ := I.crit S.cyc (satPar_prim S) hq A
  obtain ⟨l1, l2⟩ := I.mil_land S A
  have G : Rd Φ R r ((f r)^[j] z) (Chart.e ((a : ℝ) / q)) p q t t' := ⟨SatRoot.isCycle_shift S.cyc
      j, satPar_prim S, hq2, C, l1, l2⟩
  obtain ⟨v, hv⟩ := land_fn I.boe (G.pair I)
  have hv' := fun c hc => hv c (G.sub_To I hc)
  obtain ⟨γ, hγ, hγ0, hγp⟩ := G.cont
  have hn := G.near_root I hv' hγ hγ0 hγp
  have hper := G.period I hv'
  have hp := S.cyc.pos
  -- the iterate that leads back to `z`
  set i := p * j - j with hi
  have hij : i + j = p * j := Nat.sub_add_cancel (Nat.le_mul_of_pos_left j hp)
  have hz : (f r)^[i] ((f r)^[j] z) = z := by rw [←
    Function.iterate_add_apply, hij, Function.iterate_mul]; exact Function.iterate_fixed S.cyc.fix j
  refine ⟨fun c => (f c)^[i] (v c), fun c hc => (iter_comp_an i (hv' c
      hc).2.2.2).differentiableAt.differentiableWithinAt, ⟨0, ?_⟩, fun c hc => ⟨?_,
      fun hcM k θ => ?_⟩⟩
  · have h1 : Tendsto (fun c => (f c)^[i] (γ c)) (𝓝 r) (𝓝 z) := by
      have := (iter_comp_an i hγ).continuousAt.tendsto
      rwa [hγ0, hz] at this
    refine (h1.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds hn, self_mem_nhdsWithin] with c h2 h3
    rw [h2 h3]
  · obtain ⟨h1, h2⟩ := hper c hc
    exact ⟨_, SatRoot.isCycle_shift ⟨hp, h1, rfl⟩ i, h2⟩
  · have hrM := G.mem I
    have h1 := rays_at I hcM hp hq2 (hper c hc).1 (G.per I).1 ((lands_M I.boe I.eq hcM).1 (hv' c
        hc).1) (k + i) θ
    have h2 := rays_at I hrM hp hq2 G.D.per (G.per I).1 C.land (k + i) θ
    rw [Function.iterate_add_apply] at h1 h2
    rw [hz] at h2
    exact h1.trans h2.symm

end MLC.MilS
