/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PbEE
public import LeanPool.MandelbrotLocalConnectivity.PbEA
public import LeanPool.MandelbrotLocalConnectivity.PbEC
public import LeanPool.MandelbrotLocalConnectivity.PbED
public import LeanPool.MandelbrotLocalConnectivity.PbY

/-! # Tools for the pull-back argument (`Tun.PullBack`), XXIII: `H₀` is quasiconformal

Proof: `notes-review/PullBack-proof.md`, section 5 (Lemma 5). The metric condition is checked
outside the finite set of the points `f₁^i(y₁)`, `f₁^i(y₁')`; a finite set does not matter
(`geo_of`).
* `SQ.push`: the image of a one-sided condition under a holomorphic map;
* `exists_H0`: **Lemma 5**. -/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real

noncomputable section
namespace MLC.Pb
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb MLC.MilS
open MLC.StarRot hiding St
open MLC.Str (St)
open MLC.Prim (fill)
open MLC.Btt (Phi Yb Rb)
open NoWanderingDomains (IsQCGeometric)

/-- **the image under a holomorphic map** -/
theorem SQ.push {F G P g : ℂ → ℂ} {S S' : Set ℂ} {z d e : ℂ} {l H : ℝ}
    (hg : HasDerivAt g d z) (hd : d ≠ 0) (hP : HasDerivAt P e (F z)) (he : e ≠ 0)
    (hc : ContinuousWithinAt F S z) (hz : G (g z) = P (F z))
    (hG : ∀ a ∈ S, G (g a) = P (F a))
    (hcov : ∀ δ > 0, ∀ᶠ p in 𝓝 (g z), p ∈ S' → ∃ a ∈ S, dist a z < δ ∧ g a = p) (hl : 0 < l)
    (hH : 0 ≤ H) (h : SQ F S z (4 * l) H) : SQ G S' (g z) l (4 * H) :=
  by
  obtain ⟨ε, hε, h⟩ := h
  have d0 := norm_pos_iff.2 hd; have e0 := norm_pos_iff.2 he
  have h1 :
    ∀ᶠ a in 𝓝 z,
      a ∈ S →
        ‖e‖ / 2 * dist (F a) (F z) ≤ dist (P (F a)) (P (F z)) ∧
          dist (P (F a)) (P (F z)) ≤ 2 * ‖e‖ * dist (F a) (F z) :=
    eventually_nhdsWithin_iff.1 (hc.tendsto.eventually (deriv_dist hP he))
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 (h1.and (deriv_dist hg hd))
  obtain ⟨η, hη, h3⟩ := Metric.eventually_nhds_iff.1 (hcov (min δ ε) (lt_min hδ hε))
  refine ⟨min η (η / l), by positivity, fun p hp q hq hq1 hpq => ?_⟩
  have b2 := hq1.trans_le (min_le_left _ _)
  have b3 := hq1.trans_le (min_le_right _ _)
  obtain ⟨a, ha, a1, rfl⟩ := h3 (hpq.trans_lt (by rw [lt_div_iff₀ hl] at b3; linarith)) hp
  obtain ⟨b, hb, b1, rfl⟩ := h3 b2 hq
  obtain ⟨p1, p2⟩ := h2 (a1.trans_le (min_le_left _ _))
  obtain ⟨q1, q2⟩ := h2 (b1.trans_le (min_le_left _ _))
  have h4 :=
    h a ha b hb (b1.trans_le (min_le_right _ _))
      (by
        refine le_of_mul_le_mul_left ?_ (show 0 < ‖d‖ / 2 by positivity)
        calc
          _ ≤ _ := p2.1
          _ ≤ _ := hpq
          _ ≤ l * (2 * ‖d‖ * dist b z) := by gcongr; exact q2.2
          _ = _ := by ring)
  rw [hz, hG a ha, hG b hb]
  calc
    _ ≤ 2 * ‖e‖ * dist (F a) (F z) := (p1 ha).2
    _ ≤ 2 * ‖e‖ * (H * dist (F b) (F z)) := by gcongr
    _ = 4 * H * (‖e‖ / 2 * dist (F b) (F z)) := by ring
    _ ≤ _ := by gcongr; exact (q1 hb).1

/-- covering by a closed injective map -/
lemma cov_of {c : ℂ} {i : ℕ} {S : Set ℂ} (hS : IsClosed S) (hi : InjOn (f c)^[i] S) {z : ℂ}
    (hz : z ∈ S) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p in 𝓝 ((f c)^[i] z), p ∈ (f c)^[i] '' S → ∃ a ∈ S, dist a z < δ ∧ (f c)^[i] a = p :=
  by
  have h1 : IsClosed ((f c)^[i] '' (S ∩ (ball z δ)ᶜ)) :=
    Ctx.piece_closed i (hS.inter isOpen_ball.isClosed_compl)
  have h2 : (f c)^[i] z ∉ (f c)^[i] '' (S ∩ (ball z δ)ᶜ) :=
    by
    rintro ⟨w, ⟨w1, w2⟩, e⟩
    rw [hi w1 hz e] at w2
    exact w2 (mem_ball_self hδ)
  filter_upwards [h1.isOpen_compl.mem_nhds h2] with p hp hp'
  obtain ⟨a, ha, rfl⟩ := hp'
  exact ⟨a, ha, by by_contra h; exact hp ⟨a, ⟨ha, h⟩, rfl⟩, rfl⟩

/-- the exceptional points -/
def Ex (c : ℂ) (n : ℕ) (y y' : ℂ) : Set ℂ :=
  (fun i => (f c)^[i] y) '' Iio n ∪ (fun i => (f c)^[i] y') '' Iio n

lemma ex_fin (c : ℂ) (n : ℕ) (y y' : ℂ) : (Ex c n y y').Finite :=
  ((finite_Iio n).image _).union ((finite_Iio n).image _)

/-- outside the filled Julia set iterates have nonzero derivative -/
lemma d_out {c : ℂ} (hc : c ∈ M) {z : ℂ} (hz : z ∉ fill c) (i : ℕ) :
    deriv (f c)^[i] z ≠ 0 :=
  Pseudo.deriv_iter_ne c _ _ fun j _ h =>
    hz (Act.fill_pre (j := j) (by rw [h]; exact zero_fill hc))

lemma Ctx.d_in {n : ℕ} {t t' ε : ℝ} {c y y' : ℂ} {K N : Set ℂ} {Φ b : ℂ → ℂ}
    (X : Ctx c n y t t' y' K Φ b ε N) {z : ℂ} (hz : z ∈ Sec' (Rb c) n y y' t t') {i : ℕ}
    (hi : i < n) : deriv (f c)^[i] z ≠ 0 :=
  Pseudo.deriv_iter_ne c _ _ fun _ hj => X.orb_ne0 (by omega) hz

/-- a point of the four rays that is not a landing point -/
lemma four_pt {n : ℕ} {t t' : ℝ} {c y y' z : ℂ} (hz : z ∈ G4 c n y y' t t') :
    z = y ∨
      z = y' ∨
        ∃ θ ∈ A4 n t t',
          (∀ v, 0 < v → Rb c θ v ∈ G4 c n y y' t t') ∧ ∃ u, 0 < u ∧ z = Rb c θ u :=
  by
  rcases hz with (h | h) | h | h
  · exact
      h.imp id fun ⟨u, hu, e⟩ =>
        Or.inr
          ⟨t, by simp, fun v hv => Or.inl (Or.inl (Or.inr ⟨v, hv, rfl⟩)), u, hu, e.symm⟩
  · exact
      h.imp id fun ⟨u, hu, e⟩ =>
        Or.inr
          ⟨t', by simp, fun v hv => Or.inl (Or.inr (Or.inr ⟨v, hv, rfl⟩)), u, hu, e.symm⟩
  · exact
      Or.inr
        (h.imp id fun ⟨u, hu, e⟩ =>
          ⟨_, by simp, fun v hv => Or.inr (Or.inl (Or.inr ⟨v, hv, rfl⟩)), u, hu, e.symm⟩)
  · exact
      Or.inr
        (h.imp id fun ⟨u, hu, e⟩ =>
          ⟨_, by simp, fun v hv => Or.inr (Or.inr (Or.inr ⟨v, hv, rfl⟩)), u, hu, e.symm⟩)

section
variable {n : ℕ} {t t' ε₁ ε₂ : ℝ} {c₁ c₂ y₁ y₂ y₁' y₂' : ℂ} {K₁ K₂ N₁ N₂ : Set ℂ}
  {Φ₁ Φ₂ b₁ b₂ : ℂ → ℂ} {Mm M' Fh Fh' : ℂ → ℂ}

/-- **the metric condition for `H₀`** -/
theorem Hh.met (X₁ : Ctx c₁ n y₁ t t' y₁' K₁ Φ₁ b₁ ε₁ N₁)
    (X₂ : Ctx c₂ n y₂ t t' y₂' K₂ Φ₂ b₂ ε₂ N₂) (T : Hh c₁ c₂ n y₁ y₂ t t' y₁' y₂' Mm Fh)
    (T' : Hh c₂ c₁ n y₂ y₁ t t' y₂' y₁' M' Fh')
    (hF : ∀ z ∈ closure (Sec' (Rb c₁) n y₁ y₁' t t'), Fh' (Fh z) = z) {Q : ℝ} (hQ : 0 ≤ Q)
    (hM : ∀ x S, SQ Mm S x 1 Q)
    (hS :
      ∀ z ∈ closure (Sec' (Rb c₁) n y₁ y₁' t t'),
        SQ Fh (closure (Sec' (Rb c₁) n y₁ y₁' t t')) z (4 * 1) Q)
    {x : ℂ} (hx : x ∉ Ex c₁ n y₁ y₁') :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      Gehr.Cond (H0 n t t' c₁ c₂ y₁ y₁' Mm Fh) (4 * Q + 4 * Q * (4 * Q)) x r :=
  by
  have hmono :
    ∀ {H' : ℝ},
      H' ≤ 4 * Q + 4 * Q * (4 * Q) →
        ∀ {S : Set ℂ},
          SQ (H0 n t t' c₁ c₂ y₁ y₁' Mm Fh) S x 1 H' →
            S ∈ 𝓝 x →
              ∀ᶠ r in 𝓝[>] (0 : ℝ),
                Gehr.Cond (H0 n t t' c₁ c₂ y₁ y₁' Mm Fh) (4 * Q + 4 * Q * (4 * Q)) x r :=
    fun h S h1 h2 => (h1.le h).cond le_rfl h2
  have hQQ : 0 ≤ 4 * Q * (4 * Q) := by
    positivity
      -- the pieces
  have pc :
    ∀ i < n,
      ∀ z ∈ closure (Sec' (Rb c₁) n y₁ y₁' t t'),
        (f c₁)^[i] z = x →
          SQ (H0 n t t' c₁ c₂ y₁ y₁' Mm Fh)
            ((f c₁)^[i] '' closure (Sec' (Rb c₁) n y₁ y₁' t t')) x 1 (4 * Q) :=
    fun i hi z hz e =>
    by
    have hd : deriv (f c₁)^[i] z ≠ 0 ∧ deriv (f c₂)^[i] (Fh z) ≠ 0 :=
      by
      rcases X₁.clos' hz with h | h
      · refine
          ⟨X₁.d_in h hi, X₂.d_in ((X₂.clos' (T.maps hz)).resolve_right fun h1 => ?_) hi⟩
        have h2 := (four_val X₂ X₁ T' h1).1
        rw [hF z hz] at h2
        exact Ctx.disj4 h2 h
      · rcases four_pt h with rfl | rfl | ⟨θ, hθ, -, u, hu, rfl⟩
        · exact absurd (Or.inl ⟨i, hi, e⟩) hx
        · exact absurd (Or.inr ⟨i, hi, e⟩) hx
        · rw [T.ray θ hθ u hu]
          exact ⟨d_out X₁.hc (X₁.A.X.esc _ _ hu) i, d_out X₂.hc (X₂.A.X.esc _ _ hu) i⟩
    rw [← e]
    exact
      SQ.push (Pseudo.f_iter_diff c₁ i z).hasDerivAt hd.1
        (Pseudo.f_iter_diff c₂ i (Fh z)).hasDerivAt hd.2
        ((T.cont.mono (closure_mono X₁.A.sec'_sub)) z hz) (H0_cl X₁ X₂ T hi hz)
        (fun a ha => H0_cl X₁ X₂ T hi ha)
        (fun δ hδ => cov_of isClosed_closure (X₁.inj_i hi) hz hδ) one_pos hQ (hS z hz)
  by_cases hU : x ∈ Uo c₁ n y₁ y₁' t t'
  · obtain ⟨i, hi, z, hz, e⟩ := hU
    exact
      hmono (by linarith) (pc i hi z (subset_closure hz) e)
        (mem_of_superset ((X₁.piece_open i).mem_nhds ⟨z, hz, e⟩)
          (image_mono subset_closure))
  have hC0 : SQ (H0 n t t' c₁ c₂ y₁ y₁' Mm Fh) (Uo c₁ n y₁ y₁' t t')ᶜ x 1 (4 * Q) :=
    ((hM x _).congr one_pos (.of_forall fun a ha => H0_M ha) (H0_M hU)).le (by linarith)
  let P : Option (Fin n) → Set ℂ := fun o =>
    o.elim (Uo c₁ n y₁ y₁' t t')ᶜ fun i =>
      (f c₁)^[i.val] '' closure (Sec' (Rb c₁) n y₁ y₁' t t')
  have hPc : ∀ o, IsClosed (P o) := fun o =>
    by
    rcases o with _ | i
    exacts [X₁.uo_open.isClosed_compl, Ctx.piece_closed _ isClosed_closure]
  have hPu : ∀ a, ∃ o, a ∈ P o := fun a =>
    by
    by_cases ha : a ∈ Uo c₁ n y₁ y₁' t t'
    · obtain ⟨i, hi, z, hz, rfl⟩ := ha
      exact ⟨some ⟨i, hi⟩, ⟨z, subset_closure hz, rfl⟩⟩
    · exact ⟨none, ha⟩
  have hnb : (⋃ o : { o // x ∈ P o }, P o.val) ∈ 𝓝 x :=
    by
    have h1 : ∀ o : { o // x ∉ P o }, (P o.val)ᶜ ∈ 𝓝 x := fun o =>
      (hPc o.val).isOpen_compl.mem_nhds o.property
    filter_upwards [Filter.iInter_mem.2 h1] with a ha
    obtain ⟨o, ho⟩ := hPu a
    by_cases h : x ∈ P o
    · exact mem_iUnion.2 ⟨⟨o, h⟩, ho⟩
    · exact absurd ho (mem_iInter.1 ha ⟨o, h⟩)
  have hSQ :
    ∀ o : { o // x ∈ P o }, SQ (H0 n t t' c₁ c₂ y₁ y₁' Mm Fh) (P o.val) x 1 (4 * Q) :=
    fun o => by
    obtain ⟨o, ho⟩ := o
    rcases o with _ | i
    · exact hC0
    · obtain ⟨z, hz, e⟩ := ho
      exact pc i.val i.isLt z hz e
  by_cases hex : ∃ i : Fin n, x ∈ P (some i)
  · -- the ray through the point
    have hray :
      ∀ i : Fin n,
        x ∈ P (some i) →
          ∃ θ,
            (∀ v, 0 < v → Rb c₁ θ v ∈ P (some i) ∧ Rb c₁ θ v ∈ P none) ∧
              ∃ u, 0 < u ∧ x = Rb c₁ θ u :=
      fun i hi => by
      obtain ⟨z, hz, e⟩ := hi
      have h4 := (X₁.clos' hz).resolve_left fun h => hU ⟨i, i.isLt, z, h, e⟩
      rcases four_pt h4 with rfl | rfl | ⟨θ, hθ, hr, u, hu, rfl⟩
      · exact absurd (Or.inl ⟨i, i.isLt, e⟩) hx
      · exact absurd (Or.inr ⟨i, i.isLt, e⟩) hx
      · refine
          ⟨2 ^ i.val * θ, fun v hv => ?_, 2 ^ i.val * u, by positivity, by
            rw [← e, X₁.A.X.step_iter _ _ _ hu]⟩
        have h5 := hr (v / 2 ^ i.val) (by positivity)
        have h6 : (f c₁)^[i.val] (Rb c₁ θ (v / 2 ^ i.val)) = Rb c₁ (2 ^ i.val * θ) v := by
          rw [X₁.A.X.step_iter _ _ _ (by positivity), mul_div_cancel₀ _ (by positivity)]
        rw [← h6]
        exact ⟨⟨_, four_clos X₁.A h5, rfl⟩, X₁.four_uo h5 i.isLt⟩
    obtain ⟨i₀, hi₀⟩ := hex
    obtain ⟨θ, h1, u, hu, e⟩ := hray i₀ hi₀
    have hall : ∀ o : { o // x ∈ P o }, ∀ v, 0 < v → Rb c₁ θ v ∈ P o.val := fun o v hv =>
      by
      obtain ⟨o, ho⟩ := o
      rcases o with _ | i
      · exact (h1 v hv).2
      · obtain ⟨θ', h2, u', hu', e'⟩ := hray i ho
        obtain ⟨-, k, hk⟩ := (X₁.A.X.inj _ _ _ _ hu hu').1 (e.symm.trans e')
        have := (h2 v hv).1
        rw [hk, X₁.A.X.add _ _ hv] at this; exact this
    refine hmono (by linarith) (SQ.anchor hSQ le_rfl (by positivity) ?_) hnb
    have hcirc :=
      ray_circ (r := Rb c₁) (θ := θ) (X₁.A.X.cray θ) hu fun v hv h =>
        ((X₁.A.X.inj _ _ _ _ hv hu).1 h).1
    rw [← e] at hcirc
    filter_upwards [hcirc] with ρ hρ
    obtain ⟨v, hv, h6⟩ := hρ
    exact ⟨_, h6, fun o => hall o v hv⟩
  · push Not at hex
    refine hmono (by linarith) hC0 (mem_of_superset hnb (iUnion_subset fun o => ?_))
    obtain ⟨o, ho⟩ := o
    rcases o with _ | i
    · exact Subset.rfl
    · exact absurd ho (hex i)

end

section
variable {n : ℕ} {t t' : ℝ} {y₀ : ℂ} {c₁ y₁ y₁' : ℂ} {K₁ : Set ℂ} {Φ₁ b₁ : ℂ → ℂ} {ε₁ : ℝ}
  {N₁ : Set ℂ} {α₁ : ℂ} {U₁' U₁ : Set ℂ} {e₁ : ℂ} {ψ₁ : ℂ → ℂ} {N₁₀ : Set ℂ} {H₁ : ℝ}
  {c₂ y₂ y₂' : ℂ} {K₂ : Set ℂ} {Φ₂ b₂ : ℂ → ℂ} {ε₂ : ℝ} {N₂ : Set ℂ} {α₂ : ℂ}
  {U₂' U₂ : Set ℂ} {e₂ : ℂ} {ψ₂ : ℂ → ℂ} {N₂₀ : Set ℂ} {H₂ : ℝ}
  (A₁ : Act n t t' c₁ y₀ y₁ y₁' K₁ Φ₁ b₁ ε₁ N₁ α₁ U₁' U₁ e₁ ψ₁ N₁₀ H₁)
  (A₂ : Act n t t' c₂ y₀ y₂ y₂' K₂ Φ₂ b₂ ε₂ N₂ α₂ U₂' U₂ e₂ ψ₂ N₂₀ H₂)
include A₁ A₂

/-- the properties of the map of the closed sector -/
lemma hh_of {F Fh : ℂ → ℂ} {Mm : ℂ ≃ₜ ℂ} (T : Mt c₁ c₂ n y₁ y₂ t t' y₁' y₂' K₁ K₂ F)
    (hL : EqOn F Mm (Lc c₁ n y₁' t t')) (h1 : ∀ z ∉ K₁, Fh z = F z) (h2 : MapsTo Fh K₁ K₂)
    (h3 : ∀ z ∈ K₁, ψ₂ ((f c₂)^[n - 1] (Fh z)) = ψ₁ ((f c₁)^[n - 1] z))
    (h4 : ContinuousOn Fh (closure (Sec (Rb c₁) y₁ t t')))
    (hr :
      ∀ θ ∈ A4 n t t',
        ∀ i : ℕ, ∀ u, 0 < u → Mm (Rb c₁ (2 ^ i * θ) u) = Rb c₂ (2 ^ i * θ) u) :
    Hh c₁ c₂ n y₁ y₂ t t' y₁' y₂' Mm Fh
    where
  cont := h4
  maps := fun z hz => by
    by_cases hzK : z ∈ K₁
    · exact A₂.X.cl (h2 hzK)
    · rw [h1 z hzK]; exact T.maps' z hz hzK
  conj := fun z hz => by
    by_cases hzK : z ∈ K₁
    · have h5 := (A₁.K_step hz).2 hzK
      have h6 := h2 hzK
      have h7 := (A₂.K_step (A₂.X.cl h6)).2 h6
      refine A₂.psi_inj (A₂.X.Z.sub (h2 h5)) (A₂.X.Z.sub h7) ?_
      simp only
      rw [h3 _ h5, A₁.psi_conj hzK, A₂.psi_conj h6, h3 _ hzK]
    · rw [h1 z hzK, h1 _ fun h => hzK ((A₁.K_step hz).1 h), T.conj z hz hzK]
  onL := fun z hz => by rw [h1 z (disjoint_left.1 A₁.L_K hz), hL hz]
  ray := fun θ hθ u hu => by
    rw [h1 _ fun h => A₁.X.A.X.esc _ _ hu (A₁.X.fil h), T.ray θ hθ u hu]
  Mcont := Mm.continuous
  Mray := hr

/-- **Lemma 5: the map `H₀`.** -/
theorem exists_H0 (hy₀ : y₀ ∈ M) {Mm : ℂ ≃ₜ ℂ} {κ : ℝ} (hM : IsQCGeometric Mm κ) {δ : ℝ}
    (hδ : 0 < δ) (far : ∀ θ u, δ < u → Mm (Rb c₁ θ u) = Rb c₂ θ u)
    (hr :
      ∀ θ ∈ A4 n t t',
        ∀ i : ℕ, ∀ u, 0 < u → Mm (Rb c₁ (2 ^ i * θ) u) = Rb c₂ (2 ^ i * θ) u) :
    ∃ H₀ : ℂ ≃ₜ ℂ,
      (∃ κ', IsQCGeometric H₀ κ') ∧
        (∀ i < n,
            ∀ z ∈ closure (Sec' (Rb c₁) n y₁ y₁' t t'),
              H₀ (f c₁ ((f c₁)^[i] z)) = f c₂ (H₀ ((f c₁)^[i] z))) ∧
          H₀ c₁ = c₂ ∧
            (∃ δ' > 0, ∀ θ u, δ' < u → H₀ (Rb c₁ θ u) = Rb c₂ θ u) ∧
              ∀ w ∈ Tun.Kn c₁ n, H₀ w ∈ Tun.Kn c₂ n ∧ ψ₂ (H₀ w) = ψ₁ w :=
  by
  have X₁ := A₁.X; have X₂ := A₂.X
  have hn := X₁.A.C.hn
  have ray : ∀ θ ∈ A4 n t t', ∀ u, 0 < u → Mm (Rb c₁ θ u) = Rb c₂ θ u := fun θ hθ u hu => by
    simpa using hr θ hθ 0 u hu
  have hM' := Str.symm_geometric hM
  have hr' :
    ∀ θ ∈ A4 n t t',
      ∀ i : ℕ, ∀ u, 0 < u → Mm.symm (Rb c₂ (2 ^ i * θ) u) = Rb c₁ (2 ^ i * θ) u :=
    fun θ hθ i u hu => by rw [← hr θ hθ i u hu, Mm.symm_apply_apply]
  have ray' : ∀ θ ∈ A4 n t t', ∀ u, 0 < u → Mm.symm (Rb c₂ θ u) = Rb c₁ θ u :=
    fun θ hθ u hu => by simpa using hr' θ hθ 0 u hu
  have far' : ∀ θ u, δ < u → Mm.symm (Rb c₂ θ u) = Rb c₁ θ u := fun θ u hu => by
    rw [← far θ u hu, Mm.symm_apply_apply]
  obtain ⟨S, hS1, hS⟩ := Mr.wq_of_geometric hM.1
  have w1 := hS _ hM; have w2 := hS _ hM'
  have hS0 : 0 < S := by linarith
  obtain ⟨F, F', T, T', i1, i2, fL, gL, ffar, gfar⟩ := exists_mt A₁ A₂ hδ far ray
  have h3 : t + (t' - t) / 2 ^ n ∈ A4 n t t' := by simp
  obtain ⟨C, hC, O, o1, o2, o3⟩ :=
    close_w hy₀ A₁ A₂ T T' (fun z hz hzK => i1 z ⟨hz, hzK⟩) hS0 w1 w2 Mm.continuous
      Mm.symm.continuous fL gL (ray _ h3) (ray' _ h3)
  obtain ⟨C', hC', O', o1', o2', o3'⟩ :=
    close_w hy₀ A₂ A₁ T' T (fun z hz hzK => i2 z ⟨hz, hzK⟩) hS0 w2 w1 Mm.symm.continuous
      Mm.continuous gL fL (ray' _ h3) (ray _ h3)
  obtain ⟨Fh, f1, f2, f3, f4, Q, hQ, f5⟩ :=
    exists_hat A₁ A₂ T hC o1 o2 o3 (l := 4 * 1) (by norm_num)
  obtain ⟨Fh', g1, g2, g3, g4, -⟩ :=
    exists_hat A₂ A₁ T' hC' o1' o2' o3' (l := 4 * 1) (by norm_num)
  have J := hh_of A₁ A₂ T fL f1 f2 f3 f4 hr
  have J' := hh_of A₂ A₁ T' gL g1 g2 g3 g4 hr'
  have hsub₁ := closure_mono X₁.A.sec'_sub; have hsub₂ := closure_mono X₂.A.sec'_sub
  have k1 : ∀ z ∈ closure (Sec' (Rb c₁) n y₁ y₁' t t'), Fh' (Fh z) = z := fun z hz =>
    by
    by_cases hzK : z ∈ K₁
    · exact
        A₁.psi_inj (X₁.Z.sub (g2 (f2 hzK))) (X₁.Z.sub hzK)
          (by simp only; rw [g3 _ (f2 hzK), f3 _ hzK])
    · rw [f1 z hzK, g1 _ (T.maps ⟨hsub₁ hz, hzK⟩).2, i1 z ⟨hsub₁ hz, hzK⟩]
  have k2 : ∀ z ∈ closure (Sec' (Rb c₂) n y₂ y₂' t t'), Fh (Fh' z) = z := fun z hz =>
    by
    by_cases hzK : z ∈ K₂
    · exact
        A₂.psi_inj (X₂.Z.sub (f2 (g2 hzK))) (X₂.Z.sub hzK)
          (by simp only; rw [f3 _ (g2 hzK), g3 _ hzK])
    · rw [g1 z hzK, f1 _ (T'.maps ⟨hsub₂ hz, hzK⟩).2, i2 z ⟨hsub₂ hz, hzK⟩]
  let H₀ : ℂ ≃ₜ ℂ :=
    { toFun := Hh.H0 n t t' c₁ c₂ y₁ y₁' Mm Fh
      invFun := Hh.H0 n t t' c₂ c₁ y₂ y₂' Mm.symm Fh'
      left_inv := Hh.H0_inv X₁ X₂ J J' Mm.symm_apply_apply Mm.apply_symm_apply far' k1
      right_inv := Hh.H0_inv X₂ X₁ J' J Mm.apply_symm_apply Mm.symm_apply_apply far k2
      continuous_toFun := Hh.H0_cont X₁ X₂ J
      continuous_invFun := Hh.H0_cont X₂ X₁ J' }
  have e0 : ∀ x, H₀ x = Hh.H0 n t t' c₁ c₂ y₁ y₁' Mm Fh x := fun _ => rfl
  have ecl :
    ∀ i < n,
      ∀ z ∈ closure (Sec' (Rb c₁) n y₁ y₁' t t'), H₀ ((f c₁)^[i] z) = (f c₂)^[i] (Fh z) :=
    fun i hi z hz => Hh.H0_cl X₁ X₂ J hi hz
  refine
    ⟨H₀, ?_, fun i hi z hz => Hh.H0_conj X₁ X₂ J hi hz, ?_,
      ⟨2 ^ n * δ, by positivity, fun θ u hu => ?_⟩, fun w hw => ?_⟩
  · -- quasiconformal
    obtain ⟨Q₁, hQ₁, s1⟩ :=
      sq_F A₁ A₂ T hδ fL far ray ffar (Str.of_wq Mm.continuous Mm.injective w1) (l := 4 * 1)
        (by norm_num)
    obtain ⟨Q₂, hQ₂, s2⟩ := sq_of_mqc S 1
    have hSQ :
      ∀ z ∈ closure (Sec' (Rb c₁) n y₁ y₁' t t'),
        SQ Fh (closure (Sec' (Rb c₁) n y₁ y₁' t t')) z (4 * 1) (Q + Q₁ + Q₂) :=
      fun z hz => by
      by_cases hzK : z ∈ K₁
      · exact ((f5 z hzK).mono hsub₁).le (by linarith)
      · refine
          (((s1 z ⟨hsub₁ hz, hzK⟩).mono hsub₁).congr (by norm_num) ?_ (f1 z hzK)).le
            (by linarith)
        filter_upwards [A₁.cpt.isClosed.isOpen_compl.mem_nhds hzK] with a ha _ using f1 a ha
    have hmq :
      Gehr.MQc (Ex c₁ n y₁ y₁')ᶜ H₀
        (4 * (Q + Q₁ + Q₂) + 4 * (Q + Q₁ + Q₂) * (4 * (Q + Q₁ + Q₂))) :=
      ⟨(ex_fin _ _ _ _).isClosed.isOpen_compl, H₀.continuous.continuousOn,
        H₀.injective.injOn, fun x hx =>
        Hh.met X₁ X₂ J J' k1 (by positivity)
          (fun x S' =>
            (s2 univ Mm (Str.of_wq Mm.continuous Mm.injective w1) x (mem_univ _) S').le
              (by linarith))
          hSQ hx⟩
        -- the orientation on `L`
    have hLo := lc_op X₁.A
    obtain ⟨n1, n2, n3, n4, n5⟩ := num X₁.A
    have hLn : (Lc c₁ n y₁' t t').Nonempty :=
      ⟨_, mem_lc X₁.A (θ := (t + t') / 2) ⟨by linarith, by linarith⟩ one_pos⟩
    have : (ae (volume.restrict (Lc c₁ n y₁' t t'))).NeBot := by
      rw [ae_neBot, Ne, Measure.restrict_eq_zero]; exact (hLo.measure_pos volume hLn).ne'
    obtain ⟨z₀, h4, h5⟩ :=
      ((ae_restrict_of_ae hM.2.1.2).and (ae_restrict_mem hLo.measurableSet)).exists
    obtain ⟨ρ, hρ, h6⟩ := nhds_basis_closedBall.mem_iff.1 (hLo.mem_nhds h5)
    obtain ⟨r, ⟨L, l1, l2, l3⟩, h7⟩ := (h4.and (Ioo_mem_nhdsGT hρ)).exists
    have h8 : ∀ a ∈ Lc c₁ n y₁' t t', H₀ a = Mm a := fun a ha => Hh.H0_M (X₁.lc_uo ha)
    refine
      geo_of H₀ (ex_fin _ _ _ _) hmq h7.1 (z₀ := z₀)
        ⟨L, l1, fun θ => ?_, by linear_combination l3⟩
    rw [l2 θ, h8 _ h5, h8 _ (h6 ?_)]
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_exp_ofReal_mul_I,
      mul_one, norm_real, Real.norm_of_nonneg h7.1.le];
    exact h7.2.le
  · -- the critical value
    have h4 := ecl 0 hn c₁ (X₁.cl A₁.val)
    simp only [Function.iterate_zero, id] at h4
    rw [h4]
    exact
      A₂.psi_inj (X₂.Z.sub (f2 A₁.val)) (X₂.Z.sub A₂.val)
        (by simp only; rw [f3 _ A₁.val, A₁.psi_c, A₂.psi_c])
  · -- large potentials
    have hu0 : 0 < u := lt_trans (by positivity) hu
    have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
    by_cases hU : Rb c₁ θ u ∈ Uo c₁ n y₁ y₁' t t'
    · obtain ⟨i, hi, z, hz, e⟩ := hU
      have hzf : z ∉ fill c₁ := fun h =>
        X₁.A.X.esc _ _ hu0 (by rw [← e]; exact X₁.A.X.mem_iter h i)
      have hzS := hsub₁ (subset_closure hz)
      obtain ⟨θ', hθ', v, hv, rfl⟩ := box_pt X₁.A hzS hzf
      have hzK : Rb c₁ θ' v ∉ K₁ := fun h => hzf (X₁.fil h)
      have h4 := ecl i hi _ (subset_closure hz)
      rw [X₁.A.X.step_iter _ _ _ hv] at e
      have h5 : 2 ^ i * v = u := ((X₁.A.X.inj _ _ _ _ (by positivity) hu0).1 e).1
      have h6 : δ < v :=
        by
        have h7 : (2 : ℝ) ^ i ≤ 2 ^ n := pow_le_pow_right₀ one_le_two hi.le
        rw [← h5] at hu
        have h8 : (2 : ℝ) ^ i * v ≤ 2 ^ n * v := by gcongr
        exact lt_of_mul_lt_mul_left (hu.trans_le h8) (by positivity)
      rw [X₁.A.X.step_iter _ _ _ hv, e, f1 _ hzK, ffar _ _ h6 ⟨hzS, hzK⟩,
        X₂.A.X.step_iter _ _ _ hv] at h4
      rw [h4]; exact ray_tr X₁.A X₂.A (by positivity) hu0 e
    · exact (Hh.H0_M hU).trans (far _ _ (by nlinarith))
  · -- the little set
    rw [A₁.kn] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    rw [ecl (n - 1) (by omega) z (X₁.cl hz)]
    exact ⟨by rw [A₂.kn]; exact mem_image_of_mem _ (f2 hz), f3 z hz⟩

end
end MLC.Pb
