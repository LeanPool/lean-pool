/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Cusps
public import LeanPool.MandelbrotLocalConnectivity.NoTwins

/-!
# The critical orbit near a nearly neutral quadratic cycle

Sections 4 and 5 of [Jas26d].

| paper | here |
|---|---|
| Proposition 4.1 | `prop_4_1` (core: `Seq.false`; Step 1: `step1`; (4.2): `separation`) |
| Corollary 4.2 | `cor_4_2`; `cor42 : Quad.Cor42` |
| Lemma 4.3 | `lemma_4_3_a`, `lemma_4_3` |
| Proposition 4.4 | `prop_4_4`, `scales_of_sep`, `neg_sep`, `prop_4_4_b`, `prop44` |
| Proposition 5.1 | `prop_5_1`; `prop51 : Quad.Prop51` |
| Proposition 5.2 | `Big.disjoint`, `Big.crit_near`, `Big.return_model`, `Big.branch`, `prop52` |
| (2.6), for `MLC.NoTwins` | `prop26 : Quad.Prop26` |
| Theorem 1.1, `d = 2` | `no_twins_of_textbook` |

ACCEPTED inputs, and no others: `Cusp.Uniformization` (cusp charts exist; `ℂ \ E` has area `2 π
(#E - 1)`) and
`Near.Schottky`. There is no NEW hypothesis.

All constants are chosen before `c`, the period `p` and the cycle. In `Hyp` the cycle is numbered
so that `b 0` has the
smallest modulus. `spacing (orb p b) (b i)` is `s_i`, `zz c j` is `z_j`, `sig` is `σ_j`, `Pj` is
`Π_j`.

Differences in the proofs.
* 4.1, Step 3: instead of `Ω̂` and its Riemann map (or an entire limit), a logarithm of `G(z)/z`
  on polynomial hulls
  (`no_second_fixed`). Step 4 as in the paper, with a worse constant. Step 5: the exit point is a
  point of the frontier of
  the image of the limit chart; no Hausdorff limit of `A(E)`; Schottky's theorem replaces Hempel's
  bound. Limits are taken
  along an ultrafilter.
* 4.2, 4.3, 4.4 are proved with explicit constants, without passing to sequences. The lower bound
  in 4.4(a) uses the
  inverse branch of `P^{j-1}` at `z_j` and Koebe's quarter theorem instead of (4.4) and (2.2);
  (4.5) follows from transport.
* 5.2 holds for the whole sequence, without extraction.
-/

@[expose] public section

section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real Polynomial

namespace MLC.Crit

/-! ## 1. Limits along an ultrafilter -/

variable {𝒰 : Ultrafilter ℕ}

/-- Continuous convergence of `g n` at `z` with limit `w`: `g n z' → w` as `n → 𝒰`, `z' → z`. -/
def CC (𝒰 : Ultrafilter ℕ) (g : ℕ → ℂ → ℂ) (z w : ℂ) : Prop :=
  Tendsto (fun x : ℕ × ℂ => g x.1 x.2) ((𝒰 : Filter ℕ) ×ˢ 𝓝 z) (𝓝 w)

lemma exists_ulim {x : ℕ → ℂ} {C : ℝ} (h : ∀ᶠ n in (𝒰 : Filter ℕ), ‖x n‖ ≤ C) :
    ∃ y, ‖y‖ ≤ C ∧ Tendsto x 𝒰 (𝓝 y) := by
  obtain ⟨y, hy, h1⟩ := (isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds (𝒰.map x)
    (by rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
        filter_upwards [h] with n hn
        simpa using hn)
  exact ⟨y, by simpa using hy, h1⟩

lemma CC.pt {g : ℕ → ℂ → ℂ} {z w : ℂ} (h : CC 𝒰 g z w) {x : ℕ → ℂ} (hx : Tendsto x 𝒰 (𝓝 z)) :
    Tendsto (fun n => g n (x n)) 𝒰 (𝓝 w) :=
  Tendsto.comp h (tendsto_id.prodMk hx)

lemma CC.comp {g k : ℕ → ℂ → ℂ} {z w u : ℂ} (h : CC 𝒰 g z w) (h' : CC 𝒰 k w u) :
    CC 𝒰 (fun n x => k n (g n x)) z u :=
  Tendsto.comp h' (tendsto_fst.prodMk h)

lemma CC.iter {g : ℕ → ℂ → ℂ} {z : ℕ → ℂ} (h : ∀ m, CC 𝒰 g (z m) (z (m + 1))) (m : ℕ) :
    CC 𝒰 (fun n => (g n)^[m]) (z 0) (z m) := by
  induction m with
  | zero => exact tendsto_snd
  | succ m ih =>
    have := ih.comp (h m)
    simp only [← Function.iterate_succ_apply'] at this
    exact this

lemma CC.eventually {g : ℕ → ℂ → ℂ} {z w : ℂ} (h : CC 𝒰 g z w) {s : Set ℂ} (hs : s ∈ 𝓝 w) :
    ∃ δ > 0, ∀ᶠ n in (𝒰 : Filter ℕ), ∀ x ∈ ball z δ, g n x ∈ s := by
  have h1 := h.eventually_mem hs
  rw [((𝒰 : Filter ℕ).basis_sets.prod nhds_basis_ball).eventually_iff] at h1
  obtain ⟨⟨A, δ⟩, ⟨hA, hδ⟩, h2⟩ := h1
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hA] with n hn x hx
  exact h2 (mk_mem_prod hn hx)

/-- A property that holds near every point of a compact set holds eventually on it. -/
lemma compact_eventually {K : Set ℂ} (hK : IsCompact K) {P : ℕ → ℂ → Prop}
    (h : ∀ z ∈ K, ∃ δ > 0, ∀ᶠ n in (𝒰 : Filter ℕ), ∀ x ∈ ball z δ, P n x) :
    ∀ᶠ n in (𝒰 : Filter ℕ), ∀ x ∈ K, P n x := by
  refine hK.induction_on (p := fun s => ∀ᶠ n in (𝒰 : Filter ℕ), ∀ x ∈ s, P n x) (by simp)
    (fun s t hst ht => ht.mono fun n hn x hx => hn x (hst hx))
    (fun s t hs ht => (hs.and ht).mono fun n hn x hx => hx.elim (hn.1 x) (hn.2 x)) fun z hz => ?_
  obtain ⟨δ, hδ, h1⟩ := h z hz
  exact ⟨_, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hδ), h1⟩

lemma cc_of_tluo {g : ℕ → ℂ → ℂ} {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (h : TendstoLocallyUniformlyOn g G 𝒰 U) (hG : ContinuousOn G U) {z : ℂ} (hz : z ∈ U) :
    CC 𝒰 g z (G z) := by
  rw [CC, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨t, ht, h1⟩ := Metric.tendstoLocallyUniformlyOn_iff.1 h (ε / 2) (by linarith) z hz
  rw [hU.nhdsWithin_eq hz] at ht
  have h2 : ∀ᶠ x in 𝓝 z, dist (G x) (G z) < ε / 2 :=
    Metric.tendsto_nhds.1 (hG.continuousAt (hU.mem_nhds hz)) (ε / 2) (by linarith)
  filter_upwards [h1.prod_mk (h2.and ht)] with x hx
  have := hx.1 x.2 hx.2.2
  rw [dist_comm] at this
  linarith [dist_triangle (g x.1 x.2) (G x.2) (G z), hx.2.1]

/-- **Montel along an ultrafilter.** -/
theorem exists_limit {g : ℕ → ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hd : ∀ n, DifferentiableOn ℂ (g
    n) U)
    (hb : ∀ z ∈ U, ∃ ρ > 0, ∃ C : ℝ, ∀ᶠ n in (𝒰 : Filter ℕ), ∀ w ∈ ball z ρ, ‖g n w‖ ≤ C) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G U ∧ (∀ z ∈ U, CC 𝒰 g z (G z)) ∧
      ∀ z ∈ U, CC 𝒰 (fun n => deriv (g n)) z (deriv G z) := by
  have h1 : ∀ z ∈ U, ∃ y, Tendsto (fun n => g n z) 𝒰 (𝓝 y) := fun z hz => by
    obtain ⟨ρ, hρ, C, h⟩ := hb z hz
    obtain ⟨y, -, hy⟩ := exists_ulim (h.mono fun n hn => hn z (mem_ball_self hρ))
    exact ⟨y, hy⟩
  choose! G hG using h1
  have h2 : TendstoLocallyUniformlyOn g G 𝒰 U := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε z hz
    obtain ⟨ρ₁, hρ₁, C, h⟩ := hb z hz
    obtain ⟨ρ₂, hρ₂, hU'⟩ := Metric.isOpen_iff.1 hU z hz
    set ρ := min ρ₁ ρ₂
    have hρ : 0 < ρ := lt_min hρ₁ hρ₂
    have hC : 0 ≤ |C| + 1 := by positivity
    have hosc : ∀ᶠ n in (𝒰 : Filter ℕ), ∀ w ∈ ball z ρ, ‖g n w - g n z‖ ≤ 2 * (|C| + 1)
        / ρ * ‖w - z‖ := by
      filter_upwards [h] with n hn w hw
      exact Near.osc ((hd n).mono ((ball_subset_ball (min_le_right _ _)).trans hU'))
        (fun x hx => (hn x (ball_subset_ball (min_le_left _ _) hx)).trans (by
            linarith [le_abs_self C])) hw
    have hoscG : ∀ w ∈ ball z ρ, ‖G w - G z‖ ≤ 2 * (|C| + 1) / ρ * ‖w - z‖ := fun w hw => by
      have hwU := hU' (ball_subset_ball (min_le_right _ _) hw)
      exact le_of_tendsto ((hG w hwU).sub (hG z hz)).norm (hosc.mono fun n hn => hn w hw)
    set δ := min ρ (ε / 3 / (2 * (|C| + 1) / ρ + 1))
    have hL : 0 ≤ 2 * (|C| + 1) / ρ := by positivity
    have hδ : 0 < δ := lt_min hρ (by positivity)
    refine ⟨ball z δ, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hδ), ?_⟩
    filter_upwards [hosc, Metric.tendsto_nhds.1 (hG z hz) (ε / 3) (by linarith)] with n hn hn' w hw
    have hw' := ball_subset_ball (min_le_left _ _) hw
    have h3 := hn w hw'
    have h4 := hoscG w hw'
    have h5 : 2 * (|C| + 1) / ρ * ‖w - z‖ < ε / 3 := by
      have : ‖w - z‖ < ε / 3 / (2 * (|C| + 1) / ρ + 1) := (mem_ball_iff_norm.1 hw).trans_le
          (min_le_right _ _)
      rw [lt_div_iff₀ (by linarith)] at this
      nlinarith [norm_nonneg (w - z)]
    rw [dist_eq_norm_sub] at hn' ⊢
    calc ‖G w - g n w‖ = ‖(G w - G z) - (g n z - G z) - (g n w - g n z)‖ := by ring_nf
      _ ≤ ‖G w - G z‖ + ‖g n z - G z‖ + ‖g n w - g n z‖ := (norm_sub_le _ _).trans (by
          gcongr; exact norm_sub_le _ _)
      _ < ε := by linarith
  have hev : ∀ᶠ n in (𝒰 : Filter ℕ), DifferentiableOn ℂ (g n) U := Eventually.of_forall hd
  have hGd := h2.differentiableOn hev hU
  exact ⟨G, hGd, fun z hz => cc_of_tluo hU h2 hGd.continuousOn hz,
    fun z hz => cc_of_tluo hU (h2.deriv hev hU) (hGd.deriv hU).continuousOn hz⟩

/-- **Hurwitz.** Near a point where the limit is not locally constant, `g n` takes all values near
`G t₀`. -/
theorem hit {g : ℕ → ℂ → ℂ} {G : ℂ → ℂ} {t₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hd : ∀ n, DifferentiableOn ℂ (g n) (ball t₀ r)) (hG : DifferentiableOn ℂ G (ball t₀ r))
    (hc : ∀ z ∈ ball t₀ r, CC 𝒰 g z (G z)) (hne : ¬ ∀ᶠ z in 𝓝 t₀, G z = G t₀) :
    ∃ δ > 0, ∀ᶠ n in (𝒰 : Filter ℕ), ball (G t₀) δ ⊆ g n '' ball t₀ r := by
  have ha : AnalyticAt ℂ G t₀ := hG.analyticAt (ball_mem_nhds t₀ hr)
  have h1 : ∀ᶠ z in 𝓝[≠] t₀, G z ≠ G t₀ :=
    ((ha.eventually_eq_or_eventually_ne analyticAt_const).resolve_left hne)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1
  obtain ⟨ε, hε, h1⟩ := h1
  set s := min (r / 2) (ε / 2)
  have hs : 0 < s := lt_min (by linarith) (by linarith)
  have hsr : s < r := (min_le_left _ _).trans_lt (by linarith)
  have hsε : s < ε := (min_le_right _ _).trans_lt (by linarith)
  have hcb : closedBall t₀ s ⊆ ball t₀ r := closedBall_subset_ball hsr
  obtain ⟨w, hw, hmin⟩ := (isCompact_sphere t₀ s).exists_isMinOn (NormedSpace.sphere_nonempty.2
      hs.le)
    (((hG.continuousOn.mono (sphere_subset_closedBall.trans hcb)).sub continuousOn_const).norm :
      ContinuousOn (fun z => ‖G z - G t₀‖) _)
  set m := ‖G w - G t₀‖
  have hm : 0 < m := norm_pos_iff.2 (sub_ne_zero.2 (h1 (by rw [mem_sphere.1 hw]; exact hsε)
    (by rintro rfl; simp at hw; linarith)))
  have h2 : ∀ᶠ n in (𝒰 : Filter ℕ), ∀ z ∈ closedBall t₀ s, ‖g n z - G z‖ < m / 8 := by
    refine compact_eventually (isCompact_closedBall t₀ s) fun z hz => ?_
    obtain ⟨δ, hδ, h3⟩ := (hc z (hcb hz)).eventually (ball_mem_nhds _ (by linarith : (0 : ℝ)
        < m / 16))
    have h4 := (hG.continuousOn.continuousAt (isOpen_ball.mem_nhds (hcb hz))).eventually_mem
      (ball_mem_nhds _ (by linarith : (0 : ℝ) < m / 16))
    obtain ⟨δ', hδ', h4⟩ := Metric.eventually_nhds_iff.1 h4
    refine ⟨min δ δ', lt_min hδ hδ', h3.mono fun n hn x hx => ?_⟩
    have h5 := hn x (ball_subset_ball (min_le_left _ _) hx)
    have h6 := h4 (mem_ball.1 (ball_subset_ball (min_le_right _ _) hx))
    rw [mem_ball_iff_norm] at h5 h6
    calc ‖g n x - G x‖ = ‖(g n x - G z) - (G x - G z)‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
      _ < m / 8 := by linarith
  refine ⟨m / 8, by linarith, h2.mono fun n hn => ?_⟩
  have h0 := hn t₀ (mem_closedBall_self hs.le)
  have h3 := (((hd n).mono hcb).diffContOnCl_ball (c := t₀) (R := s)
      subset_rfl).ball_subset_image_closedBall
    hs (ε := m / 2) (fun z hz => by
      have h4 := hn z (sphere_subset_closedBall hz)
      have h5 : m ≤ ‖G z - G t₀‖ := hmin hz
      have h6 : G z - G t₀ = (g n z - g n t₀) - (g n z - G z) + (g n t₀ - G t₀) := by ring
      have h7 := norm_add_le ((g n z - g n t₀) - (g n z - G z)) (g n t₀ - G t₀)
      rw [← h6] at h7
      have h8 := norm_sub_le (g n z - g n t₀) (g n z - G z)
      linarith) (by
      intro hcon
      have h4 := hn w (sphere_subset_closedBall hw)
      have h7 : g n w = g n t₀ := by
        have h8 : g n =ᶠ[𝓝 t₀] fun _ => g n t₀ := hcon.mono fun z hz => not_not.1 hz
        exact ((hd n).analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
            analyticOnNhd_const
          (convex_ball t₀ r).isPreconnected (mem_ball_self hr) h8 (hcb (sphere_subset_closedBall
              hw))
      have h9 : m ≤ ‖g n t₀ - G t₀‖ + ‖g n w - G w‖ := by
        have : G w - G t₀ = (g n t₀ - G t₀) - (g n w - G w) := by rw [h7]; ring
        simp only [m]; rw [this]; exact norm_sub_le _ _
      linarith)
  intro y hy
  have : y ∈ ball (g n t₀) (m / 2 / 2) := by
    rw [mem_ball_iff_norm] at hy ⊢
    calc ‖y - g n t₀‖ = ‖(y - G t₀) - (g n t₀ - G t₀)‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
      _ < _ := by linarith
  exact image_mono hcb (h3 this)

end MLC.Crit

end

section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real Polynomial

namespace MLC.Crit
variable {𝒰 : Ultrafilter ℕ}

/-! ## 2. Polynomial hulls, and why the limit of the return has one fixed point -/

/-- The polynomial hull. For `K` in the plane it is `K` with its holes filled in. -/
def hull (K : Set ℂ) : Set ℂ := {z | ∀ (P : ℂ[X]) (C : ℝ), (∀ x ∈ K, ‖P.eval x‖ ≤ C)
    → ‖P.eval z‖ ≤ C}

/-- Uniform limits of polynomials on `X`. -/
def Approx (X : Set ℂ) (g : ℂ → ℂ) : Prop := ∀ η > 0, ∃ P : ℂ[X], ∀ z ∈ X, ‖P.eval z - g z‖ ≤ η

variable {K : Set ℂ} {g G : ℂ → ℂ}

lemma subset_hull (K : Set ℂ) : K ⊆ hull K := fun _ hz _ _ h => h _ hz

lemma isCompact_hull (hK : IsCompact K) : IsCompact (hull K) := by
  have h1 : hull K = ⋂ (P : ℂ[X]) (C : ℝ) (_ : ∀ x ∈ K, ‖P.eval x‖ ≤ C), {z | ‖P.eval z‖ ≤ C} := by
    ext z; simp [hull]
  have h2 : IsClosed (hull K) := by
    rw [h1]
    exact isClosed_iInter fun P => isClosed_iInter fun C => isClosed_iInter fun _ =>
      isClosed_le P.continuous.norm continuous_const
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hK.isBounded
  refine (isCompact_closedBall (0 : ℂ) C).of_isClosed_subset h2 fun z hz => ?_
  simpa using hz Polynomial.X C (by simpa using hC)

lemma Approx.le (h : Approx (hull K) g) {C : ℝ} (hC : ∀ x ∈ K, ‖g x‖ ≤ C) {z : ℂ}
    (hz : z ∈ hull K) :
    ‖g z‖ ≤ C := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨P, hP⟩ := h (η / 2) (by linarith)
  have h1 := hz P (C + η / 2) fun x hx => by
    have h2 := hP x (subset_hull K hx)
    have h3 := norm_add_le (P.eval x - g x) (g x)
    rw [sub_add_cancel] at h3
    linarith [hC x hx]
  have h2 := hP z hz
  have h3 := norm_sub_le (P.eval z) (P.eval z - g z)
  rw [sub_sub_cancel] at h3
  linarith

lemma approx_poly (X : Set ℂ) (P : ℂ[X]) : Approx X P.eval := fun η hη => ⟨P, fun z _ => by simpa
    using hη.le⟩

lemma Approx.continuousOn {X : Set ℂ} (h : Approx X g) : ContinuousOn g X := by
  intro z hz
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨P, hP⟩ := h (ε / 4) (by linarith)
  have h1 : ∀ᶠ x in 𝓝[X] z, dist (P.eval x) (P.eval z) < ε / 4 :=
    mem_nhdsWithin_of_mem_nhds (Metric.tendsto_nhds.1 P.continuous.continuousAt _ (by linarith))
  filter_upwards [h1, self_mem_nhdsWithin] with x hx hxX
  rw [dist_eq_norm_sub] at hx ⊢
  have h2 := hP x hxX
  have h3 := hP z hz
  calc ‖g x - g z‖ = ‖(P.eval x - P.eval z) - (P.eval x - g x) + (P.eval z - g z)‖ := by ring_nf
    _ ≤ ‖P.eval x - P.eval z‖ + ‖P.eval x - g x‖ + ‖P.eval z - g z‖ :=
      (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ < ε := by linarith

lemma Approx.comp {X : Set ℂ} (hX : IsCompact X) (hg : Approx X g) (hG : Approx X G)
    (hm : MapsTo G X X) :
    Approx X (g ∘ G) := by
  intro η hη
  obtain ⟨P, hP⟩ := hg (η / 2) (by linarith)
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hX.isBounded
  have hu := (isCompact_closedBall (0 : ℂ) (C + 1)).uniformContinuousOn_of_continuous
      P.continuous.continuousOn
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1 hu (η / 2) (by linarith)
  obtain ⟨R, hR⟩ := hG (min 1 (δ / 2)) (lt_min one_pos (by linarith))
  refine ⟨P.comp R, fun z hz => ?_⟩
  have h1 := hR z hz
  have h2 := hC _ (hm hz)
  have h3 : ‖R.eval z‖ ≤ C + 1 := by
    have := norm_add_le (R.eval z - G z) (G z)
    rw [sub_add_cancel] at this
    linarith [min_le_left (1 : ℝ) (δ / 2)]
  have h4 := hu (R.eval z) (by simpa using h3) (G z) (by simpa using by linarith)
    (by rw [dist_eq_norm_sub]; linarith [min_le_right (1 : ℝ) (δ / 2)])
  rw [dist_eq_norm_sub] at h4
  have h5 := hP _ (hm hz)
  simp only [Polynomial.eval_comp, Function.comp_apply]
  calc ‖P.eval (R.eval z) - g (G z)‖ = ‖(P.eval (R.eval z) - P.eval (G z)) + (P.eval (G z)
      - g (G z))‖ := by ring_nf
    _ ≤ _ := norm_add_le _ _
    _ ≤ η := by linarith

lemma Approx.mul {X : Set ℂ} (hX : IsCompact X) (hg : Approx X g) (hG : Approx X G) :
    Approx X (fun z => g z * G z) := by
  intro η hη
  obtain ⟨A, hA⟩ := hX.exists_bound_of_continuousOn hg.continuousOn
  obtain ⟨B, hB⟩ := hX.exists_bound_of_continuousOn hG.continuousOn
  set e := min 1 (η / (|A| + |B| + 1))
  have he : 0 < e := lt_min one_pos (by positivity)
  obtain ⟨P, hP⟩ := hg e he
  obtain ⟨R, hR⟩ := hG e he
  refine ⟨P * R, fun z hz => ?_⟩
  have h1 := hP z hz
  have h2 := hR z hz
  have h3 := (hA z hz).trans (le_abs_self A)
  have h4 := (hB z hz).trans (le_abs_self B)
  have h5 : ‖P.eval z‖ ≤ |A| + 1 := by
    have := norm_add_le (P.eval z - g z) (g z)
    rw [sub_add_cancel] at this
    linarith [min_le_left (1 : ℝ) (η / (|A| + |B| + 1))]
  have h6 : e * (|A| + |B| + 1) ≤ η := by
    have := min_le_right (1 : ℝ) (η / (|A| + |B| + 1))
    rwa [le_div_iff₀ (by positivity)] at this
  rw [Polynomial.eval_mul]
  calc ‖P.eval z * R.eval z - g z * G z‖ = ‖P.eval z * (R.eval z - G z) + (P.eval z - g z)
      * G z‖ := by ring_nf
    _ ≤ ‖P.eval z‖ * ‖R.eval z - G z‖ + ‖P.eval z - g z‖ * ‖G z‖ :=
      (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
    _ ≤ (|A| + 1) * e + e * |B| := by gcongr
    _ ≤ η := by linarith

lemma Approx.iterate (hK : IsCompact K) (hG : Approx (hull K) G) (hm : MapsTo G (hull K) (hull K))
    (m : ℕ) :
    Approx (hull K) G^[m] := by
  induction m with
  | zero => exact fun η hη => ⟨Polynomial.X, fun z _ => by simpa using hη.le⟩
  | succ m ih => rw [Function.iterate_succ]; exact ih.comp (isCompact_hull hK) hG hm

lemma Approx.mapsTo (hK : IsCompact K) (hG : Approx (hull K) G) (hm : MapsTo G K K) :
    MapsTo G (hull K) (hull K) := by
  intro z hz P C hC
  suffices h : Approx (hull K) (fun z => P.eval (G z)) from h.le (fun x hx => hC _ (hm hx)) hz
  intro η hη
  obtain ⟨B, hB⟩ := (isCompact_hull hK).exists_bound_of_continuousOn hG.continuousOn
  have hu := (isCompact_closedBall (0 : ℂ) (B + 1)).uniformContinuousOn_of_continuous
      P.continuous.continuousOn
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1 hu η hη
  obtain ⟨R, hR⟩ := hG (min 1 (δ / 2)) (lt_min one_pos (by linarith))
  refine ⟨P.comp R, fun z hz => ?_⟩
  have h1 := hR z hz
  have h2 := hB _ hz
  have h3 : ‖R.eval z‖ ≤ B + 1 := by
    have := norm_add_le (R.eval z - G z) (G z)
    rw [sub_add_cancel] at this
    linarith [min_le_left (1 : ℝ) (δ / 2)]
  have h4 := hu (R.eval z) (by simpa using h3) (G z) (by simpa using by linarith)
    (by rw [dist_eq_norm_sub]; linarith [min_le_right (1 : ℝ) (δ / 2)])
  rw [dist_eq_norm_sub] at h4
  simpa only [Polynomial.eval_comp] using h4.le

lemma closedBall_subset_hull {q : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (h : sphere q ρ ⊆ hull K) :
    closedBall q ρ ⊆ hull K := by
  intro z hz P C hC
  refine norm_le_of_forall_mem_frontier_norm_le (U := ball q ρ) isBounded_ball
    (P.differentiable.diffContOnCl) (fun x hx => ?_) (by rwa [closure_ball q hρ.ne'])
  rw [frontier_ball q hρ.ne'] at hx
  exact h hx P C hC

/-- Limits of polynomials that converge on `K` exist on the hull. -/
lemma approx_lim (κ : ℕ → ℂ[X]) (h : ∀ η > 0, ∀ᶠ n in (𝒰 : Filter ℕ), ∀ z ∈ K, ‖(κ n).eval z - g
    z‖ ≤ η) :
    ∃ G : ℂ → ℂ, EqOn G g K ∧ Approx (hull K) G ∧
      ∀ η > 0, ∀ᶠ n in (𝒰 : Filter ℕ), ∀ z ∈ hull K, ‖(κ n).eval z - G z‖ ≤ η := by
  have h1 : ∀ η > 0, ∀ᶠ n in (𝒰 : Filter ℕ), ∀ᶠ m in (𝒰 : Filter ℕ), ∀ z ∈ hull K,
      ‖(κ n).eval z - (κ m).eval z‖ ≤ η := fun η hη => by
    filter_upwards [h (η / 2) (by linarith)] with n hn
    filter_upwards [h (η / 2) (by linarith)] with m hm z hz
    have := hz (κ n - κ m) η fun x hx => by
      rw [Polynomial.eval_sub]
      calc ‖(κ n).eval x - (κ m).eval x‖ = ‖((κ n).eval x - g x) - ((κ m).eval x - g x)‖ :=
          by ring_nf
        _ ≤ _ := norm_sub_le _ _
        _ ≤ η := by linarith [hn x hx, hm x hx]
    rwa [Polynomial.eval_sub] at this
  have h2 : ∀ z ∈ hull K, ∃ y, Tendsto (fun n => (κ n).eval z) 𝒰 (𝓝 y) := fun z hz => by
    obtain ⟨n, hn⟩ := (h1 1 one_pos).exists
    obtain ⟨y, -, hy⟩ := exists_ulim (𝒰 := 𝒰) (x := fun n => (κ n).eval z) (C := ‖(κ n).eval z‖ + 1)
      (hn.mono fun m hm => by
        have := norm_sub_le ((κ n).eval z) ((κ n).eval z - (κ m).eval z)
        rw [sub_sub_cancel] at this
        linarith [hm z hz])
    exact ⟨y, hy⟩
  choose! G hG using h2
  have h3 : ∀ η > 0, ∀ᶠ n in (𝒰 : Filter ℕ), ∀ z ∈ hull K, ‖(κ n).eval z - G z‖ ≤ η := fun η hη =>
    (h1 η hη).mono fun n hn z hz => le_of_tendsto ((hG z hz).const_sub _).norm (hn.mono fun m hm
        => hm z hz)
  refine ⟨G, fun z hz => ?_, fun η hη => ?_, h3⟩
  · refine tendsto_nhds_unique (hG z (subset_hull K hz)) ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h (ε / 2) (by linarith)] with n hn
    rw [dist_eq_norm_sub]; linarith [hn z hz]
  · obtain ⟨n, hn⟩ := (h3 η hη).exists
    exact ⟨κ n, hn⟩

/-- A function near `1` has a logarithm. -/
lemma log_near {X : Set ℂ} {u : ℂ → ℂ} (hu : ContinuousOn u X) (h : ∀ z ∈ X, ‖u z - 1‖ < 1) :
    ContinuousOn (fun z => log (u z)) X ∧ ∀ z ∈ X, exp (log (u z)) = u z := by
  have h1 : ∀ z ∈ X, 0 < (u z).re := fun z hz => by
    have h2 := (abs_re_le_norm (u z - 1)).trans_lt (h z hz)
    rw [sub_re, one_re, abs_lt] at h2; linarith
  refine ⟨hu.clog fun z hz => Or.inl (h1 z hz), fun z hz => exp_log fun h0 => ?_⟩
  have := h1 z hz
  rw [h0, zero_re] at this; exact lt_irrefl _ this

lemma log_transfer {X : Set ℂ} {x y : ℂ} {e : ℝ} (he : 0 < e) (hxy : ‖x - y‖ < e) (hx : ∀ z ∈ X,
    e ≤ ‖z - x‖)
    (h : ∃ l : ℂ → ℂ, ContinuousOn l X ∧ ∀ z ∈ X, exp (l z) = z - x) :
    ∃ l : ℂ → ℂ, ContinuousOn l X ∧ ∀ z ∈ X, exp (l z) = z - y := by
  obtain ⟨l, hl, hl'⟩ := h
  have hne : ∀ z ∈ X, z - x ≠ 0 := fun z hz h0 => by
    have := hx z hz
    rw [h0, norm_zero] at this
    linarith
  have hu : ContinuousOn (fun z : ℂ => (z - y) / (z - x)) X := by
    have h1 : ContinuousOn (fun z : ℂ => z - y) X := by fun_prop
    have h2 : ContinuousOn (fun z : ℂ => z - x) X := by fun_prop
    exact h1.div h2 hne
  obtain ⟨h1, h2⟩ := log_near hu fun z hz => by
    have h3 : (z - y) / (z - x) - 1 = (x - y) / (z - x) := by
      rw [div_sub_one (hne z hz)]
      congr 1
      ring
    rw [h3, norm_div, div_lt_one (norm_pos_iff.2 (hne z hz))]
    exact hxy.trans_le (hx z hz)
  refine ⟨fun z => l z + log ((z - y) / (z - x)), hl.add h1, fun z hz => ?_⟩
  rw [exp_add, hl' z hz, h2 z hz, mul_div_cancel₀ _ (hne z hz)]

/-- `z - a` has a logarithm on the hull of `K`, for `a` outside. -/
lemma log_factor (hK : IsCompact K) {a : ℂ} (ha : a ∉ hull K) :
    ∃ l : ℂ → ℂ, ContinuousOn l (hull K) ∧ ∀ z ∈ hull K, exp (l z) = z - a := by
  set X := hull K
  have hX : IsCompact X := isCompact_hull hK
  by_contra hcon
  let U : Set ℂ := {a | a ∉ X ∧ ¬ ∃ l : ℂ → ℂ, ContinuousOn l X ∧ ∀ z ∈ X, exp (l z) = z - a}
  -- nearby points have logarithms together
  have key : ∀ a ∉ X, ∃ δ > 0, ∀ a' ∈ ball a δ, a' ∉ X ∧
      ((∃ l : ℂ → ℂ, ContinuousOn l X ∧ ∀ z ∈ X, exp (l z) = z - a) ↔
        ∃ l : ℂ → ℂ, ContinuousOn l X ∧ ∀ z ∈ X, exp (l z) = z - a') := by
    intro a ha
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hX.isClosed.isOpen_compl a ha
    have hd : ∀ z ∈ X, ε ≤ ‖z - a‖ := fun z hz => by
      by_contra hlt
      push Not at hlt
      exact hb (mem_ball_iff_norm.2 hlt) hz
    have hd' : ∀ a' ∈ ball a (ε / 2), ∀ z ∈ X, ε / 2 < ‖z - a'‖ := fun a' ha' z hz => by
      have h1 := hd z hz
      rw [mem_ball_iff_norm] at ha'
      have h2 := norm_add_le (z - a') (a' - a)
      rw [sub_add_sub_cancel] at h2
      linarith
    have tr := fun x y : ℂ => log_transfer (X := X) (x := x) (y := y) (e := ε / 2) (by linarith)
    refine ⟨ε / 2, by linarith, fun a' ha' => ⟨hb (ball_subset_ball (by linarith) ha'), ?_, ?_⟩⟩
    · exact tr a a' (by rw [← mem_ball_iff_norm']; exact ha') fun z hz => by linarith [hd z hz]
    · exact tr a' a (mem_ball_iff_norm.1 ha') fun z hz => (hd' a' ha' z hz).le
  have hUo : IsOpen U := Metric.isOpen_iff.2 fun x hx => by
    obtain ⟨δ, hδ, h⟩ := key x hx.1
    exact ⟨δ, hδ, fun y hy => ⟨(h y hy).1, fun h' => hx.2 ((h y hy).2.2 h')⟩⟩
  have hUb : Bornology.IsBounded U := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 hX.isBounded
    refine isBounded_iff_forall_norm_le.2 ⟨|C|, fun x hx => ?_⟩
    by_contra hlt
    push Not at hlt
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hlt
      exact absurd (abs_nonneg C) (not_le.2 hlt)
    obtain ⟨h1, h2⟩ := log_near (X := X) (u := fun z => 1 - z / x)
      (continuousOn_const.sub (continuousOn_id.div_const x)) fun z hz => by
        rw [sub_sub_cancel_left, norm_neg, norm_div, div_lt_one (norm_pos_iff.2 hx0)]
        exact ((hC z hz).trans (le_abs_self C)).trans_lt hlt
    refine hx.2 ⟨fun z => log (-x) + log (1 - z / x), continuousOn_const.add h1, fun z hz => ?_⟩
    rw [exp_add, h2 z hz, exp_log (neg_ne_zero.2 hx0)]; field_simp; ring
  have hfr : frontier U ⊆ X := fun x hx => by
    by_contra hxX
    obtain ⟨δ, hδ, h⟩ := key x hxX
    rw [hUo.frontier_eq] at hx
    obtain ⟨y, hyU, hy⟩ := Metric.mem_closure_iff.1 hx.1 δ hδ
    have h1 := h y (by rwa [mem_ball, dist_comm])
    exact hx.2 ⟨hxX, fun h' => hyU.2 (h1.2.1 h')⟩
  refine ha fun P C hC => ?_
  exact norm_le_of_forall_mem_frontier_norm_le hUb P.differentiable.diffContOnCl
    (fun x hx => hfr hx P C hC) (subset_closure ⟨ha, hcon⟩)

lemma approx_log (hK : IsCompact K) {k : ℂ → ℂ} (hk : Approx (hull K) k) (h0 : ∀ z ∈ hull K,
    k z ≠ 0) :
    ∃ L : ℂ → ℂ, ContinuousOn L (hull K) ∧ ∀ z ∈ hull K, exp (L z) = k z := by
  rcases (hull K).eq_empty_or_nonempty with he | hne
  · rw [he]; exact ⟨0, continuousOn_empty _, by simp⟩
  have hX := isCompact_hull hK
  obtain ⟨w, hw, hmin⟩ := hX.exists_isMinOn hne hk.continuousOn.norm
  have hm : 0 < ‖k w‖ := norm_pos_iff.2 (h0 w hw)
  obtain ⟨P, hP⟩ := hk (‖k w‖ / 2) (by linarith)
  have hPk : ∀ z ∈ hull K, ‖P.eval z / k z - 1‖ < 1 := fun z hz => by
    rw [div_sub_one (h0 z hz), norm_div, div_lt_one (norm_pos_iff.2 (h0 z hz))]
    have h1 : ‖k w‖ ≤ ‖k z‖ := hmin hz
    linarith [hP z hz]
  have hP0 : ∀ z ∈ hull K, P.eval z ≠ 0 := fun z hz h => by
    have := hPk z hz; rw [h, zero_div, zero_sub, norm_neg, norm_one] at this; exact lt_irrefl _ this
  have hPne : P ≠ 0 := by rintro rfl; exact hP0 w hw (by simp)
  have hs : ∀ s : Multiset ℂ, (∀ a ∈ s, a ∉ hull K) → ∃ l : ℂ → ℂ, ContinuousOn l (hull K) ∧
      ∀ z ∈ hull K, exp (l z) = (s.map fun a => z - a).prod := fun s => by
    induction s using Multiset.induction_on with
    | empty => exact fun _ => ⟨0, continuousOn_const, by simp⟩
    | cons a s ih =>
      intro h
      obtain ⟨l, hl, hl'⟩ := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
      obtain ⟨l₁, h1, h1'⟩ := log_factor hK (h a (Multiset.mem_cons_self a s))
      refine ⟨fun z => l₁ z + l z, h1.add hl, fun z hz => ?_⟩
      rw [exp_add, h1' z hz, hl' z hz, Multiset.map_cons, Multiset.prod_cons]
  obtain ⟨l, hl, hl'⟩ := hs P.roots fun a ha haX => hP0 a haX (Polynomial.isRoot_of_mem_roots ha)
  obtain ⟨h1, h2⟩ := log_near (u := fun z => P.eval z / k z) (P.continuous.continuousOn.div
      hk.continuousOn h0) hPk
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hPne
  refine ⟨fun z => log P.leadingCoeff + l z - log (P.eval z / k z), (continuousOn_const.add
      hl).sub h1, fun z hz => ?_⟩
  have h3 : P.eval z = P.leadingCoeff * (P.roots.map fun a => z - a).prod := by
    conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots]
    simp [Polynomial.eval_multiset_prod, Multiset.map_map]
  rw [exp_sub, exp_add, exp_log hlc, hl' z hz, h2 z hz, ← h3, div_div_cancel₀ (hP0 z hz)]

lemma CC.uniform {F : ℕ → ℂ → ℂ} (hK : IsCompact K) (h : ∀ z ∈ K, CC 𝒰 F z (g z)) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ n in (𝒰 : Filter ℕ), ∀ z ∈ K, ‖F n z - g z‖ ≤ η := by
  have := compact_eventually (𝒰 := 𝒰) hK (P := fun n x => x ∈ K → ‖F n x - g x‖ ≤ η) fun z hz => by
    obtain ⟨δ, hδ, h1⟩ := (h z hz).eventually (closedBall_mem_nhds (g z) (by linarith : (0 : ℝ)
        < η / 2))
    refine ⟨δ, hδ, h1.mono fun n hn x hx hxK => ?_⟩
    have h2 : g x ∈ closedBall (g z) (η / 2) :=
      isClosed_closedBall.mem_of_tendsto ((h x hxK).pt tendsto_const_nhds) (h1.mono fun m hm => hm
          x hx)
    have h3 := hn x hx
    rw [mem_closedBall_iff_norm] at h2 h3
    calc ‖F n x - g x‖ = ‖(F n x - g z) - (g x - g z)‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
      _ ≤ η := by linarith
  exact this.mono fun n hn z hz => hn z hz hz

private lemma compact_subset_image_smaller_ball {ψ : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hψ : DifferentiableOn ℂ ψ (ball 0 1)) (h0 : ψ 0 = 0)
    (hne : ∀ t ∈ ball (0 : ℂ) 1, t ≠ 0 → ψ t ≠ 0) (hs : K ⊆ ψ '' ball 0 1) :
    ∃ h : ℝ, 0 < h ∧ h < 1 ∧ K ⊆ ψ '' ball 0 h := by
  have hopen : ∀ n : ℕ, IsOpen (ψ '' ball 0 (1 - 1 / ((n : ℝ) + 2))) := fun n => by
    have hlt : 1 - 1 / ((n : ℝ) + 2) < 1 := by have : 0 < 1 / ((n : ℝ) + 2) := by positivity
                                               linarith
    have h1 : 0 < 1 - 1 / ((n : ℝ) + 2) := by
      rw [sub_pos, div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hs : ball (0 : ℂ) (1 - 1 / ((n : ℝ) + 2)) ⊆ ball 0 1 := ball_subset_ball hlt.le
    rcases (((hψ.mono hs).analyticOnNhd isOpen_ball).is_constant_or_isOpen (convex_ball _
        _).isPreconnected) with h | h
    · obtain ⟨w, hw⟩ := h
      have hz : (((1 - 1 / ((n : ℝ) + 2)) / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) (1 - 1 / ((n : ℝ) + 2))
          := by
        rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg (by linarith)]; linarith
      refine absurd ((hw _ hz).trans ((hw 0 (mem_ball_self h1)).symm.trans h0)) (hne _ (hs hz) ?_)
      exact_mod_cast (by linarith : (1 - 1 / ((n : ℝ) + 2)) / 2 ≠ 0)
    · exact h _ subset_rfl isOpen_ball
  obtain ⟨n, hn⟩ := hK.elim_directed_cover _ hopen (fun z hz => by
    obtain ⟨t, ht, rfl⟩ := hs hz
    rw [mem_ball_zero_iff] at ht
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 ht)
    refine mem_iUnion.2 ⟨n, t, ?_, rfl⟩
    rw [mem_ball_zero_iff]
    have : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) := by gcongr; linarith
    linarith) (directed_of_isDirected_le fun a b hab => image_mono (ball_subset_ball (by
      have : (a : ℝ) ≤ b := by exact_mod_cast hab
      gcongr)))
  refine ⟨1 - 1 / ((n : ℝ) + 2), ?_, ?_, hn⟩
  · rw [sub_pos, div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  · have : 0 < 1 / ((n : ℝ) + 2) := by positivity
    linarith

private lemma log_values_eq_at_fixed_points {K S : Set ℂ} {G k L : ℂ → ℂ} {q : ℂ}
    (hK : IsCompact K) (hKne : K.Nonempty) (hK0 : ∀ z ∈ K, z ≠ 0)
    (hGa : Approx (hull K) G) (hka : Approx (hull K) k)
    (hGm : MapsTo G (hull K) (hull K)) (hG0 : G 0 = 0) (hGq : G q = q)
    (hkG : ∀ z ∈ hull K, k z * z = G z)
    (hLc : ContinuousOn L (hull K)) (hL : ∀ z ∈ hull K, exp (L z) = k z)
    (hω : ∀ η > 0, ∃ m : ℕ, 0 < m ∧ ∀ z ∈ K, ‖G^[m] z - z‖ ≤ η)
    (hSX : S ⊆ hull K) (hSc : IsPreconnected S) (h0S : (0 : ℂ) ∈ S) (hqS : q ∈ S) :
    L 0 = L q := by
  have hX := isCompact_hull hK
  have h0X := hSX h0S
  have hqX := hSX hqS
  have hGj : ∀ j : ℕ, MapsTo G^[j] (hull K) (hull K) := fun j => hGm.iterate j
  -- the telescoping product
  let kk : ℕ → ℂ → ℂ := fun m z => ∏ j ∈ Finset.range m, k (G^[j] z)
  have hkka : ∀ m, Approx (hull K) (kk m) := fun m => by
    induction m with
    | zero => simpa [kk] using approx_poly (hull K) (1 : ℂ[X])
    | succ m ih =>
      simp only [kk, Finset.prod_range_succ]
      exact ih.mul hX (hka.comp hX (hGa.iterate hK hGm m) (hGj m))
  have hkkG : ∀ m, ∀ z ∈ hull K, kk m z * z = G^[m] z := fun m z hz => by
    induction m with
    | zero => simp [kk]
    | succ m ih =>
      simp only [kk, Finset.prod_range_succ] at ih ⊢
      rw [mul_right_comm, ih, mul_comm, hkG _ (hGj m hz), Function.iterate_succ_apply']
  obtain ⟨w, hw, hmin⟩ := hK.exists_isMinOn hKne continuous_norm.continuousOn
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 (hK0 w hw)
  have hfinal : ∀ η > 0, ‖L 0 - L q‖ ≤ 3 * η := fun η hη => by
    set e := min η (1 / 2)
    have he : 0 < e := lt_min hη (by norm_num)
    obtain ⟨m, hm, hm'⟩ := hω (e * ‖w‖) (by positivity)
    have h1 : ∀ z ∈ hull K, ‖kk m z - 1‖ ≤ e := fun z hz => by
      refine Approx.le (g := fun z => kk m z - 1) (fun e' he' => ?_) (fun z hz => ?_) hz
      · obtain ⟨R, hR⟩ := hkka m e' he'
        exact ⟨R - 1, fun w hw => by simpa using hR w hw⟩
      · have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (hK0 z hz)
        have h2 : (kk m z - 1) * z = G^[m] z - z := by rw [sub_mul, hkkG m z (subset_hull K hz),
            one_mul]
        have h3 := hm' z hz
        rw [← h2, norm_mul] at h3
        have h4 : ‖w‖ ≤ ‖z‖ := hmin hz
        by_contra hlt
        push Not at hlt
        nlinarith
    have he2 : e ≤ 1 / 2 := min_le_right _ _
    obtain ⟨hc1, hc2⟩ := log_near (hkka m).continuousOn fun z hz => (h1 z hz).trans_lt (by linarith)
    let Λ : ℂ → ℂ := fun z => ∑ j ∈ Finset.range m, L (G^[j] z)
    have hΛc : ContinuousOn Λ (hull K) := continuousOn_finsetSum _ fun j _ =>
      hLc.comp (hGa.iterate hK hGm j).continuousOn (hGj j)
    have hΛ : ∀ z ∈ hull K, exp (Λ z) = kk m z := fun z hz => by
      simp only [Λ, kk, exp_sum]
      exact Finset.prod_congr rfl fun j _ => hL _ (hGj j hz)
    have hT : MapsTo (fun z => Λ z - log (kk m z)) S (AddSubgroup.zmultiples (2 * π * I : ℂ)) :=
        fun z hz => by
      have h2 : exp (Λ z - log (kk m z)) = 1 := by
        rw [exp_sub, hΛ z (hSX hz), hc2 z (hSX hz), div_self]
        rw [← hΛ z (hSX hz)]; exact exp_ne_zero _
      obtain ⟨j, hj⟩ := exp_eq_one_iff.1 h2
      exact ⟨j, by simp only [hj, zsmul_eq_mul]⟩
    have h3 : Λ 0 - log (kk m 0) = Λ q - log (kk m q) := hSc.constant_of_mapsTo
        ⟨NormedSpace.discreteTopology_zmultiples _⟩ ((hΛc.sub hc1).mono hSX) hT h0S hqS
    have hΛ0 : Λ 0 = m * L 0 := by simp [Λ, Function.iterate_fixed hG0]
    have hΛq : Λ q = m * L q := by simp [Λ, Function.iterate_fixed hGq]
    have h4 : ∀ z ∈ hull K, ‖log (kk m z)‖ ≤ 3 / 2 * e := fun z hz => by
      have h5 := norm_log_one_add_half_le_self (z := kk m z - 1) ((h1 z hz).trans he2)
      rw [add_sub_cancel] at h5
      linarith [h1 z hz]
    have h6 : (m : ℂ) * (L 0 - L q) = log (kk m 0) - log (kk m q) := by
      rw [hΛ0, hΛq] at h3; linear_combination h3
    have h7 := congrArg norm h6
    rw [norm_mul, Complex.norm_natCast] at h7
    have h8 := norm_sub_le (log (kk m 0)) (log (kk m q))
    have h9 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have := h4 0 h0X
    have := h4 q hqX
    have h10 : e ≤ η := min_le_left _ _
    nlinarith [norm_nonneg (L 0 - L q)]
  have hLe : L 0 = L q := by
    by_contra hne
    have h1 := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have := hfinal (‖L 0 - L q‖ / 6) (by linarith)
    linarith
  exact hLe

/-- **The limit of the return fixes only `0`**, [Jas26d, proof of Prop 4.1, Step 3]. If the
polynomials `F n` fix `0`
and `x n → q ≠ 0`, have derivative tending to `ξ ≠ 1`, `|ξ| = 1`, at `0`, and are conjugate by `ψ`
in the limit to the
rotation by `ξ`, then no circle about `q` lies in the image of `ψ`. The proof replaces the Riemann
map of the filled
domain by a logarithm of `G z / z` on a polynomial hull: `∏ (G^j z)`-telescoping gives `M (L 0 - L
q) → 0`. -/
theorem no_second_fixed {F : ℕ → ℂ → ℂ} {ψ : ℂ → ℂ} {ξ q : ℂ} (hF : ∀ n, ∃ P : ℂ[X], ∀ z, F n z =
    P.eval z)
    (hF0 : ∀ n, F n 0 = 0) (hd : Tendsto (fun n => deriv (F n) 0) 𝒰 (𝓝 ξ)) (hξ : ‖ξ‖ = 1)
        (hξ1 : ξ ≠ 1)
    (hψ : DifferentiableOn ℂ ψ (ball 0 1)) (h0 : ψ 0 = 0) (hne : ∀ t ∈ ball (0 : ℂ) 1,
        t ≠ 0 → ψ t ≠ 0)
    (hlim : ∀ t ∈ ball (0 : ℂ) 1, CC 𝒰 F (ψ t) (ψ (ξ * t))) (hq : q ≠ 0) {ρ : ℝ} (hρ : 0 < ρ)
    (hs : sphere q ρ ⊆ ψ '' ball 0 1) {x : ℕ → ℂ} (hx : Tendsto x 𝒰 (𝓝 q)) (hfix : ∀ n, F n (x n)
        = x n) : False := by
  choose P hP using hF
  obtain ⟨h, hh0, hh1, hsh⟩ := compact_subset_image_smaller_ball (isCompact_sphere q ρ) hψ h0 hne hs
  have hcb : closedBall (0 : ℂ) h ⊆ ball 0 1 := closedBall_subset_ball hh1
  have hψc : ContinuousOn ψ (closedBall 0 h) := hψ.continuousOn.mono hcb
  -- the annulus and its image
  set A : Set ℂ := closedBall 0 h \ ball 0 (h / 2)
  have hA : IsCompact A := (isCompact_closedBall 0 h).diff isOpen_ball
  have hAs : A ⊆ closedBall 0 h := sdiff_subset
  set K := ψ '' A
  have hK : IsCompact K := hA.image_of_continuousOn (hψc.mono hAs)
  have hAne : ∀ t ∈ A, t ≠ 0 := by
    rintro t ht rfl; exact ht.2 (mem_ball_self (by linarith))
  have hK0 : ∀ z ∈ K, z ≠ 0 := by
    rintro _ ⟨t, ht, rfl⟩; exact hne t (hcb (hAs ht)) (hAne t ht)
  have hrot : ∀ m : ℕ, ∀ t : ℂ, ‖ξ ^ m * t‖ = ‖t‖ := fun m t => by rw [norm_mul, norm_pow, hξ,
      one_pow, one_mul]
  have hrotA : ∀ m : ℕ, ∀ t ∈ A, ξ ^ m * t ∈ A := fun m t ht =>
    ⟨by have := ht.1; rw [mem_closedBall_zero_iff] at this ⊢; rwa [hrot],
      by have := ht.2; rw [mem_ball_zero_iff] at this ⊢; rwa [hrot]⟩
  have hKne : K.Nonempty := ⟨_, (h : ℂ), ⟨by simp [abs_of_pos hh0],
      by simp [abs_of_pos hh0]; linarith⟩, rfl⟩
  -- the whole closed disk goes into the hull
  have hDX : ψ '' closedBall 0 h ⊆ hull K := by
    rintro _ ⟨t, ht, rfl⟩
    by_cases htA : t ∈ ball (0 : ℂ) (h / 2)
    · intro R C hC
      have hsub : closedBall (0 : ℂ) (h / 2) ⊆ ball 0 1 := closedBall_subset_ball (by linarith)
      refine norm_le_of_forall_mem_frontier_norm_le (f := fun t => R.eval (ψ t)) (U :=
          ball 0 (h / 2)) isBounded_ball
        ((R.differentiable.comp_differentiableOn (hψ.mono hsub)).diffContOnCl_ball subset_rfl)
            (fun x hx => ?_)
        (subset_closure htA)
      rw [frontier_ball _ (by linarith : h / 2 ≠ 0), mem_sphere_zero_iff_norm] at hx
      exact hC _ ⟨x, ⟨by rw [mem_closedBall_zero_iff]; linarith,
          by rw [mem_ball_zero_iff]; linarith⟩, rfl⟩
    · exact subset_hull K ⟨t, ⟨ht, htA⟩, rfl⟩
  have hbX : closedBall q ρ ⊆ hull K := closedBall_subset_hull hρ
    (hsh.trans ((image_mono ball_subset_closedBall).trans hDX))
  have h0X : (0 : ℂ) ∈ hull K := hDX ⟨0, mem_closedBall_self hh0.le, h0⟩
  have hqX : q ∈ hull K := hbX (mem_closedBall_self hρ.le)
  -- limits on K
  choose! τ hτ hτ' using (fun z (hz : z ∈ K) => hz : ∀ z ∈ K, ∃ t, t ∈ A ∧ ψ t = z)
  have hCC : ∀ z ∈ K, CC 𝒰 F z (ψ (ξ * τ z)) := fun z hz => by
    have := hlim (τ z) (hcb (hAs (hτ z hz))); rwa [hτ' z hz] at this
  have hval : ∀ t ∈ closedBall (0 : ℂ) h, ∀ w, Tendsto (fun n => F n (ψ t)) 𝒰 (𝓝 w) → w =
      ψ (ξ * t) := fun t ht w hw =>
    tendsto_nhds_unique hw ((hlim t (hcb ht)).pt tendsto_const_nhds)
  obtain ⟨G, hGK, hGa, hGu⟩ := approx_lim (𝒰 := 𝒰) (K := K) (g := fun z => ψ (ξ * τ z))
      P fun η hη => by
    simpa only [hP] using CC.uniform hK hCC hη
  have hGt : ∀ z ∈ hull K, Tendsto (fun n => F n z) 𝒰 (𝓝 (G z)) := fun z hz => by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hGu (ε / 2) (by linarith)] with n hn
    rw [dist_eq_norm_sub, hP]; linarith [hn z hz]
  have hGψ : ∀ t ∈ closedBall (0 : ℂ) h, G (ψ t) = ψ (ξ * t) := fun t ht => hval t ht _ (hGt _
      (hDX ⟨t, ht, rfl⟩))
  have hGmK : MapsTo G K K := by
    rintro _ ⟨t, ht, rfl⟩
    rw [hGψ t (hAs ht)]; exact ⟨_, by simpa using hrotA 1 t ht, rfl⟩
  have hGm := hGa.mapsTo hK hGmK
  have hG0 : G 0 = 0 := tendsto_nhds_unique (hGt 0 h0X) (by simp only [hF0]; exact
      tendsto_const_nhds)
  have hX := isCompact_hull hK
  have hGq : G q = q := by
    have h1 : ∀ᶠ n in (𝒰 : Filter ℕ), x n ∈ closedBall q ρ := hx.eventually_mem
        (closedBall_mem_nhds q hρ)
    have h2 : Tendsto (fun n => G (x n)) 𝒰 (𝓝 (G q)) :=
      (hGa.continuousOn.continuousAt (mem_of_superset (closedBall_mem_nhds q hρ)
          hbX)).tendsto.comp hx
    refine tendsto_nhds_unique (tendsto_of_tendsto_of_dist h2 ?_) hx
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h1, hGu (ε / 2) (by linarith)] with n hn hn'
    have := hn' _ (hbX hn)
    rw [← hP, hfix, norm_sub_rev] at this
    rw [dist_zero_right, Real.norm_of_nonneg dist_nonneg, dist_eq_norm_sub]; linarith
  have hGiter : ∀ m : ℕ, ∀ t ∈ closedBall (0 : ℂ) h, G^[m] (ψ t) = ψ (ξ ^ m * t) := fun m t ht => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, hGψ _ (by rw [mem_closedBall_zero_iff] at ht ⊢; rwa
        [hrot]), pow_succ']
      ring_nf
  -- the quotient
  let κ : ℕ → ℂ[X] := fun n => (P n).divX
  have hκ : ∀ n z, (κ n).eval z * z = F n z := fun n z => by
    have h1 := congrArg (Polynomial.eval z) (Polynomial.divX_mul_X_add (P n))
    have h2 : (P n).coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero, ← hP, hF0]
    rw [hP]; simpa [h2] using h1
  have hκ0 : ∀ n, (κ n).eval 0 = deriv (F n) 0 := fun n => by
    have h1 : F n = fun z => (κ n).eval z * z := funext fun z => (hκ n z).symm
    have h2 : HasDerivAt (fun z => (κ n).eval z * z) ((κ n).derivative.eval 0 * 0 + (κ n).eval 0 *
        1) 0 :=
      ((κ n).hasDerivAt 0).mul (hasDerivAt_id' 0)
    rw [h1, h2.deriv]; ring
  have hκCC : ∀ z ∈ K, CC 𝒰 (fun n z => (κ n).eval z) z (ψ (ξ * τ z) / z) := fun z hz => by
    have h1 : Tendsto (fun x : ℕ × ℂ => F x.1 x.2 / x.2) ((𝒰 : Filter ℕ) ×ˢ 𝓝 z) (𝓝 (ψ (ξ * τ z)
        / z)) :=
      Tendsto.div (hCC z hz) tendsto_snd (hK0 z hz)
    refine h1.congr' ?_
    have h2 : ∀ᶠ x : ℕ × ℂ in (𝒰 : Filter ℕ) ×ˢ 𝓝 z, x.2 ≠ 0 :=
      tendsto_snd.eventually (isOpen_ne.mem_nhds (hK0 z hz))
    filter_upwards [h2] with x hx
    rw [← hκ, mul_div_cancel_right₀ _ hx]
  obtain ⟨k, -, hka, hku⟩ := approx_lim (𝒰 := 𝒰) (K := K) (g := fun z => ψ (ξ * τ z) / z) κ
    fun η hη => CC.uniform hK hκCC hη
  have hkt : ∀ z ∈ hull K, Tendsto (fun n => (κ n).eval z) 𝒰 (𝓝 (k z)) := fun z hz => by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hku (ε / 2) (by linarith)] with n hn
    rw [dist_eq_norm_sub]; linarith [hn z hz]
  have hkG : ∀ z ∈ hull K, k z * z = G z := fun z hz =>
    tendsto_nhds_unique (((hkt z hz).mul_const z).congr fun n => hκ n z) (hGt z hz)
  have hk0 : k 0 = ξ := tendsto_nhds_unique (hkt 0 h0X) (by simpa only [hκ0] using hd)
  have hkq : k q = 1 := mul_right_cancel₀ hq (by rw [hkG q hqX, hGq, one_mul])
  -- iterates close to the identity
  have hω : ∀ η > 0, ∃ m : ℕ, 0 < m ∧ ∀ z ∈ K, ‖G^[m] z - z‖ ≤ η := fun η hη => by
    obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_closedBall 0 h).uniformContinuousOn_of_continuous hψc) η hη
    obtain ⟨m, hm, hm'⟩ := Near.exists_pow_near hξ hδ
    refine ⟨m, hm, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have ht' := hAs ht
    rw [hGiter m t ht', ← dist_eq_norm_sub]
    refine (hu _ (hAs (hrotA m t ht)) _ ht' ?_).le
    rw [mem_closedBall_zero_iff] at ht'
    rw [dist_eq_norm_sub, show ξ ^ m * t - t = -((1 - ξ ^ m) * t) by ring, norm_neg, norm_mul]
    nlinarith [norm_nonneg (1 - ξ ^ m), norm_nonneg t]
  have hωX : ∀ m : ℕ, ∀ η, (∀ z ∈ K, ‖G^[m] z - z‖ ≤ η) → ∀ z ∈ hull K, ‖G^[m] z - z‖ ≤ η :=
      fun m η hm z hz => by
    refine Approx.le (g := fun z => G^[m] z - z) (fun e he => ?_) hm hz
    obtain ⟨R, hR⟩ := hGa.iterate hK hGm m e he
    exact ⟨R - Polynomial.X, fun w hw => by
      have := hR w hw
      rw [Polynomial.eval_sub, Polynomial.eval_X, sub_sub_sub_cancel_right]; exact this⟩
  have hGne : ∀ z ∈ hull K, z ≠ 0 → G z ≠ 0 := fun z hz hz0 h1 => by
    obtain ⟨m, hm, hm'⟩ := hω (‖z‖ / 2) (by have := norm_pos_iff.2 hz0; linarith)
    have h2 := hωX m _ hm' z hz
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [Function.iterate_succ_apply, h1, Function.iterate_fixed hG0, zero_sub, norm_neg] at h2
    have := norm_pos_iff.2 hz0; linarith
  have hkne : ∀ z ∈ hull K, k z ≠ 0 := fun z hz h1 => by
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [hk0] at h1; rw [h1, norm_zero] at hξ; exact zero_ne_one hξ
    · exact hGne z hz hz0 (by rw [← hkG z hz, h1, zero_mul])
  obtain ⟨L, hLc, hL⟩ := approx_log hK hka hkne
  -- the connected set
  set S := ψ '' closedBall 0 h ∪ closedBall q ρ
  have hSX : S ⊆ hull K := union_subset hDX hbX
  have hSc : IsPreconnected S := by
    obtain ⟨y, hy⟩ : (sphere q ρ).Nonempty := NormedSpace.sphere_nonempty.2 hρ.le
    exact IsPreconnected.union y (image_mono ball_subset_closedBall (hsh hy))
        (sphere_subset_closedBall hy)
      ((convex_closedBall 0 h).isPreconnected.image _ hψc) (convex_closedBall q ρ).isPreconnected
  have h0S : (0 : ℂ) ∈ S := Or.inl ⟨0, mem_closedBall_self hh0.le, h0⟩
  have hqS : q ∈ S := Or.inr (mem_closedBall_self hρ.le)
  have hLe := log_values_eq_at_fixed_points hK hKne hK0 hGa hka hGm hG0 hGq hkG hLc hL
    hω hSX hSc h0S hqS
  exact hξ1 (by rw [← hk0, ← hkq, ← hL 0 h0X, ← hL q hqX, hLe])

end MLC.Crit

end

section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real Polynomial

namespace MLC.Crit
variable {𝒰 : Ultrafilter ℕ}

/-! ## 3. The limit domain -/

/-- What the area argument uses of a cusp chart `ψ` at `e` of the plane punctured at `E`: it lifts
disks, is a local
isometry from the punctured disk to the metric `lam`, and satisfies the bounds of [Jas26d, Lemmas
2.1(a), 2.3]. -/
structure Chart (E : Set ℂ) (lam : ℂ → ℝ) (Cu cl : ℝ → ℝ) (e : ℂ) (ψ : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ ψ (ball 0 1)
  zero : ψ 0 = e
  avoid : ∀ t ∈ ball (0 : ℂ) 1, t ≠ 0 → ψ t ∉ E
  lift : ∀ (z : ℂ) (r : ℝ), ball z r ⊆ Eᶜ → ∀ t ∈ ball (0 : ℂ) 1, t ≠ 0 → ψ t ∈ ball z r →
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball z r) ∧ g (ψ t) = t ∧ ∀ w ∈ ball z r, g w ∈ ball (0 :
        ℂ) 1 ∧ ψ (g w) = w
  metric : ∀ t ∈ ball (0 : ℂ) 1, t ≠ 0 → lam (ψ t) * (‖t‖ * Real.log (1 / ‖t‖) * ‖deriv ψ t‖) = 1
  upper : ∀ a < 1, ∀ t : ℂ, ‖t‖ ≤ a → ∀ e' ∈ E, e' ≠ e → ‖ψ t - e‖ ≤ Cu a * ‖e' - e‖
  lower : ∀ a < 1, ∀ t : ℂ, ‖t‖ ≤ a → ∀ e' ∈ E, e' ≠ e → cl a * ‖e - e'‖ ≤ ‖ψ t - e'‖
  der : ∀ s : ℝ, (∀ e' ∈ E, e' ≠ e → s ≤ ‖e' - e‖) → s ≤ ‖deriv ψ 0‖

/-- A sequence of counterexamples to Proposition 4.1 after Steps 1 and 2 of its proof, in the
units in which a closest
pair of the cycle is `0, 1`: `Q n` is the polynomial, `b n l` the point `P^l` of the cycle counted
from the one at `0`. -/
structure Seq (𝒰 : Ultrafilter ℕ) (ξ : ℂ) (η : ℝ) (Cu cl : ℝ → ℝ) (p : ℕ → ℕ) (E : ℕ → Set ℂ)
    (b : ℕ → ℕ → ℂ)
    (Q : ℕ → ℂ → ℂ) (ψ : ℕ → ℕ → ℂ → ℂ) (lam : ℕ → ℂ → ℝ) : Prop where
  xi_norm : ‖ξ‖ = 1
  xi_ne : ξ ≠ 1
  eta_pos : 0 < η
  cl_pos : ∀ a < 1, 0 < cl a
  p_pos : ∀ n, 0 < p n
  fin : ∀ n, (E n).Finite
  poly : ∀ n, ∃ P : ℂ[X], ∀ z, (Q n)^[p n] z = P.eval z
  Qd : ∀ n, Differentiable ℂ (Q n)
  b_zero : ∀ n, b n 0 = 0
  b_one : ∀ n, ∃ k, b n k = 1
  b_mem : ∀ n i, b n i ∈ E n
  fix : ∀ n i, (Q n)^[p n] (b n i) = b n i
  sep : ∀ n i, ∀ e ∈ E n, e ≠ b n i → η ≤ ‖e - b n i‖
  ne : ∀ n i, 0 < i → i < p n → b n i ≠ 0
  psi_per : ∀ n, ψ n (p n) = ψ n 0
  chart : ∀ n i, Chart (E n) (lam n) Cu cl (b n i) (ψ n i)
  rot : ∀ a < (1 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n in (𝒰 : Filter ℕ), ∀ l ≤ p n, ∃ (Φ : ℂ → ℂ) (ζ : ℂ),
    DifferentiableOn ℂ Φ (ball 0 a) ∧ ‖ζ‖ = 1 ∧ (l = p n → ‖ζ - ξ‖ ≤ ε) ∧ ∀ t ∈ ball (0 : ℂ) a,
      ‖Φ t‖ < 1 ∧ (t ≠ 0 → Φ t ≠ 0) ∧ (Q n)^[l] (ψ n 0 t) = ψ n l (Φ t) ∧ ‖Φ t - ζ * t‖ ≤ ε ∧
          ‖deriv Φ t - ζ‖ ≤ ε
  area : ∀ n, ∫⁻ z in (E n)ᶜ, ENNReal.ofReal (lam n z ^ 2) ≤ ENNReal.ofReal (4 * π * p n)

/-- The punctured unit disk. -/
noncomputable def Dst : Set ℂ := ball 0 1 \ {0}

lemma isOpen_Dst : IsOpen Dst := isOpen_ball.sdiff isClosed_singleton

lemma punctured_preconnected (c : ℂ) {r : ℝ} (hr : 0 < r) : IsPreconnected (ball c r \ {c}) := by
  have h1 : ball c r \ {c} = (fun s => c + exp s) '' {s | s.re < Real.log r} := by
    ext z
    constructor
    · rintro ⟨hz, hz'⟩
      have h2 : z - c ≠ 0 := sub_ne_zero.2 hz'
      refine ⟨log (z - c), ?_, by simp only [exp_log h2]; ring⟩
      rw [mem_ball_iff_norm] at hz
      change (log (z - c)).re < _
      rw [log_re]; exact Real.log_lt_log (norm_pos_iff.2 h2) hz
    · rintro ⟨s, hs, rfl⟩
      refine ⟨?_, fun h => exp_ne_zero s (add_left_cancel (h.trans (add_zero c).symm))⟩
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_exp]
      exact (Real.lt_log_iff_exp_lt hr).1 hs
  rw [h1]
  exact ((convex_halfSpace_re_lt _).isPreconnected).image _ (by fun_prop)

lemma cc_of {g : ℕ → ℂ → ℂ} {z w : ℂ} (h : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in (𝒰 : Filter ℕ),
    ∀ x ∈ ball z δ, g n x ∈ ball w ε) :
    CC 𝒰 g z w := by
  rw [CC, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h1⟩ := h ε hε
  filter_upwards [h1.prod_mk (ball_mem_nhds z hδ)] with x hx using hx.1 _ hx.2

lemma not_const {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) (hd : deriv f 0 ≠ 0) {t : ℂ}
    (ht : t ∈ ball (0 : ℂ) 1) :
    ¬ ∀ᶠ z in 𝓝 t, f z = f t := fun h => by
  have h1 := (hf.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const (v := f t)) (convex_ball 0 1).isPreconnected ht h
  have h2 : f =ᶠ[𝓝 0] fun _ => f t := h1.eventuallyEq_of_mem (ball_mem_nhds 0 one_pos)
  exact hd (by rw [h2.deriv_eq, deriv_const])

lemma image_open {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) (hd : deriv f 0 ≠ 0)
    {s : Set ℂ} (hs : IsOpen s)
    (h : s ⊆ ball 0 1) : IsOpen (f '' s) := by
  rcases (hf.analyticOnNhd isOpen_ball).is_constant_or_isOpen (convex_ball 0 1).isPreconnected
      with ⟨w, hw⟩ | h'
  · exfalso
    refine not_const hf hd (mem_ball_self one_pos) ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
    rw [hw z hz, hw 0 (mem_ball_self one_pos)]
  · exact h' s h hs

section
variable {ξ : ℂ} {η : ℝ} {Cu cl : ℝ → ℝ} {p : ℕ → ℕ} {E : ℕ → Set ℂ} {b : ℕ → ℕ → ℂ}
  {Q : ℕ → ℂ → ℂ} {ψ : ℕ → ℕ → ℂ → ℂ} {lam : ℕ → ℂ → ℝ}

/-- Limits of the charts at points of the cycle that stay bounded. -/
lemma Seq.chart_limit (H : Seq 𝒰 ξ η Cu cl p E b Q ψ lam) (i : ℕ → ℕ) {B : ℝ}
    (hB : ∀ᶠ n in (𝒰 : Filter ℕ), ‖b n (i n)‖ ≤ B) : ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧
      (∀ t ∈ ball (0 : ℂ) 1, CC 𝒰 (fun n => ψ n (i n)) t (f t)) ∧
      (∀ t ∈ ball (0 : ℂ) 1, CC 𝒰 (fun n => deriv (ψ n (i n))) t (deriv f t)) ∧
      Tendsto (fun n => b n (i n)) 𝒰 (𝓝 (f 0)) ∧ deriv f 0 ≠ 0 ∧ ∀ t ∈ ball (0 : ℂ) 1,
          t ≠ 0 → f t ≠ f 0 := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hsp : ∀ n, ∃ e ∈ E n, e ≠ b n (i n) ∧ ‖e - b n (i n)‖ ≤ max 1 ‖b n (i n)‖ := fun n => by
    obtain ⟨k, hk⟩ := H.b_one n
    by_cases h : b n (i n) = 0
    · exact ⟨1, hk ▸ H.b_mem n k, by rw [h]; exact one_ne_zero, by simp [h]⟩
    · exact ⟨0, H.b_zero n ▸ H.b_mem n 0, Ne.symm h, by simp⟩
  obtain ⟨f, hf, h1, h2⟩ := exists_limit (𝒰 := 𝒰) (g := fun n => ψ n (i n)) isOpen_ball (fun n =>
      (H.chart n _).diff)
    fun z hz => by
      rw [mem_ball_zero_iff] at hz
      refine ⟨(1 - ‖z‖) / 2, by linarith, B + |Cu ((1 + ‖z‖) / 2)| * max 1 B, hB.mono fun n hn w
          hw => ?_⟩
      obtain ⟨e, he, hne, hle⟩ := hsp n
      have h3 : ‖w‖ ≤ (1 + ‖z‖) / 2 := by
        rw [mem_ball_iff_norm] at hw
        have := norm_add_le (w - z) z
        rw [sub_add_cancel] at this; linarith
      have h4 := (H.chart n (i n)).upper _ (by linarith) w h3 e he hne
      have h5 : Cu ((1 + ‖z‖) / 2) * ‖e - b n (i n)‖ ≤ |Cu ((1 + ‖z‖) / 2)| * max 1 B := by
        gcongr
        · exact le_abs_self _
        · exact hle.trans (max_le_max le_rfl hn)
      have h6 := norm_add_le (ψ n (i n) w - b n (i n)) (b n (i n))
      rw [sub_add_cancel] at h6; linarith
  have h3 : Tendsto (fun n => b n (i n)) 𝒰 (𝓝 (f 0)) :=
    ((h1 0 h0).pt tendsto_const_nhds).congr fun n => (H.chart n _).zero
  have h4 : η ≤ ‖deriv f 0‖ := ge_of_tendsto ((h2 0 h0).pt tendsto_const_nhds).norm
    (Eventually.of_forall fun n => (H.chart n _).der η (H.sep n (i n)))
  have h5 : deriv f 0 ≠ 0 := norm_pos_iff.1 (H.eta_pos.trans_le h4)
  refine ⟨f, hf, h1, h2, h3, h5, fun t ht ht0 he => ?_⟩
  have h6 : 0 < ‖t‖ := norm_pos_iff.2 ht0
  rw [mem_ball_zero_iff] at ht
  have hr : 0 < min ‖t‖ (1 - ‖t‖) := lt_min h6 (by linarith)
  have hs : ball t (min ‖t‖ (1 - ‖t‖)) ⊆ ball 0 1 := fun x hx => by
    rw [mem_ball_iff_norm] at hx
    have := norm_add_le (x - t) t
    rw [sub_add_cancel] at this
    rw [mem_ball_zero_iff]; linarith [min_le_right ‖t‖ (1 - ‖t‖)]
  obtain ⟨δ, hδ, h7⟩ := hit hr (fun n => (H.chart n (i n)).diff.mono hs) (hf.mono hs)
      (fun z hz => h1 z (hs hz))
    (not_const hf h5 (by rwa [mem_ball_zero_iff]))
  obtain ⟨n, h8, h9⟩ := (h7.and (h3.eventually_mem (ball_mem_nhds _ hδ))).exists
  rw [← he] at h9
  obtain ⟨x, hx, hx'⟩ := h8 h9
  refine (H.chart n (i n)).avoid x (hs hx) ?_ (hx' ▸ H.b_mem n _)
  rintro rfl
  rw [mem_ball_iff_norm, zero_sub, norm_neg] at hx
  exact absurd (min_le_left ‖t‖ (1 - ‖t‖)) (not_le.2 hx)

/-- The limit chart at `0` and its properties; `f '' Dst` is the domain `Ω` of the paper. -/
structure Lim (𝒰 : Ultrafilter ℕ) (ψ : ℕ → ℕ → ℂ → ℂ) (f : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ f (ball 0 1)
  cc : ∀ t ∈ ball (0 : ℂ) 1, CC 𝒰 (fun n => ψ n 0) t (f t)
  cc' : ∀ t ∈ ball (0 : ℂ) 1, CC 𝒰 (fun n => deriv (ψ n 0)) t (deriv f t)
  zero : f 0 = 0
  der : deriv f 0 ≠ 0
  ne : ∀ t ∈ ball (0 : ℂ) 1, t ≠ 0 → f t ≠ 0

lemma Seq.exists_lim (H : Seq 𝒰 ξ η Cu cl p E b Q ψ lam) : ∃ f, Lim 𝒰 ψ f := by
  obtain ⟨f, h1, h2, h3, h4, h5, h6⟩ := H.chart_limit (fun _ => 0) (B := 0) (Eventually.of_forall
      fun n => by simp [H.b_zero])
  have h7 : f 0 = 0 := tendsto_nhds_unique h4 (by simp only [H.b_zero]; exact tendsto_const_nhds)
  exact ⟨f, h1, h2, h3, h7, h5, fun t ht h0 => h7 ▸ h6 t ht h0⟩

variable {f : ℂ → ℂ}

/-- Points near `f t₀` are `ψ n 0 t` with `t` near `t₀`. -/
lemma Seq.near (H : Seq 𝒰 ξ η Cu cl p E b Q ψ lam) (L : Lim 𝒰 ψ f) {t₀ : ℂ} (ht : t₀ ∈ ball (0 :
    ℂ) 1) {r : ℝ}
    (hr : 0 < r) : ∃ δ > 0, ∀ᶠ n in (𝒰 : Filter ℕ), ∀ x ∈ ball (f t₀) δ, ∃ t ∈ ball t₀ r ∩ ball 0
        1, ψ n 0 t = x := by
  rw [mem_ball_zero_iff] at ht
  have hr' : 0 < min r (1 - ‖t₀‖) := lt_min hr (by linarith)
  have hs : ball t₀ (min r (1 - ‖t₀‖)) ⊆ ball 0 1 := fun x hx => by
    rw [mem_ball_iff_norm] at hx
    have := norm_add_le (x - t₀) t₀
    rw [sub_add_cancel] at this
    rw [mem_ball_zero_iff]; linarith [min_le_right r (1 - ‖t₀‖)]
  obtain ⟨δ, hδ, h⟩ := hit hr' (fun n => (H.chart n 0).diff.mono hs) (L.diff.mono hs)
      (fun z hz => L.cc z (hs hz))
    (not_const L.diff L.der (by rwa [mem_ball_zero_iff]))
  refine ⟨δ, hδ, h.mono fun n hn x hx => ?_⟩
  obtain ⟨t, h1, h2⟩ := hn hx
  exact ⟨t, ⟨ball_subset_ball (min_le_left _ _) h1, hs h1⟩, h2⟩

/-- The limit of the return: `G (f t) = f (ξ t)`. -/
lemma Seq.ret (H : Seq 𝒰 ξ η Cu cl p E b Q ψ lam) (L : Lim 𝒰 ψ f) {t₀ : ℂ} (ht : t₀ ∈ ball (0 : ℂ)
    1) :
    CC 𝒰 (fun n => (Q n)^[p n]) (f t₀) (f (ξ * t₀)) := by
  have hx : ξ * t₀ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff] at ht ⊢; rwa [norm_mul, H.xi_norm, one_mul]
  refine cc_of fun ε hε => ?_
  obtain ⟨r, hr, h1⟩ := (L.cc _ hx).eventually (ball_mem_nhds _ hε)
  have ht' := mem_ball_zero_iff.1 ht
  obtain ⟨δ, hδ, h2⟩ := H.near L ht (r := min (r / 4) ((1 - ‖t₀‖) / 2)) (lt_min (by linarith)
      (by linarith))
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h1, h2, H.rot ((1 + ‖t₀‖) / 2) (by linarith) (r / 4) (by linarith)]
      with n hn1 hn2 hn3 x hx
  obtain ⟨t, ⟨h3, -⟩, rfl⟩ := hn2 x hx
  obtain ⟨Φ, ζ, -, hζ, hζ', h4⟩ := hn3 (p n) le_rfl
  rw [mem_ball_iff_norm] at h3
  have h3a := h3.trans_le (min_le_left _ _)
  have h3b := h3.trans_le (min_le_right _ _)
  have h5 : ‖t‖ < (1 + ‖t₀‖) / 2 := by
    have := norm_add_le (t - t₀) t₀
    rw [sub_add_cancel] at this; linarith
  obtain ⟨-, -, h6, h7, -⟩ := h4 t (mem_ball_zero_iff.2 h5)
  simp only [h6, H.psi_per]
  refine hn1 _ (mem_ball_iff_norm.2 ?_)
  have h8 : Φ t - ξ * t₀ = (Φ t - ζ * t) + (ζ - ξ) * t + ξ * (t - t₀) := by ring
  rw [h8]
  refine (norm_add₃_le).trans_lt ?_
  rw [norm_mul, norm_mul, H.xi_norm, one_mul]
  have h9 := hζ' rfl
  have h10 : ‖ζ - ξ‖ * ‖t‖ ≤ r / 4 * 1 := by gcongr; linarith
  linarith

lemma Seq.deriv_ret (H : Seq 𝒰 ξ η Cu cl p E b Q ψ lam) :
    Tendsto (fun n => deriv ((Q n)^[p n]) 0) 𝒰 (𝓝 ξ) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [H.rot (1 / 2) (by norm_num) (ε / 3) (by linarith)] with n hn
  obtain ⟨Φ, ζ, hΦ, hζ, hζ', h4⟩ := hn (p n) le_rfl
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 2) := mem_ball_self (by norm_num)
  have hψ0 := (H.chart n 0).zero
  rw [H.b_zero] at hψ0
  have h1 := h4 0 h0
  have hF0 : (Q n)^[p n] 0 = 0 := by simpa [H.b_zero] using H.fix n 0
  have hΦ0 : Φ 0 = 0 := by
    by_contra hne
    have h2 := (H.chart n 0).avoid (Φ 0) (mem_ball_zero_iff.2 h1.1) hne
    rw [← H.psi_per, ← h1.2.2.1, hψ0, hF0] at h2
    exact h2 (H.b_zero n ▸ H.b_mem n 0)
  have hψd : HasDerivAt (ψ n 0) (deriv (ψ n 0) 0) 0 :=
    ((H.chart n 0).diff.differentiableAt (ball_mem_nhds 0 one_pos)).hasDerivAt
  have hΦd : HasDerivAt Φ (deriv Φ 0) 0 := (hΦ.differentiableAt (ball_mem_nhds 0 (by
      norm_num))).hasDerivAt
  have hFd : HasDerivAt (Q n)^[p n] (deriv ((Q n)^[p n]) 0) (ψ n 0 0) := by
    rw [hψ0]; exact ((H.Qd n).iterate (p n)).differentiableAt.hasDerivAt
  have h5 := hFd.comp 0 hψd
  have h6 : HasDerivAt (ψ n 0 ∘ Φ) (deriv (ψ n 0) 0 * deriv Φ 0) 0 := by
    have : HasDerivAt (ψ n 0) (deriv (ψ n 0) 0) (Φ 0) := by rwa [hΦ0]
    exact this.comp 0 hΦd
  have h7 : (Q n)^[p n] ∘ ψ n 0 =ᶠ[𝓝 0] ψ n 0 ∘ Φ := by
    filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    have := (h4 t ht).2.2.1
    rwa [H.psi_per] at this
  have h8 := h5.unique (h6.congr_of_eventuallyEq h7)
  have h9 : deriv (ψ n 0) 0 ≠ 0 := norm_pos_iff.1 (H.eta_pos.trans_le ((H.chart n 0).der η (H.sep
      n 0)))
  have h10 : deriv ((Q n)^[p n]) 0 = deriv Φ 0 := mul_right_cancel₀ h9 (by rw [h8, mul_comm])
  rw [h10, dist_eq_norm_sub]
  calc ‖deriv Φ 0 - ξ‖ = ‖(deriv Φ 0 - ζ) + (ζ - ξ)‖ := by ring_nf
    _ ≤ _ := norm_add_le _ _
    _ < ε := by linarith [h1.2.2.2.2, hζ' rfl]

/-- No fixed point of the return other than `0` in the filled domain. -/
lemma Seq.no_circle (H : Seq 𝒰 ξ η Cu cl p E b Q ψ lam) (L : Lim 𝒰 ψ f) {i : ℕ → ℕ} {q : ℂ}
    (hq : q ≠ 0)
    (hx : Tendsto (fun n => b n (i n)) 𝒰 (𝓝 q)) {ρ : ℝ} (hρ : 0 < ρ) (hs : sphere q ρ ⊆ f '' Dst)
        : False :=
  no_second_fixed H.poly (fun n => by simpa [H.b_zero] using H.fix n 0) H.deriv_ret H.xi_norm
      H.xi_ne L.diff L.zero L.ne
    (fun _ ht => H.ret L ht) hq hρ (hs.trans (image_mono sdiff_subset)) hx fun n => H.fix n _

/-- Values of the limit chart are not limits of points of `E n`. -/
lemma Seq.away (H : Seq 𝒰 ξ η Cu cl p E b Q ψ lam) (L : Lim 𝒰 ψ f) {z : ℂ} (hz : z ∈ f '' Dst) :
    ∃ r > 0, ∀ᶠ n in (𝒰 : Filter ℕ), ball z r ⊆ (E n)ᶜ := by
  obtain ⟨t, ⟨ht, ht0⟩, rfl⟩ := hz
  obtain ⟨δ, hδ, h⟩ := H.near L ht (norm_pos_iff.2 ht0)
  refine ⟨δ, hδ, h.mono fun n hn x hx => ?_⟩
  obtain ⟨s, ⟨h1, h2⟩, rfl⟩ := hn x hx
  refine (H.chart n 0).avoid s h2 ?_
  rintro rfl
  simp at h1

/-- The domain is relatively closed in the set of points away from `E n`: lifting of disks. -/
lemma Seq.closed (H : Seq 𝒰 ξ η Cu cl p E b Q ψ lam) (L : Lim 𝒰 ψ f) {z₀ z₁ : ℂ} {r : ℝ}
    (hE : ∀ᶠ n in (𝒰 : Filter ℕ), ball z₀ r ⊆ (E n)ᶜ) (hz : z₁ ∈ ball z₀ r) (h1 : z₁ ∈ f '' Dst)
        : z₀ ∈ f '' Dst := by
  have hr : 0 < r := nonempty_ball.1 ⟨_, hz⟩
  obtain ⟨t₁, ⟨ht, ht0⟩, rfl⟩ := h1
  have ht' := mem_ball_zero_iff.1 ht
  have ht0' : 0 < ‖t₁‖ := norm_pos_iff.2 ht0
  set a := (1 + ‖t₁‖) / 2
  obtain ⟨δ, hδ, h2⟩ := H.near L ht (r := min ‖t₁‖ ((1 - ‖t₁‖) / 2)) (lt_min ht0' (by linarith))
  have h3 : ∀ᶠ n in (𝒰 : Filter ℕ), ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball z₀ r) ∧ ‖g (f t₁)‖ ≤ a ∧
      ∀ w ∈ ball z₀ r, g w ∈ ball (0 : ℂ) 1 ∧ ψ n 0 (g w) = w := by
    filter_upwards [hE, h2] with n hn hn2
    obtain ⟨t, ⟨h4, h5⟩, h6⟩ := hn2 _ (mem_ball_self hδ)
    rw [mem_ball_iff_norm] at h4
    have h4a := h4.trans_le (min_le_left _ _)
    have h4b := h4.trans_le (min_le_right _ _)
    obtain ⟨g, hg, hg1, hg2⟩ := (H.chart n 0).lift z₀ r hn t h5 (by
      rintro rfl; rw [zero_sub, norm_neg] at h4a; exact lt_irrefl _ h4a) (by rwa [h6])
    refine ⟨g, hg, ?_, hg2⟩
    rw [← h6, hg1]
    have := norm_add_le (t - t₁) t₁
    rw [sub_add_cancel] at this
    simp only [a]; linarith
  classical
  let g : ℕ → ℂ → ℂ := fun n => if h : ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball z₀ r)
      ∧ ‖g (f t₁)‖ ≤ a ∧
      ∀ w ∈ ball z₀ r, g w ∈ ball (0 : ℂ) 1 ∧ ψ n 0 (g w) = w then h.choose else 0
  have hg : ∀ᶠ n in (𝒰 : Filter ℕ), DifferentiableOn ℂ (g n) (ball z₀ r) ∧ ‖g n (f t₁)‖ ≤ a ∧
      ∀ w ∈ ball z₀ r, g n w ∈ ball (0 : ℂ) 1 ∧ ψ n 0 (g n w) = w := h3.mono fun n hn => by
    simp only [g, dite_eq_left hn]; exact hn.choose_spec
  have hgd : ∀ n, DifferentiableOn ℂ (g n) (ball z₀ r) := fun n => by
    by_cases h : ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball z₀ r) ∧ ‖g (f t₁)‖ ≤ a ∧
      ∀ w ∈ ball z₀ r, g w ∈ ball (0 : ℂ) 1 ∧ ψ n 0 (g w) = w
    · simp only [g, dite_eq_left h]; exact h.choose_spec.1
    · simp only [g, dite_eq_right h]; exact differentiableOn_const 0
  obtain ⟨G, hG, hc, -⟩ := exists_limit (𝒰 := 𝒰) isOpen_ball hgd fun z hz => by
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isOpen_ball z hz
    exact ⟨ε, hε, 1, hg.mono fun n hn w hw => (mem_ball_zero_iff.1 (hn.2.2 w (hb hw)).1).le⟩
  have hG1 : ∀ w ∈ ball z₀ r, ‖G w‖ ≤ 1 := fun w hw => le_of_tendsto ((hc w hw).pt
      tendsto_const_nhds).norm
    (hg.mono fun n hn => (mem_ball_zero_iff.1 (hn.2.2 w hw).1).le)
  have hz0 : z₀ ∈ ball z₀ r := mem_ball_self hr
  have hG2 : ‖G z₀‖ < 1 := by
    refine lt_of_le_of_ne (hG1 _ hz0) fun he => ?_
    have h5 := norm_eqOn_of_isPreconnected_of_isMaxOn (convex_ball z₀ r).isPreconnected
        isOpen_ball hG hz0
      (fun w hw => by simpa [he] using hG1 w hw) hz
    have h6 : ‖G (f t₁)‖ ≤ a := le_of_tendsto ((hc _ hz).pt tendsto_const_nhds).norm (hg.mono fun
        n hn => hn.2.1)
    simp only [Function.comp_apply, Function.const_apply, he] at h5
    rw [h5] at h6; simp only [a] at h6; linarith
  have h7 : f (G z₀) = z₀ := by
    refine tendsto_nhds_unique ((L.cc _ (mem_ball_zero_iff.2 hG2)).pt ((hc _ hz0).pt
        tendsto_const_nhds)) ?_
    exact tendsto_const_nhds.congr' (hg.mono fun n hn => (hn.2.2 _ hz0).2.symm)
  refine ⟨G z₀, ⟨mem_ball_zero_iff.2 hG2, fun h0 => ?_⟩, h7⟩
  rw [mem_singleton_iff] at h0
  rw [h0, L.zero] at h7
  obtain ⟨n, hn⟩ := hE.exists
  exact hn hz0 (h7 ▸ H.b_zero n ▸ H.b_mem n 0)

lemma Lim.isOpen (L : Lim 𝒰 ψ f) : IsOpen (f '' Dst) := image_open L.diff L.der isOpen_Dst
    sdiff_subset

lemma Seq.subset (H : Seq 𝒰 ξ η Cu cl p E b Q ψ lam) (L : Lim 𝒰 ψ f) {V : Set ℂ} (hV :
    IsPreconnected V)
    (hE : ∀ z ∈ V, ∃ r > 0, ∀ᶠ n in (𝒰 : Filter ℕ), ball z r ⊆ (E n)ᶜ) (h : (V ∩ f ''
        Dst).Nonempty) : V ⊆ f '' Dst := by
  refine hV.subset_of_closure_inter_subset L.isOpen h fun z hz => ?_
  obtain ⟨r, hr, h1⟩ := hE z hz.2
  obtain ⟨y, hy, hy'⟩ := Metric.mem_closure_iff.1 hz.1 r hr
  exact H.closed L h1 (by rwa [mem_ball, dist_comm]) hy

/-- **Disjointness**, [Jas26d, proof of Prop 4.1, Step 4]: a cusp at another point of the cycle
does not reach `Ω`. -/
lemma Seq.no_other (H : Seq 𝒰 ξ η Cu cl p E b Q ψ lam) (L : Lim 𝒰 ψ f) {i : ℕ → ℕ} {w : ℕ → ℂ}
    {s y : ℂ}
    (hi : ∀ᶠ n in (𝒰 : Filter ℕ), 0 < i n ∧ i n < p n) (hs : s ∈ Dst) (hw : Tendsto w 𝒰 (𝓝 s))
    (hy : Tendsto (fun n => ψ n (i n) (w n)) 𝒰 (𝓝 y)) (hyΩ : y ∈ f '' Dst) : False := by
  obtain ⟨hs1, hs0⟩ := hs
  have hs1' := mem_ball_zero_iff.1 hs1
  have hcl := H.cl_pos ((1 + ‖s‖) / 2) (by linarith)
  have hB : ∀ᶠ n in (𝒰 : Filter ℕ), ‖b n (i n)‖ ≤ (‖y‖ + 1) / cl ((1 + ‖s‖) / 2) := by
    filter_upwards [hi, hw.norm.eventually_lt_const (by linarith : ‖s‖ < (1 + ‖s‖) / 2),
      hy.norm.eventually_lt_const (by linarith : ‖y‖ < ‖y‖ + 1)] with n h1 h2 h3
    have h4 := (H.chart n (i n)).lower _ (by linarith) (w n) h2.le 0 (H.b_zero n ▸ H.b_mem n 0)
      (H.ne n _ h1.1 h1.2).symm
    rw [sub_zero, sub_zero] at h4
    rw [le_div_iff₀ hcl]; linarith
  obtain ⟨g, hg, hc, -, hb, hd, hne⟩ := H.chart_limit i hB
  have hgy : g s = y := tendsto_nhds_unique ((hc s hs1).pt hw) hy
  have hq : g 0 ≠ 0 := by
    have : η ≤ ‖g 0‖ := ge_of_tendsto hb.norm (hi.mono fun n hn => by
      have := H.sep n 0 _ (H.b_mem n (i n)) (by rw [H.b_zero]; exact H.ne n _ hn.1 hn.2)
      rwa [H.b_zero, sub_zero] at this)
    exact norm_pos_iff.1 (H.eta_pos.trans_le this)
  have hV : g '' Dst ⊆ f '' Dst := by
    refine H.subset L ((punctured_preconnected 0 one_pos).image g (hg.continuousOn.mono
        sdiff_subset)) ?_
      ⟨y, ⟨s, ⟨hs1, hs0⟩, hgy⟩, hyΩ⟩
    rintro _ ⟨t, ⟨ht, ht0⟩, rfl⟩
    have ht' := mem_ball_zero_iff.1 ht
    have hcl' := H.cl_pos ‖t‖ ht'
    have hη := H.eta_pos
    have hpos : 0 < ‖g t - g 0‖ := norm_pos_iff.2 (sub_ne_zero.2 (hne t ht ht0))
    refine ⟨min (cl ‖t‖ * η / 2) (‖g t - g 0‖ / 2), lt_min (by positivity) (by positivity), ?_⟩
    filter_upwards [Metric.tendsto_nhds.1 ((hc t ht).pt tendsto_const_nhds) (cl ‖t‖ * η / 2)
        (by positivity),
      Metric.tendsto_nhds.1 hb (‖g t - g 0‖ / 2) (by positivity)] with n h1 h2 x hx hxE
    rw [dist_eq_norm_sub] at h1 h2
    rw [mem_ball_iff_norm'] at hx
    by_cases hxb : x = b n (i n)
    · have h3 := norm_add_le (g t - x) (x - g 0)
      rw [sub_add_sub_cancel] at h3
      rw [← hxb] at h2
      linarith [min_le_right (cl ‖t‖ * η / 2) (‖g t - g 0‖ / 2)]
    · have h3 := (H.chart n (i n)).lower _ ht' t le_rfl x hxE hxb
      have h4 := H.sep n (i n) x hxE hxb
      rw [norm_sub_rev] at h4
      have h5 := norm_add_le (ψ n (i n) t - g t) (g t - x)
      rw [sub_add_sub_cancel] at h5
      have h6 : cl ‖t‖ * η ≤ cl ‖t‖ * ‖b n (i n) - x‖ := by gcongr
      linarith [min_le_left (cl ‖t‖ * η / 2) (‖g t - g 0‖ / 2)]
  obtain ⟨δ, hδ, h1⟩ := Metric.isOpen_iff.1 (image_open hg hd isOpen_ball subset_rfl) (g 0)
    ⟨0, mem_ball_self one_pos, rfl⟩
  refine H.no_circle L hq hb (ρ := δ / 2) (by linarith) fun x hx => ?_
  obtain ⟨t, ht, rfl⟩ := h1 (by rw [mem_ball, mem_sphere.1 hx]; linarith)
  refine hV ⟨t, ⟨ht, ?_⟩, rfl⟩
  rintro rfl
  simp at hx; linarith

/-- The point `1` is outside the filled domain: a disk about it misses `Ω`. -/
lemma Seq.at_one (H : Seq 𝒰 ξ η Cu cl p E b Q ψ lam) (L : Lim 𝒰 ψ f) : Disjoint (ball 1 η)
    (f '' Dst) := by
  choose k hk using H.b_one
  have h1E : ∀ n, (1 : ℂ) ∈ E n := fun n => hk n ▸ H.b_mem n (k n)
  have hη := H.eta_pos
  rw [Set.disjoint_left]
  intro z hz hzΩ
  have hz1 : z ≠ 1 := by
    rintro rfl
    obtain ⟨r, hr, h⟩ := H.away L hzΩ
    obtain ⟨n, hn⟩ := h.exists
    exact hn (mem_ball_self hr) (h1E n)
  have hV := H.subset L (V := ball 1 η \ {1}) (punctured_preconnected 1 hη) (fun x hx => by
    have hx1 : 0 < ‖x - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hx.2)
    have hx2 := mem_ball_iff_norm.1 hx.1
    refine ⟨min ‖x - 1‖ (η - ‖x - 1‖), lt_min hx1 (by linarith), Eventually.of_forall fun n y hy
        hyE => ?_⟩
    rw [mem_ball_iff_norm'] at hy
    by_cases hy1 : y = 1
    · rw [hy1] at hy; exact absurd (min_le_left _ _) (not_le.2 hy)
    · have h2 := H.sep n (k n) y hyE (by rwa [hk])
      rw [hk] at h2
      have h3 := norm_sub_le (x - 1) (x - y)
      rw [sub_sub_sub_cancel_left] at h3
      linarith [min_le_right ‖x - 1‖ (η - ‖x - 1‖)]) ⟨z, ⟨hz, hz1⟩, hzΩ⟩
  refine H.no_circle L (i := k) one_ne_zero (by simp only [hk]; exact tendsto_const_nhds) (ρ :=
      η / 2) (by linarith)
    fun x hx => hV ⟨?_, ?_⟩
  · rw [mem_ball, mem_sphere.1 hx]; linarith
  · rintro rfl; simp at hx; linarith

/-- A punctured disk about `0` lies in `Ω`. -/
lemma Seq.at_zero (H : Seq 𝒰 ξ η Cu cl p E b Q ψ lam) (L : Lim 𝒰 ψ f) : ball 0 η \ {0}
    ⊆ f '' Dst := by
  have hη := H.eta_pos
  refine H.subset L (punctured_preconnected 0 hη) (fun x hx => ?_) ?_
  · have hx1 : 0 < ‖x‖ := norm_pos_iff.2 hx.2
    have hx2 := mem_ball_zero_iff.1 hx.1
    refine ⟨min ‖x‖ (η - ‖x‖), lt_min hx1 (by linarith), Eventually.of_forall fun n y hy hyE => ?_⟩
    rw [mem_ball_iff_norm'] at hy
    by_cases hy1 : y = 0
    · rw [hy1, sub_zero] at hy; exact absurd (min_le_left _ _) (not_le.2 hy)
    · have h2 := H.sep n 0 y hyE (by rwa [H.b_zero])
      rw [H.b_zero, sub_zero] at h2
      have h3 := norm_sub_le x (x - y)
      rw [sub_sub_cancel] at h3
      linarith [min_le_right ‖x‖ (η - ‖x‖)]
  · obtain ⟨δ, hδ, h1⟩ := Metric.isOpen_iff.1 (image_open L.diff L.der isOpen_ball subset_rfl) (f 0)
      ⟨0, mem_ball_self one_pos, rfl⟩
    rw [L.zero] at h1
    have h2 : 0 < min δ η / 2 := by have := lt_min hδ hη; linarith
    have h3 : ‖((min δ η / 2 : ℝ) : ℂ)‖ = min δ η / 2 := by rw [norm_real, Real.norm_of_nonneg
        h2.le]
    have h4 : ((min δ η / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
    obtain ⟨t, ht, ht'⟩ := h1 (mem_ball_zero_iff.2 (by rw [h3]; linarith [min_le_left δ η]))
    refine ⟨_, ⟨mem_ball_zero_iff.2 (by rw [h3]; linarith [min_le_right δ η]), h4⟩, t, ⟨ht, ?_⟩,
        ht'⟩
    rintro rfl
    exact h4 (ht'.symm.trans L.zero)

end
end MLC.Crit

end

section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real Polynomial ENNReal

namespace MLC.Crit
variable {𝒰 : Ultrafilter ℕ}

/-! ## 4. The area argument -/

lemma exists_ulim_mem {K : Set ℂ} (hK : IsCompact K) {x : ℕ → ℂ} (h : ∀ᶠ n in (𝒰 : Filter ℕ),
    x n ∈ K) :
    ∃ y ∈ K, Tendsto x 𝒰 (𝓝 y) :=
  hK.ultrafilter_le_nhds (𝒰.map x) (by rw [Ultrafilter.coe_map, le_principal_iff, mem_map]; exact h)

lemma cc_continuousOn {g : ℕ → ℂ → ℂ} {G : ℂ → ℂ} {S : Set ℂ} (h : ∀ z ∈ S, CC 𝒰 g z (G z))
    : ContinuousOn G S := by
  intro z hz
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, h1⟩ := (h z hz).eventually (closedBall_mem_nhds (G z) (half_pos hε))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hδ), self_mem_nhdsWithin]
      with x hx hxS
  have : G x ∈ closedBall (G z) (ε / 2) :=
    isClosed_closedBall.mem_of_tendsto ((h x hxS).pt tendsto_const_nhds) (h1.mono fun m hm => hm x
        hx)
  rw [mem_closedBall] at this; linarith

/-- `u log (1/u)`, the reciprocal of the density of the punctured disk. -/
noncomputable def gg (u : ℝ) : ℝ := u * Real.log (1 / u)

lemma gg_pos {u : ℝ} (h0 : 0 < u) (h1 : u < 1) : 0 < gg u :=
  mul_pos h0 (Real.log_pos ((one_lt_div h0).2 h1))

lemma gg_cont {a₀ a₁ : ℝ} (h0 : 0 < a₀) : ContinuousOn gg (Icc a₀ a₁) := by
  unfold gg
  refine continuousOn_id.mul (ContinuousOn.log (continuousOn_const.div continuousOn_id fun x hx =>
      ?_) fun x hx => ?_)
  · exact (h0.trans_le hx.1).ne'
  · exact (one_div_pos.2 (h0.trans_le hx.1)).ne'

lemma gg_near {a₀ a₁ : ℝ} (h0 : 0 < a₀) (h1 : a₁ < 1) : ∃ ε > 0, ∀ u v d : ℝ, a₀ ≤ u → u ≤ a₁ → |v
    - u| ≤ ε →
    1 - ε ≤ d → 0 < v ∧ v < 1 ∧ gg v ≤ 2 * d * gg u := by
  rcases le_or_gt a₀ a₁ with hle | hlt
  swap
  · exact ⟨1, one_pos, fun u v d h2 h3 => absurd (h2.trans h3) (not_le.2 hlt)⟩
  have hI : IsCompact (Icc (a₀ / 2) ((1 + a₁) / 2)) := isCompact_Icc
  have hc := gg_cont (a₀ := a₀ / 2) (a₁ := (1 + a₁) / 2) (by linarith)
  obtain ⟨w, hw, hmin⟩ := hI.exists_isMinOn ⟨a₀, by constructor <;> linarith⟩ hc
  have hm : 0 < gg w := gg_pos (by linarith [hw.1]) (by linarith [hw.2])
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1 (hI.uniformContinuousOn_of_continuous hc)
      (gg w / 4) (by linarith)
  refine ⟨min (δ / 2) (min (1 / 4) (min (a₀ / 2) ((1 - a₁) / 2))), by
    refine lt_min (by linarith) (lt_min (by norm_num) (lt_min (by linarith) (by linarith))),
        fun u v d h2 h3 h4 h5 => ?_⟩
  have e1 := min_le_left (δ / 2) (min (1 / 4) (min (a₀ / 2) ((1 - a₁) / 2)))
  have e2 := (min_le_right (δ / 2) (min (1 / 4) (min (a₀ / 2) ((1 - a₁) / 2)))).trans (min_le_left
      _ _)
  have e3 := (min_le_right (δ / 2) (min (1 / 4) (min (a₀ / 2) ((1 - a₁) / 2)))).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have e4 := (min_le_right (δ / 2) (min (1 / 4) (min (a₀ / 2) ((1 - a₁) / 2)))).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  have h6 := abs_le.1 h4
  have hvI : v ∈ Icc (a₀ / 2) ((1 + a₁) / 2) := ⟨by linarith, by linarith⟩
  have huI : u ∈ Icc (a₀ / 2) ((1 + a₁) / 2) := ⟨by linarith, by linarith⟩
  have h7 := hu v hvI u huI (by rw [Real.dist_eq]; linarith)
  rw [Real.dist_eq] at h7
  have h8 := (abs_lt.1 h7).2
  have h9 : gg w ≤ gg u := hmin huI
  refine ⟨by linarith [hvI.1], by linarith [hvI.2], ?_⟩
  have h10 : 3 / 4 ≤ d := by linarith
  nlinarith

/-- **Landau's estimate near an omitted value**, from Schottky's theorem. -/
lemma landau (hS : Near.Schottky) : ∃ C : ℝ, 0 < C ∧ ∀ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) →
    (∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 ∧ g z ≠ 1) → ‖g 0‖ ≤ 1 → ‖deriv g 0‖ ≤ C * √‖g 0‖ := by
  obtain ⟨S, hS⟩ := hS 1
  refine ⟨4 * √(|S| + 1), by positivity, fun g hg h01 h1 => ?_⟩
  obtain ⟨l₀, -, hl₀, hl₀'⟩ := Koebe.exists_log hg fun z hz => (h01 z hz).1
  have hg0 : g 0 ≠ 0 := (h01 0 (mem_ball_self one_pos)).1
  let l : ℂ → ℂ := fun z => l₀ z + log (g 0)
  have hl : DifferentiableOn ℂ l (ball 0 1) := fun z hz =>
    ((hl₀ z hz).add_const _).differentiableAt.differentiableWithinAt
  have hl' : ∀ z ∈ ball (0 : ℂ) 1, exp (l z) = g z := fun z hz => by
    simp only [l]; rw [exp_add, hl₀' z hz, exp_log hg0, div_mul_cancel₀ _ hg0]
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  let v : ℂ → ℂ := fun z => exp (l z / 2)
  have hv : ∀ z ∈ ball (0 : ℂ) 1, v z * v z = g z := fun z hz => by
    simp only [v]; rw [← exp_add, add_halves, hl' z hz]
  have hvd : DifferentiableOn ℂ v (ball 0 1) := (hl.div_const 2).cexp
  have hvn : ∀ z ∈ ball (0 : ℂ) 1, ‖v z‖ = √‖g z‖ := fun z hz => by
    rw [← hv z hz, norm_mul, Real.sqrt_mul_self (norm_nonneg _)]
  have h2 : ‖deriv v 0‖ ≤ √(|S| + 1) / (1 / 2) := by
    refine norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num)
      ((hvd.mono (closedBall_subset_ball (by norm_num))).diffContOnCl_ball subset_rfl)
          fun z hz => ?_
    rw [mem_sphere_zero_iff_norm] at hz
    rw [hvn z (by rw [mem_ball_zero_iff, hz]; norm_num)]
    exact Real.sqrt_le_sqrt ((hS g hg h01 h1 z hz.le).trans (by linarith [le_abs_self S]))
  have h3 : HasDerivAt v (deriv v 0) 0 := (hvd.differentiableAt (ball_mem_nhds 0
      one_pos)).hasDerivAt
  have h4 : deriv g 0 = deriv v 0 * v 0 + v 0 * deriv v 0 := by
    refine ((h3.mul h3).congr_of_eventuallyEq ?_).deriv
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz using (hv z hz).symm
  rw [h4, show deriv v 0 * v 0 + v 0 * deriv v 0 = 2 * (deriv v 0 * v 0) by ring, norm_mul,
      norm_mul, hvn 0 h0]
  have h5 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h5]
  have := Real.sqrt_nonneg ‖g 0‖
  rw [div_eq_mul_inv] at h2
  norm_num at h2
  nlinarith

section
variable {ξ : ℂ} {η : ℝ} {Cu cl : ℝ → ℝ} {p : ℕ → ℕ} {E : ℕ → Set ℂ} {b : ℕ → ℕ → ℂ}
  {Q : ℕ → ℂ → ℂ} {ψ : ℕ → ℕ → ℂ → ℂ} {lam : ℕ → ℂ → ℝ} {f : ℂ → ℂ} {K : Set ℂ}

lemma Seq.cover (H : Seq 𝒰 ξ η Cu cl p E b Q ψ lam) (L : Lim 𝒰 ψ f) (hK : IsCompact K)
    (hKs : K ⊆ f '' Dst) :
    ∃ a₀ a₁ : ℝ, 0 < a₀ ∧ a₁ < 1 ∧ ∀ᶠ n in (𝒰 : Filter ℕ), ∀ w ∈ K, ∃ t : ℂ, a₀ ≤ ‖t‖ ∧ ‖t‖ ≤ a₁ ∧
        ψ n 0 t = w := by
  refine hK.induction_on (p := fun s => ∃ a₀ a₁ : ℝ, 0 < a₀ ∧ a₁ < 1 ∧ ∀ᶠ n in (𝒰 : Filter ℕ),
      ∀ w ∈ s,
    ∃ t : ℂ, a₀ ≤ ‖t‖ ∧ ‖t‖ ≤ a₁ ∧ ψ n 0 t = w) ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by simp⟩
        ?_ ?_ fun z hz => ?_
  · rintro s t hst ⟨a₀, a₁, h0, h1, h⟩
    exact ⟨a₀, a₁, h0, h1, h.mono fun n hn w hw => hn w (hst hw)⟩
  · rintro s t ⟨a₀, a₁, h0, h1, h⟩ ⟨a₀', a₁', h0', h1', h'⟩
    refine ⟨min a₀ a₀', max a₁ a₁', lt_min h0 h0', max_lt h1 h1', (h.and h').mono fun n hn w hw =>
        ?_⟩
    rcases hw with hw | hw
    · obtain ⟨t, h2, h3, h4⟩ := hn.1 w hw
      exact ⟨t, (min_le_left _ _).trans h2, h3.trans (le_max_left _ _), h4⟩
    · obtain ⟨t, h2, h3, h4⟩ := hn.2 w hw
      exact ⟨t, (min_le_right _ _).trans h2, h3.trans (le_max_right _ _), h4⟩
  · obtain ⟨t₀, ⟨ht, ht0⟩, rfl⟩ := hKs hz
    have h0 : 0 < ‖t₀‖ := norm_pos_iff.2 ht0
    have h1 := mem_ball_zero_iff.1 ht
    obtain ⟨δ, hδ, h⟩ := H.near L ht (r := min (‖t₀‖ / 2) ((1 - ‖t₀‖) / 2)) (lt_min (by linarith)
        (by linarith))
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hδ), ‖t₀‖ / 2, (1 + ‖t₀‖) / 2,
        by linarith, by linarith,
      h.mono fun n hn w hw => ?_⟩
    obtain ⟨t, ⟨h2, -⟩, h3⟩ := hn w hw
    rw [mem_ball_iff_norm] at h2
    have h4 := norm_add_le (t - t₀) t₀
    rw [sub_add_cancel] at h4
    have h5 := norm_sub_le t (t - t₀)
    rw [sub_sub_cancel] at h5
    exact ⟨t, by linarith [min_le_left (‖t₀‖ / 2) ((1 - ‖t₀‖) / 2)],
      by linarith [min_le_right (‖t₀‖ / 2) ((1 - ‖t₀‖) / 2)], h3⟩

lemma rot_mem {ξ t : ℂ} (hξ : ‖ξ‖ = 1) (ht : t ∈ ball (0 : ℂ) 1) (m : ℕ) : ξ ^ m * t ∈ ball (0 :
    ℂ) 1 := by
  rw [mem_ball_zero_iff] at ht ⊢; rwa [norm_mul, norm_pow, hξ, one_pow, one_mul]

lemma Seq.ret_iter (H : Seq 𝒰 ξ η Cu cl p E b Q ψ lam) (L : Lim 𝒰 ψ f) {t : ℂ} (ht : t ∈ ball (0 :
    ℂ) 1) (m : ℕ) :
    CC 𝒰 (fun n => ((Q n)^[p n])^[m]) (f t) (f (ξ ^ m * t)) := by
  have := CC.iter (𝒰 := 𝒰) (g := fun n => (Q n)^[p n]) (z := fun m => f (ξ ^ m * t)) (fun m => by
    have h := H.ret L (rot_mem H.xi_norm ht m)
    rwa [← mul_assoc, ← pow_succ'] at h) m
  simpa using this

/-- **Injectivity of the return** on compact subsets of `Ω`, by iterates close to the identity. -/
lemma Seq.inj (H : Seq 𝒰 ξ η Cu cl p E b Q ψ lam) (L : Lim 𝒰 ψ f) (hK : IsCompact K)
    (hKs : K ⊆ f '' Dst) :
    ∀ᶠ n in (𝒰 : Filter ℕ), InjOn (Q n)^[p n] K := by
  by_contra hcon
  rw [← Ultrafilter.eventually_not] at hcon
  have h1 : ∀ n, ∃ x y : ℂ, ¬ InjOn (Q n)^[p n] K → x ∈ K ∧ y ∈ K ∧ x ≠ y ∧ (Q n)^[p n] x =
      (Q n)^[p n] y := fun n => by
    by_cases h : InjOn (Q n)^[p n] K
    · exact ⟨0, 0, fun h' => absurd h h'⟩
    · have h' := h
      simp only [InjOn, not_forall] at h'
      obtain ⟨x, hx, y, hy, he, hne⟩ := h'
      exact ⟨x, y, fun _ => ⟨hx, hy, hne, he⟩⟩
  choose x y hxy using h1
  have h2 := hcon.mono fun n hn => hxy n hn
  obtain ⟨X, hX, hxX⟩ := exists_ulim_mem hK (h2.mono fun n hn => hn.1)
  obtain ⟨Y, hY, hyY⟩ := exists_ulim_mem hK (h2.mono fun n hn => hn.2.1)
  obtain ⟨s, ⟨hs, -⟩, rfl⟩ := hKs hX
  obtain ⟨t, ⟨ht, -⟩, rfl⟩ := hKs hY
  have hit' : ∀ m : ℕ, 0 < m → f (ξ ^ m * s) = f (ξ ^ m * t) := fun m hm => by
    refine tendsto_nhds_unique ((H.ret_iter L hs m).pt hxX) (((H.ret_iter L ht m).pt hyY).congr' ?_)
    refine h2.mono fun n hn => ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    simp only [Function.iterate_succ_apply, hn.2.2.2]
  have hs' := mem_ball_zero_iff.1 hs
  have ht' := mem_ball_zero_iff.1 ht
  -- a common compact disk
  set a := (1 + max ‖s‖ ‖t‖) / 2
  have hm1 : max ‖s‖ ‖t‖ < 1 := max_lt hs' ht'
  have ha1 : a < 1 := by simp only [a]; linarith
  have hsa : ‖s‖ < a := by simp only [a]; linarith [le_max_left ‖s‖ ‖t‖]
  have hta : ‖t‖ < a := by simp only [a]; linarith [le_max_right ‖s‖ ‖t‖]
  have ha0 : 0 < a := (norm_nonneg s).trans_lt hsa
  have hfu := (isCompact_closedBall (0 : ℂ) a).uniformContinuousOn_of_continuous
    (L.diff.continuousOn.mono (closedBall_subset_ball ha1))
  have hω : ∀ ε > 0, ∃ m : ℕ, 0 < m ∧ ∀ u : ℂ, ‖u‖ ≤ a → ‖f (ξ ^ m * u) - f u‖ < ε := fun ε hε => by
    obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1 hfu ε hε
    obtain ⟨m, hm, hm'⟩ := Near.exists_pow_near H.xi_norm hδ
    refine ⟨m, hm, fun u hu' => ?_⟩
    rw [← dist_eq_norm_sub]
    refine hu _ ?_ _ (mem_closedBall_zero_iff.2 hu') ?_
    · rwa [mem_closedBall_zero_iff, norm_mul, norm_pow, H.xi_norm, one_pow, one_mul]
    · rw [dist_eq_norm_sub, show ξ ^ m * u - u = -((1 - ξ ^ m) * u) by ring, norm_neg, norm_mul]
      nlinarith [norm_nonneg (1 - ξ ^ m), norm_nonneg u]
  have hst : f s = f t := by
    by_contra hne
    have h3 := norm_pos_iff.2 (sub_ne_zero.2 hne)
    obtain ⟨m, hm, h4⟩ := hω (‖f s - f t‖ / 2) (by linarith)
    have h5 := h4 s hsa.le
    have h6 := h4 t hta.le
    rw [hit' m hm] at h5
    have h7 : f s - f t = (f (ξ ^ m * t) - f t) - (f (ξ ^ m * t) - f s) := by ring
    have h8 := norm_sub_le (f (ξ ^ m * t) - f t) (f (ξ ^ m * t) - f s)
    rw [← h7] at h8; linarith
  -- near the common limit an iterate is close to the identity
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (image_open L.diff L.der (isOpen_ball (x := (0 : ℂ))
      (ε := a))
    (ball_subset_ball ha1.le)) (f s) ⟨s, mem_ball_zero_iff.2 hsa, rfl⟩
  set r := δ / 2
  have hr : 0 < r := by simp only [r]; linarith
  obtain ⟨m, hm, h4⟩ := hω (r / 32) (by linarith)
  have h5 : ∀ᶠ n in (𝒰 : Filter ℕ), ∀ z ∈ closedBall (f s) r, ‖((Q n)^[p n])^[m] z - z‖ ≤ r / 16
      := by
    refine compact_eventually (isCompact_closedBall _ _) fun z hz => ?_
    obtain ⟨u, hu, rfl⟩ := hb (closedBall_subset_ball (by simp only [r]; linarith) hz)
    rw [mem_ball_zero_iff] at hu
    obtain ⟨δ', hδ', h6⟩ := (H.ret_iter L (mem_ball_zero_iff.2 (hu.trans ha1)) m).eventually
      (ball_mem_nhds _ (by linarith : (0 : ℝ) < r / 64))
    refine ⟨min δ' (r / 64), lt_min hδ' (by linarith), h6.mono fun n hn x hx => ?_⟩
    have h7 := mem_ball_iff_norm.1 (hn x (ball_subset_ball (min_le_left _ _) hx))
    have h8 := (mem_ball_iff_norm'.1 hx).trans_le (min_le_right _ _)
    have h9 := (h4 u hu.le).le
    calc ‖((Q n)^[p n])^[m] x - x‖ = ‖(((Q n)^[p n])^[m] x - f (ξ ^ m * u)) + (f (ξ ^ m * u)
        - f u) + (f u - x)‖ := by
          ring_nf
      _ ≤ _ := norm_add₃_le
      _ ≤ r / 16 := by linarith
  have hyY' : Tendsto y 𝒰 (𝓝 (f s)) := hst ▸ hyY
  obtain ⟨n, ⟨⟨-, -, hne, he⟩, h6⟩, h7, h8⟩ := ((h2.and h5).and ((hxX.eventually_mem
      (ball_mem_nhds _
    (by linarith : (0 : ℝ) < r / 8))).and (hyY'.eventually_mem (ball_mem_nhds _ (by linarith : (0
        : ℝ) < r / 8))))).exists
  have h9 := Near.osc (g := fun z => ((Q n)^[p n])^[m] z - z) (a := y n) (ρ := r / 2) (C :=
      r / 16) (z := x n)
    ((((H.Qd n).iterate _).iterate _).sub differentiable_id).differentiableOn (fun z hz => h6 z (by
      rw [mem_ball] at hz h8
      rw [mem_closedBall]; linarith [dist_triangle z (y n) (f s)])) (by
      rw [mem_ball] at h7 h8 ⊢
      linarith [dist_triangle_right (x n) (y n) (f s)])
  have h10 : ((Q n)^[p n])^[m] (x n) = ((Q n)^[p n])^[m] (y n) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    simp only [Function.iterate_succ_apply, he]
  simp only [h10] at h9
  rw [sub_sub_sub_cancel_left, norm_sub_rev] at h9
  have h11 : 2 * (r / 16) / (r / 2) = 1 / 4 := by field_simp; norm_num
  rw [h11] at h9
  have := norm_pos_iff.2 (sub_ne_zero.2 hne)
  linarith

/-- **Disjointness of the images** `P^m (K)`, `0 ≤ m < p`. -/
lemma Seq.disj (H : Seq 𝒰 ξ η Cu cl p E b Q ψ lam) (L : Lim 𝒰 ψ f) (hK : IsCompact K)
    (hKs : K ⊆ f '' Dst) :
    ∀ᶠ n in (𝒰 : Filter ℕ), ∀ m l : ℕ, m < l → l < p n → ∀ x ∈ K, ∀ y ∈ K, (Q n)^[m] x ≠ (Q n)^[l]
        y := by
  by_contra hcon
  rw [← Ultrafilter.eventually_not] at hcon
  have h1 : ∀ n, ∃ (m l : ℕ) (x y : ℂ), (¬ ∀ m l : ℕ, m < l → l < p n → ∀ x ∈ K, ∀ y ∈ K,
      (Q n)^[m] x ≠ (Q n)^[l] y) →
      m < l ∧ l < p n ∧ x ∈ K ∧ y ∈ K ∧ (Q n)^[m] x = (Q n)^[l] y := fun n => by
    by_cases h : ∀ m l : ℕ, m < l → l < p n → ∀ x ∈ K, ∀ y ∈ K, (Q n)^[m] x ≠ (Q n)^[l] y
    · exact ⟨0, 0, 0, 0, fun h' => absurd h h'⟩
    · have h' := h
      push Not at h'
      obtain ⟨m, l, h1, h2, x, hx, y, hy, he⟩ := h'
      exact ⟨m, l, x, y, fun _ => ⟨h1, h2, hx, hy, he⟩⟩
  choose m l x y hxy using h1
  have h2 := hcon.mono fun n hn => hxy n hn
  obtain ⟨X, hX, hxX⟩ := exists_ulim_mem hK (h2.mono fun n hn => hn.2.2.1)
  obtain ⟨s, ⟨hs, hs0⟩, rfl⟩ := hKs hX
  obtain ⟨a₀, a₁, h0, h1, hcov⟩ := H.cover L hK hKs
  set ε := min (a₀ / 4) ((1 - a₁) / 4)
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hε1 : ε ≤ a₀ / 4 := min_le_left _ _
  have hε2 : ε ≤ (1 - a₁) / 4 := min_le_right _ _
  have h3 : ∀ᶠ n in (𝒰 : Filter ℕ), ∃ w : ℂ, w ∈ closedBall (0 : ℂ) ((1 + a₁) / 2)
      \ ball 0 (a₀ / 2) ∧
      ψ n (l n - m n) w = (Q n)^[p n] (x n) := by
    filter_upwards [h2, hcov, H.rot ((1 + a₁) / 2) (by linarith) ε hε] with n hn hn1 hn2
    obtain ⟨h4, h5, h6, h7, h8⟩ := hn
    obtain ⟨t, h9, h10, h11⟩ := hn1 _ h7
    obtain ⟨Φ, ζ, -, hζ, -, h12⟩ := hn2 (p n) le_rfl
    obtain ⟨Φ', ζ', -, hζ', -, h13⟩ := hn2 (l n - m n) (by omega)
    have h14 := h12 t (mem_ball_zero_iff.2 (by linarith))
    have key : ∀ (A B z : ℂ), ‖z‖ = 1 → ‖A - z * B‖ ≤ ε → ‖A‖ ≤ ‖B‖ + ε ∧ ‖B‖ - ε ≤ ‖A‖ :=
        fun A B z hz h => by
      have e1 := norm_add_le (A - z * B) (z * B)
      have e2 := norm_sub_le A (A - z * B)
      rw [sub_add_cancel, norm_mul, hz, one_mul] at e1
      rw [sub_sub_cancel, norm_mul, hz, one_mul] at e2
      constructor <;> linarith
    have h15 := key _ _ _ hζ h14.2.2.2.1
    have h16 := h13 (Φ t) (mem_ball_zero_iff.2 (by linarith))
    have h17 := key _ _ _ hζ' h16.2.2.2.1
    refine ⟨Φ' (Φ t), ⟨mem_closedBall_zero_iff.2 (by linarith), fun h => ?_⟩, ?_⟩
    · rw [mem_ball_zero_iff] at h; linarith
    · rw [← h16.2.2.1, ← H.psi_per, ← h14.2.2.1, h11, ← Function.iterate_add_apply]
      have e1 : l n - m n + p n = (p n - m n) + l n := by omega
      rw [e1, Function.iterate_add_apply, ← h8, ← Function.iterate_add_apply, Nat.sub_add_cancel
          (by omega)]
  have h4 : ∀ n, ∃ w : ℂ, (∃ w : ℂ, w ∈ closedBall (0 : ℂ) ((1 + a₁) / 2) \ ball 0 (a₀ / 2) ∧
      ψ n (l n - m n) w = (Q n)^[p n] (x n)) → w ∈ closedBall (0 : ℂ) ((1 + a₁) / 2)
          \ ball 0 (a₀ / 2) ∧
      ψ n (l n - m n) w = (Q n)^[p n] (x n) := fun n => by
    by_cases h : ∃ w : ℂ, w ∈ closedBall (0 : ℂ) ((1 + a₁) / 2) \ ball 0 (a₀ / 2) ∧
      ψ n (l n - m n) w = (Q n)^[p n] (x n)
    · obtain ⟨w, hw⟩ := h; exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose w hw using h4
  have h5 := h3.mono fun n hn => hw n hn
  obtain ⟨W, hW, hwW⟩ := exists_ulim_mem ((isCompact_closedBall (0 : ℂ) ((1 + a₁) / 2)).diff
    (isOpen_ball (x := (0 : ℂ)) (ε := a₀ / 2))) (h5.mono fun n hn => hn.1)
  have hW1 := mem_closedBall_zero_iff.1 hW.1
  refine H.no_other L (i := fun n => l n - m n) (w := w) (s := W) (y := f (ξ * s))
      (h2.mono fun n hn => ?_) ⟨mem_ball_zero_iff.2 (by linarith), ?_⟩ hwW
    (((H.ret L hs).pt hxX).congr' (h5.mono fun n hn => hn.2.symm)) ⟨ξ * s, ⟨?_, ?_⟩, rfl⟩
  · constructor <;> omega
  · rintro rfl; exact hW.2 (mem_ball_self (by linarith))
  · simpa using rot_mem H.xi_norm hs 1
  · exact mul_ne_zero (norm_pos_iff.1 (by rw [H.xi_norm]; exact one_pos)) hs0

/-- **The partial iterates are almost isometries** on compact subsets of `Ω`; a factor `2` is
enough. -/
lemma Seq.isom (H : Seq 𝒰 ξ η Cu cl p E b Q ψ lam) (L : Lim 𝒰 ψ f) (hK : IsCompact K)
    (hKs : K ⊆ f '' Dst) :
    ∀ᶠ n in (𝒰 : Filter ℕ), ∀ m ≤ p n, ∀ z ∈ K, (Q n)^[m] z ∉ E n ∧ 0 < lam n z ∧
      lam n z / 2 ≤ lam n ((Q n)^[m] z) * ‖deriv ((Q n)^[m]) z‖ := by
  obtain ⟨a₀, a₁, h0, h1, hcov⟩ := H.cover L hK hKs
  obtain ⟨ε, hε, hg⟩ := gg_near h0 h1
  filter_upwards [hcov, H.rot ((1 + a₁) / 2) (by linarith) ε hε] with n hn1 hn2 m hm z hz
  obtain ⟨t, h2, h3, rfl⟩ := hn1 z hz
  obtain ⟨Φ, ζ, hΦ, hζ, -, h4⟩ := hn2 m hm
  have hta : t ∈ ball (0 : ℂ) ((1 + a₁) / 2) := mem_ball_zero_iff.2 (by linarith)
  have ht1 : t ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (by linarith)
  have ht0 : t ≠ 0 := norm_pos_iff.1 (by linarith)
  obtain ⟨h5, h6, h7, h8, h9⟩ := h4 t hta
  have h6 := h6 ht0
  have hΦ1 : Φ t ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 h5
  have e1 := norm_add_le (Φ t - ζ * t) (ζ * t)
  have e2 := norm_sub_le (Φ t) (Φ t - ζ * t)
  rw [sub_add_cancel, norm_mul, hζ, one_mul] at e1
  rw [sub_sub_cancel, norm_mul, hζ, one_mul] at e2
  have e3 := norm_sub_le (deriv Φ t) (deriv Φ t - ζ)
  rw [sub_sub_cancel, hζ] at e3
  obtain ⟨-, -, h10⟩ := hg ‖t‖ ‖Φ t‖ ‖deriv Φ t‖ h2 h3 (abs_le.2 ⟨by linarith, by linarith⟩)
      (by linarith)
  have hm1 := (H.chart n 0).metric t ht1 ht0
  have hm2 := (H.chart n m).metric (Φ t) hΦ1 h6
  -- chain rule
  have d1 : HasDerivAt (ψ n 0) (deriv (ψ n 0) t) t :=
    ((H.chart n 0).diff.differentiableAt (isOpen_ball.mem_nhds ht1)).hasDerivAt
  have d2 : HasDerivAt (ψ n m) (deriv (ψ n m) (Φ t)) (Φ t) :=
    ((H.chart n m).diff.differentiableAt (isOpen_ball.mem_nhds hΦ1)).hasDerivAt
  have d3 : HasDerivAt Φ (deriv Φ t) t := (hΦ.differentiableAt (isOpen_ball.mem_nhds
      hta)).hasDerivAt
  have d4 : HasDerivAt (Q n)^[m] (deriv ((Q n)^[m]) (ψ n 0 t)) (ψ n 0 t) :=
    ((H.Qd n).iterate m).differentiableAt.hasDerivAt
  have d5 := (d4.comp t d1).unique ((d2.comp t d3).congr_of_eventuallyEq (by
    filter_upwards [isOpen_ball.mem_nhds hta] with u hu using (h4 u hu).2.2.1))
  have d6 := congrArg norm d5
  rw [norm_mul, norm_mul] at d6
  change lam n (ψ n 0 t) * (gg ‖t‖ * ‖deriv (ψ n 0) t‖) = 1 at hm1
  change lam n (ψ n m (Φ t)) * (gg ‖Φ t‖ * ‖deriv (ψ n m) (Φ t)‖) = 1 at hm2
  have g1 : 0 < gg ‖t‖ := gg_pos (by linarith) (by linarith)
  have g2 : 0 < gg ‖Φ t‖ := gg_pos (norm_pos_iff.2 h6) h5
  have g3 : 0 < ‖deriv (ψ n 0) t‖ := (norm_nonneg _).lt_of_ne' fun h
    => by rw [h] at hm1; simp at hm1
  have hl : 0 < lam n (ψ n 0 t) := by
    by_contra hle
    push Not at hle
    nlinarith [mul_pos g1 g3]
  rw [h7]
  refine ⟨(H.chart n m).avoid _ hΦ1 h6, hl, ?_⟩
  set A := lam n (ψ n 0 t)
  set B := lam n (ψ n m (Φ t))
  set D := ‖deriv ((Q n)^[m]) (ψ n 0 t)‖
  have key : B * D * (gg ‖Φ t‖ * ‖deriv (ψ n 0) t‖) = ‖deriv Φ t‖ := by
    calc B * D * (gg ‖Φ t‖ * ‖deriv (ψ n 0) t‖) = B * gg ‖Φ t‖ * (D * ‖deriv (ψ n 0) t‖) := by ring
      _ = (B * (gg ‖Φ t‖ * ‖deriv (ψ n m) (Φ t)‖)) * ‖deriv Φ t‖ := by rw [d6]; ring
      _ = _ := by rw [hm2, one_mul]
  have h11 : A / 2 * (gg ‖Φ t‖ * ‖deriv (ψ n 0) t‖) ≤ B * D * (gg ‖Φ t‖ * ‖deriv (ψ n 0) t‖) := by
    rw [key]
    calc A / 2 * (gg ‖Φ t‖ * ‖deriv (ψ n 0) t‖) ≤ A / 2 * (2 * ‖deriv Φ t‖ * gg ‖t‖ * ‖deriv (ψ n
        0) t‖) := by gcongr
      _ = (A * (gg ‖t‖ * ‖deriv (ψ n 0) t‖)) * ‖deriv Φ t‖ := by ring
      _ = _ := by rw [hm1, one_mul]
  exact le_of_mul_le_mul_right h11 (mul_pos g2 g3)

/-- **The area bound (4.3)**, up to a constant factor. -/
lemma Seq.area_le (H : Seq 𝒰 ξ η Cu cl p E b Q ψ lam) (L : Lim 𝒰 ψ f) (hK : IsCompact K)
    (hKs : K ⊆ f '' Dst) :
    ∀ᶠ n in (𝒰 : Filter ℕ), ∫⁻ z in K, ENNReal.ofReal (lam n z ^ 2 / 4) ≤ ENNReal.ofReal (4 * π)
        := by
  filter_upwards [H.inj L hK hKs, H.disj L hK hKs, H.isom L hK hKs] with n h1 h2 h3
  have hp := H.p_pos n
  have hinj : ∀ m < p n, InjOn (Q n)^[m] K := fun m hm x hx y hy he => h1 hx hy (by
    have : p n = (p n - m) + m := by omega
    rw [this, Function.iterate_add_apply, he, ← Function.iterate_add_apply])
  have hmeas : ∀ m, MeasurableSet ((Q n)^[m] '' K) := fun m =>
    (hK.image ((H.Qd n).iterate m).continuous).measurableSet
  have hone : ∀ m ∈ Finset.range (p n), ∫⁻ z in K, ENNReal.ofReal (lam n z ^ 2 / 4) ≤
      ∫⁻ z in (Q n)^[m] '' K, ENNReal.ofReal (lam n z ^ 2) := fun m hm => by
    rw [Finset.mem_range] at hm
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hK.measurableSet
      (f' := fun s => (ContinuousLinearMap.toSpanSingleton ℂ (deriv ((Q n)^[m])
          s)).restrictScalars ℝ)
      (fun s _ => (((H.Qd n).iterate m).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars
          ℝ).hasFDerivWithinAt)
      (hinj m hm)]
    refine setLIntegral_mono' hK.measurableSet fun z hz => ?_
    obtain ⟨-, h4, h5⟩ := h3 m hm.le z hz
    rw [Cyl.abs_det_smulRight, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (lam n z / 2) ^ 2 ≤ (lam n ((Q n)^[m] z) * ‖deriv ((Q n)^[m]) z‖) ^ 2 := by gcongr
    nlinarith
  have hsum := Finset.sum_le_sum hone
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← lintegral_biUnion_finset (fun m hm l hl
      hne => by
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    simp only [Finset.coe_range, mem_Iio] at hm hl
    rcases lt_or_gt_of_ne hne with h | h
    · exact h2 m l h hl x hx y hy he.symm
    · exact h2 l m h hm y hy x hx he) (fun m _ => hmeas m)] at hsum
  have h4 : ∫⁻ z in ⋃ m ∈ Finset.range (p n), (Q n)^[m] '' K, ENNReal.ofReal (lam n z ^ 2) ≤
      ENNReal.ofReal (4 * π * p n) := by
    refine (lintegral_mono_set ?_).trans (H.area n)
    refine iUnion₂_subset fun m hm => ?_
    rintro _ ⟨z, hz, rfl⟩
    exact (h3 m (Finset.mem_range.1 hm).le z hz).1
  have h5 := hsum.trans h4
  rw [mul_comm (4 * π) _, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast] at h5
  exact (ENNReal.mul_le_mul_iff_right (by exact_mod_cast hp.ne') (ENNReal.natCast_ne_top _)).1 h5

end
end MLC.Crit

end

section

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real Polynomial ENNReal

namespace MLC.Crit
variable {𝒰 : Ultrafilter ℕ}

/-! ## 5. Infinite area near an exit point -/

/-- `1/x` is not integrable at the end of an interval. -/
lemma lintegral_inv_top {a x₀ c : ℝ} (h : a < x₀) (hc : 0 < c) :
    ∫⁻ x in Ioo a x₀, ENNReal.ofReal (c / (x₀ - x)) = ⊤ := by
  by_contra hne
  have h1 : IntegrableOn (fun x => c / (x₀ - x)) (Ioo a x₀) := by
    refine ⟨(measurable_const.div (measurable_const.sub measurable_id)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_mem measurableSet_Ioo).mono fun x hx =>
      div_nonneg hc.le (by linarith [hx.2]))]
    exact lt_top_iff_ne_top.2 hne
  have h2 : IntervalIntegrable (fun x => (x - x₀)⁻¹) volume a x₀ := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le h.le]
    refine IntegrableOn.congr_fun (f := fun x => -(1 / c) * (c / (x₀ - x))) (h1.const_mul (-(1 /
        c)))
      (fun x hx => ?_) measurableSet_Ioo
    have h3 : x₀ - x ≠ 0 := by linarith [hx.2]
    have h4 : x - x₀ ≠ 0 := by linarith [hx.2]
    field_simp
    ring
  rcases intervalIntegrable_sub_inv_iff.1 h2 with h3 | h3
  · exact h.ne h3
  · exact h3 right_mem_uIcc

section
variable {ξ : ℂ} {η : ℝ} {Cu cl : ℝ → ℝ} {p : ℕ → ℕ} {E : ℕ → Set ℂ} {b : ℕ → ℕ → ℂ}
  {Q : ℕ → ℂ → ℂ} {ψ : ℕ → ℕ → ℂ → ℂ} {lam : ℕ → ℂ → ℝ} {f : ℂ → ℂ} {K : Set ℂ}

lemma Seq.deriv_ne (H : Seq 𝒰 ξ η Cu cl p E b Q ψ lam) (L : Lim 𝒰 ψ f) {t : ℂ} (ht : t ∈ Dst)
    : deriv f t ≠ 0 := by
  intro h0
  obtain ⟨ht1, ht0⟩ := ht
  have hG : DifferentiableOn ℂ (deriv f) (ball 0 1) := L.diff.deriv isOpen_ball
  by_cases hc : ∀ᶠ z in 𝓝 t, deriv f z = deriv f t
  · have h1 := (hG.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      (analyticOnNhd_const (v := deriv f t)) (convex_ball 0 1).isPreconnected ht1 hc
    exact L.der ((h1 (mem_ball_self one_pos)).trans h0)
  · have h6 : 0 < ‖t‖ := norm_pos_iff.2 ht0
    have ht1' := mem_ball_zero_iff.1 ht1
    have hs : ball t (min ‖t‖ (1 - ‖t‖)) ⊆ ball 0 1 := fun x hx => by
      rw [mem_ball_iff_norm] at hx
      have := norm_add_le (x - t) t
      rw [sub_add_cancel] at this
      rw [mem_ball_zero_iff]; linarith [min_le_right ‖t‖ (1 - ‖t‖)]
    obtain ⟨δ, hδ, h7⟩ := hit (lt_min h6 (by linarith)) (fun n => ((H.chart n 0).diff.deriv
        isOpen_ball).mono hs)
      (hG.mono hs) (fun z hz => L.cc' z (hs hz)) hc
    obtain ⟨n, hn⟩ := h7.exists
    obtain ⟨x, hx, hx'⟩ := hn (mem_ball_self hδ)
    have h8 := (H.chart n 0).metric x (hs hx) (by
      rintro rfl
      rw [mem_ball_iff_norm, zero_sub, norm_neg] at hx
      exact absurd (min_le_left ‖t‖ (1 - ‖t‖)) (not_le.2 hx))
    rw [hx', h0, norm_zero, mul_zero, mul_zero] at h8
    exact zero_ne_one h8

/-- The densities converge near every point of `Ω`. -/
lemma Seq.dens (H : Seq 𝒰 ξ η Cu cl p E b Q ψ lam) (L : Lim 𝒰 ψ f) {t₀ : ℂ} (ht : t₀ ∈ Dst) :
    CC 𝒰 (fun n z => (lam n z : ℂ)) (f t₀) (((gg ‖t₀‖ * ‖deriv f t₀‖)⁻¹ : ℝ) : ℂ) := by
  have hne := H.deriv_ne L ht
  obtain ⟨ht1, ht0⟩ := ht
  have h0 : 0 < ‖t₀‖ := norm_pos_iff.2 ht0
  have h1 := mem_ball_zero_iff.1 ht1
  -- continuous convergence of the reciprocal in the chart
  have h2 : Tendsto (fun x : ℕ × ℂ => (gg ‖x.2‖ * ‖deriv (ψ x.1 0) x.2‖)⁻¹) ((𝒰 : Filter ℕ) ×ˢ 𝓝 t₀)
      (𝓝 (gg ‖t₀‖ * ‖deriv f t₀‖)⁻¹) := by
    refine Tendsto.inv₀ (Tendsto.mul ?_ (L.cc' t₀ ht1).norm) (mul_pos (gg_pos h0 h1)
        (norm_pos_iff.2 hne)).ne'
    have h3 : ContinuousAt gg ‖t₀‖ := (gg_cont (a₀ := ‖t₀‖ / 2) (a₁ := 1) (by
        linarith)).continuousAt
      (Icc_mem_nhds (by linarith) h1)
    exact (h3.tendsto.comp continuous_norm.continuousAt.tendsto).comp tendsto_snd
  refine cc_of fun ε hε => ?_
  have h3 := Metric.tendsto_nhds.1 h2 ε hε
  rw [((𝒰 : Filter ℕ).basis_sets.prod nhds_basis_ball).eventually_iff] at h3
  obtain ⟨⟨A, r⟩, ⟨hA, hr⟩, h4⟩ := h3
  obtain ⟨δ, hδ, h5⟩ := H.near L ht1 (r := min r ‖t₀‖) (lt_min hr h0)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hA, h5] with n hnA hn x hx
  obtain ⟨t, ⟨h6, h7⟩, rfl⟩ := hn x hx
  have ht' : t ≠ 0 := by
    rintro rfl
    rw [mem_ball_iff_norm, zero_sub, norm_neg] at h6
    exact absurd (min_le_right r ‖t₀‖) (not_le.2 h6)
  have h8 := h4 (mk_mem_prod hnA (ball_subset_ball (min_le_left _ _) h6))
  have h9 := (H.chart n 0).metric t h7 ht'
  have h10 : lam n (ψ n 0 t) = (gg ‖t‖ * ‖deriv (ψ n 0) t‖)⁻¹ := eq_inv_of_mul_eq_one_left h9
  rw [mem_ball, dist_eq_norm_sub, ← ofReal_sub, norm_real, h10, ← dist_eq_norm_sub]
  exact h8

/-- **Lower bound for the density near an omitted point**: with `Λ` the density at `f t`, `Λ² ≥ c
/ |f t - e|`. This
replaces Hempel's bound, Lemma 2.1(c). -/
lemma Lim.lower (hS : Near.Schottky) (L : Lim 𝒰 ψ f) {e : ℂ} (he0 : e ≠ 0) (he : e ∉ f '' Dst)
    (hd : ∀ t ∈ Dst, deriv f t ≠ 0) : ∃ c > 0, ∀ t ∈ Dst,
    ‖f t - e‖ ≤ ‖e‖ → c / ‖f t - e‖ ≤ ((gg ‖t‖ * ‖deriv f t‖)⁻¹) ^ 2 := by
  obtain ⟨C, hC, hL⟩ := landau hS
  have hen : 0 < ‖e‖ := norm_pos_iff.2 he0
  refine ⟨4 / (C ^ 2 * ‖e‖), by positivity, fun t ht hle => ?_⟩
  obtain ⟨ht1, ht0⟩ := ht
  have h0 : 0 < ‖t‖ := norm_pos_iff.2 ht0
  have h1 := mem_ball_zero_iff.1 ht1
  have hy : (log t).re < 0 := by rw [log_re]; exact Real.log_neg h0 h1
  let U : ℂ → ℂ := fun w => exp ((log t).re * ((1 + w) / (1 - w)) + (log t).im * I)
  have hne : ∀ w ∈ ball (0 : ℂ) 1, (1 : ℂ) - w ≠ 0 := fun w hw h => by
    rw [sub_eq_zero] at h; rw [← h, mem_ball_zero_iff, norm_one] at hw; exact lt_irrefl _ hw
  have hUm : ∀ w ∈ ball (0 : ℂ) 1, U w ∈ Dst := fun w hw => by
    refine ⟨?_, exp_ne_zero _⟩
    rw [mem_ball_zero_iff, norm_exp, Real.exp_lt_one_iff]
    have h2 : 0 < ((1 + w) / (1 - w)).re := by
      have h3 : ((1 + w) / (1 - w)).re = (1 - ‖w‖ ^ 2) / normSq (1 - w) := by
        rw [div_re, ← add_div]
        have h4 : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by rw [Complex.sq_norm, normSq_apply]
        rw [h4]; congr 1; simp; ring
      rw [h3]
      rw [mem_ball_zero_iff] at hw
      exact div_pos (by nlinarith [norm_nonneg w]) (normSq_pos.2 (hne w (mem_ball_zero_iff.2 hw)))
    simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im]
    nlinarith
  have hU0 : U 0 = t := by
    simp only [U, add_zero, sub_zero, div_one, mul_one, re_add_im]; exact exp_log ht0
  have hUd : ∀ w ∈ ball (0 : ℂ) 1, HasDerivAt U (U w * ((log t).re * ((1 * (1 - w) - (1 + w)
      * (-1)) / (1 - w) ^ 2))) w :=
    fun w hw => by
      have h2 : HasDerivAt (fun w : ℂ => 1 + w) 1 w :=
        by simpa using (hasDerivAt_id' w).const_add (1 : ℂ)
      have h3 : HasDerivAt (fun w : ℂ => 1 - w) (-1) w :=
        by simpa using (hasDerivAt_id' w).const_sub (1 : ℂ)
      exact (((h2.fun_div h3 (hne w hw)).const_mul ((log t).re : ℂ)).add_const ((log t).im *
          I)).cexp
  have hUd0 := hUd 0 (mem_ball_self one_pos)
  rw [hU0] at hUd0
  let g : ℂ → ℂ := fun w => 1 - f (U w) / e
  have hfd : ∀ w ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ f (U w) := fun w hw =>
    L.diff.differentiableAt (isOpen_ball.mem_nhds (hUm w hw).1)
  have hgd : DifferentiableOn ℂ g (ball 0 1) := fun w hw =>
    ((((hfd w hw).comp w (hUd w hw).differentiableAt).div_const e).const_sub
        1).differentiableWithinAt
  have hg0 : g 0 = (e - f t) / e := by simp only [g, hU0]; field_simp
  have hgn : ‖g 0‖ = ‖f t - e‖ / ‖e‖ := by rw [hg0, norm_div, norm_sub_rev]
  have h4 := hL g hgd (fun w hw => ⟨fun h => ?_, fun h => ?_⟩) (by rw [hgn, div_le_one hen]; exact
      hle)
  rotate_left
  · refine he ⟨U w, hUm w hw, ?_⟩
    simp only [g] at h
    rw [sub_eq_zero, eq_div_iff he0, one_mul] at h; exact h.symm
  · simp only [g] at h
    rw [sub_eq_self, div_eq_zero_iff] at h
    exact L.ne _ (hUm w hw).1 (hUm w hw).2 (h.resolve_right he0)
  have h5 : HasDerivAt g (-(deriv f t * (t * ((log t).re * 2)) / e)) 0 := by
    have h6 : HasDerivAt f (deriv f t) (U 0) := by rw [hU0]; exact (L.diff.differentiableAt
        (isOpen_ball.mem_nhds ht1)).hasDerivAt
    have h7 := ((h6.comp 0 hUd0).div_const e).const_sub 1
    refine h7.congr_deriv ?_
    norm_num
  have h6 : ‖deriv g 0‖ = 2 * (gg ‖t‖ * ‖deriv f t‖) / ‖e‖ := by
    rw [h5.deriv, norm_neg, norm_div, norm_mul, norm_mul, norm_mul, norm_real, log_re,
        Real.norm_of_nonpos (by
      rw [← log_re]; exact hy.le)]
    simp only [gg, one_div, Real.log_inv, norm_ofNat]; ring
  rw [h6, hgn] at h4
  set M := gg ‖t‖ * ‖deriv f t‖
  set s := ‖f t - e‖
  have hs : 0 < s := norm_pos_iff.2 (sub_ne_zero.2 fun h => he ⟨t, ⟨ht1, ht0⟩, h⟩)
  have hM0 : 0 ≤ M := mul_nonneg (gg_pos h0 h1).le (norm_nonneg _)
  have h7 : (2 * M / ‖e‖) ^ 2 ≤ C ^ 2 * (s / ‖e‖) := by
    calc (2 * M / ‖e‖) ^ 2 ≤ (C * √(s / ‖e‖)) ^ 2 := by gcongr
      _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity)]
  have h8 : 4 * M ^ 2 ≤ C ^ 2 * ‖e‖ * s := by
    have h9 : (2 * M / ‖e‖) ^ 2 * ‖e‖ ^ 2 ≤ C ^ 2 * (s / ‖e‖) * ‖e‖ ^ 2 := by gcongr
    have h10 : (2 * M / ‖e‖) ^ 2 * ‖e‖ ^ 2 = 4 * M ^ 2 := by field_simp; ring
    have h11 : C ^ 2 * (s / ‖e‖) * ‖e‖ ^ 2 = C ^ 2 * ‖e‖ * s := by field_simp
    linarith
  have hM : 0 < M := mul_pos (gg_pos h0 h1) (norm_pos_iff.2 (hd t ⟨ht1, ht0⟩))
  rw [inv_pow, div_div, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- **The contradiction in the proof of Proposition 4.1.** -/
theorem Seq.false (hS : Near.Schottky) (H : Seq 𝒰 ξ η Cu cl p E b Q ψ lam) : False := by
  obtain ⟨f, L⟩ := H.exists_lim
  set Ω := f '' Dst
  have hΩ : IsOpen Ω := L.isOpen
  have hη := H.eta_pos
  -- the limit density
  choose! τ hτ hτ' using (fun z (hz : z ∈ Ω) => hz : ∀ z ∈ Ω, ∃ t, t ∈ Dst ∧ f t = z)
  let Λ : ℂ → ℝ := fun z => (gg ‖τ z‖ * ‖deriv f (τ z)‖)⁻¹
  have hcc : ∀ z ∈ Ω, CC 𝒰 (fun n z => (lam n z : ℂ)) z ((Λ z : ℝ) : ℂ) := fun z hz => by
    have := H.dens L (hτ z hz); rwa [hτ' z hz] at this
  have hΛc : ContinuousOn Λ Ω := by
    have h1 := cc_continuousOn (G := fun z => ((Λ z : ℝ) : ℂ)) hcc
    exact (continuous_re.comp_continuousOn h1).congr fun z _ => (ofReal_re _).symm
  have hΛpos : ∀ z ∈ Ω, 0 < Λ z := fun z hz => inv_pos.2 (mul_pos
    (gg_pos (norm_pos_iff.2 (hτ z hz).2) (mem_ball_zero_iff.1 (hτ z hz).1)) (norm_pos_iff.2
        (H.deriv_ne L (hτ z hz))))
  let φ : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (Λ z ^ 2 / 16)
  -- compact parts have bounded area
  have hK : ∀ K, IsCompact K → K ⊆ Ω → ∫⁻ z in K, φ z ≤ ENNReal.ofReal (4 * π) := fun K hK hKs => by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨w, hw, hmin⟩ := hK.exists_isMinOn hne (hΛc.mono hKs)
    have hm := hΛpos w (hKs hw)
    obtain ⟨n, hn, hn'⟩ := ((H.area_le L hK hKs).and
      (CC.uniform hK (fun z hz => hcc z (hKs hz)) (half_pos hm))).exists
    refine le_trans (setLIntegral_mono' hK.measurableSet fun z hz => ENNReal.ofReal_le_ofReal ?_) hn
    have h1 := hn' z hz
    rw [← ofReal_sub, norm_real, Real.norm_eq_abs, abs_le] at h1
    have h2 : Λ w ≤ Λ z := hmin hz
    have h3 := hΛpos z (hKs hz)
    have h4 : (Λ z / 2) ^ 2 ≤ lam n z ^ 2 := by gcongr; linarith
    nlinarith
  have htot : ∫⁻ z in Ω, φ z ≤ ENNReal.ofReal (4 * π) := by
    let A : ℕ → Set ℂ := fun j : ℕ => f '' (closedBall 0 (1 - 1 / ((j : ℝ) + 2)) \ ball 0 (1 / ((j
        : ℝ) + 2)))
    have hq : ∀ j : ℕ, 0 < 1 / ((j : ℝ) + 2) := fun j => by positivity
    have hAs : ∀ j : ℕ, closedBall (0 : ℂ) (1 - 1 / ((j : ℝ) + 2)) \ ball 0 (1 / ((j : ℝ) + 2))
        ⊆ Dst := fun j t ht => by
      refine ⟨closedBall_subset_ball (by linarith [hq j]) ht.1, ?_⟩
      rintro rfl; exact ht.2 (mem_ball_self (hq j))
    have hAc : ∀ j, IsCompact (A j) := fun j => ((isCompact_closedBall _ _).diff
        isOpen_ball).image_of_continuousOn
      (L.diff.continuousOn.mono ((hAs j).trans sdiff_subset))
    have hU : Ω = ⋃ j, A j := by
      refine Subset.antisymm ?_ (iUnion_subset fun j => image_mono (hAs j))
      rintro _ ⟨t, ⟨ht, ht0⟩, rfl⟩
      have h1 := mem_ball_zero_iff.1 ht
      have h2 : 0 < min ‖t‖ (1 - ‖t‖) := lt_min (norm_pos_iff.2 ht0) (by linarith)
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt h2
      have h3 : 1 / ((j : ℝ) + 2) ≤ 1 / ((j : ℝ) + 1) := by gcongr; linarith
      refine mem_iUnion.2 ⟨j, t, ⟨?_, ?_⟩, rfl⟩
      · rw [mem_closedBall_zero_iff]; linarith [min_le_right ‖t‖ (1 - ‖t‖)]
      · rw [mem_ball_zero_iff]; linarith [min_le_left ‖t‖ (1 - ‖t‖)]
    have hmono : Monotone A := fun i j hij => by
      have h1 : 1 / ((j : ℝ) + 2) ≤ 1 / ((i : ℝ) + 2) := by
        have : (i : ℝ) ≤ j := by exact_mod_cast hij
        gcongr
      exact image_mono (sdiff_subset_sdiff (closedBall_subset_closedBall (by linarith))
          (ball_subset_ball h1))
    rw [hU, setLIntegral_iUnion_of_directed φ (directed_of_isDirected_le hmono)]
    exact iSup_le fun j => hK _ (hAc j) (image_mono (hAs j))
  -- every horizontal line near `0, 1` has infinite integral
  have hline : ∀ y ∈ Icc (-(η / 4)) (η / 4), ∫⁻ x : ℝ, Ω.indicator φ (x + y * I) = ⊤ :=
      fun y hy => by
    have hy' : |y| ≤ η / 4 := abs_le.2 hy
    have h1η : η ≤ 1 := by
      obtain ⟨k, hk⟩ := H.b_one 0
      have := H.sep 0 0 1 (hk ▸ H.b_mem 0 k) (by rw [H.b_zero]; exact one_ne_zero)
      simpa [H.b_zero] using this
    have hstart : ((η / 2 : ℝ) + y * I : ℂ) ∈ Ω := by
      refine H.at_zero L ⟨mem_ball_zero_iff.2 ?_, fun h => ?_⟩
      · calc ‖((η / 2 : ℝ) + y * I : ℂ)‖ ≤ ‖((η / 2 : ℝ) : ℂ)‖ + ‖(y * I : ℂ)‖ := norm_add_le _ _
          _ = η / 2 + |y| := by simp [abs_of_pos hη]
          _ < η := by linarith
      · have := congrArg re h
        simp at this; linarith
    have hend : ((1 : ℝ) + y * I : ℂ) ∉ Ω := by
      refine Set.disjoint_left.1 (H.at_one L) ?_
      rw [mem_ball_iff_norm]
      simp only [ofReal_one, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real,
          Real.norm_eq_abs]
      linarith
    let T : Set ℝ := {x | x ∈ Icc (η / 2) 1 ∧ (x + y * I : ℂ) ∉ Ω}
    have hcont : Continuous fun x : ℝ => (x + y * I : ℂ) := by fun_prop
    have hT : IsCompact T := isCompact_Icc.inter_right (hΩ.isClosed_compl.preimage hcont)
    obtain ⟨x₀, hx₀, hleast⟩ := hT.exists_isLeast ⟨1, ⟨by linarith, le_rfl⟩, hend⟩
    have hlt : η / 2 < x₀ := lt_of_le_of_ne hx₀.1.1 (by rintro h; exact hx₀.2 (h ▸ hstart))
    set e : ℂ := x₀ + y * I
    have hin : ∀ x ∈ Ico (η / 2) x₀, (x + y * I : ℂ) ∈ Ω := fun x hx => by
      by_contra h
      exact absurd (hleast ⟨⟨hx.1, hx.2.le.trans hx₀.1.2⟩, h⟩) (not_le.2 hx.2)
    have hx₀p : 0 < x₀ := by linarith
    have hee : x₀ ≤ ‖e‖ := by
      have := (le_abs_self _).trans (abs_re_le_norm e)
      simpa [e] using this
    obtain ⟨c, hc, hlow⟩ := L.lower hS (e := e) (norm_pos_iff.1 (hx₀p.trans_le hee))
        hx₀.2 fun t ht => H.deriv_ne L ht
    have hle : ∀ x ∈ Ioo (η / 2) x₀, ENNReal.ofReal ((c / 16) / (x₀ - x)) ≤ Ω.indicator φ (x + y *
        I) := fun x hx => by
      have h1 := hin x ⟨hx.1.le, hx.2⟩
      rw [indicator_of_mem h1]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 : ‖(x + y * I : ℂ) - e‖ = x₀ - x := by
        simp only [e, add_sub_add_right_eq_sub, ← ofReal_sub, norm_real]
        rw [Real.norm_of_nonpos (by linarith [hx.2])]; ring
      have h3 := hlow _ (hτ _ h1) (by rw [hτ' _ h1, h2]; linarith [hx.1])
      rw [hτ' _ h1, h2] at h3
      simp only [Λ]
      rw [div_right_comm]; gcongr
    refine top_unique ?_
    rw [← lintegral_inv_top hlt (by positivity : (0 : ℝ) < c / 16)]
    exact (setLIntegral_mono' measurableSet_Ioo hle).trans (setLIntegral_le_lintegral _ _)
  -- Tonelli
  have hmeas : AEMeasurable (Ω.indicator φ) := by
    rw [aemeasurable_indicator_iff hΩ.measurableSet]
    exact (((hΛc.pow 2).div_const 16).aemeasurable hΩ.measurableSet).ennreal_ofReal
  have hF : ∫⁻ z in Ω, φ z = ∫⁻ y : ℝ, ∫⁻ x : ℝ, Ω.indicator φ (x + y * I) := by
    rw [← lintegral_indicator hΩ.measurableSet]
    have h1 := Complex.volume_preserving_equiv_real_prod.symm
    rw [← h1.lintegral_comp_emb measurableEquivRealProd.symm.measurableEmbedding,
        Measure.volume_eq_prod,
      lintegral_prod_symm]
    · refine lintegral_congr fun y => lintegral_congr fun x => ?_
      rw [measurableEquivRealProd_symm_apply, mk_eq_add_mul_I]
    · rw [← Measure.volume_eq_prod]
      exact AEMeasurable.comp_quasiMeasurePreserving hmeas h1.quasiMeasurePreserving
  have hinf : ∫⁻ z in Ω, φ z = ⊤ := by
    rw [hF]
    refine top_unique ?_
    calc (⊤ : ℝ≥0∞) = ∫⁻ _ in Icc (-(η / 4)) (η / 4), ⊤ := by
          rw [setLIntegral_const, Real.volume_Icc, ENNReal.top_mul]
          exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
      _ = ∫⁻ y in Icc (-(η / 4)) (η / 4), ∫⁻ x : ℝ, Ω.indicator φ (x + y * I) :=
          setLIntegral_congr_fun measurableSet_Icc fun y hy => (hline y hy).symm
      _ ≤ _ := setLIntegral_le_lintegral _ _
  rw [hinf] at htot
  exact ENNReal.ofReal_ne_top (top_unique htot)

end
end MLC.Crit

end

section

namespace MLC.Crit

open Set Filter Topology Metric
open scoped Real

/-! ## 6. Cycles that satisfy `(H_ε)`; costs along the cycle -/

open MLC.Cusp in
/-- The hypothesis `(H_ε)` of [Jas26d, Section 4], for `d = 2`: `b` is a cycle of exact period `p
≥ 2`, numbered so that
`b 0` has the smallest modulus `r > 0`, the second smallest modulus is `r' ≤ K r`, and `||μ| - 1|
< ε`, `|μ - 1| ≥ δ`. -/
structure Hyp (δ K ε : ℝ) (c : ℂ) (p : ℕ) (b : ℕ → ℂ) : Prop where
  cyc : Cusp.Cycle c p b
  two : 2 ≤ p
  mod : ∃ r', Moduli p b r' ∧ r' ≤ K * ‖b 0‖
  near : |‖Cusp.mult p b‖ - 1| < ε
  away : δ ≤ ‖Cusp.mult p b - 1‖

section
open MLC.Cusp

variable {c : ℂ} {p : ℕ} {b : ℕ → ℂ} {E V : Set ℂ}

lemma periodic (hC : Cycle c p b) : Function.Periodic b p := hC.per

/-- From each point of the cycle each other one is reached in fewer than `p` steps. -/
lemma reach (hC : Cycle c p b) (i j : ℕ) : ∃ l < p, b (i + l) = b j := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hC.pos; omega⟩
  refine ⟨(j + q * i) % (q + 1), Nat.mod_lt _ hC.pos, ?_⟩
  have h1 : b (i + (j + q * i) % (q + 1)) = b (i + (j + q * i)) := by
    have h2 := (periodic hC).nat_mul ((j + q * i) / (q + 1)) (i + (j + q * i) % (q + 1))
    rw [← h2]; congr 1
    have := Nat.mod_add_div (j + q * i) (q + 1)
    push_cast
    nlinarith
  rw [h1, show i + (j + q * i) = j + i * (q + 1) by ring]
  exact (periodic hC).nat_mul i j

lemma iter (hC : Cycle c p b) (i l : ℕ) : (fun z => z ^ 2 + c)^[l] (b i) = b (i + l) := by
  induction l with
  | zero => rfl
  | succ l ih => rw [Function.iterate_succ_apply', ih, ← add_assoc, hC.step]

lemma ne_of_lt (hC : Cycle c p b) (i : ℕ) {l : ℕ} (h0 : 0 < l) (hl : l < p) : b (i + l) ≠ b i := by
  intro h
  have h1 : ∀ x, b (x % p) = b x := fun x => (periodic hC).map_mod_nat x
  rw [← h1 (i + l), ← h1 i] at h
  have h2 := hC.inj (Nat.mod_lt _ hC.pos) (Nat.mod_lt _ hC.pos) h
  have h3 : (i + l) ≡ i + 0 [MOD p] := h2
  have h4 := Nat.ModEq.add_left_cancel' i h3
  rw [Nat.ModEq, Nat.mod_eq_of_lt hl, Nat.zero_mod] at h4
  omega

lemma rad_pos (hU : Uniformization) (h : Added c b E V) (i : ℕ) : 0 < rad E (b i) := by
  obtain ⟨q, hq⟩ := hU.chart E h.fin h.nontriv _ (h.cycle i); exact hq.rad_pos (h.cycle i)

/-- Consecutive cusp radii: the sum of the second identities in (2.3) over a window of at most `p`
steps. -/
lemma window (hU : Uniformization) (hC : Cycle c p b) (hb : ∀ i, b i ≠ 0) (h : Added c b E V)
    {S : ℝ}
    (hS : ∑ i ∈ Finset.range p, (cost E (E ∪ V) (b i) + cost E (pre c (E ∪ V)) (b i)) ≤ S) (i : ℕ)
        {l : ℕ} (hl : l ≤ p) :
    |Real.log (rad E (b i)) + ∑ m ∈ Finset.range l, Real.log ‖2 * b (i + m)‖ - Real.log (rad E (b
        (i + l)))| ≤ S := by
  obtain ⟨h1, -, h3, -⟩ := lemma_2_4_a hU hC hb h
  have h1' : ∀ i, 0 ≤ cost E (E ∪ V) (b i) := fun i =>
    cost_nonneg hU h.fin h.nontriv h.fin' subset_union_left (h.cycle i)
  have hR := rad_pos hU h
  have hn : ∀ i, 0 < ‖2 * b i‖ := fun i => norm_pos_iff.2 (mul_ne_zero two_ne_zero (hb i))
  have h4 : ∀ l, Real.log (rad E (b i)) + ∑ m ∈ Finset.range l, Real.log ‖2 * b (i + m)‖ -
      Real.log (rad E (b (i + l))) =
      ∑ m ∈ Finset.range l, cost E (pre c (E ∪ V)) (b (i + m)) - ∑ m ∈ Finset.range l,
          cost E (E ∪ V) (b (i + 1 + m)) := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      have h5 := h3 (i + l)
      rw [Real.log_div (mul_pos (hn _) (hR _)).ne' (hR _).ne', Real.log_mul (hn _).ne' (hR _).ne']
          at h5
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, show i + 1 + l =
          i + l + 1 by ring,
        ← add_assoc i l 1]
      linarith
  have h6 := sum_window (n := p) (f := fun i => cost E (pre c (E ∪ V)) (b i)) (fun i => by rw
      [hC.per]) h1 i hl
  have h7 := sum_window (n := p) (f := fun i => cost E (E ∪ V) (b i)) (fun i => by rw [hC.per])
      h1' (i + 1) hl
  have h8 := Finset.sum_nonneg fun m (_ : m ∈ Finset.range l) => h1 (i + m)
  have h9 := Finset.sum_nonneg fun m (_ : m ∈ Finset.range l) => h1' (i + 1 + m)
  have h10 := Finset.sum_nonneg fun m (_ : m ∈ Finset.range p) => h1 m
  have h11 := Finset.sum_nonneg fun m (_ : m ∈ Finset.range p) => h1' m
  rw [Finset.sum_add_distrib] at hS
  rw [h4, abs_le]
  constructor <;> linarith

/-- **(4.2)**: separation at one point of the cycle gives separation at all of them. -/
lemma separation (hU : Uniformization) (hC : Cycle c p b) (hb : ∀ i, b i ≠ 0) {E' V' : Set ℂ}
    (h : Added c b E V)
    (h' : Added c b E' V') {S S' : ℝ}
    (hS : ∑ i ∈ Finset.range p, (cost E (E ∪ V) (b i) + cost E (pre c (E ∪ V)) (b i)) ≤ S)
    (hS' : ∑ i ∈ Finset.range p, (cost E' (E' ∪ V') (b i) + cost E' (pre c (E' ∪ V')) (b i)) ≤ S')
        {η : ℝ} (hη : 0 < η)
    {j : ℕ} (hj : η * spacing E (b j) ≤ spacing E' (b j)) (i : ℕ) :
    Real.exp (-(S + S')) * η / C₀ ^ 2 * spacing E (b i) ≤ spacing E' (b i) := by
  obtain ⟨l, hl, hl'⟩ := reach hC j i
  have h1 := window hU hC hb h hS j hl.le
  have h2 := window hU hC hb h' hS' j hl.le
  rw [hl'] at h1 h2
  have hC0 : 0 < C₀ := one_pos.trans_le (one_le_C₀ hU)
  have r1 := lemma_2_1_a hU h.fin h.nontriv (h.cycle i)
  have r2 := lemma_2_1_a hU h'.fin h'.nontriv (h'.cycle i)
  have r3 := lemma_2_1_a hU h.fin h.nontriv (h.cycle j)
  have r4 := lemma_2_1_a hU h'.fin h'.nontriv (h'.cycle j)
  have p1 := rad_pos hU h i
  have p2 := rad_pos hU h' i
  have p3 := rad_pos hU h j
  have p4 := rad_pos hU h' j
  -- `R'_i / R_i ≥ e^{-(S + S')} R'_j / R_j`
  have h3 : Real.log (rad E (b i)) + Real.log (rad E' (b j)) - (S + S') ≤ Real.log (rad E' (b i))
      + Real.log (rad E (b j)) := by
    have := (abs_le.1 h1).1; have := (abs_le.1 h1).2; have := (abs_le.1 h2).1; have :=
        (abs_le.1 h2).2
    linarith
  have h4 : rad E (b i) * rad E' (b j) * Real.exp (-(S + S')) ≤ rad E' (b i) * rad E (b j) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity)
        (by positivity),
      Real.log_mul p1.ne' p4.ne', Real.log_mul p2.ne' p3.ne', Real.log_exp]
    linarith
  have h5 : η * rad E (b j) ≤ C₀ * rad E' (b j) := by
    calc _ ≤ η * (C₀ * spacing E (b j)) := by gcongr; exact r3.2
      _ = C₀ * (η * spacing E (b j)) := by ring
      _ ≤ C₀ * rad E' (b j) := by gcongr; exact hj.trans r4.1
  have h6 : Real.exp (-(S + S')) * η * rad E (b i) ≤ C₀ * rad E' (b i) := by
    refine le_of_mul_le_mul_right ?_ p3
    calc _ = Real.exp (-(S + S')) * rad E (b i) * (η * rad E (b j)) := by ring
      _ ≤ Real.exp (-(S + S')) * rad E (b i) * (C₀ * rad E' (b j)) := by gcongr
      _ = C₀ * (rad E (b i) * rad E' (b j) * Real.exp (-(S + S'))) := by ring
      _ ≤ C₀ * (rad E' (b i) * rad E (b j)) := by gcongr
      _ = _ := by ring
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc _ ≤ Real.exp (-(S + S')) * η * rad E (b i) := by gcongr; exact r1.1
    _ ≤ C₀ * rad E' (b i) := h6
    _ ≤ C₀ * (C₀ * spacing E' (b i)) := by gcongr; exact r2.2
    _ = _ := by ring

lemma added_c (hC : Cycle c p b) (hp : 2 ≤ p) {r' : ℝ} (hr : Moduli p b r') : Added c b (orb p b)
    {c} :=
  added_orb hC hp (lemma_2_4_b_sets hC hr).1

/-- The constant `S` for the transport along `B`: `log 2 + 2 d log K + 2 C₂`. -/
theorem transport_cost (hU : Uniformization) (K : ℝ) : ∃ S : ℝ, 0 ≤ S ∧ ∀ (δ ε : ℝ) (c : ℂ)
    (p : ℕ) (b : ℕ → ℂ),
    ε ≤ 1 / 2 → Hyp δ K ε c p b → ∑ i ∈ Finset.range p, (cost (orb p b) (orb p b ∪ {c} : Set ℂ)
        (b i) +
      cost (orb p b) (pre c (orb p b ∪ {c})) (b i)) ≤ S := by
  obtain ⟨C₂, h0, h1⟩ := lemma_2_4_b hU
  refine ⟨max 0 (Real.log 2 + 2 * (2 * Real.log K + C₂)), le_max_left _ _, fun δ ε c p b hε h =>
      le_max_of_le_right ?_⟩
  obtain ⟨r', hr, hK⟩ := h.mod
  obtain ⟨h2, -, -⟩ := h1 c p b r' h.cyc h.two hr
  obtain ⟨-, -, -, h3⟩ := lemma_2_4_a hU h.cyc hr.ne (added_c h.cyc h.two hr)
  have hr0 : 0 < ‖b 0‖ := norm_pos_iff.2 hr.pos
  have h4 : Real.log (r' / ‖b 0‖) ≤ Real.log K := by
    obtain ⟨j, -, -, hj⟩ := hr.mem
    have : 0 < r' := by rw [← hj]; exact norm_pos_iff.2 (hr.ne j)
    exact Real.log_le_log (by positivity) (by rwa [div_le_iff₀ hr0])
  have h5 : Real.log ‖Cusp.mult p b‖ ≤ Real.log 2 := by
    have h6 := abs_lt.1 h.near
    exact Real.log_le_log (by linarith) (by linarith)
  rw [Finset.sum_add_distrib, h3]
  linarith

end

end MLC.Crit

end

section

namespace MLC.Crit

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real Polynomial ENNReal
open MLC.Cusp (CuspChart Uniformization Cycle Moduli Added orb spacing rad cost pre)

/-! ## 7. Proposition 4.1 -/

/-- The constants of Lemma 2.3 as functions of `a`. -/
lemma exists_const (hU : Uniformization) : ∃ Cu cl : ℝ → ℝ, (∀ a < 1, 0 ≤ Cu a ∧ 0 < cl a) ∧
    ∀ a < 1, ∀ (E : Set ℂ), E.Finite → E.Nontrivial → ∀ e ∈ E, ∀ q, CuspChart E e q → ∀ t : ℂ,
        ‖t‖ ≤ a →
      ‖q t - e‖ ≤ Cu a * spacing E e ∧ ∀ e' ∈ E, e' ≠ e → cl a * ‖e - e'‖ ≤ ‖q t - e'‖ := by
  have h : ∀ a : ℝ, ∃ C c' : ℝ, a < 1 → (0 ≤ C ∧ 0 < c') ∧
      ∀ (E : Set ℂ), E.Finite → E.Nontrivial → ∀ e ∈ E, ∀ q, CuspChart E e q → ∀ t : ℂ, ‖t‖ ≤ a →
        ‖q t - e‖ ≤ C * spacing E e ∧ ∀ e' ∈ E, e' ≠ e → c' * ‖e - e'‖ ≤ ‖q t - e'‖ := fun a => by
    by_cases ha : a < 1
    · obtain ⟨C, c', h1, h2, h3⟩ := Cusp.lemma_2_3 hU (a := max a (1 / 2)) (lt_max_of_lt_right (by
        norm_num))
        (max_lt ha (by norm_num))
      exact ⟨C, c', fun _ => ⟨⟨by linarith, h2⟩, fun E a1 a2 e a3 q a4 t ht =>
        h3 E a1 a2 e a3 q a4 t (ht.trans (le_max_left _ _))⟩⟩
    · exact ⟨0, 0, fun h => absurd h ha⟩
  choose Cu cl h using h
  exact ⟨Cu, cl, fun a ha => (h a ha).1, fun a ha => (h a ha).2⟩

/-- A cusp chart after the affine change of coordinates `z = β + d w`. -/
lemma chart_normalize (hU : Uniformization) {Cu cl : ℝ → ℝ} (hc : ∀ a < 1, 0 ≤ Cu a ∧ 0 < cl a)
    (H : ∀ a < 1, ∀ (E : Set ℂ), E.Finite → E.Nontrivial → ∀ e ∈ E, ∀ q, CuspChart E e q → ∀ t :
        ℂ, ‖t‖ ≤ a →
      ‖q t - e‖ ≤ Cu a * spacing E e ∧ ∀ e' ∈ E, e' ≠ e → cl a * ‖e - e'‖ ≤ ‖q t - e'‖)
    {E : Set ℂ} (hE : E.Finite) (hE' : E.Nontrivial) {e : ℂ} (he : e ∈ E) {q : ℂ → ℂ}
        (hq : CuspChart E e q)
    {β d : ℂ} (hd : d ≠ 0) :
    Chart ((fun w => β + d * w) ⁻¹' E) (fun w => ‖d‖ * Cusp.lam Eᶜ (β + d * w)) Cu cl ((e - β) / d)
      (fun t => (q t - β) / d) := by
  have hd' : 0 < ‖d‖ := norm_pos_iff.2 hd
  have hinv : ∀ z, β + d * ((z - β) / d) = z := fun z => by field_simp; ring
  have hsub : ∀ z w, ‖(z - β) / d - w‖ = ‖z - (β + d * w)‖ / ‖d‖ := fun z w => by
    rw [← norm_div]; congr 1; field_simp; ring
  have hne : ∀ {w}, w ≠ (e - β) / d → β + d * w ≠ e := fun {w}
      h h1 => h (by rw [← h1]; field_simp; ring)
  have hder : ∀ t ∈ ball (0 : ℂ) 1, deriv (fun t => (q t - β) / d) t = deriv q t / d := fun t ht =>
    (((hq.analyticAt ht).differentiableAt.hasDerivAt.sub_const β).div_const d).deriv
  refine ⟨(hq.diff.sub_const _).div_const _, by simp only [hq.zero], fun t ht ht0 h => ?_,
      fun z r hz t ht ht0 htz => ?_,
    fun t ht ht0 => ?_, fun a ha t ht e' he' hne' => ?_, fun a ha t ht e' he' hne' => ?_,
        fun s hs => ?_⟩
  · rw [mem_preimage, hinv] at h; exact hq.maps t ht ht0 h
  · obtain ⟨F, h1, h2, h3, h4⟩ := hq.cov.lift isOpen_ball (convex_ball z r) (f :=
      fun w => β + d * w) (by fun_prop)
      (fun w hw => hz hw) htz (⟨ht, ht0⟩ : t ∈ ball (0 : ℂ) 1 \ {0}) (hinv _).symm
    refine ⟨F, h1, h4, fun w hw => ⟨(h2 hw).1, ?_⟩⟩
    rw [h3 w hw]; field_simp; ring
  · have h1 := hq.lam_mul hE.isClosed ht ht0
    have h2 : 0 < ‖t‖ := norm_pos_iff.2 ht0
    have h3 : 0 < -Real.log ‖t‖ := neg_pos.2 (Real.log_neg h2 (mem_ball_zero_iff.1 ht))
    rw [hinv, hder t ht, norm_div, one_div, Real.log_inv]
    rw [eq_div_iff (by positivity)] at h1
    calc _ = Cusp.lam Eᶜ (q t) * ‖deriv q t‖ * (‖t‖ * -Real.log ‖t‖) * (‖d‖ / ‖d‖) := by ring
      _ = 1 := by rw [h1, div_self hd'.ne', one_mul]
  · have h1 := (H a ha E hE hE' e he q hq t ht).1
    have h2 := Cusp.spacing_le (show β + d * e' ∈ E from he') (hne hne')
    rw [hsub, hinv, norm_sub_rev e', hsub, ← mul_div_assoc, norm_sub_rev e]
    gcongr
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (hc a ha).1)
  · have h1 := (H a ha E hE hE' e he q hq t ht).2 _ he' (hne hne')
    rw [hsub, hsub, ← mul_div_assoc]
    gcongr
  · rw [hder 0 Cusp.h00, norm_div, ← hq.rad_eq he, le_div_iff₀ hd']
    obtain ⟨x, hx, hxe, h1⟩ := Cusp.exists_nearest hE hE' e
    have h2 := hs ((x - β) / d) (by rw [mem_preimage, hinv]; exact hx) (fun h => hxe (by
      have := congrArg (fun w => β + d * w) h; simpa only [hinv] using this))
    rw [hsub, hinv, le_div_iff₀ hd', ← h1] at h2
    exact h2.trans (Cusp.lemma_2_1_a hU hE hE' he).1

/-- The hyperbolic area in the new coordinate. -/
lemma area_normalize (hU : Uniformization) (E : Finset ℂ) (hE' : (E : Set ℂ).Nontrivial) {β d : ℂ}
    (hd : d ≠ 0) :
    ∫⁻ w in ((fun w => β + d * w) ⁻¹' (E : Set ℂ))ᶜ, ENNReal.ofReal ((‖d‖ * Cusp.lam (E : Set ℂ)ᶜ
        (β + d * w)) ^ 2) =
      ENNReal.ofReal (2 * π * (E.card - 1)) := by
  rw [← hU.area E hE']
  have hinv : ∀ z, β + d * ((z - β) / d) = z := fun z => by field_simp; ring
  have himg : (fun w => β + d * w) '' ((fun w => β + d * w) ⁻¹' (E : Set ℂ))ᶜ = (E : Set ℂ)ᶜ := by
    rw [← preimage_compl]
    exact image_preimage_eq _ fun z => ⟨_, hinv z⟩
  have hm : MeasurableSet ((fun w => β + d * w) ⁻¹' (E : Set ℂ))ᶜ :=
    (E.finite_toSet.isClosed.preimage (by fun_prop : Continuous fun w => β + d *
        w)).isOpen_compl.measurableSet
  have hder : ∀ w ∈ ((fun w => β + d * w) ⁻¹' (E : Set ℂ))ᶜ, HasFDerivWithinAt (fun w => β + d * w)
      ((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ) ((fun w => β + d * w)
          ⁻¹' (E : Set ℂ))ᶜ w := fun w _ => by
    have h1 : HasDerivAt (fun w : ℂ => β + d * w) d w :=
      by simpa using ((hasDerivAt_id' w).const_mul d).const_add β
    exact (h1.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hinj : InjOn (fun w => β + d * w) ((fun w => β + d * w) ⁻¹' (E : Set ℂ))ᶜ :=
      fun x _ y _ hxy =>
    mul_left_cancel₀ hd (add_left_cancel hxy)
  rw [← himg, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm hder hinj]
  rw [himg]
  refine lintegral_congr fun w => ?_
  rw [Cyl.abs_det_smulRight, ← ENNReal.ofReal_mul (by positivity), mul_pow]

/-- The conjugated polynomial. -/
noncomputable def conjP (c β d : ℂ) (w : ℂ) : ℂ := ((β + d * w) ^ 2 + c - β) / d

lemma conjP_iter (c β : ℂ) {d : ℂ} (hd : d ≠ 0) (l : ℕ) (w : ℂ) :
    (conjP c β d)^[l] w = ((fun z => z ^ 2 + c)^[l] (β + d * w) - β) / d := by
  induction l with
  | zero => simp; field_simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', conjP]
    congr 3; field_simp; ring

lemma iter_poly (c : ℂ) (l : ℕ) : ∃ P : ℂ[X], ∀ z, (fun z => z ^ 2 + c)^[l] z = P.eval z := by
  induction l with
  | zero => exact ⟨Polynomial.X, by simp⟩
  | succ l ih =>
    obtain ⟨P, hP⟩ := ih
    exact ⟨P ^ 2 + Polynomial.C c, fun z => by rw [Function.iterate_succ_apply', hP]; simp⟩

lemma conjP_poly (c β : ℂ) {d : ℂ} (hd : d ≠ 0) (l : ℕ) : ∃ P : ℂ[X], ∀ z, (conjP c β d)^[l] z =
    P.eval z := by
  obtain ⟨P, hP⟩ := iter_poly c l
  refine ⟨(P.comp (Polynomial.C β + Polynomial.C d * Polynomial.X) - Polynomial.C β)
      * Polynomial.C d⁻¹, fun z => ?_⟩
  rw [conjP_iter c β hd, hP]; simp [div_eq_mul_inv]

/-- The points `P(E) ∪ {c}` lie in `E ∪ {v}`: Lemma 2.4(a) applies with `V = {v} \ E`. -/
lemma added_of {c : ℂ} {p : ℕ} {b : ℕ → ℂ} (hC : Cycle c p b) (hp : 2 ≤ p) {E : Finset ℂ}
    (hBE : orb p b ⊆ E) {v : ℂ}
    (himg : ∀ x ∈ E, x ^ 2 + c ∈ insert v (E : Set ℂ)) (hcv : c ∈ insert v (E : Set ℂ)) :
    Added c b (E : Set ℂ) ({v} \ (E : Set ℂ)) where
  fin := E.finite_toSet
  nontriv := (Cusp.orb_nontrivial hC hp).mono (by exact_mod_cast hBE)
  finV := (finite_singleton _).subset sdiff_subset
  disj := disjoint_sdiff_right
  cycle i := hBE (Cusp.mem_orb hC)
  image x hx := by rw [union_sdiff_self, union_comm]; exact himg x hx
  crit := by rw [union_sdiff_self, union_comm]; exact hcv

/-- A closest pair of points of the cycle. -/
lemma closest {c : ℂ} {p : ℕ} {b : ℕ → ℂ} (hC : Cycle c p b) (hp : 2 ≤ p) :
    ∃ k k', b k ≠ b k' ∧ ∀ i, ‖b k' - b k‖ ≤ spacing (orb p b) (b i) := by
  have hf := (orb p b).finite_toSet
  have hn := Cusp.orb_nontrivial hC hp
  obtain ⟨k, -, hk⟩ := Finset.exists_min_image (Finset.range p) (fun i => spacing (orb p b) (b i))
      ⟨0, by simp; omega⟩
  obtain ⟨x, hx, hne, hs⟩ := Cusp.exists_nearest hf hn (b k)
  obtain ⟨k', -, rfl⟩ := Finset.mem_image.1 hx
  refine ⟨k, k', hne.symm, fun i => ?_⟩
  rw [← hs, ← (periodic hC).map_mod_nat i]
  exact hk _ (Finset.mem_range.2 (Nat.mod_lt _ hC.pos))

end MLC.Crit

end

section

namespace MLC.Crit

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real Polynomial ENNReal
open MLC.Cusp (CuspChart Uniformization Cycle Moduli Added orb spacing rad cost pre)

lemma union_new (E : Set ℂ) (v : ℂ) : E ∪ ({v} \ E) = insert v E := by
  rw [union_sdiff_self, union_comm, singleton_union]

/-- If `v` is not seen in one chart at each point of the cycle, then in no chart. -/
lemma unseen_orb {E : Set ℂ} {p : ℕ} {b : ℕ → ℂ} {v : ℂ} {a : ℝ} {pr : ℂ → ℂ → ℂ} (ha : a < 1)
    (hb : ∀ i, b i ∈ E)
    (hpr : ∀ i, CuspChart E (b i) (pr (b i))) (hv : ∀ i, ∀ t : ℂ, ‖t‖ ≤ a → pr (b i) t ≠ v) :
    Cusp.UnseenAt E (orb p b) v a := by
  intro x hx q hq t ht hqt
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨F, -, -, -, h4, -, h6, -⟩ := (hpr i).compare (hb i) hq.diff hq.zero fun z hz hz0 =>
      hq.maps z hz hz0
  have ht1 : t ∈ ball (0 : ℂ) 1 := ball_subset_ball ha.le ht
  exact hv i (F t) ((h6 t ht1).trans (mem_ball_zero_iff.1 ht).le) ((h4 t ht1).trans hqt)

/-- **Step 1** of the proof of Proposition 4.1: if `v ∈ E` or `v` is unseen from the cycle, the
costs are small and the
iterates are close to rotations in the cusp charts. Quantitative, with constants independent of
the period. -/
lemma step1 (hU : Uniformization) {a η : ℝ} (ha0 : 0 < a) (ha : a < 1) (hη : 0 < η) :
    ∃ ε₁ > 0, ∃ θ₁ > 0, ∀ (c : ℂ) (p : ℕ) (b : ℕ → ℂ) (E : Finset ℂ) (v : ℂ) (pr : ℂ → ℂ → ℂ),
        Cycle c p b →
      (∀ i, b i ≠ 0) → |‖Cusp.mult p b‖ - 1| < ε₁ → Added c b (E : Set ℂ) ({v} \ (E : Set ℂ)) →
      (∀ i, CuspChart (E : Set ℂ) (b i) (pr (b i))) → (v ∉ E → ∀ i, ∀ t : ℂ, ‖t‖ ≤ 1 - θ₁ → pr (b
          i) t ≠ v) →
      ∑ i ∈ Finset.range p, cost (E : Set ℂ) (E ∪ ({v} \ (E : Set ℂ))) (b i) ≤ η ∧
      ∑ i ∈ Finset.range p, cost (E : Set ℂ) (pre c (E ∪ ({v} \ (E : Set ℂ)))) (b i) ≤ η ∧
      ∀ i, ∀ l ≤ p, ∃ (Φ : ℂ → ℂ) (ζ : ℂ), DifferentiableOn ℂ Φ (ball 0 a) ∧ ‖ζ‖ = 1 ∧
        (l = p → ζ = Cusp.mult p b / ‖Cusp.mult p b‖) ∧ ∀ t ∈ ball (0 : ℂ) a,
          ‖Φ t‖ < 1 ∧ (t ≠ 0 → Φ t ≠ 0) ∧ (fun z => z ^ 2 + c)^[l] (pr (b i) t) = pr (b (i + l))
              (Φ t) ∧
          ‖Φ t - ζ * t‖ ≤ η ∧ ‖deriv Φ t - ζ‖ ≤ η := by
  obtain ⟨δ₁, hδ₁, H⟩ := Cusp.prop_3_4_quant hU ha0 ha hη
  obtain ⟨a₁, ha₁, ha₁', H32⟩ := Cusp.prop_3_2_quant hU (lt_min hδ₁ hη)
  obtain ⟨ε₁, hε₁, hlog⟩ := Metric.continuousAt_iff.1 (Real.continuousAt_log (one_ne_zero)) δ₁ hδ₁
  refine ⟨ε₁, hε₁, 1 - a₁, by linarith, fun c p b E v pr hC hb hμ hA hpr hv => ?_⟩
  have hsum : ∑ i ∈ Finset.range p, cost (E : Set ℂ) (E ∪ ({v} \ (E : Set ℂ))) (b i) ≤ min δ₁ η :=
      by
    rw [union_new]
    by_cases hvE : v ∈ E
    · have h1 : insert v (E : Set ℂ) = E := insert_eq_of_mem hvE
      rw [h1, Finset.sum_eq_zero fun i _ => ?_]
      · exact (lt_min hδ₁ hη).le
      · rw [cost, div_self (rad_pos hU hA i).ne', Real.log_one]
    · have h1 := H32 E (orb p b) hA.nontriv (fun x hx => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx; exact hA.cycle i) v hvE (unseen_orb ha₁'
            hA.cycle hpr
        fun i t ht => hv hvE i t (by linarith))
      rwa [orb, Finset.sum_image (fun x hx y hy hxy => hC.inj (by simpa using hx)
          (by simpa using hy) hxy)] at h1
  obtain ⟨h1, h2⟩ := H c p b E _ pr hC hb hA hpr (hsum.trans (min_le_left _ _)) (by
    have := hlog (x := ‖Cusp.mult p b‖) (by rwa [Real.dist_eq])
    rw [Real.log_one, Real.dist_eq, sub_zero] at this; exact this.le)
  refine ⟨hsum.trans (min_le_right _ _), h1, fun i l hl => ?_⟩
  rcases Nat.eq_zero_or_pos l with rfl | hl0
  · refine ⟨id, 1, differentiableOn_id, by simp, fun h => absurd h hC.pos.ne, fun t ht => ⟨?_,
      fun h => h, rfl, ?_, ?_⟩⟩
    · exact (mem_ball_zero_iff.1 ht).trans ha
    · simpa using hη.le
    · simpa using hη.le
  · obtain ⟨Φ, ζ, h3, h4, h5, h6, h7, h8, h9⟩ := h2 i l hl0 hl
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) a := mem_ball_self ha0
    have hΦ0 : Φ 0 = 0 := by
      by_contra hne
      have h10 := h7 0 h0
      rw [(hpr i).zero, iter hC] at h10
      exact (hpr (i + l)).maps _ (h6 h0) hne (h10 ▸ hA.cycle (i + l))
    refine ⟨Φ, ζ, h4, h3, h9, fun t ht => ⟨mem_ball_zero_iff.1 (h6 ht), fun hne h => hne (h5 ht h0
        (h.trans hΦ0.symm)),
      h7 t ht, ?_, ?_⟩⟩
    · linarith [h8 t ht, norm_nonneg (deriv Φ t - ζ)]
    · linarith [h8 t ht, norm_nonneg (Φ t - ζ * t)]

/-- **Proposition 4.1** (for `d = 2`): the extra point is new and seen from the cycle. For every
`h > 0` there are
`ε, θ > 0`, depending on `δ, K, h` only and not on the period. (`B` is `orb p b`, and the last
statement holds for each
cusp chart `q` at `e = b_j`, which is unique up to a rotation.) -/
theorem prop_4_1 (hU : Uniformization) (hS : Near.Schottky) {δ : ℝ} (hδ : 0 < δ) (K : ℝ) {h : ℝ}
    (hh : 0 < h) : ∃ ε > 0, ∃ θ > 0, ∀ (c : ℂ) (p : ℕ) (b : ℕ → ℂ), Hyp δ K ε c p b → ∀ T : Finset
        ℂ,
      Disjoint (orb p b) T → T.card ≤ p → (∃ i, ∀ x ∈ T, h * spacing (orb p b) (b i) ≤ ‖x - b i‖) →
      ∀ v : ℂ, (∀ x ∈ orb p b ∪ T, x ^ 2 + c ∈ insert v ((orb p b ∪ T : Finset ℂ) : Set ℂ)) →
        c ∈ insert v ((orb p b ∪ T : Finset ℂ) : Set ℂ) →
        v ∉ orb p b ∪ T ∧ ∃ e ∈ orb p b, ∀ q, CuspChart ((orb p b ∪ T : Finset ℂ) : Set ℂ) e q →
          ∃ t : ℂ, ‖t‖ ≤ 1 - θ ∧ q t = v := by
  by_contra hcon
  push Not at hcon
  obtain ⟨S, hS0, hcost⟩ := transport_cost hU K
  obtain ⟨ε₀, hε₀, θ₀, hθ₀, H₀⟩ := step1 hU (a := 1 / 2) (η := 1) (by norm_num) (by norm_num)
      one_pos
  let s : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  have hs0 : ∀ n, 0 < s n := fun n => by positivity
  have hs1 : ∀ n, s n ≤ 1 / 2 := fun n => by
    simp only [s]; gcongr; linarith [n.cast_nonneg (α := ℝ)]
  have hslim : Tendsto s atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  choose c p b hyp T hdisj hcard hsep v himg hcv hbad using fun n : ℕ =>
    hcon (min (s n) ε₀) (lt_min (hs0 n) hε₀) (min (s n) θ₀) (lt_min (hs0 n) hθ₀)
  set E : ℕ → Finset ℂ := fun n => orb (p n) (b n) ∪ T n with hE
  have hC := fun n => (hyp n).cyc
  have hp := fun n => (hyp n).two
  have hBE : ∀ n, orb (p n) (b n) ⊆ E n := fun n => Finset.subset_union_left
  have hb : ∀ n i, b n i ≠ 0 := fun n i => by obtain ⟨r', hr, -⟩ := (hyp n).mod; exact hr.ne i
  have hA := fun n => added_of (hC n) (hp n) (hBE n) (himg n) (hcv n)
  have hbE : ∀ n i, b n i ∈ (E n : Set ℂ) := fun n i => hBE n (Cusp.mem_orb (hC n))
  -- the charts
  have hpr : ∀ n, ∃ pr : ℂ → ℂ → ℂ, (∀ i, CuspChart (E n : Set ℂ) (b n i) (pr (b n i))) ∧
      (v n ∉ E n → ∀ i, ∀ t : ℂ, ‖t‖ ≤ 1 - min (s n) θ₀ → pr (b n i) t ≠ v n) := fun n => by
    have h1 : ∀ e, ∃ q, e ∈ orb (p n) (b n) → CuspChart (E n : Set ℂ) e q ∧
        (v n ∉ E n → ∀ t : ℂ, ‖t‖ ≤ 1 - min (s n) θ₀ → q t ≠ v n) := fun e => by
      by_cases he : e ∈ orb (p n) (b n)
      · by_cases hv : v n ∈ E n
        · obtain ⟨q, hq⟩ := hU.chart _ (hA n).fin (hA n).nontriv e (hBE n he)
          exact ⟨q, fun _ => ⟨hq, fun h => absurd hv h⟩⟩
        · obtain ⟨q, hq, hq'⟩ := hbad n hv e he
          exact ⟨q, fun _ => ⟨hq, fun _ => hq'⟩⟩
      · exact ⟨id, fun h => absurd h he⟩
    choose pr h2 using h1
    exact ⟨pr, fun i => (h2 _ (Cusp.mem_orb (hC n))).1, fun hv i => (h2 _ (Cusp.mem_orb (hC n))).2
        hv⟩
  choose pr hpr hunseen using hpr
  -- Step 2
  have hC0 : 0 < Cusp.C₀ := one_pos.trans_le (Cusp.one_le_C₀ hU)
  set η : ℝ := Real.exp (-(S + 2)) * min 1 h / Cusp.C₀ ^ 2 with hη
  have hη0 : 0 < η := by have := lt_min one_pos hh; positivity
  have hsepE : ∀ n i, η * spacing (orb (p n) (b n)) (b n i) ≤ spacing (E n) (b n i) := fun n i => by
    obtain ⟨r', hr, -⟩ := (hyp n).mod
    obtain ⟨j, hj⟩ := hsep n
    obtain ⟨h1, h2, -⟩ := H₀ (c n) (p n) (b n) (E n) (v n) (pr n) (hC n) (hb n)
      ((hyp n).near.trans_le (min_le_right _ _)) (hA n) (hpr n)
      (fun hv i t ht => hunseen n hv i t (ht.trans (by linarith [min_le_right (s n) θ₀])))
    refine separation hU (hC n) (hb n) (added_c (hC n) (hp n) hr) (hA n) (hcost δ _ (c n) (p n)
        (b n)
      ((min_le_left _ _).trans (hs1 n)) (hyp n)) (S' := 2)
        (by rw [Finset.sum_add_distrib]; linarith)
      (lt_min one_pos hh) (j := j) ?_ i
    obtain ⟨x, hx, hne, h3⟩ := Cusp.exists_nearest (hA n).fin (hA n).nontriv (b n j)
    have h4 := Cusp.spacing_nonneg (orb (p n) (b n) : Set ℂ) (b n j)
    rw [h3]
    rcases Finset.mem_union.1 (show x ∈ orb (p n) (b n) ∪ T n from hx) with h5 | h5
    · calc _ ≤ 1 * spacing (orb (p n) (b n) : Set ℂ) (b n j) := by gcongr; exact min_le_left _ _
        _ ≤ _ := by rw [one_mul]; exact Cusp.spacing_le h5 hne
    · calc _ ≤ h * spacing (orb (p n) (b n) : Set ℂ) (b n j) := by gcongr; exact min_le_right _ _
        _ ≤ _ := hj x h5
  -- the limit multiplier
  let 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hμ1 : ∀ n, |‖Cusp.mult (p n) (b n)‖ - 1| ≤ s n := fun n => ((hyp n).near.trans_le
      (min_le_left _ _)).le
  obtain ⟨ξ, -, hξ⟩ := exists_ulim (𝒰 := 𝒰) (x := fun n => Cusp.mult (p n) (b n)) (C := 2)
    (Eventually.of_forall fun n => by have := (abs_le.1 (hμ1 n)).2; have := hs1 n; linarith)
  have hnorm : Tendsto (fun n => ‖Cusp.mult (p n) (b n)‖) 𝒰 (𝓝 1) := by
    refine Tendsto.mono_left ?_ h𝒰
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by rw [Real.norm_eq_abs]; exact hμ1 n)
        hslim
  have hξ1 : ‖ξ‖ = 1 := tendsto_nhds_unique hξ.norm hnorm
  have hξne : ξ ≠ 1 := by
    rintro rfl
    have h1 := (hξ.sub_const 1).norm
    rw [sub_self, norm_zero] at h1
    have := ge_of_tendsto' h1 fun n => (hyp n).away
    linarith
  have hζ : Tendsto (fun n => Cusp.mult (p n) (b n) / (‖Cusp.mult (p n) (b n)‖ : ℂ)) 𝒰 (𝓝 ξ) := by
    have h1 := hξ.div ((continuous_ofReal.tendsto _).comp hnorm) (by simp)
    rw [ofReal_one, div_one] at h1; exact h1
  -- normalization
  choose k k' hkk hmin using fun n => closest (hC n) (hp n)
  set d : ℕ → ℂ := fun n => b n (k' n) - b n (k n) with hd
  have hd0 : ∀ n, d n ≠ 0 := fun n => sub_ne_zero.2 (hkk n).symm
  obtain ⟨Cu, cl, hc1, hc2⟩ := exists_const hU
  have hinv : ∀ n z, b n (k n) + d n * ((z - b n (k n)) / d n) = z := fun n z => by
    have := hd0 n; field_simp; ring
  have hsub : ∀ n z w, ‖(z - b n (k n)) / d n - w‖ = ‖z - (b n (k n) + d n * w)‖ / ‖d n‖ :=
      fun n z w => by
    have := hd0 n
    rw [← norm_div]; congr 1; field_simp; ring
  refine Seq.false (𝒰 := 𝒰) (ξ := ξ) (η := η) (Cu := Cu) (cl := cl) (p := p)
    (E := fun n => (fun w => b n (k n) + d n * w) ⁻¹' (E n : Set ℂ))
    (b := fun n l => (b n (k n + l) - b n (k n)) / d n)
    (Q := fun n => conjP (c n) (b n (k n)) (d n))
    (ψ := fun n l t => (pr n (b n (k n + l)) t - b n (k n)) / d n)
    (lam := fun n w => ‖d n‖ * Cusp.lam (E n : Set ℂ)ᶜ (b n (k n) + d n * w)) hS ?_
  refine
    { xi_norm := hξ1
      xi_ne := hξne
      eta_pos := hη0
      cl_pos := fun a ha => (hc1 a ha).2
      p_pos := fun n => (hC n).pos
      fin := fun n => ?_
      poly := fun n => conjP_poly _ _ (hd0 n) _
      Qd := fun n => ?_
      b_zero := fun n => by simp
      b_one := fun n => ?_
      b_mem := fun n i => ?_
      fix := fun n i => ?_
      sep := fun n i e he hne => ?_
      ne := fun n i h0 hi => ?_
      psi_per := fun n => ?_
      chart := fun n i => chart_normalize hU hc1 hc2 (hA n).fin (hA n).nontriv (hbE n _) (hpr n _)
          (hd0 n)
      rot := fun a ha ε hε => ?_
      area := fun n => ?_ }
  · refine (hA n).fin.preimage fun x _ y _ hxy => ?_
    exact mul_left_cancel₀ (hd0 n) (add_left_cancel hxy)
  · unfold conjP; fun_prop
  · obtain ⟨l, -, hl⟩ := reach (hC n) (k n) (k' n)
    exact ⟨l, by rw [hl]; exact div_self (hd0 n)⟩
  · rw [mem_preimage, hinv]; exact hbE n _
  · rw [conjP_iter _ _ (hd0 n), hinv, iter (hC n), (hC n).per]
  · have h1 : b n (k n) + d n * e ≠ b n (k n + i) := fun h => hne (by
      rw [← h]; have := hd0 n; field_simp; ring)
    have h2 := Cusp.spacing_le (show b n (k n) + d n * e ∈ (E n : Set ℂ) from he) h1
    rw [norm_sub_rev, hsub, norm_sub_rev, le_div_iff₀ (norm_pos_iff.2 (hd0 n))]
    refine le_trans ?_ ((hsepE n (k n + i)).trans h2)
    gcongr; exact hmin n _
  · exact div_ne_zero (sub_ne_zero.2 (ne_of_lt (hC n) (k n) h0 hi)) (hd0 n)
  · simp only [(hC n).per, add_zero]
  · obtain ⟨ε₁, hε₁, θ₁, hθ₁, H₁⟩ := step1 hU (a := max a (1 / 2)) (η := ε) (lt_max_of_lt_right
      (by norm_num))
      (max_lt ha (by norm_num)) hε
    have hsub' : ball (0 : ℂ) a ⊆ ball 0 (max a (1 / 2)) := ball_subset_ball (le_max_left _ _)
    filter_upwards [h𝒰 (hslim.eventually_lt_const hε₁), h𝒰 (hslim.eventually_lt_const hθ₁),
      (tendsto_iff_norm_sub_tendsto_zero.1 hζ).eventually_lt_const hε] with n h1 h2 h3 l hl
    obtain ⟨-, -, h4⟩ := H₁ (c n) (p n) (b n) (E n) (v n) (pr n) (hC n) (hb n)
      ((hyp n).near.trans_le ((min_le_left _ _).trans h1.le)) (hA n) (hpr n)
      (fun hv i t ht => hunseen n hv i t (ht.trans (by linarith [min_le_left (s n) θ₀])))
    obtain ⟨Φ, ζ, h5, h6, h7, h8⟩ := h4 (k n) l hl
    refine ⟨Φ, ζ, h5.mono hsub', h6, fun hlp => by rw [h7 hlp]; exact h3.le, fun t ht => ?_⟩
    obtain ⟨g1, g2, g3, g4, g5⟩ := h8 t (hsub' ht)
    refine ⟨g1, g2, ?_, g4, g5⟩
    rw [conjP_iter _ _ (hd0 n), hinv, add_zero, g3]
  · rw [area_normalize hU (E n) (hA n).nontriv (hd0 n)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (E n).card ≤ p n + p n := (Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_image_le.trans (by simp)) (hcard n))
    have h2 : ((E n).card : ℝ) ≤ p n + p n := by exact_mod_cast h1
    nlinarith [Real.pi_pos]

end MLC.Crit

end

section

namespace MLC.Crit

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real Polynomial ENNReal
open MLC.Cusp (CuspChart Uniformization Cycle Moduli Added orb spacing rad cost pre)

/-! ## 8. Transport along `B`; Corollary 4.2 and Lemma 4.3 -/

/-- Transport along `B`: Lemma 2.5 for `E = B`, `V = {c}`. -/
structure Tr (c : ℂ) (p : ℕ) (b : ℕ → ℂ) (ρ₀ C : ℝ) : Prop where
  fwd : ∀ i, ∀ l ≤ p, ∀ h ≤ ρ₀, ∀ z, ‖z - b i‖ < h * spacing (orb p b) (b i) →
    ‖(fun z => z ^ 2 + c)^[l] z - b (i + l)‖ < C * h * spacing (orb p b) (b (i + l))
  third : ∀ i l, 1 ≤ l → l ≤ p → ∀ z, ‖z - b i‖ < ρ₀ * spacing (orb p b) (b i) →
    ‖(fun z => z ^ 2 + c)^[l] z - b (i + l)‖ < spacing (orb p b) (b (i + l)) / 3
  inj : ∀ i l, 1 ≤ l → l ≤ p → InjOn (fun z => z ^ 2 + c)^[l] (ball (b i) (ρ₀ * spacing (orb p b)
      (b i)))
  bwd : ∀ i l, 1 ≤ l → l ≤ p → ∀ h ≤ ρ₀, ∀ w, ‖w - b (i + l)‖ < h * spacing (orb p b) (b (i + l)) →
    ∃ z, (fun z => z ^ 2 + c)^[l] z = w ∧ ‖z - b i‖ < C * h * spacing (orb p b) (b i)

lemma spos {c : ℂ} {p : ℕ} {b : ℕ → ℂ} (hC : Cycle c p b) (hp : 2 ≤ p) (i : ℕ) : 0 < spacing (orb
    p b) (b i) :=
  Cusp.spacing_pos (orb p b).finite_toSet (Cusp.orb_nontrivial hC hp) _

lemma mem_orb_iff {c : ℂ} {p : ℕ} {b : ℕ → ℂ} (hC : Cycle c p b) {x : ℂ} : x ∈ orb p b ↔ ∃ i, x =
    b i :=
  ⟨fun h => by obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h; exact ⟨i, rfl⟩, fun ⟨i, h⟩
      => h ▸ Cusp.mem_orb hC⟩

/-- **Transport along `B`**, with constants that depend on `K` only. -/
theorem transport (hU : Uniformization) (K : ℝ) : ∃ ρ₀ C : ℝ, 0 < ρ₀ ∧ ρ₀ < 1 / 3 ∧ 1 ≤ C ∧
    ∀ (δ ε : ℝ) (c : ℂ) (p : ℕ) (b : ℕ → ℂ), ε ≤ 1 / 2 → Hyp δ K ε c p b → Tr c p b ρ₀ C := by
  obtain ⟨S, hS0, hS⟩ := transport_cost hU K
  obtain ⟨ρ₀, C, h1, h2, h3, H⟩ := Cusp.lemma_2_5 hU hS0
  refine ⟨ρ₀, C, h1, h2, h3, fun δ ε c p b hε h => ?_⟩
  obtain ⟨r', hr, -⟩ := h.mod
  have hC := h.cyc
  have hA := added_c hC h.two hr
  have hch : ∀ e, ∃ q, e ∈ orb p b → CuspChart (orb p b : Set ℂ) e q := fun e => by
    by_cases he : e ∈ orb p b
    · obtain ⟨q, hq⟩ := hU.chart _ hA.fin hA.nontriv e he; exact ⟨q, fun _ => hq⟩
    · exact ⟨id, fun h => absurd h he⟩
  choose pr hpr using hch
  have H1 := H c p b (orb p b) {c} pr hC hr.ne hA (fun i => hpr _ (Cusp.mem_orb hC))
      (hS δ ε c p b hε h)
  have hs := spos hC h.two
  have key : ∀ {i j : ℕ} {q g : ℂ → ℂ}, Cusp.Compar (orb p b : Set ℂ) (b i) (b j)
      q ρ₀ C g → ∀ t ≤ ρ₀, ∀ z,
      ‖z - b i‖ < t * spacing (orb p b) (b i) → ‖g z - b j‖ < C * t * spacing (orb p b) (b j) := by
    intro i j q g hg t ht z hz
    have h4 := (hg.bound z (by rw [mem_ball, dist_eq_norm]; exact hz.trans_le (by
        have := hs i; gcongr))).2
    have h5 : ‖z - b i‖ / spacing (orb p b) (b i) < t := by rwa [div_lt_iff₀ (hs i)]
    rw [div_le_iff₀ (hs j)] at h4
    refine h4.trans_lt ?_
    have := hs j
    gcongr
  refine ⟨fun i l hl t ht z hz => ?_, fun i l h0 hl z hz => ?_, fun i l h0 hl => (H1 i l h0
      hl).1.inj, fun i l h0 hl t ht w hw => ?_⟩
  · rcases Nat.eq_zero_or_pos l with rfl | h0
    · refine hz.trans_le ?_
      have h4 : 0 < t := pos_of_mul_pos_left ((norm_nonneg _).trans_lt hz) (hs i).le
      have := hs i
      simp only [add_zero]; gcongr; nlinarith
    · exact key (H1 i l h0 hl).1 t ht z hz
  · have := (H1 i l h0 hl).1.maps' (by rw [mem_ball, dist_eq_norm]; exact hz)
    rwa [mem_ball, dist_eq_norm] at this
  · obtain ⟨-, Ψ, h4, -, h5⟩ := H1 i l h0 hl
    exact ⟨Ψ w, h5 w (by rw [mem_ball, dist_eq_norm]; exact hw.trans_le (by
        have := hs (i + l); gcongr)), key h4 t ht w hw⟩

section
variable {c : ℂ} {p : ℕ} {b : ℕ → ℂ} {δ K ε : ℝ}

lemma Hyp.mono {ε' : ℝ} (h : Hyp δ K ε c p b) (hε : ε ≤ ε') : Hyp δ K ε' c p b :=
  ⟨h.cyc, h.two, h.mod, h.near.trans_le hε, h.away⟩

lemma Hyp.r_pos (h : Hyp δ K ε c p b) : 0 < ‖b 0‖ := by
  obtain ⟨r', hr, -⟩ := h.mod; exact norm_pos_iff.2 hr.pos

lemma Hyp.low (h : Hyp δ K ε c p b) (i : ℕ) : ‖b 0‖ ≤ ‖b i‖ := by
  obtain ⟨r', hr, -⟩ := h.mod; exact hr.low i

lemma Hyp.one_le (h : Hyp δ K ε c p b) : 1 ≤ K := by
  obtain ⟨r', hr, hK⟩ := h.mod
  obtain ⟨j, -, -, hj⟩ := hr.mem
  have h1 := (hr.low j).trans (hj.le.trans hK)
  have := h.r_pos
  by_contra hcon; push Not at hcon; nlinarith

/-- (4.1). -/
lemma Hyp.spacing_le (h : Hyp δ K ε c p b) (i : ℕ) : spacing (orb p b) (b i) ≤ (1 + K) * ‖b i‖ := by
  obtain ⟨r', hr, hK⟩ := h.mod
  have hC := h.cyc
  have h1 := h.one_le
  by_cases hi : b i = b 0
  · obtain ⟨j, h0, hj, hj'⟩ := hr.mem
    have h2 := Cusp.spacing_le (E := (orb p b : Set ℂ)) (e := b i) (x := b j) (Cusp.mem_orb hC) (by
      rw [hi]; simpa using ne_of_lt hC 0 h0 hj)
    have h3 := norm_sub_le (b j) (b i)
    rw [hi] at h2 h3 ⊢
    nlinarith
  · have h2 := Cusp.spacing_le (E := (orb p b : Set ℂ)) (e := b i) (x := b 0) (Cusp.mem_orb hC)
      (Ne.symm hi)
    have h3 := norm_sub_le (b 0) (b i)
    have := hr.low i
    nlinarith [norm_nonneg (b i)]

/-- `dist(c, B) = r ^ 2`. -/
lemma Hyp.dist_c (h : Hyp δ K ε c p b) (i : ℕ) : ‖b 0‖ ^ 2 ≤ ‖c - b i‖ := by
  obtain ⟨r', hr, -⟩ := h.mod
  obtain ⟨-, -, h1, h2, -⟩ := Cusp.lemma_2_4_b_sets h.cyc hr
  rw [← h1]; exact h2 _ (Cusp.mem_orb h.cyc)

/-- Two points of the cycle within a third of their spacings are equal. -/
lemma eq_of_near (hC : Cycle c p b) {i j : ℕ} (h : ‖b j - b i‖ < spacing (orb p b) (b i)) : b j =
    b i := by
  by_contra hne
  exact absurd (Cusp.spacing_le (E := (orb p b : Set ℂ)) (e := b i) (Cusp.mem_orb hC) hne)
      (not_le.2 h)

/-- If `x` is close to the critical point then `c` is not seen from the cycle in a set that
contains `P x` (this is
the use of Lemma 3.3 in the proofs of 4.2 and 4.3). -/
lemma not_seen (h : Hyp δ K ε c p b) {cl a α : ℝ} (hcl : 0 < cl) {E : Set ℂ}
    (H : ∀ e ∈ E, ∀ q, CuspChart E e q → ∀ t : ℂ, ‖t‖ ≤ a → ∀ e' ∈ E, e' ≠ e → cl * ‖e - e'‖ ≤ ‖q
        t - e'‖)
    (hα : α ^ 2 * (1 + cl) < cl) {x : ℂ} (hx : ‖x‖ < α * ‖b 0‖) (hxE : x ^ 2 + c ∈ E) {i : ℕ}
    (hi : b i ∈ E) {q : ℂ → ℂ} (hq : CuspChart E (b i) q) {t : ℂ} (ht : ‖t‖ ≤ a) (hqt : q t = c)
        : False := by
  have hr := h.r_pos
  have h1 : ‖c - (x ^ 2 + c)‖ = ‖x‖ ^ 2 := by rw [← norm_pow, ← norm_neg]; congr 1; ring
  have h2 : ‖x‖ ^ 2 < α ^ 2 * ‖b 0‖ ^ 2 := by rw [← mul_pow]; gcongr
  have h3 := h.dist_c i
  have hα1 : α ^ 2 < 1 := by by_contra hcon; push Not at hcon; nlinarith
  have h4 : ‖c - b i‖ ≤ ‖x‖ ^ 2 + ‖b i - (x ^ 2 + c)‖ := by
    rw [← h1]
    have := norm_sub_le_norm_sub_add_norm_sub c (x ^ 2 + c) (b i)
    rwa [norm_sub_rev (x ^ 2 + c)] at this
  have hr2 : 0 < ‖b 0‖ ^ 2 := by positivity
  have hne : x ^ 2 + c ≠ b i := fun h5 => by
    rw [h5] at h1; rw [h1] at h3; nlinarith
  have h5 := H _ hi q hq t ht _ hxE hne
  rw [hqt, h1] at h5
  nlinarith

end

/-- A constant `α` with `α ^ 2 (1 + c) < c`. -/
lemma exists_alpha {cl m : ℝ} (hcl : 0 < cl) (hm : 0 < m) : ∃ α, 0 < α ∧ α ≤ m ∧ α ^ 2 * (1 + cl)
    < cl := by
  have h1 : 0 < cl / (2 * (1 + cl)) := by positivity
  have h2 : cl / (2 * (1 + cl)) < 1 := by rw [div_lt_one (by positivity)]; linarith
  refine ⟨min m (cl / (2 * (1 + cl))), lt_min hm h1, min_le_left _ _, ?_⟩
  have h3 := min_le_right m (cl / (2 * (1 + cl)))
  have h4 := lt_min hm h1
  calc _ ≤ (cl / (2 * (1 + cl))) * 1 * (1 + cl) := by rw [sq]; gcongr; exact h3.trans h2.le
    _ = cl / 2 := by field_simp
    _ < cl := by linarith

/-- **Corollary 4.2** (`d = 2`): the other cycles of period at most `p` do not come close to the
critical point. -/
theorem cor_4_2 (hU : Uniformization) (hS : Near.Schottky) {δ : ℝ} (hδ : 0 < δ) (K : ℝ) :
    ∃ ε > 0, ∃ α > 0, ∀ (c : ℂ) (p : ℕ) (b : ℕ → ℂ), Hyp δ K ε c p b → ∀ (q : ℕ) (w : ℕ → ℂ),
        Cycle c q w → q ≤ p →
      orb q w ≠ orb p b → ∀ i, α * ‖b 0‖ ≤ ‖w i‖ := by
  obtain ⟨ρ₀, C, hρ0, hρ1, hC1, hT⟩ := transport hU K
  obtain ⟨Cu, cl, hc1, hc2⟩ := exists_const hU
  set K' := max K 1 with hK'
  have hK'1 : 1 ≤ K' := le_max_right _ _
  set h := min ρ₀ (1 / (2 * C * (1 + K'))) with hh
  have hh0 : 0 < h := lt_min hρ0 (by positivity)
  obtain ⟨ε, hε, θ, hθ, H⟩ := prop_4_1 hU hS hδ K hh0
  have hθ1 : 1 - θ < 1 := by linarith
  obtain ⟨α, hα0, hα1, hα2⟩ := exists_alpha (hc1 _ hθ1).2 (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨min ε (1 / 2), lt_min hε (by norm_num), α, hα0, fun c p b hyp q w hw hq hne m => ?_⟩
  by_contra hcon
  push Not at hcon
  have hC := hyp.cyc
  have hp := hyp.two
  have hTr := hT δ _ c p b (min_le_right _ _) hyp
  have hr := hyp.r_pos
  have hs := spos hC hp
  -- the two cycles are disjoint
  have hdisj : Disjoint (orb p b) (orb q w) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i, rfl⟩ := (mem_orb_iff hC).1 hx
    obtain ⟨j, hj⟩ := (mem_orb_iff hw).1 hx'
    have h1 : ∀ l, b (i + l) = w (j + l) := fun l => by rw [← iter hC, ← iter hw, hj]
    refine hne (Finset.Subset.antisymm (fun y hy => ?_) fun y hy => ?_)
    · obtain ⟨k, rfl⟩ := (mem_orb_iff hw).1 hy
      obtain ⟨l, -, hl⟩ := reach hw j k
      rw [← hl, ← h1]; exact Cusp.mem_orb hC
    · obtain ⟨k, rfl⟩ := (mem_orb_iff hC).1 hy
      obtain ⟨l, -, hl⟩ := reach hC i k
      rw [← hl, h1]; exact Cusp.mem_orb hw
  -- separation
  have hsep : ∃ i, ∀ x ∈ orb q w, h * spacing (orb p b) (b i) ≤ ‖x - b i‖ := by
    refine ⟨0, fun x hx => ?_⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨a, rfl⟩ := (mem_orb_iff hw).1 hx
    obtain ⟨l, hl, hl'⟩ := reach hw a m
    have h1 := hTr.fwd 0 l (hl.le.trans hq) h (min_le_left _ _) _ hlt
    rw [iter hw, hl', zero_add] at h1
    have h2 := hyp.spacing_le l
    have h3 : C * h ≤ 1 / (2 * (1 + K')) := by
      calc _ ≤ C * (1 / (2 * C * (1 + K'))) := by gcongr; exact min_le_right _ _
        _ = _ := by field_simp
    have h4 : C * h * spacing (orb p b) (b l) ≤ ‖b l‖ / 2 := by
      calc _ ≤ 1 / (2 * (1 + K')) * ((1 + K') * ‖b l‖) := by
            have := hs l
            gcongr
            exact h2.trans (by gcongr; exact le_max_left _ _)
        _ = _ := by field_simp
    have h5 := norm_sub_norm_le (b l) (w m)
    rw [norm_sub_rev] at h5
    have h6 := hyp.low l
    nlinarith
  have himg : ∀ x ∈ orb p b ∪ orb q w, x ^ 2 + c ∈ insert c ((orb p b ∪ orb q w : Finset ℂ)
      : Set ℂ) := fun x hx => by
    refine mem_insert_of_mem _ ?_
    rcases Finset.mem_union.1 hx with h2 | h2
    · obtain ⟨i, rfl⟩ := (mem_orb_iff hC).1 h2
      rw [← hC.step]; exact Finset.mem_union_left _ (Cusp.mem_orb hC)
    · obtain ⟨i, rfl⟩ := (mem_orb_iff hw).1 h2
      rw [← hw.step]; exact Finset.mem_union_right _ (Cusp.mem_orb hw)
  obtain ⟨-, e, he, h1⟩ := H c p b (hyp.mono (min_le_left _ _)) (orb q w) hdisj
    (Finset.card_image_le.trans (by simpa using hq)) hsep c himg (mem_insert _ _)
  · obtain ⟨i, rfl⟩ := (mem_orb_iff hC).1 he
    have hE' := (Cusp.orb_nontrivial hC hp).mono (show (orb p b : Set ℂ) ⊆ (orb p b ∪ orb q w :
        Finset ℂ) by
      exact_mod_cast Finset.subset_union_left)
    have hE := (orb p b ∪ orb q w).finite_toSet
    have hi : b i ∈ ((orb p b ∪ orb q w : Finset ℂ) : Set ℂ) := Finset.mem_union_left _ he
    obtain ⟨g, hg⟩ := hU.chart _ hE hE' _ hi
    obtain ⟨t, ht, hgt⟩ := h1 g hg
    refine not_seen hyp (hc1 _ hθ1).2 (fun e he q hq t ht => (hc2 _ hθ1 _ hE hE' e he q hq t
        ht).2) hα2 hcon ?_ hi hg ht hgt
    rw [← hw.step]; exact Finset.mem_union_right _ (Cusp.mem_orb hw)

/-- **Lemma 4.3(a)** (`d = 2`). -/
theorem lemma_4_3_a (hU : Uniformization) (hS : Near.Schottky) {δ : ℝ} (hδ : 0 < δ) (K : ℝ) :
    ∃ ε > 0, ∃ α > 0, ∀ (c : ℂ) (p : ℕ) (b : ℕ → ℂ), Hyp δ K ε c p b → ∀ x : ℂ, ‖x‖ < α * ‖b 0‖ →
      ∀ l ≤ p, (fun z => z ^ 2 + c)^[l] x ∉ orb p b := by
  obtain ⟨ρ₀, C, hρ0, hρ1, hC1, hT⟩ := transport hU K
  obtain ⟨Cu, cl, hc1, hc2⟩ := exists_const hU
  obtain ⟨ε, hε, θ, hθ, H⟩ := prop_4_1 hU hS hδ K hρ0
  have hθ1 : 1 - θ < 1 := by linarith
  obtain ⟨α, hα0, hα1, hα2⟩ := exists_alpha (hc1 _ hθ1).2 (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨min ε (1 / 2), lt_min hε (by norm_num), α, hα0, fun c p b hyp x hx j => ?_⟩
  have hC := hyp.cyc
  have hp := hyp.two
  have hTr := hT δ _ c p b (min_le_right _ _) hyp
  have hr := hyp.r_pos
  have hs := spos hC hp
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj hmem
  obtain ⟨m, hm⟩ := (mem_orb_iff hC).1 hmem
  have hxr : ‖x‖ < ‖b 0‖ := by nlinarith
  rcases Nat.lt_or_ge j 2 with hj2 | hj2
  · interval_cases j
    · have := hyp.low m
      rw [Function.iterate_zero_apply] at hm
      rw [hm] at hxr; linarith
    · rw [Function.iterate_one] at hm
      have h1 := hyp.dist_c m
      rw [← hm, show c - (x ^ 2 + c) = -(x ^ 2) by ring, norm_neg, norm_pow] at h1
      have : ‖x‖ ^ 2 < ‖b 0‖ ^ 2 := by gcongr
      linarith
  set T : Finset ℂ := (Finset.range j).image fun l => (fun z => z ^ 2 + c)^[l] x with hTdef
  have hTm : ∀ l < j, (fun z => z ^ 2 + c)^[l] x ∈ T := fun l hl => Finset.mem_image.2 ⟨l,
      Finset.mem_range.2 hl, rfl⟩
  have hTm' : ∀ y ∈ T, ∃ l < j, y = (fun z => z ^ 2 + c)^[l] x := fun y hy => by
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hy; exact ⟨l, Finset.mem_range.1 hl, rfl⟩
  have hdisj : Disjoint (orb p b) T := by
    rw [Finset.disjoint_right]
    intro y hy
    obtain ⟨l, hl, rfl⟩ := hTm' y hy
    exact ih l hl (by omega)
  have hsep : ∃ i, ∀ y ∈ T, ρ₀ * spacing (orb p b) (b i) ≤ ‖y - b i‖ := by
    refine ⟨0, fun y hy => ?_⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨l, hl, rfl⟩ := hTm' y hy
    have h1 := hTr.third 0 (j - l) (by omega) (by omega) _ hlt
    have h2 : (fun z => z ^ 2 + c)^[j - l] ((fun z => z ^ 2 + c)^[l] x) = b m := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hl.le, hm]
    rw [h2] at h1
    have h3 := eq_of_near hC (h1.trans (by linarith [hs (0 + (j - l))]))
    have h4 := hTr.inj 0 (j - l) (by omega) (by omega) (by rw [mem_ball, dist_eq_norm]; exact hlt)
      (mem_ball_self (mul_pos hρ0 (hs 0))) (by rw [h2, iter hC, h3])
    exact ih l hl (by omega) (h4 ▸ Cusp.mem_orb hC)
  have himg : ∀ y ∈ orb p b ∪ T, y ^ 2 + c ∈ insert c ((orb p b ∪ T : Finset ℂ) : Set ℂ) :=
      fun y hy => by
    refine mem_insert_of_mem _ ?_
    rcases Finset.mem_union.1 hy with h2 | h2
    · obtain ⟨i, rfl⟩ := (mem_orb_iff hC).1 h2
      rw [← hC.step]; exact Finset.mem_union_left _ (Cusp.mem_orb hC)
    · obtain ⟨l, hl, rfl⟩ := hTm' y h2
      have h3 : ((fun z => z ^ 2 + c)^[l] x) ^ 2 + c = (fun z => z ^ 2 + c)^[l + 1] x := by
        rw [Function.iterate_succ_apply']
      rw [h3]
      rcases Nat.lt_or_ge (l + 1) j with h4 | h4
      · exact Finset.mem_union_right _ (hTm _ h4)
      · rw [show l + 1 = j by omega, hm]; exact Finset.mem_union_left _ (Cusp.mem_orb hC)
  obtain ⟨-, e, he, h1⟩ := H c p b (hyp.mono (min_le_left _ _)) T hdisj
    (Finset.card_image_le.trans (by simpa using hj)) hsep c himg (mem_insert _ _)
  · obtain ⟨i, rfl⟩ := (mem_orb_iff hC).1 he
    have hE' := (Cusp.orb_nontrivial hC hp).mono (show (orb p b : Set ℂ) ⊆ (orb p b ∪ T : Finset
        ℂ) by
      exact_mod_cast Finset.subset_union_left)
    have hE := (orb p b ∪ T).finite_toSet
    have hi : b i ∈ ((orb p b ∪ T : Finset ℂ) : Set ℂ) := Finset.mem_union_left _ he
    obtain ⟨g, hg⟩ := hU.chart _ hE hE' _ hi
    obtain ⟨t, ht, hgt⟩ := h1 g hg
    exact not_seen hyp (hc1 _ hθ1).2 (fun e he q hq t ht => (hc2 _ hθ1 _ hE hE' e he q hq t ht).2)
        hα2 hx
      (Finset.mem_union_right _ (by simpa using hTm 1 (by omega))) hi hg ht hgt

/-- The critical orbit: `z_0 = 0`, `z_1 = c`, … -/
noncomputable def zz (c : ℂ) (l : ℕ) : ℂ := (fun z => z ^ 2 + c)^[l] 0

lemma zz_succ (c : ℂ) (l : ℕ) : zz c (l + 1) = zz c l ^ 2 + c := Function.iterate_succ_apply' _ _ _

lemma zz_one (c : ℂ) : zz c 1 = c := by simp [zz]

/-- The points `z_0, …, z_{j-1}`. -/
noncomputable def head (c : ℂ) (j : ℕ) : Finset ℂ := (Finset.range j).image (zz c)

lemma mem_head {c : ℂ} {j : ℕ} {y : ℂ} : y ∈ head c j ↔ ∃ l < j, y = zz c l := by
  simp [head, eq_comm]

lemma head_image {c : ℂ} {p : ℕ} {b : ℕ → ℂ} (hC : Cycle c p b) {j : ℕ} :
    ∀ x ∈ orb p b ∪ head c j, x ^ 2 + c ∈ insert (zz c j) ((orb p b ∪ head c j : Finset ℂ)
        : Set ℂ) := by
  intro y hy
  rcases Finset.mem_union.1 hy with h2 | h2
  · obtain ⟨i, rfl⟩ := (mem_orb_iff hC).1 h2
    rw [← hC.step]; exact mem_insert_of_mem _ (Finset.mem_union_left _ (Cusp.mem_orb hC))
  · obtain ⟨l, hl, rfl⟩ := mem_head.1 h2
    rw [← zz_succ]
    rcases Nat.lt_or_ge (l + 1) j with h4 | h4
    · exact mem_insert_of_mem _ (Finset.mem_union_right _ (mem_head.2 ⟨_, h4, rfl⟩))
    · rw [show l + 1 = j by omega]; exact mem_insert _ _

lemma head_crit {c : ℂ} {p : ℕ} {b : ℕ → ℂ} {j : ℕ} (hj : 1 ≤ j) :
    c ∈ insert (zz c j) ((orb p b ∪ head c j : Finset ℂ) : Set ℂ) := by
  rcases Nat.lt_or_ge 1 j with h | h
  · exact mem_insert_of_mem _ (Finset.mem_union_right _ (mem_head.2 ⟨1, h, (zz_one c).symm⟩))
  · rw [show j = 1 by omega, zz_one]; exact mem_insert _ _

/-- **Lemma 4.3** (`d = 2`): (a) and (b), with the same `ε`. -/
theorem lemma_4_3 (hU : Uniformization) (hS : Near.Schottky) {δ : ℝ} (hδ : 0 < δ) (K : ℝ) :
    ∃ ε > 0, ∃ α > 0, ∀ (c : ℂ) (p : ℕ) (b : ℕ → ℂ), Hyp δ K ε c p b →
      (∀ x : ℂ, ‖x‖ < α * ‖b 0‖ → ∀ l ≤ p, (fun z => z ^ 2 + c)^[l] x ∉ orb p b) ∧
      InjOn (zz c) (Iic p) := by
  obtain ⟨ε₁, hε₁, α, hα, H₁⟩ := lemma_4_3_a hU hS hδ K
  set K' := max K 1 with hK'
  have hK'1 : 1 ≤ K' := le_max_right _ _
  set h := min (1 / 3) (1 / (1 + K')) with hh
  have hh0 : 0 < h := lt_min (by norm_num) (by positivity)
  obtain ⟨ε, hε, θ, hθ, H⟩ := prop_4_1 hU hS hδ K hh0
  refine ⟨min ε ε₁, lt_min hε hε₁, α, hα, fun c p b hyp => ?_⟩
  have h43 := H₁ c p b (hyp.mono (min_le_right _ _))
  have hC := hyp.cyc
  have hp := hyp.two
  have hr := hyp.r_pos
  have hs := spos hC hp
  have hzB : ∀ l ≤ p, zz c l ∉ orb p b := fun l hl => h43 0 (by simpa using mul_pos hα hr) l hl
  refine ⟨h43, ?_⟩
  have key : ∀ j, 1 ≤ j → j ≤ p → ∀ l < j, zz c l ≠ zz c j := by
    intro j hj1 hj l hl heq
    have hdisj : Disjoint (orb p b) (head c j) := by
      rw [Finset.disjoint_right]
      intro y hy
      obtain ⟨m, hm, rfl⟩ := mem_head.1 hy
      exact hzB m (by omega)
    have hsep : ∃ i, ∀ y ∈ head c j, h * spacing (orb p b) (b i) ≤ ‖y - b i‖ := by
      by_contra hcon
      push Not at hcon
      choose y hy hy' using hcon
      choose m hm hm' using fun i => mem_head.1 (hy i)
      have hm0 : ∀ i, m i ≠ 0 := fun i h0 => by
        have h1 := hy' i
        rw [hm' i, h0, show zz c 0 = 0 from rfl, zero_sub, norm_neg] at h1
        have h2 := hyp.spacing_le i
        have h3 : h * spacing (orb p b) (b i) ≤ 1 / (1 + K') * ((1 + K') * ‖b i‖) := by
          have := hs i
          gcongr
          · exact min_le_right _ _
          · exact h2.trans (by gcongr; exact le_max_left _ _)
        rw [one_div, inv_mul_cancel_left₀ (by positivity)] at h3
        linarith
      obtain ⟨i, hi, i', hi', hne, h1⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
        (s := Finset.range p) (t := Finset.Ico 1 j) (f := m) (by simp; omega)
        (fun i _ => by simpa using ⟨Nat.one_le_iff_ne_zero.2 (hm0 i), hm i⟩)
      have hbne : b i ≠ b i' := fun h => hne (hC.inj (by simpa using hi) (by simpa using hi') h)
      have h2 := hy' i
      have h3 := hy' i'
      rw [hm' i] at h2
      rw [hm' i', ← h1] at h3
      have h4 := Cusp.spacing_le (E := (orb p b : Set ℂ)) (e := b i) (Cusp.mem_orb hC) hbne.symm
      have h5 := Cusp.spacing_le (E := (orb p b : Set ℂ)) (e := b i') (Cusp.mem_orb hC) hbne
      have h6 := norm_sub_le_norm_sub_add_norm_sub (b i) (zz c (m i)) (b i')
      rw [norm_sub_rev (b i) (zz c _)] at h6
      rw [norm_sub_rev] at h4
      have h7 : h ≤ 1 / 3 := min_le_left _ _
      have := hs i; have := hs i'
      nlinarith
    have h1 := (H c p b (hyp.mono (min_le_left _ _)) (head c j) hdisj
      (Finset.card_image_le.trans (by simpa using hj)) hsep (zz c j) (head_image hC)
          (head_crit hj1)).1
    exact h1 (Finset.mem_union_right _ (mem_head.2 ⟨l, hl, heq.symm⟩))
  intro i hi j hj hij
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact absurd hij (key j (by omega) hj i h1)
  · exact h1
  · exact absurd hij.symm (key i (by omega) hi j h1)

end MLC.Crit

end

section

namespace MLC.Crit

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real Polynomial ENNReal
open MLC.Cusp (CuspChart Uniformization Cycle Moduli Added orb spacing rad cost pre)

/-! ## 9. Scales along the critical orbit: Proposition 4.4 -/

lemma iter_deriv (c : ℂ) (l : ℕ) (x : ℂ) :
    HasDerivAt (fun z => z ^ 2 + c)^[l] (∏ m ∈ Finset.range l, 2 * (fun z => z ^ 2 + c)^[m] x)
        x := by
  induction l with
  | zero => simpa using hasDerivAt_id x
  | succ l ih =>
    have h1 := (ih.fun_pow 2).add_const c
    rw [Finset.prod_range_succ]
    have h2 : (fun z => z ^ 2 + c)^[l + 1] = fun z => (fun z => z ^ 2 + c)^[l] z ^ 2 + c := by
      funext z; rw [Function.iterate_succ_apply']
    rw [h2]
    convert h1 using 1
    push_cast; ring

/-- `Π_j = ∏_{1 ≤ l < j} P'(z_l) = (P^{j-1})'(c)`. -/
noncomputable def Pj (c : ℂ) (j : ℕ) : ℂ := ∏ l ∈ Finset.Ico 1 j, 2 * zz c l

lemma zz_iter (c : ℂ) (l m : ℕ) : (fun z => z ^ 2 + c)^[m] (zz c l) = zz c (l + m) := by
  rw [zz, zz, ← Function.iterate_add_apply, add_comm]

lemma Pj_deriv (c : ℂ) (j : ℕ) : HasDerivAt (fun z => z ^ 2 + c)^[j - 1] (Pj c j) c := by
  convert iter_deriv c (j - 1) c using 1
  rw [Pj, Finset.prod_Ico_eq_prod_range]
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [← zz_iter, zz_one]

/-- **The image of a disk by a polynomial** without critical values in `D(P a, R)`: the points
near `a` are mapped
into `D(P a, R)`. (Koebe's quarter theorem for the inverse branch.) -/
lemma branch_subset (P : ℂ[X]) {a : ℂ} {R : ℝ} (hR : 0 < R)
    (hcv : ∀ x, P.derivative.eval x = 0 → P.eval x ∉ ball (P.eval a) R) :
    ∀ x ∈ ball a (R / (4 * ‖P.derivative.eval a‖)), P.eval x ∈ ball (P.eval a) R := by
  set S : Set ℂ := (P.eval '' {k | P.derivative.eval k = 0})ᶜ
  have hcov : Cusp.Cov P.eval univ S :=
    ⟨isOpen_univ, P.differentiable.differentiableOn, P.isCoveringMapOn_eval.comp_homeomorph
        (Homeomorph.Set.univ ℂ)⟩
  obtain ⟨F, h1, -, h3, h4⟩ := hcov.lift isOpen_ball (convex_ball (P.eval a) R) (f := id)
      differentiableOn_id
    (fun y hy => by rintro ⟨x, hx, rfl⟩; exact hcv x hx hy) (mem_ball_self hR) (mem_univ a) rfl
  have hinj : InjOn F (ball (P.eval a) R) := fun x hx y hy hxy => by
    have := h3 x hx; rw [hxy, h3 y hy] at this; exact this.symm
  have h5 := Cusp.quarter' hR h1 hinj
  have h6 : P.derivative.eval a * deriv F (P.eval a) = 1 := by
    have g1 : HasDerivAt P.eval (P.derivative.eval a) (F (P.eval a)) :=
        by rw [h4]; exact P.hasDerivAt a
    have g2 := g1.comp _ (h1.differentiableAt (ball_mem_nhds _ hR)).hasDerivAt
    refine (g2.congr_of_eventuallyEq ?_).unique (hasDerivAt_id _)
    filter_upwards [ball_mem_nhds _ hR] with y hy using (h3 y hy).symm
  have h7 : R / (4 * ‖P.derivative.eval a‖) = R * ‖deriv F (P.eval a)‖ / 4 := by
    have h8 := congrArg norm h6
    rw [norm_mul, norm_one] at h8
    have h9 : ‖P.derivative.eval a‖ ≠ 0 := left_ne_zero_of_mul_eq_one h8
    field_simp
    linear_combination -h8
  intro x hx
  rw [h7] at hx
  rw [h4] at h5
  obtain ⟨y, hy, rfl⟩ := h5 hx
  rw [h3 y hy]; exact hy

/-- A map of the disk of radius `ϱ` that omits two points, normalized. -/
lemma normalize_omit {H : ℂ → ℂ} (hH : Differentiable ℂ H) {A B : ℂ} (hAB : A ≠ B) {ϱ : ℝ}
    (hϱ : 0 < ϱ)
    (h : ∀ u : ℂ, ‖u‖ < ϱ → H u ≠ A ∧ H u ≠ B) : ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, g z ≠ 0 ∧ g z ≠ 1) ∧ ‖g 0‖ * ‖A - B‖ = ‖A - H 0‖ ∧
      ‖deriv g 0‖ * ‖A - B‖ = ϱ * ‖deriv H 0‖ := by
  have hd : A - B ≠ 0 := sub_ne_zero.2 hAB
  have hd' : ‖A - B‖ ≠ 0 := norm_ne_zero_iff.2 hd
  refine ⟨fun w => (A - H (ϱ * w)) / (A - B), by fun_prop, fun z hz => ?_, ?_, ?_⟩
  · have h1 := h (ϱ * z) (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hϱ.le]
      have := mem_ball_zero_iff.1 hz; nlinarith)
    refine ⟨div_ne_zero (sub_ne_zero.2 h1.1.symm) hd, fun h2 => h1.2 ?_⟩
    rw [div_eq_one_iff_eq hd] at h2
    exact sub_right_injective h2
  · simp only [mul_zero, norm_div]; field_simp
  · have h1 : HasDerivAt (fun w : ℂ => (A - H (ϱ * w)) / (A - B)) (-(deriv H 0 * ϱ) / (A - B))
      0 := by
      have h2 : HasDerivAt H (deriv H 0) ((ϱ : ℂ) * 0) := by rw [mul_zero]; exact (hH 0).hasDerivAt
      have h3 : HasDerivAt (fun w : ℂ => (ϱ : ℂ) * w) ϱ 0 :=
        by simpa using (hasDerivAt_id' (0 : ℂ)).const_mul (ϱ : ℂ)
      exact ((h2.comp 0 h3).const_sub A).div_const _
    rw [h1.deriv, norm_div, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hϱ.le]
    field_simp

lemma omit_bound (hS : Near.Schottky) (M : ℝ) : ∃ C > 0, ∀ (H : ℂ → ℂ) (A B : ℂ) (ϱ : ℝ),
    Differentiable ℂ H → A ≠ B →
    0 < ϱ → (∀ u : ℂ, ‖u‖ < ϱ → H u ≠ A ∧ H u ≠ B) → ‖A - H 0‖ ≤ M * ‖A - B‖ → ϱ * ‖deriv H 0‖ ≤ C
        * ‖A - B‖ := by
  obtain ⟨S, h⟩ := hS M
  refine ⟨2 * |S| + 1, by positivity, fun H A B ϱ hH hAB hϱ h1 h2 => ?_⟩
  obtain ⟨g, g1, g2, g3, g4⟩ := normalize_omit hH hAB hϱ h1
  have hd : 0 < ‖A - B‖ := norm_pos_iff.2 (sub_ne_zero.2 hAB)
  have h3 := h g g1 g2 (le_of_mul_le_mul_right (g3.le.trans h2) hd)
  have h4 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f := g) (c := 0) (R := 1 / 2)
      (C := S) (by norm_num)
    ((g1.mono (closedBall_subset_ball (by norm_num))).diffContOnCl_ball subset_rfl)
    (fun z hz => h3 z (by simpa using (mem_sphere_zero_iff_norm.1 hz).le))
  rw [← g4]
  gcongr
  have := le_abs_self S
  linarith [show S / (1 / 2) = 2 * S by ring]

lemma omit_small (hS : Near.Schottky) : ∃ C > 0, ∀ (H : ℂ → ℂ) (A B : ℂ) (ϱ t : ℝ),
    Differentiable ℂ H → A ≠ B →
    0 < ϱ → (∀ u : ℂ, ‖u‖ < ϱ → H u ≠ A ∧ H u ≠ B) → t ≤ 1 → ‖A - H 0‖ ≤ t * ‖A - B‖ →
    ϱ * ‖deriv H 0‖ ≤ C * √t * ‖A - B‖ := by
  obtain ⟨C, hC, h⟩ := landau hS
  refine ⟨C, hC, fun H A B ϱ t hH hAB hϱ h1 ht h2 => ?_⟩
  obtain ⟨g, g1, g2, g3, g4⟩ := normalize_omit hH hAB hϱ h1
  have hd : 0 < ‖A - B‖ := norm_pos_iff.2 (sub_ne_zero.2 hAB)
  have h3 : ‖g 0‖ ≤ t := le_of_mul_le_mul_right (g3.le.trans h2) hd
  rw [← g4]
  gcongr
  exact (h g g1 g2 (h3.trans ht)).trans (by gcongr)

section
variable {c : ℂ} {p : ℕ} {b : ℕ → ℂ} {δ K ε : ℝ}

/-- `H(u) = P^{j-1}(c + u)`; with `u = x²` it is `P^j(x)`. -/
lemma sq_param {α r : ℝ} (hα : 0 < α) (hr : 0 < r) {u : ℂ} (hu : ‖u‖ < α ^ 2 * r ^ 2) (j : ℕ)
    (hj : 1 ≤ j) :
    ∃ x : ℂ, ‖x‖ < α * r ∧ (fun z => z ^ 2 + c)^[j - 1] (c + u) = (fun z => z ^ 2 + c)^[j] x := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq u two_pos
  refine ⟨x, ?_, ?_⟩
  · rw [← hx, norm_pow, ← mul_pow] at hu
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hu
  · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [Function.iterate_succ_apply, ← hx, Nat.add_sub_cancel, add_comm]

lemma H_diff (c : ℂ) (j : ℕ) : Differentiable ℂ fun u => (fun z => z ^ 2 + c)^[j - 1] (c + u) :=
    fun u =>
  ((iter_deriv c (j - 1) (c + u)).differentiableAt).comp u (by fun_prop)

lemma H_deriv (c : ℂ) (j : ℕ) : deriv (fun u => (fun z => z ^ 2 + c)^[j - 1] (c + u)) 0 =
    Pj c j := by
  have h1 : HasDerivAt (fun z => z ^ 2 + c)^[j - 1] (Pj c j) (c + 0) :=
      by rw [add_zero]; exact Pj_deriv c j
  have h2 := h1.comp 0 ((hasDerivAt_id' (0 : ℂ)).const_add c)
  rw [mul_one] at h2; exact h2.deriv

lemma H_zero (c : ℂ) {j : ℕ} (hj : 1 ≤ j) : (fun z => z ^ 2 + c)^[j - 1] (c + 0) = zz c j := by
  have h1 := zz_iter c 1 (j - 1)
  rw [zz_one, show 1 + (j - 1) = j by omega] at h1
  rw [add_zero]; exact h1

/-- `σ_j = dist(z_j, B)`. -/
noncomputable def sig (c : ℂ) (p : ℕ) (b : ℕ → ℂ) (j : ℕ) : ℝ := infDist (zz c j) (orb p b)

lemma sig_le (hC : Cycle c p b) (j i : ℕ) : sig c p b j ≤ ‖zz c j - b i‖ := by
  rw [← dist_eq_norm]; exact infDist_le_dist_of_mem (Cusp.mem_orb hC)

lemma le_sig (hC : Cycle c p b) {j : ℕ} {m : ℝ} (h : ∀ i, m ≤ ‖zz c j - b i‖) : m ≤ sig c p b j :=
    by
  refine (le_infDist ⟨b 0, Cusp.mem_orb hC⟩).2 fun y hy => ?_
  obtain ⟨i, rfl⟩ := (mem_orb_iff hC).1 hy
  rw [dist_eq_norm]; exact h i

end

/-- The conclusions (a), (c), (d) of Proposition 4.4 at the time `j`, with constant `C`. -/
structure Scales (c : ℂ) (p : ℕ) (b : ℕ → ℂ) (C : ℝ) (j : ℕ) : Prop where
  a_low : C⁻¹ * sig c p b j ≤ ‖Pj c j‖ * ‖b 0‖ ^ 2
  a_up : ‖Pj c j‖ * ‖b 0‖ ^ 2 ≤ C * sig c p b j
  near : ∃ i, ‖zz c j - b i‖ ≤ C * spacing (orb p b) (b i) ∧ C⁻¹ * spacing (orb p b) (b i)
      ≤ sig c p b j ∧
    sig c p b j ≤ C * spacing (orb p b) (b i)
  d : ∀ l < j, C⁻¹ * max (sig c p b l) (sig c p b j) ≤ ‖zz c l - zz c j‖
/-- **Step 1** of the proof of Proposition 4.4: separation gives the scales. -/
theorem scales_of_sep (hU : Uniformization) (hS : Near.Schottky) {δ : ℝ} (hδ : 0 < δ) (K : ℝ)
    {h₁ : ℝ}
    (hh₁ : 0 < h₁) : ∃ ε > 0, ∃ C ≥ 1, ∀ (c : ℂ) (p : ℕ) (b : ℕ → ℂ), Hyp δ K ε c p b → ∀ j,
        1 ≤ j → j ≤ p →
      (∀ i, h₁ * spacing (orb p b) (b i) ≤ ‖zz c j - b i‖) → Scales c p b C j := by
  obtain ⟨ρ₀, C, hρ0, hρ1, hC1, hT⟩ := transport hU K
  obtain ⟨Cu, cl, hc1, hc2⟩ := exists_const hU
  obtain ⟨ε₁, hε₁, α, hα, H₁⟩ := lemma_4_3 hU hS hδ K
  set h₂ := min ρ₀ (h₁ / C) with hh₂
  have hh₂0 : 0 < h₂ := lt_min hρ0 (by positivity)
  obtain ⟨ε, hε, θ, hθ, H⟩ := prop_4_1 hU hS hδ K hh₂0
  have hθ1 : 1 - θ < 1 := by linarith
  set D := max 1 (Cu (1 - θ)) with hD
  have hD1 : 1 ≤ D := le_max_left _ _
  set k := min 1 (cl (1 - θ)) / D with hk
  have hk0 : 0 < k := div_pos (lt_min one_pos (hc1 _ hθ1).2) (by linarith)
  have hk1 : k ≤ 1 := by rw [hk, div_le_one (by linarith)]; exact (min_le_left _ _).trans hD1
  obtain ⟨M, hM, HM⟩ := omit_bound hS D
  set C₁ := D + 4 / k + M / (α ^ 2 * (k * h₁)) + 1 / (k * h₁) + (1 / k + 1) with hC₁
  have t1 : 0 < 4 / k := by positivity
  have t2 : 0 < M / (α ^ 2 * (k * h₁)) := by positivity
  have t3 : 0 < 1 / (k * h₁) := by positivity
  have t4 : 0 < 1 / k := by positivity
  have hC₁1 : 1 ≤ C₁ := by linarith
  have hC₁0 : 0 < C₁ := by linarith
  refine ⟨min (1 / 2) (min ε ε₁), lt_min (by norm_num) (lt_min hε hε₁), C₁, hC₁1,
      fun c p b hyp j hj1 hj hsj => ?_⟩
  have hC := hyp.cyc
  have hp := hyp.two
  have hTr := hT δ _ c p b (min_le_left _ _) hyp
  obtain ⟨h43, hzinj⟩ := H₁ c p b (hyp.mono ((min_le_right _ _).trans (min_le_right _ _)))
  have hr := hyp.r_pos
  have hs := spos hC hp
  have hzB : ∀ l ≤ p, zz c l ∉ orb p b := fun l hl => h43 0 (by simpa using mul_pos hα hr) l hl
  have hdisj : Disjoint (orb p b) (head c j) := by
    rw [Finset.disjoint_right]
    intro y hy
    obtain ⟨m, hm, rfl⟩ := mem_head.1 hy
    exact hzB m (by omega)
  have hsep : ∀ y ∈ head c j, h₂ * spacing (orb p b) (b 0) ≤ ‖y - b 0‖ := by
    intro y hy
    by_contra hlt
    push Not at hlt
    obtain ⟨l, hl, rfl⟩ := mem_head.1 hy
    have h1 := hTr.fwd 0 (j - l) (by omega) h₂ (min_le_left _ _) _ hlt
    rw [zz_iter, show l + (j - l) = j by omega] at h1
    have h2 := hsj (0 + (j - l))
    have h3 : C * h₂ ≤ h₁ := by
      calc _ ≤ C * (h₁ / C) := by gcongr; exact min_le_right _ _
        _ = h₁ := by field_simp
    have := hs (0 + (j - l))
    nlinarith
  obtain ⟨-, e, he, h1⟩ := H c p b (hyp.mono ((min_le_right _ _).trans (min_le_left _ _)))
      (head c j) hdisj
    (Finset.card_image_le.trans (by simpa using hj)) ⟨0, hsep⟩ (zz c j) (head_image hC)
        (head_crit hj1)
  obtain ⟨i, rfl⟩ := (mem_orb_iff hC).1 he
  have hBE : (orb p b : Set ℂ) ⊆ (orb p b ∪ head c j : Finset ℂ) := by exact_mod_cast
      Finset.subset_union_left
  have hE' := (Cusp.orb_nontrivial hC hp).mono hBE
  have hE := (orb p b ∪ head c j).finite_toSet
  have hi : b i ∈ ((orb p b ∪ head c j : Finset ℂ) : Set ℂ) := hBE he
  obtain ⟨g, hg⟩ := hU.chart _ hE hE' _ hi
  obtain ⟨t, ht, hgt⟩ := h1 g hg
  obtain ⟨h2, h3⟩ := hc2 _ hθ1 _ hE hE' _ hi g hg t ht
  rw [hgt] at h2 h3
  -- the basic estimates
  have hspE := Cusp.spacing_pos hE hE' (b i)
  have hle : spacing ((orb p b ∪ head c j : Finset ℂ) : Set ℂ) (b i) ≤ spacing (orb p b) (b i) := by
    obtain ⟨x, hx, hne, h4⟩ := Cusp.exists_nearest (orb p b).finite_toSet (Cusp.orb_nontrivial hC
        hp) (b i)
    rw [h4]; exact Cusp.spacing_le (hBE hx) hne
  have hup' : ‖zz c j - b i‖ ≤ D * spacing ((orb p b ∪ head c j : Finset ℂ) : Set ℂ) (b i) :=
    h2.trans (by gcongr; exact le_max_right _ _)
  have hup : ‖zz c j - b i‖ ≤ D * spacing (orb p b) (b i) := hup'.trans (by gcongr)
  have hlow : ∀ e' ∈ ((orb p b ∪ head c j : Finset ℂ) : Set ℂ), k * ‖zz c j - b i‖ ≤ ‖zz c j - e'‖
      := by
    intro e' he'
    by_cases hne : e' = b i
    · rw [hne]; exact mul_le_of_le_one_left (norm_nonneg _) hk1
    · have h4 := h3 e' he' hne
      have h5 := Cusp.spacing_le he' hne
      rw [norm_sub_rev] at h5
      have h6 := (lt_min one_pos (hc1 _ hθ1).2)
      calc k * ‖zz c j - b i‖ ≤ k * (D * ‖b i - e'‖) := by gcongr; exact hup'.trans (by gcongr)
        _ = min 1 (cl (1 - θ)) * ‖b i - e'‖ := by rw [hk]; field_simp
        _ ≤ cl (1 - θ) * ‖b i - e'‖ := by gcongr; exact min_le_right _ _
        _ ≤ _ := h4
  have hσ1 : sig c p b j ≤ ‖zz c j - b i‖ := sig_le hC j i
  have hσ2 : k * ‖zz c j - b i‖ ≤ sig c p b j := le_sig hC fun m => hlow _ (hBE (Cusp.mem_orb hC))
  have hzl : ∀ l < j, k * ‖zz c j - b i‖ ≤ ‖zz c l - zz c j‖ := fun l hl => by
    rw [norm_sub_rev (zz c l)]; exact hlow _ (Finset.mem_union_right _ (mem_head.2 ⟨l, hl, rfl⟩))
  have hsi := hs i
  have hsj' := hsj i
  have hσs : spacing (orb p b) (b i) ≤ 1 / (k * h₁) * sig c p b j := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    calc _ = k * (h₁ * spacing (orb p b) (b i)) := by ring
      _ ≤ _ := (by gcongr : _ ≤ k * ‖zz c j - b i‖).trans hσ2
  have hσ0 : 0 < sig c p b j := pos_of_mul_pos_right (hsi.trans_le hσs) t3.le
  -- (a), lower bound
  have hP0 : Pj c j ≠ 0 := by
    rw [Pj, Finset.prod_ne_zero_iff]
    intro l hl h0
    rw [Finset.mem_Ico] at hl
    have h4 : zz c l = zz c 0 := by
      rw [show zz c 0 = 0 from rfl]; exact (mul_eq_zero.1 h0).resolve_left two_ne_zero
    have h5 := hzinj (show l ≤ p by omega) (show (0 : ℕ) ≤ p by omega) h4
    omega
  have hP : 0 < ‖Pj c j‖ := norm_pos_iff.2 hP0
  have hlowa : sig c p b j ≤ 4 / k * (‖Pj c j‖ * ‖b 0‖ ^ 2) := by
    obtain ⟨P, hP'⟩ := iter_poly c (j - 1)
    have hfun : (fun z => z ^ 2 + c)^[j - 1] = P.eval := funext hP'
    have hder : ∀ x, P.derivative.eval x = ∏ m ∈ Finset.range (j - 1), 2 * (fun z => z ^ 2 +
        c)^[m] x := fun x => by
      have h4 := iter_deriv c (j - 1) x
      rw [hfun] at h4
      exact (P.hasDerivAt x).unique h4
    have hPc : P.eval c = zz c j := by rw [← hP', ← H_zero c hj1, add_zero]
    have hdc : P.derivative.eval c = Pj c j := by
      have h4 := Pj_deriv c j
      rw [hfun] at h4; exact (P.hasDerivAt c).unique h4
    have h5 := branch_subset P (a := c) (R := k * sig c p b j) (by positivity) (fun x hx => by
      rw [hder, Finset.prod_eq_zero_iff] at hx
      obtain ⟨m, hm, hm0⟩ := hx
      rw [Finset.mem_range] at hm
      have h6 : (fun z => z ^ 2 + c)^[m] x = zz c 0 := (mul_eq_zero.1 hm0).resolve_left two_ne_zero
      have h7 : P.eval x = zz c (j - 1 - m) := by
        rw [← hP', show j - 1 = (j - 1 - m) + m by omega, Function.iterate_add_apply, h6, zz_iter,
            zero_add]
        congr 1; omega
      rw [h7, hPc, mem_ball, dist_eq_norm, not_lt]
      exact (by gcongr : k * sig c p b j ≤ k * ‖zz c j - b i‖).trans (hzl _ (by omega)))
    have h8 : b 1 ∉ ball c (k * sig c p b j / (4 * ‖P.derivative.eval c‖)) := fun h9 => by
      have h10 := h5 _ h9
      rw [hPc, ← hP', iter hC, mem_ball, dist_eq_norm, norm_sub_rev] at h10
      have h11 := sig_le hC j (1 + (j - 1))
      nlinarith
    rw [mem_ball, dist_eq_norm, not_lt, hdc] at h8
    have h9 : ‖b 1 - c‖ = ‖b 0‖ ^ 2 := by rw [show (1 : ℕ) = 0 + 1 from rfl, hC.step,
        add_sub_cancel_right, norm_pow]
    rw [h9, div_le_iff₀ (by positivity)] at h8
    rw [div_mul_eq_mul_div, le_div_iff₀ hk0]
    linarith
  -- (a), upper bound
  have hupa : ‖Pj c j‖ * ‖b 0‖ ^ 2 ≤ M / (α ^ 2 * (k * h₁)) * sig c p b j := by
    obtain ⟨x, hx, hne, h4⟩ := Cusp.exists_nearest (orb p b).finite_toSet (Cusp.orb_nontrivial hC
        hp) (b i)
    have h5 := HM (fun u => (fun z => z ^ 2 + c)^[j - 1] (c + u)) (b i) x (α ^ 2 * ‖b 0‖ ^ 2)
        (H_diff c j) hne.symm
      (by positivity) (fun u hu => by
        obtain ⟨y, hy, hy'⟩ := sq_param (c := c) hα hr hu j hj1
        have h6 := h43 y hy j hj
        rw [hy']
        exact ⟨fun h => h6 (h ▸ he), fun h => h6 (h ▸ hx)⟩)
      (by simp only [H_zero c hj1]; rw [norm_sub_rev, norm_sub_rev (b i) x, ← h4]; exact hup)
    rw [H_deriv, norm_sub_rev (b i) x, ← h4] at h5
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc _ = α ^ 2 * ‖b 0‖ ^ 2 * ‖Pj c j‖ * (k * h₁) := by ring
      _ ≤ M * spacing (orb p b) (b i) * (k * h₁) := by gcongr
      _ ≤ M * (1 / (k * h₁) * sig c p b j) * (k * h₁) := by gcongr
      _ = _ := by field_simp
  have w1 : 4 / k ≤ C₁ := by linarith
  have w2 : M / (α ^ 2 * (k * h₁)) ≤ C₁ := by linarith
  have w3 : 1 / (k * h₁) ≤ C₁ := by linarith
  have w4 : D ≤ C₁ := by linarith
  have w5 : 1 / k + 1 ≤ C₁ := by linarith
  have w6 : D * spacing (orb p b) (b i) ≤ C₁ * spacing (orb p b) (b i) :=
      mul_le_mul_of_nonneg_right w4 hsi.le
  have w7 : 0 ≤ ‖Pj c j‖ * ‖b 0‖ ^ 2 := by positivity
  clear_value C₁
  refine ⟨?_, hupa.trans (mul_le_mul_of_nonneg_right w2 hσ0.le), ⟨i, hup.trans w6, ?_,
      hσ1.trans (hup.trans w6)⟩, fun l hl => ?_⟩
  · rw [inv_mul_le_iff₀ hC₁0]; exact hlowa.trans (mul_le_mul_of_nonneg_right w1 w7)
  · rw [inv_mul_le_iff₀ hC₁0]; exact hσs.trans (mul_le_mul_of_nonneg_right w3 hσ0.le)
  · rw [inv_mul_le_iff₀ hC₁0]
    have h4 : sig c p b j ≤ 1 / k * ‖zz c l - zz c j‖ := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hk0, mul_comm]
      exact (by gcongr : k * sig c p b j ≤ k * ‖zz c j - b i‖).trans (hzl l hl)
    have h5 : sig c p b l ≤ sig c p b j + ‖zz c l - zz c j‖ := by
      rw [← dist_eq_norm]; exact infDist_le_infDist_add_dist
    have h6 : (1 / k + 1) * ‖zz c l - zz c j‖ ≤ C₁ * ‖zz c l - zz c j‖ :=
        mul_le_mul_of_nonneg_right w5 (norm_nonneg _)
    refine max_le ?_ ?_ <;> nlinarith only [h4, h5, h6, norm_nonneg (zz c l - zz c j)]

/-- **(4.5)** for `d = 2`: `-B` keeps its distance from `B`. -/
lemma neg_sep {c : ℂ} {p : ℕ} {b : ℕ → ℂ} {δ K ε ρ₀ C : ℝ} (hyp : Hyp δ K ε c p b)
    (hT : Tr c p b ρ₀ C) (n m : ℕ) :
    min ρ₀ (1 / (1 + K)) * spacing (orb p b) (b n) ≤ ‖b n + b m‖ := by
  have hC := hyp.cyc
  have hs := spos hC hyp.two
  have hK := hyp.one_le
  by_contra hlt
  push Not at hlt
  have h1 : ‖-b m - b n‖ < ρ₀ * spacing (orb p b) (b n) := by
    rw [← norm_neg]
    calc _ = ‖b n + b m‖ := by congr 1; ring
      _ < _ := hlt
      _ ≤ _ := by have := hs n; gcongr; exact min_le_left _ _
  have h2 := hT.third n 1 le_rfl (by have := hyp.two; omega) _ h1
  have h3 : (-b m) ^ 2 + c = b (m + 1) := by rw [hC.step]; ring
  rw [Function.iterate_one, h3] at h2
  have h4 := eq_of_near hC (h2.trans (by linarith [hs (n + 1)]))
  have h5 : b m = b n := by
    have h6 := congrArg (fun z => z ^ 2 + c)^[p - 1] h4
    have := hyp.two
    rwa [iter hC, iter hC, show m + 1 + (p - 1) = m + p by omega, show n + 1 + (p - 1) =
        n + p by omega,
      hC.per, hC.per] at h6
  rw [h5, ← two_mul, norm_mul, Complex.norm_ofNat] at hlt
  have h7 := hyp.spacing_le n
  have h8 : min ρ₀ (1 / (1 + K)) * spacing (orb p b) (b n) ≤ 1 / (1 + K) * ((1 + K) * ‖b n‖) := by
    have := hs n; gcongr; exact min_le_right _ _
  have h9 : 1 / (1 + K) * ((1 + K) * ‖b n‖) = ‖b n‖ := by field_simp
  rw [h9] at h8
  linarith [norm_nonneg (b n)]

/-- **Step 2** of the proof of Proposition 4.4: statement (b). -/
theorem prop_4_4_b (hU : Uniformization) (hS : Near.Schottky) {δ : ℝ} (hδ : 0 < δ) (K : ℝ) :
    ∃ ε > 0, ∃ h > 0, ∀ (c : ℂ) (p : ℕ) (b : ℕ → ℂ), Hyp δ K ε c p b → ∀ j, 1 ≤ j → j ≤ p →
      ∀ i, h * spacing (orb p b) (b i) ≤ ‖zz c j - b i‖ := by
  obtain ⟨ρ₀, C, hρ0, hρ1, hC1, hT⟩ := transport hU K
  obtain ⟨ε₁, hε₁, α, hα, H₁⟩ := lemma_4_3 hU hS hδ K
  by_cases hK : 1 ≤ K
  swap
  · exact ⟨1, one_pos, 1, one_pos, fun c p b hyp => absurd hyp.one_le hK⟩
  set c₄ := min ρ₀ (1 / (1 + K)) with hc₄
  have hc₄0 : 0 < c₄ := lt_min hρ0 (by positivity)
  obtain ⟨ε₂, hε₂, C₁, hC₁, H₂⟩ := scales_of_sep hU hS hδ K (half_pos hc₄0)
  obtain ⟨M, hM, HM⟩ := omit_small hS
  have hC₁0 : 0 < C₁ := by linarith
  set β := c₄ * α ^ 2 / (4 * C₁ * M) with hβ
  have hβ0 : 0 < β := by positivity
  set t := min (c₄ / 2) (min 1 (β ^ 2)) with ht
  have ht0 : 0 < t := lt_min (by positivity) (lt_min one_pos (by positivity))
  have htc : t ≤ c₄ / 2 := min_le_left _ _
  have ht1 : t ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have htβ : √t ≤ β := by
    rw [Real.sqrt_le_left hβ0.le]; exact (min_le_right _ _).trans (min_le_right _ _)
  have htρ : t ≤ ρ₀ := htc.trans (by linarith [min_le_left ρ₀ (1 / (1 + K))])
  have htK : t ≤ 1 / (1 + K) := htc.trans (by linarith [min_le_right ρ₀ (1 / (1 + K))])
  have hC0 : 0 < C := by linarith
  have hCh : C * (t / C ^ 2) = t / C := by field_simp
  have hCh2 : C * (t / C) = t := by field_simp
  have h1C : t / C ≤ t := div_le_self ht0.le hC1
  have h2C : t / C ^ 2 ≤ t := div_le_self ht0.le (one_le_pow₀ hC1)
  refine ⟨min (1 / 2) (min ε₁ ε₂), lt_min (by norm_num) (lt_min hε₁ hε₂), t / C ^ 2, by positivity,
    fun c p b hyp j hj1 hj i => ?_⟩
  by_contra hlt
  push Not at hlt
  have hC := hyp.cyc
  have hp := hyp.two
  have hTr := hT δ _ c p b (min_le_left _ _) hyp
  obtain ⟨h43, -⟩ := H₁ c p b (hyp.mono ((min_le_right _ _).trans (min_le_left _ _)))
  have hr := hyp.r_pos
  have hs := spos hC hp
  -- the index `i - j`
  obtain ⟨n, hn⟩ : ∃ n, b (n + j) = b i := by
    refine ⟨i + (p - 1) * j, ?_⟩
    have h1 : i + (p - 1) * j + j = i + j * p := by
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
      rw [Nat.add_sub_cancel]; ring
    rw [h1]; exact (periodic hC).nat_mul j i
  rw [← hn] at hlt
  -- the points `y_l`
  obtain ⟨y, hy1, hy2⟩ := hTr.bwd n j hj1 hj _ (h2C.trans htρ) _ hlt
  rw [hCh] at hy2
  have hyl : ∀ l ≤ p, ‖(fun z => z ^ 2 + c)^[l] y - b (n + l)‖ < t * spacing (orb p b)
      (b (n + l)) := fun l hl => by
    have := hTr.fwd n l hl _ (h1C.trans htρ) y hy2; rwa [hCh2] at this
  have hy0 : y ≠ 0 := by
    rintro rfl
    have h1 := hyl 0 (Nat.zero_le _)
    rw [Function.iterate_zero_apply, zero_sub, norm_neg, add_zero] at h1
    have h2 : t * spacing (orb p b) (b n) ≤ 1 / (1 + K) * ((1 + K) * ‖b n‖) := by
      have := hs n; gcongr; exact hyp.spacing_le n
    rw [one_div, inv_mul_cancel_left₀ (by positivity)] at h2
    linarith
  -- the largest `l` with `z_l ≠ y_l`
  obtain ⟨l, hl, hne, heq⟩ : ∃ l < j, zz c l ≠ (fun z => z ^ 2 + c)^[l] y ∧ zz c (l + 1) =
      (fun z => z ^ 2 + c)^[l + 1] y := by
    by_contra hcon
    push Not at hcon
    have h1 : ∀ l ≤ j, zz c l ≠ (fun z => z ^ 2 + c)^[l] y := fun l => by
      induction l with
      | zero => exact fun _ h => hy0 h.symm
      | succ l ih => exact fun hl => hcon l (by omega) (ih (by omega))
    exact h1 j le_rfl hy1.symm
  have hneg : zz c l = -(fun z => z ^ 2 + c)^[l] y := by
    rw [zz_succ, Function.iterate_succ_apply'] at heq
    exact (sq_eq_sq_iff_eq_or_eq_neg.1 (add_right_cancel heq)).resolve_left hne
  have hl1 : 1 ≤ l := by
    rcases Nat.eq_zero_or_pos l with rfl | h
    · rw [Function.iterate_zero_apply, show zz c 0 = 0 from rfl, zero_eq_neg]
        at hneg; exact absurd hneg hy0
    · exact h
  have hzl : ‖zz c l + b (n + l)‖ < t * spacing (orb p b) (b (n + l)) := by
    have h1 := hyl l (by omega)
    rw [hneg, ← norm_neg]; convert h1 using 2; ring
  have hsn := hs (n + l)
  -- `z_l` satisfies (b) with `c₄ / 2`
  have hsepl : ∀ m, c₄ / 2 * max (spacing (orb p b) (b (n + l))) (spacing (orb p b) (b m))
      ≤ ‖zz c l - b m‖ := fun m => by
    have h1 := neg_sep hyp hTr (n + l) m
    have h2 := neg_sep hyp hTr m (n + l)
    rw [add_comm (b m)] at h2
    have h3 : c₄ * max (spacing (orb p b) (b (n + l))) (spacing (orb p b) (b m))
        ≤ ‖b (n + l) + b m‖ := by
      rw [mul_max_of_nonneg _ _ hc₄0.le]; exact max_le h1 h2
    have h4 : ‖b (n + l) + b m‖ ≤ ‖zz c l + b (n + l)‖ + ‖zz c l - b m‖ := by
      have := norm_sub_le (zz c l + b (n + l)) (zz c l - b m)
      rwa [show zz c l + b (n + l) - (zz c l - b m) = b (n + l) + b m by ring] at this
    have h5 : t * spacing (orb p b) (b (n + l)) ≤ c₄ / 2 * max (spacing (orb p b)
        (b (n + l))) (spacing (orb p b) (b m)) := by
      gcongr; exact le_max_left _ _
    linarith
  have hsc := (H₂ c p b (hyp.mono ((min_le_right _ _).trans (min_le_right _ _)))
      l hl1 (by omega) (fun m =>
    le_trans (by gcongr; exact le_max_right _ _) (hsepl m))).a_low
  have hσ : c₄ / 2 * spacing (orb p b) (b (n + l)) ≤ sig c p b l := le_sig hC fun m =>
    le_trans (by gcongr; exact le_max_left _ _) (hsepl m)
  -- the maps omit `-B`
  obtain ⟨x, hx, hxne, h4⟩ := Cusp.exists_nearest (orb p b).finite_toSet
      (Cusp.orb_nontrivial hC hp) (b (n + l))
  have homit : ∀ u : ℂ, ‖u‖ < α ^ 2 * ‖b 0‖ ^ 2 → ∀ m, (fun z => z ^ 2 + c)^[l - 1]
      (c + u) ≠ -b m := fun u hu m h => by
    obtain ⟨w, hw, hw'⟩ := sq_param (c := c) hα hr hu l hl1
    refine h43 w hw (l + 1) (by omega) ?_
    rw [Function.iterate_succ_apply', ← hw', h, neg_sq, ← hC.step]
    exact Cusp.mem_orb hC
  obtain ⟨m, rfl⟩ := (mem_orb_iff hC).1 hx
  have hnn : ‖-b (n + l) - -b m‖ = spacing (orb p b) (b (n + l)) := by rw [h4]; congr 1; ring
  have h5 := HM (fun u => (fun z => z ^ 2 + c)^[l - 1] (c + u)) (-b (n + l)) (-b m)
      (α ^ 2 * ‖b 0‖ ^ 2) t (H_diff c l)
    (fun h => hxne (neg_injective h).symm) (by positivity) (fun u hu => ⟨homit u hu _,
        homit u hu _⟩) ht1 (by
      simp only [H_zero c hl1]
      rw [hnn, ← norm_neg]
      convert hzl.le using 2; ring)
  rw [H_deriv, hnn] at h5
  rw [inv_mul_le_iff₀ hC₁0] at hsc
  have h6 : α ^ 2 * (c₄ / 2 * spacing (orb p b) (b (n + l))) ≤ C₁ * (M * β * spacing (orb
      p b) (b (n + l))) := by
    calc _ ≤ α ^ 2 * (C₁ * (‖Pj c l‖ * ‖b 0‖ ^ 2)) := mul_le_mul_of_nonneg_left (hσ.trans
        hsc) (by positivity)
      _ = C₁ * (α ^ 2 * ‖b 0‖ ^ 2 * ‖Pj c l‖) := by ring
      _ ≤ C₁ * (M * √t * spacing (orb p b) (b (n + l))) := by gcongr
      _ ≤ _ := by gcongr
  have h7 : C₁ * (M * β * spacing (orb p b) (b (n + l))) = α ^ 2 * (c₄ / 4 * spacing (orb
      p b) (b (n + l))) := by
    rw [hβ]; field_simp
  rw [h7] at h6
  have h8 : 0 < α ^ 2 * (c₄ * spacing (orb p b) (b (n + l))) := by positivity
  nlinarith

/-- **Proposition 4.4** (`d = 2`): scales along the critical orbit. The constants `ε, h, C` depend
on `δ, K` only. -/
theorem prop_4_4 (hU : Uniformization) (hS : Near.Schottky) {δ : ℝ} (hδ : 0 < δ) (K : ℝ) :
    ∃ ε > 0, ∃ h > 0, ∃ C ≥ 1, ∀ (c : ℂ) (p : ℕ) (b : ℕ → ℂ), Hyp δ K ε c p b → ∀ j, 1 ≤ j → j ≤ p →
      (C⁻¹ * sig c p b j ≤ ‖Pj c j‖ * ‖b 0‖ ^ 2 ∧ ‖Pj c j‖ * ‖b 0‖ ^ 2 ≤ C * sig c p b j) ∧
      (∀ i, h * spacing (orb p b) (b i) ≤ ‖zz c j - b i‖) ∧
      (∃ i, ‖zz c j - b i‖ ≤ C * spacing (orb p b) (b i) ∧ C⁻¹ * spacing (orb p b) (b i)
          ≤ sig c p b j ∧
        sig c p b j ≤ C * spacing (orb p b) (b i)) ∧
      ∀ l < j, h * max (sig c p b l) (sig c p b j) ≤ ‖zz c l - zz c j‖ := by
  obtain ⟨ε₁, hε₁, h, hh, H₁⟩ := prop_4_4_b hU hS hδ K
  obtain ⟨ε₂, hε₂, C, hC, H₂⟩ := scales_of_sep hU hS hδ K hh
  have hC0 : 0 < C := by linarith
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, min h C⁻¹, lt_min hh (by positivity), C, hC,
      fun c p b hyp j hj1 hj => ?_⟩
  have hb := H₁ c p b (hyp.mono (min_le_left _ _)) j hj1 hj
  have hs := H₂ c p b (hyp.mono (min_le_right _ _)) j hj1 hj hb
  have h0 := spos hyp.cyc hyp.two
  refine ⟨⟨hs.a_low, hs.a_up⟩, fun i => le_trans (by have := h0 i; gcongr; exact min_le_left _ _)
      (hb i), hs.near, fun l hl =>
    le_trans ?_ (hs.d l hl)⟩
  have h1 : 0 ≤ max (sig c p b l) (sig c p b j) := le_max_of_le_left infDist_nonneg
  gcongr; exact min_le_right _ _

end MLC.Crit

end

section

namespace MLC.Crit

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real Polynomial ENNReal
open MLC.Cusp (CuspChart Uniformization Moduli Added orb spacing rad cost pre)

/-! ## 10. Proposition 5.1 -/

/-- Derivative bounds from the bounds in Lemma 2.5. -/
lemma compar_deriv {E : Set ℂ} {e₁ e₂ : ℂ} {q g : ℂ → ℂ} {ρ₀ C : ℝ} (hg : Cusp.Compar E e₁ e₂ q ρ₀
    C g) (hρ : 0 < ρ₀)
    (hC : 1 ≤ C) (h1 : 0 < spacing E e₁) (h2 : 0 < spacing E e₂) :
    g e₁ = e₂ ∧ ∀ z ∈ ball e₁ (ρ₀ / 2 * spacing E e₁), (4096 * C)⁻¹ ≤ spacing E e₁ / spacing E e₂
        * ‖deriv g z‖ ∧
      spacing E e₁ / spacing E e₂ * ‖deriv g z‖ ≤ 4096 * C := by
  set s₁ := spacing E e₁
  set s₂ := spacing E e₂
  have hC0 : 0 < C := by linarith
  have he : e₁ ∈ ball e₁ (ρ₀ * s₁) := mem_ball_self (by positivity)
  have hge : g e₁ = e₂ := by
    have h3 := (hg.bound e₁ he).2
    rw [sub_self, norm_zero, zero_div, mul_zero] at h3
    have h4 : ‖g e₁ - e₂‖ ≤ 0 := by
      by_contra hcon; push Not at hcon
      exact absurd h3 (not_le.2 (by positivity))
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h4)
  have hd := (hg.diff.differentiableAt (isOpen_ball.mem_nhds he)).hasDerivAt
  have hsl := hd.tendsto_slope.norm
  have hev : ∀ᶠ z in 𝓝[≠] e₁, s₂ / (C * s₁) ≤ ‖slope g e₁ z‖ ∧ ‖slope g e₁ z‖ ≤ C * s₂ / s₁ := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds he), self_mem_nhdsWithin]
        with z hz hne
    have h3 : 0 < ‖z - e₁‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    obtain ⟨h4, h5⟩ := hg.bound z hz
    rw [slope_def_field, hge, norm_div]
    constructor
    · rw [div_le_div_iff₀ (by positivity) h3]
      rw [inv_mul_le_iff₀ hC0, div_le_iff₀ h1] at h4
      calc s₂ * ‖z - e₁‖ ≤ s₂ * (C * (‖g z - e₂‖ / s₂) * s₁) := by gcongr
        _ = _ := by field_simp
    · rw [div_le_div_iff₀ h3 h1]
      rw [div_le_iff₀ h2] at h5
      calc ‖g z - e₂‖ * s₁ ≤ C * (‖z - e₁‖ / s₁) * s₂ * s₁ := by gcongr
        _ = _ := by field_simp
  have h3 := ge_of_tendsto hsl (hev.mono fun z hz => hz.1)
  have h4 := le_of_tendsto hsl (hev.mono fun z hz => hz.2)
  have h5 : ball e₁ (2 * (ρ₀ / 2 * s₁)) = ball e₁ (ρ₀ * s₁) := by congr 1; ring
  refine ⟨hge, fun z hz => ?_⟩
  have h6 : e₁ ∈ ball e₁ (ρ₀ / 2 * s₁) := mem_ball_self (by positivity)
  have h7 := (Quad.NT.koebe_two (by positivity : 0 < ρ₀ / 2 * s₁) (h5 ▸ hg.diff) (h5 ▸ hg.inj)
      h6 hz).1
  have h8 := (Quad.NT.koebe_two (by positivity : 0 < ρ₀ / 2 * s₁) (h5 ▸ hg.diff) (h5 ▸ hg.inj)
      hz h6).1
  constructor
  · have h9 := h3.trans h8
    rw [div_le_iff₀ (by positivity)] at h9
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    calc 1 = s₂ / s₂ := (div_self h2.ne').symm
      _ ≤ 4096 * ‖deriv g z‖ * (C * s₁) / s₂ := by gcongr
      _ = _ := by ring
  · calc s₁ / s₂ * ‖deriv g z‖ ≤ s₁ / s₂ * (4096 * (C * s₂ / s₁)) := by gcongr; exact h7.trans (by
      gcongr)
      _ = _ := by field_simp

/-- **Proposition 5.1** (`d = 2`). The constants depend on `K` only. `G` is the branch of `P^{-l}`
that sends `b_{i+l}` to
`b_i`; the returns are the case `l = p`. -/
theorem prop_5_1 (hU : Uniformization) (K : ℝ) : ∃ ρ C : ℝ, 0 < ρ ∧ 1 ≤ C ∧ ∀ (δ ε : ℝ) (c : ℂ)
    (p : ℕ) (b : ℕ → ℂ),
    ε ≤ 1 / 2 → Hyp δ K ε c p b → ∀ i l, 1 ≤ l → l ≤ p →
      (InjOn (fun z => z ^ 2 + c)^[l] (ball (b i) (ρ * spacing (orb p b) (b i))) ∧
        MapsTo (fun z => z ^ 2 + c)^[l] (ball (b i) (ρ * spacing (orb p b) (b i)))
          (ball (b (i + l)) (spacing (orb p b) (b (i + l)) / 3)) ∧
        ∀ z ∈ ball (b i) (ρ * spacing (orb p b) (b i)),
          C⁻¹ ≤ spacing (orb p b) (b i) / spacing (orb p b) (b (i + l)) * ‖deriv (fun z => z ^ 2 +
              c)^[l] z‖ ∧
          spacing (orb p b) (b i) / spacing (orb p b) (b (i + l)) * ‖deriv (fun z => z ^ 2 +
              c)^[l] z‖ ≤ C) ∧
      ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball (b (i + l)) (ρ * spacing (orb p b) (b (i + l)))) ∧
        (∀ z ∈ ball (b (i + l)) (ρ * spacing (orb p b) (b (i + l))), (fun z => z ^ 2 + c)^[l]
            (G z) = z) ∧
        G (b (i + l)) = b i ∧ InjOn G (ball (b (i + l)) (ρ * spacing (orb p b) (b (i + l)))) ∧
        MapsTo G (ball (b (i + l)) (ρ * spacing (orb p b) (b (i + l)))) (ball (b i)
            (spacing (orb p b) (b i) / 3)) ∧
        ∀ z ∈ ball (b (i + l)) (ρ * spacing (orb p b) (b (i + l))),
          C⁻¹ ≤ spacing (orb p b) (b (i + l)) / spacing (orb p b) (b i) * ‖deriv G z‖ ∧
          spacing (orb p b) (b (i + l)) / spacing (orb p b) (b i) * ‖deriv G z‖ ≤ C := by
  obtain ⟨S, hS0, hS⟩ := transport_cost hU K
  obtain ⟨ρ₀, C, h1, h2, h3, H⟩ := Cusp.lemma_2_5 hU hS0
  refine ⟨ρ₀ / 2, 4096 * C, by positivity, by linarith, fun δ ε c p b hε h i l h0 hl => ?_⟩
  obtain ⟨r', hr, -⟩ := h.mod
  have hC := h.cyc
  have hA := added_c hC h.two hr
  have hch : ∀ e, ∃ q, e ∈ orb p b → CuspChart (orb p b : Set ℂ) e q := fun e => by
    by_cases he : e ∈ orb p b
    · obtain ⟨q, hq⟩ := hU.chart _ hA.fin hA.nontriv e he; exact ⟨q, fun _ => hq⟩
    · exact ⟨id, fun h => absurd h he⟩
  choose pr hpr using hch
  have hs := spos hC h.two
  obtain ⟨h4, Ψ, h5, h6, h7⟩ := H c p b (orb p b) {c} pr hC hr.ne hA (fun i => hpr _ (Cusp.mem_orb
      hC))
    (hS δ ε c p b hε h) i l h0 hl
  have hsub : ∀ j, ball (b j) (ρ₀ / 2 * spacing (orb p b) (b j)) ⊆ ball (b j) (ρ₀ * spacing (orb p
      b) (b j)) := fun j =>
    ball_subset_ball (by have := hs j; nlinarith)
  exact ⟨⟨h4.inj.mono (hsub i), h4.maps'.mono_left (hsub i), (compar_deriv h4 h1 h3 (hs _)
      (hs _)).2⟩, Ψ, h5.diff.mono (hsub _),
    fun z hz => h7 z (hsub _ hz), h6, h5.inj.mono (hsub _), h5.maps'.mono_left (hsub _),
        (compar_deriv h5 h1 h3 (hs _) (hs _)).2⟩

/-! ## 11. The statements in the form used in `MLC.NoTwins` -/

section
variable {c : ℂ} {p : ℕ} [NeZero p] (B : Quad.Cycle c p)

/-- The cycle, indexed by `ℕ`, starting at the index `t`. -/
def seqc (t : ZMod p) (l : ℕ) : ℂ := B.b (t + l)

lemma seqc_cycle (t : ZMod p) : Cusp.Cycle c p (seqc B t) where
  pos := Nat.pos_of_ne_zero (NeZero.ne p)
  step i := by rw [seqc, Nat.cast_add, Nat.cast_one, ← add_assoc, B.step]; rfl
  per i := by simp [seqc]
  inj i hi j hj h := by
    have h1 := add_left_cancel (B.inj h)
    rw [ZMod.natCast_eq_natCast_iff] at h1
    exact Nat.ModEq.eq_of_lt_of_lt h1 hi hj

lemma seqc_val (t i : ZMod p) : seqc B t (i - t).val = B.b i := by
  rw [seqc, ZMod.natCast_val, ZMod.cast_id', id, add_sub_cancel]

lemma orb_seqc (t : ZMod p) : (orb p (seqc B t) : Set ℂ) = range B.b := by
  ext x
  rw [Finset.mem_coe, mem_orb_iff (seqc_cycle B t)]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨_, (seqc_val B t i).symm⟩

lemma spacing_seqc (t : ZMod p) (i : ZMod p) : spacing (orb p (seqc B t)) (B.b i) = B.sp i := by
  rw [spacing, orb_seqc, Quad.Cycle.sp]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨j, rfl⟩, hj⟩; exact ⟨j, fun h => hj (by rw [show j = i from h]; rfl), rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, rfl⟩, fun h => hj (B.inj h)⟩

lemma mult_seqc (t : ZMod p) : Cusp.mult p (seqc B t) = B.mult := by
  rw [Cusp.mult, Quad.Cycle.mult]
  symm
  refine Finset.prod_bij' (i := fun i _ => (i - t).val) (j := fun l _ => t + l) ?_ ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_range.2 (ZMod.val_lt _)
  · intro l _; exact Finset.mem_univ _
  · intro i _; rw [ZMod.natCast_val, ZMod.cast_id', id, add_sub_cancel]
  · intro l hl; rw [add_sub_cancel_left, ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.1 hl)]
  · intro i _; rw [seqc_val]

lemma moduli_seqc (hp : 2 ≤ p) {t : ZMod p} (ht : ‖B.b t‖ = B.rad) (h0 : 0 < B.rad)
    : Moduli p (seqc B t) B.rad' := by
  have h00 : seqc B t 0 = B.b t := by simp [seqc]
  set S := (fun u : ZMod p × ZMod p => max ‖B.b u.1‖ ‖B.b u.2‖) '' {u | u.1 ≠ u.2} with hS
  have hfin : S.Finite := (Set.toFinite _).image _
  have hne : S.Nonempty := by
    have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.2 (by omega)
    obtain ⟨j, hj⟩ := exists_ne t
    exact ⟨_, (t, j), hj.symm, rfl⟩
  have hlow : ∀ i, B.rad ≤ ‖B.b i‖ := B.rad_le
  have hsec : ∀ j, j ≠ t → B.rad' ≤ ‖B.b j‖ := fun j hj => by
    refine (csInf_le hfin.bddBelow ⟨(t, j), hj.symm, rfl⟩).trans ?_
    simp only [ht]; exact max_le (hlow j) le_rfl
  refine ⟨?_, fun i => ?_, ?_, fun j hj0 hj => hsec _ fun h => ?_⟩
  · rw [h00, ← norm_pos_iff, ht]; exact h0
  · rw [h00, ht]; exact hlow _
  · obtain ⟨u, hu, hu'⟩ := hne.csInf_mem hfin
    have key : ∀ j, j ≠ t → ‖B.b j‖ ≤ B.rad' → ∃ l, 0 < l ∧ l < p ∧ ‖seqc B t l‖ = B.rad' :=
        fun j hj hle =>
      ⟨(j - t).val, Nat.pos_of_ne_zero fun h => hj (sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h)),
          ZMod.val_lt _, by
        rw [seqc_val]; exact le_antisymm hle (hsec j hj)⟩
    have hu'' : max ‖B.b u.1‖ ‖B.b u.2‖ = B.rad' := hu'
    by_cases h1 : u.1 = t
    · exact key u.2 (fun h2 => hu (h1.trans h2.symm)) (hu'' ▸ le_max_right _ _)
    · exact key u.1 h1 (hu'' ▸ le_max_left _ _)
  · have h1 : (j : ZMod p) = 0 := by simpa using h
    rw [ZMod.natCast_eq_zero_iff] at h1
    exact absurd (Nat.le_of_dvd hj0 h1) (not_le.2 hj)

/-- `(H_ε)` in both notations. -/
lemma hyp_seqc {δ K ε : ℝ} (hε : ε ≤ 1 / 2) (h : B.H ε δ K) : ∃ t, ‖seqc B t 0‖ =
    B.rad ∧ Hyp δ K ε c p (seqc B t) := by
  obtain ⟨t, ht⟩ := B.exists_rad
  have h0 := B.rad_pos (B.mult_ne_zero_of_near (by linarith) h.near)
  have h00 : ‖seqc B t 0‖ = B.rad := by simp [seqc, ht]
  refine ⟨t, h00, seqc_cycle B t, h.two_le, ⟨_, moduli_seqc B h.two_le ht h0, ?_⟩, ?_, ?_⟩
  · rw [h00, ← div_le_iff₀ h0]; exact h.ratio_le
  · rw [mult_seqc]; exact h.near
  · rw [mult_seqc]; exact h.away

lemma sig_seqc (t : ZMod p) (j : ℕ) : sig c p (seqc B t) j = B.sig j := by
  rw [sig, orb_seqc]; rfl

end

/-- Corollary 4.2 in the form that is a hypothesis in `MLC.NoTwins`. -/
theorem cor42 (hU : Uniformization) (hS : Near.Schottky) : Quad.Cor42 := by
  intro δ K hδ _
  obtain ⟨ε, hε, α, hα, H⟩ := cor_4_2 hU hS hδ K
  refine ⟨min ε (1 / 2), α, lt_min hε (by norm_num), min_le_right _ _, hα, fun c p _ B hB q _ W hq
      hne i => ?_⟩
  obtain ⟨t, h0, h⟩ := hyp_seqc B (min_le_right _ _) hB
  have h1 := H c p _ (h.mono (min_le_left _ _)) q (seqc W 0) (seqc_cycle W 0) hq (fun h2 => hne (by
    rw [← orb_seqc W 0, ← orb_seqc B t, h2])) (i - 0).val
  rwa [h0, seqc_val] at h1

/-- Proposition 4.4 in the form that is a hypothesis in `MLC.NoTwins`. -/
theorem prop44 (hU : Uniformization) (hS : Near.Schottky) : Quad.Prop44 := by
  intro δ K hδ _
  obtain ⟨ε, hε, h, hh, C, hC, H⟩ := prop_4_4 hU hS hδ K
  refine ⟨min ε (1 / 2), h, C, lt_min hε (by norm_num), min_le_right _ _, hh, hC,
      fun c p _ B hB j hj1 hj => ?_⟩
  obtain ⟨t, h0, hy⟩ := hyp_seqc B (min_le_right _ _) hB
  obtain ⟨h1, h2, ⟨i, h3⟩, h4⟩ := H c p _ (hy.mono (min_le_left _ _)) j hj1 hj
  simp only [sig_seqc, h0] at h1 h3 h4
  refine ⟨h1, fun i => ?_, ⟨t + i, ?_⟩, h4⟩
  · have h5 := h2 (i - t).val
    rwa [seqc_val, spacing_seqc] at h5
  · rw [← spacing_seqc B t]; exact h3

/-- Proposition 5.1 in the form that is a hypothesis in `MLC.NoTwins`. -/
theorem prop51 (hU : Uniformization) : Quad.Prop51 := by
  intro K _
  obtain ⟨ρ, C, hρ, hC, H⟩ := prop_5_1 hU K
  refine ⟨ρ, C, hρ, hC, fun δ ε _ _ hε c p _ B hB i l hl hlp => ?_⟩
  obtain ⟨t, -, hy⟩ := hyp_seqc B hε hB
  have h1 := H δ ε c p _ hε hy (i - t).val l hl hlp
  have h2 : seqc B t ((i - t).val + l) = B.b (i + l) := by
    rw [seqc, Nat.cast_add, ZMod.natCast_val, ZMod.cast_id', id, ← add_assoc, add_sub_cancel]
  rw [h2, seqc_val, spacing_seqc, spacing_seqc] at h1
  exact h1

end MLC.Crit

end

section

namespace MLC.Crit

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real Polynomial ENNReal
open MLC.Cusp (Uniformization Moduli orb spacing)

/-! ## 12. Proposition 5.2: `L → ∞` -/

/-- The conclusions of Proposition 2.6(a), (b) for one cycle, with `1/2 ≤ |μ| ≤ 2`. -/
structure Big (T : ℝ) (c : ℂ) (p : ℕ) (b : ℕ → ℂ) : Prop where
  cyc : Cusp.Cycle c p b
  two : 2 ≤ p
  r_pos : 0 < ‖b 0‖
  mu_le : ‖Cusp.mult p b‖ ≤ 2
  le_mu : 1 / 2 ≤ ‖Cusp.mult p b‖
  T_pos : 0 < T
  inj : InjOn (fun z => z ^ 2 + c)^[p - 1] (ball (b 1) (T * ‖b 0‖ ^ 2))
  near : ∀ l, l + 2 ≤ p → ∀ x ∈ ball (b 1) (T * ‖b 0‖ ^ 2),
    ‖(fun z => z ^ 2 + c)^[l] x - b (l + 1)‖ < spacing (orb p b) (b (l + 1)) / 3 ∧
    T * ‖b 0‖ ≤ ‖(fun z => z ^ 2 + c)^[l] x‖

/-- The units `l_i`, `1 ≤ i ≤ p`, with `l_p = l_0 = r`. -/
noncomputable def ell (c : ℂ) (p : ℕ) (b : ℕ → ℂ) (i : ℕ) : ℝ :=
  if i = p then ‖b 0‖ else ‖b 0‖ ^ 2 * ‖deriv (fun z => z ^ 2 + c)^[i - 1] (b 1)‖

/-- `g_i(v) = P^{i-1}(b_1 + r² v)`. -/
noncomputable def gg' (c : ℂ) (b : ℕ → ℂ) (i : ℕ) (v : ℂ) : ℂ :=
  (fun z => z ^ 2 + c)^[i - 1] (b 1 + (‖b 0‖ : ℂ) ^ 2 * v)

/-- `g_i'(0)`. -/
noncomputable def Dg (c : ℂ) (b : ℕ → ℂ) (i : ℕ) : ℂ :=
  (‖b 0‖ : ℂ) ^ 2 * deriv (fun z => z ^ 2 + c)^[i - 1] (b 1)

/-- The local inverse of a univalent function, by Koebe's quarter theorem. -/
lemma exists_inv {g : ℂ → ℂ} {a : ℂ} {R : ℝ} (hR : 0 < R) (hg : DifferentiableOn ℂ g (ball a R))
    (hi : InjOn g (ball a R)) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (ball (g a) (R * ‖deriv g a‖ / 4)) ∧ InjOn h (ball (g a)
        (R * ‖deriv g a‖ / 4)) ∧
      MapsTo h (ball (g a) (R * ‖deriv g a‖ / 4)) (ball a R) ∧ (∀ z ∈ ball (g a) (R * ‖deriv g a‖
          / 4), g (h z) = z) ∧
      h (g a) = a := by
  have hq := Cusp.quarter' hR hg hi
  have ha : a ∈ ball a R := mem_ball_self hR
  have hd := Koebe.deriv_ne_zero_of_injOn isOpen_ball hg hi ha
  have hga : g a ∈ ball (g a) (R * ‖deriv g a‖ / 4) :=
    mem_ball_self (by have := norm_pos_iff.2 hd; positivity)
  set h := Function.invFunOn g (ball a R)
  have h1 : ∀ z ∈ ball (g a) (R * ‖deriv g a‖ / 4), h z ∈ ball a R ∧ g (h z) = z := fun z hz =>
    ⟨Function.invFunOn_mem (hq hz), Function.invFunOn_eq (hq hz)⟩
  refine ⟨h, fun z hz => ?_, fun x hx y hy hxy => ?_, fun z hz => (h1 z hz).1, fun z hz => (h1 z
      hz).2,
    hi (h1 _ hga).1 ha (h1 _ hga).2⟩
  · obtain ⟨h2, h3⟩ := h1 z hz
    have hs := (hg.analyticAt (isOpen_ball.mem_nhds h2)).hasStrictDerivAt
    have hd' := Koebe.deriv_ne_zero_of_injOn isOpen_ball hg hi h2
    have h4 := hs.to_localInverse hd'
    have h5 := (hs.hasStrictFDerivAt_equiv hd').eventually_right_inverse
    rw [h3] at h4 h5
    have h6 : hs.localInverse g _ (h z) hd' z = h z := by
      have := (hs.hasStrictFDerivAt_equiv hd').eventually_left_inverse.self_of_nhds
      rwa [h3] at this
    have h7 : ∀ᶠ y in 𝓝 z, hs.localInverse g _ (h z) hd' y ∈ ball a R :=
      h4.hasDerivAt.continuousAt.eventually_mem (by rw [h6]; exact isOpen_ball.mem_nhds h2)
    refine (h4.hasDerivAt.congr_of_eventuallyEq ?_).differentiableAt.differentiableWithinAt
    filter_upwards [h5, h7, isOpen_ball.mem_nhds hz] with y h8 h9 h10
    exact hi (h1 y h10).1 h9 ((h1 y h10).2.trans h8.symm)
  · rw [← (h1 x hx).2, ← (h1 y hy).2, hxy]

/-- A branch of `P^{-k}` on `D(a₁, r₁)` with value `a₂` at `a₁` and values in `D(a₂, r₂)`. -/
def Brs (c : ℂ) (a₁ : ℂ) (r₁ : ℝ) (a₂ : ℂ) (r₂ : ℝ) (k : ℕ) : Prop :=
  ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball a₁ r₁) ∧ (∀ z ∈ ball a₁ r₁, (fun z => z ^ 2 + c)^[k]
      (G z) = z) ∧ G a₁ = a₂ ∧
    InjOn G (ball a₁ r₁) ∧ MapsTo G (ball a₁ r₁) (ball a₂ r₂)

lemma Brs.comp {c a₁ a₂ a₃ : ℂ} {r₁ r₂ r₃ : ℝ} {k m : ℕ} (h : Brs c a₁ r₁ a₂ r₂ k)
    (h' : Brs c a₂ r₂ a₃ r₃ m) :
    Brs c a₁ r₁ a₃ r₃ (k + m) := by
  obtain ⟨G, g1, g2, g3, g4, g5⟩ := h
  obtain ⟨F, f1, f2, f3, f4, f5⟩ := h'
  refine ⟨F ∘ G, f1.comp g1 g5, fun z hz => ?_, by rw [Function.comp_apply, g3, f3],
      f4.comp g4 g5, f5.comp g5⟩
  rw [Function.iterate_add_apply, Function.comp_apply, f2 _ (g5 hz), g2 z hz]

lemma Brs.mono {c a₁ a₂ : ℂ} {r₁ r₂ r₁' r₂' : ℝ} {k : ℕ} (h : Brs c a₁ r₁ a₂ r₂ k) (h1 : r₁' ≤ r₁)
    (h2 : r₂ ≤ r₂') :
    Brs c a₁ r₁' a₂ r₂' k := by
  obtain ⟨G, g1, g2, g3, g4, g5⟩ := h
  have hs := ball_subset_ball (x := a₁) h1
  exact ⟨G, g1.mono hs, fun z hz => g2 z (hs hz), g3, g4.mono hs, (g5.mono_left hs).mono_right
      (ball_subset_ball h2)⟩

namespace Big
variable {T : ℝ} {c : ℂ} {p : ℕ} {b : ℕ → ℂ}

section
variable (H : Big T c p b)
include H

lemma maps {v : ℂ} (hv : v ∈ ball (0 : ℂ) T) : b 1 + (‖b 0‖ : ℂ) ^ 2 * v ∈ ball (b 1)
    (T * ‖b 0‖ ^ 2) := by
  have hr := H.r_pos
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_pow, Complex.norm_real,
      norm_norm, mul_comm]
  have := mem_ball_zero_iff.1 hv
  gcongr

omit H in
lemma gd (i : ℕ) : Differentiable ℂ (gg' c b i) := fun v =>
  ((iter_deriv c (i - 1) _).differentiableAt).comp v (by fun_prop)

lemma gi {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ p) : InjOn (gg' c b i) (ball 0 T) := by
  have hr := H.r_pos
  intro x hx y hy hxy
  have h1 := congrArg (fun z => z ^ 2 + c)^[p - i] hxy
  rw [gg', gg', ← Function.iterate_add_apply, ← Function.iterate_add_apply, show p - i + (i - 1) =
      p - 1 by omega] at h1
  have h2 := add_left_cancel (H.inj (H.maps hx) (H.maps hy) h1)
  exact mul_left_cancel₀ (by simpa using hr.ne') h2

lemma g0 {i : ℕ} (hi1 : 1 ≤ i) : gg' c b i 0 = b i := by
  rw [gg', mul_zero, add_zero, iter H.cyc]; congr 1; omega

omit H in
lemma gder (i : ℕ) : deriv (gg' c b i) 0 = Dg c b i := by
  have h1 : HasDerivAt (fun z => z ^ 2 + c)^[i - 1] (deriv (fun z => z ^ 2 + c)^[i - 1] (b 1))
      (b 1 + (‖b 0‖ : ℂ) ^ 2 * 0) := by
    rw [mul_zero, add_zero]; exact (iter_deriv c (i - 1) (b 1)).differentiableAt.hasDerivAt
  have h2 := h1.comp (0 : ℂ) (((hasDerivAt_id' (0 : ℂ)).const_mul ((‖b 0‖ : ℂ) ^ 2)).const_add (b
      1))
  rw [mul_one, mul_comm] at h2; exact h2.deriv

/-- `(P^{p-1})'(b_1) = μ / (2 b_0)`. -/
lemma Dg_p : 2 * b 0 * Dg c b p = Cusp.mult p b * (‖b 0‖ : ℂ) ^ 2 := by
  have h1 : deriv (fun z => z ^ 2 + c)^[p - 1] (b 1) = ∏ m ∈ Finset.range (p - 1), 2 * b (m + 1)
      := by
    rw [(iter_deriv c (p - 1) (b 1)).deriv]
    exact Finset.prod_congr rfl fun m _ => by rw [iter H.cyc, add_comm]
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := H.two; omega⟩
  rw [Dg, h1, Cusp.mult, Finset.prod_range_succ', Nat.add_sub_cancel]; ring

lemma norm_Dg_p : ‖Dg c b p‖ = ‖Cusp.mult p b‖ / 2 * ‖b 0‖ := by
  have hr := H.r_pos
  have h1 := congrArg norm H.Dg_p
  rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, norm_norm, Complex.norm_ofNat]
      at h1
  field_simp at h1 ⊢; linarith

omit H in
lemma ell_lt {i : ℕ} (hi : i ≠ p) : ell c p b i = ‖Dg c b i‖ := by
  rw [ell, ite_eq_right hi, Dg, norm_mul, norm_pow, Complex.norm_real, norm_norm]

omit H in
lemma ell_p : ell c p b p = ‖b 0‖ := by rw [ell, ite_eq_left rfl]

lemma Dg_ne {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ p) : Dg c b i ≠ 0 := by
  rw [← gder]
  exact Koebe.deriv_ne_zero_of_injOn isOpen_ball (gd (c := c) (b := b) i).differentiableOn
    (H.gi hi1 hi) (mem_ball_self H.T_pos)

lemma Dg_bound {i : ℕ} (hi : i ≤ p) : ell c p b i / 4 ≤ ‖Dg c b i‖ ∧ ‖Dg c b i‖ ≤ ell c p b i := by
  have hr := H.r_pos
  rcases hi.eq_or_lt with rfl | h
  · rw [ell_p, H.norm_Dg_p]
    have := H.mu_le; have := H.le_mu
    constructor <;> nlinarith
  · rw [ell_lt h.ne]; constructor <;> linarith [norm_nonneg (Dg c b i)]

lemma ell_pos {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ p) : 0 < ell c p b i :=
  (norm_pos_iff.2 (H.Dg_ne hi1 hi)).trans_le (H.Dg_bound hi).2

/-- The Koebe distortion theorem: `g_i` is nearly affine. -/
lemma taylor {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ p) {v : ℂ} (hv : ‖v‖ < T / 2) :
    ‖gg' c b i v - b i - Dg c b i * v‖ ≤ 10 * ‖Dg c b i‖ * ‖v‖ ^ 2 / T := by
  have h1 := Near.near_affine (F := fun v => gg' c b i v - b i) H.T_pos
    ((gd (c := c) (b := b) i).sub_const _).differentiableOn
    (fun x hx y hy h => H.gi hi1 hi hx hy (sub_left_injective h)) (by simp only [H.g0 hi1,
        sub_self]) hv
  rwa [deriv_sub_const, gder] at h1

lemma quarter {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ p) {R : ℝ} (hR : 0 < R) (hRT : R ≤ T) :
    ball (b i) (R * ‖Dg c b i‖ / 4) ⊆ gg' c b i '' ball 0 R := by
  have h1 := Cusp.quarter' hR (gd (c := c) (b := b) i).differentiableOn
    ((H.gi hi1 hi).mono (ball_subset_ball hRT))
  rwa [gder, H.g0 hi1] at h1

/-- **(a)**. -/
theorem disjoint {S : ℝ} (hS : 1 ≤ S) (hST : 4 * S ≤ T) {i j : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ p)
    (hj1 : 1 ≤ j) (hj : j ≤ p)
    (hij : i ≠ j) : Disjoint (ball (b i) (S * ell c p b i)) (ball (b j) (S * ell c p b j)) := by
  have hC := H.cyc
  have hr := H.r_pos
  have key : ∀ m, 1 ≤ m → m < p → ∀ x ∈ ball (b m) (S * ell c p b m), ‖x - b m‖ < spacing (orb p
      b) (b m) / 3 ∧ T * ‖b 0‖ ≤ ‖x‖ := by
    intro m hm1 hm x hx
    rw [ell_lt hm.ne, show S * ‖Dg c b m‖ = 4 * S * ‖Dg c b m‖ / 4 by ring] at hx
    obtain ⟨v, hv, rfl⟩ := H.quarter hm1 hm.le (by linarith) hST hx
    have h1 := H.near (m - 1) (by omega) _ (H.maps (ball_subset_ball hST hv))
    rwa [Nat.sub_add_cancel hm1] at h1
  have key' : ∀ m, 1 ≤ m → m < p → Disjoint (ball (b m) (S * ell c p b m)) (ball (b p)
      (S * ell c p b p)) := by
    intro m hm1 hm
    rw [Set.disjoint_left]
    intro x hx hx'
    have h1 := (key m hm1 hm x hx).2
    have hbp : b p = b 0 := by have := hC.per 0; rwa [zero_add] at this
    rw [ell_p, hbp, mem_ball, dist_eq_norm] at hx'
    have h2 := norm_sub_norm_le x (b 0)
    nlinarith
  rcases hi.eq_or_lt with rfl | hi'
  · exact (key' j hj1 (lt_of_le_of_ne hj hij.symm)).symm
  rcases hj.eq_or_lt with rfl | hj'
  · exact key' i hi1 hi'
  rw [Set.disjoint_left]
  intro x hx hx'
  have h1 := (key i hi1 hi' x hx).1
  have h2 := (key j hj1 hj' x hx').1
  have hne : b i ≠ b j := fun h => hij (hC.inj hi' hj' h)
  have h3 := Cusp.spacing_le (E := (orb p b : Set ℂ)) (e := b i) (Cusp.mem_orb hC (i := j)) hne.symm
  have h4 := Cusp.spacing_le (E := (orb p b : Set ℂ)) (e := b j) (Cusp.mem_orb hC (i := i)) hne
  have h5 := norm_sub_le_norm_sub_add_norm_sub (b i) x (b j)
  rw [norm_sub_rev (b i) x] at h5
  rw [norm_sub_rev] at h3
  have := norm_pos_iff.2 (sub_ne_zero.2 hne)
  linarith

/-- **(b)**. -/
theorem crit_near (hT : 2 < T) {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ p) :
    |‖zz c i - b i‖ - ‖Dg c b i‖| ≤ 10 / T * ‖Dg c b i‖ := by
  have hr := H.r_pos
  have hr' : (‖b 0‖ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  set w : ℂ := -(b 0) ^ 2 / (‖b 0‖ : ℂ) ^ 2 with hw
  have hw1 : ‖w‖ = 1 := by
    rw [hw, norm_div, norm_neg, norm_pow, norm_pow, Complex.norm_real, norm_norm,
        div_self (by positivity)]
  have h1 : gg' c b i w = zz c i := by
    have h2 : b 1 + (‖b 0‖ : ℂ) ^ 2 * w = c := by
      rw [show b 1 = b 0 ^ 2 + c from H.cyc.step 0, hw]; field_simp; ring
    rw [gg', h2, ← H_zero c hi1, add_zero]
  have h3 := H.taylor hi1 hi (v := w) (by rw [hw1]; linarith)
  rw [h1, hw1, one_pow, mul_one] at h3
  have h4 := abs_norm_sub_norm_le (zz c i - b i) (Dg c b i * w)
  rw [norm_mul, hw1, mul_one] at h4
  exact h4.trans (h3.trans (le_of_eq (by ring)))

/-- The return in terms of the `g_i`: `P^p(g_i(v)) = g_i(V)` with `r² V = 2 b_0 y + y²`, `y =
g_p(v) - b_0`. -/
lemma return_eq {i : ℕ} (_hi1 : 1 ≤ i) (v : ℂ) : (fun z => z ^ 2 + c)^[p] (gg' c b i v) =
    gg' c b i ((2 * b 0 * (gg' c b p v - b 0) + (gg' c b p v - b 0) ^ 2) / (‖b 0‖ : ℂ) ^ 2) := by
  have hr' : (‖b 0‖ : ℂ) ≠ 0 := by exact_mod_cast H.r_pos.ne'
  have h1 : b 1 + (‖b 0‖ : ℂ) ^ 2 * ((2 * b 0 * (gg' c b p v - b 0) + (gg' c b p v - b 0) ^ 2)
      / (‖b 0‖ : ℂ) ^ 2) =
      gg' c b p v ^ 2 + c := by
    rw [show b 1 = b 0 ^ 2 + c from H.cyc.step 0]; field_simp; ring
  rw [gg', gg', h1, gg']
  have hp := H.two
  rw [← Function.iterate_succ_apply' (f := fun z => z ^ 2 + c), ← Function.iterate_add_apply,
      ← Function.iterate_add_apply]
  congr 1; omega

lemma return_zero (w : ℂ) : (fun z => z ^ 2 + c)^[p] (b 0 + w) = gg' c b p ((2 * b 0 * w + w ^ 2)
    / (‖b 0‖ : ℂ) ^ 2) := by
  have hr' : (‖b 0‖ : ℂ) ≠ 0 := by exact_mod_cast H.r_pos.ne'
  have h1 : b 1 + (‖b 0‖ : ℂ) ^ 2 * ((2 * b 0 * w + w ^ 2) / (‖b 0‖ : ℂ) ^ 2) = (b 0 + w)
      ^ 2 + c := by
    rw [show b 1 = b 0 ^ 2 + c from H.cyc.step 0]; field_simp; ring
  have hp := H.two
  rw [gg', h1, ← Function.iterate_succ_apply (f := fun z => z ^ 2 + c)]
  congr 1; omega

lemma branch_down {R : ℝ} (hR : 0 < R) (hRT : 20 * R ≤ T) {i j : ℕ} (hj1 : 1 ≤ j) (hji : j ≤ i)
    (hi : i ≤ p) :
    Brs c (b i) (R / 16 * ell c p b i) (b j) (2 * R * ell c p b j) (i - j) := by
  have hi1 := hj1.trans hji
  have hT := H.T_pos
  have hsub : ball (0 : ℂ) R ⊆ ball 0 T := ball_subset_ball (by linarith)
  obtain ⟨h, h1, h2, h3, h4, h5⟩ := exists_inv hR (gd (c := c) (b := b) i).differentiableOn
    ((H.gi hi1 hi).mono hsub)
  rw [gder, H.g0 hi1] at h1 h2 h3 h4
  rw [H.g0 hi1] at h5
  have h6 : Brs c (b i) (R * ‖Dg c b i‖ / 4) (b j) (2 * R * ell c p b j) (i - j) := by
    refine ⟨fun z => gg' c b j (h z), (gd (c := c) (b := b) j).comp_differentiableOn h1,
      fun z hz => ?_, by simp only [h5, H.g0 hj1],
      fun x hx y hy hxy => h2 hx hy (H.gi hj1 (hji.trans hi) (hsub (h3 hx)) (hsub (h3 hy)) hxy),
          fun z hz => ?_⟩
    · have h7 := h4 z hz
      change (fun z => z ^ 2 + c)^[i - j] (gg' c b j (h z)) = z
      conv_rhs => rw [← h7]
      rw [gg', gg', ← Function.iterate_add_apply]; congr 2; omega
    · have h7 := mem_ball_zero_iff.1 (h3 hz)
      have h8 := H.taylor hj1 (hji.trans hi) (v := h z) (by linarith)
      have h9 := (H.Dg_bound (hji.trans hi)).2
      have h10 := norm_pos_iff.2 (H.Dg_ne hj1 (hji.trans hi))
      rw [mem_ball, dist_eq_norm]
      have h11 : ‖gg' c b j (h z) - b j‖ ≤ ‖gg' c b j (h z) - b j - Dg c b j * h z‖ + ‖Dg c b j *
          h z‖ := by
        have := norm_add_le (gg' c b j (h z) - b j - Dg c b j * h z) (Dg c b j * h z)
        rwa [sub_add_cancel] at this
      have h12 : 10 * ‖Dg c b j‖ * ‖h z‖ ^ 2 / T ≤ ‖Dg c b j‖ * (R / 2) := by
        rw [div_le_iff₀ hT]
        calc _ ≤ 10 * ‖Dg c b j‖ * R ^ 2 := by gcongr
          _ = ‖Dg c b j‖ * (R / 2) * (20 * R) := by ring
          _ ≤ _ := by gcongr
      rw [norm_mul] at h11
      have h13 : ‖Dg c b j‖ * ‖h z‖ ≤ ‖Dg c b j‖ * R := by gcongr
      nlinarith
  refine h6.mono ?_ le_rfl
  have := (H.Dg_bound hi).1
  nlinarith

lemma branch_b0 {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) : Brs c (b 1) (R / 2 * ell c p b 1) (b p)
    (R * ell c p b p) 1 := by
  have hr := H.r_pos
  have hbp : b p = b 0 := by have := H.cyc.per 0; rwa [zero_add] at this
  have hinj : InjOn (fun z => z ^ 2 + c) (ball (b 0) (R * ‖b 0‖)) := by
    intro x hx y hy hxy
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (add_right_cancel hxy) with h | h
    · exact h
    · exfalso
      rw [mem_ball, dist_eq_norm] at hx hy
      have h1 := norm_sub_le (x - b 0) (-(y - b 0))
      rw [show x - b 0 - -(y - b 0) = -(2 * b 0) by rw [h]; ring, norm_neg, norm_neg, norm_mul,
          Complex.norm_ofNat] at h1
      nlinarith
  obtain ⟨h, h1, h2, h3, h4, h5⟩ := exists_inv (by positivity : 0 < R * ‖b 0‖) (by fun_prop) hinj
  have hd : deriv (fun z => z ^ 2 + c) (b 0) = 2 * b 0 := by
    simp
  have he : R * ‖b 0‖ * ‖deriv (fun z => z ^ 2 + c) (b 0)‖ / 4 = R / 2 * ell c p b 1 := by
    have : deriv (fun z => z ^ 2 + c)^[1 - 1] (b 1) = 1 := by
      simp
    rw [hd, ell, ite_eq_right (by have := H.two; omega), this, norm_mul, Complex.norm_ofNat,
        norm_one]; ring
  have hb1 : (b 0) ^ 2 + c = b 1 := (H.cyc.step 0).symm
  simp only [he, hb1] at h1 h2 h3 h4 h5
  rw [hbp, ell_p]
  exact ⟨h, h1, h4, h5, h2, h3⟩

/-- **(d)**, with `ρ = 1/2048`. -/
theorem branch (hT : 20 ≤ T) {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ p) {k : ℕ} (hk : k ≤ p) :
    ∃ j, 1 ≤ j ∧ j ≤ p ∧ (j + k = i ∨ j + k = i + p) ∧
      Brs c (b i) (1 / 2048 * ell c p b i) (b j) (ell c p b j) k := by
  have hp := H.two
  have hbp : b p = b 0 := by have := H.cyc.per 0; rwa [zero_add] at this
  have h1 : ∀ j, 1 ≤ j → j ≤ i → Brs c (b i) (1 / 2048 * ell c p b i) (b j) (1 / 64 * ell c p b j)
      (i - j) := fun j hj1 hj => by
    have := H.branch_down (R := 1 / 128) (by norm_num) (by linarith) hj1 hj hi
    convert this using 2 <;> norm_num
  rcases lt_trichotomy k i with h | h | h
  · refine ⟨i - k, by omega, by omega, Or.inl (by omega), ?_⟩
    have h2 := h1 (i - k) (by omega) (by omega)
    rw [show i - (i - k) = k by omega] at h2
    exact h2.mono le_rfl (by have := H.ell_pos (i := i - k) (by omega) (by omega); linarith)
  · have h2 := H.branch_b0 (R := 1 / 32) (by norm_num) (by norm_num)
    have h3 := (h1 1 le_rfl hi1).comp (h2.mono (r₁' := 1 / 64 * ell c p b 1) (by norm_num) le_rfl)
    refine ⟨p, by omega, le_rfl, Or.inr (by omega), ?_⟩
    rw [show i - 1 + 1 = k by omega] at h3
    exact h3.mono le_rfl (by have := H.ell_pos (i := p) (by omega) le_rfl; linarith)
  · have h2 := H.branch_b0 (R := 1 / 32) (by norm_num) (by norm_num)
    have h3 := (h1 1 le_rfl hi1).comp (h2.mono (r₁' := 1 / 64 * ell c p b 1) (by norm_num) le_rfl)
    have h4 := H.branch_down (R := 1 / 2) (by norm_num) (by linarith) (i := p) (j := i + p - k)
        (by omega) (by omega) le_rfl
    have h5 := h3.comp (h4.mono (r₁' := 1 / 32 * ell c p b p) (by norm_num) le_rfl)
    refine ⟨i + p - k, by omega, by omega, Or.inr (by omega), ?_⟩
    rw [show i - 1 + 1 + (p - (i + p - k)) = k by omega] at h5
    exact h5.mono le_rfl (by linarith)

end
end Big

end MLC.Crit

end

section

namespace MLC.Crit

open Set Filter Topology Metric Complex MeasureTheory
open scoped Real Polynomial ENNReal
open MLC.Cusp (Uniformization Moduli orb spacing)

namespace Big
variable {T : ℝ} {c : ℂ} {p : ℕ} {b : ℕ → ℂ}

/-- The algebra behind (c) for `1 ≤ i < p`. -/
lemma model_algebra {μ β ωp ω v e₁ e₂ e₃ V w ret : ℂ} (h1 : 2 * β * ωp = μ) (hω : ω ≠ 0)
    (hV : V = 2 * β * (ωp * v + e₂) + (ωp * v + e₂) ^ 2) (hw : w = ω * v + e₁) (hret : ret =
        e₃ + ω * V) :
    ret - (μ * w + ωp ^ 2 / ω * w ^ 2) = e₃ + ω * (2 * β * e₂ + 2 * (ωp * v) * e₂ + e₂ ^ 2)
        - μ * e₁ -
      ωp ^ 2 / ω * (2 * (ω * v) * e₁ + e₁ ^ 2) := by
  subst hV hw hret h1
  field_simp
  ring
private lemma quadratic_error_bound {x u : ℂ} {R e : ℝ}
    (hx : ‖x‖ ≤ R) (hu : ‖u‖ ≤ e) (he : e ≤ 1) :
    ‖2 * x * u + u ^ 2‖ ≤ (2 * R + 1) * e := by
  refine norm_add_le _ _ |>.trans ?_
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat]
  have hR : 0 ≤ R := (norm_nonneg x).trans hx
  have hm : 2 * ‖x‖ * ‖u‖ ≤ 2 * R * e := by gcongr
  have he₀ : 0 ≤ e := (norm_nonneg u).trans hu
  have hs := (pow_le_pow_left₀ (norm_nonneg u) hu 2).trans
    (by nlinarith only [mul_nonneg he₀ (sub_nonneg.mpr he)] : e ^ 2 ≤ e)
  linarith only [hm, hs]

private lemma quadratic_error_with_linear_term {β x u : ℂ} {R e : ℝ}
    (hβ : ‖β‖ = 1) (hx : ‖x‖ ≤ R) (hu : ‖u‖ ≤ e) (he : e ≤ 1) :
    ‖2 * β * u + 2 * x * u + u ^ 2‖ ≤ (3 + 2 * R) * e := by
  rw [add_assoc]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_ofNat, hβ, mul_one]
  have h := quadratic_error_bound hx hu he
  linarith only [hu, h]

/-- **(c)**, quantitative: on `|w| ≤ S` the return at every point of the cycle, in the units
`l_i`, is `O(1/T)`-close to
`μ w + κ w²` with `|κ| = |μ|/2` or `|μ|²/4`. -/
theorem return_model {S : ℝ} (hS : 0 < S) : ∃ A T₀ : ℝ, 0 < A ∧ 1 ≤ T₀ ∧ ∀ (T : ℝ) (c : ℂ) (p : ℕ)
    (b : ℕ → ℂ), T₀ ≤ T →
    Big T c p b → ∀ i, 1 ≤ i → i ≤ p → ∃ κ : ℂ, (‖κ‖ = ‖Cusp.mult p b‖ / 2 ∨ ‖κ‖ =
        ‖Cusp.mult p b‖ ^ 2 / 4) ∧
      ∀ w : ℂ, ‖w‖ ≤ S → ‖((fun z => z ^ 2 + c)^[p] (b i + ell c p b i * w) - b i) / ell c p b i -
        (Cusp.mult p b * w + κ * w ^ 2)‖ ≤ A / T := by
  set R := 4 * (S + 1) with hR
  have hR0 : 0 < R := by positivity
  set R₂ := R ^ 2 + 4 * R + 3 with hR₂
  have hR₂0 : 0 < R₂ := by positivity
  refine ⟨10 * R₂ ^ 2 + 10 * R ^ 2 * (6 + 4 * R), 1 + 2 * R + 3 * R₂ + 10 * R ^ 2, by positivity,
      by nlinarith [sq_nonneg R],
    fun T c p b hT H i hi1 hi => ?_⟩
  have hr := H.r_pos
  have hr' : (‖b 0‖ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hT0 := H.T_pos
  have hsq : 0 ≤ R ^ 2 := sq_nonneg R
  have hβ : ‖b 0 / (‖b 0‖ : ℂ)‖ = 1 := by rw [norm_div, Complex.norm_real, norm_norm,
      div_self hr.ne']
  have hωp : ‖Dg c b p / (‖b 0‖ : ℂ)‖ = ‖Cusp.mult p b‖ / 2 := by
    rw [norm_div, Complex.norm_real, norm_norm, H.norm_Dg_p]; field_simp
  have hμ := H.mu_le
  have h2 : 2 * (b 0 / (‖b 0‖ : ℂ)) * (Dg c b p / (‖b 0‖ : ℂ)) = Cusp.mult p b := by
    have := H.Dg_p; field_simp; linear_combination this
  have hbp : b p = b 0 := by have := H.cyc.per 0; rwa [zero_add] at this
  have hp1 : 1 ≤ p := by have := H.two; omega
  set β := b 0 / (‖b 0‖ : ℂ) with hβd
  set ωp := Dg c b p / (‖b 0‖ : ℂ) with hωpd
  set μ := Cusp.mult p b
  have hb0 : b 0 = ‖b 0‖ * β := by rw [hβd]; field_simp
  have hDp : Dg c b p = ‖b 0‖ * ωp := by rw [hωpd]; field_simp
  have hDpn : ‖Dg c b p‖ ≤ ‖b 0‖ := by rw [H.norm_Dg_p]; nlinarith
  rcases hi.eq_or_lt with rfl | hip
  · -- the point `b_0`
    refine ⟨ωp, Or.inl hωp, fun w hw => ?_⟩
    rw [ell_p, hbp, H.return_zero]
    have hV : (2 * b 0 * ((‖b 0‖ : ℂ) * w) + ((‖b 0‖ : ℂ) * w) ^ 2) / (‖b 0‖ : ℂ) ^ 2 =
        2 * β * w + w ^ 2 := by
      rw [hβd]; field_simp
    rw [hV]
    have hVn : ‖2 * β * w + w ^ 2‖ ≤ R₂ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_pow, hβ, Complex.norm_ofNat]
      nlinarith [norm_nonneg w]
    have h3 := H.taylor hi1 le_rfl (v := 2 * β * w + w ^ 2) (by linarith)
    rw [hbp] at h3
    have h4 : (gg' c b i (2 * β * w + w ^ 2) - b 0) / (‖b 0‖ : ℂ) - (μ * w + ωp * w ^ 2) =
        (gg' c b i (2 * β * w + w ^ 2) - b 0 - Dg c b i * (2 * β * w + w ^ 2)) / (‖b 0‖ : ℂ) := by
      rw [hDp, ← h2]; field_simp
    rw [h4, norm_div, Complex.norm_real, norm_norm, div_le_iff₀ hr]
    calc _ ≤ 10 * ‖Dg c b i‖ * ‖2 * β * w + w ^ 2‖ ^ 2 / T := h3
      _ ≤ 10 * ‖b 0‖ * R₂ ^ 2 / T := by gcongr
      _ = 10 * R₂ ^ 2 / T * ‖b 0‖ := by ring
      _ ≤ _ := by gcongr; linarith [show 0 ≤ 10 * R ^ 2 * (6 + 4 * R) by positivity]
  · -- the other points
    have hl := H.ell_pos hi1 hi
    have hle := ell_lt (c := c) (b := b) hip.ne
    set l := ell c p b i with hld
    have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
    set ω := Dg c b i / (l : ℂ) with hω
    have hωn : ‖ω‖ = 1 := by rw [hω, norm_div, Complex.norm_real, Real.norm_of_nonneg hl.le, hle,
        div_self (hle ▸ hl.ne')]
    have hω0 : ω ≠ 0 := norm_pos_iff.1 (by rw [hωn]; exact one_pos)
    have hD : Dg c b i = l * ω := by rw [hω]; field_simp
    have hκ : ‖ωp ^ 2 / ω‖ = ‖μ‖ ^ 2 / 4 := by rw [norm_div, hωn, norm_pow, hωp]; ring
    refine ⟨ωp ^ 2 / ω, Or.inr hκ, fun w hw => ?_⟩
    obtain ⟨v, hv, hgv⟩ := H.quarter hi1 hi hR0 (by linarith) (show b i + l * w ∈ ball (b i)
        (R * ‖Dg c b i‖ / 4) by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hl.le, ← hle, hR]
      nlinarith)
    have hv' := mem_ball_zero_iff.1 hv
    have hv2 : ‖v‖ ^ 2 ≤ R ^ 2 := by gcongr
    set e : ℝ := 10 * R ^ 2 / T with he
    have he0 : 0 ≤ e := by positivity
    have he1 : e ≤ 1 := by rw [he, div_le_one hT0]; linarith
    -- the first error
    have t1 := H.taylor hi1 hi (v := v) (by linarith)
    rw [hgv] at t1
    set e₁ := w - ω * v with he₁
    have n1 : ‖e₁‖ ≤ e := by
      have h3 : b i + l * w - b i - Dg c b i * v = l * e₁ := by rw [hD, he₁]; ring
      rw [h3, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le, ← hle] at t1
      refine le_of_mul_le_mul_left (t1.trans ?_) hl
      calc _ ≤ 10 * l * R ^ 2 / T := by gcongr
        _ = _ := by rw [he]; ring
    -- the second error
    have t2 := H.taylor hp1 le_rfl (v := v) (by linarith)
    rw [hbp] at t2
    set e₂ := (gg' c b p v - b 0 - Dg c b p * v) / (‖b 0‖ : ℂ) with he₂
    have n2 : ‖e₂‖ ≤ e := by
      rw [he₂, norm_div, Complex.norm_real, norm_norm, div_le_iff₀ hr]
      refine t2.trans ?_
      calc _ ≤ 10 * ‖b 0‖ * R ^ 2 / T := by gcongr
        _ = _ := by rw [he]; ring
    have hy : gg' c b p v - b 0 = ‖b 0‖ * (ωp * v + e₂) := by rw [he₂, hDp]; field_simp; ring
    -- the return
    rw [← hgv, H.return_eq hi1]
    set V := (2 * b 0 * (gg' c b p v - b 0) + (gg' c b p v - b 0) ^ 2) / (‖b 0‖ : ℂ) ^ 2 with hVd
    have hV : V = 2 * β * (ωp * v + e₂) + (ωp * v + e₂) ^ 2 := by
      rw [hVd, hy, hβd]; field_simp
    have hωp1 : ‖ωp‖ ≤ 1 := by rw [hωp]; linarith
    have n3 : ‖ωp * v + e₂‖ ≤ R + 1 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      have : ‖ωp‖ * ‖v‖ ≤ 1 * R := by gcongr
      linarith
    have hVn : ‖V‖ ≤ R₂ := by
      rw [hV]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_pow, hβ, Complex.norm_ofNat]
      have : ‖ωp * v + e₂‖ ^ 2 ≤ (R + 1) ^ 2 := by gcongr
      nlinarith
    have t3 := H.taylor hi1 hi (v := V) (by linarith)
    set e₃ := (gg' c b i V - b i - Dg c b i * V) / (l : ℂ) with he₃
    have n4 : ‖e₃‖ ≤ 10 * R₂ ^ 2 / T := by
      rw [he₃, norm_div, Complex.norm_real, Real.norm_of_nonneg hl.le, div_le_iff₀ hl]
      refine t3.trans ?_
      rw [← hle]
      calc _ ≤ 10 * l * R₂ ^ 2 / T := by gcongr
        _ = _ := by ring
    have hret : (gg' c b i V - b i) / (l : ℂ) = e₃ + ω * V := by rw [he₃, hD]; field_simp; ring
    rw [model_algebra h2 hω0 hV (show w = ω * v + e₁ by rw [he₁]; ring) hret]
    have hκ1 : ‖ωp ^ 2 / ω‖ ≤ 1 := by rw [hκ]; nlinarith [norm_nonneg μ]
    have hωv : ‖ω * v‖ ≤ R := by rw [norm_mul, hωn, one_mul]; exact hv'.le
    have hωpv : ‖ωp * v‖ ≤ R := by
      rw [norm_mul]
      calc _ ≤ 1 * R := by gcongr
        _ = R := one_mul _
    have hβ' : ‖β‖ = 1 := hβ
    have m1 := quadratic_error_with_linear_term hβ' hωpv n2 he1
    have m2 : ‖μ * e₁‖ ≤ 2 * e := by rw [norm_mul]; gcongr
    have m3 := quadratic_error_bound hωv n1 he1
    have m4 : ‖ωp ^ 2 / ω * (2 * (ω * v) * e₁ + e₁ ^ 2)‖ ≤ (2 * R + 1) * e := by
      rw [norm_mul]
      calc _ ≤ 1 * ((2 * R + 1) * e) := by gcongr
        _ = _ := one_mul _
    have m5 : ‖ω * (2 * β * e₂ + 2 * (ωp * v) * e₂ + e₂ ^ 2)‖ ≤ (3 + 2 * R) * e :=
        by rw [norm_mul, hωn, one_mul]; exact m1
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_add_le
        _ _) le_rfl)) le_rfl).trans ?_)
    calc _ ≤ 10 * R₂ ^ 2 / T + (3 + 2 * R) * e + 2 * e + (2 * R + 1) * e := by linarith
      _ = _ := by rw [he]; ring

end Big

/-! ### The statement -/

section
variable {c : ℂ} {p : ℕ} [NeZero p] (B : Quad.Cycle c p)

/-- The representative of `i : ZMod p` in `1, …, p`. -/
def idx (i : ZMod p) : ℕ := if i = 0 then p else i.val

lemma idx_spec (i : ZMod p) : 1 ≤ idx i ∧ idx i ≤ p ∧ ((idx i : ℕ) : ZMod p) = i := by
  unfold idx
  split_ifs with h
  · exact ⟨Nat.one_le_iff_ne_zero.2 (NeZero.ne p), le_rfl, by simp [h]⟩
  · refine ⟨Nat.pos_of_ne_zero fun h' => h ((ZMod.val_eq_zero i).1 h'), (ZMod.val_lt i).le, ?_⟩
    rw [ZMod.natCast_val, ZMod.cast_id', id]

lemma seqc_idx (i : ZMod p) : seqc B 0 (idx i) = B.b i := by rw [seqc, zero_add, (idx_spec i).2.2]

omit [NeZero p] in
lemma idx_eq {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ p) : idx (j : ZMod p) = j := by
  unfold idx
  split_ifs with h
  · rw [ZMod.natCast_eq_zero_iff] at h
    exact le_antisymm (Nat.le_of_dvd (by omega) h) hj
  · rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
    refine lt_of_le_of_ne hj fun h' => h ?_
    rw [h']; simp

lemma unit_eq (h0 : ‖B.b 0‖ = B.rad) (i : ZMod p) : B.unit i = ell c p (seqc B 0) (idx i) := by
  have h1 : seqc B 0 0 = B.b 0 := by simp [seqc]
  have h2 : seqc B 0 1 = B.b 1 := by simp [seqc]
  rw [Quad.Cycle.unit, ell, h1, h2, h0]
  unfold idx
  by_cases h : i = 0
  · simp [h]
  · simp only [h, ite_false, (ZMod.val_lt i).ne]; rfl

/-- Proposition 2.6(a), (b) for the cycles of `MLC.NoTwins`. -/
lemma big_of (hU : Uniformization) {T : ℝ} (hT : 1 ≤ T) : ∃ L₀ : ℝ, ∀ (c : ℂ) (p : ℕ) [NeZero p]
    (B : Quad.Cycle c p), 2 ≤ p →
    ‖B.b 0‖ = B.rad → ‖B.mult‖ ≤ 2 → 1 / 2 ≤ ‖B.mult‖ → L₀ ≤ B.ratio → Big T c p (seqc B 0) := by
  obtain ⟨L₀, -, H⟩ := Cusp.prop_2_6_quant hU hT
  refine ⟨L₀, fun c p _ B hp h0 h1 h2 h3 => ?_⟩
  have hr : 0 < B.rad := B.rad_pos fun h => by rw [h, norm_zero] at h2; norm_num at h2
  have h00 : ‖seqc B 0 0‖ = B.rad := by simp [seqc, h0]
  obtain ⟨g1, -, g2⟩ := H c p (seqc B 0) B.rad' (seqc_cycle B 0) hp (moduli_seqc B hp h0 hr)
      (by rw [mult_seqc]; exact h1)
    (by rw [h00]; exact h3)
  refine ⟨seqc_cycle B 0, hp, by rw [h00]; exact hr, by rw [mult_seqc]; exact h1,
      by rw [mult_seqc]; exact h2, by linarith, g1, fun l hl x hx => ⟨?_, ?_⟩⟩
  · have := (g2 l hl).1 hx; rwa [mem_ball, dist_eq_norm] at this
  · by_contra hlt
    push Not at hlt
    exact Set.disjoint_left.1 (g2 l hl).2 (mem_image_of_mem _ hx) (mem_ball_zero_iff.2 hlt)

end

private lemma approximate_returns_of_eventually_big {c : ℕ → ℂ} {p : ℕ → ℕ}
    [∀ n, NeZero (p n)] (B : ∀ n, Quad.Cycle (c n) (p n))
    (h0 : ∀ n, ‖(B n).b 0‖ = (B n).rad)
    (hBig : ∀ T ≥ (1 : ℝ), ∀ᶠ n in atTop, Big T (c n) (p n) (seqc (B n) 0)) :
    ∀ S > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ i : ZMod (p n), ∃ κ : ℂ,
      (‖κ‖ = ‖(B n).mult‖ / 2 ∨ ‖κ‖ = ‖(B n).mult‖ ^ 2 / 4) ∧ ∀ w : ℂ, ‖w‖ ≤ S →
        ‖(B n).ret i w - ((B n).mult * w + κ * w ^ 2)‖ ≤ η := fun S hS η hη => by
  obtain ⟨A, T₀, hA, hT₀, H⟩ := Big.return_model hS
  filter_upwards [hBig (max T₀ (A / η)) (le_max_of_le_left hT₀)] with n hn i
  obtain ⟨h1, h2, -⟩ := idx_spec i
  obtain ⟨κ, h3, h4⟩ := H _ _ _ _ (le_max_left _ _) hn (idx i) h1 h2
  rw [mult_seqc] at h3 h4
  rw [seqc_idx, ← unit_eq (B n) (h0 n)] at h4
  refine ⟨κ, h3, fun w hw => (h4 w hw).trans ?_⟩
  rw [div_le_iff₀ (lt_max_of_lt_left (by linarith)), ← div_le_iff₀' hη]
  exact le_max_right _ _

private lemma uniform_ret_bound {c : ℕ → ℂ} {p : ℕ → ℕ} [∀ n, NeZero (p n)]
    (B : ∀ n, Quad.Cycle (c n) (p n)) {ξ : ℂ} (hξ : ‖ξ‖ = 1)
    (hμ : Tendsto (fun n => (B n).mult) atTop (𝓝 ξ))
    (hret : ∀ S > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∀ i : ZMod (p n), ∃ κ : ℂ,
      (‖κ‖ = ‖(B n).mult‖ / 2 ∨ ‖κ‖ = ‖(B n).mult‖ ^ 2 / 4) ∧ ∀ w : ℂ, ‖w‖ ≤ S →
        ‖(B n).ret i w - ((B n).mult * w + κ * w ^ 2)‖ ≤ η) (T : ℝ) :
    ∃ M : ℝ, ∀ᶠ n in atTop, ∀ i, ∀ w ∈ ball (0 : ℂ) T, ‖(B n).ret i w‖ ≤ M := by
  have hμn := hμ.norm
  rw [hξ] at hμn
  set S := max T 1
  have hS : 0 < S := lt_max_of_lt_right one_pos
  refine ⟨1 + (2 * S + S ^ 2), ?_⟩
  filter_upwards [hret S hS 1 one_pos, hμn.eventually_le_const (by norm_num : (1 : ℝ) < 2)]
      with n hn h2 i w hw
  obtain ⟨κ, h3, h4⟩ := hn i
  have hw' : ‖w‖ ≤ S := (mem_ball_zero_iff.1 hw).le.trans (le_max_left _ _)
  have h5 := h4 w hw'
  have hκ : ‖κ‖ ≤ 1 := by rcases h3 with h | h <;> rw [h] <;> nlinarith [norm_nonneg (B n).mult]
  have h6 := norm_add_le ((B n).ret i w - ((B n).mult * w + κ * w ^ 2)) ((B n).mult * w + κ * w
      ^ 2)
  rw [sub_add_cancel] at h6
  have h7 := norm_add_le ((B n).mult * w) (κ * w ^ 2)
  rw [norm_mul, norm_mul, norm_pow] at h7
  have h8 : ‖(B n).mult‖ * ‖w‖ ≤ 2 * S := by gcongr
  have h9 : ‖κ‖ * ‖w‖ ^ 2 ≤ 1 * S ^ 2 := by gcongr
  exact h6.trans (by linarith)

/-- **Proposition 5.2** (`d = 2`), in the form that is a hypothesis in `MLC.NoTwins`. No
extraction is needed: the statement holds for the whole sequence. -/
theorem prop52 (hU : Uniformization) : Quad.Prop52 := by
  intro c p _ B ξ hp h0 hξ hξ1 hμ hL
  have hμn := hμ.norm
  rw [hξ] at hμn
  have hBig : ∀ T ≥ (1 : ℝ), ∀ᶠ n in atTop, Big T (c n) (p n) (seqc (B n) 0) := fun T hT => by
    obtain ⟨L₀, H⟩ := big_of hU hT
    filter_upwards [hμn.eventually_le_const (by norm_num : (1 : ℝ) < 2), hμn.eventually_const_le
        (by norm_num : (1 / 2 : ℝ) < 1),
      hL.eventually_ge_atTop L₀] with n h1 h2 h3 using H _ _ (B n) (hp n) (h0 n) h1 h2 h3
  have hrad : ∀ n, ‖seqc (B n) 0 0‖ = (B n).rad := fun n => by simp [seqc, h0 n]
  have hret := approximate_returns_of_eventually_big B h0 hBig
  refine ⟨id, strictMono_id, fun T hT => ?_, fun ε hε => ?_, ⟨fun T => ?_, fun i ψ hψ g hg => ?_⟩,
      1 / 2048, by norm_num, ?_⟩
  · filter_upwards [hBig (4 * T) (by linarith)] with n hn
    intro i j hij
    change ZMod (p n) at i j
    obtain ⟨h1, h2, h3⟩ := idx_spec i
    obtain ⟨h4, h5, h6⟩ := idx_spec j
    have h7 := hn.disjoint hT le_rfl h1 h2 h4 h5 (fun h => hij (by rw [← h3, ← h6, h]))
    rw [seqc_idx, seqc_idx, ← unit_eq (B n) (h0 n), ← unit_eq (B n) (h0 n)] at h7
    exact h7
  · have hT : (0 : ℝ) < 3 + 20 / ε := by positivity
    have hT1 : 1 ≤ 3 + 20 / ε := by have : 0 < 20 / ε := by positivity
                                    linarith
    filter_upwards [hBig (3 + 20 / ε) hT1, (hμn.sub_const 1).norm.eventually_lt_const (show ‖(1 :
        ℝ) - 1‖ < ε by simpa using hε)]
      with n hn hμ'
    have hT3 : 2 < 3 + 20 / ε := by have : 0 < 20 / ε := by positivity
                                    linarith
    have hTε : 10 / (3 + 20 / ε) < ε / 2 := by
      rw [div_lt_iff₀ hT]
      have : ε / 2 * (3 + 20 / ε) = 3 / 2 * ε + 10 := by field_simp; ring
      linarith
    constructor
    · intro i hi1 hi
      change i < p n at hi
      have h1 := hn.crit_near hT3 hi1 hi.le
      have h2 := hn.ell_pos hi1 hi.le
      have h3 : (B n).unit (i : ZMod (p n)) = ‖Dg (c n) (seqc (B n) 0) i‖ := by
        rw [unit_eq (B n) (h0 n), idx_eq hi1 hi.le, Big.ell_lt hi.ne]
      rw [Big.ell_lt hi.ne] at h2
      have h4 : seqc (B n) 0 i = (B n).b i := by simp [seqc]
      rw [h4] at h1
      change |‖zz (c n) i - (B n).b i‖ / (B n).unit i - 1| < ε
      rw [h3, div_sub_one h2.ne', abs_div, abs_of_pos h2, div_lt_iff₀ h2]
      refine h1.trans_lt ?_
      gcongr; linarith
    · have h1 := hn.crit_near hT3 hn.cyc.pos le_rfl
      have h4 : seqc (B n) 0 (p n) = (B n).b 0 := by simp [seqc]
      have hr := hn.r_pos
      rw [hn.norm_Dg_p, h4, mult_seqc, hrad] at h1
      rw [hrad] at hr
      change |‖zz (c n) (p n) - (B n).b 0‖ / (B n).rad - 1 / 2| < ε
      have h5 := hn.mu_le
      rw [mult_seqc] at h5
      have h6 : |‖zz (c n) (p n) - (B n).b 0‖ / (B n).rad - ‖(B n).mult‖ / 2| ≤ 10 / (3 + 20 / ε)
          := by
        have h7 : ‖zz (c n) (p n) - (B n).b 0‖ / (B n).rad - ‖(B n).mult‖ / 2 =
            (‖zz (c n) (p n) - (B n).b 0‖ - ‖(B n).mult‖ / 2 * (B n).rad) / (B n).rad :=
                by field_simp
        rw [h7, abs_div, abs_of_pos hr, div_le_iff₀ hr]
        refine h1.trans ?_
        have : 10 / (3 + 20 / ε) * (‖(B n).mult‖ / 2 * (B n).rad) ≤ 10 / (3 + 20 / ε)
            * (1 * (B n).rad) := by gcongr; linarith
        linarith
      have h8 : |‖(B n).mult‖ - 1| < ε := hμ'
      have h9 := abs_sub_le (‖zz (c n) (p n) - (B n).b 0‖ / (B n).rad) (‖(B n).mult‖ / 2) (1 / 2)
      have h10 : |‖(B n).mult‖ / 2 - 1 / 2| = |‖(B n).mult‖ - 1| / 2 := by
        rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
  · exact uniform_ret_bound B hξ hμ hret T
  · have hψt := hψ.tendsto_atTop
    -- the coefficient of the limit is determined by its value at the point `S`
    have key : ∀ S > (0 : ℝ), ∃ κ : ℂ, (‖κ‖ = 1 / 2 ∨ ‖κ‖ = 1 / 4) ∧ ∀ w : ℂ, ‖w‖ ≤ S → g w =
        ξ * w + κ * w ^ 2 := by
      intro S hS
      have h2 : Tendsto (fun n => (B (ψ n)).ret (i (ψ n)) S) atTop (𝓝 (g S)) :=
          (tendstoLocallyUniformlyOn_univ.2 hg).tendsto_at (mem_univ _)
      have hμψ := hμ.comp hψt
      have hS' : ((S : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
      set κ : ℂ := (g S - ξ * S) / (S : ℂ) ^ 2 with hκ
      -- any admissible coefficient is close to `κ`
      have h3 : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, ∃ κ' : ℂ, (‖κ'‖ = ‖(B (ψ n)).mult‖ / 2 ∨ ‖κ'‖ =
          ‖(B (ψ n)).mult‖ ^ 2 / 4) ∧
          ‖κ' - κ‖ ≤ η ∧ ∀ w : ℂ, ‖w‖ ≤ S → ‖(B (ψ n)).ret (i (ψ n)) w - ((B (ψ n)).mult * w + κ'
              * w ^ 2)‖ ≤ η := by
        intro η hη
        have hη' : 0 < min η (η * S ^ 2 / 2) := by positivity
        have h4 : Tendsto (fun n => ‖((B (ψ n)).ret (i (ψ n)) S - (B (ψ n)).mult * S)
            - (g S - ξ * S)‖) atTop (𝓝 0) := by
          have := ((h2.sub (hμψ.mul_const (S : ℂ))).sub_const (g S - ξ * S)).norm
          simpa using this
        filter_upwards [hψt.eventually (hret S hS _ hη'), h4.eventually_lt_const (show 0 < η * S ^
            2 / 2 by positivity)] with n h5 h6
        obtain ⟨κ', h7, h8⟩ := h5 (i (ψ n))
        refine ⟨κ', h7, ?_, fun w hw => (h8 w hw).trans (min_le_left _ _)⟩
        have h9 := (h8 S (by rw [Complex.norm_real, Real.norm_of_nonneg hS.le])).trans
            (min_le_right _ _)
        have h10 : (κ' - κ) * (S : ℂ) ^ 2 = ((B (ψ n)).ret (i (ψ n)) S - (B (ψ n)).mult * S - (g S
            - ξ * S)) -
            ((B (ψ n)).ret (i (ψ n)) S - ((B (ψ n)).mult * S + κ' * (S : ℂ) ^ 2)) :=
                by rw [hκ]; field_simp; ring
        have h11 := congrArg norm h10
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hS.le] at h11
        have h12 := h11.le.trans (norm_sub_le _ _)
        refine le_of_mul_le_mul_right (h12.trans ?_) (by positivity : 0 < S ^ 2)
        linarith
      refine ⟨κ, ?_, fun w hw => ?_⟩
      · by_contra hcon
        push Not at hcon
        have d1 := abs_pos.2 (sub_ne_zero.2 hcon.1)
        have d2 := abs_pos.2 (sub_ne_zero.2 hcon.2)
        set d := min |‖κ‖ - 1 / 2| |‖κ‖ - 1 / 4| with hd
        have hd0 : 0 < d := lt_min d1 d2
        have hdl : d ≤ |‖κ‖ - 1 / 2| := min_le_left _ _
        have hdr : d ≤ |‖κ‖ - 1 / 4| := min_le_right _ _
        have hμψn := hμn.comp hψt
        have a1 : Tendsto (fun n => |‖(B (ψ n)).mult‖ / 2 - 1 / 2|) atTop (𝓝 0) := by
          have := ((hμψn.div_const 2).sub_const (1 / 2)).abs; simpa using this
        have a2 : Tendsto (fun n => |‖(B (ψ n)).mult‖ ^ 2 / 4 - 1 / 4|) atTop (𝓝 0) := by
          have := (((hμψn.pow 2).div_const 4).sub_const (1 / 4)).abs; simpa using this
        obtain ⟨n, ⟨κ', h4, h5, -⟩, h6, h7⟩ := ((h3 (d / 4) (by positivity)).and
          ((a1.eventually_lt_const (show 0 < d / 4 by positivity)).and (a2.eventually_lt_const
              (show 0 < d / 4 by positivity)))).exists
        have h8 := (abs_norm_sub_norm_le κ' κ).trans h5
        rcases h4 with h | h
        · rw [h] at h8
          have h9 := abs_sub_le ‖κ‖ (‖(B (ψ n)).mult‖ / 2) (1 / 2)
          rw [abs_sub_comm ‖κ‖ (‖(B (ψ n)).mult‖ / 2)] at h9
          linarith
        · rw [h] at h8
          have h9 := abs_sub_le ‖κ‖ (‖(B (ψ n)).mult‖ ^ 2 / 4) (1 / 4)
          rw [abs_sub_comm ‖κ‖ (‖(B (ψ n)).mult‖ ^ 2 / 4)] at h9
          linarith
      · have h4 : Tendsto (fun n => (B (ψ n)).ret (i (ψ n)) w - ((B (ψ n)).mult * w + κ * w ^ 2))
          atTop
            (𝓝 (g w - (ξ * w + κ * w ^ 2))) := ((tendstoLocallyUniformlyOn_univ.2 hg).tendsto_at
                (mem_univ w)).sub ((hμψ.mul_const w).add_const _)
        have h5 : Tendsto (fun n => (B (ψ n)).ret (i (ψ n)) w - ((B (ψ n)).mult * w + κ * w ^ 2))
            atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
          intro η hη
          obtain ⟨N, hN⟩ := eventually_atTop.1 (h3 (η / (2 * (1 + S ^ 2))) (by positivity))
          refine ⟨N, fun n hn => ?_⟩
          obtain ⟨κ', -, h6, h7⟩ := hN n hn
          rw [Real.dist_eq, sub_zero, abs_norm]
          have h8 := h7 w hw
          have h9 : (B (ψ n)).ret (i (ψ n)) w - ((B (ψ n)).mult * w + κ * w ^ 2) =
              ((B (ψ n)).ret (i (ψ n)) w - ((B (ψ n)).mult * w + κ' * w ^ 2)) + (κ' - κ)
                  * w ^ 2 := by ring
          have h10 : ‖(κ' - κ) * w ^ 2‖ ≤ η / (2 * (1 + S ^ 2)) * S ^ 2 :=
              by rw [norm_mul, norm_pow]; gcongr
          rw [h9]
          refine (norm_add_le _ _).trans_lt ((add_le_add h8 h10).trans_lt ?_)
          have : η / (2 * (1 + S ^ 2)) + η / (2 * (1 + S ^ 2)) * S ^ 2 = η / 2 := by field_simp
          linarith
        exact sub_eq_zero.1 (tendsto_nhds_unique h4 h5)
    obtain ⟨κ, hκ, h1⟩ := key 1 one_pos
    have hκ0 : κ ≠ 0 := norm_pos_iff.1 (by rcases hκ with h | h <;> rw [h] <;> norm_num)
    have h2 : ∀ w, g w = ξ * w + κ * w ^ 2 := fun w => by
      obtain ⟨κ', -, h3⟩ := key (1 + ‖w‖) (by positivity)
      have h4 := h1 1 (by simp)
      have h5 := h3 1 (by simp)
      have h6 : κ' = κ := by rw [h4] at h5; linear_combination -h5
      rw [← h6]; exact h3 w (by linarith)
    refine ⟨Polynomial.C κ * Polynomial.X ^ 2 + Polynomial.C ξ * Polynomial.X, ?_, fun z => ?_,
        ?_, ?_⟩
    · have := Polynomial.natDegree_quadratic (a := κ) (b := ξ) (c := 0) hκ0
      simpa using this
    · rw [h2]; simp; ring
    · rw [h2]; simp
    · rw [show g = fun w => ξ * w + κ * w ^ 2 from funext h2]
      have h3 : HasDerivAt (fun w : ℂ => ξ * w + κ * w ^ 2) (ξ * 1 + κ * (2 * 0)) 0 := by
        have a1 := (hasDerivAt_id' (0 : ℂ)).const_mul ξ
        have a2 : HasDerivAt (fun w : ℂ => w ^ 2) (2 * 0) 0 := by simpa using hasDerivAt_pow 2 (0
            : ℂ)
        exact a1.add (a2.const_mul κ)
      rw [h3.deriv]; simp
  · filter_upwards [hBig 20 (by norm_num)] with n hn
    intro i k hk
    change ZMod (p n) at i
    change k ≤ p n at hk
    obtain ⟨h1, h2, h3⟩ := idx_spec i
    obtain ⟨j, hj1, hj, hjk, G, g1, g2, g3, g4, g5⟩ := hn.branch le_rfl h1 h2 hk
    have h4 : i - (k : ZMod (p n)) = j := by
      rw [← h3]
      rcases hjk with h | h
      · rw [← h]; push_cast; ring
      · have : ((idx i + p n : ℕ) : ZMod (p n)) = idx i := by simp
        rw [← this, ← h]; push_cast; ring
    have h5 : seqc (B n) 0 j = (B n).b (i - k) := by rw [h4]; simp [seqc]
    have h6 : (B n).unit (i - k) = ell (c n) (p n) (seqc (B n) 0) j := by rw [h4, unit_eq (B n)
        (h0 n), idx_eq hj1 hj]
    rw [seqc_idx, ← unit_eq (B n) (h0 n)] at g1 g2 g4 g5
    rw [seqc_idx, h5] at g3
    rw [h5, ← h6] at g5
    exact ⟨G, g1, g2, g3, g4, g5⟩

/-- Formula (2.6) in the form that is a hypothesis in `MLC.NoTwins`, from `Cusp.prop_2_6`. -/
theorem prop26 (hU : Uniformization) : Quad.Prop26 := by
  intro c p _ B hp hr h0 hμ hL
  have h00 : ∀ n, seqc (B n) 0 0 = (B n).b 0 := fun n => by simp [seqc]
  have h1 := (Cusp.prop_2_6 hU (c := c) (n := p) (b := fun n => seqc (B n) 0) (r' :=
      fun n => (B n).rad')
    (fun n => seqc_cycle (B n) 0) hp (fun n => moduli_seqc (B n) (hp n) (h0 n) (hr n))
    (fun n => by rw [mult_seqc]; exact hμ n) (hL.congr fun n => by rw [h00, h0]; rfl)).2
  rw [Metric.tendstoLocallyUniformly_iff]
  intro ε hε x
  refine ⟨ball 0 (‖x‖ + 1), isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (by linarith)), ?_⟩
  filter_upwards [h1 (‖x‖ + 1) (by positivity) (ε / 2) (half_pos hε)] with n hn z hz
  have h2 := hn z (mem_ball_zero_iff.1 hz).le
  rw [mult_seqc, h00] at h2
  rw [dist_zero_left]
  exact h2.trans_lt (half_lt_self hε)

/-- **Theorem 1.1 (no twins)** of [Jas26d] for `d = 2`, with the hypotheses of `Quad.no_twins`
discharged: only the ACCEPTED
textbook inputs remain. -/
theorem no_twins_of_textbook (hU : Uniformization) (hS : Near.Schottky) (δ : ℝ) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ¬ ∃ (c : ℂ) (p : ℕ) (_ : NeZero p) (B W : Quad.Cycle c p), range B.b ≠ range
        W.b ∧
      (∃ ξ : ℂ, ‖ξ‖ = 1 ∧ δ ≤ ‖ξ - 1‖ ∧ ‖B.mult - ξ‖ < η) ∧ ∃ ξ : ℂ, ‖ξ‖ = 1 ∧ δ ≤ ‖ξ - 1‖ ∧
          ‖W.mult - ξ‖ < η :=
  Quad.no_twins (prop26 hU) (cor42 hU hS) (prop44 hU hS) (prop51 hU) δ hδ

end MLC.Crit

end

section

open MLC.Cusp

end
