/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.LitRenF
public import LeanPool.MandelbrotLocalConnectivity.RenRedB

/-! # Two parameter ray pairs; dynamic rays near a parameter

First part of the proof of `LitRen.PortCopies` without `WakeConv` (notes-review/WakeC-proof.md).
* `inner`: a point of `M` on the far side of the cut of a portrait, where a parameter ray of angle
  `x` lands: `x` is between the two angles;
* `cross`: the roots of two portraits are not both on the far side of the other cut;
* `Hyps.avoid_near`: a stable dynamic ray with its landing point does not meet a neighborhood of a
  point outside it, for near parameters in `M`;
* `Hyps.no_limit`: the limit argument of (L), step 4. -/

public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.LitRen
open MLC.HC MLC.Lit MLC.Fib MLC.StarRot MLC.ParamFacts
open MLC.Pseudo (Lands withEnd withEnd_zero withEnd_ne)
open MLC.Prim (fill)
open MLC.Crossing (cut rayG ExtMap)
open MLC.FinOrb (IsCycle Gr Lp Gr_dist Gr_tendsto)

variable {Φ : ℂ → ℂ} {Y : ℂ → ℂ → ℂ} {R : ℂ → ℝ → ℝ → ℂ} {T : TuningData}

/-! ## Parameter rays -/

lemma rayG_inj (hΦ : ExtMap Φ) {x x' G G' : ℝ} (hG : 0 < G) (hG' : 0 < G')
    (h : rayG Φ x G = rayG Φ x' G') : ∃ k : ℤ, x' = x + k :=
  by
  have m : ∀ {x G : ℝ}, 0 < G → cexp (G + 2 * Real.pi * I * x) ∈ {w : ℂ | 1 < ‖w‖} :=
    fun h => by rw [mem_ofPred_eq, Crossing.norm_exp_ray]; exact Real.one_lt_exp_iff.2 h
  have h1 := hΦ.inj (m hG) (m hG') h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  have h2 : 2 * Real.pi * x = 2 * Real.pi * x' + (k : ℝ) * (2 * Real.pi) := by
    simpa using congrArg Complex.im hk
  have h3 : x = x' + k :=
    by
    have : 2 * Real.pi * x = 2 * Real.pi * (x' + k) := by linear_combination h2
    exact mul_left_cancel₀ (by positivity) this
  exact ⟨-k, by push_cast; linarith⟩

/-- a parameter ray with its landing point is connected -/
lemma pray_conn (hΦ : ExtMap Φ) {x : ℝ} {c : ℂ} (h : PLands Φ x c) :
    IsPreconnected (insert c (rayG Φ x '' Ioi 0)) :=
  by
  have h1 : IsPreconnected (rayG Φ x '' Ioi 0) :=
    isPreconnected_Ioi.image _ (Crossing.continuousOn_rayG hΦ x)
  refine h1.subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
  refine mem_closure_of_tendsto h ?_
  filter_upwards [self_mem_nhdsWithin] with G hG using mem_image_of_mem _ hG

lemma cut_conn' (hΦ : ExtMap Φ) {t t' : ℝ} {r : ℂ} (h : PLands Φ t r) (h' : PLands Φ t' r) :
    IsPreconnected (cut Φ t t' r) :=
  by
  have := (pray_conn hΦ h).union r (Or.inl rfl) (Or.inl rfl) (pray_conn hΦ h')
  convert this using 1
  ext x; simp only [cut, mem_union, mem_insert_iff, mem_singleton_iff]; tauto

/-- a ray that lands elsewhere does not meet the cut -/
lemma pray_avoid (hΦ : ExtMap Φ) {t t' x : ℝ} {r c : ℂ} (hrM : r ∈ M) (h : PLands Φ t r)
    (h' : PLands Φ t' r) (hc : c ∈ M) (hx : PLands Φ x c) (hne : c ≠ r) :
    insert c (rayG Φ x '' Ioi 0) ⊆ (cut Φ t t' r)ᶜ :=
  by
  have key : ∀ {s : ℝ}, PLands Φ s r → ∀ z ∈ rayG Φ x '' Ioi 0, z ∉ rayG Φ s '' Ioi 0 :=
    fun {s} hs z hz hz' => by
    have h1 := rayG_meet hΦ hz hz'
    rw [PLands, h1] at hx
    exact hne (tendsto_nhds_unique hx hs)
  rintro z (rfl | hz) hz'
  · have : z ∈ M ∩ cut Φ t t' r := ⟨hc, hz'⟩
    rw [(line_cut hΦ hrM h h').2] at this
    exact hne this
  · rcases hz' with (h1 | h1) | h1
    · exact key h _ hz h1
    · exact key h' _ hz h1
    · obtain ⟨G, hG, rfl⟩ := hz
      exact Crossing.rayG_notMem hΦ x hG (by rw [show rayG Φ x G = r from h1]; exact hrM)

/--
**Two cuts.** The roots `r`, `r'` are not both on the far side (the side without `0`) of the other
cut.
-/
theorem cross (hΦ : ExtMap Φ) {n n' : ℕ} {t t' s s' : ℝ} {r r' : ℂ}
    (P : Portrait Φ n t t' r) (P' : Portrait Φ n' s s' r') (hne : r ≠ r') (h0 : r ≠ 0)
    (h : r' ∉ connectedComponentIn (cut Φ t t' r)ᶜ 0)
    (h' : r ∉ connectedComponentIn (cut Φ s s' r')ᶜ 0) : False :=
  by
  set C := cut Φ t t' r
  set C' := cut Φ s s' r'
  set O := connectedComponentIn Cᶜ 0
  have hCc : IsClosed C := Crossing.isClosed_cut hΦ P.lands P.lands'
  have h0C : (0 : ℂ) ∉ C := fun h1 =>
    by
    have : (0 : ℂ) ∈ M ∩ C := ⟨zero_mem_M, h1⟩
    rw [(line_cut hΦ P.root_mem P.lands P.lands').2] at this
    exact h0 this.symm
  have hdis : C' ⊆ Cᶜ :=
    by
    have h1 := pray_avoid hΦ P.root_mem P.lands P.lands' P'.root_mem P'.lands hne.symm
    have h2 := pray_avoid hΦ P.root_mem P.lands P.lands' P'.root_mem P'.lands' hne.symm
    rintro z ((hz | hz) | hz)
    exacts [h1 (Or.inr hz), h2 (Or.inr hz), h1 (Or.inl hz)]
  have hO : IsOpen O := hCc.isOpen_compl.connectedComponentIn
  have h0O : (0 : ℂ) ∈ O := mem_connectedComponentIn h0C
  have hr'C' : r' ∈ C' := Or.inr rfl
  have hOC' : O ⊆ C'ᶜ := fun z hz hz' =>
    h (by
        have h1 :=
          (cut_conn' hΦ P'.lands P'.lands').subset_connectedComponentIn hz' hdis hr'C'
        rwa [← connectedComponentIn_eq hz] at h1)
        -- the boundary of `O` is in `C`
  obtain ⟨z, hz⟩ : (frontier O).Nonempty :=
    nonempty_frontier_iff.2 ⟨⟨0, h0O⟩, fun h1 => h (h1 ▸ mem_univ _)⟩
  have hzC : z ∈ C := by
    by_contra hz'
    have h1 : connectedComponentIn Cᶜ z ∈ 𝓝 z :=
      hCc.isOpen_compl.connectedComponentIn.mem_nhds (mem_connectedComponentIn hz')
    obtain ⟨w, hw, hw'⟩ := mem_closure_iff_nhds.1 hz.1 _ h1
    refine hz.2 (hO.interior_eq.symm ▸ ?_)
    have h2 := connectedComponentIn_eq hw
    have h3 := connectedComponentIn_eq hw'
    change z ∈ connectedComponentIn Cᶜ 0
    rw [h3, ← h2]; exact mem_connectedComponentIn hz'
  have h1 : IsPreconnected (insert z O) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
      (insert_subset hz.1 subset_closure)
  have h2 := h1.union z (Or.inl rfl) hzC (cut_conn' hΦ P.lands P.lands')
  have h3 : insert z O ∪ C ⊆ C'ᶜ :=
    by
    rintro w ((rfl | hw) | hw)
    · exact fun hw' => hdis hw' hzC
    · exact hOC' hw
    · exact fun hw' => hdis hw' hw
  exact h' (h2.subset_connectedComponentIn (Or.inl (Or.inr h0O)) h3 (Or.inr (Or.inr rfl)))

/-- a parabolic cycle excludes an attracting one -/
lemma Words.no_attr (W : Words T) {r y z l m : ℂ} {p q d : ℕ} (C : IsCycle r p y l)
    (hq : 0 < q) (hl : IsPrimitiveRoot l q) (D : IsCycle r d z m) : ¬‖m‖ < 1 := fun hm =>
  by
  obtain ⟨i, rfl⟩ := W.one r y l p q C hq hl z d D.pos D.fix (by rw [D.mult]; exact hm.le)
  have h1 := SatRoot.isCycle_shift C i
  have h2 : d = p := D.per.symm.trans h1.per
  subst h2
  rw [← D.mult, h1.mult, hl.norm'_eq_one hq.ne'] at hm
  exact lt_irrefl _ hm

/--
**The parameter rays with angles outside `[t, t']` are on the side of `0`.** `hf` is
`ParamFacts.first`.
-/
theorem outer (hΦ : ExtMap Φ) (W : Words T)
    (hf : ∀ q : ℕ, 2 ≤ q → PLands Φ (1 / (2 ^ q - 1)) (Chart.cardioid (Chart.e (1 / q))))
    {n : ℕ} {t t' : ℝ} {r : ℂ} (P : Portrait Φ n t t' r) {u : List T.P} (hu : T.root u = r)
    (hun : T.wordPeriod u = n) {x : ℝ} (hx : x ∈ Ioo (t' - 1) t) {G : ℝ} (hG : 0 < G) :
    rayG Φ x G ∈ connectedComponentIn (cut Φ t t' r)ᶜ 0 :=
  by
  have hn := P.two_le
  obtain ⟨p, q, y, l, C, hq, hl, -⟩ := W.par_of_word u
  rw [hu] at C
  set k := n + 1
  have hk : 2 ≤ k := by omega
  set ξ := Chart.e (1 / (k : ℕ))
  set ρ := Chart.cardioid ξ
  have hξ : ‖ξ‖ = 1 := Chart.norm_e _
  have hξp : IsPrimitiveRoot ξ k :=
    by
    have := Complex.isPrimitiveRoot_exp k (by omega)
    convert this using 1
    simp only [ξ, Chart.e]; congr 1; push_cast; ring
  have hρM : ρ ∈ M := cardioid_mem hξ.le
  have hρ : ρ ≠ r := fun h => by
    have h1 := cardioid_cycle ξ
    obtain ⟨v, h2, h3, -⟩ := W.word_of_par h1 (by omega) hξp
    have : v = u := W.root_inj (h3.trans (h.trans hu.symm))
    rw [this, hun] at h2;
    omega
      -- the main cardioid with the point `ρ`
  have h1 : IsPreconnected (Chart.cardioid '' insert ξ (ball 0 1)) :=
    ((convex_ball (0 : ℂ) 1).isPreconnected.subset_closure (subset_insert _ _)
          (insert_subset
            (by rw [closure_ball _ one_ne_zero]; exact mem_closedBall_zero_iff.2 hξ.le)
            subset_closure)).image
      _ Chart.cardioid_diff.continuous.continuousOn
  have h2 : Chart.cardioid '' insert ξ (ball 0 1) ⊆ (cut Φ t t' r)ᶜ :=
    by
    rintro _ ⟨μ, hμ, rfl⟩ hc
    have hμ1 : ‖μ‖ ≤ 1 := by rcases hμ with rfl | hμ; exacts [hξ.le, (mem_ball_zero_iff.1 hμ).le]
    have h3 : Chart.cardioid μ ∈ M ∩ cut Φ t t' r := ⟨cardioid_mem hμ1, hc⟩
    rw [(line_cut hΦ P.root_mem P.lands P.lands').2] at h3
    have h3 : Chart.cardioid μ = r := h3
    rcases hμ with rfl | hμ
    · exact hρ h3
    · exact W.no_attr C hq hl (h3 ▸ cardioid_cycle μ) (mem_ball_zero_iff.1 hμ)
  have h0 : (0 : ℂ) ∈ Chart.cardioid '' insert ξ (ball 0 1) :=
    ⟨0, Or.inr (mem_ball_self one_pos), by simp [Chart.cardioid]⟩
  have h3 :=
    h1.union ρ (show ρ ∈ Chart.cardioid '' insert ξ (ball 0 1) from ⟨ξ, Or.inl rfl, rfl⟩)
      (Or.inl rfl) (pray_conn hΦ (hf k hk))
  have h4 :=
    h3.subset_connectedComponentIn (Or.inl h0)
      (union_subset h2 (pray_avoid hΦ P.root_mem P.lands P.lands' hρM (hf k hk) hρ))
  set s : ℝ := 1 / (2 ^ k - 1)
  have hs : rayG Φ s 1 ∈ connectedComponentIn (cut Φ t t' r)ᶜ 0 :=
    h4 (Or.inr (Or.inr ⟨1, mem_Ioi.2 one_pos, rfl⟩))
  have h2n : (2 : ℝ) ≤ 2 ^ n := by
    calc
      (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2k : (2 : ℝ) ^ k = 2 * 2 ^ n := by simp only [k]; ring
  have hst : s ∈ Ioo (t' - 1) t :=
    by
    have h5 : 0 < s := by simp only [s]; rw [h2k]; exact one_div_pos.2 (by linarith)
    refine ⟨by linarith [P.lt_one], ?_⟩
    obtain ⟨A, hA⟩ := exists_num (by omega : 1 ≤ n) P.pos P.per
    have h6 : (0 : ℝ) < 2 ^ n - 1 := by linarith
    have h7 := P.pos
    rw [hA] at h7 ⊢
    have h8 : (1 : ℝ) ≤ A := by exact_mod_cast (div_pos_iff_of_pos_right h6).1 h7
    calc
      s < 1 / (2 ^ n - 1) := one_div_lt_one_div_of_lt h6 (by rw [h2k]; linarith)
      _ ≤ A / (2 ^ n - 1) := by
        gcongr
          -- the rays over the interval
  have h5 :
    IsPreconnected ((fun z : ℝ × ℝ => rayG Φ z.1 z.2) '' (Ioo (t' - 1) t ×ˢ Ioi 0)) :=
    by
    refine
      (isPreconnected_Ioo.prod isPreconnected_Ioi).image _
        (hΦ.diff.continuousOn.comp (f := fun z : ℝ × ℝ =>
          cexp (z.2 + 2 * Real.pi * I * z.1)) (by fun_prop) fun z hz => ?_)
    rw [mem_ofPred_eq, Crossing.norm_exp_ray]; exact Real.one_lt_exp_iff.2 hz.2
  have h6 :
    (fun z : ℝ × ℝ => rayG Φ z.1 z.2) '' (Ioo (t' - 1) t ×ˢ Ioi 0) ⊆ (cut Φ t t' r)ᶜ :=
    by
    rintro _ ⟨⟨x, G⟩, ⟨⟨hx1, hx2⟩, hG⟩, rfl⟩ hc
    have p2 := P.lt
    simp only at hx1 hx2 hG hc
    have key : ∀ {b : ℝ}, 0 < b - x → b - x < 1 → rayG Φ x G ∉ rayG Φ b '' Ioi 0 :=
      fun {b} a1 a2 ⟨G', hG', e⟩ =>
      by
      obtain ⟨j, hj⟩ := rayG_inj hΦ hG hG' e.symm
      have b1 : (0 : ℝ) < j := by linarith
      have b2 : (j : ℝ) < 1 := by linarith
      have b1 : 0 < j := by exact_mod_cast b1
      have b2 : j < 1 := by exact_mod_cast b2
      omega
    rcases hc with (hc | hc) | hc
    · exact key (by linarith) (by linarith) hc
    · exact key (by linarith) (by linarith) hc
    · exact
        Crossing.rayG_notMem hΦ x hG (by rw [show rayG Φ x G = r from hc]; exact P.root_mem)
  rw [connectedComponentIn_eq hs]
  exact
    h5.subset_connectedComponentIn ⟨(s, 1), ⟨hst, mem_Ioi.2 one_pos⟩, rfl⟩ h6
      ⟨(x, G), ⟨hx, hG⟩, rfl⟩

/-- **The angles on the far side.** -/
theorem inner (hΦ : ExtMap Φ) (W : Words T)
    (hf : ∀ q : ℕ, 2 ≤ q → PLands Φ (1 / (2 ^ q - 1)) (Chart.cardioid (Chart.e (1 / q))))
    {n : ℕ} {t t' : ℝ} {r : ℂ} (P : Portrait Φ n t t' r) {u : List T.P} (hu : T.root u = r)
    (hun : T.wordPeriod u = n) {c : ℂ} (hc : c ∈ M) (hcr : c ≠ r)
    (hside : c ∉ connectedComponentIn (cut Φ t t' r)ᶜ 0) {x : ℝ} (h0 : 0 < x) (h1 : x < 1)
    (hx : PLands Φ x c) : x ∈ Ioo t t' :=
  by
  have p1 := P.pos; have p3 := P.lt_one
  have key : ∀ x' : ℝ, x' ∈ Ioo (t' - 1) t → PLands Φ x' c → False := fun x' h2 h3 =>
    hside
      (by
        have h4 := outer hΦ W hf P hu hun h2 one_pos
        rw [connectedComponentIn_eq h4]
        exact
          (pray_conn hΦ h3).subset_connectedComponentIn (Or.inr ⟨1, mem_Ioi.2 one_pos, rfl⟩)
            (pray_avoid hΦ P.root_mem P.lands P.lands' hc h3 hcr) (Or.inl rfl))
  rcases lt_trichotomy x t with h | h | h
  · exact absurd hx (key x ⟨by linarith, h⟩)
  · subst h; exact absurd (tendsto_nhds_unique hx P.lands) hcr
  · rcases lt_trichotomy x t' with h' | h' | h'
    · exact ⟨h, h'⟩
    · subst h'; exact absurd (tendsto_nhds_unique hx P.lands') hcr
    · refine (key (x - 1) ⟨by linarith, by linarith⟩ ?_).elim
      have := rayG_add (Φ := Φ) x (-1)
      push_cast at this
      rw [PLands, sub_eq_add_neg, this]; exact hx

/-! ## Dynamic rays for near parameters -/

lemma Gr_joint : Continuous fun x : ℂ × ℂ => Gr x.1 x.2 :=
  by
  refine
    continuous_iff_continuousAt.2 fun x₀ =>
      continuousAt_of_locally_uniform_approx_of_continuousAt fun U hU => ?_
  obtain ⟨ε, hε, hU⟩ := Metric.mem_uniformity_dist.1 hU
  set K := Real.log (2 + ‖x₀.1‖)
  obtain ⟨j, hj⟩ : ∃ j : ℕ, K / 2 ^ j < ε :=
    by
    have : Tendsto (fun j : ℕ => K / 2 ^ j) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    exact (this.eventually (gt_mem_nhds hε)).exists
  refine
    ⟨{x | ‖x.1‖ < ‖x₀.1‖ + 1},
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp), fun x =>
      Lp ((f x.1)^[j] x.2) / 2 ^ j, ?_, fun x hx => hU ?_⟩
  · have h1 : Continuous fun x : ℂ × ℂ => Lp ((f x.1)^[j] x.2) :=
      by
      unfold Lp
      exact
        (continuous_const.max (FinOrb.contDiff_iter j).continuous.norm).log fun x =>
          (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'
    exact (h1.div_const _).continuousAt
  · have h1 :=
      dist_le_of_le_geometric_two_of_tendsto (Gr_dist x.1 x.2) (Gr_tendsto x.1 x.2) j
    rw [dist_comm]
    refine h1.trans_lt (lt_of_le_of_lt ?_ hj)
    have hx : ‖x.1‖ < ‖x₀.1‖ + 1 := hx
    have h2 : Real.log (1 + ‖x.1‖) ≤ K := Real.log_le_log (by positivity) (by linarith)
    gcongr

/-- **A stable ray stays away from the points that are not on it.** -/
theorem Hyps.avoid_near (H : Hyps Φ Y R) {c₀ w q₀ : ℂ} (hc₀ : c₀ ∈ M) {θ : ℝ} {l k : ℕ}
    (hk : 0 < k) (hθ : ∃ m : ℤ, 2 ^ (l + k) * θ = 2 ^ l * θ + m) (hw : Lands R c₀ θ w)
    (hfix : (f c₀)^[l + k] w = (f c₀)^[l] w) (hrep : 1 < ‖deriv (f c₀)^[k] ((f c₀)^[l] w)‖)
    (h0 : ∀ i, (f c₀)^[i] w ≠ 0) (hq : q₀ ∉ ry (R c₀) w θ) :
    ∀ᶠ x in 𝓝[M] c₀ ×ˢ 𝓝 q₀, ∀ w', Lands R x.1 θ w' → x.2 ∉ ry (R x.1) w' θ :=
  by
  obtain ⟨B, hB, v, h1, h2, h3⟩ := H.rays.stab c₀ hc₀ θ l k w hk hθ hw hfix hrep h0
  have hfst : Tendsto Prod.fst (𝓝[M] c₀ ×ˢ 𝓝 q₀) (𝓝[M] c₀) := tendsto_fst
  have hBM : ∀ᶠ x in 𝓝[M] c₀ ×ˢ 𝓝 q₀, x.1 ∈ B ∩ M :=
    hfst.eventually (inter_mem (mem_nhdsWithin_of_mem_nhds hB) self_mem_nhdsWithin)
  have h4 :
    Tendsto (fun x : ℂ × ℂ => (x.1, Gr x.1 x.2)) (𝓝[M] c₀ ×ˢ 𝓝 q₀)
      (𝓝[(B ∩ M) ×ˢ Ici 0] (c₀, Gr c₀ q₀)) :=
    by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hBM.mono fun x hx => ⟨hx, FinOrb.Gr_nonneg _ _⟩⟩
    have h5 : 𝓝[M] c₀ ×ˢ 𝓝 q₀ ≤ 𝓝 (c₀, q₀) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mono nhdsWithin_le_nhds le_rfl
    exact ((continuous_fst.prodMk Gr_joint).tendsto (c₀, q₀)).mono_left h5
  have h5 :=
    (h3 (c₀, Gr c₀ q₀) ⟨⟨mem_of_mem_nhds hB, hc₀⟩, FinOrb.Gr_nonneg _ _⟩).tendsto.comp h4
  have hsnd : Tendsto Prod.snd (𝓝[M] c₀ ×ˢ 𝓝 q₀) (𝓝 q₀) := tendsto_snd
  have hne : withEnd (v c₀) (R c₀ θ) (Gr c₀ q₀) ≠ q₀ := fun h =>
    hq
      (by
        rw [← h, h1]
        by_cases h6 : Gr c₀ q₀ = 0
        · rw [h6, withEnd_zero]; exact Or.inl rfl
        · rw [withEnd_ne _ _ h6];
          exact
            Or.inr ⟨_, mem_Ioi.2 (lt_of_le_of_ne (FinOrb.Gr_nonneg _ _) (Ne.symm h6)), rfl⟩)
  have h6 :=
    (h5.prodMk_nhds hsnd).eventually
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hne)
  filter_upwards [h6, hBM] with x h6 h7 w' hw' h8
  have X := H.dyn h7.2
  obtain rfl : w' = v x.1 := tendsto_nhds_unique hw' (h2 _ h7)
  refine h6 ?_
  simp only [Function.comp]
  rcases h8 with h8 | ⟨s, hs, h8⟩
  · have h8 : x.2 = v x.1 := h8
    have h9 : Gr x.1 (v x.1) = 0 :=
      by
      have h10 : Tendsto (fun s : ℝ => Gr x.1 (R x.1 θ s)) (𝓝[>] 0) (𝓝 (Gr x.1 (v x.1))) :=
        (X.gc.tendsto _).comp hw'
      refine tendsto_nhds_unique h10 ((tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with s hs using (X.gr θ s hs).symm
    rw [h8, h9, withEnd_zero]
  · have hs : 0 < s := hs
    rw [← h8, X.gr _ _ hs, withEnd_ne _ _ hs.ne']

/-- **The limit argument.** At the parameters `c k → c₀` the points `α k`, fixed by `f^n`, are in
the regions `Sec'` of sectors with the same angles `t, t'`; at `c₀` the rays `t, t'` land at
repelling points. Then no ray fixed by `2^n` lands at the limit `a` of `α k`. -/
theorem Hyps.no_limit (H : Hyps Φ Y R) {c₀ z₁ z₂ a : ℂ} {n : ℕ} {t t' φ : ℝ} (hc₀ : c₀ ∈ M)
  {c y y' α : ℕ → ℂ} (hcM : ∀ k, c k ∈ M) (hlim : Tendsto c atTop (𝓝 c₀)) (hα : Tendsto α atTop (𝓝
  a))
    (hC : ∀ k, Crit (R (c k)) (fill (c k)) (f (c k)) n (c k) (y k) t t') (hQ : ∀ k, Pull (R (c k))
      (fill (c k)) (f (c k)) n (y k) (y' k) (α k) t t')
    (h1 : Lands R c₀ t z₁) (h2 : Lands R c₀ t' z₂) (r1 : 1 < ‖deriv (f c₀)^[n] z₁‖)
      (r2 : 1 < ‖deriv (f c₀)^[n] z₂‖) (o1 : ∀ i, (f c₀)^[i] 0 ≠ z₁) (o2 : ∀ i, (f c₀)^[i] 0 ≠ z₂)
    (haK : a ∈ fill c₀) (hafix : (f c₀)^[n] a = a) (ha1 : a ≠ z₁) (ha2 : a ≠ z₂) (hφ : ∃ m : ℤ,
      2 ^ n * φ = φ + m) (hl : Lands R c₀ φ a) : False := by
  have X := H.dyn hc₀
  have hn : 0 < n := (hC 0).hn
  obtain ⟨m, hm⟩ := (hC 0).per
  obtain ⟨m', hm'⟩ := (hC 0).per'
  have p2n : (2 : ℝ) ^ n ≠ 0 := by positivity
  have f1 : (f c₀)^[n] z₁ = z₁ := by
    have h3 : Lands R c₀ (2 ^ n * t) ((f c₀)^[n] z₁) := X.ld_iter h1 n
    rw [hm] at h3; exact tendsto_nhds_unique h3 (X.ld_add m h1)
  have f2 : (f c₀)^[n] z₂ = z₂ := by
    have h3 : Lands R c₀ (2 ^ n * t') ((f c₀)^[n] z₂) := X.ld_iter h2 n
    rw [hm'] at h3; exact tendsto_nhds_unique h3 (X.ld_add m' h2)
  set θ₃ := t + (t' - t) / 2 ^ n
  set θ₄ := t' - (t' - t) / 2 ^ n
  have e3 : 2 ^ n * θ₃ = t' + m := by
    have : 2 ^ n * θ₃ = 2 ^ n * t + (t' - t) := by simp only [θ₃]; field_simp
    rw [this, hm]; ring
  have e4 : 2 ^ n * θ₄ = t + m' := by
    have : 2 ^ n * θ₄ = 2 ^ n * t' - (t' - t) := by simp only [θ₄]; field_simp
    rw [this, hm']; ring
  -- the four rays with their landing points at `c₀`
  have per : ∀ {θ : ℝ} {z : ℂ}, (∃ m : ℤ, 2 ^ n * θ = θ + m) → Lands R c₀ θ z → (f c₀)^[n] z =
    z → 1 < ‖deriv (f c₀)^[n] z‖ → (∀ i, (f c₀)^[i] 0 ≠ z) → ∀ q₀, q₀ ∉ ry (R c₀) z θ →
      ∀ᶠ x in 𝓝[M] c₀ ×ˢ 𝓝 q₀, ∀ w', Lands R x.1 θ w' → x.2 ∉ ry (R x.1) w' θ := fun {θ z}
        hθ hz hzf hzr hzo q₀ hq => by
    refine H.avoid_near (l := 0) hc₀ hn (by simpa using hθ) hz (by simpa using hzf)
      (by simpa using hzr) (fun i hi => ?_) hq
    -- then `z` is on the critical orbit
    have h3 : (f c₀)^[n * (i + 1)] z = z := by
      rw [Function.iterate_mul]
      exact Function.iterate_fixed hzf _
    refine hzo (n * (i + 1) - i) ?_
    have h4 : i ≤ n * (i + 1) := by nlinarith
    rw [← hi, ← Function.iterate_add_apply, Nat.sub_add_cancel h4, h3]
  have pre : ∀ {θ θ' : ℝ} {z : ℂ} {j : ℤ}, 2 ^ n * θ = θ' + j → (∃ m : ℤ, 2 ^ n * θ' = θ' + m)
    → Lands R c₀ θ' z → (f c₀)^[n] z = z → 1 < ‖deriv (f c₀)^[n] z‖ → (∀ i, (f c₀)^[i] 0 ≠ z) →
      ∃ w, Lands R c₀ θ w ∧ (f c₀)^[n] w = z ∧ ∀ q₀, q₀ ∉ ry (R c₀) w θ → ∀ᶠ x in 𝓝[M] c₀ ×ˢ 𝓝 q₀,
        ∀ w', Lands R x.1 θ w' → x.2 ∉ ry (R x.1) w' θ := fun {θ θ' z j} hj ⟨m₁, hm₁⟩
        hz hzf hzr hzo => by
    have hθ : ∃ m : ℤ, 2 ^ (n + n) * θ = 2 ^ n * θ + m := ⟨m₁ + 2 ^ n * j - j + 0,
      by rw [pow_add, mul_assoc, hj]; push_cast; linear_combination hm₁⟩
    obtain ⟨w, hw⟩ := H.rays.land c₀ hc₀ θ n n hn hθ
    have h3 : Lands R c₀ (2 ^ n * θ) ((f c₀)^[n] w) := X.ld_iter hw n
    rw [hj] at h3
    have h4 : (f c₀)^[n] w = z := tendsto_nhds_unique h3 (X.ld_add j hz)
    refine ⟨w, hw, h4, fun q₀ hq => H.avoid_near hc₀ hn hθ hw (by rw [Function.iterate_add_apply,
      h4, hzf]) (by rw [h4]; exact hzr) (fun i hi => ?_) hq⟩
    have h5 : (f c₀)^[n * (i + 1)] w = z := by
      rw [show n * (i + 1) = n * i + n by ring, Function.iterate_add_apply, h4,
        Function.iterate_mul]; exact Function.iterate_fixed hzf _
    refine hzo (n * (i + 1) - i) ?_
    have h6 : i ≤ n * (i + 1) := by nlinarith
    rw [← hi, ← Function.iterate_add_apply, Nat.sub_add_cancel h6, h5]
  obtain ⟨w₃, l3, g3, n3⟩ := pre e3 ⟨m', hm'⟩ h2 f2 r2 o2
  obtain ⟨w₄, l4, g4, n4⟩ := pre e4 ⟨m, hm⟩ h1 f1 r1 o1
  have n1 := per ⟨m, hm⟩ h1 f1 r1 o1
  have n2 := per ⟨m', hm'⟩ h2 f2 r2 o2
  have ha3 : a ≠ w₃ := fun h => ha2 (by rw [← hafix, h, g3])
  have ha4 : a ≠ w₄ := fun h => ha1 (by rw [← hafix, h, g4])
  let bad : ℂ × ℂ → Prop := fun x => ∀ θ ∈ ({t, t', θ₃, θ₄} : Set ℝ), ∀ w', Lands R x.1 θ w' → x.2 ∉
    ry (R x.1) w' θ
  have hall : ∀ q₀, q₀ ∉ ry (R c₀) z₁ t → q₀ ∉ ry (R c₀) z₂ t' → q₀ ∉ ry (R c₀) w₃ θ₃ → q₀ ∉ ry (R
    c₀) w₄ θ₄ → ∀ᶠ x in 𝓝[M] c₀ ×ˢ 𝓝 q₀, bad x := fun q₀ a1 a2 a3 a4 => by
    filter_upwards [n1 _ a1, n2 _ a2, n3 _ a3, n4 _ a4] with x b1 b2 b3 b4
    rintro θ (rfl | rfl | rfl | rfl)
    exacts [b1, b2, b3, b4]
  have hφd : ∀ {θ z}, z ∈ fill c₀ → Lands R c₀ θ z → a ≠ z → ∀ s : ℝ, 0 < s → R c₀ φ s ∉ ry (R c₀)
    z θ := fun {θ z} hz hz' hne s hs h => by
    exact disjoint_left.1 (X.ry_disj haK hz hl hz' hne) (Or.inr ⟨s, hs, rfl⟩) h
  have fK : ∀ {θ z}, Lands R c₀ θ z → z ∈ fill c₀ := fun {θ z} hz => by
    by_contra h
    have h3 := Gr_pos h
    have h4 : Tendsto (fun s : ℝ => Gr c₀ (R c₀ θ s)) (𝓝[>] 0) (𝓝 (Gr c₀ z)) := (X.gc.tendsto
      _).comp hz
    have h5 := tendsto_nhds_unique h4 ((tendsto_id.mono_left nhdsWithin_le_nhds).congr' (by
      filter_upwards [self_mem_nhdsWithin] with s hs using (X.gr θ s hs).symm))
    exact h3.ne' h5
  have aout : ∀ {θ z}, a ≠ z → a ∉ ry (R c₀) z θ := fun h h' => h (X.mem_K_ry haK h')
  -- a disk at `a`
  obtain ⟨pc, hpc, pq, hpq, hpp⟩ := Filter.eventually_prod_iff.1 (hall a (aout ha1) (aout ha2)
    (aout ha3) (aout ha4))
  obtain ⟨δ, hδ, hδq⟩ := Metric.eventually_nhds_iff_ball.1 hpq
  -- the point where the ray `φ` enters the disk
  obtain ⟨ε, ⟨hε0, hε1⟩, hεb⟩ : ∃ ε ∈ Ioo (0 : ℝ) 1, R c₀ φ ε ∈ ball a δ := by
    have h3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), R c₀ φ s ∈ ball a δ := hl (ball_mem_nhds _ hδ)
    have h4 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
    exact (h4.and h3).exists
  have hcont : ∀ s : ℝ, 0 < s → Tendsto (fun x : ℂ × ℝ => R x.1 φ x.2) (𝓝[M] c₀ ×ˢ 𝓝 s)
    (𝓝 (R c₀ φ s)) := fun s hs => by
    have h3 := (H.rays.cont (c₀, φ, s) ⟨hc₀, mem_univ _, hs⟩).tendsto
    refine h3.comp (f := fun x : ℂ × ℝ => (x.1, φ, x.2)) (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have h4 : 𝓝[M] c₀ ×ˢ 𝓝 s ≤ 𝓝 (c₀, s) := by
        rw [nhds_prod_eq]
        exact Filter.prod_mono nhdsWithin_le_nhds le_rfl
      exact ((by fun_prop : Continuous fun x : ℂ × ℝ => (x.1, φ, x.2)).tendsto (c₀, s)).mono_left h4
    · have h4 : ∀ᶠ x in 𝓝[M] c₀ ×ˢ 𝓝 s, x.1 ∈ M := (tendsto_fst (f := 𝓝[M] c₀) (g :=
      𝓝 s)).eventually self_mem_nhdsWithin
      have h5 : ∀ᶠ x in 𝓝[M] c₀ ×ˢ 𝓝 s, 0 < x.2 := (tendsto_snd (f := 𝓝[M] c₀) (g :=
        𝓝 s)).eventually (lt_mem_nhds hs)
      filter_upwards [h4, h5] with x h6 h7 using ⟨h6, mem_univ _, h7⟩
  have hE1 : ∀ᶠ c in 𝓝[M] c₀, R c φ ε ∈ ball a δ := by
    have h3 : Tendsto (fun c : ℂ => (c, ε)) (𝓝[M] c₀) (𝓝[M] c₀ ×ˢ 𝓝 ε) := tendsto_id.prodMk
      tendsto_const_nhds
    exact ((hcont ε hε0).comp h3).eventually (isOpen_ball.mem_nhds hεb)
  have hE2 : ∀ᶠ c in 𝓝[M] c₀, ∀ s ∈ Icc ε 1, bad (c, R c φ s) := by
    have h3 : {x : ℂ × ℝ | bad (x.1, R x.1 φ x.2)} ∈ 𝓝[M] c₀ ×ˢ 𝓝ˢ (Icc ε 1) :=
      isCompact_Icc.mem_prod_nhdsSet_of_forall fun s hs => by
      have hs0 : 0 < s := lt_of_lt_of_le hε0 hs.1
      have h4 : Tendsto (fun x : ℂ × ℝ => (x.1, R x.1 φ x.2)) (𝓝[M] c₀ ×ˢ 𝓝 s) (𝓝[M]
        c₀ ×ˢ 𝓝 (R c₀ φ s)) := tendsto_fst.prodMk (hcont s hs0)
      exact h4.eventually (hall _ (hφd (fK h1) h1 ha1 s hs0) (hφd (fK h2) h2 ha2 s hs0) (hφd (fK l3)
        l3 ha3 s hs0) (hφd (fK l4) l4 ha4 s hs0))
    obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.1 h3
    filter_upwards [hA] with c hc s hs using hAB (mk_mem_prod hc (subset_of_mem_nhdsSet hB hs))
  have hcl : Tendsto c atTop (𝓝[M] c₀) := tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hcM⟩
  obtain ⟨k, k1, k2, k3, k4⟩ := ((hcl.eventually hpc).and ((hcl.eventually hE1).and ((hcl.eventually
    hE2).and (hα.eventually (ball_mem_nhds a hδ))))).exists
  -- the disk with the ray, at `c k`
  have Xk := H.dyn (hcM k)
  have C := hC k; have Q := hQ k
  have hZ : IsPreconnected (ball a δ ∪ R (c k) φ '' Icc ε 1) := by
    refine (convex_ball a δ).isPreconnected.union (R (c k) φ ε) k2 ⟨ε, ⟨le_rfl, hε1.le⟩, rfl⟩
      (isPreconnected_Icc.image _ ?_)
    exact Xk.cont.comp (f := fun s : ℝ => (φ, s)) (by fun_prop) fun s hs => ⟨mem_univ _,
      lt_of_lt_of_le hε0 hs.1⟩
  have hbad : ∀ z ∈ ball a δ ∪ R (c k) φ '' Icc ε 1, bad (c k, z) := by
    rintro z (hz | ⟨s, hs, rfl⟩)
    · exact hpp k1 (hδq z hz)
    · exact k3 s hs
  have hsub : ball a δ ∪ R (c k) φ '' Icc ε 1 ⊆ Sec' (R (c k)) n (y k) (y' k) t t' := by
    refine comp_sub (Xk.mid_mem C Q) hZ (fun z hz h => ?_) (Or.inl k4) (Xk.α_mem C Q)
    have hb := hbad z hz
    rcases h with (h | h) | h | h
    · exact hb t (by simp) _ C.land h
    · exact hb t' (by simp) _ C.land' h
    · exact hb θ₃ (by simp) _ Q.land h
    · exact hb θ₄ (by simp) _ Q.land' h
  obtain ⟨m₀, hm₀⟩ := hφ
  exact Xk.no_fixed H.jan C Q one_pos (hsub (Or.inr ⟨1, ⟨hε1.le, le_rfl⟩, rfl⟩)) hm₀

end MLC.LitRen
