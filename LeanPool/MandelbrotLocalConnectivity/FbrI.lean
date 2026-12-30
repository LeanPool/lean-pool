/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.FbrH
public import LeanPool.MandelbrotLocalConnectivity.MilSJ

/-! # Two periodic rays with the same itinerary land together

notes-review/Fibers-proof.md, Section 7, Lemma 8, for a parameter `x ∉ M` that is on its own ray
of angle `a`.
* `contract_unique`: a holomorphic self-map of a bounded domain with an attracting fixed point has
  no other fixed point (Montel and the identity theorem);
* `sqrt_on`: a continuous branch of `√(z - x)` on a bounded closed set that a connected unbounded
  set through `x` does not meet;
* `two_branch`: for two rays on one side of the diameter `a/2, (a+1)/2` one branch of `f⁻¹` on `{G
  ≤ T}`, `G(0) < T < 2 G(0)`, maps the image of each ray back to the ray;
* `one_land`: **if `2^i s`, `2^i s'` are on one side for all `i`, the rays `s`, `s'` land at one
  point.** Both landing points are fixed by the same composition of branches.
-/

public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.Fbr
open MLC.FinOrb MLC.CoverFacts MLC.RecordWire MLC.DynR
open MLC.Pseudo (Lands)

variable {Y : ℂ → ℂ → ℂ} {x z z' : ℂ} {a g T θ θ' s s' : ℝ} {n : ℕ}

/-! ## 1. An attracting fixed point is the only one -/

theorem contract_unique {O : Set ℂ} (hO : IsOpen O) (hc : IsPreconnected O) (hb :
    Bornology.IsBounded O) {h : ℂ → ℂ} (hd : DifferentiableOn ℂ h O) (hm : MapsTo h O O)
    (hz : z ∈ O) (hz' : z' ∈ O) (e : h z = z) (e' : h z' = z')
    (hl : ‖deriv h z‖ < 1) : z = z' := by
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 hb
  have hit : ∀ k : ℕ, DifferentiableOn ℂ h^[k] O ∧ MapsTo h^[k] O O := fun k => by
    induction k with
    | zero => exact ⟨differentiableOn_id, mapsTo_id O⟩
    | succ k ih => rw [Function.iterate_succ']; exact ⟨hd.comp ih.1 ih.2, hm.comp ih.2⟩
  obtain ⟨G, h1, h2, -⟩ := Quad.NT.montel (𝒰 := hyperfilter ℕ) hO (h := fun k => h^[k]) (M := B)
      (Eventually.of_forall fun k => ⟨(hit k).1, fun w hw => hB _ ((hit k).2 hw)⟩)
  -- near `z` the iterates tend to `z`
  obtain ⟨m, hm1, hm2⟩ := exists_between hl
  have hm0 : 0 ≤ m := (norm_nonneg _).trans hm1.le
  have hder : HasDerivAt h (deriv h z) z := (hd.differentiableAt (hO.mem_nhds hz)).hasDerivAt
  have h3 : ∀ᶠ w in 𝓝 z, ‖h w - z‖ ≤ m * ‖w - z‖ := by
    have h4 := hder.isLittleO.def (sub_pos.2 hm1)
    filter_upwards [h4] with w hw
    rw [e, smul_eq_mul] at hw
    calc ‖h w - z‖ = ‖(h w - z - (w - z) * deriv h z) + (w - z) * deriv h z‖ := by rw
        [sub_add_cancel]
      _ ≤ (m - ‖deriv h z‖) * ‖w - z‖ + ‖w - z‖ * ‖deriv h z‖ := (norm_add_le _ _).trans
          (add_le_add hw (norm_mul_le _ _))
      _ = m * ‖w - z‖ := by ring
  obtain ⟨ρ, hρ, h4⟩ := Metric.eventually_nhds_iff_ball.1 h3
  have h5 : ∀ w ∈ ball z ρ, ∀ k : ℕ, ‖h^[k] w - z‖ ≤ m ^ k * ‖w - z‖ := fun w hw k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have h6 : h^[k] w ∈ ball z ρ := mem_ball_iff_norm.2 ((ih.trans (mul_le_of_le_one_left
          (norm_nonneg _) (pow_le_one₀ hm0 hm2.le))).trans_lt (mem_ball_iff_norm.1 hw))
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact (h4 _ h6).trans (mul_le_mul_of_nonneg_left ih hm0)
  have h6 : G =ᶠ[𝓝 z] fun _ => z := by
    filter_upwards [ball_mem_nhds z hρ, hO.mem_nhds hz] with w hw hwO
    have h7 : Tendsto (fun k => h^[k] w) (hyperfilter ℕ : Filter ℕ) (𝓝 (G w)) := h1.tendsto_at hwO
    have h8 : Tendsto (fun k => h^[k] w) atTop (𝓝 z) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h9 := (tendsto_pow_atTop_nhds_zero_of_lt_one hm0 hm2).mul_const ‖w - z‖
      rw [zero_mul] at h9
      exact squeeze_zero (fun _ => norm_nonneg _) (h5 w hw) h9
    exact tendsto_nhds_unique h7 (h8.mono_left Nat.hyperfilter_le_atTop)
  have h7 := (h2.analyticOnNhd hO).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc hz
      h6 hz'
  have h8 : Tendsto (fun k => h^[k] z') (hyperfilter ℕ : Filter ℕ) (𝓝 (G z')) := h1.tendsto_at hz'
  have h9 : (fun k => h^[k] z') = fun _ => z' := funext fun k => Function.iterate_fixed e' k
  rw [h9] at h8
  exact h7.symm.trans (tendsto_nhds_unique h8 tendsto_const_nhds)

/-! ## 2. The branches -/

theorem sqrt_on {F C : Set ℂ} (hF : IsClosed F) (hb : Bornology.IsBounded F)
    (hC : IsPreconnected C) (hd : Disjoint C F) (hx : x ∈ C) (hu : ¬Bornology.IsBounded C) :
    ∃ p : ℂ → ℂ, ContinuousOn p F ∧ ∀ w ∈ F, p w ^ 2 = w - x :=
  by
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 hb
  obtain ⟨b, hbC, hbB⟩ : ∃ b ∈ C, max B 0 < ‖b‖ := by
    by_contra! h; exact hu (isBounded_iff_forall_norm_le.2 ⟨_, h⟩)
  have hb0 : b ≠ 0 := norm_pos_iff.1 ((le_max_right _ _).trans_lt hbB)
  obtain ⟨l, hl, hl'⟩ := MilS.log_of_joined hF hC hd hx hbC
  have hs : ∀ w ∈ F, 1 + -(w / b) ∈ slitPlane := fun w hw => mem_slitPlane_of_norm_lt_one (by
    rw [norm_neg, norm_div, div_lt_one (norm_pos_iff.2 hb0)];
        exact ((hB w hw).trans (le_max_left _ _)).trans_lt hbB)
  have h2 : ∀ w : ℂ, (w ^ (((2 : ℕ) : ℂ)⁻¹)) ^ 2 = w := fun w =>
    cpow_nat_inv_pow w two_ne_zero
  refine
    ⟨fun w =>
      exp (l w / 2) * ((-b) ^ (((2 : ℕ) : ℂ)⁻¹) * (1 + -(w / b)) ^ (((2 : ℕ) : ℂ)⁻¹)), ?_,
      fun w hw => ?_⟩
  · exact
      (hl.div_const 2).cexp.mul
        (continuousOn_const.mul (ContinuousOn.cpow_const (by fun_prop) hs))
  · have hwb : w - b ≠ 0 := sub_ne_zero.2 fun h => disjoint_left.1 hd hbC (h ▸ hw)
    rw [mul_pow, mul_pow, h2, h2, ← exp_natCast_mul,
      show ((2 : ℕ) : ℂ) * (l w / 2) = l w by push_cast; ring, hl' w hw]
    field_simp
    ring

lemma gr_bdd (x : ℂ) (T : ℝ) : Bornology.IsBounded {w | Gr x w ≤ T} :=
  isBounded_iff_forall_norm_le.2
    ⟨_, fun z (hz : Gr x z ≤ T) =>
      (norm_le_exp_Lp z).trans
        (Real.exp_le_exp.2 ((Lp_le x z).trans (add_le_add_left hz _)))⟩

section
variable (hY : Boe Y)
include hY

/-- **One branch of `f⁻¹` for two rays on one side of the diameter.** -/
theorem two_branch (h0 : 0 < Gr x 0) (hg : g = 2 * Gr x 0) (hc : DynR.top Y x a g = x)
    (hT : Gr x 0 < T) (hT' : T < g) (D : Def Y x θ 0) (D' : Def Y x θ' 0) {m : ℤ}
    (h1 : a + m < 2 * θ) (h2 : 2 * θ < a + m + 1) (h3 : a + m < 2 * θ') (h4 : 2 * θ' < a + m + 1) :
    ∃ p : ℂ → ℂ, ContinuousOn p {w | Gr x w ≤ T} ∧ (∀ w, Gr x w ≤ T → p w ^ 2 = w - x)
        ∧ ∀ u : ℝ, 0 < u → 2 * u ≤ T → p (f x (dyr Y x θ u)) = dyr Y x θ u ∧ p (f x (dyr Y x
        θ' u)) = dyr Y x θ' u := by
  have g0 : 0 < g := by linarith
  let J : Set ℝ := uIcc (2 * θ) (2 * θ')
  have hJ : ∀ ψ ∈ J, a + m < ψ ∧ ψ < a + m + 1 := fun ψ hψ => by
    obtain ⟨h5, h6⟩ := hψ
    exact ⟨(lt_min h1 h3).trans_le h5, h6.trans_lt (max_lt h2 h4)⟩
  let F : Set ℂ := {w | Gr x w ≤ T} ∪ (fun q : ℝ × ℝ => DynR.top Y x q.1 q.2)
      '' (J ×ˢ Icc T (2 * g))
  let C : Set ℂ := DynR.top Y x a '' Ici g
  have hK : IsCompact ((fun q : ℝ × ℝ => DynR.top Y x q.1 q.2) '' (J ×ˢ Icc T (2 * g))) :=
      (isCompact_uIcc.prod isCompact_Icc).image_of_continuousOn fun q hq =>
    (ContinuousAt.comp (g := fun x : ℂ × ℝ × ℝ => DynR.top Y x.1 x.2.1 x.2.2) (f :=
        fun q : ℝ × ℝ => (x, q.1, q.2)) (top_cont hY (hT.trans_le hq.2.1)) (by
        fun_prop)).continuousWithinAt
  have hF : IsClosed F := (isClosed_le (Delay.Gr_continuous x) continuous_const).union hK.isClosed
  have hFb : Bornology.IsBounded F := (gr_bdd x T).union hK.isBounded
  have hC : IsPreconnected C := isPreconnected_Ici.image _ ((top_contOn hY x a).mono fun u hu
      => (by linarith : Gr x 0 < g).trans_le hu)
  have hd : Disjoint C F := disjoint_left.2 fun w => by
    rintro ⟨u, hu, rfl⟩ (h | ⟨⟨ψ, v⟩, ⟨hψ, hv⟩, e⟩)
    · have hu : g ≤ u := hu
      have h : Gr x (DynR.top Y x a u) ≤ T := h
      rw [top_gr hY (by linarith)] at h; linarith
    · have hu : g ≤ u := hu
      obtain ⟨-, j, hj⟩ := top_inj hY (hT.trans_le hv.1) (by linarith) e
      obtain ⟨h5, h6⟩ := hJ ψ hψ
      have hj : a = ψ + j := hj
      have a1 : ((m + j : ℤ) : ℝ) < 0 := by push_cast; linarith
      have a2 : (-1 : ℝ) < ((m + j : ℤ) : ℝ) := by push_cast; linarith
      have a1 : m + j < 0 := by exact_mod_cast a1
      have a2 : -1 < m + j := by exact_mod_cast a2
      omega
  have hCu : ¬ Bornology.IsBounded C := fun h => by
    obtain ⟨B, hB⟩ := WakeD.out_of_gr (Delay.Gr_continuous x) h
    refine hB (DynR.top Y x a (max g (B + 1))) ?_ ⟨_, mem_Ici.2 (le_max_left _ _), rfl⟩
    rw [top_gr hY (by linarith [le_max_left g (B + 1)])]; linarith [le_max_right g (B + 1)]
  obtain ⟨p, hp, hp2⟩ := sqrt_on hF hFb hC hd ⟨g, self_mem_Ici, hc⟩ hCu
  have hf2 : ∀ w, f x w - x = w ^ 2 := fun w => by simp [f]
  have tf : ∀ ψ, f x (DynR.top Y x ψ g) = DynR.top Y x (2 * ψ) (2 * g) := fun ψ => by
    have := top_iter hY (c := x) (θ := ψ) (t := g) (by linarith) 1
    simpa using this
  have cont_top : ContinuousOn (fun ψ : ℝ => DynR.top Y x ψ g) (uIcc θ θ') := fun ψ _ =>
    (ContinuousAt.comp (g := fun x : ℂ × ℝ × ℝ => DynR.top Y x.1 x.2.1 x.2.2) (f :=
        fun ψ : ℝ => (x, ψ, g)) (top_cont hY (by change Gr x 0 < g; linarith)) (by
        fun_prop)).continuousWithinAt
  have hJ2 : ∀ ψ ∈ uIcc θ θ', 2 * ψ ∈ J := fun ψ hψ => by
    obtain ⟨h5, h6⟩ := hψ
    refine ⟨?_, ?_⟩
    · rcases min_choice θ θ' with e | e <;> rw [e] at h5
      · exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_right _ _).trans (by linarith)
    · rcases max_choice θ θ' with e | e <;> rw [e] at h6
      · exact (by linarith : 2 * ψ ≤ 2 * θ).trans (le_max_left _ _)
      · exact (by linarith : 2 * ψ ≤ 2 * θ').trans (le_max_right _ _)
  have mF : ∀ ψ ∈ uIcc θ θ', f x (DynR.top Y x ψ g) ∈ F := fun ψ hψ => Or.inr ⟨(2 * ψ, 2 * g),
      ⟨hJ2 ψ hψ, by linarith, le_rfl⟩, (tf ψ).symm⟩
  -- the sign on the arc of potential `g`
  obtain ⟨σ, hσ, hσ'⟩ : ∃ σ : ℂ, σ ^ 2 = 1 ∧ ∀ ψ ∈ uIcc θ θ', p (f x (DynR.top Y x ψ g)) =
      σ * DynR.top Y x ψ g := by
    rcases (isPreconnected_uIcc (a := θ) (b := θ')).eq_or_eq_neg_of_sq_eq (f :=
        fun ψ => p (f x (DynR.top Y x ψ g))) (g := fun ψ => DynR.top Y x ψ g)
        (hp.comp ((f_cont x).comp_continuousOn cont_top) mF) cont_top
      (fun ψ hψ => by change p _ ^ 2 = _ ^ 2; rw [hp2 _ (mF ψ hψ), hf2]) (fun {ψ}
          _ => by simpa using top_ne hY (c := x) (θ := ψ) (t := g) (by linarith) 0) with h | h
    · exact ⟨1, by norm_num, fun ψ hψ => (h hψ).trans (one_mul _).symm⟩
    · exact ⟨-1, by norm_num, fun ψ hψ => (h hψ).trans (neg_one_mul _).symm⟩
  have hσ0 : σ ≠ 0 := fun h => by rw [h] at hσ; norm_num at hσ
  -- the sign on the rays
  have ray : ∀ φ ∈ uIcc θ θ', Def Y x φ 0 → ∀ u ∈ Ioc 0 g, p (f x (dyr Y x φ u)) =
      σ * dyr Y x φ u := fun φ hφ Dφ => by
    have R := Dφ.ray le_rfl
    have cR : ContinuousOn (dyr Y x φ) (Ioc 0 g) := R.cont.mono fun u hu => hu.1
    have mR : ∀ u ∈ Ioc 0 g, f x (dyr Y x φ u) ∈ F := fun u hu => by
      by_cases h : 2 * u ≤ T
      · left; change Gr x (f x _) ≤ T; rw [Gr_f, dyr_gr hY Dφ le_rfl hu.1]; exact h
      · right; rw [dyr_step Dφ le_rfl hu.1, dyr_top hY (by linarith)]
        exact ⟨(2 * φ, 2 * u), ⟨hJ2 φ hφ, by linarith, by linarith [hu.2]⟩, rfl⟩
    have ne : ∀ u ∈ Ioc 0 g, dyr Y x φ u ≠ 0 := fun u hu => by simpa using R.ne u hu.1 0
    rcases isPreconnected_Ioc.eq_or_eq_neg_of_sq_eq (f := fun u => p (f x (dyr Y x φ u)))
        (g := fun u => σ * dyr Y x φ u) (hp.comp ((f_cont x).comp_continuousOn cR) mR)
        (continuousOn_const.mul cR)
      (fun u hu => by change p _ ^ 2 = (σ * _) ^ 2; rw [hp2 _ (mR u hu), hf2, mul_pow, hσ,
          one_mul]) (fun {u} hu => mul_ne_zero hσ0 (ne u hu)) with h | h
    · exact h
    · exfalso
      have hgm : g ∈ Ioc 0 g := ⟨g0, le_rfl⟩
      have h5 : p (f x (dyr Y x φ g)) = -(σ * dyr Y x φ g) := h hgm
      rw [dyr_top hY (by linarith), hσ' φ hφ] at h5
      have h6 := mul_ne_zero hσ0 (ne g hgm)
      rw [dyr_top hY (by linarith)] at h6
      exact h6 (self_eq_neg.1 h5)
  refine ⟨fun w => σ * p w, continuousOn_const.mul (hp.mono fun w hw => Or.inl hw),
      fun w hw => by rw [mul_pow, hσ, one_mul, hp2 w (Or.inl hw)], fun u hu hu' => ?_⟩
  have hu2 : u ∈ Ioc 0 g := ⟨hu, by linarith⟩
  exact ⟨by change σ * p _ = _; rw [ray θ left_mem_uIcc D u hu2, ← mul_assoc, ← pow_two, hσ,
      one_mul], by change σ * p _ = _; rw [ray θ' right_mem_uIcc D' u hu2, ← mul_assoc,
      ← pow_two, hσ, one_mul]⟩

/-! ## 3. One landing point -/

theorem one_land (h0 : 0 < Gr x 0) (hg : g = 2 * Gr x 0) (hc : DynR.top Y x a g = x) (_ : 0 < n)
    (D : Def Y x s 0) (D' : Def Y x s' 0) (hs : ∀ i : ℕ, SameSide a (2 ^ i * s) (2 ^ i * s'))
    (l : Lands (dyr Y) x s z) (l' : Lands (dyr Y) x s' z')
    (e : (f x)^[n] z = z) (e' : (f x)^[n] z' = z') (hr : 1 < ‖deriv (f x)^[n] z‖) : z = z' := by
  obtain ⟨T, hT, hT'⟩ := exists_between (show Gr x 0 < g by linarith)
  have hT0 : 0 < T := h0.trans hT
  let W : Set ℂ := {w | Gr x w < T}
  have hW : IsOpen W := isOpen_lt (Delay.Gr_continuous x) continuous_const
  let A : Set ℂ := (fun q : ℝ × ℝ => DynR.top Y x q.1 q.2) '' (univ ×ˢ Ioo (Gr x 0) T)
  have hA : IsPreconnected A := (isPreconnected_univ.prod isPreconnected_Ioo).image _ fun q hq =>
    (ContinuousAt.comp (g := fun x : ℂ × ℝ × ℝ => DynR.top Y x.1 x.2.1 x.2.2) (f :=
        fun q : ℝ × ℝ => (x, q.1, q.2)) (top_cont hY hq.2.1) (by fun_prop)).continuousWithinAt
  have hAW : A ⊆ W := by
    rintro _ ⟨q, hq, rfl⟩
    change Gr x _ < T
    rw [top_gr hY hq.2.1]
    exact hq.2.2
  obtain ⟨v, hv1, hv2⟩ := exists_between hT
  let O : Set ℂ := connectedComponentIn W (DynR.top Y x 0 v)
  have hAO : A ⊆ O := hA.subset_connectedComponentIn ⟨(0, v), ⟨mem_univ _, hv1, hv2⟩, rfl⟩ hAW
  have hOW : O ⊆ W := connectedComponentIn_subset _ _
  have hOo : IsOpen O := hW.connectedComponentIn
  have hOc : IsPreconnected O := isPreconnected_connectedComponentIn
  have glue : ∀ {S : Set ℂ}, IsPreconnected S → S ⊆ W → (S ∩ O).Nonempty → S ⊆ O := fun {S}
      h1 h2 ⟨w, h3, h4⟩ => by
    have : connectedComponentIn W w = O := (connectedComponentIn_eq h4).symm
    rw [← this]; exact h1.subset_connectedComponentIn h3 h2
  -- the rays are in `O`
  have ray : ∀ {θ}, Def Y x θ 0 → ∀ u ∈ Ioo 0 T, dyr Y x θ u ∈ O := fun {θ} Dθ u hu =>
    glue (isPreconnected_Ioo.image _ ((Dθ.ray le_rfl).cont.mono fun u (hu : u ∈ Ioo 0 T) => hu.1))
        (by rintro _ ⟨u, hu, rfl⟩; change Gr x _ < T; rw [dyr_gr hY Dθ le_rfl hu.1]; exact hu.2)
      ⟨_, ⟨v, ⟨h0.trans hv1, hv2⟩, rfl⟩, hAO ⟨(θ, v), ⟨mem_univ _, hv1, hv2⟩, (dyr_top hY
          hv1).symm⟩⟩ ⟨u, hu, rfl⟩
  have gr0 : ∀ {θ w}, Def Y x θ 0 → Lands (dyr Y) x θ w → Gr x w = 0 := fun {θ w} Dθ hl => by
    refine tendsto_nhds_unique (((Delay.Gr_continuous x).tendsto w).comp hl) ?_
    refine (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun u : ℝ => u) (𝓝[>] 0)
        (𝓝 0)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu using (dyr_gr hY Dθ le_rfl hu).symm
  have ev : ∀ᶠ u : ℝ in 𝓝[>] 0, u ∈ Ioo 0 (T / 2) := Ioo_mem_nhdsGT (by linarith)
  have land : ∀ {θ w}, Def Y x θ 0 → Lands (dyr Y) x θ w → w ∈ O := fun {θ w} Dθ hl => by
    have hwW : w ∈ W := by change Gr x w < T; rw [gr0 Dθ hl]; exact hT0
    have h1 : w ∈ closure O := mem_closure_of_tendsto hl (by
      filter_upwards [ev] with u hu using ray Dθ u ⟨hu.1, by linarith [hu.2]⟩)
    have h2 : IsPreconnected (insert w O) := hOc.subset_closure (subset_insert _ _)
        (insert_subset h1 subset_closure)
    exact glue h2 (insert_subset hwW hOW) ⟨_, mem_insert_of_mem _ (ray Dθ v ⟨h0.trans hv1, hv2⟩),
        ray Dθ v ⟨h0.trans hv1, hv2⟩⟩ (mem_insert _ _)
  have it : ∀ i : ℕ, Def Y x (2 ^ i * s) 0 ∧ Def Y x (2 ^ i * s') 0 ∧ Lands (dyr Y) x (2 ^ i * s)
      ((f x)^[i] z) ∧ Lands (dyr Y) x (2 ^ i * s') ((f x)^[i] z') := fun i =>
    ⟨by simpa using D.iter i, by simpa using D'.iter i, lands_iter D l i, lands_iter D' l' i⟩
  -- the branch number `i`
  have key : ∀ i : ℕ, ∃ p : ℂ → ℂ, DifferentiableOn ℂ p O ∧ MapsTo p O O ∧ (∀ w ∈ O, f x (p w) =
      w) ∧ p ((f x)^[i + 1] z) = (f x)^[i] z ∧ p ((f x)^[i + 1] z') = (f x)^[i] z' := fun i => by
    obtain ⟨d, d', q, q'⟩ := it i
    obtain ⟨m, ⟨k, h1, h2⟩, ⟨k', h3, h4⟩⟩ := hs i
    obtain ⟨p, p1, p2, p3⟩ := two_branch hY h0 hg hc hT hT' (d.add k) (d'.add k') h1 h2 h3 h4
    have p3 : ∀ u : ℝ, 0 < u → 2 * u ≤ T → p (f x (dyr Y x (2 ^ i * s) u)) = dyr Y x (2 ^ i * s)
        u ∧ p (f x (dyr Y x (2 ^ i * s') u)) = dyr Y x (2 ^ i * s') u := fun u hu hu' => by
      have := p3 u hu hu'
      rwa [dyr_add d le_rfl hu, dyr_add d' le_rfl hu] at this
    have hWT : W ⊆ {w | Gr x w ≤ T} := fun w hw => (le_of_lt (show Gr x w < T from hw) : Gr x w ≤ T)
    have pc : ∀ w ∈ W, ContinuousAt p w := fun w hw => p1.continuousAt (mem_of_superset
        (hW.mem_nhds hw) hWT)
    have hfp : ∀ w ∈ W, f x (p w) = w := fun w hw => by rw [f, p2 w (hWT hw), sub_add_cancel]
    have hG : ∀ w ∈ W, 2 * Gr x (p w) = Gr x w := fun w hw => by rw [← Gr_f, hfp w hw]
    have hxW : x ∉ W := fun h => by
      have h5 : Gr x x < T := h
      have h6 := top_gr hY (c := x) (θ := a) (t := g) (by linarith); rw [hc] at h6; linarith
    have pd : DifferentiableOn ℂ p W := fun w hw => by
      refine (Btt.an_sqrt (p := fun w => w - x) (h := p) (by fun_prop) (pc w hw) ?_ fun h => hxW
          ?_).differentiableAt.differentiableWithinAt
      · filter_upwards [hW.mem_nhds hw] with w hw using p2 w (hWT hw)
      · have h5 := p2 w (hWT hw)
        rw [h, zero_pow two_ne_zero] at h5
        rwa [← sub_eq_zero.1 h5.symm]
    have lim : ∀ {θ w}, Def Y x θ 0 → Lands (dyr Y) x θ w → (∀ u : ℝ, 0 < u → 2 * u ≤ T → p (f x
        (dyr Y x θ u)) = dyr Y x θ u) → p (f x w) = w := fun {θ w} Dθ hl h => by
      have h5 : f x w ∈ W := by change Gr x (f x w) < T; rw [Gr_f, gr0 Dθ hl, mul_zero]; exact hT0
      have h6 : Tendsto (fun u => p (f x (dyr Y x θ u))) (𝓝[>] 0) (𝓝 (p (f x w))) :=
          (pc _ h5).tendsto.comp (((f_cont x).tendsto w).comp hl)
      refine tendsto_nhds_unique h6 (hl.congr' ?_)
      filter_upwards [ev] with u hu using (h u hu.1 (by linarith [hu.2])).symm
    refine ⟨p, pd.mono hOW, mapsTo_iff_image_subset.2 (glue (hOc.image p fun w hw => (pc w (hOW
        hw)).continuousWithinAt) ?_ ?_), fun w hw => hfp w (hOW hw), ?_, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      have h5 := hG w (hOW hw); have h6 : Gr x w < T := hOW hw; have h7 := Gr_nonneg x w
      change Gr x (p w) < T; linarith
    · have hu : 0 < T / 4 := by linarith
      refine ⟨dyr Y x (2 ^ i * s) (T / 4), ⟨f x (dyr Y x (2 ^ i * s) (T / 4)), ?_,
          (p3 _ hu (by linarith)).1⟩, ray d _ ⟨hu, by linarith⟩⟩
      rw [dyr_step d le_rfl hu]
      exact ray (by simpa using d.map) _ ⟨by linarith, by linarith⟩
    · rw [Function.iterate_succ_apply']; exact lim d q fun u hu hu' => (p3 u hu hu').1
    · rw [Function.iterate_succ_apply']; exact lim d' q' fun u hu hu' => (p3 u hu hu').2
  -- the composition
  have comp : ∀ j : ℕ, ∃ q : ℂ → ℂ, DifferentiableOn ℂ q O ∧ MapsTo q O O ∧ (∀ w ∈ O, (f x)^[j]
      (q w) = w) ∧ q ((f x)^[j] z) = z ∧ q ((f x)^[j] z') = z' := fun j => by
    induction j with
    | zero => exact ⟨id, differentiableOn_id, mapsTo_id _, fun _ _ => rfl, rfl, rfl⟩
    | succ j ih =>
      obtain ⟨q, q1, q2, q3, q4, q5⟩ := ih
      obtain ⟨p, p1, p2, p3, p4, p5⟩ := key j
      refine ⟨q ∘ p, q1.comp p1 p2, q2.comp p2, fun w hw => ?_, by rw [Function.comp_apply, p4,
          q4], by rw [Function.comp_apply, p5, q5]⟩
      rw [Function.comp_apply, Function.iterate_succ_apply', q3 _ (p2 hw), p3 w hw]
  obtain ⟨q, q1, q2, q3, q4, q5⟩ := comp n
  rw [e] at q4; rw [e'] at q5
  have hzO := land D l
  refine contract_unique hOo hOc ((gr_bdd x T).subset fun w hw => (le_of_lt (hOW hw : Gr x w < T)
      : Gr x w ≤ T)) q1 q2 hzO (land D' l') q4 q5 ?_
  have h1 : HasDerivAt q (deriv q z) z := (q1.differentiableAt (hOo.mem_nhds hzO)).hasDerivAt
  have h2 : HasDerivAt (f x)^[n] (deriv (f x)^[n] z) (q z) := by rw [q4]; exact (iter_diff x n
      z).hasDerivAt
  have h3 := (h2.comp z h1).unique ((hasDerivAt_id z).congr_of_eventuallyEq (by
      filter_upwards [hOo.mem_nhds hzO] with w hw using q3 w hw))
  have h4 := congrArg norm h3
  rw [norm_mul, norm_one] at h4
  by_contra! h5
  nlinarith [norm_nonneg (deriv q z)]

end
end MLC.Fbr
