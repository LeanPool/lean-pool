/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PlaneRestA
public import LeanPool.MandelbrotLocalConnectivity.Lemniscate

/-! ## 4. Neighborhoods of a full continuum -/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.PlaneRest
open MLC.Annul MLC.CoverFacts
open MLC.Delay (RiemannMap)

/-- the points of `K` and the points of level less than `r` -/
def Lev (K : Set ℂ) (Θ : ℂ → ℂ) (r : ℝ) : Set ℂ := {z | z ∈ K ∨ ‖Θ z‖ < r}

/-- the same with the boundary -/
def Lev' (K : Set ℂ) (Θ : ℂ → ℂ) (r : ℝ) : Set ℂ := {z | z ∈ K ∨ ‖Θ z‖ ≤ r}

section
variable {K : Set ℂ} {φ Θ : ℂ → ℂ} (X : Ext K φ Θ) (hK : IsCompact K) {r : ℝ} (hr : 1 < r)
include X hK hr

omit hK in
lemma lev_open : IsOpen (Lev K Θ r) :=
  isOpen_iff_mem_nhds.2 fun z hz => by
    by_cases h : z ∈ K
    · filter_upwards [X.near h (sub_pos.2 hr)] with u hu
      by_cases k : u ∈ K
      · exact Or.inl k
      · exact Or.inr (by have := hu k; linarith)
    · filter_upwards [(X.Θ_cont h).norm.eventually_lt continuousAt_const
          (hz.resolve_left h)] with
        u hu using Or.inr hu

omit hr in
lemma lev'_closed : IsClosed (Lev' K Θ r) :=
  by
  rw [← isOpen_compl_iff]
  refine isOpen_iff_mem_nhds.2 fun z hz => ?_
  have hz' : z ∉ K ∧ r < ‖Θ z‖ := by simpa [Lev', not_or] using hz
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hz'.1,
    continuousAt_const.eventually_lt (X.Θ_cont hz'.1).norm hz'.2] with u h1 h2
  exact fun h => h.elim h1 fun h => absurd h2 (not_lt.2 h)

omit hr in
lemma lev'_bdd : Bornology.IsBounded (Lev' K Θ r) := by
  obtain ⟨B, hB⟩ := X.bdd (r + 1)
  refine (hK.isBounded.union (isBounded_closedBall (x := (0 : ℂ)) (r := B))).subset fun z hz => ?_
  by_cases h : z ∈ K
  · exact Or.inl h
  · right; rw [mem_closedBall_zero_iff, ← X.φ_Θ z h]
    exact hB _ (X.Θ_norm z h) (by have := hz.resolve_left h; linarith)

omit X hK hr in
lemma lev_sub : Lev K Θ r ⊆ Lev' K Θ r := fun _ hz => hz.imp_right le_of_lt

lemma lev_closure : closure (Lev K Θ r) = Lev' K Θ r :=
  by
  refine Subset.antisymm (closure_minimal lev_sub (lev'_closed X hK)) fun z hz => ?_
  by_cases h : z ∈ K
  · exact subset_closure (Or.inl h)
  rcases (hz.resolve_left h).lt_or_eq with h1 | h1
  · exact subset_closure (Or.inr h1)
  have hc : Tendsto (fun s : ℝ => φ ((s : ℂ) * Θ z)) (𝓝[<] 1) (𝓝 z) :=
    by
    have h2 : ContinuousAt φ (((1 : ℝ) : ℂ) * Θ z) := by
      rw [ofReal_one, one_mul]; exact
        (X.φ_diff.differentiableAt (Ext.isOpen_ext.mem_nhds (X.Θ_norm z h))).continuousAt
    have h3 :
      Tendsto (fun s : ℝ => φ ((s : ℂ) * Θ z)) (𝓝 1) (𝓝 (φ (((1 : ℝ) : ℂ) * Θ z))) :=
      ContinuousAt.comp (g := φ) (f := fun s : ℝ => (s : ℂ) * Θ z) h2 (by fun_prop)
    rw [ofReal_one, one_mul, X.φ_Θ z h] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hc ?_
  filter_upwards [Ioo_mem_nhdsLT (show r⁻¹ < 1 from inv_lt_one_of_one_lt₀ hr)] with s hs
  have hs0 : 0 < s := (by positivity : (0 : ℝ) < r⁻¹).trans hs.1
  have h4 : ‖(s : ℂ) * Θ z‖ = s * r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le, h1]
  have h5 : 1 < s * r := by have := hs.1; rwa [inv_lt_iff_one_lt_mul₀ (by linarith)] at this
  right; rw [X.Θ_φ _ (by rw [h4]; exact h5), h4]; nlinarith [hs.2]

omit hK in
lemma lev_compl : (Lev K Θ r)ᶜ = φ '' {w | r ≤ ‖w‖} := by
  ext z; constructor
  · intro hz
    have hz' : z ∉ K ∧ r ≤ ‖Θ z‖ := by simpa [Lev, not_or] using hz
    exact ⟨Θ z, hz'.2, X.φ_Θ z hz'.1⟩
  · rintro ⟨w, hw, rfl⟩ h
    have hw : r ≤ ‖w‖ := hw
    rcases h with h | h
    · exact X.φ_notMem w (by linarith) h
    · rw [X.Θ_φ w (by linarith)] at h; linarith

lemma lev_disk (hKc : IsConnected K) : Funnel.IsDisk (Lev K Θ r) :=
  by
  have hr0 : 0 < r := by linarith
  refine ⟨lev_open X hr, ⟨hKc.nonempty.mono fun z hz => Or.inl hz, ?_⟩, ?_⟩
  · set A : Set ℂ := φ '' (ball 0 r ∩ {w | 1 < ‖w‖}) with hA
    have hAc : IsPreconnected A :=
      by
      have h1 : ball 0 r ∩ {w : ℂ | 1 < ‖w‖} = exp '' (Harnack.vstrip (Real.log r)) :=
        by
        ext w; constructor
        · rintro ⟨h1, h2⟩
          have h2 : 1 < ‖w‖ := h2
          have h0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
          refine ⟨log w, ?_, exp_log h0⟩
          change (log w).re ∈ Ioo 0 _
          rw [log_re]
          exact ⟨Real.log_pos h2, Real.log_lt_log (by linarith) (mem_ball_zero_iff.1 h1)⟩
        · rintro ⟨z, hz, rfl⟩
          have hz : z.re ∈ Ioo 0 (Real.log r) := hz
          refine ⟨?_, ?_⟩
          · rw [mem_ball_zero_iff, Complex.norm_exp, ← Real.lt_log_iff_exp_lt hr0];
            exact hz.2
          · change 1 < ‖exp z‖; rw [Complex.norm_exp]; exact Real.one_lt_exp_iff.2 hz.1
      refine IsPreconnected.image ?_ φ (X.φ_diff.continuousOn.mono inter_subset_right)
      rw [h1];
      exact Harnack.convex_vstrip.isPreconnected.image _ continuous_exp.continuousOn
    have hAK : ∀ z, z ∉ K → ‖Θ z‖ < r → z ∈ A := fun z h1 h2 =>
      ⟨Θ z, ⟨mem_ball_zero_iff.2 h2, X.Θ_norm z h1⟩, X.φ_Θ z h1⟩
    obtain ⟨x, hx⟩ : (frontier K).Nonempty :=
      nonempty_frontier_iff.2
        ⟨hKc.nonempty, fun h => NormedSpace.unbounded_univ ℝ ℂ (h ▸ hK.isBounded)⟩
    have hxK : x ∈ K := hK.isClosed.frontier_subset hx
    have hxA : x ∈ closure A :=
      by
      rw [frontier_eq_closure_inter_closure] at hx
      refine mem_closure_iff_nhds.2 fun N hN => ?_
      obtain ⟨u, ⟨hu1, hu2⟩, hu3⟩ :=
        mem_closure_iff_nhds.1 hx.2 _ (inter_mem hN (X.near hxK (sub_pos.2 hr)))
      exact ⟨u, hu1, hAK u hu3 (by have := hu2 hu3; linarith)⟩
    have h2 : IsPreconnected (A ∪ { x }) :=
      hAc.subset_closure subset_union_left
        (union_subset subset_closure (singleton_subset_iff.2 hxA))
    have h3 := h2.union' ⟨x, Or.inr rfl, hxK⟩ hKc.isPreconnected
    convert h3 using 1
    ext z; constructor
    · intro hz
      by_cases h : z ∈ K
      · exact Or.inr h
      · exact Or.inl (Or.inl (hAK z h (hz.resolve_left h)))
    · rintro ((⟨w, ⟨h1, h2⟩, rfl⟩ | rfl) | h)
      · exact Or.inr (by rw [X.Θ_φ w h2]; exact mem_ball_zero_iff.1 h1)
      · exact Or.inl hxK
      · exact Or.inl h
  · rw [lev_compl X hr]
    have h1 : {w : ℂ | r ≤ ‖w‖} = (fun q : ℂ => (r : ℂ) * q) '' {q : ℂ | 1 ≤ ‖q‖} :=
      by
      have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
      ext w; constructor
      · intro hw
        have hw : r ≤ ‖w‖ := hw
        refine ⟨w / r, ?_, mul_div_cancel₀ _ hrc⟩
        change 1 ≤ ‖w / r‖
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le, one_le_div hr0];
        exact hw
      · rintro ⟨q, hq, rfl⟩
        have hq : 1 ≤ ‖q‖ := hq
        change r ≤ ‖(r : ℂ) * q‖
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]; nlinarith
    refine
      IsPreconnected.image ?_ φ
        (X.φ_diff.continuousOn.mono fun w (hw : r ≤ ‖w‖) => (by linarith : 1 < ‖w‖))
    rw [h1]; exact out_conn.image _ (by fun_prop)

lemma lev_frontier : frontier (Lev K Θ r) = φ '' sphere 0 r :=
  by
  rw [(lev_open X hr).frontier_eq, lev_closure X hK hr]
  ext z; constructor
  · rintro ⟨h1, h2⟩
    have hz' : z ∉ K ∧ r ≤ ‖Θ z‖ := by simpa [Lev, not_or] using h2
    refine ⟨Θ z, ?_, X.φ_Θ z hz'.1⟩
    rw [mem_sphere_zero_iff_norm]
    exact le_antisymm (h1.resolve_left hz'.1) hz'.2
  · rintro ⟨w, hw, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hw
    have h1 : 1 < ‖w‖ := by rw [hw]; exact hr
    refine ⟨Or.inr (by rw [X.Θ_φ w h1, hw]), fun h => ?_⟩
    rcases h with h | h
    · exact X.φ_notMem w h1 h
    · rw [X.Θ_φ w h1, hw] at h; exact lt_irrefl _ h

lemma lev_jordan : JordanBdry (Lev K Θ r) :=
  by
  have hr0 : 0 < r := by linarith
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hn : ∀ u : sphere (0 : ℂ) 1, ‖(r : ℂ) * u‖ = r := fun u => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      mem_sphere_zero_iff_norm.1 u.property, mul_one]
  refine ⟨fun u => φ (r * u), ?_, fun u v h => ?_, ?_⟩
  · exact
      X.φ_diff.continuousOn.comp_continuous (by fun_prop) fun u =>
        (by rw [hn]; exact hr : 1 < ‖(r : ℂ) * u‖)
  · have :=
      X.inj (show 1 < ‖(r : ℂ) * u‖ by rw [hn]; exact hr)
        (show 1 < ‖(r : ℂ) * v‖ by rw [hn]; exact hr) h
    exact Subtype.ext (mul_left_cancel₀ hrc this)
  · rw [lev_frontier X hK hr]
    ext z; constructor
    · rintro ⟨u, rfl⟩; exact ⟨_, mem_sphere_zero_iff_norm.2 (hn u), rfl⟩
    · rintro ⟨w, hw, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hw
      exact
        ⟨⟨w / r, by
            rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real,
              Real.norm_of_nonneg hr0.le, hw, div_self hr0.ne']⟩,
          by beta_reduce; rw [mul_div_cancel₀ _ hrc]⟩

end

private lemma norm_at_frontier {K : Set ℂ} {φ Θ : ℂ → ℂ} (X : Ext K φ Θ)
    (hK : IsCompact K) {r : ℝ} (hr : 1 < r) :
    ∀ z ∈ frontier (Lev K Θ r), z ∉ K ∧ ‖Θ z‖ = r := by
  intro z hz
  rw [lev_frontier X hK hr] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  rw [mem_sphere_zero_iff_norm] at hw
  have h3 : 1 < ‖w‖ := hw.symm ▸ hr
  exact ⟨X.φ_notMem w h3, by rw [X.Θ_φ w h3, hw]⟩

private lemma norm_scale_unit (r : ℝ) (w : ℂ) (hr : 0 ≤ r) (hw : w ≠ 0) :
    ‖(r : ℂ) * (w / ‖w‖)‖ = r := by
  rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr,
        norm_norm, div_self (norm_ne_zero_iff.2 hw), mul_one]
private lemma scale_unit_and_normalize (s : ℝ) (e : ℂ) (hs : 0 < s) (he : ‖e‖ = 1) :
    ‖(s : ℂ) * e‖ = s ∧ ((s : ℂ) * e) / ((‖(s : ℂ) * e‖ : ℝ) : ℂ) = e := by
  have h3 : ‖(s : ℂ) * e‖ = s := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le,
      he, mul_one]
  exact ⟨h3, by rw [h3, mul_div_cancel_left₀ _ (by exact_mod_cast hs.ne')]⟩
private lemma rescale_unit (w : ℂ) (hw : w ≠ 0) : (‖w‖ : ℂ) * (w / ‖w‖) = w :=
  mul_div_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.2 hw)

private lemma norm_div_norm_complex (w : ℂ) (hw : w ≠ 0) : ‖w / (‖w‖ : ℂ)‖ = 1 := by
  have heq := norm_scale_unit 1 w zero_le_one hw
  rwa [ofReal_one, one_mul] at heq

private lemma exists_chart_radius (β : OpenPartialHomeomorph ℂ ℂ) {E : Set ℂ}
    (hE : IsCompact E) (hD : E ⊆ β.target) :
    ∃ R > 0, E ⊆ β '' ball 0 R := by
  obtain ⟨R, hR⟩ := (hE.image_of_continuousOn
    (β.continuousOn_symm.mono hD)).isBounded.exists_norm_le
  refine ⟨|R| + 1, by positivity, fun z hz => ⟨β.symm z, ?_, β.right_inv (hD hz)⟩⟩
  rw [mem_ball_zero_iff]
  linarith only [hR _ (mem_image_of_mem _ hz), le_abs_self R]

private lemma lev_subset_of_far {K O : Set ℂ} {φ Θ : ℂ → ℂ} (X : Ext K φ Θ)
    (hKO : K ⊆ O) {r : ℝ} (hfar : ∀ w, 1 < ‖w‖ → ‖w‖ < r → φ w ∈ O) :
    Lev K Θ r ⊆ O := by
  intro z hz
  by_cases h : z ∈ K
  · exact hKO h
  · rw [← X.φ_Θ z h]
    exact hfar _ (X.Θ_norm z h) (hz.resolve_left h)

private lemma collapse_singleton {O : Set ℂ} {x : ℂ} (hO : IsOpen O) (hKO : {x} ⊆ O) :
    ∃ β R collapse expand, Pseudo.Collapse {x} O x β R collapse expand := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO x (hKO rfl)
  refine ⟨OpenPartialHomeomorph.univBall x ε, 1, id, id, by simp,
      by rw [OpenPartialHomeomorph.univBall_target x hε]; exact hb, by simp, rfl,
      one_pos, ?_, continuousOn_id, fun _ h => h,
    continuousOn_id, fun _ h => h, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
        fun _ _ => rfl, fun U h hx => ⟨U, h, by simpa using hx, fun _ h _ => h⟩,
        fun U h hx => ⟨U, h, by simpa using hx, fun _ h _ => h⟩⟩
  rintro _ rfl; exact ⟨0, by simp, by simp⟩

/-- **`Pseudo.CollapseFact`** from the Riemann mapping theorem and Carathéodory's theorem -/
theorem collapseFact (hRM : Ident.RiemannMapping) (hC : Caratheodory) : Pseudo.CollapseFact := by
  classical
  intro K O x hK hKc hKf hx hO hKO
  rcases K.subsingleton_or_nontrivial with hs | hKn
  · obtain rfl : K = {x} := hs.eq_singleton_of_mem hx
    exact collapse_singleton hO hKO
  obtain ⟨φ, Θ, X⟩ := extRiemann hRM K hK hKc hKf hKn
  obtain ⟨ρ, hρ, hfar⟩ := X.far hO hKO
  set r₁ := Real.exp (ρ / 2) with hr₁
  have h1 : 1 < r₁ := Real.one_lt_exp_iff.2 (by linarith)
  have h2 : r₁ < Real.exp ρ := Real.exp_lt_exp.2 (by linarith)
  have h2' : 1 < Real.exp ρ := h1.trans h2
  have h10 : 0 < r₁ := by linarith
  have hd0 : 0 < r₁ - 1 := by linarith
  have hrc : (r₁ : ℂ) ≠ 0 := by exact_mod_cast h10.ne'
  -- the disk
  have hKV : ∀ r, K ⊆ Lev K Θ r := fun r z hz => Or.inl hz
  obtain ⟨β, β1, β2, β3⟩ := diskChart hRM _ (lev_disk X hK h2' hKc) ((lev'_bdd X hK).subset
      lev_sub) x (hKV _ hx)
  have hD : Lev' K Θ r₁ ⊆ Lev K Θ (Real.exp ρ) := fun z hz => hz.imp_right fun h => h.trans_lt h2
  have hDc : IsCompact (Lev' K Θ r₁) := isCompact_of_isClosed_isBounded (lev'_closed X hK)
      (lev'_bdd X hK)
  obtain ⟨R, hR0, hR⟩ := exists_chart_radius β hDc (β2 ▸ hD)
  -- the Riemann map of the smaller disk
  obtain ⟨vo, vc, vf⟩ := lev_disk X hK h1 hKc
  obtain ⟨G, g1, g2, g3, g4, g5, g6, g7⟩ := exists_ext' hRM hC vo vc.isPreconnected
    ((lev'_bdd X hK).subset lev_sub) vf (lev_jordan X hK h1) (hKV r₁ hx)
  rw [lev_closure X hK h1] at g7
  rw [lev_frontier X hK h1] at g6
  set H := invFunOn G (closedBall 0 1) with hH
  have hHc : ContinuousOn H (Lev' K Θ r₁) := by
    rw [← g7]
    exact cont_inv (isCompact_closedBall _ _) g1 g2
  have hHm : ∀ z ∈ Lev' K Θ r₁, H z ∈ closedBall (0 : ℂ) 1 ∧ G (H z) = z := fun z hz => by
    rw [← g7] at hz; exact ⟨invFunOn_mem hz, invFunOn_eq hz⟩
  have hHG : ∀ u ∈ closedBall (0 : ℂ) 1, H (G u) = u := fun u hu => g2.leftInvOn_invFunOn hu
  have h00 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  have hφc := X.φ_diff.continuousOn
  -- the circles
  have ca : ∀ w : ℂ, ‖w‖ = r₁ → φ w ∈ Lev' K Θ r₁ ∧ ‖H (φ w)‖ = 1 := fun w hw => by
    obtain ⟨u, hu, he⟩ : φ w ∈ G '' sphere 0 1 := g6 ▸ ⟨w, mem_sphere_zero_iff_norm.2 hw, rfl⟩
    exact ⟨Or.inr (by rw [X.Θ_φ w (by rw [hw]; exact h1), hw]),
      by rw [← he, hHG u (sphere_subset_closedBall hu)]; exact mem_sphere_zero_iff_norm.1 hu⟩
  have cb : ∀ u : ℂ, ‖u‖ = 1 → G u ∉ K ∧ ‖Θ (G u)‖ = r₁ := fun u hu => by
    obtain ⟨w, hw, he⟩ : G u ∈ φ '' sphere 0 r₁ := g6 ▸ ⟨u, mem_sphere_zero_iff_norm.2 hu, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hw
    have h3 : 1 < ‖w‖ := by rw [hw]; exact h1
    rw [← he]; exact ⟨X.φ_notMem w h3, by rw [X.Θ_φ w h3, hw]⟩
  have inV : ∀ u ∈ closedBall (0 : ℂ) 1, (G u ∈ Lev K Θ r₁ ↔ ‖u‖ < 1) := fun u hu => by
    rw [← g5]; constructor
    · rintro ⟨v, hv, he⟩; rw [← g2 (ball_subset_closedBall hv) hu he]; exact mem_ball_zero_iff.1 hv
    · exact fun h => mem_image_of_mem G (mem_ball_zero_iff.2 h)
  let sc : ℂ → ℝ := fun z => (‖Θ z‖ - 1) / (r₁ - 1)
  let F₁ : ℂ → ℂ := fun z => (sc z : ℂ) * H (φ (r₁ * (Θ z / ‖Θ z‖)))
  let F₂ : ℂ → ℂ := fun z => ((1 + ‖H z‖ * (r₁ - 1) : ℝ) : ℂ) * (Θ (G (H z / ‖H z‖)) / r₁)
  have Θ0 : ∀ z, z ∉ K → Θ z ≠ 0 := fun z hz => norm_pos_iff.1 (one_pos.trans (X.Θ_norm z hz))
  have sc0 : ∀ z, z ∉ K → 0 < sc z := fun z hz => div_pos (by linarith [X.Θ_norm z hz]) hd0
  have F1n : ∀ z, z ∉ K → ‖F₁ z‖ = sc z := fun z hz =>
    (scale_unit_and_normalize _ _ (sc0 z hz)
      (ca _ (norm_scale_unit r₁ _ h10.le (Θ0 z hz))).2).1
  have sc1 : ∀ z, z ∈ Lev' K Θ r₁ → z ∉ K → sc z ≤ 1 := fun z hz hzK => (div_le_one hd0).2 (by
      linarith [hz.resolve_left hzK])
  have F1m : ∀ z ∈ Lev' K Θ r₁, z ∉ K → F₁ z ∈ closedBall (0 : ℂ) 1 := fun z hz hzK =>
      by rw [mem_closedBall_zero_iff, F1n z hzK]; exact sc1 z hz hzK
  have H0 : ∀ z ∈ Lev' K Θ r₁, z ≠ x → H z ≠ 0 := fun z hz hne h => hne (by rw [← (hHm z hz).2, h,
      g4])
  have F2n : ∀ z ∈ Lev' K Θ r₁, z ≠ x → ‖F₂ z‖ = 1 + ‖H z‖ * (r₁ - 1) := fun z hz hne => by
    refine (scale_unit_and_normalize _ _ (by positivity) ?_).1
    rw [norm_div, (cb _ (norm_div_norm_complex _ (H0 z hz hne))).2, Complex.norm_real,
      Real.norm_of_nonneg h10.le, div_self h10.ne']
  have F2g : ∀ z ∈ Lev' K Θ r₁, z ≠ x → 1 < ‖F₂ z‖ := fun z hz hne => by
    rw [F2n z hz hne]; have := mul_pos (norm_pos_iff.2 (H0 z hz hne)) hd0; linarith
  -- they are inverse to each other
  have inv1 : ∀ z ∈ Lev' K Θ r₁, z ∉ K → φ (F₂ (G (F₁ z))) = z := fun z hz hzK => by
    have e0 := norm_scale_unit r₁ _ h10.le (Θ0 z hzK)
    obtain ⟨c1, c2⟩ := ca _ e0
    have e1 : H (G (F₁ z)) = F₁ z := hHG _ (F1m z hz hzK)
    have e2 : F₁ z / ((‖F₁ z‖ : ℝ) : ℂ) = H (φ (r₁ * (Θ z / ‖Θ z‖))) :=
      (scale_unit_and_normalize _ _ (sc0 z hzK) c2).2
    have e3 : F₂ (G (F₁ z)) = Θ z := by
      change ((1 + ‖H (G (F₁ z))‖ * (r₁ - 1) : ℝ) : ℂ) * (Θ (G (H (G (F₁ z)) / ((‖H (G (F₁ z))‖ :
          ℝ) : ℂ))) / r₁) = Θ z
      rw [e1, e2, (hHm _ c1).2, X.Θ_φ _ (by rw [e0]; exact h1), F1n z hzK, mul_div_cancel_left₀ _
          hrc, div_mul_cancel₀ _ hd0.ne', add_sub_cancel]
      exact rescale_unit _ (Θ0 z hzK)
    rw [e3, X.φ_Θ z hzK]
  have inv2 : ∀ z ∈ Lev' K Θ r₁, z ≠ x → G (F₁ (φ (F₂ z))) = z := fun z hz hne => by
    have h3 := F2g z hz hne
    have h4 := H0 z hz hne
    obtain ⟨c1, c2⟩ := cb _ (norm_div_norm_complex _ h4)
    have e4 : ‖Θ (G (H z / ‖H z‖)) / (r₁ : ℂ)‖ = 1 := by rw [norm_div, c2, Complex.norm_real,
        Real.norm_of_nonneg h10.le, div_self h10.ne']
    have e5 : F₂ z / ((‖F₂ z‖ : ℝ) : ℂ) = Θ (G (H z / ‖H z‖)) / r₁ :=
      (scale_unit_and_normalize _ _ (by positivity) e4).2
    have e6 : F₁ (φ (F₂ z)) = H z := by
      change (((‖Θ (φ (F₂ z))‖ - 1) / (r₁ - 1) : ℝ) : ℂ) * H (φ (r₁ * (Θ (φ (F₂ z))
          / ((‖Θ (φ (F₂ z))‖ : ℝ) : ℂ)))) = H z
      rw [X.Θ_φ _ h3, e5, mul_div_cancel₀ _ hrc, X.φ_Θ _ c1, hHG _ (by rw
          [mem_closedBall_zero_iff, norm_div_norm_complex _ h4]), F2n z hz hne, add_sub_cancel_left,
          mul_div_cancel_right₀ _ hd0.ne']
      exact rescale_unit _ h4
    rw [e6, (hHm z hz).2]
  -- the boundary is fixed
  have bd1 : ∀ z, z ∉ K → ‖Θ z‖ = r₁ → G (F₁ z) = z := fun z hz h => by
    change G ((((‖Θ z‖ - 1) / (r₁ - 1) : ℝ) : ℂ) * H (φ (r₁ * (Θ z / ‖Θ z‖)))) = z
    rw [h, div_self hd0.ne', ofReal_one, one_mul, mul_div_cancel₀ _ hrc, X.φ_Θ z hz,
        (hHm z (Or.inr h.le)).2]
  have bd2 : ∀ z, z ∉ K → ‖Θ z‖ = r₁ → φ (F₂ z) = z :=
    fun z hz h => by have := inv1 z (Or.inr h.le) hz; rwa [bd1 z hz h] at this
  have fr := norm_at_frontier X hK h1
  have F1c : ContinuousOn (fun z => G (F₁ z)) (Kᶜ ∩ Lev' K Θ r₁) := by
    have k0 : ContinuousOn Θ (Kᶜ ∩ Lev' K Θ r₁) := X.Θ_contOn.mono inter_subset_left
    have k1 : ContinuousOn (fun z => (r₁ : ℂ) * (Θ z / ‖Θ z‖)) (Kᶜ ∩ Lev' K Θ r₁) :=
      continuousOn_const.mul (k0.div (continuous_ofReal.comp_continuousOn k0.norm)
          fun z hz => by exact_mod_cast norm_ne_zero_iff.2 (Θ0 z hz.1))
    have k2 := hφc.comp k1 fun z hz => (by
      rw [norm_scale_unit r₁ _ h10.le (Θ0 z hz.1)]
      exact h1 : 1 < ‖(r₁ : ℂ) * (Θ z / ‖Θ z‖)‖)
    have k3 := hHc.comp k2 fun z hz => (ca _ (norm_scale_unit r₁ _ h10.le (Θ0 z hz.1))).1
    exact g1.comp ((continuous_ofReal.comp_continuousOn ((k0.norm.sub
        continuousOn_const).div_const _)).mul k3) fun z hz => F1m z hz.2 hz.1
  have F2c : ContinuousOn (fun z => φ (F₂ z)) ({x}ᶜ ∩ Lev' K Θ r₁) := by
    have k0 : ContinuousOn H ({x}ᶜ ∩ Lev' K Θ r₁) := hHc.mono inter_subset_right
    have k1 : ContinuousOn (fun z => H z / (‖H z‖ : ℂ)) ({x}ᶜ ∩ Lev' K Θ r₁) :=
      k0.div (continuous_ofReal.comp_continuousOn k0.norm) fun z hz => by
          exact_mod_cast norm_ne_zero_iff.2 (H0 z hz.2 hz.1)
    have k2 := g1.comp k1 fun z hz => by
      rw [mem_closedBall_zero_iff, norm_div_norm_complex _ (H0 z hz.2 hz.1)]
    have k3 := X.Θ_contOn.comp k2 fun z hz => (cb _ (norm_div_norm_complex _ (H0 z hz.2 hz.1))).1
    exact hφc.comp ((continuous_ofReal.comp_continuousOn (continuousOn_const.add (k0.norm.mul
        continuousOn_const))).mul (k3.div_const _)) fun z hz => F2g z hz.2 hz.1
  let π₁ : ℂ → ℂ := fun z => if z ∈ Lev K Θ r₁ then G (F₁ z) else z
  let σ₁ : ℂ → ℂ := fun z => if z ∈ Lev K Θ r₁ then φ (F₂ z) else z
  have p1 z (hz : z ∈ Lev K Θ r₁) : π₁ z = G (F₁ z) := ite_eq_left hz
  have p2 z (hz : z ∉ Lev K Θ r₁) : π₁ z = z := ite_eq_right hz
  have s1 z (hz : z ∈ Lev K Θ r₁) : σ₁ z = φ (F₂ z) := ite_eq_left hz
  have s2 z (hz : z ∉ Lev K Θ r₁) : σ₁ z = z := ite_eq_right hz
  have hcl : closure {z | z ∈ Lev K Θ r₁} = Lev' K Θ r₁ := lev_closure X hK h1
  have sc2 : ∀ z ∈ Lev K Θ r₁, z ∉ K → sc z < 1 := fun z hz hzK => (div_lt_one hd0).2 (by
      linarith [hz.resolve_left hzK])
  have pm : ∀ z ∈ Lev K Θ r₁, z ∉ K → G (F₁ z) ∈ Lev K Θ r₁ := fun z hz hzK => (inV _ (F1m z
      (lev_sub hz) hzK)).2 (by rw [F1n z hzK]; exact sc2 z hz hzK)
  have sm : ∀ z ∈ Lev K Θ r₁, z ≠ x → φ (F₂ z) ∈ Lev K Θ r₁ := fun z hz hne => by
    have hz' := lev_sub hz
    have h3 : ‖H z‖ < 1 := (inV _ (hHm z hz').1).1 (by rw [(hHm z hz').2]; exact hz)
    exact Or.inr (by rw [X.Θ_φ _ (F2g z hz' hne), F2n z hz' hne]; nlinarith)
  have hT : β.target ⊆ O := β2 ▸ lev_subset_of_far X hKO hfar
  refine ⟨β, R, π₁, σ₁, β1, hT, β3, hx, hR0, fun z hz => hR (Or.inl hz), ?_, fun z hz h => ?_, ?_,
      fun z hz h => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_,
    fun U hU hxU => ?_, fun U hU hKU => ?_⟩
  · refine ContinuousOn.if (p := fun z => z ∈ Lev K Θ r₁) (fun z hz => ?_) (by rw [hcl]; exact
      F1c) continuousOn_id
    exact bd1 z (fr z hz.2).1 (fr z hz.2).2
  · by_cases hV : z ∈ Lev K Θ r₁
    · rw [p1 z hV, ← g4] at h
      have h3 := g2 (F1m z (lev_sub hV) hz) h00 h
      have h4 := F1n z hz
      rw [h3, norm_zero] at h4; exact (sc0 z hz).ne h4
    · rw [p2 z hV] at h; exact hz (h ▸ hx)
  · refine ContinuousOn.if (p := fun z => z ∈ Lev K Θ r₁) (fun z hz => ?_) (by rw [hcl]; exact
      F2c) continuousOn_id
    exact bd2 z (fr z hz.2).1 (fr z hz.2).2
  · by_cases hV : z ∈ Lev K Θ r₁
    · rw [s1 z hV] at h; exact X.φ_notMem _ (F2g z (lev_sub hV) hz) h
    · rw [s2 z hV] at h; exact hV (Or.inl h)
  · by_cases hV : z ∈ Lev K Θ r₁
    · rw [p1 z hV, s1 _ (pm z hV hz)]; exact inv1 z (lev_sub hV) hz
    · rw [p2 z hV, s2 z hV]
  · by_cases hV : z ∈ Lev K Θ r₁
    · rw [s1 z hV, p1 _ (sm z hV hz)]; exact inv2 z (lev_sub hV) hz
    · rw [s2 z hV, p2 z hV]
  · exact p2 z fun h => hz (image_mono ball_subset_closedBall (hR (lev_sub h)))
  · exact s2 z fun h => hz (image_mono ball_subset_closedBall (hR (lev_sub h)))
  · obtain ⟨ε, hε, hb⟩ : ∃ ε > 0, ∀ u ∈ closedBall (0 : ℂ) 1, ‖u‖ < ε → G u ∈ U := by
      have := g1 0 h00 (hU.mem_nhds (by rw [g4]; exact hxU))
      obtain ⟨ε, hε, h⟩ := Metric.mem_nhdsWithin_iff.1 this
      exact ⟨ε, hε, fun u hu h' => h ⟨mem_ball_zero_iff.2 h', hu⟩⟩
    have hm0 : 0 < min ε 1 := lt_min hε one_pos
    refine ⟨Lev K Θ (1 + min ε 1 * (r₁ - 1)), lev_open X (by have := mul_pos hm0 hd0; linarith),
      hKV _ , fun w hw hwK => ?_⟩
    have h3 := hw.resolve_left hwK
    have h4 : w ∈ Lev K Θ r₁ := Or.inr (h3.trans_le (by nlinarith [min_le_right ε 1]))
    rw [p1 w h4]
    refine hb _ (F1m w (lev_sub h4) hwK) ?_
    rw [F1n w hwK]
    exact lt_of_lt_of_le ((div_lt_iff₀ hd0).2 (by linarith)) (min_le_left _ _)
  · obtain ⟨ρ', hρ', hf⟩ := X.far hU hKU
    have he : 0 < Real.exp ρ' - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 hρ')
    set η := min 1 ((Real.exp ρ' - 1) / (r₁ - 1)) with hη
    have hη0 : 0 < η := lt_min one_pos (div_pos he hd0)
    have hsub : ball (0 : ℂ) η ⊆ ball 0 1 := ball_subset_ball (min_le_left _ _)
    refine ⟨G '' ball 0 η, inj_open g3 (g2.mono ball_subset_closedBall) hsub isOpen_ball, ⟨0,
        mem_ball_self hη0, g4⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩ hne
    have hu' := ball_subset_closedBall (hsub hu)
    have hV := (inV u hu').2 (mem_ball_zero_iff.1 (hsub hu))
    rw [s1 _ hV]
    refine hf _ (F2g _ (lev_sub hV) hne) ?_
    rw [F2n _ (lev_sub hV) hne, hHG u hu']
    have h3 : ‖u‖ < (Real.exp ρ' - 1) / (r₁ - 1) := (mem_ball_zero_iff.1 hu).trans_le
        (min_le_right _ _)
    rw [lt_div_iff₀ hd0] at h3; linarith

end MLC.PlaneRest
