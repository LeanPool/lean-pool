/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Centers
public import LeanPool.MandelbrotLocalConnectivity.Lemniscate
public import LeanPool.MandelbrotLocalConnectivity.Loop

/-! ## 8. Components of the interior of the filled Julia set -/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real ComplexConjugate

namespace MLC.CoverFacts
open MLC.FinOrb MLC.Delay MLC.Centers

lemma f_cont (c : ℂ) : Continuous (f c) := (differentiable_f c).continuous

lemma iter_cont (c : ℂ) (j : ℕ) : Continuous (f c)^[j] := (f_cont c).iterate j

lemma iter_diff (c : ℂ) (j : ℕ) : Differentiable ℂ (f c)^[j] := (differentiable_f c).iterate j

lemma f_eq_iff {c u v : ℂ} : f c u = f c v ↔ u = v ∨ u = -v := by
  unfold f; rw [add_left_inj, sq_eq_sq_iff_eq_or_eq_neg]

lemma f_open (c : ℂ) : IsOpenMap (f c) := by
  have ha : AnalyticOnNhd ℂ (f c) univ := fun z _ => by unfold f; fun_prop
  rcases ha.is_constant_or_isOpen isPreconnected_univ with ⟨w, hw⟩ | h
  · exfalso
    have h0 := hw 0 (mem_univ _); have h1 := hw 1 (mem_univ _)
    rw [← h0] at h1; simp [f] at h1
  · exact fun s hs => h s (subset_univ _) hs

lemma Lp_near (c z : ℂ) : |Lp z - Gr c z| ≤ Real.log (1 + ‖c‖) := by
  have := dist_le_of_le_geometric_two_of_tendsto₀ (Gr_dist c z) (Gr_tendsto c z)
  simpa [Real.dist_eq] using this

lemma Lp_le (c z : ℂ) : Lp z ≤ Gr c z + Real.log (1 + ‖c‖) := by
  linarith [(abs_le.1 (Lp_near c z)).2]

lemma norm_le_exp_Lp (z : ℂ) : ‖z‖ ≤ Real.exp (Lp z) := by
  rw [Lp, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]; exact le_max_right _ _

lemma Lp_le_of {z : ℂ} {M : ℝ} (hM : 0 ≤ M) (h : ‖z‖ ≤ Real.exp M) : Lp z ≤ M := by
  rw [Lp, Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact max_le (Real.one_le_exp hM) h

lemma log_c_nonneg (c : ℂ) : 0 ≤ Real.log (1 + ‖c‖) := Real.log_nonneg (by linarith [norm_nonneg c])

/-- if `2^j G ≤ 2^j M + C` for infinitely many `j`, then `G ≤ M` -/
lemma le_of_pow {G M C : ℝ} {b : ℕ} (hb : 0 < b)
    (h : ∀ j : ℕ, 2 ^ (b * j) * G ≤ 2 ^ (b * j) * M + C) : G ≤ M :=
  by
  by_contra! hlt
  obtain ⟨j, hj⟩ :=
    pow_unbounded_of_one_lt (C / (G - M)) (one_lt_pow₀ (one_lt_two (α := ℝ)) hb.ne')
  rw [← pow_mul, div_lt_iff₀ (by linarith)] at hj
  have := h j; nlinarith

lemma Gr_zero_of {c z : ℂ} {b : ℕ} (hb : 0 < b) {B : ℝ}
    (h : ∀ j : ℕ, ‖(f c)^[b * j] z‖ ≤ B) : Gr c z = 0 :=
  by
  refine
    le_antisymm (le_of_pow hb (C := Real.log (max 1 B) + Real.log (1 + ‖c‖)) fun j => ?_)
      (Gr_nonneg c z)
  rw [← Gr_iter, mul_zero, zero_add]
  refine
    (Gr_le _ _).trans (add_le_add_left (Lp_le_of (Real.log_nonneg (le_max_left _ _)) ?_) _)
  rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))];
  exact (h j).trans (le_max_right _ _)

/-- **The maximum principle for `G_c`** -/
lemma Gr_max {c : ℂ} {D : Set ℂ} (hD : Bornology.IsBounded D) {M : ℝ}
    (h : ∀ z ∈ frontier D, Gr c z ≤ M) {z : ℂ} (hz : z ∈ closure D) (hM : 0 ≤ M) :
    Gr c z ≤ M :=
  by
  refine
    le_of_pow (b := 1) one_pos (C := Real.log (1 + ‖c‖) + Real.log (1 + ‖c‖)) fun j => ?_
  rw [one_mul, ← Gr_iter]
  have h0 : 0 ≤ 2 ^ j * M + Real.log (1 + ‖c‖) := by have := log_c_nonneg c; positivity
  have h1 : ‖(f c)^[j] z‖ ≤ Real.exp (2 ^ j * M + Real.log (1 + ‖c‖)) :=
    by
    refine
      Complex.norm_le_of_forall_mem_frontier_norm_le hD (iter_diff c j).diffContOnCl
        (fun w hw => ?_) hz
    refine (norm_le_exp_Lp _).trans (Real.exp_le_exp.2 ((Lp_le c _).trans ?_))
    rw [Gr_iter]; have := h w hw; gcongr
  have := (Gr_le c _).trans (add_le_add_left (Lp_le_of h0 h1) _)
  linarith

/--
an open set that contains the closure of every bounded open set with boundary in a compact subset
has simply connected components
-/
lemma hull_of {S : Set ℂ}
    (hS :
      ∀ K ⊆ S,
        IsCompact K →
          ∀ D,
            IsOpen D → D.Nonempty → Bornology.IsBounded D → frontier D ⊆ K → closure D ⊆ S)
    (x : ℂ) :
    ∀ K ⊆ connectedComponentIn S x,
      IsCompact K →
        ∀ u ∉ K,
          Bornology.IsBounded (connectedComponentIn Kᶜ u) → u ∈ connectedComponentIn S x :=
  by
  intro K hKU hK u hu hb
  set D := connectedComponentIn Kᶜ u with hD
  have huD : u ∈ D := mem_connectedComponentIn hu
  have hfr : frontier D ⊆ K := frontier_comp_subset hK.isClosed u
  have hDn : D ≠ univ := fun h => NormedSpace.unbounded_univ ℝ ℂ (h ▸ hb)
  obtain ⟨v, hv⟩ : (frontier D).Nonempty := nonempty_frontier_iff.2 ⟨⟨u, huD⟩, hDn⟩
  have hle :=
    hS K (hKU.trans (connectedComponentIn_subset _ _)) hK D
      hK.isClosed.isOpen_compl.connectedComponentIn ⟨u, huD⟩ hb hfr
  have h1 :=
    isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (frontier_subset_closure hv) hle
  rw [← connectedComponentIn_eq (hKU (hfr hv))] at h1
  exact h1 (subset_closure huD)

lemma exists_rm (hRM : Ident.RiemannMapping) {S : Set ℂ} (hSo : IsOpen S)
    (hSb : Bornology.IsBounded S)
    (hS :
      ∀ K ⊆ S,
        IsCompact K →
          ∀ D,
            IsOpen D → D.Nonempty → Bornology.IsBounded D → frontier D ⊆ K → closure D ⊆ S)
    {x w : ℂ} (hw : w ∈ connectedComponentIn S x) :
    ∃ φ, RiemannMap φ (connectedComponentIn S x) w :=
  by
  obtain ⟨ψ, χ, h1, h2, -, h4, h5, h6, h7⟩ :=
    hRM _ hSo.connectedComponentIn isPreconnected_connectedComponentIn
      (fun h =>
        NormedSpace.unbounded_univ ℝ ℂ (h ▸ hSb.subset (connectedComponentIn_subset _ _)))
      (hull_of hS x) w hw
  exact
    ⟨ψ, h1, fun a ha b hb h => by rw [← h5 a ha, h, h5 b hb],
      Subset.antisymm (image_subset_iff.2 h2) fun z hz => ⟨χ z, h4 hz, h6 z hz⟩, h7⟩

lemma intK_bdd (c : ℂ) : Bornology.IsBounded (intK c) :=
  isBounded_closedBall.subset fun z hz =>
    mem_closedBall_zero_iff.2 (norm_le_of_Gr' (interior_subset hz : Gr c z = 0))

lemma intK_hull (c : ℂ) :
    ∀ K ⊆ intK c,
      IsCompact K →
        ∀ D,
          IsOpen D →
            D.Nonempty → Bornology.IsBounded D → frontier D ⊆ K → closure D ⊆ intK c :=
  by
  intro K hK _ D hD _ hDb hf
  have h1 : D ⊆ intK c :=
    interior_maximal
      (fun z hz =>
        le_antisymm
          (Gr_max hDb (fun w hw => (interior_subset (hK (hf hw)) : Gr c w = 0).le)
            (subset_closure hz) le_rfl)
          (Gr_nonneg c z))
      hD
  rw [closure_eq_self_union_frontier]; exact union_subset h1 (hf.trans hK)

lemma f_intK_iff {c z : ℂ} : f c z ∈ intK c ↔ z ∈ intK c := by
  refine ⟨fun h => ?_, f_intK⟩
  refine mem_interior.2 ⟨f c ⁻¹' intK c, fun w hw => ?_, (isOpen_intK c).preimage (f_cont c), h⟩
  have h1 : Gr c (f c w) = 0 := interior_subset hw
  rw [Gr_f] at h1
  exact (mul_eq_zero.1 h1).resolve_left two_ne_zero

lemma neg_intK {c z : ℂ} (h : z ∈ intK c) : -z ∈ intK c :=
  f_intK_iff.1 (by rw [show f c (-z) = f c z by unfold f; ring]; exact f_intK h)

/-- the component of the interior of the filled Julia set -/
noncomputable def cp (c z : ℂ) : Set ℂ := connectedComponentIn (intK c) z

lemma basin_eq (c : ℂ) (i : ℕ) : basin c i = cp c ((f c)^[i] 0) := rfl

section
variable {c z w : ℂ}

lemma cp_open : IsOpen (cp c z) := (isOpen_intK c).connectedComponentIn
lemma cp_sub : cp c z ⊆ intK c := connectedComponentIn_subset _ _
lemma cp_conn : IsPreconnected (cp c z) := isPreconnected_connectedComponentIn
lemma mem_cp (h : z ∈ intK c) : z ∈ cp c z := mem_connectedComponentIn h
lemma cp_eq (h : w ∈ cp c z) : cp c z = cp c w := connectedComponentIn_eq h

lemma cp_closed (h : w ∈ closure (cp c z)) (hw : w ∈ intK c) : w ∈ cp c z := by
  obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 h _ cp_open (mem_cp hw)
  rw [cp_eq hy2, ← cp_eq hy1]; exact mem_cp hw

lemma cp_max {C : Set ℂ} (hC : IsPreconnected C) (hw : w ∈ C) (hw' : w ∈ cp c z) (hCK : C ⊆ intK
    c) : C ⊆ cp c z := by
  rw [cp_eq hw']; exact hC.subset_connectedComponentIn hw hCK

lemma cp_closure_compact : IsCompact (closure (cp c z)) :=
  ((intK_bdd c).subset cp_sub).isCompact_closure

lemma f_cp (hz : z ∈ intK c) : f c '' cp c z = cp c (f c z) :=
  by
  refine
    Subset.antisymm
      (cp_max (cp_conn.image _ (f_cont c).continuousOn) (mem_image_of_mem _ (mem_cp hz))
        (mem_cp (f_intK hz)) ?_)
      ?_
  · rintro _ ⟨u, hu, rfl⟩; exact f_intK (cp_sub hu)
  · refine
      cp_conn.subset_of_closure_inter_subset (f_open c _ cp_open)
        ⟨_, mem_cp (f_intK hz), mem_image_of_mem _ (mem_cp hz)⟩ ?_
    rintro v ⟨hv, hv'⟩
    have h1 : closure (f c '' cp c z) ⊆ f c '' closure (cp c z) :=
      closure_minimal (image_mono subset_closure)
        (cp_closure_compact.image (f_cont c)).isClosed
    obtain ⟨u, hu, rfl⟩ := h1 hv
    exact ⟨u, cp_closed hu (f_intK_iff.1 (cp_sub hv')), rfl⟩

lemma iter_cp (hz : z ∈ intK c) (j : ℕ) : (f c)^[j] '' cp c z = cp c ((f c)^[j] z) := by
  induction j with
  | zero => simp
  | succ j ih => rw [iterate_succ', image_comp, ih, f_cp (iter_intK hz j)]; rfl

lemma neg_cp (hz : z ∈ intK c) {u : ℂ} (hu : u ∈ cp c z) : -u ∈ cp c (-z) :=
  by
  have :=
    cp_max (C := (fun u => -u) '' cp c z) (cp_conn.image _ continuous_neg.continuousOn)
      (mem_image_of_mem _ (mem_cp hz)) (mem_cp (neg_intK hz))
      (by rintro _ ⟨u, hu, rfl⟩; exact neg_intK (cp_sub hu))
  exact this (mem_image_of_mem _ hu)

/-- the component of `0` is symmetric -/
lemma neg_mem_cp (h0 : 0 ∈ cp c z) {u : ℂ} (hu : u ∈ cp c z) : -u ∈ cp c z := by
  rw [cp_eq h0] at hu ⊢
  have := neg_cp (cp_sub h0) hu; rwa [neg_zero] at this

/-- a component of the interior of `K_c` has a Riemann map -/
lemma exists_cp (hRM : Ident.RiemannMapping) (hw : w ∈ cp c z) : ∃ φ, RiemannMap φ (cp c z) w :=
  exists_rm hRM (isOpen_intK c) (intK_bdd c) (intK_hull c) hw

end

/-! ### Riemann maps and their inverses -/

/-- an injective holomorphic function on the disk is open -/
lemma inj_open {φ : ℂ → ℂ} (hd : DifferentiableOn ℂ φ (ball 0 1)) (hi : InjOn φ (ball 0 1))
    {V : Set ℂ} (hV : V ⊆ ball 0 1) (hVo : IsOpen V) : IsOpen (φ '' V) :=
  by
  rcases
    (hd.analyticOnNhd isOpen_ball).is_constant_or_isOpen
      (convex_ball _ _).isPreconnected with
    ⟨w, hw⟩ | h
  · exfalso
    have h1 : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
    have :=
      hi (mem_ball_self one_pos) h1 ((hw _ (mem_ball_self one_pos)).trans (hw _ h1).symm)
    norm_num at this
  · exact h V hV hVo

/-- a Riemann map with its inverse -/
structure RI (φ χ : ℂ → ℂ) (U : Set ℂ) (w : ℂ) : Prop where
  rm : RiemannMap φ U w
  diff : DifferentiableOn ℂ χ U
  maps : MapsTo χ U (ball 0 1)
  left : ∀ b ∈ ball (0 : ℂ) 1, χ (φ b) = b
  right : ∀ u ∈ U, φ (χ u) = u

lemma _root_.MLC.Delay.RiemannMap.inv {φ : ℂ → ℂ} {U : Set ℂ} {w : ℂ}
    (H : RiemannMap φ U w) : ∃ χ, RI φ χ U w :=
  by
  have hU : ∀ z ∈ U, z ∈ φ '' ball 0 1 := fun z hz => H.image ▸ hz
  refine
    ⟨invFunOn φ (ball 0 1), H, fun z hz => ?_, fun z hz => invFunOn_mem (hU z hz),
      fun b hb => H.inj.leftInvOn_invFunOn hb, fun z hz => invFunOn_eq (hU z hz)⟩
  have h2 : invFunOn φ (ball 0 1) z ∈ ball (0 : ℂ) 1 := invFunOn_mem (hU z hz)
  have h3 :=
    MLC.Chart.hasDerivAt_invFunOn isOpen_ball H.diff H.inj h2
      (Koebe.deriv_ne_zero_of_injOn isOpen_ball H.diff H.inj h2)
  rw [invFunOn_eq (hU z hz)] at h3
  exact h3.differentiableAt.differentiableWithinAt

namespace RI
variable {φ χ : ℂ → ℂ} {U : Set ℂ} {w : ℂ} (X : RI φ χ U w)
include X

lemma χw : χ w = 0 := by rw [← X.rm.zero]; exact X.left 0 (mem_ball_self one_pos)
lemma inj : InjOn χ U := fun u hu v hv h => by rw [← X.right u hu, h, X.right v hv]
end RI

/-- in a component without `0`, no point is the negative of another -/
lemma neg_notMem (hRM : Ident.RiemannMapping) {c z : ℂ} (h0 : 0 ∉ cp c z) {u : ℂ}
    (hu : u ∈ cp c z) : -u ∉ cp c z := by
  intro hu'
  obtain ⟨φ, H⟩ := exists_cp hRM hu
  obtain ⟨χ, X⟩ := H.inv
  have hs : ∀ v ∈ cp c z, -v ∈ cp c z := fun v hv =>
    by
    rw [cp_eq hu] at hv
    have := neg_cp (cp_sub hu) hv
    rwa [← cp_eq hu'] at this
  have hsc : IsSimplyConnected (ball (0 : ℂ) 1) :=
    by
    have : ContractibleSpace (ball (0 : ℂ) 1) :=
      (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
    unfold IsSimplyConnected; infer_instance
  obtain ⟨L, hL, hLe⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_ball H.diff.continuousOn
      (by rintro ⟨b, hb, h⟩; exact h0 (h ▸ H.maps hb))
  have hLe : ∀ b ∈ ball (0 : ℂ) 1, exp (L b) = φ b := fun b hb => hLe hb
  set ι : ℂ → ℂ := fun b => χ (-φ b) with hι
  have hιm : MapsTo ι (ball 0 1) (ball 0 1) := fun b hb => X.maps (hs _ (H.maps hb))
  have hιφ : ∀ b ∈ ball (0 : ℂ) 1, φ (ι b) = -φ b := fun b hb =>
    X.right _ (hs _ (H.maps hb))
  have hιc : ContinuousOn ι (ball 0 1) :=
    X.diff.continuousOn.comp H.diff.continuousOn.neg fun b hb => hs _ (H.maps hb)
  have hιι : ∀ b ∈ ball (0 : ℂ) 1, ι (ι b) = b := fun b hb => by
    simp only [hι]
    rw [X.right _ (hs _ (H.maps hb)), neg_neg, X.left b hb]
  have hφ0 : ∀ b ∈ ball (0 : ℂ) 1, φ b ≠ 0 := fun b hb h => h0 (h ▸ H.maps hb)
  have hexp : ∀ b ∈ ball (0 : ℂ) 1, exp (L (ι b) - L b) = -1 := fun b hb => by
    rw [exp_sub, hLe _ (hιm hb), hLe b hb, hιφ b hb, neg_div, div_self (hφ0 b hb)]
  have hc :
    ∀ b ∈ ball (0 : ℂ) 1,
      ∀ b' ∈ ball (0 : ℂ) 1, L (ι b) - L b - π * I = L (ι b') - L b' - π * I :=
    fun b hb b' hb' =>
    MLC.Harnack.const_of_exp_eq_one (f := fun b => L (ι b) - L b - π * I)
      (convex_ball _ _).isPreconnected (((hL.comp hιc hιm).sub hL).sub continuousOn_const)
      (fun b hb => by rw [exp_sub, hexp b hb, exp_pi_mul_I, div_self (by norm_num)]) hb hb'
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h1 := hc 0 h00 (ι 0) (hιm h00)
  rw [hιι 0 h00] at h1
  have h2 : L (ι 0) - L 0 = 0 := by linear_combination h1 / 2
  have h3 := hexp 0 h00
  rw [h2, exp_zero] at h3; norm_num at h3

/-- `f_c` is injective on a component without `0` -/
lemma f_inj_cp (hRM : Ident.RiemannMapping) {c z : ℂ} (h0 : 0 ∉ cp c z) :
    InjOn (f c) (cp c z) := fun u hu v hv h =>
  by
  rcases f_eq_iff.1 h with h | h
  · exact h
  · exact absurd (h ▸ hu) (neg_notMem hRM h0 hv)

/-! ### Attracting periodic points -/

/-- the contraction of a self-map of the disk that is not a rotation -/
lemma contr {B : ℂ → ℂ} (hB : DifferentiableOn ℂ B (ball 0 1))
    (hBm : MapsTo B (ball 0 1) (ball 0 1)) (h0 : B 0 = 0) (hd : ‖deriv B 0‖ < 1) {ρ : ℝ}
    (hρ : ρ < 1) : ∃ q, 0 ≤ q ∧ q < 1 ∧ ∀ b : ℂ, ‖b‖ ≤ ρ → ‖B b‖ ≤ q * ‖b‖ :=
  by
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hdd : DifferentiableOn ℂ (dslope B 0) (ball 0 1) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h00)).2 hB
  have hle : ∀ b ∈ ball (0 : ℂ) 1, ‖dslope B 0 b‖ ≤ 1 := fun b hb =>
    by
    have :=
      Complex.norm_dslope_le_div_of_mapsTo_ball (c := 0) (R₁ := 1) (R₂ := 1) hB
        (fun z hz => by rw [h0]; exact ball_subset_closedBall (hBm hz)) hb
    simpa using this
  have hlt : ∀ b ∈ ball (0 : ℂ) 1, ‖dslope B 0 b‖ < 1 := fun b hb =>
    by
    refine lt_of_le_of_ne (hle b hb) fun h => ?_
    have h1 :=
      Complex.norm_eqOn_of_isPreconnected_of_isMaxOn (convex_ball (0 : ℂ) 1).isPreconnected
        isOpen_ball hdd hb
        (fun u hu => by change ‖dslope B 0 u‖ ≤ ‖dslope B 0 b‖; rw [h]; exact hle u hu) h00
    simp only [Function.comp, const_apply, dslope_same] at h1
    rw [h] at h1; linarith
  by_cases hρ0 : 0 ≤ ρ
  · have hsub : closedBall (0 : ℂ) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ
    obtain ⟨m, hm, hmax⟩ :=
      (isCompact_closedBall (0 : ℂ) ρ).exists_isMaxOn ⟨0, by simpa using hρ0⟩
        (hdd.continuousOn.mono hsub).norm
    refine ⟨_, norm_nonneg _, hlt m (hsub hm), fun b hb => ?_⟩
    have h1 : B b = b * dslope B 0 b := by have := sub_smul_dslope B 0 b; rw [h0,
        sub_zero, sub_zero, smul_eq_mul] at this; exact this.symm
    rw [h1, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hmax (mem_closedBall_zero_iff.2 hb)) (norm_nonneg _)
  · exact ⟨0, le_rfl, one_pos, fun b hb => absurd ((norm_nonneg b).trans hb) hρ0⟩

lemma contr_iter {B : ℂ → ℂ} {q ρ : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    (h : ∀ b : ℂ, ‖b‖ ≤ ρ → ‖B b‖ ≤ q * ‖b‖) {b : ℂ} (hb : ‖b‖ ≤ ρ) (k : ℕ) :
    ‖B^[k] b‖ ≤ q ^ k * ‖b‖ := by
  induction k with
  | zero => simp
  | succ k
    ih =>
    have h1 : ‖B^[k] b‖ ≤ ρ :=
      ih.trans ((mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hq hq1.le)).trans hb)
    rw [iterate_succ_apply', pow_succ']
    calc
      _ ≤ q * ‖B^[k] b‖ := h _ h1
      _ ≤ q * (q ^ k * ‖b‖) := by gcongr
      _ = _ := by ring

/-- an attracting periodic point lies in the interior of the filled Julia set -/
lemma attr_intK {c w : ℂ} {n : ℕ} (hn : 0 < n) (hw : (f c)^[n] w = w)
    (hd : ‖deriv (f c)^[n] w‖ < 1) : w ∈ intK c :=
  by
  obtain ⟨q, hq1, hq2⟩ := exists_between hd
  have hq0 : 0 ≤ q := (norm_nonneg _).trans hq1.le
  have h1 := ((iter_diff c n) w).hasDerivAt.isLittleO.def (sub_pos.2 hq1)
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have h2 : ∀ u ∈ ball w r, ‖(f c)^[n] u - w‖ ≤ q * ‖u - w‖ := fun u hu =>
    by
    have h3 := hr' u hu
    rw [hw] at h3
    have h4 :=
      norm_add_le ((f c)^[n] u - w - (u - w) • deriv (f c)^[n] w)
        ((u - w) • deriv (f c)^[n] w)
    rw [sub_add_cancel, norm_smul] at h4
    nlinarith
  refine
    mem_interior.2
      ⟨ball w r, fun u hu => Gr_zero_of hn (B := ‖w‖ + r) fun j => ?_, isOpen_ball,
        mem_ball_self hr⟩
  have h3 : (f c)^[n * j] u ∈ ball w r := by
    induction j with
    | zero => simpa using hu
    | succ j ih =>
      rw [Nat.mul_succ, add_comm, iterate_add_apply]
      have := h2 _ ih
      rw [mem_ball_iff_norm] at ih ⊢
      exact (this.trans (mul_le_of_le_one_left (norm_nonneg _) hq2.le)).trans_lt ih
  rw [mem_ball_iff_norm] at h3
  have := norm_sub_norm_le ((f c)^[n * j] u) w
  linarith

/-- the return map in the Riemann coordinate -/
structure Ret (c w : ℂ) (n : ℕ) (φ χ B : ℂ → ℂ) : Prop extends RI φ χ (cp c w) w where
  B_eq : ∀ b, B b = χ ((f c)^[n] (φ b))
  B_diff : DifferentiableOn ℂ B (ball 0 1)
  B_maps : MapsTo B (ball 0 1) (ball 0 1)
  B_zero : B 0 = 0
  B_deriv : deriv B 0 = deriv (f c)^[n] w
  B_conj : ∀ b ∈ ball (0 : ℂ) 1, (f c)^[n] (φ b) = φ (B b)

lemma ret_maps {c w : ℂ} {n : ℕ} (hw : (f c)^[n] w = w) (hwK : w ∈ intK c) {u : ℂ}
    (hu : u ∈ cp c w) : (f c)^[n] u ∈ cp c w :=
  by
  have := iter_cp hwK n
  rw [hw] at this; rw [← this]; exact mem_image_of_mem _ hu

theorem exists_ret {c w : ℂ} {n : ℕ} (hw : (f c)^[n] w = w) (hwK : w ∈ intK c) {φ : ℂ → ℂ}
    (H : RiemannMap φ (cp c w) w) : ∃ χ B, Ret c w n φ χ B :=
  by
  obtain ⟨χ, X⟩ := H.inv
  have hF : ∀ u ∈ cp c w, (f c)^[n] u ∈ cp c w := fun u hu => ret_maps hw hwK hu
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hBd : DifferentiableOn ℂ (fun b => χ ((f c)^[n] (φ b))) (ball 0 1) :=
    X.diff.comp ((iter_diff c n).comp_differentiableOn H.diff) fun b hb => hF _ (H.maps hb)
  have hB0 : χ ((f c)^[n] (φ 0)) = 0 := by rw [H.zero, hw, X.χw]
  have hcj : ∀ b ∈ ball (0 : ℂ) 1, (f c)^[n] (φ b) = φ (χ ((f c)^[n] (φ b))) := fun b hb =>
    (X.right _ (hF _ (H.maps hb))).symm
  refine ⟨χ, _, X, fun b => rfl, hBd, fun b hb => X.maps (hF _ (H.maps hb)), hB0, ?_, hcj⟩
  have hφd := (H.diff.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
  have e1 : HasDerivAt (fun b => (f c)^[n] (φ b)) (deriv (f c)^[n] w * deriv φ 0) 0 :=
    by
    have h1 := ((iter_diff c n) w).hasDerivAt
    rw [← H.zero] at h1 ⊢; exact h1.comp 0 hφd
  have e2 :
    HasDerivAt (fun b => (f c)^[n] (φ b))
      (deriv φ 0 * deriv (fun b => χ ((f c)^[n] (φ b))) 0) 0 :=
    by
    have h1 := hφd
    rw [← hB0] at h1
    have h2 := h1.comp 0 (hBd.differentiableAt (isOpen_ball.mem_nhds h00)).hasDerivAt
    rw [hB0] at h2
    exact h2.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ball.mem_nhds h00) hcj)
  have := e1.unique e2
  exact mul_left_cancel₀ (norm_pos_iff.1 H.pos) (by linear_combination -this)

/--
every point of the cycle's component converges to the periodic point; so there is only one fixed
point of the return
-/
lemma fix_unique (hRM : Ident.RiemannMapping) {c w v : ℂ} {n : ℕ} (hw : (f c)^[n] w = w)
    (hwK : w ∈ intK c) (hd : ‖deriv (f c)^[n] w‖ < 1) (hv : v ∈ cp c w)
    (hv' : (f c)^[n] v = v) : v = w :=
  by
  obtain ⟨φ, H⟩ := exists_cp hRM (mem_cp hwK)
  obtain ⟨χ, B, R⟩ := exists_ret hw hwK H
  have hb := R.maps hv
  rw [mem_ball_zero_iff] at hb
  obtain ⟨q, h0, h1, h2⟩ :=
    contr R.B_diff R.B_maps R.B_zero (by rw [R.B_deriv]; exact hd) hb
  have h3 := h2 (χ v) le_rfl
  rw [R.B_eq, R.right v hv, hv'] at h3
  have h4 : ‖χ v‖ = 0 := by nlinarith [norm_nonneg (χ v)]
  rw [← R.right v hv, norm_eq_zero.1 h4, H.zero]

/-- the components of the points of an attracting cycle are disjoint -/
theorem cycle_disj (hRM : Ident.RiemannMapping) {c z : ℂ} {n : ℕ} (hn : 0 < n)
    (hp : minimalPeriod (f c) z = n) (hd : ∀ i, ‖deriv (f c)^[n] ((f c)^[i] z)‖ < 1)
    {i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    Disjoint (cp c ((f c)^[i] z)) (cp c ((f c)^[j] z)) :=
  by
  have hfix : ∀ i, (f c)^[n] ((f c)^[i] z) = (f c)^[i] z := fun i =>
    by
    have h1 := Function.iterate_minimalPeriod (f := f c) (x := z)
    rw [hp] at h1
    rw [← iterate_add_apply, add_comm, iterate_add_apply, h1]
  have hK : ∀ i, (f c)^[i] z ∈ intK c := fun i => attr_intK hn (hfix i) (hd i)
  rw [disjoint_left]
  intro u h1 h2
  have h3 : (f c)^[j] z ∈ cp c ((f c)^[i] z) := by rw [cp_eq h1, ← cp_eq h2]; exact mem_cp (hK j)
  have h4 := fix_unique hRM (hfix i) (hK i) (hd i) h3 (hfix j)
  have h5 := Function.iterate_injOn_Iio_minimalPeriod (f := f c) (x := z)
  rw [hp] at h5
  exact hij (h5 (mem_Iio.2 hi) (mem_Iio.2 hj) h4.symm)

/-- an iterate is injective on a component if the orbit of the component avoids `0` -/
lemma iter_inj (hRM : Ident.RiemannMapping) {c z : ℂ} (hz : z ∈ intK c) (k : ℕ)
    (h : ∀ i < k, 0 ∉ cp c ((f c)^[i] z)) : InjOn (f c)^[k] (cp c z) := by
  induction k with
  | zero => exact injOn_id _
  | succ k ih =>
    rw [iterate_succ']
    refine
      (f_inj_cp hRM (h k (by omega))).comp (ih fun i hi => h i (by omega)) fun u hu => ?_
    rw [← iter_cp hz k]; exact mem_image_of_mem _ hu

/-- **The critical point lies in the immediate basin of an attracting cycle.** -/
theorem exists_crit (hRM : Ident.RiemannMapping) {c z : ℂ} {n : ℕ} (hn : 0 < n)
    (hz : (f c)^[n] z = z) (hd : ‖deriv (f c)^[n] z‖ < 1) :
    ∃ i < n, 0 ∈ cp c ((f c)^[i] z) := by
  by_contra! hc
  have hK := attr_intK hn hz hd
  have hinj := iter_inj hRM hK n hc
  obtain ⟨φ, H⟩ := exists_cp hRM (mem_cp hK)
  obtain ⟨χ, B, R⟩ := exists_ret hz hK H
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hBi : InjOn B (ball 0 1) := fun a ha b hb h =>
    by
    have h1 : (f c)^[n] (φ a) = (f c)^[n] (φ b) := by rw [R.B_conj a ha, R.B_conj b hb, h]
    exact H.inj ha hb (hinj (H.maps ha) (H.maps hb) h1)
  have hBs : B '' ball 0 1 = ball 0 1 :=
    by
    refine Subset.antisymm (image_subset_iff.2 R.B_maps) fun b hb => ?_
    have h1 := iter_cp hK n
    rw [hz] at h1
    have h2 := H.maps hb
    rw [← h1] at h2
    obtain ⟨u, hu, he⟩ := h2
    exact ⟨χ u, R.maps hu, by rw [R.B_eq, R.right u hu, he, R.left b hb]⟩
  obtain ⟨β, Y⟩ := (⟨R.B_diff, hBi, hBs, R.B_zero⟩ : RiemannMap B (ball 0 1) 0).inv
  obtain ⟨q, q0, q1, q2⟩ :=
    contr R.B_diff R.B_maps R.B_zero (by rw [R.B_deriv]; exact hd) (ρ := 1 / 2)
      (by norm_num)
        -- Schwarz for the inverse at a small point
  have hS : ∀ b ∈ ball (0 : ℂ) 1, ‖β b‖ ≤ ‖b‖ := fun b hb =>
    by
    have :=
      Complex.norm_dslope_le_div_of_mapsTo_ball (c := 0) (R₁ := 1) (R₂ := 1) Y.diff
        (fun z hz => by rw [Y.χw]; exact ball_subset_closedBall (Y.maps hz)) hb
    have h1 : β b = b * dslope β 0 b := by have := sub_smul_dslope β 0 b; rw [Y.χw,
        sub_zero, sub_zero, smul_eq_mul] at this; exact this.symm
    rw [h1, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (by simpa using this)
  have hh : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have h1 := hS _ (R.B_maps hh)
  rw [Y.left _ hh] at h1
  have h2 := q2 (1 / 2) (by norm_num)
  have h3 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h3] at h1 h2; linarith

end MLC.CoverFacts
