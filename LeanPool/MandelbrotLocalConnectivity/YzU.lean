/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.YzG
public import LeanPool.MandelbrotLocalConnectivity.YzP

/-! # The zeros of `c - Y_c(y)` and the count over the ring, I

Paper proof: `notes-review/Yoccoz-proof.md`, 10.3 (b), (c).
* `Pz.good`: every component of the lifted ring in the plane of `f_d` contains a point of a ray of
  level `≥ ¾ 2^{-(n+k)}`;
* `own_ray`, `own_ray_deriv`: `c` is on its own dynamic ray of angle `φ` at level `t` only for the
  point of the parameter ray, and there the ray point moves with a derivative `≠ 1`.
-/

public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.Yoc
open MLC.Fib MLC.Btt MLC.FinOrb MLC.StarRot MLC.LitRen MLC.DynR
open MLC.Pseudo (Lands)
open MLC.Prim (fill)
open MLC.Crossing (rayG)

lemma iter_fin (c a : ℂ) : ∀ m, {w | (f c)^[m] w = a}.Finite
  | 0 => by simp
  | m + 1 =>
    by
    have e : {w | (f c)^[m + 1] w = a} = f c ⁻¹' {w | (f c)^[m] w = a} := by
      ext w;
      simp only [mem_ofPred_eq, mem_preimage, Function.iterate_succ_apply]
    rw [e]
    refine (iter_fin c a m).preimage' fun b _ => ?_
    obtain ⟨z, hz⟩ : ∃ z, z ^ 2 = b - c :=
      IsAlgClosed.exists_pow_nat_eq _ two_pos
    refine (toFinite {z, -z}).subset fun w hw => ?_
    have hw : f c w = b := hw
    exact f_pm (c := c) (by rw [hw, f_eq, hz]; ring)

namespace Pz
variable {Θ : Finset ℝ} {c α x : ℂ} {n m : ℕ} (Z : Pz Θ c α)
include Z

/-- points on one ray below the level of the graph are in one piece -/
lemma ray_piece {φ s u : ℝ} (hs : 0 < s) (hs' : s < (1 / 2) ^ m) (hu : 0 < u)
    (hu' : u < (1 / 2) ^ m) (h : Rb c φ s ∈ P Θ m c x) : Rb c φ u ∈ P Θ m c x :=
  by
  have X := Z.dyn
  have h1 : ∀ y ∈ univ, Ang Θ m φ → ¬Ld (Rb c) φ y := fun y _ ha hl =>
    connectedComponentIn_subset _ _ h
      (Z.H_sub (Or.inr ⟨φ, y, mem_univ _, ha, hl, Or.inr ⟨s, hs, rfl⟩⟩)
        (by rw [X.gr _ _ hs]; exact hs'))
  have h2 : Cm Θ c univ m (Rb c φ s) = Cm Θ c univ m (Rb c φ u) :=
    by
    rcases le_total s u with h3 | h3
    · exact Z.rad_off hs h3 hu' h1
    · exact (Z.rad_off hu h3 hs' h1).symm
  have h3 : Cm Θ c univ m (Rb c φ s) = P Θ m c x := by
    rw [← Z.P_eq' (by rw [X.gr _ _ hs]; exact hs')]; exact P_same h
  rw [← h3, h2]; exact mem_connectedComponentIn (Z.ray_off hu hu' h1)

/-- the closure of a piece contains with a point of a ray all lower points of this ray -/
lemma ray_down (hx : x ∈ fill c) {φ s u : ℝ} (hs : 0 < s) (hsu : s ≤ u)
    (h : Rb c φ u ∈ closure (P Θ m c x)) : Rb c φ s ∈ closure (P Θ m c x) :=
  by
  have X := Z.dyn
  rcases hsu.eq_or_lt with rfl | hsu
  · exact h
  have hu := hs.trans hsu
  have hu' : u ≤ (1 / 2) ^ m :=
    by
    have : closure (P Θ m c x) ⊆ {w | Gr c w ≤ (1 / 2) ^ m} :=
      closure_minimal (fun w hw => (Z.P_gr hx hw).le) (isClosed_le X.gc continuous_const)
    have := this h; rwa [mem_ofPred_eq, X.gr _ _ hu] at this
  refine mem_closure_iff_nhds.2 fun O hO => ?_
  have h1 : ContinuousAt (fun θ : ℝ => Rb c θ s) φ :=
    ContinuousAt.comp (g := fun q : ℝ × ℝ => Rb c q.1 q.2) (f := fun θ : ℝ => (θ, s))
      (X.cont.continuousAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨mem_univ _, hs⟩))
      (by fun_prop)
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff_ball.1 (h1.eventually_mem hO)
  obtain ⟨_, ⟨⟨θ, v⟩, ⟨h3, h4⟩, rfl⟩, h5⟩ :=
    mem_closure_iff.1 h _
      (X.opn (ball φ ε ×ˢ Ioi s) (fun q hq => ⟨mem_univ _, hs.trans hq.2⟩)
        (isOpen_ball.prod isOpen_Ioi))
      ⟨(φ, u), ⟨mem_ball_self hε, hsu⟩, rfl⟩
  have h4 : s < v := h4
  have h6 := Z.P_gr hx h5
  rw [X.gr _ _ (hs.trans h4)] at h6
  exact ⟨_, h2 θ h3, Z.ray_piece (hs.trans h4) h6 hs (hsu.trans_le hu') h5⟩

/-- **a high point in each component of the lifted ring** -/
theorem good {k r : ℕ} (hv : x ∈ fill c) (ho : ∀ n, (f c)^[n] x ≠ α) {y : ℂ}
    (hy : y ∈ P Θ (n + k) c x)
    (hy' : (f c)^[k] y ∈ P Θ n c ((f c)^[k] x) \ closure (P Θ (n + r) c ((f c)^[k] x))) :
    ∃ φ t : ℝ,
      3 / 4 * (1 / 2) ^ (n + k) ≤ t ∧
        t < (1 / 2) ^ (n + k) ∧
          Rb c φ t ∈
            connectedComponentIn
              (P Θ (n + k) c x ∩
                (f c)^[k] ⁻¹'
                  (P Θ n c ((f c)^[k] x) \ closure (P Θ (n + r) c ((f c)^[k] x))))
              y :=
  by
  have X := Z.dyn
  set v := (f c)^[k] x with hvd
  set A := P Θ (n + k) c x ∩ (f c)^[k] ⁻¹' (P Θ n c v \ closure (P Θ (n + r) c v)) with hA
  have hvK : v ∈ fill c :=
    by
    have : ∀ i, (f c)^[i] x ∈ fill c := fun i => by
      induction i with
      | zero => exact hv
      | succ i ih => rw [Function.iterate_succ_apply']; exact X.PK _ ih
    exact this k
  have hcf := iter_cont c k
  have hAo : IsOpen A := Z.P_open.inter ((Z.P_open.sdiff isClosed_closure).preimage hcf)
  have hyA : y ∈ A := ⟨hy, hy'⟩
  set Ω := connectedComponentIn A y with hΩ
  have hΩo : IsOpen Ω := hAo.connectedComponentIn
  have hΩA : Ω ⊆ A := connectedComponentIn_subset _ _
  have hyΩ : y ∈ Ω := mem_connectedComponentIn hyA
  have hpos : (0 : ℝ) < (1 / 2) ^ (n + k) := by
    positivity
      -- a point of positive level
  obtain ⟨y₁, h1, h1K⟩ : ∃ y₁ ∈ Ω, y₁ ∉ fill c :=
    by
    by_contra! hcon
    refine
      Tn.no_finite hΩo ((Z.P_bdd hv).subset (hΩA.trans inter_subset_left)) ⟨y, hyΩ⟩
        ((iter_fin c α (n + k)).union (iter_fin c α (n + r + k))) fun a ha => ?_
    have haK : a ∈ fill c :=
      closure_minimal hcon (fill_closed Z.hc) (frontier_subset_closure ha)
    have hacl := frontier_subset_closure ha
    have haA : a ∉ A := fun haA =>
      by
      rw [hΩo.frontier_eq] at ha
      obtain ⟨w, hw1, hw2⟩ :=
        mem_closure_iff.1 ha.1 _ (hAo.connectedComponentIn (x := a))
          (mem_connectedComponentIn haA)
      exact ha.2 (by
            rw [hΩ, connectedComponentIn_eq hw2, ← connectedComponentIn_eq hw1]
            exact mem_connectedComponentIn haA)
    have hak : (f c)^[k] a ∈ fill c := by
      by_contra h
      have h1 := Gr_pos h
      rw [Gr_iter, Gr_fill haK, mul_zero] at h1; exact lt_irrefl _ h1
    have key :
      ∀ m y,
        (f c)^[k] a ∈ closure (P Θ m c y) → (f c)^[k] a ∉ P Θ m c y → (f c)^[m + k] a = α :=
      fun m y h2 h3 => by
        rw [Function.iterate_add_apply]
        exact (Z.G_K hak).1 (Z.P_clos h2 h3)
    by_cases h2 : a ∈ P Θ (n + k) c x
    · by_cases h3 : (f c)^[k] a ∈ P Θ n c v
      · have h4 : (f c)^[k] a ∈ closure (P Θ (n + r) c v) := by
          by_contra h4
          exact haA ⟨h2, h3, h4⟩
        refine Or.inr (key _ _ h4 fun h5 => ?_)
        obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hacl _ (Z.P_open.preimage hcf) h5
        exact (hΩA hw2).2.2 (subset_closure hw1)
      · refine Or.inl (key _ _ ?_ h3)
        exact
          closure_mono (by rintro _ ⟨w, hw, rfl⟩; exact (hΩA hw).2.1)
            (image_closure_subset_closure_image hcf (mem_image_of_mem _ hacl))
    · exact
        Or.inl
          ((Z.G_K haK).1 (Z.P_clos (closure_mono (hΩA.trans inter_subset_left) hacl) h2))
            -- up along its ray
  obtain ⟨φ, e⟩ := Z.surj h1K
  have hτ := Gr_pos h1K
  set τ := Gr c y₁ with hτd
  have hτ' : τ < (1 / 2) ^ (n + k) := Z.P_gr hv (hΩA h1).1
  have hseg : ∀ u, τ ≤ u → u < (1 / 2) ^ (n + k) → Rb c φ u ∈ A := fun u hu hu' =>
    by
    have hu0 := hτ.trans_le hu
    have h2 : Rb c φ u ∈ P Θ (n + k) c x :=
      Z.ray_piece hτ hτ' hu0 hu' (by rw [← e]; exact (hΩA h1).1)
    refine ⟨h2, ?_, fun h3 => (hΩA h1).2.2 ?_⟩
    · rw [hvd, ← Z.img_iter hv ho k n]; exact mem_image_of_mem _ h2
    · rw [X.step_iter k φ u hu0] at h3
      have h4 :=
        Z.ray_down hvK (s := 2 ^ k * τ) (by positivity)
          (mul_le_mul_of_nonneg_left hu (by positivity)) h3
      rw [← X.step_iter k φ τ hτ, ← e] at h4; exact h4
  refine
    ⟨φ, max τ (3 / 4 * (1 / 2) ^ (n + k)), le_max_right _ _, max_lt hτ' (by linarith), ?_⟩
  have hc : IsPreconnected (Rb c φ '' Ico τ ((1 / 2) ^ (n + k))) :=
    isPreconnected_Ico.image _ ((X.cray φ).mono fun u hu => hτ.trans_le hu.1)
  rw [hΩ, connectedComponentIn_eq h1]
  refine
    hc.subset_connectedComponentIn ⟨τ, ⟨le_rfl, hτ'⟩, e.symm⟩ ?_
      ⟨_, ⟨le_max_left _ _, max_lt hτ' (by linarith)⟩, rfl⟩
  rintro _ ⟨u, hu, rfl⟩; exact hseg u hu.1 hu.2

end Pz

/-! ### The point of the parameter ray -/

/-- a parameter on its own dynamic ray is on the parameter ray with the same angle -/
lemma own_ray {c : ℂ} {φ t : ℝ} (ht : Gr c 0 < t) (h : top Yb c φ t = c) :
    c = rayG Phi φ t := by
  have hE := MilS.itf.ext
  have h1 : Gr c c = t := by have := top_gr hYb (θ := φ) ht; rwa [h] at this
  have h2 := gr_self c
  obtain ⟨τ, g, hg, ex⟩ :=
    WakeD.exists_param hE (c := c) fun h => by
      rw [Gr_eq_zero h] at h2
      linarith [Gr_nonneg c 0]
  have g4 : top Yb c τ g = c := by have := param_top (Y := Yb) MilS.itf.dh τ hg; rwa [← ex] at this
  have g5 : Gr c 0 = g / 2 := by rw [ex]; exact param_gr hE τ hg
  obtain ⟨g6, m, hm⟩ := top_inj hYb ht (by linarith) (h.trans g4.symm)
  rw [ex, hm, g6]; exact (((WakeD.param_ex hE).inj _ _ _ _ hg hg).2 ⟨rfl, m, rfl⟩).symm

/-- there the ray point moves with a speed `≠ 1`: the derivative of `Y_z(Φ(z)) = Φ(z)` -/
lemma own_ray_deriv {φ t : ℝ} (ht : 0 < t) : deriv (fun c => top Yb c φ t) (rayG Phi φ t) ≠ 1 :=
    fun h => by
  have hE := MilS.itf.ext
  set ξ : ℂ := exp ((t : ℂ) + 2 * π * I * (φ : ℂ)) with hξ
  set c₀ := rayG Phi φ t with hc₀
  have h0 : Gr c₀ 0 < t := by rw [param_gr hE φ ht]; linarith
  obtain ⟨h1, h2⟩ := RecordWire.one_lt_exp (c := c₀) (ζ := (t : ℂ) + 2 * π * I * (φ : ℂ))
      (by rwa [arg_re])
  have hL := (hYb.an ξ c₀ h1 h2).differentiableAt.hasFDerivAt
  set L := fderiv ℂ (fun p : ℂ × ℂ => Yb p.1 p.2) (ξ, c₀)
  have hO : IsOpen {w : ℂ | 1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have hp := (hE.diff.differentiableAt (hO.mem_nhds h1)).hasDerivAt
  -- the derivatives of the three slices
  have d1 : HasDerivAt (fun z => Yb z (Phi z)) (L (1, deriv Phi ξ)) ξ := by
    have : HasFDerivAt (fun p : ℂ × ℂ => Yb p.1 p.2) L ((fun z => (z, Phi z)) ξ) := hL
    exact this.comp_hasDerivAt ξ ((hasDerivAt_id ξ).prodMk hp)
  have d2 : HasDerivAt (fun z => Yb z (Phi z)) (deriv Phi ξ) ξ := hp.congr_of_eventuallyEq (by
      filter_upwards [hO.mem_nhds h1] with z hz using MilS.itf.dh z hz)
  have d3 : HasDerivAt (fun c => Yb ξ c) (L (0, 1)) c₀ := by
    have : HasFDerivAt (fun p : ℂ × ℂ => Yb p.1 p.2) L ((fun c => (ξ, c)) c₀) := hL
    exact this.comp_hasDerivAt c₀ ((hasDerivAt_const c₀ ξ).prodMk (hasDerivAt_id c₀))
  have d4 : HasDerivAt (fun w => Yb w c₀) (L (1, 0)) ξ := by
    have : HasFDerivAt (fun p : ℂ × ℂ => Yb p.1 p.2) L ((fun w => (w, c₀)) ξ) := hL
    exact this.comp_hasDerivAt ξ ((hasDerivAt_id ξ).prodMk (hasDerivAt_const ξ c₀))
  have e1 := d1.unique d2
  have e3 : L (0, 1) = 1 := d3.deriv.symm.trans h
  have e4 : L (1, deriv Phi ξ) = L (1, 0) + deriv Phi ξ * L (0, 1) := by
    rw [← smul_eq_mul, ← L.map_smul, ← L.map_add]; congr 1; ext <;> simp
  have e5 : L (1, 0) = 0 := by rw [e4, e3] at e1; linear_combination e1
  -- but `Y` is injective in the first variable
  have hO2 : IsOpen {w : ℂ | 1 < ‖w‖ ∧ Gr c₀ 0 < Real.log ‖w‖} := by
    have : {w : ℂ | 1 < ‖w‖ ∧ Gr c₀ 0 < Real.log ‖w‖} = {w | Real.exp (Gr c₀ 0) < ‖w‖} := by
      ext w; constructor
      · rintro ⟨h1, h2⟩; exact (Real.lt_log_iff_exp_lt (one_pos.trans h1)).1 h2
      · intro h
        have h1 : Real.exp (Gr c₀ 0) < ‖w‖ := h
        exact ⟨(Real.one_le_exp (Gr_nonneg c₀ 0)).trans_lt h1, (Real.lt_log_iff_exp_lt
            ((Real.exp_pos _).trans h1)).2 h1⟩
    rw [this]; exact isOpen_lt continuous_const continuous_norm
  refine Koebe.deriv_ne_zero_of_injOn (f := fun w => Yb w c₀) hO2 (fun w hw => ?_)
      (fun w hw w' hw' e => hYb.inj w w' c₀ hw.1 hw.2 hw'.1 hw'.2 e) (show ξ ∈ _ from ⟨h1, h2⟩)
      (d4.deriv.trans e5)
  exact (AnalyticAt.comp (g := fun p : ℂ × ℂ => Yb p.1 p.2) (f := fun w : ℂ => (w, c₀))
      (hYb.an _ _ hw.1 hw.2) (analyticAt_id.prod
      analyticAt_const)).differentiableAt.differentiableWithinAt

end MLC.Yoc
