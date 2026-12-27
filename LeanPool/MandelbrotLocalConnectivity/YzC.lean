/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.YzB

/-! # The star lemma

Paper proof: `notes-review/Yoccoz-proof.md`, section 3.
* `Sk Θ c α k`: the star at `α`: the component of `α` off the rays of depth `k` that land elsewhere;
* `Pz.star_shrinks`: **if the critical value is not in all stars, the stars shrink to `α`**;
* `Pz.pieces_shrink`: then the pieces at an iterated preimage of `α` shrink to it. -/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Yoc
open MLC.Fib MLC.Btt MLC.FinOrb MLC.StarRot MLC.LitRen
open MLC.Pseudo (Lands)
open MLC.Prim (fill)

/-- Schwarz's lemma, strict form -/
lemma schwarz_strict {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    (hm : MapsTo g (ball 0 1) (ball 0 1)) (h0 : g 0 = 0) (hd : ‖deriv g 0‖ < 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hz0 : z ≠ 0) : ‖g z‖ < ‖z‖ :=
  by
  have hm' : MapsTo g (ball 0 1) (closedBall (g 0) 1) := fun w hw => by
    rw [h0]
    exact ball_subset_closedBall (hm hw)
  have h1 : ‖dslope g 0 z‖ ≤ 1 / 1 := Complex.norm_dslope_le_div_of_mapsTo_ball hg hm' hz
  rw [div_one] at h1
  have h2 : ‖dslope g 0 z‖ ≠ 1 := fun h =>
    by
    obtain ⟨C, hC, h3⟩ :=
      Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div' hg hm'
        ⟨z, hz, by rw [h, div_one]⟩
    have h4 : deriv g 0 = C :=
      by
      have h5 : g =ᶠ[𝓝 0] fun w => g 0 + (w - 0) • C := by
        filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with w hw using h3 hw
      rw [h5.deriv_eq]; simp
    rw [h4, hC, div_one] at hd; exact lt_irrefl _ hd
  have h3 := lt_of_le_of_ne h1 h2
  rw [dslope_of_ne _ hz0, slope_def_field, h0, sub_zero, sub_zero, norm_div,
    div_lt_one (norm_pos_iff.2 hz0)] at h3
  exact h3

variable {Θ : Finset ℝ} {c α : ℂ} {n k : ℕ}

/-- the star at `α` -/
def Sk (Θ : Finset ℝ) (c α : ℂ) (k : ℕ) : Set ℂ := Cm Θ c {α}ᶜ k α

namespace Pz
variable (Z : Pz Θ c α)
include Z

lemma α_off : α ∉ H Θ c {α}ᶜ k := fun h => ((Z.K_H Z.αK).1 h).1 rfl
lemma α_sk : α ∈ Sk Θ c α k := mem_connectedComponentIn Z.α_off
lemma sk_open : IsOpen (Sk Θ c α k) := Z.cm_open
lemma sk_sc : IsSimplyConnected (Sk Θ c α k) := Z.cm_sc Z.α_off
lemma sk_anti {m : ℕ} (h : n ≤ m) : Sk Θ c α m ⊆ Sk Θ c α n := Z.cm_anti h

omit Z in
lemma to_sk {C : Set ℂ} (hC : IsPreconnected C) (h : α ∈ C)
    (hH : ∀ w ∈ C, w ∉ H Θ c { α }ᶜ k) : C ⊆ Sk Θ c α k :=
  hC.subset_connectedComponentIn h hH

/-- a piece at `α` is in the star -/
lemma piece_sk {x : ℂ} (hx : Gr c x < (1 / 2) ^ k) (h : α ∈ closure (P Θ k c x)) :
    P Θ k c x ⊆ Sk Θ c α k :=
  by
  obtain ⟨v, h1, h2⟩ := mem_closure_iff.1 h _ (Z.sk_open (k := k)) Z.α_sk
  rw [Z.P_eq' hx] at h2 ⊢
  change _ ⊆ connectedComponentIn (H Θ c { α }ᶜ k)ᶜ α
  rw [connectedComponentIn_eq (show v ∈ connectedComponentIn (H Θ c { α }ᶜ k)ᶜ α from h1)]
  refine
    isPreconnected_connectedComponentIn.subset_connectedComponentIn h2 fun w hw h3 =>
      connectedComponentIn_subset _ _ hw ?_
  exact h3.imp id fun ⟨φ, u, _, h⟩ => ⟨φ, u, mem_univ _, h⟩

lemma sk_map : MapsTo (f c) (Sk Θ c α (k + 1)) (Sk Θ c α k) :=
  by
  have h : f c '' Sk Θ c α (k + 1) ⊆ Sk Θ c α k :=
    by
    refine
      to_sk (isPreconnected_connectedComponentIn.image _ (f_cont c).continuousOn)
        ⟨α, Z.α_sk, Z.fix⟩ ?_
    rintro _ ⟨w, hw, rfl⟩ h
    refine connectedComponentIn_subset _ _ hw ?_
    rcases h with h | ⟨φ, u, hu, h1, h2, h3⟩
    · left; rw [Gr_f] at h; rw [pow_succ]; linarith
    · obtain ⟨φ', u', ⟨m, e⟩, k1, k2, k3⟩ := Z.pull_ry (Z.ang_K h1 h2) h2 h3
      obtain ⟨θ, hθ, m', hm⟩ := h1
      refine Or.inr ⟨φ', u', fun h => hu ?_, ⟨θ, hθ, m' + 2 ^ k * m, ?_⟩, k1, k3⟩
      · have h : u' = α := h
        rw [mem_singleton_iff, ← k2, h, Z.fix]
      · push_cast; rw [pow_succ]; linear_combination 2 ^ k * e + hm
  exact fun w hw => h ⟨w, hw, rfl⟩

/-- an end of a ray at `α` -/
lemma seg_conn {ψ : ℝ} (h : Ld (Rb c) ψ α) {t : ℝ} (ht : 0 < t) :
    IsPreconnected ({ α } ∪ Rb c ψ '' Ioc 0 t) :=
  by
  have h1 : IsPreconnected (Rb c ψ '' Ioc 0 t) :=
    isPreconnected_Ioc.image _ ((Z.dyn.cray ψ).mono fun u hu => hu.1)
  refine h1.subset_closure subset_union_right ?_
  rintro z (rfl | hz)
  · exact
      mem_closure_of_tendsto h
        (by filter_upwards [Ioc_mem_nhdsGT ht] with u hu using ⟨u, hu, rfl⟩)
  · exact subset_closure hz

lemma seg_sk {ψ : ℝ} (h : Ld (Rb c) ψ α) {t : ℝ} (ht : 0 < t) (ht' : t < (1 / 2) ^ k) :
    { α } ∪ Rb c ψ '' Ioc 0 t ⊆ Sk Θ c α k :=
  by
  refine to_sk (Z.seg_conn h ht) (Or.inl rfl) ?_
  rintro w (hw | ⟨s, hs, rfl⟩) h1
  · rw [mem_singleton_iff] at hw; exact Z.α_off (hw ▸ h1)
  · rcases h1 with h1 | ⟨φ, u, hu, h1, h2, h3⟩
    · rw [Z.dyn.gr _ _ hs.1] at h1; linarith [hs.2]
    · exact
        disjoint_left.1 (Z.dyn.ry_disj (Z.ang_K h1 h2) Z.αK h2 h hu) h3
          (Or.inr ⟨s, hs.1, rfl⟩)

/-- **the inverse branch on the star** -/
theorem star_inv (hcS : c ∉ Sk Θ c α k) : ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (Sk Θ c α k)
    ∧ (∀ w ∈ Sk Θ c α k, f c (h w) = w) ∧ h α = α ∧
    (∀ w ∈ Sk Θ c α (k + 1), h (f c w) = w) ∧ MapsTo h (Sk Θ c α k) (Sk Θ c α k) := by
  have X := Z.dyn
  obtain ⟨h, h1, h2, h3⟩ := branch Z.sk_open Z.sk_sc hcS (a := α) (by rw [Z.fix]; exact Z.α_sk)
  have h3' : h α = α := by rwa [Z.fix] at h3
  refine ⟨h, h1, h2, h3', branch_id h1.continuousOn h2 hcS isPreconnected_connectedComponentIn
      Z.sk_map Z.α_sk h3, ?_⟩
  have key : h '' Sk Θ c α k ⊆ Sk Θ c α k := by
    refine to_sk (isPreconnected_connectedComponentIn.image _ h1.continuousOn) ⟨α, Z.α_sk, h3'⟩ ?_
    rintro _ ⟨w, hw, rfl⟩ hH
    have hwH := connectedComponentIn_subset _ _ hw
    have hg := cm_gr hw
    have hg2 : Gr c w = 2 * Gr c (h w) := by rw [← Gr_f, h2 w hw]
    rcases hH with h4 | ⟨φ, u, hu, h4, h5, h6⟩
    · have := Gr_nonneg c w; linarith
    have huK := Z.ang_K h4 h5
    have h7 : w ∈ ry (Rb c) (f c u) (2 * φ) := by have := X.map_ry 1 h6; simpa [h2 w hw] using this
    have h8 : f c u = α := by
      by_contra hne
      obtain ⟨θ, hθ, m, hm⟩ := h4
      obtain ⟨θ', hθ', m', hm'⟩ := Z.dbl θ hθ
      exact hwH (Or.inr ⟨2 * φ, f c u, hne, ⟨θ', hθ', m' + 2 * m,
          by push_cast; linear_combination 2 * hm + hm'⟩, X.ld_step h5, h7⟩)
    have h9 : u = -α := (f_pm (h8.trans Z.fix.symm)).resolve_left hu
    have h10 : Ld (Rb c) (φ + 1 / 2) α := by have := X.ld_neg h5; rwa [h9, neg_neg] at this
    have h11 : Ld (Rb c) (2 * φ) α := h8 ▸ X.ld_step h5
    rw [h8] at h7
    rcases h7 with h7 | ⟨t, ht, h7⟩
    · rw [mem_singleton_iff] at h7
      rw [h7, h3'] at h6
      exact hu (X.mem_K_ry Z.αK h6).symm
    have ht : 0 < t := ht
    have ht' : t < (1 / 2) ^ k := by rwa [← h7, X.gr _ _ ht] at hg
    -- `h` along the ray
    have h12 : ∀ v ∈ {α} ∪ Rb c (φ + 1 / 2) '' Ioc 0 (t / 2), h (f c v) = v := by
      refine branch_id h1.continuousOn h2 hcS (Z.seg_conn h10 (half_pos ht)) ?_ (Or.inl rfl) h3
      rintro v (hv | ⟨s, hs, rfl⟩)
      · rw [mem_singleton_iff] at hv; rw [hv, Z.fix]; exact Z.α_sk
      · refine Z.seg_sk h11 ht ht' (Or.inr ⟨2 * s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩)
        rw [X.step _ _ hs.1, show 2 * (φ + 1 / 2) = 2 * φ + ((1 : ℤ) : ℝ) by push_cast; ring,
            X.add _ _ (by linarith [hs.1])]
    have h13 := h12 (Rb c (φ + 1 / 2) (t / 2)) (Or.inr ⟨t / 2, ⟨half_pos ht, le_rfl⟩, rfl⟩)
    rw [X.step _ _ (half_pos ht), show 2 * (φ + 1 / 2) = 2 * φ + ((1 : ℤ) : ℝ) by push_cast; ring,
        mul_div_cancel₀ _ two_ne_zero, X.add _ _ ht, h7] at h13
    exact disjoint_left.1 (X.ry_disj huK Z.αK h5 h10 hu) h6 (Or.inr ⟨t / 2, half_pos ht, h13.symm⟩)
  exact fun w hw => key ⟨w, hw, rfl⟩

omit Z in
lemma clos_id {S T : Set ℂ} {h : ℂ → ℂ} (hS : IsOpen S) (hh : ContinuousOn h S)
    (hT : ∀ w ∈ T, h (f c w) = w) {x : ℂ} (hx : x ∈ closure T) (hfx : f c x ∈ S) :
    h (f c x) = x :=
  by
  have : (𝓝[T] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  have h1 : Tendsto (fun w => h (f c w)) (𝓝[T] x) (𝓝 (h (f c x))) :=
    ((hh.continuousAt (hS.mem_nhds hfx)).comp (f_cont c).continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds
  refine tendsto_nhds_unique (h1.congr' ?_) (tendsto_id.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with w hw using hT w hw

/-- **the stars shrink to `α`**, if the critical value is not in all of them -/
theorem star_point (hcS : c ∉ Sk Θ c α k) : ⋂ n, closure (Sk Θ c α n) ⊆ { α } :=
  by
  have X := Z.dyn
  obtain ⟨h, h1, h2, h3, h4, h5⟩ := Z.star_inv hcS
  set S := Sk Θ c α k with hS
  set E := ⋂ n, closure (Sk Θ c α n) with hE
  have hαE : α ∈ E := mem_iInter.2 fun n => subset_closure Z.α_sk
  have hneg : -α ∉ E := fun h6 =>
    by
    have h7 :=
      clos_id Z.sk_open h1.continuousOn h4 (mem_iInter.1 h6 (k + 1))
        (by rw [f_eq, neg_sq]; exact (congrArg (· ∈ S) Z.fix).mpr Z.α_sk)
    rw [f_eq, neg_sq, ← f_eq, Z.fix, h3] at h7
    exact Z.α0 (self_eq_neg.1 h7)
  have hfE : MapsTo (f c) E E := fun x hx =>
    mem_iInter.2 fun n => map_mem_closure (f_cont c) (mem_iInter.1 hx (n + 1)) Z.sk_map
  have hEK : E ⊆ fill c := fun x hx => by
    by_contra h6
    have h7 := Gr_pos h6
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one h7 (show (1 / 2 : ℝ) < 1 by norm_num)
    have h8 : Gr c x ≤ (1 / 2) ^ n :=
      closure_minimal (s := Sk Θ c α n) (t := {w | Gr c w ≤ (1 / 2) ^ n})
        (fun w hw => (cm_gr hw).le) (isClosed_le X.gc continuous_const) (mem_iInter.1 hx n)
    linarith
  have hES : E ⊆ S := fun x hx => by
    by_contra h6
    have h7 : x ∈ H Θ c { α }ᶜ k := by
      by_contra h
      obtain ⟨v, v1, v2⟩ :=
        mem_closure_iff.1 (mem_iInter.1 hx k) _ (Z.cm_open (D := { α }ᶜ) (n := k) (x := x))
          (mem_connectedComponentIn h)
      exact h6 (by
            rw [hS, Sk, Cm, connectedComponentIn_eq v2, ← connectedComponentIn_eq v1]
            exact mem_connectedComponentIn h)
    obtain ⟨h8, h9⟩ := (Z.K_H (hEK hx)).1 h7
    have hex : ∃ i, (f c)^[i] x = α := ⟨k, h9⟩
    classical
    have h10 := Nat.find_spec hex
    obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i + 1 :=
      Nat.exists_eq_succ_of_ne_zero fun h => h8 (by rw [h] at h10; exact h10)
    have h11 : (f c)^[i] x ≠ α := Nat.find_min hex (by omega)
    rw [hi, Function.iterate_succ_apply'] at h10
    have h12 := (f_pm (h10.trans Z.fix.symm)).resolve_left h11
    exact hneg (h12 ▸ hfE.iterate i hx)
  have hid : ∀ x ∈ E, h (f c x) = x := fun x hx =>
    clos_id Z.sk_open h1.continuousOn h4 (mem_iInter.1 hx (k + 1)) (hES (hfE hx))
  have hEc : IsCompact E :=
    (cm_bdd.isCompact_closure (s := Sk Θ c α 0)).of_isClosed_subset
      (isClosed_iInter fun _ => isClosed_closure)
      (iInter_subset _ 0)
        -- a conformal map of the star
  have hSu : S ≠ univ := fun h => hcS (h ▸ mem_univ c)
  obtain ⟨φ, hφ⟩ := LitRen.riem MilS.itf.riem Z.sk_open Z.sk_sc hSu Z.α_sk
  obtain ⟨χ, hχ, hm, hl, hr⟩ := hφ.exists_inv
  have hφm : MapsTo φ (ball 0 1) S := fun t ht => hφ.image.subset ⟨t, ht, rfl⟩
  have hχα : χ α = 0 := by have := hl 0 (mem_ball_self one_pos); rwa [hφ.zero] at this
  have b0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hgd : DifferentiableOn ℂ (fun t => χ (h (φ t))) (ball 0 1) :=
    hχ.comp (h1.comp hφ.diff hφm) fun t ht => h5 (hφm ht)
  have hd : ‖deriv (fun t => χ (h (φ t))) 0‖ < 1 :=
    by
    have d1 : HasDerivAt φ (deriv φ 0) 0 :=
      (hφ.diff.differentiableAt (isOpen_ball.mem_nhds b0)).hasDerivAt
    have d2 : HasDerivAt h (deriv h α) α :=
      (h1.differentiableAt (Z.sk_open.mem_nhds Z.α_sk)).hasDerivAt
    have d3 : HasDerivAt χ (deriv χ α) α :=
      (hχ.differentiableAt (Z.sk_open.mem_nhds Z.α_sk)).hasDerivAt
    have d4 : HasDerivAt (f c) (deriv (f c) α) α := by
      rw [(DynR.f_deriv c α).deriv]
      exact DynR.f_deriv c α
    have e1 : deriv χ α * deriv φ 0 = 1 :=
      by
      have a : HasDerivAt (fun t => χ (φ t)) (deriv χ α * deriv φ 0) 0 :=
        (by rw [hφ.zero]; exact d3 : HasDerivAt χ (deriv χ α) (φ 0)).comp 0 d1
      exact
        a.unique
          ((hasDerivAt_id 0).congr_of_eventuallyEq
            (by filter_upwards [isOpen_ball.mem_nhds b0] with t ht using hl t ht))
    have e2 : deriv (f c) α * deriv h α = 1 :=
      by
      have a : HasDerivAt (fun t => f c (h t)) (deriv (f c) α * deriv h α) α :=
        (by rw [h3]; exact d4 : HasDerivAt (f c) (deriv (f c) α) (h α)).comp α d2
      exact
        a.unique
          ((hasDerivAt_id α).congr_of_eventuallyEq
            (by filter_upwards [Z.sk_open.mem_nhds Z.α_sk] with t ht using h2 t ht))
    have a : HasDerivAt (fun t => χ (h (φ t))) (deriv χ α * (deriv h α * deriv φ 0)) 0 :=
      by
      have a1 : HasDerivAt (fun t => h (φ t)) (deriv h α * deriv φ 0) 0 :=
        (by rw [hφ.zero]; exact d2 : HasDerivAt h (deriv h α) (φ 0)).comp 0 d1
      exact (by rw [hφ.zero, h3]; exact d3 : HasDerivAt χ (deriv χ α) (h (φ 0))).comp 0 a1
    rw [a.deriv,
      show deriv χ α * (deriv h α * deriv φ 0) = deriv h α by
        linear_combination deriv h α * e1]
    have e3 : ‖deriv (f c) α‖ * ‖deriv h α‖ = 1 := by rw [← norm_mul, e2, norm_one]
    have := Z.rep
    by_contra! h6
    nlinarith [norm_nonneg (deriv h α)]
      -- the point of `E` farthest from `α`
  obtain ⟨x, hx, hmax⟩ :=
    hEc.exists_isMaxOn ⟨α, hαE⟩ (f := fun w => ‖χ w‖) (hχ.continuousOn.mono hES).norm
  have hfx := hfE hx
  have h6 : f c x = α := by
    by_contra hne
    have h7 : χ (f c x) ≠ 0 := fun h8 => hne (by rw [← hr _ (hES hfx), h8, hφ.zero])
    have h8 :=
      schwarz_strict hgd (fun t ht => hm (h5 (hφm ht)))
        (by show χ (h (φ 0)) = 0; rw [hφ.zero, h3, hχα]) hd (hm (hES hfx)) h7
    simp only [hr _ (hES hfx), hid x hx] at h8
    exact absurd (hmax hfx) (not_le.2 h8)
  have h7 : x = α := by rw [← hid x hx, h6, h3]
  intro w hw
  have h8 : ‖χ w‖ ≤ ‖χ x‖ := hmax hw
  rw [h7, hχα, norm_zero, norm_le_zero_iff] at h8
  rw [mem_singleton_iff, ← hr _ (hES hw), h8, hφ.zero]

/-- the stars are in a given neighborhood -/
theorem star_shrinks (hcS : c ∉ Sk Θ c α k) {O : Set ℂ} (hO : O ∈ 𝓝 α) :
    ∃ N, ∀ n ≥ N, closure (Sk Θ c α n) ⊆ O :=
  by
  obtain ⟨O', hO', ho, hα⟩ := _root_.mem_nhds_iff.1 hO
  obtain ⟨N, hN⟩ :=
    exists_subset_nhds_of_isCompact' (V := fun n => closure (Sk Θ c α n))
      (Antitone.directed_ge fun m n h => closure_mono (Z.sk_anti h))
      (fun n => cm_bdd.isCompact_closure) (fun n => isClosed_closure)
      (ho.mem_nhdsSet.2 ((Z.star_point hcS).trans (singleton_subset_iff.2 hα)))
  exact ⟨N, fun n hn => (closure_mono (Z.sk_anti hn)).trans (hN.trans hO')⟩

/-- **the pieces at an iterated preimage of `α` shrink to it** -/
theorem pieces_shrink (hcS : c ∉ Sk Θ c α k) {z : ℂ} {s : ℕ} (hz : (f c)^[s] z = α)
    {O : Set ℂ} (hO : O ∈ 𝓝 z) :
    ∃ N, ∀ n ≥ N, ∀ x, x ∉ G Θ n c → z ∈ closure (P Θ n c x) → closure (P Θ n c x) ⊆ O :=
  by
  have hzK : z ∈ fill c := iter_K s (by rw [hz]; exact Z.αK)
  have hsc : Continuous (f c)^[s] := (f_cont c).iterate s
  have hfin : ((f c)^[s] ⁻¹' { α }).Finite :=
    RayL.finite_pre c s
      (finite_singleton α)
        -- a circle around `z` without preimages of `α`
  obtain ⟨r, hr, hrO, hrf⟩ :
    ∃ r > 0, closedBall z r ⊆ O ∧ ∀ w ∈ sphere z r, (f c)^[s] w ≠ α :=
    by
    obtain ⟨r₀, hr₀, h1⟩ := nhds_basis_closedBall.mem_iff.1 hO
    obtain ⟨r, ⟨h2, h3⟩, h4⟩ :=
      ((Ioo_infinite hr₀).sdiff (hfin.image fun w => dist w z)).nonempty
    exact
      ⟨r, h2, (closedBall_subset_closedBall h3.le).trans h1, fun w hw h5 => h4 ⟨w, h5, hw⟩⟩
  have hV : ((f c)^[s] '' sphere z r)ᶜ ∈ 𝓝 α :=
    ((isCompact_sphere z r).image hsc).isClosed.isOpen_compl.mem_nhds
      (by rintro ⟨w, hw, h⟩; exact hrf w hw h)
  obtain ⟨N, hN⟩ := Z.star_shrinks hcS hV
  refine ⟨N + s, fun n hn x hx hzx => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + s :=
    ⟨n - s, by omega⟩
      -- a point of `K`-like potential in the piece
  obtain ⟨v, hv1, hv2⟩ :=
    mem_closure_iff.1 hzx {w | Gr c w < (1 / 2) ^ (m + s)}
      (isOpen_lt Z.dyn.gc continuous_const)
      (by change Gr c z < (1 / 2) ^ (m + s); rw [Gr_fill hzK]; positivity)
  rw [← P_same hv2] at hzx ⊢
  have hvG : v ∉ G Θ (m + s) c := connectedComponentIn_subset _ _ hv2
  have h0 : G Θ (m + s) c = (f c)^[s] ⁻¹' G Θ m c := by
    ext w
    change (f c)^[m + s] w ∈ G0 Θ c ↔ (f c)^[m] ((f c)^[s] w) ∈ G0 Θ c
    rw [Function.iterate_add_apply]
  have h1 : (f c)^[s] '' P Θ (m + s) c v ⊆ P Θ m c ((f c)^[s] v) :=
    by
    refine
      (isPreconnected_connectedComponentIn.image _
            hsc.continuousOn).subset_connectedComponentIn
        ⟨v, P_mem hvG, rfl⟩ ?_
    rintro _ ⟨w, hw, rfl⟩ h
    exact connectedComponentIn_subset _ _ hw (h0 ▸ h)
  have h2 : α ∈ closure (P Θ m c ((f c)^[s] v)) :=
    closure_mono h1
      (by rw [← hz]; exact image_closure_subset_closure_image hsc ⟨z, hzx, rfl⟩)
  have h3 : Gr c ((f c)^[s] v) < (1 / 2) ^ m :=
    by
    have : Gr c v < (1 / 2) ^ (m + s) := hv1
    rw [Gr_iter_eq]
    calc
      2 ^ s * Gr c v < 2 ^ s * (1 / 2) ^ (m + s) := by gcongr
      _ = (1 / 2) ^ m := by rw [pow_add, mul_left_comm, ← mul_pow]; norm_num
  have h4 : ∀ w ∈ closure (P Θ (m + s) c v), w ∉ sphere z r := fun w hw hws =>
    by
    have h5 : (f c)^[s] w ∈ closure (Sk Θ c α m) :=
      closure_mono (h1.trans (Z.piece_sk h3 h2))
        (image_closure_subset_closure_image hsc ⟨w, hw, rfl⟩)
    exact
      hN m (by omega) h5
        ⟨w, hws, rfl⟩
          -- a connected set that does not meet the circle
  have h5 : closure (P Θ (m + s) c v) ⊆ ball z r :=
    by
    refine
      (isPreconnected_connectedComponentIn.closure).subset_of_closure_inter_subset
        isOpen_ball ⟨z, hzx, mem_ball_self hr⟩ ?_
    rintro w ⟨hw, hwc⟩
    exact lt_of_le_of_ne (closure_ball_subset_closedBall hw) fun h => h4 w hwc h
  exact h5.trans (ball_subset_closedBall.trans hrO)

end Pz
end MLC.Yoc
