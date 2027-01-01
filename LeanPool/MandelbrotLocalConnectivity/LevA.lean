/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.HybridLeaf
public import LeanPool.MandelbrotLocalConnectivity.LitA
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-! # Quadratic-like restrictions under a topological conjugacy

`g = f_c^n` is conjugate to `f_x` by a homeomorphism `ψ` near a compact set, and `f_x^q : A₂ → A`
is quadratic-like. Then `f_c^(nq)` has the quadratic-like restriction `ψ⁻¹(A₂) → ψ⁻¹(A)`
(`pull_top`).
`Lit.TopQL` speaks of topological disks only, so nothing is needed about quasiconformal maps. -/

public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Lev
open MLC.HC MLC.Lit

/-- a homeomorphic image of a simply connected set is simply connected -/
lemma sc_img {S : Set ℂ} {s ψ : ℂ → ℂ} (hS : IsSimplyConnected S) (hs : ContinuousOn s S)
    (hψ : ContinuousOn ψ (s '' S)) (hl : ∀ z ∈ S, ψ (s z) = z) :
    IsSimplyConnected (s '' S) :=
  by
  have hm : MapsTo ψ (s '' S) S := by rintro _ ⟨z, hz, rfl⟩; rw [hl z hz]; exact hz
  let e : (s '' S : Set ℂ) ≃ₜ S :=
    { toFun := hm.restrict, invFun := (mapsTo_image s S).restrict
      left_inv := by rintro ⟨_, z, hz, rfl⟩; exact Subtype.ext (congrArg s (hl z hz))
      right_inv := fun z => Subtype.ext (hl z z.property)
      continuous_toFun := hψ.mapsToRestrict hm, continuous_invFun := hs.mapsToRestrict _ }
  have := hS.simplyConnectedSpace
  have h2 : SimplyConnectedSpace (s '' S : Set ℂ) := e.toHomotopyEquiv.simplyConnectedSpace
  exact h2

/-- a conjugacy to `f_y` carries the critical point `0` of an even map to `0` -/
lemma crit_zero {g ψ : ℂ → ℂ} {N : Set ℂ} {y : ℂ} (hN : N ∈ 𝓝 (0 : ℂ))
    (hc : ContinuousAt ψ 0) (hi : InjOn ψ N) (he : ∀ z, g (-z) = g z)
    (h : ∀ z ∈ N, ψ (g z) = f y (ψ z)) : ψ 0 = 0 :=
  by
  have h1 : Tendsto (fun z : ℂ => ψ (-z) + ψ z) (𝓝[≠] 0) (𝓝 (ψ 0 + ψ 0)) :=
    by
    refine Tendsto.mono_left (Tendsto.add ?_ hc) nhdsWithin_le_nhds
    have : Tendsto (fun z : ℂ => -z) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg (G := ℂ)).tendsto 0
    exact hc.tendsto.comp this
  have hN' : ∀ᶠ z : ℂ in 𝓝 0, -z ∈ N :=
    by
    have : Tendsto (fun z : ℂ => -z) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg (G := ℂ)).tendsto 0
    exact this hN
  have h2 : (fun z : ℂ => ψ (-z) + ψ z) =ᶠ[𝓝[≠] 0] fun _ => 0 :=
    by
    filter_upwards [nhdsWithin_le_nhds hN, nhdsWithin_le_nhds hN', self_mem_nhdsWithin] with
      z h3 h4 h5
    have h6 : f y (ψ (-z)) = f y (ψ z) := by rw [← h _ h3, ← h _ h4, he]
    have h7 : (ψ (-z) - ψ z) * (ψ (-z) + ψ z) = 0 := by unfold f at h6; linear_combination h6
    rcases mul_eq_zero.1 h7 with h8 | h8
    · exact absurd (hi h4 h3 (sub_eq_zero.1 h8)) fun e => h5 (self_eq_neg.1 e.symm)
    · exact h8
  have h3 := tendsto_nhds_unique (h1.congr' h2) tendsto_const_nhds
  exact add_self_eq_zero.1 h3

/-- the derivative of an iterate vanishes iff the orbit meets a critical point -/
lemma deriv_iter_zero {g : ℂ → ℂ} (hg : Differentiable ℂ g) (q : ℕ) (z : ℂ) :
    deriv g^[q] z = 0 ↔ ∃ j < q, deriv g (g^[j] z) = 0 := by
  induction q with
  | zero => simp
  | succ q
    ih =>
    rw [Function.iterate_succ',
      deriv_comp _ hg.differentiableAt (hg.iterate q).differentiableAt, mul_eq_zero, ih]
    constructor
    · rintro (h | ⟨j, h1, h2⟩)
      exacts [⟨q, Nat.lt_succ_self q, h⟩, ⟨j, by omega, h2⟩]
    · rintro ⟨j, h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | rfl
      exacts [Or.inr ⟨j, h, h2⟩, Or.inl h2]

section
variable {c x : ℂ} {n q : ℕ} {ψ : ℂ → ℂ} {N N' A₂ A : Set ℂ}

/-- **The pull-back of a quadratic-like restriction by a topological conjugacy.** -/
theorem pull_top (hN' : IsOpen N') (h0 : (0 : ℂ) ∈ N') (hNN : N' ⊆ N) (hc : ContinuousOn ψ N')
    (hi : InjOn ψ N) (hz : ψ 0 = 0)
    (hj : ∀ z ∈ N', ∀ j ≤ q, ((f c)^[n])^[j] z ∈ N ∧ ψ (((f c)^[n])^[j] z) = (f x)^[j] (ψ z))
    (hcr : ∀ z ∈ N', ∀ j < q, deriv (f c)^[n] (((f c)^[n])^[j] z) = 0 → ((f c)^[n])^[j] z = 0)
    (B : TopQL x q A₂ A) (hA : A ⊆ ψ '' N') :
    TopQL c (n * q) (N' ∩ ψ ⁻¹' A₂) (N' ∩ ψ ⁻¹' A) ∧ Kf (f c)^[n * q] (N' ∩ ψ ⁻¹' A₂) =
        N' ∩ ψ ⁻¹' Kf (f x)^[q] A₂ := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := B
  have hi' := hi.mono hNN
  have hAA : A₂ ⊆ A := subset_closure.trans a6
  -- the inverse of `ψ`
  let s := Function.invFunOn ψ N'
  have hsm : ∀ w ∈ ψ '' N', s w ∈ N' ∧ ψ (s w) = w := fun w hw => ⟨Function.invFunOn_mem hw,
      Function.invFunOn_eq hw⟩
  have hsl : ∀ z ∈ N', s (ψ z) = z := fun z hz => hi' (hsm _ ⟨z, hz, rfl⟩).1 hz (hsm _ ⟨z, hz,
      rfl⟩).2
  have hsc : ContinuousOn s (ψ '' N') := by
    rw [continuousOn_open_iff (IsOpen.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ)
        hN' hc hi' rfl)]
    intro O hO
    have : ψ '' N' ∩ s ⁻¹' O = ψ '' (N' ∩ O) := by
      ext w; constructor
      · rintro ⟨⟨z, hz, rfl⟩, h⟩; rw [mem_preimage, hsl z hz] at h; exact ⟨z, ⟨hz, h⟩, rfl⟩
      · rintro ⟨z, ⟨hz, h⟩, rfl⟩; exact ⟨⟨z, hz, rfl⟩, by rw [mem_preimage, hsl z hz]; exact h⟩
    rw [this]
    exact IsOpen.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ) (hN'.inter hO) (hc.mono
        inter_subset_left) (hi'.mono inter_subset_left) rfl
  have him : ∀ S ⊆ ψ '' N', N' ∩ ψ ⁻¹' S = s '' S := fun S hS => by
    ext z; constructor
    · rintro ⟨h1, h2⟩; exact ⟨_, h2, hsl z h1⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨(hsm w (hS hw)).1, by rw [mem_preimage, (hsm w (hS hw)).2]; exact
      hw⟩
  have hsimp : ∀ S ⊆ ψ '' N', IsSimplyConnected S → IsSimplyConnected (N' ∩ ψ ⁻¹' S) :=
      fun S hS h => by
    rw [him S hS]
    exact sc_img h (hsc.mono hS) (hc.mono (by rw [← him S hS]; exact inter_subset_left))
        fun z hz => (hsm z (hS hz)).2
  have hcl : IsCompact (N' ∩ ψ ⁻¹' closure A₂) :=
    by rw [him _ (a6.trans hA)]; exact a5.image_of_continuousOn (hsc.mono (a6.trans hA))
  have hcs : closure (N' ∩ ψ ⁻¹' A₂) ⊆ N' ∩ ψ ⁻¹' closure A₂ := closure_minimal
      (inter_subset_inter_right _ (preimage_mono subset_closure)) hcl.isClosed
  -- a point whose image under `ψ` is in `A` is in `N'`
  have back : ∀ z ∈ N, ψ z ∈ A → z ∈ N' := fun z hz h => by
    obtain ⟨z', h1, h2⟩ := hA h
    rw [← hi (hNN h1) hz h2]; exact h1
  have hit : (f c)^[n * q] = ((f c)^[n])^[q] := Function.iterate_mul _ _ _
  have hq := fun z hz => hj z hz q le_rfl
  have hmaps : MapsTo (f c)^[n * q] (N' ∩ ψ ⁻¹' A₂) (N' ∩ ψ ⁻¹' A) := fun z hz => by
    have h1 : ψ ((f c)^[n * q] z) ∈ A := by rw [hit, (hq z hz.1).2]; exact a7 hz.2
    exact ⟨back _ (by rw [hit]; exact (hq z hz.1).1) h1, h1⟩
  refine ⟨⟨hc.isOpen_inter_preimage hN' a1, hc.isOpen_inter_preimage hN' a2, hsimp _ (hAA.trans
      hA) a3, hsimp _ hA a4, hcl.of_isClosed_subset isClosed_closure hcs,
    hcs.trans (inter_subset_inter_right _ (preimage_mono a6)), hmaps, fun C hC hCc => ?_, ⟨h0,
        by rw [mem_preimage, hz]; exact a9⟩, fun z hz' hd => ?_, fun v hv => ?_⟩, ?_⟩
  · -- properness
    have hC' : ψ '' C ⊆ A := by rintro _ ⟨z, hz, rfl⟩; exact (hC hz).2
    have h1 := a8 _ hC' (hCc.image_of_continuousOn (hc.mono fun z hz => (hC hz).1))
    have h2 : A₂ ∩ (f x)^[q] ⁻¹' (ψ '' C) ⊆ ψ '' N' := inter_subset_left.trans (hAA.trans hA)
    have e : N' ∩ ψ ⁻¹' A₂ ∩ (f c)^[n * q] ⁻¹' C = N' ∩ ψ ⁻¹' (A₂ ∩ (f x)^[q] ⁻¹' (ψ '' C)) := by
      ext z; constructor
      · rintro ⟨⟨h3, h4⟩, h5⟩
        exact ⟨h3, h4, _, h5, by rw [hit]; exact (hq z h3).2⟩
      · rintro ⟨h3, h4, w, hw, h5⟩
        refine ⟨⟨h3, h4⟩, ?_⟩
        rw [← (hq z h3).2] at h5
        have := hi (hNN (hC hw).1) (hq z h3).1 h5
        rw [mem_preimage, hit, ← this]; exact hw
    rw [e, him _ h2]
    exact h1.image_of_continuousOn (hsc.mono h2)
  · -- the critical point
    rw [hit, deriv_iter_zero (Pseudo.f_iter_diff c n)] at hd
    obtain ⟨j, hjq, h1⟩ := hd
    have h2 := hcr z hz'.1 j hjq h1
    have h3 := (hj z hz'.1 j hjq.le).2
    rw [h2, hz] at h3
    have h4 : ψ z = 0 := a10 _ hz'.2 ((deriv_iter_zero (FinOrb.differentiable_f x) q _).2 ⟨j, hjq,
        by rw [← h3, (FinOrb.hasDerivAt_f _ _).deriv, mul_zero]⟩)
    exact hi (hNN hz'.1) (hNN h0) (h4.trans hz.symm)
  · -- the fibres
    refine le_trans ?_ (a11 (ψ v) hv.2)
    have hh : InjOn ψ (N' ∩ ψ ⁻¹' A₂ ∩ (f c)^[n * q] ⁻¹' {v}) := hi'.mono fun z hz => hz.1.1
    rw [← hh.encard_image]
    refine encard_le_encard ?_
    rintro _ ⟨z, ⟨h1, h2⟩, rfl⟩
    refine ⟨h1.2, ?_⟩
    have h3 : ((f c)^[n])^[q] z = v := by rw [← hit]; exact h2
    rw [mem_preimage, mem_singleton_iff, ← (hq z h1.1).2, h3]
  · -- the filled Julia set
    have key : ∀ k z, (∀ i < k, ((f c)^[n * q])^[i] z ∈ N' ∩ ψ ⁻¹' A₂) → z ∈ N' → ψ (((f c)^[n *
        q])^[k] z) = ((f x)^[q])^[k] (ψ z) := fun k => by
      induction k with
      | zero => exact fun z _ _ => rfl
      | succ k ih =>
        intro z h1 h2
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih z (fun i hi => h1 i
            (by omega)) h2, hit]
        exact (hq _ (by rw [← hit]; exact (h1 k (Nat.lt_succ_self k)).1)).2
    ext z; constructor
    · intro h
      exact ⟨(h 0).1, fun k => by rw [← key k z (fun i _ => h i) (h 0).1]; exact (h k).2⟩
    · rintro ⟨h1, h2⟩ k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        have h3 : ψ (((f c)^[n * q])^[k] z) ∈ A₂ := by rw [key k z ih h1]; exact h2 k
        rcases k with _ | k
        · exact ⟨h1, h3⟩
        · have := hmaps (ih k (Nat.lt_succ_self k))
          rw [← Function.iterate_succ_apply' (f := (f c)^[n * q])] at this
          exact ⟨this.1, h3⟩

end
end MLC.Lev
