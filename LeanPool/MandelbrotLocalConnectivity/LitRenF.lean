/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.LitRenC
public import LeanPool.MandelbrotLocalConnectivity.LitRenE

/-! # The small filled Julia set of a quadratic-like restriction of `f_c^p`

Fifth part of the proof of `Lit.LitRen` (notes-review/LitRen-proof.md, sections 0 and 1). `K = Kf
F U`, `F = f_c^p`.
* `K_fill`, `K_surj`, `inj_i`: `K ⊆ K(f_c)`, `F(K) = K`, and `f^(p-i)` is injective on `f^i(K)`
  for `1 ≤ i`;
* `one_point`: there is a fixed point `b ∈ K` of `F` such that `K \ {b}` is connected, and every
  ray fixed by `F` that lands on `K` lands at `b`.
-/

public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.LitRen
open MLC.HC MLC.Lit MLC.Fib MLC.StarRot MLC.ParamFacts
open MLC.Pseudo (Lands)
open MLC.Prim (fill)

/-- removing a point: transfer by an injective continuous map of a compact set -/
lemma conn_pull {A : Set ℂ} {φ : ℂ → ℂ} {y : ℂ} (hA : IsCompact A) (hc : ContinuousOn φ A)
    (hi : InjOn φ A) (h : IsConnected (φ '' A \ {φ y})) (hy : y ∈ A) :
    IsConnected (A \ { y }) :=
  by
  set g := Function.invFunOn φ A with hg
  have hgl : ∀ x ∈ A, g (φ x) = x := fun x hx => hi.leftInvOn_invFunOn hx
  have hgc : ContinuousOn g (φ '' A) :=
    by
    rw [continuousOn_iff_isClosed]
    intro C hC
    refine
      ⟨φ '' (A ∩ C),
        ((hA.inter_right hC).image_of_continuousOn (hc.mono inter_subset_left)).isClosed,
        ?_⟩
    ext z; constructor
    · rintro ⟨h1, x, hx, rfl⟩
      rw [mem_preimage, hgl x hx] at h1
      exact ⟨⟨x, ⟨hx, h1⟩, rfl⟩, x, hx, rfl⟩
    · rintro ⟨⟨x, ⟨hx, h1⟩, rfl⟩, -⟩
      exact ⟨by rw [mem_preimage, hgl x hx]; exact h1, x, hx, rfl⟩
  have e : A \ { y } = g '' (φ '' A \ {φ y}) :=
    by
    ext z; constructor
    · rintro ⟨hz, hzy⟩
      exact ⟨φ z, ⟨⟨z, hz, rfl⟩, fun h1 => hzy (hi hz hy h1)⟩, hgl z hz⟩
    · rintro ⟨_, ⟨⟨x, hx, rfl⟩, h1⟩, rfl⟩
      rw [hgl x hx]; exact ⟨hx, fun h2 => h1 (by rw [mem_singleton_iff.1 h2]; rfl)⟩
  rw [e]; exact h.image _ (hgc.mono sdiff_subset)

section
variable {c : ℂ} {p : ℕ} {U V : Set ℂ}

/-- the small filled Julia set is contained in the large one -/
lemma K_fill (hp : 0 < p) (h : TopQL c p U V) : Kf (f c)^[p] U ⊆ fill c :=
  by
  intro z hz
  have hb : Bornology.IsBounded (⋃ j ∈ Finset.range p, (f c)^[j] '' closure U) :=
    (Finset.isCompact_biUnion _ fun j _ =>
        h.2.2.2.2.1.image (Pseudo.f_iter_diff c j).continuous).isBounded
  refine hb.subset ?_
  rintro _ ⟨m, rfl⟩
  refine
    mem_iUnion₂.2
      ⟨m % p, Finset.mem_range.2 (Nat.mod_lt _ hp), ((f c)^[p])^[m / p] z,
        subset_closure (hz _), ?_⟩
  rw [← Function.iterate_mul, ← Function.iterate_add_apply, Nat.mod_add_div]

lemma mem_M_of (hp : 0 < p) (h : TopQL c p U V) (h0 : (0 : ℂ) ∈ Kf (f c)^[p] U) : c ∈ M :=
  K_fill hp h h0

lemma K_compact (hRM : Ident.RiemannMapping) (hp : 0 < p) (h : TopQL c p U V) :
    IsCompact (Kf (f c)^[p] U) :=
  (ql_of_top hRM hp h).isCompact_Kf

lemma K_surj (hRM : Ident.RiemannMapping) (hp : 0 < p) (h : TopQL c p U V) {v : ℂ}
    (hv : v ∈ Kf (f c)^[p] U) : ∃ u ∈ Kf (f c)^[p] U, (f c)^[p] u = v :=
  by
  have h1 : v ∈ V := h.2.2.2.2.2.1 (subset_closure (hv 0))
  rw [← Primitive.ql_image (ql_of_top hRM hp h)] at h1
  obtain ⟨u, hu, rfl⟩ := h1
  refine ⟨u, fun n => ?_, rfl⟩
  rcases n with _ | n
  · exact hu
  · rw [Function.iterate_succ_apply]; exact hv n

lemma split_iter {i : ℕ} (hi : i ≤ p) (u : ℂ) : (f c)^[p - i] ((f c)^[i] u) = (f c)^[p] u :=
  by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hi]

lemma inj_i (hp : 0 < p) (h : TopQL c p U V) {i : ℕ} (hi : 1 ≤ i) (hip : i ≤ p) :
    InjOn (f c)^[p - i] ((f c)^[i] '' Kf (f c)^[p] U) :=
  by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ he
  rw [split_iter hip, split_iter hip] at he
  rcases (show v = u ∨ v = -u from top_pm hp h (hu 0) (hv 0) he) with h1 | h1
  · rw [h1]
  · rw [h1, Pseudo.f_iter_even c u hi]

lemma img_i (hRM : Ident.RiemannMapping) (hp : 0 < p) (h : TopQL c p U V) {i : ℕ}
    (hip : i ≤ p) : (f c)^[p - i] '' ((f c)^[i] '' Kf (f c)^[p] U) = Kf (f c)^[p] U :=
  by
  ext z; constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; rw [split_iter hip]; exact Kf_maps hu
  · intro hz
    obtain ⟨u, hu, rfl⟩ := K_surj hRM hp h hz
    exact ⟨_, ⟨u, hu, rfl⟩, split_iter hip u⟩

lemma comm_iter (i : ℕ) (u : ℂ) : (f c)^[p] ((f c)^[i] u) = (f c)^[i] ((f c)^[p] u) := by
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm]

lemma inv_i (i : ℕ) {z : ℂ} (hz : z ∈ (f c)^[i] '' Kf (f c)^[p] U) :
    (f c)^[p] z ∈ (f c)^[i] '' Kf (f c)^[p] U :=
  by
  obtain ⟨u, hu, rfl⟩ := hz
  exact ⟨_, Kf_maps hu, (comm_iter i u).symm⟩

lemma img_fill (hp : 0 < p) (h : TopQL c p U V) (i : ℕ) : (f c)^[i] '' Kf (f c)^[p] U ⊆ fill c := by
  rintro _ ⟨u, hu, rfl⟩; exact Prim.fill_iter (K_fill hp h hu) i

end

variable {Φ : ℂ → ℂ} {Y : ℂ → ℂ → ℂ} {R : ℂ → ℝ → ℝ → ℂ} {c : ℂ} {p : ℕ} {U V : Set ℂ}

lemma Gr_pos {y z : ℂ} (h : z ∉ fill y) : 0 < FinOrb.Gr y z := by
  refine lt_of_le_of_ne (FinOrb.Gr_nonneg y z) fun h1 => h ?_
  have h2 : z ∈ Two.Kf y := by rw [RootActual.Kf_eq]; exact h1.symm
  exact h2

/-- every point outside `K(f_c)` is on a ray -/
lemma ray_surj (hY : RecordWire.Boe Y)
    (hRY : ∀ c ∈ M, ∀ θ t : ℝ, 0 < t → R c θ t = Crossing.rayG (fun w => Y w c) θ t)
    (hc : c ∈ M) {z : ℂ} (hz : z ∉ fill c) : ∃ θ, z = R c θ (FinOrb.Gr c z) :=
  by
  have h0 : FinOrb.Gr c 0 = 0 := Gr_fill (zero_fill hc)
  have hp := Gr_pos hz
  obtain ⟨w, h1, h2, rfl⟩ := boe_surj hY c z (by rwa [h0])
  have h3 : FinOrb.Gr c (Y w c) = Real.log ‖w‖ := hY.gr w c h1 h2
  refine ⟨w.arg / (2 * Real.pi), ?_⟩
  rw [hRY c hc _ _ hp, Crossing.rayG, h3]
  have hw : w ≠ 0 := fun h => by rw [h, norm_zero] at h1; linarith
  have e :
    ((Real.log ‖w‖ : ℝ) : ℂ) + 2 * Real.pi * I * ((w.arg / (2 * Real.pi) : ℝ) : ℂ) =
      Complex.log w :=
    by
    rw [Complex.log]; push_cast
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  change Y w c = Y _ c
  rw [e, Complex.exp_log hw]

/-- **The point `b` of the small filled Julia set.** -/
theorem Hyps.one_point (H : Hyps Φ Y R) (hS : StrExists) (hp : 0 < p) (h : TopQL c p U V)
    (hK : IsConnected (Kf (f c)^[p] U)) :
    ∃ b ∈ Kf (f c)^[p] U, (f c)^[p] b = b ∧ IsConnected (Kf (f c)^[p] U \ {b}) ∧ ∀ θ : ℝ,
        (∃ m : ℤ, 2 ^ p * θ = θ + m) → ∀ w ∈ Kf (f c)^[p] U, Lands R c θ w → w = b := by
  have h0 := zero_mem_Kf H.riem hp h hK
  have hcM := mem_M_of hp h h0
  have hcomp := K_compact H.riem hp h
  obtain ⟨y, N, ψ, C, hN, hKN, hψ, hψi, -, -, hconj, himg, -⟩ := hS _ U V (ql_of_top H.riem hp h)
      h0 hK
  set F := (f c)^[p]
  set K := Kf F U
  have himg' : ψ '' K = fill (y : ℂ) := himg
  -- the landing point of the ray `0`
  obtain ⟨b', b1, b2, -⟩ := H.rays.land_per y y.property 0 1 one_pos ⟨0, by simp⟩
  have hY0 : FinOrb.Gr (y : ℂ) 0 = 0 := Gr_fill (zero_fill y.property)
  have hb' : Tendsto (Crossing.rayG (fun w => Y w y) 0) (𝓝[>] 0) (𝓝 b') := by
    refine Tendsto.congr' ?_ b1
    filter_upwards [self_mem_nhdsWithin] with t ht using H.eq y y.property 0 t ht
  have hb'K : b' ∈ fill (y : ℂ) := by
    have h2 : ∀ n, (f (y : ℂ))^[n] b' = b' := fun n => by have := Function.iterate_fixed b2 n; rwa
        [← Function.iterate_mul, one_mul] at this
    change Bornology.IsBounded (range fun n => (f (y : ℂ))^[n] b')
    refine (Bornology.isBounded_singleton (x := b')).subset ?_
    rintro _ ⟨n, rfl⟩; exact h2 n
  rw [← himg'] at hb'K
  obtain ⟨b, hb, rfl⟩ := hb'K
  have hFb : F b = b := by
    have h1 := hconj b (hKN hb) (hKN (Kf_maps hb))
    rw [show f (y : ℂ) (ψ b) = ψ b from b2] at h1
    exact hψi (hKN (Kf_maps hb)) (hKN hb) h1
  refine ⟨b, hb, hFb, ?_, fun θ ⟨m, hm⟩ w hw hl => ?_⟩
  · refine conn_pull hcomp (hψ.mono hKN) (hψi.mono hKN) ?_ hb
    rw [himg']; exact H.mcm.beta y y.property _ b1
  · have X := H.dyn hcM
    refine hψi (hKN hw) (hKN hb) ?_
    -- a part of the ray in `N`
    obtain ⟨T, hT, hTN⟩ : ∃ T : ℝ, 0 < T ∧ ∀ t ∈ Ioo 0 T, R c θ t ∈ N := by
      have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), R c θ t ∈ N := hl.eventually (hN.mem_nhds (hKN hw))
      obtain ⟨T, hT, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
      exact ⟨T, hT, fun t ht => h2 ht⟩
    have hq : (2 : ℝ) ≤ 2 ^ p := by simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) hp
    refine arc_lands H.boe hY0 hb' (γ := fun t => ψ (R c θ t)) hT hq ?_ (fun t ht => ?_)
        (fun t ht h1 => ?_) ?_
    · exact hψ.comp ((X.cray θ).mono fun t ht => ht.1) fun t ht => hTN t ht
    · refine Gr_pos fun h1 => ?_
      rw [← himg'] at h1
      obtain ⟨k, hk, he⟩ := h1
      exact X.esc θ t ht.1 (hψi (hKN hk) (hTN t ht) he ▸ K_fill hp h hk)
    · have h2 : F (R c θ t) = R c θ (2 ^ p * t) := by
        change (f c)^[p] (R c θ t) = _
        rw [X.step_iter p θ t ht, hm]; exact X.add _ _ (by positivity)
      have h3 : t ∈ Ioo 0 T := ⟨ht, by nlinarith⟩
      have h4 := hconj _ (hTN t h3) (by rw [h2]; exact hTN _ ⟨by positivity, h1⟩)
      rw [h2] at h4; exact h4.symm
    · have h1 : ContinuousAt ψ w := hψ.continuousAt (hN.mem_nhds (hKN hw))
      exact h1.tendsto.comp hl

end MLC.LitRen
