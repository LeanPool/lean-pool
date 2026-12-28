/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WyL
public import LeanPool.MandelbrotLocalConnectivity.WxH
public import LeanPool.MandelbrotLocalConnectivity.Wr5A

/-!
# The Wave Lemma, part M: marks

* `Dsk.germ`: two lifts of a curve differ by an integer near the end. `Dsk.uniq`: so do two marks
  of a ray.
* `Dsk.exists_mark`: a ray that lands in `r '' A` has a mark.
* `mark_chi`: marks downstairs give marks upstairs, through `χ`.
* `mark_e`: marks on the strip of the big preimage go to marks, `x ↦ e x`, `θ ↦ 2^m θ`;
  `mark_e_inj`: different rays over one ray have different marks; `mark_e_lift`: all points over a
  mark are marks.
-/

public section

open Set Filter Topology Metric Complex Function
open scoped Real ENNReal

namespace MLC.Wy
open MLC.Funnel MLC.Tw MLC.Fl MLC.CoverFacts MLC.CanonProof MLC.Delay MLC.FinOrb MLC.Rg
  MLC.PBw MLC.Wd MLC.Wv MLC.StarRot
open MLC.Btt (Rb)
open MLC.Prim (fill)

section
variable {c : ℂ} {D A : Set ℂ} {r Q : ℂ → ℂ} {h : ℝ}

lemma im_small {g : ℝ → ℂ} {x : ℝ} (hg : Tendsto g (𝓝[>] 0) (𝓝 (x : ℂ))) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ s in 𝓝[>] (0 : ℝ), (g s).im < ε :=
  ((continuous_im.tendsto (x : ℂ)).comp hg).eventually_lt_const (by simpa using hε)

/-- two lifts of one curve differ by an integer near the end -/
theorem Dsk.germ (C : Dsk c D r A Q h) {g₁ g₂ : ℝ → ℂ} {x₁ x₂ : ℝ}
    (h1 : Tendsto g₁ (𝓝[>] 0) (𝓝 (x₁ : ℂ))) (h2 : Tendsto g₂ (𝓝[>] 0) (𝓝 (x₂ : ℂ)))
    (he : ∀ᶠ s in 𝓝[>] (0 : ℝ), g₁ s ∈ S h ∧ g₂ s ∈ S h ∧ r (Q (g₁ s)) = r (Q (g₂ s))) :
    ∃ m : ℤ, x₂ = x₁ + m ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ), g₂ s = g₁ s + m :=
  by
  obtain ⟨O, o1, o2, o3, o4⟩ := C.near
  obtain ⟨ε, e1, e2⟩ := C.ac.low O o1 o2
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ k : ℤ, g₂ s = g₁ s + k :=
    by
    filter_upwards [he, im_small h1 e1, im_small h2 e1] with s ⟨a1, a2, a3⟩ a4 a5
    exact C.fib _ a1 _ a2 (o4 (e2 _ a1 a4) (e2 _ a2 a5) a3)
  have hlim := h2.sub h1
  have hcl : IsClosed (range fun k : ℤ => (k : ℂ)) := Complex.isClosed_range_intCast
  obtain ⟨m, hm⟩ :=
    hcl.mem_of_tendsto hlim (hev.mono fun s ⟨k, hk⟩ => ⟨k, by simp only; rw [hk]; ring⟩)
  have hm : (m : ℂ) = x₂ - x₁ := hm
  refine ⟨m, ?_, ?_⟩
  · have h3 : ((m : ℝ) : ℂ) = ((x₂ - x₁ : ℝ) : ℂ) := by push_cast; exact hm
    linarith [ofReal_inj.1 h3]
  · rw [← hm] at hlim
    filter_upwards [hev, hlim (ball_mem_nhds _ one_pos)] with s ⟨k, hk⟩ h4
    have h5 : ‖((k - m : ℤ) : ℂ)‖ < 1 :=
      by
      have := mem_ball_iff_norm.1 (show g₂ s - g₁ s ∈ ball (m : ℂ) 1 from h4)
      rw [hk] at this; push_cast; convert this using 2; ring
    rw [Complex.norm_intCast] at h5
    have h6 : |k - m| < 1 := by exact_mod_cast h5
    have h7 : k = m := by rw [Int.abs_lt_one_iff] at h6; omega
    rw [hk, h7]

theorem Dsk.uniq (C : Dsk c D r A Q h) {θ x₁ x₂ : ℝ} (h1 : Rm c r Q h θ x₁)
    (h2 : Rm c r Q h θ x₂) : ∃ m : ℤ, x₂ = x₁ + m :=
  by
  obtain ⟨ε, e0, g, -, g2, g3⟩ := h1
  obtain ⟨ε', e0', g', -, g2', g3'⟩ := h2
  obtain ⟨m, hm, -⟩ :=
    C.germ g3 g3'
      (by
        filter_upwards [Ioo_mem_nhdsGT e0, Ioo_mem_nhdsGT e0'] with s a1 a2
        exact ⟨(g2 s a1).1, (g2' s a2).1, by rw [(g2 s a1).2, (g2' s a2).2]⟩)
  exact ⟨m, hm⟩

/-- **a ray that lands in `r '' A` has a mark** -/
theorem Dsk.exists_mark (hc : c ∈ M) (C : Dsk c D r A Q h) {θ : ℝ} {z : ℂ} (hz : z ∈ r '' A)
    (l : Ld (Rb c) θ z) : ∃ x : ℝ, Rm c r Q h θ x := by
  obtain ⟨a, ha, rfl⟩ := hz
  obtain ⟨O, o1, o2, o3, o4⟩ := C.near
  obtain ⟨σ, s1, s2, s3, s4, s5⟩ := exists_inv o1 (C.holo.mono o3) o4
  have hw : ∀ᶠ s in 𝓝[>] (0 : ℝ), Rb c θ s ∈ r '' O := l (s1.mem_nhds ⟨a, o2 ha, rfl⟩)
  obtain ⟨ε, e0, he⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' one_pos).1 hw
  have e0 : 0 < ε := e0
  have rc : ContinuousOn (Rb c θ) (Ioo 0 ε) := (Btt.fam.cont_ray hc θ).mono fun s hs => hs.1
  set w : ℝ → ℂ := fun s => σ (Rb c θ s) with hw'
  have wc : ContinuousOn w (Ioo 0 ε) := s2.continuousOn.comp rc fun s hs => he hs
  have wO : ∀ s ∈ Ioo 0 ε, w s ∈ O := fun s hs => s3 (he hs)
  have wr : ∀ s ∈ Ioo 0 ε, r (w s) = Rb c θ s := fun s hs => s4 _ (he hs)
  have wA : ∀ s ∈ Ioo 0 ε, w s ∈ D \ A := fun s hs => ⟨o3 (wO s hs), fun h1 => (dynM hc).esc θ s
      hs.1 (wr s hs ▸ C.fill (mem_image_of_mem r h1))⟩
  have wl : Tendsto w (𝓝[>] 0) (𝓝 a) := by
    have h1 : ContinuousAt σ (r a) := s2.continuousOn.continuousAt (s1.mem_nhds ⟨a, o2 ha, rfl⟩)
    have h2 := h1.tendsto.comp l
    rwa [s5 a (o2 ha)] at h2
  -- the lift
  set I₀ : Set ℂ := re ⁻¹' Ioo 0 ε with hI
  have hm0 : ε / 2 ∈ Ioo 0 ε := ⟨by linarith, by linarith⟩
  obtain ⟨u, hu, e⟩ := C.ac.surj _ (wA _ hm0)
  obtain ⟨G, g1, g2, g3, -⟩ := C.ac.lift I₀ ((convex_Ioo 0 ε).linear_preimage reLm)
      (fun z => w z.re) (wc.comp continuous_re.continuousOn fun z hz => hz) (fun z hz => wA _ hz)
      ((ε / 2 : ℝ) : ℂ) (by simpa [hI] using hm0) u hu (by simpa using e)
  have hof : ∀ s ∈ Ioo 0 ε, ((s : ℝ) : ℂ) ∈ I₀ := fun s hs => by simpa [hI] using hs
  set k : ℝ → ℂ := fun s => G s with hk
  have kc : ContinuousOn k (Ioo 0 ε) := g1.comp continuous_ofReal.continuousOn hof
  have km : ∀ s ∈ Ioo 0 ε, k s ∈ S h := fun s hs => g2 (hof s hs)
  have kq : ∀ s ∈ Ioo 0 ε, Q (k s) = w s := fun s hs => by have := g3 _ (hof s hs); simpa using this
  have ki : Tendsto (fun s => (k s).im) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_order.2 ⟨fun t ht => ?_, fun t ht => ?_⟩
    · filter_upwards [Ioo_mem_nhdsGT e0] with s hs using ht.trans (km s hs).1
    · obtain ⟨O', p1, p2, p3⟩ := C.ac.onto t ht
      filter_upwards [Ioo_mem_nhdsGT e0, wl (p1.mem_nhds (p2 ha))] with s hs h1
      obtain ⟨v, v1, v2, v3⟩ := p3 _ h1 (wA s hs).2
      obtain ⟨i, hi⟩ := C.fib _ v1 _ (km s hs) (by rw [v3, kq s hs])
      rw [hi]; simpa using v2
  obtain ⟨B, hB⟩ := C.bdd.exists_norm_le
  -- the end is real
  have hneg : Tendsto (fun s : ℝ => -s) (𝓝[<] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).mono_left
        nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs using neg_pos.2 (mem_Iio.1 hs)
  have hneg' : Tendsto (fun s : ℝ => -s) (𝓝[>] 0) (𝓝[<] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).mono_left
        nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs using neg_neg_iff_pos.2 (mem_Ioi.1 hs)
  have nm : ∀ s ∈ Ioo (-ε) 0, -s ∈ Ioo 0 ε := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  obtain ⟨x, hx⟩ := Wr5.land_real (k := fun s => k (-s)) (p := a) C.ac.h_pos C.ac.diff (fun z hz
      => hB _ (C.ac.maps hz).1) C.ac.period
    ⟨_, mid_mem C.ac.h_pos, fun h1 => (C.ac.maps (mid_mem C.ac.h_pos)).2 (h1 ▸ ha)⟩
        (show -ε < 0 by linarith) (kc.comp continuous_neg.continuousOn nm) (fun s hs => km _ (nm s
        hs)) (ki.comp hneg) (by
      refine (wl.comp hneg).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show -ε < 0 by linarith)] with s hs using (kq _ (nm s
          hs)).symm)
  refine ⟨x, ε, e0, k, kc, fun s hs => ⟨km s hs, by rw [kq s hs, wr s hs]⟩, ?_⟩
  have := hx.comp hneg'
  simpa [Function.comp_def] using this

end

section
variable {c : ℂ} {n : ℕ → ℕ} {l k N e : ℕ} {T T' A' : Set ℂ} {U : ℕ → Set ℂ}
  {pr fs : ℕ → ℂ → ℂ} {Q E P χ : ℂ → ℂ} {h h' : ℝ} {β : ℝ ≃o ℝ}

/-- marks downstairs give marks upstairs -/
lemma mark_chi (B : Big c n l k T U pr fs Q h N e T' A' E P χ h' β) {θ u : ℝ}
    (H : Rm c (pr 0) Q h θ u) : Rm c (pr N) P h' θ (β.symm u) :=
  by
  obtain ⟨ε, e0, g, g1, g2, g3⟩ := H
  have m1 : ∀ s ∈ Ioo (0 : ℝ) 1, ε * s ∈ Ioo 0 ε := fun s hs =>
    ⟨mul_pos e0 hs.1, by nlinarith [hs.2]⟩
  have t1 : Tendsto (fun s : ℝ => ε * s) (𝓝[>] 0) (𝓝[>] 0) :=
    by
    refine
      tendsto_nhdsWithin_iff.2
        ⟨((by fun_prop : Continuous fun s : ℝ => ε * s).tendsto' 0 0 (by simp)).mono_left
            nhdsWithin_le_nhds,
          ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs using mul_pos e0 hs
  have t2 : Tendsto (fun s : ℝ => s / ε) (𝓝[>] 0) (𝓝[>] 0) :=
    by
    refine
      tendsto_nhdsWithin_iff.2
        ⟨((by fun_prop : Continuous fun s : ℝ => s / ε).tendsto' 0 0 (by simp)).mono_left
            nhdsWithin_le_nhds,
          ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs using div_pos hs e0
  obtain ⟨τ, hτ, γ, γ1, γ2, γ3⟩ :=
    B.cm.start (ℓ := fun s => g (ε * s)) (g1.comp (by fun_prop) m1)
      (fun s hs => (g2 _ (m1 s hs)).1) (g3.comp t1)
  have m2 : ∀ s ∈ Ioo 0 (ε * τ), s / ε ∈ Ioo 0 τ := fun s hs =>
    ⟨div_pos hs.1 e0, (div_lt_iff₀' e0).2 hs.2⟩
  refine
    ⟨ε * τ, mul_pos e0 hτ.1, fun s => γ (s / ε), γ1.comp (by fun_prop) m2, fun s hs =>
      ⟨(γ2 _ (m2 s hs)).1, ?_⟩, γ3.comp t2⟩
  have h2 := γ2 _ (m2 s hs)
  rw [← B.comm _ h2.1, h2.2, mul_div_cancel₀ _ e0.ne']
  exact (g2 s ⟨hs.1, hs.2.trans (by nlinarith [hτ.2])⟩).2

lemma e_lim (h : ℝ) (e : ℕ) (x : ℝ) :
    Tendsto (fun z : ℂ => (e : ℂ) * z) (𝓝[S (h / e)] (x : ℂ)) (𝓝 (((e : ℝ) * x : ℝ) : ℂ)) :=
  ((by fun_prop : Continuous fun z : ℂ => (e : ℂ) * z).tendsto' _ _
        (by push_cast; ring)).mono_left
    nhdsWithin_le_nhds

/-- marks of the big preimage go to marks -/
lemma mark_e (hc : c ∈ M) (B : Big c n l k T U pr fs Q h N e T' A' E P χ h' β) {θ x : ℝ}
    (H : Rm c (pr N) E (h / e) θ x) : Rm c (pr 0) Q h (2 ^ (2 * n k) * θ) (e * x) :=
  rm_map (G := ft fs 0 N) (χ := fun z => (e : ℂ) * z) (β := fun x => (e : ℝ) * x) hc
    (fun z hz => (B.big.ac.maps hz).1) B.ft (fun z hz => (B.lift z hz).symm) (by fun_prop)
    (fun z hz => mul_mem B.e0 hz) (e_lim h e) H

/-- **different rays over one ray have different marks** -/
lemma mark_e_inj (hc : c ∈ M) {A : Set ℂ} (C : Dsk c (U 0) (pr 0) A Q h)
    (B : Big c n l k T U pr fs Q h N e T' A' E P χ h' β) {θ θ' x : ℝ}
    (H : Rm c (pr N) E (h / e) θ x) (H' : Rm c (pr N) E (h / e) θ' x) {j : ℤ}
    (hj : (2 : ℝ) ^ (2 * n k) * θ' = 2 ^ (2 * n k) * θ + j) : ∃ i : ℤ, θ' = θ + i :=
  by
  obtain ⟨ε, e0, g, -, g2, g3⟩ := H
  obtain ⟨ε', e0', g', -, g2', g3'⟩ := H'
  have hec : (e : ℂ) ≠ 0 := by exact_mod_cast B.e0.ne'
  have lm :
    ∀ {g : ℝ → ℂ},
      Tendsto g (𝓝[>] 0) (𝓝 (x : ℂ)) →
        Tendsto (fun s => (e : ℂ) * g s) (𝓝[>] 0) (𝓝 (((e : ℝ) * x : ℝ) : ℂ)) :=
    fun hg => by push_cast; exact hg.const_mul _
  have im :
    ∀ {g : ℝ → ℂ} {θ : ℝ} {s : ℝ},
      0 < s →
        g s ∈ S (h / e) ∧ pr N (E (g s)) = Rb c θ s →
          pr 0 (Q (e * g s)) = Rb c (2 ^ (2 * n k) * θ) (2 ^ (2 * n k) * s) :=
    fun hs h1 => by
    rw [← B.lift _ h1.1, B.ft _ (B.big.ac.maps h1.1).1, h1.2, rb_iter hc _ _ hs]
  obtain ⟨m, m1, m2⟩ :=
    C.germ (lm g3) (lm g3')
      (by
        filter_upwards [Ioo_mem_nhdsGT e0, Ioo_mem_nhdsGT e0'] with s a1 a2
        exact
          ⟨mul_mem B.e0 (g2 s a1).1, mul_mem B.e0 (g2' s a2).1, by
            rw [im a1.1 (g2 s a1), im a1.1 (g2' s a2), hj, rb_int]⟩)
  have m0 : m = 0 := by
    have : (m : ℝ) = 0 := by linarith
    exact_mod_cast this
  obtain ⟨s, s1, s2, s3⟩ :=
    (m2.and (Filter.Eventually.and (Ioo_mem_nhdsGT e0) (Ioo_mem_nhdsGT e0'))).exists
  have h3 : g' s = g s := mul_left_cancel₀ hec (by rw [s1, m0]; simp)
  exact ((Btt.Rb_inj hc s2.1 s2.1).1 (by rw [← (g2 s s2).2, ← h3, (g2' s s3).2])).2

/-- **all points over a mark are marks** -/
lemma mark_e_lift (hc : c ∈ M) (B : Big c n l k T U pr fs Q h N e T' A' E P χ h' β)
    {θ x : ℝ} (H : Rm c (pr 0) Q h θ x) :
    ∃ θ' : ℝ, ∃ j : ℤ, 2 ^ (2 * n k) * θ' = θ + j ∧ Rm c (pr N) E (h / e) θ' (x / e) :=
  by
  obtain ⟨ε, e0, g, g1, g2, g3⟩ := H
  set m := 2 * n k with hm
  have p2 : (0 : ℝ) < 2 ^ m := by positivity
  have hec : (e : ℂ) ≠ 0 := by exact_mod_cast B.e0.ne'
  have g4 : ∀ s ∈ Ioo 0 ε, g s / e ∈ S (h / e) := fun s hs => div_mem B.e0 (g2 s hs).1
  set w : ℝ → ℂ := fun s => pr N (E (g s / e)) with hw
  have wU : ∀ s ∈ Ioo 0 ε, E (g s / e) ∈ U N := fun s hs => (B.big.ac.maps (g4 s hs)).1
  have wc : ContinuousOn w (Ioo 0 ε) :=
    B.big.holo.continuousOn.comp (B.big.ac.diff.continuousOn.comp (g1.div_const _) g4) wU
  have wf : ∀ s ∈ Ioo 0 ε, (f c)^[m] (w s) = Rb c θ s := fun s hs => by
    rw [hw, ← B.ft _ (wU s hs), B.lift _ (g4 s hs), mul_div_cancel₀ _ hec];
    exact (g2 s hs).2
  have wn : ∀ s ∈ Ioo 0 ε, w s ∈ (fill c)ᶜ := fun s hs h1 =>
    (dynM hc).esc θ s hs.1 (wf s hs ▸ Prim.fill_iter h1 m)
  have h0 : ε / 2 ∈ Ioo 0 ε := ⟨by linarith, by linarith⟩
  obtain ⟨θ', u, hu, hθ⟩ := ray_pt hc (wn _ h0)
  have h1 := wf _ h0
  rw [hθ, rb_iter hc _ _ hu] at h1
  obtain ⟨hu', j, hj⟩ := (Btt.Rb_inj hc (by positivity) h0.1).1 h1
  have hdiv : ∀ s : ℝ, 0 < s → 0 < s / 2 ^ m := fun s hs => div_pos hs p2
  have key : EqOn w (fun s => Rb c θ' (s / 2 ^ m)) (Ioo 0 ε) :=
    by
    refine
      lift_uniq (D := (fill c)ᶜ) (ρ := (f c)^[m]) (MFacts.fill_cpt c).isClosed.isOpen_compl
        isPreconnected_Ioo ((differentiable_f c).iterate m).differentiableOn
        (fun z hz => Pb.d_out hc hz m) wc
        ((Btt.fam.cont_ray hc θ').comp (by fun_prop) fun s hs => hdiv s hs.1) wn
        (fun s hs => ?_) h0 ?_
    · rw [wf s hs, rb_iter hc _ _ (hdiv s hs.1), mul_div_cancel₀ _ p2.ne', ← rb_int c _ _ j,
        hj, rb_int, rb_int]
    · rw [hθ, ← hu', mul_div_cancel_left₀ _ p2.ne']
  have m1 : ∀ s ∈ Ioo 0 (ε / 2 ^ m), 2 ^ m * s ∈ Ioo 0 ε := fun s hs =>
    ⟨mul_pos p2 hs.1, (lt_div_iff₀' p2).1 hs.2⟩
  have t1 : Tendsto (fun s : ℝ => 2 ^ m * s) (𝓝[>] 0) (𝓝[>] 0) :=
    by
    refine
      tendsto_nhdsWithin_iff.2
        ⟨((by fun_prop : Continuous fun s : ℝ => 2 ^ m * s).tendsto' 0 0
                (by simp)).mono_left
            nhdsWithin_le_nhds,
          ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs using mul_pos p2 hs
  refine
    ⟨θ', -j, by rw [hj]; push_cast; ring, ε / 2 ^ m, by positivity, fun s =>
      g (2 ^ m * s) / e, (g1.comp (by fun_prop) m1).div_const _, fun s hs =>
      ⟨g4 _ (m1 s hs), ?_⟩, ?_⟩
  · have := key (m1 s hs)
    simp only [hw] at this
    rw [this, mul_div_cancel_left₀ _ p2.ne']
  · push_cast; exact (g3.comp t1).div_const _
end

end MLC.Wy
