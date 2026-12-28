/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WzG

/-!
# Waves, E6, part D: the index of a curve that is seen at two times

* **`pull`**: a map `G : S h → Ω ∖ E` that goes to `E` at the lower line, and is one-to-one there
  up to integers, lifts to the strip of `E`; the lift has an increasing boundary function `β`, and
  `β (x + k) = β x + 1` for a `k ≥ 1`.
* `rgn_cov`: a point off `S` and off two rays is in one of the two regions.
* **`index`**: one curve of the plane, lifted at the time 0 (period 1) and at the time 1 (period
  at least 2), that starts at least 5 turns away from the mark 0: in the strip of `S` it passes
  from one side of the interval between the marks of `θ₂` and `θ₁` to the other.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.Wz
open MLC.Funnel MLC.CoverFacts MLC.CanonProof MLC.Pw MLC.Delay MLC.FinOrb MLC.Rg MLC.Wy MLC.Wv
open MLC.HC MLC.StarRot MLC.Lit
open MLC.Prim (fill)
open MLC.Btt (Rb)

variable {c : ℂ} {E : Set ℂ} {q : ℂ → ℂ} {h : ℝ} {Λ : ℝ → ℝ → ℂ}

lemma add_int_mem {h : ℝ} {z : ℂ} (hz : z ∈ S h) (n : ℤ) : z + n ∈ S h := by
  change (z + n).im ∈ Ioo 0 h
  simpa [S] using (show 0 < z.im ∧ z.im < h from hz)

/-! ## 1. Lifts of maps of strips -/

/-- the lift `μ` of `G` to the strip of `E`, with the boundary function `β` and the period `k` -/
structure Pl (q : ℂ → ℂ) (h' : ℝ) (G : ℂ → ℂ) (h : ℝ) (μ : ℂ → ℂ) (β : ℝ ≃o ℝ) (k : ℕ) : Prop where
  pos : 0 < k
  hol : DifferentiableOn ℂ μ (S h)
  maps : MapsTo μ (S h) (S h')
  eq : ∀ z ∈ S h, q (μ z) = G z
  per : ∀ z ∈ S h, μ (z + k) = μ z + 1
  bper : ∀ x, β (x + k) = β x + 1
  lim : ∀ x : ℝ, Tendsto μ (𝓝[S h] (x : ℂ)) (𝓝 (β x : ℂ))

/-- a map with a derivative is one-to-one near the point -/
lemma loc_inj {F : ℂ → ℂ} (hF : Differentiable ℂ F) {p : ℂ} (h0 : deriv F p ≠ 0) :
    ∃ O, IsOpen O ∧ p ∈ O ∧ InjOn F O :=
  by
  have h1 : HasStrictDerivAt F (deriv F p) p := (hF.analyticAt p).hasStrictDerivAt
  have h2 := h1.hasStrictFDerivAt_equiv h0
  exact
    ⟨(h2.toOpenPartialHomeomorph F).source, (h2.toOpenPartialHomeomorph F).open_source,
      h2.mem_toOpenPartialHomeomorph_source, (h2.toOpenPartialHomeomorph F).injOn⟩

/-- **the lift of a map of strips** -/
theorem pull {h' : ℝ} (L : La c E q h' Λ) {G : ℂ → ℂ} (hh : 0 < h) (hd : DifferentiableOn ℂ G (S
    h)) (hm : MapsTo G (S h) (Om c 0 \ E)) (hl : ∀ O, IsOpen O → E ⊆ O → ∃ ε > 0, ∀ z ∈ S h,
    z.im < ε → G z ∈ O)
    (hN : ∃ N : ℕ, 0 < N ∧ ∀ z ∈ S h, G (z + N) = G z) (hi : ∃ ε > 0, ∀ z ∈ S h, ∀ z' ∈ S h,
        z.im < ε → z'.im < ε → G z = G z' → ∃ k : ℤ, z' = z + k)
    {F : ℂ → ℂ} (hF : Differentiable ℂ F) (hF1 : ∀ z ∈ S h, F (G (z + 1)) = F (G z))
        (hF' : ∀ z ∈ S h, deriv (fun u => F (G u)) z ≠ 0) : ∃ μ β k, Pl q h' G h μ β k := by
  have A := L.dsk.ac
  obtain ⟨N, N0, hN⟩ := hN
  have N0' : (0 : ℝ) < N := by exact_mod_cast N0
  obtain ⟨ε₀, e0, hi⟩ := hi
  have hmid := Funnel.mid_mem hh
  obtain ⟨a, ha, e⟩ := A.surj _ (hm hmid)
  obtain ⟨μ, m1, m2, m3, -⟩ := A.lift (S h) (convex_S h) G hd.continuousOn hm _ hmid a ha e
  have md := A.lift_diff (isOpen_S h) hd m1 m2 m3
  have shift : ∀ k : ℤ, ContinuousOn (fun z : ℂ => μ (z + k)) (S h) := fun k => m1.comp (by
      fun_prop) fun z hz => add_int_mem hz k
  obtain ⟨d, hd'⟩ : ∃ d : ℤ, ∀ z ∈ S h, μ (z + (N : ℤ)) = μ z + d := int_diffX (convex_S
      h).isPreconnected (shift N) m1 (fun z hz => L.dsk.fib _ (m2 hz) _ (m2 (add_int_mem hz _)) (by
    rw [m3 _ hz, m3 _ (add_int_mem hz _)]; push_cast; exact (hN z hz).symm)) ⟨_, hmid⟩
  -- the lower line
  have low : ∀ η > 0, ∃ δ > 0, ∀ z ∈ S h, z.im < δ → (μ z).im < η := fun η hη => by
    obtain ⟨O, o1, o2, o3⟩ := A.onto η hη
    obtain ⟨δ, d0, d1⟩ := hl O o1 o2
    refine ⟨δ, d0, fun z hz h1 => ?_⟩
    obtain ⟨w, w1, w2, w3⟩ := o3 _ (d1 z hz h1) (hm hz).2
    obtain ⟨n, hn⟩ := L.dsk.fib _ w1 _ (m2 hz) (by rw [w3, m3 z hz])
    rw [hn]; simpa using w2
  -- one turn = `N`
  have hhN : 0 < h / N := div_pos hh N0'
  have sc : ∀ z ∈ S (h / N), (N : ℂ) * z ∈ S h := fun z hz => by
    change ((N : ℂ) * z).im ∈ Ioo 0 h
    have h1 : ((N : ℂ) * z).im = N * z.im := by simp
    rw [h1]; exact ⟨mul_pos N0' hz.1, by have := hz.2; rwa [lt_div_iff₀' N0'] at this⟩
  obtain ⟨d0, β, B, b1, b2⟩ := lift_bd (χ := fun z => μ (N * z)) hhN A.h_pos (md.comp (by
      fun_prop) sc) (fun z hz => m2 (sc z hz)) (d := d) (fun z hz => by
      have := hd' _ (sc z hz); push_cast at this; simp only [mul_add, mul_one]; exact this)
          fun η hη => by
    obtain ⟨δ, d0, d1⟩ := low η hη
    refine ⟨δ / N, div_pos d0 N0', fun z hz h1 => d1 _ (sc z hz) ?_⟩
    have h2 : ((N : ℂ) * z).im = N * z.im := by simp
    rw [h2]; rwa [lt_div_iff₀' N0'] at h1
  -- two points over one point
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ∀ z ∈ S h, μ (z + k) = μ z + 1 := by
    have h1 : (1 : ℝ) ≤ d := by exact_mod_cast d0
    have h2 : β (β.symm (β 0 + 1)) = β 0 + 1 := β.apply_symm_apply _
    have h3 : β.symm (β 0 + 1) ∈ Ioo (-2 : ℝ) 2 := by
      constructor
      · refine lt_of_lt_of_le (by norm_num : (-2 : ℝ) < 0) (β.le_iff_le.1 ?_); rw [h2]; linarith
      · refine lt_of_le_of_lt (show β.symm (β 0 + 1) ≤ 1 from β.le_iff_le.1 ?_) (by norm_num); rw
          [h2]
        have := b1 0; rw [zero_add] at this; rw [this]; linarith
    have e1 : 0 < ε₀ / N := div_pos e0 N0'
    have f1 := b2 0 (by norm_num) _ e1
    have f2 := b2 _ h3 _ e1
    rw [h2] at f2
    have f3 : Tendsto (fun z : ℂ => z + 1) (𝓝[{w | 0 < w.im}] (β 0 : ℂ)) (𝓝[{w | 0 < w.im}]
        ((β 0 + 1 : ℝ) : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_id.add continuous_const).tendsto' _ _ (by
          push_cast; rfl)).mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with z hz; simpa using hz⟩
    have := (Ct.Strand.tendsto_line (β 0)).neBot
    obtain ⟨ζ, ⟨z, z1, z2, z3⟩, w, w1, w2, w3⟩ := (f1.and (f3.eventually f2)).exists
    have im : ∀ z : ℂ, z.im < ε₀ / N → ((N : ℂ) * z).im < ε₀ := fun z hz => by
      have h2 : ((N : ℂ) * z).im = N * z.im := by simp
      rw [h2]; rwa [lt_div_iff₀' N0'] at hz
    have z3 : μ (N * z) = ζ := z3
    have w3 : μ (N * w) = ζ + 1 := w3
    obtain ⟨k, hk⟩ := hi _ (sc z z1) _ (sc w w1) (im z z2) (im w w2) (by rw [← m3 _ (sc z z1),
        ← m3 _ (sc w w1), w3, z3, A.period ζ (z3 ▸ m2 (sc z z1))])
    have g1 : G (N * z + k) = G (N * z) := by rw [← hk, ← m3 _ (sc z z1), ← m3 _ (sc w w1), w3,
        z3, A.period ζ (z3 ▸ m2 (sc z z1))]
    -- `G` has the period `k`
    have hG : EqOn (fun u : ℂ => G (u + k)) G (S h) := by
      set z₀ := (N : ℂ) * z with hz₀
      have hz : z₀ ∈ S h := sc z z1
      have an : AnalyticOnNhd ℂ (fun u : ℂ => G (u + k)) (S h) := (hd.comp (by fun_prop)
          fun z hz => add_int_mem hz k).analyticOnNhd (isOpen_S h)
      refine an.eqOn_of_preconnected_of_eventuallyEq (hd.analyticOnNhd (isOpen_S h))
          (convex_S h).isPreconnected hz ?_
      have Fk : ∀ u ∈ S h, F (G (u + k)) = F (G u) := Pw.per_int (f := fun u => F (G u)) hF1 k
      have dG : DifferentiableAt ℂ G z₀ := hd.differentiableAt ((isOpen_S h).mem_nhds hz)
      have hF0 : deriv F (G z₀) ≠ 0 := fun h1 => hF' _ hz (by
        rw [show (fun u => F (G u)) = F ∘ G from rfl, deriv_comp _ hF.differentiableAt dG, h1,
            zero_mul])
      obtain ⟨O, o1, o2, o3⟩ := loc_inj hF hF0
      have c1 : ∀ᶠ u in 𝓝 z₀, G u ∈ O := dG.continuousAt.eventually (o1.mem_nhds o2)
      have c2 : ∀ᶠ u in 𝓝 z₀, G (u + k) ∈ O := by
        have := (an z₀ hz).continuousAt
        exact this.eventually (o1.mem_nhds (show G (z₀ + k) ∈ O by rw [g1]; exact o2))
      filter_upwards [c1, c2, (isOpen_S h).mem_nhds hz] with u u1 u2 u3
      exact o3 u2 u1 (Fk u u3)
    have hper : ∀ u ∈ S h, ∃ n : ℤ, μ (u + k) = μ u + n := fun u hu => L.dsk.fib _ (m2 hu)
        _ (m2 (add_int_mem hu k)) (by rw [m3 _ hu, m3 _ (add_int_mem hu k)]; exact (hG hu).symm)
    obtain ⟨n, hn⟩ := int_diffX (convex_S h).isPreconnected (shift k) m1 hper ⟨_, hmid⟩
    have h4 := hn _ (sc z z1)
    rw [← hk, w3, z3] at h4
    exact ⟨k, fun u hu => by rw [hn u hu, ← add_left_cancel h4]⟩
  -- the boundary function
  set β₁ : ℝ ≃o ℝ := (OrderIso.mulRight₀ (N : ℝ)⁻¹ (inv_pos.2 N0')).trans β with hβ₁
  have lim : ∀ x : ℝ, Tendsto μ (𝓝[S h] (x : ℂ)) (𝓝 (β₁ x : ℂ)) := fun x => by
    have h1 : Tendsto (fun z : ℂ => z * (N : ℂ)⁻¹) (𝓝[S h] (x : ℂ)) (𝓝[S (h / N)]
        ((x * (N : ℝ)⁻¹ : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun z : ℂ => z * (N :
          ℂ)⁻¹).tendsto' _ _ (by push_cast; rfl)).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz
      have h2 : (z * (N : ℂ)⁻¹).im = z.im * (N : ℝ)⁻¹ := by
        rw [show ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, mul_comm, im_ofReal_mul,
            mul_comm]
      refine ⟨by rw [h2]; exact mul_pos hz.1 (inv_pos.2 N0'),
        by rw [h2, div_eq_mul_inv]; exact mul_lt_mul_of_pos_right hz.2 (inv_pos.2 N0')⟩
    refine ((B.lim _).comp h1).congr fun z => ?_
    change μ (N * (z * (N : ℂ)⁻¹)) = μ z
    rw [mul_comm z, mul_inv_cancel_left₀ (by exact_mod_cast N0.ne')]
  have bk : ∀ x : ℝ, β₁ (x + k) = β₁ x + 1 := fun x => by
    have := neBot_S hh x
    have h1 : Tendsto (fun z : ℂ => z + k) (𝓝[S h] (x : ℂ)) (𝓝[S h] ((x + k : ℝ) : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_id.add continuous_const).tendsto' _ _ (by
          push_cast; rfl)).mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with z hz using add_int_mem hz k⟩
    have h2 := (lim _).comp h1
    have h3 : Tendsto (fun z => μ z + 1) (𝓝[S h] (x : ℂ)) (𝓝 (β₁ x + 1 : ℂ)) := (lim x).add_const 1
    have h4 := tendsto_nhds_unique (h2.congr' (by
      filter_upwards [self_mem_nhdsWithin] with z hz using hk z hz)) h3
    exact_mod_cast h4
  have k0 : 0 < k := by
    have h1 : β₁ 0 < β₁ (0 + k) := by rw [bk]; linarith
    have h2 := β₁.lt_iff_lt.1 h1
    rw [zero_add] at h2; exact_mod_cast h2
  lift k to ℕ using k0.le
  exact ⟨μ, β₁, k, by exact_mod_cast k0, md, m2, m3,
    fun z hz => by have := hk z hz; push_cast at this; exact
    this, fun x => by have := bk x; push_cast at this; exact this, lim⟩

namespace Pl
variable {h' : ℝ} {G μ : ℂ → ℂ} {β : ℝ ≃o ℝ} {k : ℕ}

lemma eq_int (H : Pl q h' G h μ β k) (x : ℝ) (r : ℕ) : β (x + r * k) = β x + r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show x + ((r + 1 : ℕ) : ℝ) * k = x + r * k + k by push_cast; ring, H.bper, ih];
    push_cast; ring

/-- the growth of `β` for the period `k ≥ m` -/
lemma up (H : Pl q h' G h μ β k) {m : ℕ} (hm : m ≤ k) (x : ℝ) (r : ℕ) :
    β (x + r * m) ≤ β x + r := by
  rw [← H.eq_int]
  have : (m : ℝ) ≤ k := by exact_mod_cast hm
  exact β.monotone (by nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])

lemma down (H : Pl q h' G h μ β k) {m : ℕ} (hm : m ≤ k) (x : ℝ) (r : ℕ) :
    β x - r ≤ β (x - r * m) := by
  have := H.up hm (x - r * m) r
  rw [sub_add_cancel] at this; linarith
end Pl

/-! ## 2. Regions -/

/-- **a point off `S` and off the two rays is in one of the two regions** -/
theorem rgn_cov {S : Set ℂ} {z z' : ℂ} {θ₁ θ₂ : ℝ} (R : Rg2 c S z z' θ₁ θ₂) {w : ℂ}
    (h0 : w ∉ S) (h1 : w ∉ ry (Rb c) z θ₁) (h2 : w ∉ ry (Rb c) z' θ₂) :
    w ∈ Rgn c S z z' θ₁ θ₂ ∨ w ∈ Rgn c S z' z (θ₂ - 1) θ₁ :=
  by
  have Y := dynM R.hc
  have e : ry (Rb c) z' (θ₂ - 1) = ry (Rb c) z' θ₂ := by
    have := Y.ry_add (y := z') θ₂ (-1); push_cast at this;
    rwa [← sub_eq_add_neg] at this
  have l' : Ld (Rb c) (θ₂ - 1) z' := by
    have := Y.ld_add (-1) R.l'; push_cast at this
    rwa [sub_eq_add_neg]
  have R' : Rg2 c S z' z (θ₂ - 1) θ₁ :=
    ⟨R.hc, R.cpt, R.conn, R.full, R.sub, R.hz', R.hz, l', R.l, by linarith [R.lt1], by
      linarith [R.lt]⟩
  set F : Set ℂ := S ∪ (ry (Rb c) z θ₁ ∪ ry (Rb c) z' θ₂) with hF
  have hF' : S ∪ (ry (Rb c) z' (θ₂ - 1) ∪ ry (Rb c) z θ₁) = F := by
    rw [e, union_comm (ry (Rb c) z' θ₂)]
  have Fc : IsClosed F := R.cpt.isClosed.union ((Y.ry_closed R.l).union (Y.ry_closed R.l'))
  have hw : w ∈ Fᶜ := by rintro (h | h | h); exacts [h0 h, h1 h, h2 h]
  set V := connectedComponentIn Fᶜ w with hV
  have v1 : V ⊆ Fᶜ := connectedComponentIn_subset _ _
  have v3 : w ∈ V := mem_connectedComponentIn hw
  obtain ⟨θ, s, s0, hs⟩ : ∃ θ, ∃ s > 0, Rb c θ s ∈ V :=
    by
    by_contra! hcon
    have hVf : V ⊆ fill c := fun u hu => by
      by_contra h
      obtain ⟨θ, s, s0, rfl⟩ := ray_pt R.hc h
      exact hcon θ s s0 hu
    have h3 : Sᶜ ⊆ V :=
      by
      refine
        R.full.subset_of_closure_inter_subset Fc.isOpen_compl.connectedComponentIn
          ⟨w, h0, v3⟩ ?_
      rintro u ⟨hu, huS⟩
      have huf := closure_minimal hVf (Tn.fill_compact R.hc).isClosed hu
      rcases clos_comp F w hu with h | h | h
      · exact h
      · exact absurd h huS
      · rcases h with (rfl | ⟨v, hv, rfl⟩) | (rfl | ⟨v, hv, rfl⟩)
        exacts [absurd R.hz huS, absurd huf (Y.esc _ _ hv), absurd R.hz' huS,
          absurd huf (Y.esc _ _ hv)]
    exact Y.esc 0 1 one_pos (hVf (h3 fun h => Y.esc 0 1 one_pos (R.sub h)))
  have same : ∀ {θ' : ℝ} {n : ℤ}, θ' = θ + n → Rb c θ' s ∈ V := fun {θ' n} h => by
    rw [h, Y.add _ _ s0]; exact hs
  have ne : ∀ n : ℤ, θ + n ≠ θ₁ ∧ θ + n ≠ θ₂ := fun n =>
    ⟨fun h => v1 (same h.symm) (Or.inr (Or.inl (Or.inr ⟨s, s0, rfl⟩))), fun h =>
      v1 (same h.symm) (Or.inr (Or.inr (Or.inr ⟨s, s0, rfl⟩)))⟩
  set n : ℤ := ⌈θ₁ - θ⌉ with hn
  have n1 := Int.le_ceil (θ₁ - θ)
  have n2 := Int.ceil_lt_add_one (θ₁ - θ)
  rw [← hn] at n1 n2
  have a1 : θ₁ < θ + n := lt_of_le_of_ne (by linarith) (ne n).1.symm
  rcases lt_or_gt_of_ne (ne n).2 with h | h
  · left
    have h4 : Rb c (θ + n) s ∈ Rgn c S z z' θ₁ θ₂ := R.ray_in ⟨a1, h⟩ s0
    have h5 : Rb c (θ + n) s ∈ V := same rfl
    unfold Rgn at h4 ⊢
    rw [connectedComponentIn_eq h4, ← connectedComponentIn_eq h5]; exact v3
  · right
    have h4 : Rb c (θ + (n - 1 : ℤ)) s ∈ Rgn c S z' z (θ₂ - 1) θ₁ :=
      R'.ray_in ⟨by push_cast; linarith, by push_cast; linarith⟩ s0
    have h5 : Rb c (θ + (n - 1 : ℤ)) s ∈ V := same rfl
    unfold Rgn at h4 ⊢
    rw [hF'] at h4 ⊢
    rw [connectedComponentIn_eq h4, ← connectedComponentIn_eq h5]; exact v3

end MLC.Wz
