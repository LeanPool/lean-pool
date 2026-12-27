/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WzI
public import LeanPool.MandelbrotLocalConnectivity.Wr5E
public import LeanPool.MandelbrotLocalConnectivity.Wr5B
public import LeanPool.MandelbrotLocalConnectivity.Wr5I

/-!
# Waves, E6, part F: the arc over a side

* `mk_uniq`: two rays with one mark land at one point.
* `cross`: a curve that starts on the side `A` and ends on the side `B` has a last visit on the
  side `A` before a visit on the side `B`.
* **`arcs`**: a curve `α` in the second cover `D` whose plane image passes, in the strip of `S`,
  from the right of `θ₁` to the left of `θ₂` (or back) contains an arc in `D ∖ T*` over the
  interval between the marks of `θ₂` and `θ₁`.
* **`arcs_ar`**: the same for a curve that lies over an injective plane curve `g`: a part of `g`
  is in `Ar`, with the bound of the length of its lift (`Wr5.ends_lift`).
* **`arcs_case`**: the same in the second cover of a stage: the hypotheses on `T*` follow from
  `Snd` and `IsT` (`ts_sat`: `T*` is the full preimage of its image).
-/

public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.Wz
open MLC.Funnel MLC.CoverFacts MLC.CanonProof MLC.Pw MLC.Delay MLC.FinOrb MLC.Rg MLC.Wy MLC.Wv
open MLC.HC MLC.StarRot MLC.Lit
open MLC.Prim (fill)
open MLC.Btt (Rb)
open MLC.Fl (Filled Yk Kk Uk)
open MLC.Wd (Lvs Stage Base)
open MLC.PBw (Lit)

variable {c : ℂ}

/-! ## 1. Curves that end at real points -/

lemma neg_gt (a : ℝ) : Tendsto (fun t : ℝ => -t) (𝓝[<] (-a)) (𝓝[>] a) :=
  by
  refine
    tendsto_nhdsWithin_iff.2
      ⟨(continuous_neg.tendsto' _ _ (neg_neg a)).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  have : t < -a := ht
  change a < -t; linarith

/-- `lim_uniq` for curves that start at the real point -/
lemma lim_uniq' {Q : ℂ → ℂ} {p₁ p₂ : ℂ} {h B x a₁ b₁ a₂ b₂ : ℝ} (hh : 0 < h)
    (hd : DifferentiableOn ℂ Q (S h)) (hB : ∀ z ∈ S h, ‖Q z‖ ≤ B)
    (hi : ∀ z ∈ S h, ∀ w ∈ S h, Q z = Q w → ∃ n : ℤ, w = z + n) {k₁ k₂ : ℝ → ℂ}
    (h1 : a₁ < b₁) (h2 : a₂ < b₂) (c1 : ContinuousOn k₁ (Ioo a₁ b₁))
    (c2 : ContinuousOn k₂ (Ioo a₂ b₂)) (m1 : ∀ t ∈ Ioo a₁ b₁, k₁ t ∈ S h)
    (m2 : ∀ t ∈ Ioo a₂ b₂, k₂ t ∈ S h) (x1 : Tendsto k₁ (𝓝[>] a₁) (𝓝 (x : ℂ)))
    (x2 : Tendsto k₂ (𝓝[>] a₂) (𝓝 (x : ℂ)))
    (q1 : Tendsto (fun t => Q (k₁ t)) (𝓝[>] a₁) (𝓝 p₁))
    (q2 : Tendsto (fun t => Q (k₂ t)) (𝓝[>] a₂) (𝓝 p₂)) : p₁ = p₂ :=
  by
  have ng : ∀ {a b t : ℝ}, t ∈ Ioo (-b) (-a) → -t ∈ Ioo a b := fun ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  exact
    Wr5.lim_uniq hh hd hB hi (k₁ := fun t => k₁ (-t)) (k₂ := fun t => k₂ (-t))
      (neg_lt_neg h1) (neg_lt_neg h2) (c1.comp (by fun_prop) fun t ht => ng ht)
      (c2.comp (by fun_prop) fun t ht => ng ht) (fun t ht => m1 _ (ng ht))
      (fun t ht => m2 _ (ng ht)) (x1.comp (neg_gt _)) (x2.comp (neg_gt _))
      (q1.comp (neg_gt _)) (q2.comp (neg_gt _))

/-- `land_real` for curves that start at the lower line -/
lemma land_real' {Q : ℂ → ℂ} {p : ℂ} {h B a b : ℝ} (hh : 0 < h)
    (hd : DifferentiableOn ℂ Q (S h)) (hB : ∀ z ∈ S h, ‖Q z‖ ≤ B)
    (hp : ∀ z ∈ S h, Q (z + 1) = Q z) (hn : ∃ z ∈ S h, Q z ≠ p) {k : ℝ → ℂ} (hab : a < b)
    (kc : ContinuousOn k (Ioo a b)) (km : ∀ t ∈ Ioo a b, k t ∈ S h)
    (k0 : Tendsto (fun t => (k t).im) (𝓝[>] a) (𝓝 0))
    (kp : Tendsto (fun t => Q (k t)) (𝓝[>] a) (𝓝 p)) :
    ∃ x : ℝ, Tendsto k (𝓝[>] a) (𝓝 (x : ℂ)) :=
  by
  have ng : ∀ {t : ℝ}, t ∈ Ioo (-b) (-a) → -t ∈ Ioo a b := fun ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨x, hx⟩ :=
    Wr5.land_real hh hd hB hp hn (k := fun t => k (-t)) (neg_lt_neg hab)
      (kc.comp (by fun_prop) fun t ht => ng ht) (fun t ht => km _ (ng ht))
      (k0.comp (neg_gt _)) (kp.comp (neg_gt _))
  refine ⟨x, ?_⟩
  have h1 : Tendsto (fun t : ℝ => -t) (𝓝[>] a) (𝓝[<] (-a)) :=
    by
    refine
      tendsto_nhdsWithin_iff.2
        ⟨continuous_neg.continuousAt.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    have : a < t := ht
    change -t < -a; linarith
  exact (hx.comp h1).congr fun t => by simp

lemma om_bd (c : ℂ) : ∃ B, ∀ z ∈ Om c 0, ‖z‖ ≤ B := (Om_bdd c 0).exists_norm_le

/-- **two rays with one mark land at one point** -/
theorem mk_uniq {E : Set ℂ} {q : ℂ → ℂ} {h : ℝ} {Λ : ℝ → ℝ → ℂ} (L : La c E q h Λ)
    {θ θ' m : ℝ} {z z' : ℂ} (l : Ld (Rb c) θ z) (l' : Ld (Rb c) θ' z')
    (h1 : Tendsto (Λ θ) (𝓝[>] 0) (𝓝 (m : ℂ))) (h2 : Tendsto (Λ θ') (𝓝[>] 0) (𝓝 (m : ℂ))) :
    z = z' := by
  obtain ⟨B, hB⟩ := om_bd c
  have e01 : ∀ᶠ y in 𝓝[>] (0 : ℝ), y ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  exact
    lim_uniq' L.dsk.ac.h_pos L.dsk.ac.diff (fun z hz => hB _ (L.dsk.ac.maps hz).1) L.dsk.fib
      one_pos one_pos (L.cont1 θ) (L.cont1 θ') (L.mem θ) (L.mem θ') h1 h2
      (Tendsto.congr' (e01.mono fun s hs => (L.eq θ s hs).symm) l)
      (Tendsto.congr' (e01.mono fun s hs => (L.eq θ' s hs).symm) l')

/-! ## 2. The last visit -/

lemma cross {V A B : Set ℝ} {a u : ℝ} (hau : a < u) (hV : IsClosed V)
    (hA : ∀ s ∈ Ioc a u, s ∈ A → ∀ᶠ y in 𝓝[Ioc a u] s, y ∈ A)
    (hB : ∀ s ∈ Ioc a u, s ∈ B → ∀ᶠ y in 𝓝[Ioc a u] s, y ∈ B) (hAB : Disjoint A B)
    (hcov : ∀ s ∈ Ioc a u, s ∈ V → s ∈ A ∪ B) (ha : ∀ᶠ y in 𝓝[>] a, y ∈ A)
    (hu : u ∈ V ∩ B) :
    ∃ τ₁ τ₂,
      a ≤ τ₁ ∧
        τ₁ < τ₂ ∧
          τ₂ ≤ u ∧
            (τ₁ = a ∨ τ₁ ∈ Ioc a u ∩ (V ∩ A)) ∧ τ₂ ∈ V ∩ B ∧ ∀ τ ∈ Ioo τ₁ τ₂, τ ∉ V :=
  by
  obtain ⟨δ, d1, d2⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hau).1 ha
  have d1 : a < δ := d1
  have cl :
    ∀ {Z A' B' : Set ℝ},
      (∀ s ∈ Ioc a u, s ∈ A' → ∀ᶠ y in 𝓝[Ioc a u] s, y ∈ A') →
        Disjoint A' B' →
          Z ⊆ Ioc a u ∩ (V ∩ B') → ∀ s ∈ Ioc a u, s ∈ closure Z → s ∈ V ∧ s ∉ A' :=
    fun {Z A' B'} h1 h2 h3 s hs h4 =>
    by
    refine ⟨hV.closure_subset_iff.2 (fun y hy => (h3 hy).2.1) h4, fun h5 => ?_⟩
    have h6 := mem_closure_iff_nhdsWithin_neBot.1 h4
    have h7 : ∀ᶠ y in 𝓝[Z] s, y ∈ A' :=
      (h1 s hs h5).filter_mono (nhdsWithin_mono _ fun y hy => (h3 hy).1)
    obtain ⟨y, h8, h9⟩ := (h7.and self_mem_nhdsWithin).exists
    exact disjoint_left.1 h2 h8 (h3 h9).2.2
  set Z : Set ℝ := Ioc a u ∩ (V ∩ B) with hZ
  have Zu : u ∈ Z := ⟨⟨hau, le_rfl⟩, hu⟩
  have Zb : BddBelow Z := ⟨a, fun y hy => hy.1.1.le⟩
  have Zd : δ ≤ sInf Z ∨ u ≤ sInf Z := by
    by_contra! hcon
    obtain ⟨y, hy, h1⟩ := (csInf_lt_iff Zb ⟨u, Zu⟩).1 (lt_min hcon.1 hcon.2)
    exact disjoint_left.1 hAB (d2 ⟨hy.1.1, h1.trans_le (min_le_left _ _)⟩) hy.2.2
  set τ₂ := sInf Z with hτ₂
  have t1 : τ₂ ≤ u := csInf_le Zb Zu
  have t2 : a < τ₂ := by rcases Zd with h | h <;> linarith
  have t3 := cl hA hAB Subset.rfl τ₂ ⟨t2, t1⟩ (csInf_mem_closure ⟨u, Zu⟩ Zb)
  have t4 : τ₂ ∈ V ∩ B := ⟨t3.1, (hcov _ ⟨t2, t1⟩ t3.1).resolve_left t3.2⟩
  set Y : Set ℝ := insert a (Ioc a τ₂ ∩ (V ∩ A)) with hY
  have Yb : BddAbove Y := ⟨τ₂, by rintro y (rfl | hy); exacts [t2.le, hy.1.2]⟩
  have Ya : a ∈ Y := mem_insert _ _
  set τ₁ := sSup Y with hτ₁
  have s1 : a ≤ τ₁ := le_csSup Yb Ya
  have s2 : τ₁ ≤ τ₂ := csSup_le ⟨a, Ya⟩ (by rintro y (rfl | hy); exacts [t2.le, hy.1.2])
  have s3 : τ₁ = a ∨ τ₁ ∈ Ioc a u ∩ (V ∩ A) :=
    by
    rcases s1.eq_or_lt with h | h
    · exact Or.inl h.symm
    · right
      have h1 : τ₁ ∈ closure Y := csSup_mem_closure ⟨a, Ya⟩ Yb
      rw [hY, insert_eq, closure_union, closure_singleton] at h1
      have h2 := h1.resolve_left fun h3 => h.ne' h3
      have h3 :=
        cl hB hAB.symm (Z := Ioc a τ₂ ∩ (V ∩ A))
          (fun y hy => ⟨⟨hy.1.1, hy.1.2.trans t1⟩, hy.2⟩) τ₁ ⟨h, s2.trans t1⟩ h2
      exact ⟨⟨h, s2.trans t1⟩, h3.1, (hcov _ ⟨h, s2.trans t1⟩ h3.1).resolve_right h3.2⟩
  have s4 : τ₁ < τ₂ :=
    lt_of_le_of_ne s2 fun e => by
      rcases s3 with h | h
      · exact absurd (h ▸ e) t2.ne
      · exact disjoint_left.1 hAB h.2.2 (e ▸ t4.2)
  refine ⟨τ₁, τ₂, s1, s4, t1, s3, t4, fun τ hτ hτV => ?_⟩
  have h1 : τ ∈ Ioc a u := ⟨s1.trans_lt hτ.1, hτ.2.le.trans t1⟩
  rcases hcov τ h1 hτV with h | h
  · exact
      absurd (le_csSup Yb (show τ ∈ Y from Or.inr ⟨⟨h1.1, hτ.2.le⟩, hτV, h⟩))
        (not_le.2 hτ.1)
  · exact absurd (csInf_le Zb (show τ ∈ Z from ⟨h1, hτV, h⟩)) (not_le.2 hτ.2)

/-! ## 3. The arc -/

/-- a map with the period 1 has a lift with the period 1 -/
lemma Pl.one {E : Set ℂ} {q : ℂ → ℂ} {h h' : ℝ} {Λ : ℝ → ℝ → ℂ} (L : La c E q h' Λ)
    {G μ : ℂ → ℂ} {β : ℝ ≃o ℝ} {k : ℕ} (hh : 0 < h) (H : Pl q h' G h μ β k)
    (hG : ∀ z ∈ S h, G (z + 1) = G z) : k = 1 ∧ ∀ z ∈ S h, μ (z + 1) = μ z + 1 :=
  by
  have hmid := Funnel.mid_mem hh
  obtain ⟨d, hd⟩ : ∃ d : ℤ, ∀ z ∈ S h, μ (z + 1) = μ z + d :=
    int_diffX (convex_S h).isPreconnected
      (H.hol.continuousOn.comp (by fun_prop) fun z hz => Fl.add_one_mem hz)
      H.hol.continuousOn
      (fun z hz =>
        L.dsk.fib _ (H.maps hz) _ (H.maps (Fl.add_one_mem hz))
          (by rw [H.eq _ hz, H.eq _ (Fl.add_one_mem hz), hG z hz]))
      ⟨_, hmid⟩
  have h1 := Funnel.per_int (f := μ) (c := d) hd hmid k
  have h2 := H.per _ hmid
  rw [Int.cast_natCast] at h1
  rw [h1] at h2
  have h3 : ((k * d : ℤ) : ℂ) = ((1 : ℤ) : ℂ) := by push_cast; exact add_left_cancel h2
  have h4 : (k : ℤ) * d = 1 := by exact_mod_cast h3
  have h5 : (k : ℤ) = 1 := Int.eq_one_of_mul_eq_one_right (by positivity) h4
  have h6 : d = 1 := by rw [h5, one_mul] at h4; exact h4
  exact ⟨by exact_mod_cast h5, fun z hz => by rw [hd z hz, h6]; simp⟩

private lemma crossing_arc_endpoints {α H : ℝ → ℂ} {Ts X₁ X₂ : Set ℂ} {a u : ℝ}
    (hau : a < u) (ha : ContinuousOn α (Icc a u)) (hTs : IsClosed Ts)
    (hH : ContinuousOn H (Ioc a u)) (ha0 : α a ∈ Ts) (ha1 : α u ∈ Ts)
    (o1 : IsOpen X₁) (o2 : IsOpen X₂) (hd : Disjoint X₁ X₂)
    (hside : ∀ s ∈ Ioc a u, s ∈ Icc a u ∩ α ⁻¹' Ts → H s ∈ X₁ ∨ H s ∈ X₂)
    (h1 : ∀ᶠ y in 𝓝[>] a, H y ∈ X₁) (h2 : H u ∈ X₂) :
    ∃ τ₁ τ₂, a ≤ τ₁ ∧ τ₁ < τ₂ ∧ τ₂ ≤ u ∧ α τ₁ ∈ Ts ∧ α τ₂ ∈ Ts ∧
      (∀ τ ∈ Ioo τ₁ τ₂, τ ∉ Icc a u ∩ α ⁻¹' Ts) ∧
        (∀ᶠ y in 𝓝[>] τ₁, H y ∈ X₁) ∧ ∀ᶠ y in 𝓝[<] τ₂, H y ∈ X₂ := by
  have hV := ha.preimage_isClosed_of_isClosed isClosed_Icc hTs
  have nb {O : Set ℂ} (hO : IsOpen O) (s : ℝ) (hs : s ∈ Ioc a u) (hsO : H s ∈ O) :
      ∀ᶠ y in 𝓝[Ioc a u] s, H y ∈ O :=
    (hH s hs).eventually (hO.mem_nhds hsO)
  obtain ⟨τ₁, τ₂, k1, k2, k3, k4, k5, k6⟩ :=
    cross (V := Icc a u ∩ α ⁻¹' Ts) (A := H ⁻¹' X₁) (B := H ⁻¹' X₂)
      hau hV (nb o1) (nb o2) (hd.preimage H) hside h1 ⟨⟨⟨hau.le, le_rfl⟩, ha1⟩, h2⟩
  refine ⟨τ₁, τ₂, k1, k2, k3, ?_, k5.1.2, k6, ?_, ?_⟩
  · rcases k4 with rfl | ht
    exacts [ha0, ht.2.1.2]
  · rcases k4 with rfl | ht
    · exact h1
    · refine (nb o1 τ₁ ht.1 ht.2.2).filter_mono (nhdsWithin_le_of_mem ?_)
      filter_upwards [Ioo_mem_nhdsGT k2] with y hy using ⟨ht.1.1.trans hy.1, hy.2.le.trans k3⟩
  · refine (nb o2 τ₂ ⟨k1.trans_lt k2, k3⟩ k5.2).filter_mono (nhdsWithin_le_of_mem ?_)
    filter_upwards [Ioo_mem_nhdsLT k2] with y hy using ⟨k1.trans_lt hy.1, hy.2.le.trans k3⟩

private lemma lift_arc_interval {K Y : Set ℂ} {Q : ℂ → ℂ} {h : ℝ} (A : AC K Y Q h)
    {α : ℝ → ℂ} {u v : ℝ} (huv : u < v) (ha : ContinuousOn α (Ioo u v))
    (haY : MapsTo α (Ioo u v) Y) :
    ∃ κ : ℝ → ℂ, ContinuousOn κ (Ioo u v) ∧ MapsTo κ (Ioo u v) (S h) ∧
      ∀ t ∈ Ioo u v, Q (κ t) = α t := by
  have hm : (u + v) / 2 ∈ Ioo u v := ⟨by linarith, by linarith⟩
  obtain ⟨p, hp, e⟩ := A.surj _ (haY hm)
  have hre : MapsTo re (re ⁻¹' Ioo u v) (Ioo u v) := fun _ hx => hx
  obtain ⟨K', k1, k2, k3, -⟩ :=
    A.lift (re ⁻¹' Ioo u v) ((convex_Ioo u v).linear_preimage reLm) (fun x => α x.re)
      (ha.comp continuous_re.continuousOn hre) (fun _ hx => haY hx)
      (((u + v) / 2 : ℝ) : ℂ) (by rw [mem_preimage, ofReal_re]; exact hm)
      p hp (by rw [ofReal_re]; exact e)
  have hof : MapsTo (fun t : ℝ => (t : ℂ)) (Ioo u v) (re ⁻¹' Ioo u v) :=
    fun t ht => by rw [mem_preimage, ofReal_re]; exact ht
  exact ⟨fun t => K' t, k1.comp continuous_ofReal.continuousOn hof,
    fun t ht => k2 (hof ht), fun t ht => by rw [k3 _ (hof ht), ofReal_re]⟩

/-- **the arc over a side** -/
theorem arcs {SS : Set ℂ} {qS : ℂ → ℂ} {hS : ℝ} {ΛS : ℝ → ℝ → ℂ} {z z' : ℂ} {θ₁ θ₂ : ℝ}
    (LS : La c SS qS hS ΛS) (R : Rg2 c SS z z' θ₁ θ₂) (hzz : z ≠ z') {D Ts : Set ℂ} {r Q₄ : ℂ → ℂ}
    {h₄ : ℝ} (C : Dsk c D r Ts Q₄ h₄)
    (hO : MapsTo r D (Om c 0)) (hST : SS ⊆ r '' Ts) (hT : ∀ x ∈ D, r x ∈ r '' Ts → x ∈ Ts)
        (hTR : Disjoint (r '' Ts) (Rgn c SS z z' θ₁ θ₂))
    {α H : ℝ → ℂ} {a u : ℝ} (hau : a < u) (ha : ContinuousOn α (Icc a u)) (haD : MapsTo α (Icc a
        u) D) (ha0 : α a ∈ Ts) (ha1 : α u ∈ Ts) (hH : ContinuousOn H (Ioc a u)) (hHm : MapsTo H
        (Ioc a u) (S hS)) (hHe : ∀ y ∈ Ioc a u, qS (H y) = r (α y))
    {n : ℤ} (hn : ((∀ᶠ y in 𝓝[>] a, H y ∈ Rt hS ΛS (θ₁ + n)) ∧ H u ∈ Lf hS ΛS (θ₂ + n))
        ∨ ((∀ᶠ y in 𝓝[>] a, H y ∈ Lf hS ΛS (θ₂ + n)) ∧ H u ∈ Rt hS ΛS (θ₁ + n))) :
    ∃ τ₁ τ₂, a ≤ τ₁ ∧ τ₁ < τ₂ ∧ τ₂ ≤ u ∧ ∃ κ : ℝ → ℂ, ContinuousOn κ (Ioo τ₁ τ₂) ∧ MapsTo κ (Ioo
        τ₁ τ₂) (S h₄) ∧ (∀ t ∈ Ioo τ₁ τ₂, Q₄ (κ t) = α t) ∧ ∃ x₁ x₂ u' v' : ℝ, Tendsto κ (𝓝[>] τ₁)
        (𝓝 (x₁ : ℂ)) ∧ Tendsto κ (𝓝[<] τ₂) (𝓝 (x₂ : ℂ)) ∧
      Rm c r Q₄ h₄ θ₂ u' ∧ Rm c r Q₄ h₄ θ₁ v' ∧ u' < v' ∧ v' < u' + 1 ∧ (x₂ ≤ u' ∧ v' ≤ x₁ ∨ x₁ ≤
          u' ∧ v' ≤ x₂) ∧ α τ₁ ∈ Ts ∧ α τ₂ ∈ Ts := by
  have hc := R.hc
  have Y := dynM hc
  have A := C.ac
  obtain ⟨h₁, P₁, CT, -⟩ := Wr5.chart hc C
  obtain ⟨ΛT, LT⟩ := exists_la hc CT
  obtain ⟨μT, f1, f2, f3, f4, f5, f6, f7⟩ := side_mono LT LS hST
  -- the marks in the plane
  obtain ⟨t₁, T1⟩ := LT.exists_mk (hST R.hz) R.l
  obtain ⟨t₂, T2⟩ := LT.exists_mk (hST R.hz') R.l'
  obtain ⟨s₁, S1⟩ := LS.exists_mk R.hz R.l
  obtain ⟨s₂, S2⟩ := LS.exists_mk R.hz' R.l'
  have l2 : Ld (Rb c) (θ₂ - 1) z' := (outer R).l
  have T2' : Tendsto (ΛT (θ₂ - 1)) (𝓝[>] 0) (𝓝 ((t₂ + 1 : ℝ) : ℂ)) :=
      by have := LT.mark_add T2 (-1); push_cast at this ⊢; rwa [←
      sub_eq_add_neg, sub_neg_eq_add] at this
  have S2' : Tendsto (ΛS (θ₂ - 1)) (𝓝[>] 0) (𝓝 ((s₂ + 1 : ℝ) : ℂ)) :=
      by have := LS.mark_add S2 (-1); push_cast at this ⊢; rwa [←
      sub_eq_add_neg, sub_neg_eq_add] at this
  have t12 : t₂ < t₁ := lt_of_le_of_ne (LT.mark_anti T1 T2 R.lt.le) fun e => hzz (mk_uniq LT R.l
      R.l' T1 (e ▸ T2))
  have t21 : t₁ < t₂ + 1 := lt_of_le_of_ne (LT.mark_anti T2' T1 (by linarith [R.lt1]))
      fun e => hzz (mk_uniq LT R.l l2 T1 (e ▸ T2'))
  -- the strip of `D ∖ T*` over the strip of the plane set
  set G : ℂ → ℂ := fun x => r (Q₄ x) with hG
  have Gm : MapsTo G (S h₄) (Om c 0 \ r '' Ts) := fun x hx => ⟨hO (A.maps hx).1, fun h1 => (A.maps
      hx).2 (hT _ (A.maps hx).1 h1)⟩
  have Gp : ∀ x ∈ S h₄, G (x + 1) = G x := fun x hx => by simp only [hG]; rw [A.period x hx]
  have Gd : DifferentiableOn ℂ G (S h₄) := C.holo.comp A.diff fun x hx => (A.maps hx).1
  obtain ⟨μ₄, β₄, k, P4⟩ := pull LT A.h_pos Gd Gm (fun O o1 o2 => by
      obtain ⟨ε, e1, e2⟩ := A.low (D ∩ r ⁻¹' O) (C.holo.continuousOn.isOpen_inter_preimage C.opn
          o1) fun x hx => ⟨by obtain ⟨O', -, w1, w2, -⟩ := C.near; exact w2 (w1 hx),
          o2 (mem_image_of_mem r hx)⟩
      exact ⟨ε, e1, fun x hx h1 => (e2 x hx h1).2⟩)
    ⟨1, one_pos, fun x hx => by have := Gp x hx; push_cast; exact this⟩ (by
      obtain ⟨O, o1, o2, o3, o4⟩ := C.near
      obtain ⟨ε, e1, e2⟩ := A.low O o1 o2
      exact ⟨ε, e1, fun x hx x' hx' h1 h2 h3 => C.fib _ hx _ hx' (o4 (e2 x hx h1) (e2 x' hx' h2)
          h3)⟩) differentiable_id Gp (fun x hx => by
      have h1 : deriv (r ∘ Q₄) x = deriv r (Q₄ x) * deriv Q₄ x := deriv_comp _
          (C.holo.differentiableAt (C.opn.mem_nhds (A.maps hx).1)) (A.diff.differentiableAt
          ((isOpen_S h₄).mem_nhds hx))
      change deriv (r ∘ Q₄) x ≠ 0
      rw [h1]; exact mul_ne_zero (C.imm _ (A.maps hx).1) (A.deriv_ne x hx))
  obtain ⟨rfl, P4p⟩ := P4.one LT A.h_pos Gp
  have bp : ∀ (x : ℝ) (j : ℤ), β₄ (x + j) = β₄ x + j := fun x j => by
    have h0 : ∀ x, β₄ (x + 1) = β₄ x + 1 := fun x => by have := P4.bper x; push_cast at this; exact
      this
    induction j using Int.induction_on with
    | zero => simp
    | succ j ih => have := h0 (x + j); push_cast at ih ⊢; rw [← add_assoc, this, ih]; ring
    | pred j ih => have := h0 (x + (-j - 1)); push_cast at ih ⊢; rw [show x + (-(j : ℝ) - 1) + 1 =
        x + -j by ring, ih] at this; linarith
  -- marks upstairs
  have up : ∀ {θ t : ℝ} {p : ℂ}, p ∈ SS → Ld (Rb c) θ p → Tendsto (ΛT θ) (𝓝[>] 0) (𝓝 (t : ℂ))
      → Rm c r Q₄ h₄ θ (β₄.symm (t - n)) := fun {θ t p} hp l ht => by
    obtain ⟨x, hx⟩ := C.exists_mark hc (hST hp) l
    obtain ⟨ε, e0, g, g1, g2, g3⟩ := id hx
    set δ := min ε 1
    have d0 : 0 < δ := lt_min e0 one_pos
    have d1 : Ioo 0 δ ⊆ Ioo 0 ε := Ioo_subset_Ioo_right (min_le_left _ _)
    have d2 : Ioo 0 δ ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right (min_le_right _ _)
    obtain ⟨j, hj⟩ := int_diffX (isPreconnected_Ioo (a := 0) (b := δ)) (P4.hol.continuousOn.comp
        (g1.mono d1) fun s hs => (g2 s (d1 hs)).1) ((LT.cont1 θ).mono d2) (fun s hs =>
      LT.dsk.fib _ (LT.mem θ s (d2 hs)) _ (P4.maps (g2 s (d1 hs)).1)
          (by rw [LT.eq θ s (d2 hs)]; exact ((P4.eq _ (g2 s (d1 hs)).1).trans (g2 s
          (d1 hs)).2).symm)) ⟨δ / 2, by constructor <;> linarith⟩
    have h1 : Tendsto (fun s => μ₄ (g s)) (𝓝[>] 0) (𝓝 (β₄ x : ℂ)) := (P4.lim x).comp
        (tendsto_nhdsWithin_iff.2 ⟨g3, by filter_upwards [Ioo_mem_nhdsGT e0] with s hs using (g2 s
        hs).1⟩)
    have h2 : Tendsto (fun s => μ₄ (g s)) (𝓝[>] 0) (𝓝 (t + j : ℂ)) := (ht.add_const (j :
        ℂ)).congr' (by filter_upwards [Ioo_mem_nhdsGT d0] with s hs using (hj s hs).symm)
    have h3 : β₄ x = t + j := by exact_mod_cast tendsto_nhds_unique h1 h2
    have h4 : β₄.symm (t - n) = x + ((-(j + n) : ℤ) : ℝ) :=
      by rw [OrderIso.symm_apply_eq, bp, h3]; push_cast; ring
    rw [h4]; exact hx.shift A.period _
  -- the visits
  set VV : Set ℝ := Icc a u ∩ α ⁻¹' Ts with hVV
  have hTf : r '' Ts ⊆ fill c := C.fill
  have side : ∀ s ∈ Ioc a u, s ∈ VV → H s ∈ Rt hS ΛS (θ₁ + n) ∨ H s ∈ Lf hS ΛS (θ₂ + n) :=
      fun s hs hsV => by
    have h1 : qS (H s) ∈ r '' Ts := by rw [hHe s hs]; exact mem_image_of_mem r hsV.2
    have h2 : qS (H s) ∉ SS := (LS.dsk.ac.maps (hHm hs)).2
    have ry0 : ∀ {p θ}, p ∈ SS → qS (H s) ∉ ry (Rb c) p θ := fun {p θ} hp h3 => by
      rcases h3 with h3 | ⟨v, hv, h3⟩
      · exact h2 (h3 ▸ hp)
      · exact Y.esc θ v hv (h3 ▸ hTf h1)
    have h4 := (rgn_cov R h2 (ry0 R.hz) (ry0 R.hz')).resolve_left (disjoint_left.1 hTR h1)
    obtain ⟨k, hk⟩ := sec_rgn LS (outer R) S2' S1 isPreconnected_singleton (singleton_subset_iff.2
        (hHm hs)) (mapsTo_singleton.2 h4) (singleton_nonempty _)
    have hk := hk rfl
    rcases le_or_gt k n with h5 | h5
    · have h6 : (k : ℝ) ≤ n := by exact_mod_cast h5
      left; exact LS.rt_mono (LS.mark_add S1 k) (by linarith) hk.2
    · have h6 : (n : ℝ) + 1 ≤ k := by exact_mod_cast h5
      right; exact LS.lf_anti (LS.mark_add S2' k) (by linarith) hk.1
  have oR := (LS.sides (LS.mark_add S1 n)).1
  have oL := (LS.sides (LS.mark_add S2 n)).2.1
  have dRL : Disjoint (Rt hS ΛS (θ₁ + n)) (Lf hS ΛS (θ₂ + n)) := (LS.sides (LS.mark_add S1
      n)).2.2.1.mono_right (LS.lf_anti (LS.mark_add S2 n) (by linarith [R.lt]))
  -- the arc, with the sides `X₁`, `X₂` at its ends
  obtain ⟨X₁, X₂, hX, τ₁, τ₂, q1, q2, q3, q4, q5, q6, q7⟩ : ∃ X₁ X₂ : Set ℂ, (X₁ =
      Rt hS ΛS (θ₁ + n) ∧ X₂ = Lf hS ΛS (θ₂ + n) ∨ X₁ = Lf hS ΛS (θ₂ + n) ∧ X₂ = Rt hS ΛS (θ₁ +
      n)) ∧ ∃ τ₁ τ₂, a ≤ τ₁ ∧ τ₁ < τ₂ ∧ τ₂ ≤ u ∧ α τ₁ ∈ Ts ∧ α τ₂ ∈ Ts ∧
      (∀ τ ∈ Ioo τ₁ τ₂, τ ∉ VV) ∧ (∀ᶠ y in 𝓝[>] τ₁, H y ∈ X₁) ∧ ∀ᶠ y in 𝓝[<] τ₂, H y ∈ X₂ := by
    have key (X Y : Set ℂ) :=
      crossing_arc_endpoints (X₁ := X) (X₂ := Y) (H := H) hau ha C.cpt.isClosed hH ha0 ha1
    rcases hn with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨_, _, Or.inl ⟨rfl, rfl⟩, key _ _ oR oL dRL side h1 h2⟩
    · exact ⟨_, _, Or.inr ⟨rfl, rfl⟩,
        key _ _ oL oR dRL.symm (fun s hs h => (side s hs h).symm) h1 h2⟩
  have sub : Ioo τ₁ τ₂ ⊆ Ioc a u := fun t ht => ⟨q1.trans_lt ht.1, ht.2.le.trans q3⟩
  have sub' : Ioo τ₁ τ₂ ⊆ Icc a u := fun t ht => Ioc_subset_Icc_self (sub ht)
  have αm : MapsTo α (Ioo τ₁ τ₂) (D \ Ts) := fun t ht => ⟨haD (sub' ht), fun h1 => q6 t ht ⟨sub'
      ht, h1⟩⟩
  -- the lift of the arc
  have τm : (τ₁ + τ₂) / 2 ∈ Ioo τ₁ τ₂ := ⟨by linarith, by linarith⟩
  obtain ⟨κ₀, j1, j2, j3⟩ := lift_arc_interval A q2 (ha.mono sub') αm
  have nuS : ∀ x ∈ S h₄, qS (μT (μ₄ x)) = r (Q₄ x) := fun x hx => by rw [f3 _ (P4.maps hx),
      P4.eq x hx]
  obtain ⟨m, hm⟩ := int_diffX (isPreconnected_Ioo (a := τ₁) (b := τ₂)) (hH.mono sub)
      ((f1.continuousOn.comp P4.hol.continuousOn P4.maps).comp j1 j2) (fun t ht => LS.dsk.fib _
      (f2 (P4.maps (j2 ht))) _ (hHm (sub ht)) (by
    rw [hHe t (sub ht)]; exact (nuS _ (j2 ht)).trans (congrArg r (j3 t ht)))) ⟨_, τm⟩
  set κ : ℝ → ℂ := fun t => κ₀ t + m with hκ
  have i1 : ContinuousOn κ (Ioo τ₁ τ₂) := j1.add continuousOn_const
  have i2 : MapsTo κ (Ioo τ₁ τ₂) (S h₄) := fun t ht => add_int_mem (j2 ht) m
  have i3 : ∀ t ∈ Ioo τ₁ τ₂, Q₄ (κ t) = α t := fun t ht => by simp only [hκ]; rw [Pw.per_int
      A.period m _ (j2 ht), j3 t ht]
  have i4 : ∀ t ∈ Ioo τ₁ τ₂, H t = μT (μ₄ (κ t)) := fun t ht => by
    have h1 := Funnel.per_int (f := μ₄) (c := 1) P4p (j2 ht) m
    have h2 := Funnel.per_int (f := μT) (c := 1) f5 (P4.maps (j2 ht)) m
    rw [mul_one] at h1 h2
    rw [hm t ht]; simp only [hκ, Function.comp_apply]; rw [h1, h2]
  -- its ends
  obtain ⟨B, hB⟩ := C.bdd.exists_norm_le
  have Qb : ∀ x ∈ S h₄, ‖Q₄ x‖ ≤ B := fun x hx => hB _ (A.maps hx).1
  have Qn : ∀ {p : ℂ}, p ∈ Ts → ∃ x ∈ S h₄, Q₄ x ≠ p := fun {p} hp => ⟨_, Funnel.mid_mem A.h_pos,
      fun e => (A.maps (Funnel.mid_mem A.h_pos)).2 (e ▸ hp)⟩
  have im0 : ∀ {F : Filter ℝ} {p : ℂ}, p ∈ Ts → Tendsto α F (𝓝 p) → (∀ᶠ t in F, t ∈ Ioo τ₁ τ₂)
      → Tendsto (fun t => (κ t).im) F (𝓝 0) := fun {F p} hp h1 h2 => by
    refine tendsto_order.2 ⟨fun x hx => h2.mono fun t ht => hx.trans (i2 ht).1, fun x hx => ?_⟩
    obtain ⟨O, o1, o2, o3⟩ := A.onto x hx
    filter_upwards [h2, h1.eventually (o1.mem_nhds (o2 hp))] with t ht h3
    obtain ⟨w, w1, w2, w3⟩ := o3 _ h3 (αm ht).2
    obtain ⟨j, hj⟩ := C.fib _ w1 _ (i2 ht) (by rw [w3, i3 t ht])
    rw [hj]; simpa using w2
  have E1 : ∀ᶠ t in 𝓝[>] τ₁, t ∈ Ioo τ₁ τ₂ := Ioo_mem_nhdsGT q2
  have E2 : ∀ᶠ t in 𝓝[<] τ₂, t ∈ Ioo τ₁ τ₂ := Ioo_mem_nhdsLT q2
  have α1 : Tendsto α (𝓝[>] τ₁) (𝓝 (α τ₁)) := (ha τ₁ ⟨q1, q2.le.trans q3⟩).tendsto.mono_left
      (nhdsWithin_le_of_mem (by filter_upwards [E1] with t ht using sub' ht))
  have α2 : Tendsto α (𝓝[<] τ₂) (𝓝 (α τ₂)) := (ha τ₂ ⟨q1.trans q2.le, q3⟩).tendsto.mono_left
      (nhdsWithin_le_of_mem (by filter_upwards [E2] with t ht using sub' ht))
  obtain ⟨x₁, X1⟩ := land_real' A.h_pos A.diff Qb A.period (Qn q4) q2 i1 (fun t ht => i2 ht)
      (im0 q4 α1 E1) (α1.congr' (E1.mono fun t ht => (i3 t ht).symm))
  obtain ⟨x₂, X2⟩ := Wr5.land_real A.h_pos A.diff Qb A.period (Qn q5) q2 i1 (fun t ht => i2 ht)
      (im0 q5 α2 E2) (α2.congr' (E2.mono fun t ht => (i3 t ht).symm))
  -- the ends and the marks
  have eR : ∀ {F : Filter ℝ} [F.NeBot] {x : ℝ}, (∀ᶠ t in F, t ∈ Ioo τ₁ τ₂) → Tendsto κ F (𝓝 (x :
      ℂ)) → (∀ᶠ t in F, H t ∈ Rt hS ΛS (θ₁ + n)) → β₄.symm (t₁ - n) ≤ x := fun {F _ x}
      h1 h2 h3 => by
    rw [OrderIso.symm_apply_le]
    exact LT.rt_end (LT.mark_add T1 n) ((P4.lim x).comp (tendsto_nhdsWithin_iff.2 ⟨h2,
        h1.mono fun t ht => i2 ht⟩)) ((h1.and h3).mono fun t ht => pull_rt LT LS (LT.mark_add T1
        n) (LS.mark_add S1 n) (f4 _) (f7 _) (P4.maps (i2 ht.1)) (i4 t ht.1 ▸ ht.2)).frequently
      (h1.mono fun t ht => P4.maps (i2 ht))
  have eL : ∀ {F : Filter ℝ} [F.NeBot] {x : ℝ}, (∀ᶠ t in F, t ∈ Ioo τ₁ τ₂) → Tendsto κ F (𝓝 (x :
      ℂ)) → (∀ᶠ t in F, H t ∈ Lf hS ΛS (θ₂ + n)) → x ≤ β₄.symm (t₂ - n) := fun {F _ x}
      h1 h2 h3 => by
    rw [OrderIso.le_symm_apply]
    exact LT.lf_end (LT.mark_add T2 n) ((P4.lim x).comp (tendsto_nhdsWithin_iff.2 ⟨h2,
        h1.mono fun t ht => i2 ht⟩)) ((h1.and h3).mono fun t ht => pull_lf LT LS (LT.mark_add T2
        n) (LS.mark_add S2 n) (f4 _) (f6 _) (P4.maps (i2 ht.1)) (i4 t ht.1 ▸ ht.2)).frequently
      (h1.mono fun t ht => P4.maps (i2 ht))
  refine ⟨τ₁, τ₂, q1, q2, q3, κ, i1, i2, i3, x₁, x₂, β₄.symm (t₂ - n), β₄.symm (t₁ - n), X1, X2,
      up R.hz' R.l' T2, up R.hz R.l T1, β₄.symm.strictMono (by linarith), ?_, ?_, q4, q5⟩
  · rw [OrderIso.symm_apply_lt]
    have := bp (β₄.symm (t₂ - n)) 1
    rw [Int.cast_one, OrderIso.apply_symm_apply] at this
    rw [this]; linarith
  · rcases hX with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨eL E2 X2 q7.2, eR E1 X1 q7.1⟩
    · exact Or.inr ⟨eL E1 X1 q7.1, eR E2 X2 q7.2⟩

/--
**the arc over a side, as a part of an injective curve `g`**: the form that `Case2` needs -/
theorem arcs_ar {SS : Set ℂ} {qS : ℂ → ℂ} {hS : ℝ} {ΛS : ℝ → ℝ → ℂ} {z z' : ℂ} {X : ℝ × ℝ}
    (LS : La c SS qS hS ΛS) (R : Rg2 c SS z z' X.1 X.2) (hzz : z ≠ z') {p s : ℕ}
    {pr : ℕ → ℂ → ℂ} {D Ts : Set ℂ} {r Q₄ : ℂ → ℂ} {h₄ : ℝ}
    (C : Dsk c D (fun z => pr (s * p) (r z)) Ts Q₄ h₄) (rd : DifferentiableOn ℂ r D)
    (ri : ∀ z ∈ D, deriv r z ≠ 0) (hO : MapsTo (fun z => pr (s * p) (r z)) D (Om c 0))
    (hST : SS ⊆ (fun z => pr (s * p) (r z)) '' Ts)
    (hT : ∀ x ∈ D, pr (s * p) (r x) ∈ (fun z => pr (s * p) (r z)) '' Ts → x ∈ Ts)
    (hTR : Disjoint ((fun z => pr (s * p) (r z)) '' Ts) (Rgn c SS z z' X.1 X.2)) {g : Cv}
    {β H : ℝ → ℂ} {a u : ℝ} (hg : InjOn g.γ (Ioo a u)) (hga : g.a ≤ a) (hgu : u ≤ g.b)
    (hau : a < u) (hb : ContinuousOn β (Icc a u)) (hbD : MapsTo β (Icc a u) D)
    (hbg : ∀ t ∈ Ioo a u, r (β t) = g.γ t) (hb0 : β a ∈ Ts) (hb1 : β u ∈ Ts)
    (hH : ContinuousOn H (Ioc a u)) (hHm : MapsTo H (Ioc a u) (S hS))
    (hHe : ∀ y ∈ Ioc a u, qS (H y) = pr (s * p) (r (β y))) {n : ℤ}
    (hn :
      ((∀ᶠ y in 𝓝[>] a, H y ∈ Rt hS ΛS (X.1 + n)) ∧ H u ∈ Lf hS ΛS (X.2 + n)) ∨
        ((∀ᶠ y in 𝓝[>] a, H y ∈ Lf hS ΛS (X.2 + n)) ∧ H u ∈ Rt hS ΛS (X.1 + n))) :
    ∃ κ : Cv, Part κ g ∧ κ.b ≤ u ∧ Ar c p pr s r Q₄ h₄ X κ :=
  by
  obtain
    ⟨τ₁, τ₂, q1, q2, q3, k, k1, k2, k3, x₁, x₂, u', v', l1, l2, m1, m2, m3, m4, m5, m6,
      m7⟩ :=
    arcs LS R hzz C hO hST hT hTR hau hb hbD hb0 hb1 hH hHm hHe hn
  have c0 : g.a ≤ τ₁ := hga.trans q1
  have c1 : τ₂ ≤ g.b := q3.trans hgu
  have sub : Ioo τ₁ τ₂ ⊆ Icc a u := fun t ht => ⟨q1.trans ht.1.le, ht.2.le.trans q3⟩
  have e1 : ∀ᶠ t in 𝓝[>] τ₁, t ∈ Ioo τ₁ τ₂ := Ioo_mem_nhdsGT q2
  have e2 : ∀ᶠ t in 𝓝[<] τ₂, t ∈ Ioo τ₁ τ₂ := Ioo_mem_nhdsLT q2
  have K : Wr5.Ark Ts Q₄ h₄ k τ₁ τ₂ x₁ x₂ (β τ₁) (β τ₂) :=
    ⟨q2, k1, fun t ht => k2 ht, l1, l2, m6, m7,
      ((hb τ₁ ⟨q1, q2.le.trans q3⟩).tendsto.mono_left
            (nhdsWithin_le_of_mem (by filter_upwards [e1] with t ht using sub ht))).congr'
        (e1.mono fun t ht => (k3 t ht).symm),
      ((hb τ₂ ⟨q1.trans q2.le, q3⟩).tendsto.mono_left
            (nhdsWithin_le_of_mem (by filter_upwards [e2] with t ht using sub ht))).congr'
        (e2.mono fun t ht => (k3 t ht).symm)⟩
  refine
    ⟨part g c0 q2 c1, part_part g c0 q2 c1, q3,
      Wr5.ends_lift C rd ri (part g c0 q2 c1) (hg.mono (Ioo_subset_Ioo q1 q3)) K
        (fun t ht => ?_) m1 m2 m3 m4 ?_ ?_⟩
  · rw [k3 t ht]; exact hbg t ⟨q1.trans_lt ht.1, ht.2.trans_le q3⟩
  · rcases m5 with h | h
    exacts [(min_le_right _ _).trans h.1, (min_le_left _ _).trans h.1]
  · rcases m5 with h | h
    exacts [h.2.trans (le_max_left _ _), h.2.trans (le_max_right _ _)]

lemma uk_om (m k : ℕ) : Uk (f c)^[m] (Om c 0) k ⊆ Om c 0 := fun z hz => by
  have h1 : (f c)^[m * k] z ∈ Om c 0 := by rw [Function.iterate_mul]; exact hz
  rw [om1, Fl.Gr_iter] at h1
  rw [om1]
  exact (le_mul_of_one_le_left (Gr_nonneg c z) (one_le_pow₀ one_le_two)).trans_lt h1

section stage
variable {b : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y y' : ℕ → ℂ} {K : ℕ → Set ℂ}
  {J l p a₁ k M i₀ s : ℕ} [NeZero p] {U : ℕ → Set ℂ} {CC L : ℕ → ZMod p → Set ℂ}
  {Y : ℕ → Set ℂ} {pr fs is : ℕ → ℂ → ℂ} {h₃ : ℝ} {P₃ : ℂ → ℂ} {D K' T : Set ℂ}
  {r E : ℂ → ℂ}

/-- `T*` is the full preimage of its image in the plane -/
lemma ts_sat (Z : Stage c n J l p U CC L Y pr fs is)
    (hS : Snd c n l a₁ (s * n l) (U (s * p)) (Y (s * p)) (pr (s * p)) h₃ P₃ D K' r E) :
    ∀ x ∈ D,
      pr (s * p) (r x) ∈ (fun z => pr (s * p) (r z)) '' Ts c n l p pr s D K' r T →
        x ∈ Ts c n l p pr s D K' r T :=
  by
  rintro x hx ⟨w, hw, e⟩
  have e : pr (s * p) (r w) = pr (s * p) (r x) := e
  obtain ⟨g, Pg, Eg, F⟩ := Z.proj.cover (s * p)
  have h1 : w ∈ D ∩ r ⁻¹' (Y (s * p) ∩ pr (s * p) ⁻¹' ((f c)^[s * n l] ⁻¹' Lit c (n l))) :=
    hS.pre.symm ▸ hw.1
  have h2 : r w ∈ U (s * p) ∩ pr (s * p) ⁻¹' Kk (f c)^[n (J - 1)] (Base c n J) (s * p) :=
    F.pre.symm ▸ h1.2.1
  have mv : ∀ B : Set ℂ, pr (s * p) (r w) ∈ B → pr (s * p) (r x) ∈ B := fun B h => by
    rwa [← e]
  have h3 : r x ∈ Y (s * p) := by rw [← F.pre]; exact ⟨hS.maps hx, mv (Kk (f c)^[n (J - 1)]
      (Base c n J) (s * p)) h2.2⟩
  refine ⟨?_, mv ((f c)^[s * n l] ⁻¹' T) hw.2⟩
  have h4 : x ∈ D ∩ r ⁻¹' (Y (s * p) ∩ pr (s * p) ⁻¹' ((f c)^[s * n l] ⁻¹' Lit c (n l))) :=
    ⟨hx, h3, mv ((f c)^[s * n l] ⁻¹' Lit c (n l)) h1.2.2⟩
  rwa [hS.pre] at h4

/-- **the arc over a side in the second cover** -/
theorem arcs_case (HL : Lvs b c n t t' ρ y) (Z : Stage c n J l p U CC L Y pr fs is)
    (N : Nst c (l + 3) n t t' y y' K)
    (ha : Bsh c (n (l - 1)) (n l) a₁ ⊆ Yk (f c)^[n (J - 1)] (Base c n J) 0 0)
    (hS : Snd c n l a₁ (s * n l) (U (s * p)) (Y (s * p)) (pr (s * p)) h₃ P₃ D K' r E)
    (hT : IsT c n t t' y y' l a₁ k M i₀ T) {h₄ : ℝ} {Q₄ : ℂ → ℂ}
    (A : AC (Ts c n l p pr s D K' r T) (D \ Ts c n l p pr s D K' r T) Q₄ h₄) {SS : Set ℂ}
    {qS : ℂ → ℂ} {hS' : ℝ} {ΛS : ℝ → ℝ → ℂ} {z z' : ℂ} {X : ℝ × ℝ} (LS : La c SS qS hS' ΛS)
    (R : Rg2 c SS z z' X.1 X.2) (hzz : z ≠ z')
    (hST : SS ⊆ (fun z => pr (s * p) (r z)) '' Ts c n l p pr s D K' r T)
    (hTR : Disjoint ((f c)^[s * n l] ⁻¹' T) (Rgn c SS z z' X.1 X.2)) {g : Cv} {β H : ℝ → ℂ}
    {a u : ℝ} (hg : InjOn g.γ (Ioo a u)) (hga : g.a ≤ a) (hgu : u ≤ g.b) (hau : a < u)
    (hb : ContinuousOn β (Icc a u)) (hbD : MapsTo β (Icc a u) D)
    (hbg : ∀ t ∈ Ioo a u, r (β t) = g.γ t) (hb0 : β a ∈ Ts c n l p pr s D K' r T)
    (hb1 : β u ∈ Ts c n l p pr s D K' r T) (hH : ContinuousOn H (Ioc a u))
    (hHm : MapsTo H (Ioc a u) (S hS'))
    (hHe : ∀ y ∈ Ioc a u, qS (H y) = pr (s * p) (r (β y))) {n' : ℤ}
    (hn :
      ((∀ᶠ y in 𝓝[>] a, H y ∈ Rt hS' ΛS (X.1 + n')) ∧ H u ∈ Lf hS' ΛS (X.2 + n')) ∨
        ((∀ᶠ y in 𝓝[>] a, H y ∈ Lf hS' ΛS (X.2 + n')) ∧ H u ∈ Rt hS' ΛS (X.1 + n'))) :
    ∃ κ : Cv, Part κ g ∧ κ.b ≤ u ∧ Ar c p pr s r Q₄ h₄ X κ :=
  by
  obtain ⟨g', Pg, Eg, F⟩ := Z.proj.cover (s * p)
  refine
    arcs_ar LS R hzz (Wr5.dsk_ts HL Z N ha hS hT A) hS.holo hS.imm
      (fun x hx => uk_om _ _ (F.maps (hS.maps hx))) hST (ts_sat Z hS) (hTR.mono_left ?_) hg
      hga hgu hau hb hbD hbg hb0 hb1 hH hHm hHe hn
  rintro _ ⟨w, hw, rfl⟩; exact hw.2
end stage

end MLC.Wz
