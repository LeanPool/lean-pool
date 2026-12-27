/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PtQ
public import LeanPool.MandelbrotLocalConnectivity.PtO

/-! # Bushes in the normal form: heights of the next level

Package B6 of `notes-review/PartB-blueprint.md`, M2 of `PartB-referee.md`: in the filled cover at
the bush `X` the bushes of the next level have annular covers of height `≥ 1 / (4K)`, if the
covers in the plane, at `X` and at
these bushes, have height `≥ 1 / K`.

* `ac_image`, `ac_mono`: images of annular covers under injective maps; a smaller annulus with the
  same hole has a smaller height;
* `hull_comp`: the components of an intersection of disks are disks;
* `high_bush`: M2. -/

public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate
open MLC.Funnel MLC.Cusp MLC.ArmLoop MLC.CoverFacts MLC.CanonProof MLC.Fl

noncomputable section
namespace MLC.Pt

/-- the image of an annular cover under an injective holomorphic map -/
theorem ac_image {K Y N : Set ℂ} {Q σ : ℂ → ℂ} {m : ℝ} (A : AC K Y Q m) (hN : IsOpen N)
    (hKY : K ∪ Y ⊆ N) (hd : DifferentiableOn ℂ σ N) (hi : InjOn σ N) :
    AC (σ '' K) (σ '' Y) (fun z => σ (Q z)) m :=
  by
  obtain ⟨τ, t1, t2, t3, t4, t5⟩ := exists_inv hN hd hi
  have hY : ∀ y ∈ Y, y ∈ N := fun y hy => hKY (.inr hy)
  have hK : ∀ y ∈ K, y ∈ N := fun y hy => hKY (.inl hy)
  have hQ : ∀ z ∈ S m, Q z ∈ N := fun z hz => hY _ (A.maps hz)
  refine
    ⟨A.h_pos, hd.comp A.diff hQ, fun z hz => mem_image_of_mem _ (A.maps hz), fun z hz => ?_,
      fun z hz => by rw [A.period z hz], ?_, fun C hC g hg hm y₀ hy₀ a ha e => ?_,
      fun O hO hKO => ?_, ?_, fun t ht => ?_⟩
  · have h1 :=
      (hd.differentiableAt (hN.mem_nhds (hQ z hz))).hasDerivAt.comp z
        (A.diff.differentiableAt ((isOpen_S m).mem_nhds hz)).hasDerivAt
    rw [show (fun z => σ (Q z)) = σ ∘ Q from rfl, h1.deriv]
    exact mul_ne_zero (Koebe.deriv_ne_zero_of_injOn hN hd hi (hQ z hz)) (A.deriv_ne z hz)
  · rintro _ ⟨y, hy, rfl⟩; obtain ⟨z, hz, rfl⟩ := A.surj y hy; exact ⟨z, hz, rfl⟩
  · have hm' : MapsTo g C (σ '' N) := fun y hy => image_mono (fun y hy => hY y hy) (hm hy)
    obtain ⟨G, g1, g2, g3, g4⟩ :=
      A.lift C hC (fun y => τ (g y)) (t2.continuousOn.comp hg hm')
        (fun y hy => by
          obtain ⟨u, hu, e⟩ := hm hy; change τ (g y) ∈ Y
          rw [← e, t5 u (hY u hu)]; exact hu) y₀ hy₀ a ha (by rw [← e, t5 _ (hQ a ha)])
    exact ⟨G, g1, g2, fun y hy => by simp only [g3 y hy]; exact t4 _ (hm' hy), g4⟩
  · obtain ⟨ε, ε0, hε⟩ :=
      A.low (N ∩ σ ⁻¹' O) (hd.continuousOn.isOpen_inter_preimage hN hO) fun x hx =>
        ⟨hK x hx, hKO (mem_image_of_mem _ hx)⟩
    exact ⟨ε, ε0, fun z hz hz' => (hε z hz hz').2⟩
  · obtain ⟨ε, ε0, hε⟩ := A.inj
    exact ⟨ε, ε0, fun z hz w hw h1 h2 e => hε z hz w hw h1 h2 (hi (hQ z hz) (hQ w hw) e)⟩
  · obtain ⟨O, o1, o2, o3⟩ := A.onto t ht
    refine
      ⟨σ '' (O ∩ N),
        Short.isOpen_image (o1.inter hN) (hd.mono inter_subset_right)
          (hi.mono inter_subset_right),
        image_mono fun x hx => ⟨o2 hx, hK x hx⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩ h
    obtain ⟨z, h1, h2, rfl⟩ := o3 u hu.1 fun h' => h (mem_image_of_mem _ h')
    exact ⟨z, h1, h2, rfl⟩

/-- **a smaller annulus with the same hole has a smaller height** -/
theorem ac_mono {K Y Z : Set ℂ} {P Q : ℂ → ℂ} {m h : ℝ} (hK : Cont K) (A : AC K Y Q m)
    (B : AC K Z P h) (hYZ : Y ⊆ Z) (hY : Disjoint K Y) (hZ : Disjoint K Z) (hYo : IsOpen (K ∪ Y))
    (hZo : IsOpen (K ∪ Z)) : m ≤ h := by
  obtain ⟨φ, Θ, X⟩ := hER K hK.cpt hK.conn hK.full hK.ntr
  obtain ⟨q, hq⟩ := hK.conn.nonempty
  obtain ⟨M, m1, m2, m3⟩ := FunnelFacts.AC_turn A X hY hYo hq
  obtain ⟨M', n1, n2, n3⟩ := FunnelFacts.AC_turn B X hZ hZo hq
  have hm := A.h_pos
  have hh := B.h_pos
  -- a low horizontal segment, and its low lift
  obtain ⟨O, o1, o2, o3⟩ := B.onto (h / 4) (by linarith)
  obtain ⟨ε, ε0, hε⟩ := A.low O o1 o2
  set z₁ : ℂ := ((min (ε / 2) (m / 2) : ℝ) : ℂ) * I with hz₁d
  have im1 : ∀ t : ℝ, (z₁ + t).im = min (ε / 2) (m / 2) := fun t => by simp [hz₁d]
  have hlow : ∀ t : ℝ, z₁ + t ∈ S m := fun t => ⟨by rw [im1]; positivity,
      by rw [im1]; exact (min_le_right _ _).trans_lt (by linarith)⟩
  have hz₁ : z₁ ∈ S m := by simpa using hlow 0
  obtain ⟨g, g1, g2⟩ := low_lift (s := h / 4) B (by linarith) (show (-1 : ℝ) < 2 by norm_num)
      (c := fun t => Q (z₁ + t)) (A.diff.continuousOn.comp (by fun_prop) fun t _ => hlow t)
      fun t _ => by
    obtain ⟨w, w1, w2, w3⟩ := o3 (Q (z₁ + t)) (hε _ (hlow t)
      (by rw [im1]; exact (min_le_left _ _).trans_lt (by linarith)))
      fun h => disjoint_left.1 hY h (A.maps (hlow t))
    exact ⟨w, ⟨w1.1, w2⟩, w3⟩
  have m0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by norm_num
  have m1' : (1 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by norm_num
  have hs4 : S (h / 4) ⊆ S h := S_mono (by linarith)
  have hs42 : S (h / 4) ⊆ S (h / 2) := S_mono (by linarith)
  obtain ⟨T, t1, t2, t3, t4⟩ := B.lift _ (convex_S m) Q A.diff.continuousOn (fun z hz => hYZ
      (A.maps hz)) _ hz₁ (g 0) (hs4 (g2 0 m0).1) (by simpa using (g2 0 m0).2)
  have hc := (convex_S m).isPreconnected
  have hT1 : T (z₁ + 1) = g 1 := by
    have := B.uniq (C := Ioo (-1 : ℝ) 2) isPreconnected_Ioo (f := fun t : ℝ => T (z₁ + t)) (g :=
        g) (t1.comp (by fun_prop) fun t _ => hlow t) g1 (fun t _ => t2 (hlow t)) (fun t ht => by
      rw [t3 _ (hlow t), (g2 t ht).2]) m0 (by simpa using t4) 1 m1'
    simpa using this
  obtain ⟨n, hn1⟩ := B.inj_half (hs42 (g2 0 m0).1) (hs42 (g2 1 m1').1) (by
    rw [(g2 0 m0).2, (g2 1 m1').2]; simp only [ofReal_zero, add_zero, ofReal_one]; exact (A.period
        z₁ hz₁).symm)
  have hn : ∀ z ∈ S m, T (z + 1) = T z + n := fun z hz => by
    refine B.uniq hc (f := fun z => T (z + 1)) (g := fun z => T z + (n : ℂ)) (t1.comp (by
        fun_prop) fun z hz => CoverFacts.add_one_mem hz) (t1.add continuousOn_const)
        (fun z hz => t2 (CoverFacts.add_one_mem hz))
      (fun z hz => ?_) hz₁ (by simp only [hT1, t4, hn1]) z hz
    rw [t3 _ (CoverFacts.add_one_mem hz), A.period z hz, per_int (f := P) (c := 0)
        (fun z hz => by rw [B.period z hz, add_zero]) (t2 hz), t3 z hz]; ring
  obtain ⟨d, hd⟩ := CoverFacts.int_diff hc (f := fun z => M' (T z)) (g := M) (n1.comp t1 t2)
      m1 (fun z hz => by rw [n2 _ (t2 hz), m2 z hz, t3 z hz]) ⟨_, hz₁⟩
  have h1 : (n : ℂ) = 1 := by
    have e1 := hd _ (CoverFacts.add_one_mem hz₁)
    simp only [hn z₁ hz₁, m3 z₁ hz₁] at e1
    rw [per_int (f := M') (c := 1) n3 (t2 hz₁), hd z₁ hz₁] at e1
    linear_combination e1
  exact equi_le hm hh (B.lift_diff (isOpen_S m) A.diff t1 t2 t3) t2 fun z hz => by rw [hn z hz, h1]

/-- the disks around `K` have no holes -/
lemma hull_D {K : Set ℂ} {P : ℂ → ℂ} {H t : ℝ} (C : Collar K P H) (h0 : 0 < t)
    (ht : t < H) : MLC.Unif.Hull (D K P t) :=
  hull_of_compl ((C.isCompact_Dc h0 ht).isBounded.subset D_subset_Dc)
    (C.isPreconnected_compl h0 ht)

/-- continua in `K` have copies in the filled cover -/
lemma pre_image {U 𝒦 K : Set ℂ} {h : ℝ} {P : ℂ → ℂ} {D' K' : Set ℂ} {ρ E : ℂ → ℂ}
    (F : Filled U 𝒦 K h P D' K' ρ E) {Q : Set ℂ} (hQ : Q ⊆ K) : ρ '' (K' ∩ ρ ⁻¹' Q) = Q :=
  by
  ext x; constructor
  · rintro ⟨u, hu, rfl⟩; exact hu.2
  · intro hx
    obtain ⟨u, hu, rfl⟩ : x ∈ ρ '' K' := F.img.symm ▸ hQ hx
    exact ⟨u, ⟨hu, hx⟩, rfl⟩

lemma cont_pre {U 𝒦 K : Set ℂ} {h : ℝ} {P : ℂ → ℂ} {D' K' : Set ℂ} {ρ E : ℂ → ℂ}
    (F : Filled U 𝒦 K h P D' K' ρ E) {Q : Set ℂ} (cQ : Cont Q) (hQ : Q ⊆ K) :
    Cont (K' ∩ ρ ⁻¹' Q) := by
  have hh := F.ac.h_pos
  have cE := colE F
  have hS4 : S (h / 4) ⊆ S (h / 2) := S_mono (by linarith)
  have hS2 : S (h / 2) ⊆ S h := S_mono (by linarith)
  have DD : D K' E (h / 4) ⊆ D K' E (h / 2) := union_subset_union_right _ (image_mono hS4)
  have DE : D K' E (h / 2) ⊆ D' :=
    union_subset F.sub (by rintro _ ⟨z, hz, rfl⟩; exact (F.e_maps (hS2 hz)).1)
  have CE : IsOpen (D K' E (h / 4)) := cE.nhd _ (by linarith) (by linarith)
  have hρi := (rho_inj F).mono DD
  have hρd := F.holo.mono (DD.trans DE)
  obtain ⟨σ, o1, o2, o3, o4, o5⟩ := exists_inv CE hρd hρi
  have e : σ '' Q = K' ∩ ρ ⁻¹' Q :=
    by
    conv_lhs => rw [← pre_image F hQ, image_image]
    exact
      (image_congr (g := id) fun u (hu : u ∈ K' ∩ ρ ⁻¹' Q) => o5 u (.inl hu.1)).trans
        (image_id _)
  have hQW : Q ⊆ ρ '' D K' E (h / 4) := by
    rw [← pre_image F hQ]
    exact image_mono (inter_subset_left.trans subset_union_left)
  have hσi : InjOn σ (ρ '' D K' E (h / 4)) := fun x hx y hy e => by
    rw [← o4 x hx, e, o4 y hy]
  have e2 : σ '' (ρ '' D K' E (h / 4)) = D K' E (h / 4) := by
    rw [image_image]
    exact (image_congr (g := id) fun u hu => o5 u hu).trans (image_id _)
  rw [← e]
  exact
    ⟨cQ.cpt.image_of_continuousOn (o2.continuousOn.mono hQW),
      cQ.conn.image _ (o2.continuousOn.mono hQW),
      full_image o1 o2 hσi cQ.cpt hQW cQ.full (Z := D K' E (h / 4)) (e2 ▸ image_mono hQW)
        e2.ge (cE.isPreconnected_compl (by linarith) (by linarith))
        ((cE.isCompact_Dc (by linarith) (by linarith : h / 4 < h)).isBounded.subset
          D_subset_Dc),
      cQ.ntr.image_of_injOn (hσi.mono hQW)⟩

end MLC.Pt
