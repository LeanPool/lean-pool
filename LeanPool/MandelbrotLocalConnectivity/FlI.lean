/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.FlH

/-!
# The collar of a primary island

Let `p ∣ t`, `P : S h → U 0 ∖ C` the annular cover at `C 0 i`, and `Q : S h → U t` a lift of `P`
by `𝐟^t`.

* `isl_low`: if `Q` comes close to `L t i ∪ L t j` at small heights, `j ≠ i`, then the lower line
  of `Q` is at the island `Isl t i`.
* `isl_onto`: then `Q` is onto a punctured neighborhood of the island, with small heights.
* `isl_conv`: a curve that starts at the island, and whose image by `𝐟^t` lifts to a curve `w` of
  the strip that starts at the lower line, is `Q ∘ (w + n)`.
* `lifted_mk`: so `Lifted.low` and `Lifted.far` follow from the other fields; `good_left`,
  `good_right`: the last two fields of `Good` from triviality downstairs.
-/

public section

open Set Filter Topology Complex Metric Function

namespace MLC.Fl
open MLC.Tw MLC.CanonProof MLC.Funnel MLC.CoverFacts

section
variable {p : ℕ} [NeZero p] {U : ℕ → Set ℂ} {C L : ℕ → ZMod p → Set ℂ} {fs is : ℕ → ℂ → ℂ}
  (T : Tower p U C fs is) (H : Little U C L fs is) {t : ℕ} (ht : (t : ZMod p) = 0)
  {i : ZMod p} {P Q : ℂ → ℂ} {h : ℝ} (A : AC (C 0 i) (U 0 \ ⋃ j, C 0 j) P h)
  (hQ : ContinuousOn Q (S h)) (hQm : MapsTo Q (S h) (U t))
  (hQP : ∀ z ∈ S h, ft fs 0 t (Q z) = P z)
include T H ht

lemma isl_eq' (i : ZMod p) : Isl U C fs t i = L t i ∩ ft fs 0 t ⁻¹' C 0 i := by
  rw [isl_eq T H, ht, add_zero]

/-- the island is isolated in the preimage of `L 0 i` -/
lemma isl_iso (i : ZMod p) :
    ∃ O,
      IsOpen O ∧ Isl U C fs t i ⊆ O ∧ O ⊆ U t ∧ O ∩ ft fs 0 t ⁻¹' C 0 i ⊆ Isl U C fs t i :=
  by
  obtain ⟨O, o1, o2, o3, o4⟩ := H.iso_t T t i
  rw [ht, add_zero] at o4
  rw [isl_eq' T H ht]
  exact
    ⟨O, o1, inter_subset_left.trans o2, o3, fun z hz => ⟨o4 ⟨hz.1, H.sub 0 i hz.2⟩, hz.2⟩⟩

include A hQ hQm hQP

theorem isl_low {j : ZMod p} (hij : i ≠ j) (hn : ∀ V, IsOpen V → L t i ∪ L t j ⊆ V → ∀ ε > 0,
    ∃ z ∈ S h, z.im < ε ∧ Q z ∈ V) :
    ∀ O, IsOpen O → Isl U C fs t i ⊆ O → ∃ ε > 0, ∀ z ∈ S h, z.im < ε → Q z ∈ O := by
  intro W hW hWI
  have hF := ft_cont T t
  obtain ⟨O, o1, o2, o3, o4⟩ := isl_iso T H ht i
  obtain ⟨O', W', w1, w2, w3, w4, w5⟩ := trap' (T.opn t) hF (isl_cpt T H t i) (isl_sub T H t i)
      o1 o2 o4 hW hWI
  -- the points of `L t i ∪ L t j` outside `W'` are not mapped into `C 0 i`
  have hLU : L t i ∪ L t j ⊆ U t := union_subset (H.sub' t i) (H.sub' t j)
  have k1 : IsCompact ((L t i ∪ L t j) \ W') := ((H.cpt t i).union (H.cpt t j)).diff w3
  have k2 : IsCompact (ft fs 0 t '' ((L t i ∪ L t j) \ W')) := k1.image_of_continuousOn (hF.mono
      (sdiff_subset.trans hLU))
  have k3 : Disjoint (ft fs 0 t '' ((L t i ∪ L t j) \ W')) (C 0 i) := by
    rw [disjoint_left]
    rintro _ ⟨z, ⟨hz | hz, hz'⟩, rfl⟩ hzC
    · exact hz' (w4 (by rw [isl_eq' T H ht]; exact ⟨hz, hzC⟩))
    · have h1 : ∀ (s : ℕ) (j : ZMod p), MapsTo (ft fs 0 s) (L s j) (L 0 (j + s)) := fun s => by
        induction s with
        | zero => intro j z hz; simpa using hz
        | succ s ih =>
          intro j z hz
          have h1 := ih (j + 1) (H.cyc s j ▸ mem_image_of_mem _ hz)
          rw [ft_succ, zero_add]; convert h1 using 2; push_cast; ring
      have h2 := h1 t j hz
      rw [ht, add_zero] at h2
      exact disjoint_left.1 (H.off 0 i j hij) hzC h2
  obtain ⟨G, G', g1, g2, g3, g4, g5⟩ := SeparatedNhds.of_isCompact_isCompact k2 ((T.holes
      0).compact i) k3
  obtain ⟨ε, e1, e2⟩ := A.low (O' ∩ G') (w1.inter g2) (subset_inter w2 g4)
  obtain ⟨z, hz, hz', hzV⟩ := hn (W' ∪ (U t ∩ ft fs 0 t ⁻¹' G)) (w3.union
      (hF.isOpen_inter_preimage (T.opn t) g1)) (fun x hx => by
    by_cases h : x ∈ W'
    exacts [.inl h, .inr ⟨hLU hx, g3 ⟨x, ⟨hx, h⟩, rfl⟩⟩]) ε e1
  have hzW : Q z ∈ W' := hzV.resolve_right fun h1 => disjoint_left.1 g5 (hQP z hz ▸ h1.2 : P z ∈
      G) (e2 z hz hz').2
  have hSs : S (min h ε) ⊆ S h := S_mono (min_le_left _ _)
  have hSc : IsPreconnected (S (min h ε)) := (convex_S _).isPreconnected
  have key := w5 (Q '' S (min h ε)) (by rintro _ ⟨x, hx, rfl⟩; exact hQm (hSs hx))
      (hSc.image _ (hQ.mono hSs))
    (by rintro _ ⟨x, hx, rfl⟩; rw [hQP x (hSs hx)]; exact (e2 x (hSs hx) (hx.2.trans_le
        (min_le_right _ _))).1) ⟨Q z, ⟨z, ⟨hz.1, lt_min hz.2 hz'⟩, rfl⟩, hzW⟩
  exact ⟨ε, e1, fun x hx hx' => key ⟨x, ⟨hx.1, lt_min hx.2 hx'⟩, rfl⟩⟩

theorem isl_onto (hlow : ∀ O, IsOpen O → Isl U C fs t i ⊆ O → ∃ ε > 0, ∀ z ∈ S h,
    z.im < ε → Q z ∈ O) {ε : ℝ} (hε : 0 < ε) :
    ∃ O, IsOpen O ∧ Isl U C fs t i ⊆ O ∧ ∀ x ∈ O, x ∉ Isl U C fs t i → ∃ z ∈ S h, z.im < ε ∧ Q z =
        x := by
  have hF := ft_cont T t
  obtain ⟨O, o1, o2, o3, o4⟩ := isl_iso T H ht i
  obtain ⟨O', w1, w2, w5⟩ := trap (T.opn t) hF (isl_cpt T H t i) (isl_sub T H t i) o1 o2 o4 o1 o2
  obtain ⟨ε₁, e1, e2⟩ := A.inj
  obtain ⟨ε₂, e3, e4⟩ := A.low O' w1 w2
  set η := min h (min ε (min ε₁ ε₂)) with hη
  have hη0 : 0 < η := lt_min A.h_pos (lt_min hε (lt_min e1 e3))
  have hs : ∀ z ∈ S η, z ∈ S h ∧ z.im < ε ∧ z.im < ε₁ ∧ z.im < ε₂ := fun z hz => by
    have h1 := lt_min_iff.1 hz.2; have h2 := lt_min_iff.1 h1.2; have h3 := lt_min_iff.1 h2.2
    exact ⟨⟨hz.1, h1.1⟩, h2.1, h3.1, h3.2⟩
  have hPo : ∀ G ⊆ S h, IsOpen G → IsOpen (P '' G) := fun G hG ho => isOpen_iff_mem_nhds.2 (by
    rintro _ ⟨z, hz, rfl⟩
    rw [← (A.strict (hG hz)).map_nhds_eq (A.deriv_ne z (hG hz))]; exact image_mem_map (ho.mem_nhds
        hz))
  have hCi : C 0 i ⊆ ⋃ j, C 0 j := subset_iUnion _ i
  -- the neighborhood of `C 0 i`
  have hN : IsOpen (C 0 i ∪ P '' S η) := isOpen_iff_mem_nhds.2 (by
    rintro x (hx | hx)
    · obtain ⟨G, g1, g2, g3⟩ := A.onto η hη0
      filter_upwards [g1.mem_nhds (g2 hx)] with u hu
      by_cases h' : u ∈ C 0 i
      · exact .inl h'
      · obtain ⟨z, hz, hz', rfl⟩ := g3 u hu h'
        exact .inr ⟨z, ⟨hz.1, hz'⟩, rfl⟩
    · exact mem_of_superset ((hPo _ (fun z hz => (hs z hz).1) (isOpen_S η)).mem_nhds hx)
        subset_union_right)
  have hNO : C 0 i ∪ P '' S η ⊆ O' := union_subset w2 (by
    rintro _ ⟨z, hz, rfl⟩; exact e4 z (hs z hz).1 (hs z hz).2.2.2)
  obtain ⟨x₀, hx₀⟩ := (isl_conn T H t i).nonempty
  set Ω := connectedComponentIn (U t ∩ ft fs 0 t ⁻¹' (C 0 i ∪ P '' S η)) x₀
  have hIF : Isl U C fs t i ⊆ U t ∩ ft fs 0 t ⁻¹' (C 0 i ∪ P '' S η) := fun x hx => ⟨isl_sub T H t
      i hx, .inl (by rw [isl_eq' T H ht] at hx; exact hx.2)⟩
  have hIΩ : Isl U C fs t i ⊆ Ω := (isl_conn T H t i).isPreconnected.subset_connectedComponentIn
      hx₀ hIF
  have hΩs : Ω ⊆ U t ∩ ft fs 0 t ⁻¹' (C 0 i ∪ P '' S η) := connectedComponentIn_subset _ _
  have hΩo : IsOpen Ω := (hF.isOpen_inter_preimage (T.opn t) hN).connectedComponentIn
  have hΩO : Ω ⊆ O := w5 Ω (hΩs.trans inter_subset_left) isPreconnected_connectedComponentIn (fun
      x hx => hNO (hΩs hx).2) ⟨x₀, hIΩ hx₀, hx₀⟩
  obtain ⟨φ, Θ, X⟩ := extRiemann (Unif.riemannMapping Uz.planeUnif schoenflies) _ (isl_cpt T H t
      i) (isl_conn T H t i) (isl_full T H t i) (isl_nt T H t i)
  have hc := conn_sdiff X (isl_cpt T H t i).isClosed hΩo isPreconnected_connectedComponentIn hIΩ
  have hQC : ∀ z ∈ S h, Q z ∉ Isl U C fs t i := fun z hz hz' => by
    rw [isl_eq' T H ht] at hz'
    have h1 : ft fs 0 t (Q z) ∈ C 0 i := hz'.2
    rw [hQP z hz] at h1; exact (A.maps hz).2 (hCi h1)
  have h0t : ∀ {x}, x ∈ U t → x ∈ U (0 + t) := fun hx => by rwa [zero_add]
  have hinj : ∀ x ∈ U t, ft fs 0 t x ∉ ⋃ j, C 0 j → ∃ V, IsOpen V ∧ x ∈ V ∧ InjOn (ft fs 0 t) V :=
      fun x hx hxC => by
    obtain ⟨V, v1, v2, -, v3⟩ := inj_near (T.opn _) (T.ft_holo 0 t) (h0t hx) (T.f_deriv 0 t (h0t
        hx) hxC)
    exact ⟨V, v1, v2, v3⟩
  have hQo : IsOpen (Q '' S η) := isOpen_iff_mem_nhds.2 (by
    rintro _ ⟨z, hz, rfl⟩
    have hz1 := (hs z hz).1
    obtain ⟨V, v1, v2, v3⟩ := hinj _ (hQm hz1) (by rw [hQP z hz1]; exact (A.maps hz1).2)
    have h1 : IsOpen (S η ∩ Q ⁻¹' V) := (hQ.mono fun z (hz : z ∈ S η) => (hs z
        hz).1).isOpen_inter_preimage (isOpen_S η) v1
    have h2 := hPo _ (fun z (hz : z ∈ S η ∩ Q ⁻¹' V) => (hs z hz.1).1) h1
    have h3 := (hF.isOpen_inter_preimage (T.opn t) h2).inter v1
    refine mem_of_superset (h3.mem_nhds ⟨⟨hQm hz1, z, ⟨hz, v2⟩, (hQP z hz1).symm⟩, v2⟩) ?_
    rintro y ⟨⟨-, u, ⟨hu, hu'⟩, hu2⟩, hy⟩
    exact ⟨u, hu, v3 hu' hy (by rw [hQP u (hs u hu).1]; exact hu2)⟩)
  have key : Ω \ Isl U C fs t i ⊆ Q '' S η := by
    refine hc.subset_of_closure_inter_subset hQo ?_ ?_
    · obtain ⟨δ, d1, d2⟩ := hlow Ω hΩo hIΩ
      have hm : 0 < min η δ := lt_min hη0 d1
      have hz : ((min η δ / 2 : ℝ) : ℂ) * I ∈ S (min η δ) := by constructor <;> simp only
          [im_ofReal_mul, I_im, mul_one] <;> linarith
      have hz1 : ((min η δ / 2 : ℝ) : ℂ) * I ∈ S η := S_mono (min_le_left _ _) hz
      exact ⟨_, ⟨d2 _ (hs _ hz1).1 (hz.2.trans_le (min_le_right _ _)), hQC _ (hs _ hz1).1⟩, _,
          hz1, rfl⟩
    · rintro x ⟨hxc, hxΩ, hxI⟩
      have hxU := (hΩs hxΩ).1
      obtain ⟨z, hz, hzx⟩ : ft fs 0 t x ∈ P '' S η := (hΩs hxΩ).2.resolve_left fun h' => hxI (o4
          ⟨hΩO hxΩ, h'⟩)
      have hz1 := (hs z hz).1
      obtain ⟨r, r1, r2⟩ := Metric.isOpen_iff.1 (isOpen_S η) z hz
      obtain ⟨G, g1, g2, g3, g4⟩ := T.f_lift 0 t (convex_ball z r) (A.diff.continuousOn.mono fun y
          hy => (hs y (r2 hy)).1) (fun y hy => A.maps (hs y (r2 hy)).1) (mem_ball_self r1)
          (h0t hxU) hzx.symm
      obtain ⟨V, v1, v2, v3⟩ := hinj x hxU (by rw [← hzx]; exact (A.maps hz1).2)
      have h1 : IsOpen (ball z r ∩ G ⁻¹' V) := g1.isOpen_inter_preimage isOpen_ball v1
      have h2 := hPo _ (fun y (hy : y ∈ ball z r ∩ G ⁻¹' V) => (hs y (r2 hy.1)).1) h1
      have h3 := (hF.isOpen_inter_preimage (T.opn t) h2).inter v1
      obtain ⟨y, ⟨⟨hyU, z', ⟨hz', hz'V⟩, hz'y⟩, hyV⟩, u, hu, rfl⟩ := mem_closure_iff.1 hxc _ h3
          ⟨⟨hxU, z, ⟨mem_ball_self r1, by rw [mem_preimage, g4]; exact v2⟩, hzx⟩, v2⟩
      have h4 : G z' = Q u := v3 hz'V hyV (by rw [g3 z' hz']; exact hz'y)
      have hu1 := hs u hu
      have hz2 := hs z' (r2 hz')
      obtain ⟨n, hn⟩ := e2 z' hz2.1 u hu1.1 hz2.2.2.1 hu1.2.2.1 (by rw [← hQP u hu1.1]; exact hz'y)
      have h5 := T.f_uniq 0 t (convex_ball z r).isPreconnected g1 (g' := fun y => Q (y + n))
          (hQ.comp (by fun_prop) fun y hy => add_mem (hs y (r2 hy)).1 n) g2 (fun y hy => by
          rw [g3 y hy]; exact (A.maps (hs y (r2 hy)).1).2)
        (fun y hy => by
          rw [g3 y hy, hQP _ (add_mem (hs y (r2 hy)).1 n), per_int (f := P) (c := 0)
              (fun z hz => by rw [A.period z hz, add_zero]) (hs y (r2 hy)).1]; ring)
              hz' (by rw [h4, hn]) z (mem_ball_self r1)
      rw [g4] at h5
      exact ⟨z + n, add_mem hz n, h5.symm⟩
  exact ⟨Ω, hΩo, hIΩ, fun x hx hx' => by obtain ⟨z, hz, rfl⟩ := key ⟨hx, hx'⟩; exact ⟨z,
      (hs z hz).1, (hs z hz).2.1, rfl⟩⟩

/-- **The conversion.** -/
theorem isl_conv
    (hlow : ∀ O, IsOpen O → Isl U C fs t i ⊆ O → ∃ ε > 0, ∀ z ∈ S h, z.im < ε → Q z ∈ O)
    {g w : ℝ → ℂ} {r r' : ℝ} {l : Filter ℝ} [l.NeBot] (hl : Ioo r r' ∈ l)
    (hg : ContinuousOn g (Ioo r r')) (hgU : ∀ y ∈ Ioo r r', g y ∈ U t)
    (hgl : Tendsto g l (𝓝ˢ (Isl U C fs t i))) (hw : ContinuousOn w (Ioo r r'))
    (hwS : ∀ y ∈ Ioo r r', w y ∈ S h) (hwl : Tendsto (fun y => (w y).im) l (𝓝 0))
    (he : ∀ y ∈ Ioo r r', ft fs 0 t (g y) = P (w y)) :
    ∃ n : ℤ, ∀ y ∈ Ioo r r', g y = Q (w y + n) :=
  by
  obtain ⟨ε, e1, e2⟩ := A.inj
  obtain ⟨O, o1, o2, o3⟩ := isl_onto T H ht A hQ hQm hQP hlow e1
  obtain ⟨y, ⟨hy1, hy2⟩, hy⟩ :=
    (((hgl.eventually (o1.mem_nhdsSet.2 o2)).and (hwl.eventually_lt_const e1)).and
        hl).exists
  have hC : ∀ y ∈ Ioo r r', ft fs 0 t (g y) ∉ ⋃ j, C 0 j := fun y hy => by
    rw [he y hy]
    exact (A.maps (hwS y hy)).2
  obtain ⟨z, hz, hz', hzg⟩ :=
    o3 _ hy1 fun h1 => hC y hy (mem_iUnion.2 ⟨i, by rw [isl_eq' T H ht] at h1; exact h1.2⟩)
  obtain ⟨n, hn⟩ := e2 (w y) (hwS y hy) z hz hy2 hz' (by rw [← he y hy, ← hzg, hQP z hz])
  refine
    ⟨n,
      T.f_uniq 0 t isPreconnected_Ioo hg (g' := fun y => Q (w y + n))
        (hQ.comp (hw.add continuousOn_const) fun y hy => add_mem (hwS y hy) n)
        (fun y hy => by rw [zero_add]; exact hgU y hy) hC (fun y hy => ?_) hy
        (by rw [← hn, hzg])⟩
  rw [he y hy, hQP _ (add_mem (hwS y hy) n),
    per_int (f := P) (c := 0) (fun z hz => by rw [A.period z hz, add_zero]) (hwS y hy)];
  ring
end

/-! ## The fields of `Lifted` and `Good` -/

section
variable {p : ℕ} [NeZero p] {U : ℕ → Set ℂ} {C L : ℕ → ZMod p → Set ℂ} {fs is : ℕ → ℂ → ℂ}
  (T : Tower p U C fs is) (H : Little U C L fs is) {t : ℕ} (ht : (t : ZMod p) = 0)
  {P : ZMod p → ℂ → ℂ} {h : ZMod p → ℝ} (A : ∀ i, AC (C 0 i) (U 0 \ ⋃ j, C 0 j) (P i) (h i))
  {b : Arc P h} {Pt : ℂ → ℂ}
include T H ht A

/-- `Lifted` from the lift and `near` -/
theorem lifted_mk (hb : b.e ≠ b.f) (hd : DifferentiableOn ℂ Pt (S (h b.e)))
    (hm : MapsTo Pt (S (h b.e)) (U t)) (he : ∀ z ∈ S (h b.e), ft fs 0 t (Pt z) = P b.e z)
    (hn : Near b Pt (L t b.e ∪ L t b.f)) : Lifted U C L fs t b Pt
    where
  hol := hd
  maps z
    hz :=
    ⟨hm hz, fun h1 => by rw [mem_preimage, he z hz] at h1; exact ((A b.e).maps hz).2 h1⟩
  comp := he
  low :=
    isl_low T H ht (A b.e) hd.continuousOn hm he hb fun V hV hLV ε hε =>
      by
      obtain ⟨g, ⟨g1, g2, g3, g4⟩, g5⟩ := hn V hV hLV
      obtain ⟨y, hy, hy'⟩ :=
        ((g3.eventually_lt_const hε).and (Ioo_mem_nhdsGT one_pos)).exists
      exact ⟨g y, g2 y hy', hy, g5 y hy'⟩
  far O hO
    hIO :=
    by
    have :=
      isl_low T H ht (A b.f) (Q := fun z => Pt (b.T' z))
        (hd.continuousOn.comp b.L.d'.continuousOn b.L.m') (fun z hz => hm (b.L.m' hz))
        (fun z hz => by rw [he _ (b.L.m' hz), ← b.L.c _ (b.L.m' hz), b.L.r z hz]) hb.symm
        (fun V hV hLV ε hε =>
          by
          obtain ⟨g, ⟨g1, g2, g3, g4⟩, g5⟩ := hn V hV (by rwa [union_comm])
          obtain ⟨y, hy, hy'⟩ :=
            ((g4.eventually_lt_const hε).and (Ioo_mem_nhdsLT one_pos)).exists
          refine ⟨b.T (g y), b.L.m (g2 y hy'), hy, ?_⟩
          simp only [b.L.l _ (g2 y hy')]
          exact g5 y hy')
        O hO hIO
    obtain ⟨ε, e1, e2⟩ := this
    exact
      ⟨ε, e1, fun z hz hz' => by
        have he := e2 _ (b.L.m hz) hz'
        simpa only [b.L.l z hz] using he⟩
  near := hn

end

end MLC.Fl
