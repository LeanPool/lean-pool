/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.ParaJE
public import LeanPool.MandelbrotLocalConnectivity.WdA

/-!
# The inclusion of a filled cover is injective on the fundamental group

`notes-review/DL-depth.md`, Lemma 1, in the form that Lemma 2 needs. `V ⊇ 𝔅 ⊇ Bn`, `D → V` the
annular cover of `V ∖ 𝔅` at `B`, with `B` filled in (`Fl.Filled`). `P₁`, `P₂` are the annular
covers of
`D ∖ Bn'` and of `V ∖ Bn` at an island `Ci ⊆ Bn ∩ B`, and `T` is the lift of `ρ : D → V`, `P₂ ∘ T
= ρ ∘ P₁`. The hand proof uses normal forms in free products. Here instead:

* `comp_hull`: **a component of `P₂⁻¹(O)` has no holes**, `O` a neighbourhood of `B` that meets
  `Bn`: a hole would be compact, and its image a compact set, open and closed in `O ∖ Bn` or in `V
  ∖ (O ∪ Bn)`.
* `Filled.pre_conn`: the points of the strip over the neighbourhood `F.dn t` of `K'` form a
  connected set (what is left out are half-strips).
* `lift_inj`: so `T` is injective over `F.dn t`: the inverse is a lift, on a simply connected
  domain.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.Wd
open MLC.Funnel hiding ex ex_inj ex_surj
open MLC.CoverFacts

/-! ## 1. Generalities -/

lemma open_img {f : ℂ → ℂ} {U V : Set ℂ} (hU : IsOpen U) (hd : DifferentiableOn ℂ f U)
    (hn : ∀ z ∈ U, deriv f z ≠ 0) (hV : IsOpen V) (hVU : V ⊆ U) : IsOpen (f '' V) :=
  isOpen_iff_mem_nhds.2
    (by
      rintro _ ⟨z, hz, rfl⟩
      have h1 := hd.analyticAt (hU.mem_nhds (hVU hz))
      rw [← h1.hasStrictDerivAt.map_nhds_eq (hn z (hVU hz))];
      exact image_mem_map (hV.mem_nhds hz))

/-- a compact subset of the strip lies in a smaller strip -/
lemma cpt_strip {h : ℝ} {κ : Set ℂ} (hκ : IsCompact κ) (hs : κ ⊆ S h) (hn : κ.Nonempty) :
    ∃ a b, 0 < a ∧ b < h ∧ ∀ z ∈ κ, a ≤ z.im ∧ z.im ≤ b :=
  by
  obtain ⟨u, hu, h1⟩ := hκ.exists_isMinOn hn continuous_im.continuousOn
  obtain ⟨v, hv, h2⟩ := hκ.exists_isMaxOn hn continuous_im.continuousOn
  exact ⟨u.im, v.im, (hs hu).1, (hs hv).2, fun z hz => ⟨h1 hz, h2 hz⟩⟩

/-- the strip has the hull property -/
lemma strip_hull {h : ℝ} {κ : Set ℂ} (hκ : IsCompact κ) (hs : κ ⊆ S h) {x : ℂ}
    (hb : Bornology.IsBounded (connectedComponentIn κᶜ x)) :
    closure (connectedComponentIn κᶜ x) ⊆ S h :=
  by
  rcases κ.eq_empty_or_nonempty with rfl | hn
  · rw [compl_empty, isPreconnected_univ.connectedComponentIn (mem_univ x)] at hb
    exact absurd hb (NormedSpace.unbounded_univ ℝ ℂ)
  obtain ⟨a, b, a0, bh, hab⟩ := cpt_strip hκ hs hn
  have key :
    ∀ A : Set ℂ,
      IsPreconnected A →
        Disjoint A κ → ¬Bornology.IsBounded A → Disjoint (connectedComponentIn κᶜ x) A :=
    fun A hA hd hu =>
    by
    refine disjoint_left.2 fun y hy hyA => hu (hb.subset ?_)
    rw [connectedComponentIn_eq hy]
    exact hA.subset_connectedComponentIn hyA (disjoint_left.1 hd)
  have unb :
    ∀ A : Set ℂ, (∃ y : ℝ, ∀ x : ℝ, (x + y * I : ℂ) ∈ A) → ¬Bornology.IsBounded A :=
    fun A ⟨y, hy⟩ hA => by
    obtain ⟨R, hR⟩ := hA.exists_norm_le
    have h1 := (abs_re_le_norm _).trans (hR _ (hy (|R| + 1)))
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero] at h1
    have := le_abs_self (|R| + 1); have := le_abs_self R; linarith
  have h1 :=
    key {z | z.im < a} ((convex_halfSpace_im_lt a).isPreconnected)
      (disjoint_left.2 fun z hz hz' => absurd (hab z hz').1 (not_le.2 hz))
      (unb _ ⟨a - 1, fun x => by simp⟩)
  have h2 :=
    key {z | b < z.im} ((convex_halfSpace_im_gt b).isPreconnected)
      (disjoint_left.2 fun z hz hz' => absurd (hab z hz').2 (not_le.2 hz))
      (unb _ ⟨b + 1, fun x => by simp⟩)
  have h3 : closure (connectedComponentIn κᶜ x) ⊆ {z | a ≤ z.im} ∩ {z | z.im ≤ b} :=
    closure_minimal
      (fun z hz =>
        ⟨(not_lt.1 fun h => disjoint_left.1 h1 hz h : a ≤ z.im),
          (not_lt.1 fun h => disjoint_left.1 h2 hz h : z.im ≤ b)⟩)
      ((isClosed_le continuous_const continuous_im).inter
        (isClosed_le continuous_im continuous_const))
  exact fun z hz => ⟨a0.trans_le (h3 hz).1, (h3 hz).2.trans_lt bh⟩

/-- each point has a translate with real part in `[0, 1]` -/
lemma exists_red (z : ℂ) : ∃ n : ℤ, (z + n).re ∈ Icc (0 : ℝ) 1 :=
  ⟨-⌊z.re⌋, by simp [← sub_eq_add_neg], by
    simpa [← sub_eq_add_neg] using (Int.fract_lt_one z.re).le⟩

/-- lifts through an annular cover from a simply connected domain -/
lemma lift_sc {K X Y : Set ℂ} {P g : ℂ → ℂ} {h : ℝ} (A : AC K X P h) (hY : IsOpen Y)
    (hc : IsPreconnected Y) (hu : Y ≠ univ) (hH : Unif.Hull Y) (hg : ContinuousOn g Y)
    (hm : MapsTo g Y X) {y₀ a : ℂ} (hy : y₀ ∈ Y) (ha : a ∈ S h) (he : P a = g y₀) :
    ∃ G : ℂ → ℂ,
      ContinuousOn G Y ∧ MapsTo G Y (S h) ∧ (∀ y ∈ Y, P (G y) = g y) ∧ G y₀ = a :=
  by
  obtain ⟨ψ, χ, h1, h2, h3, h4, h5, h6, h7⟩ := ParaJ.riemann Y hY hc hu hH y₀ hy
  obtain ⟨G, g1, g2, g3, g4⟩ :=
    A.lift _ (convex_ball (0 : ℂ) 1) (fun z => g (ψ z)) (hg.comp h1.continuousOn h2)
      (fun z hz => hm (h2 hz)) 0 (mem_ball_self one_pos) a ha (by rw [h7, he])
  refine
    ⟨fun y => G (χ y), g1.comp h3.continuousOn h4, fun y hy => g2 (h4 hy), fun y hy => by
      rw [g3 _ (h4 hy), h6 y hy], ?_⟩
  have : χ y₀ = 0 := by rw [← h7, h5 0 (mem_ball_self one_pos)]
  simp only [this, g4]

/-! ## 2. The components over a neighbourhood have no holes -/

/-- `O ⊆ κ ⊆ O'` are neighbourhoods of a bush in `V`, `κ` compact, `O' ∖ O` connected -/
theorem comp_hull {V 𝒦 K O O' κ : Set ℂ} {h : ℝ} {P : ℂ → ℂ}
    (A : Height.AnnularCover V 𝒦 K h P) (hO : IsOpen O) (hOc : IsPreconnected O)
    (hO𝒦 : (O ∩ 𝒦).Nonempty) (hκ : IsCompact κ) (hOκ : O ⊆ κ) (hκO : κ ⊆ O')
    (hr : IsPreconnected (O' \ O)) (w : ℂ) :
    Unif.Hull (connectedComponentIn (S h ∩ P ⁻¹' O) w) :=
  by
  have Y := ac_img A
  obtain ⟨hm, -⟩ := A.cover
  have hPc : ContinuousOn P (S h) := A.holo.continuousOn
  have hop : ∀ G ⊆ S h, IsOpen G → IsOpen (P '' G) := fun G hG ho =>
    open_img (isOpen_S h) A.holo Y.deriv_ne ho hG
  have hWo : IsOpen (S h ∩ P ⁻¹' O) := hPc.isOpen_inter_preimage (isOpen_S h) hO
  set W := S h ∩ P ⁻¹' O with hW
  set C := connectedComponentIn W w with hC
  have hCo : IsOpen C := hWo.connectedComponentIn
  have hCW : C ⊆ W := connectedComponentIn_subset _ _
  intro κ₀ h0 hc x hx hb
  by_contra hxC
  set Δ := connectedComponentIn κ₀ᶜ x with hΔ
  have hxΔ : x ∈ Δ := mem_connectedComponentIn hx
  have hΔo : IsOpen Δ := hc.isClosed.isOpen_compl.connectedComponentIn
  have hΔS : closure Δ ⊆ S h := strip_hull hc (h0.trans (hCW.trans inter_subset_left)) hb
  have hΔc : IsCompact (closure Δ) := hb.isCompact_closure
  have hfr : closure Δ ⊆ Δ ∪ κ₀ := fun y hy =>
    by
    by_cases h1 : y ∈ Δ
    · exact .inl h1
    · exact
        .inr
          (MLC.frontier_comp_subset hc.isClosed x
            (by rw [frontier, hΔo.interior_eq]; exact ⟨hy, h1⟩))
  by_cases hcase : ∃ y ∈ Δ, y ∉ C ∧ P y ∈ O
  · -- another component in the hole
    obtain ⟨y, hyΔ, hyC, hyO⟩ := hcase
    have hyW : y ∈ W := ⟨hΔS (subset_closure hyΔ), hyO⟩
    set C' := connectedComponentIn W y with hC'
    have hC'o : IsOpen C' := hWo.connectedComponentIn
    have hC'W : C' ⊆ W := connectedComponentIn_subset _ _
    have hdis : Disjoint C' C :=
      disjoint_left.2 fun z hz hz' => hyC (by
        rw [hC, connectedComponentIn_eq hz', ← connectedComponentIn_eq hz]
        exact mem_connectedComponentIn hyW)
    have hC'Δ : C' ⊆ Δ := by
      rw [hΔ, connectedComponentIn_eq hyΔ]
      exact
        isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn hyW) fun z hz hz' => disjoint_left.1 hdis hz (h0 hz')
    have hcl : closure C' ⊆ closure Δ := closure_mono hC'Δ
    have hcc : IsCompact (closure C') := hΔc.of_isClosed_subset isClosed_closure hcl
    have himc : IsCompact (P '' closure C') :=
      hcc.image_of_continuousOn (hPc.mono (hcl.trans hΔS))
    have hstay : ∀ z ∈ closure C', P z ∈ O → z ∈ C' := fun z hz hzO =>
      by
      have hzW : z ∈ W := ⟨hΔS (hcl hz), hzO⟩
      obtain ⟨v, hv1, hv2⟩ :=
        mem_closure_iff.1 hz _ hWo.connectedComponentIn (mem_connectedComponentIn hzW)
      rw [hC', connectedComponentIn_eq hv2, ← connectedComponentIn_eq hv1];
      exact mem_connectedComponentIn hzW
    have h1 : O ⊆ P '' C' :=
      by
      refine
        hOc.subset_left_of_subset_union (hop C' (hC'W.trans inter_subset_left) hC'o)
          himc.isClosed.isOpen_compl
          (disjoint_compl_right.mono_left (image_mono subset_closure)) (fun v hv => ?_)
          ⟨P y, hyO, y, mem_connectedComponentIn hyW, rfl⟩
      by_cases h2 : v ∈ P '' closure C'
      · obtain ⟨z, hz, rfl⟩ := h2; exact .inl ⟨z, hstay z hz hv, rfl⟩
      · exact .inr h2
    obtain ⟨v, hv, hv'⟩ := hO𝒦
    obtain ⟨z, hz, rfl⟩ := h1 hv
    exact (hm (hC'W hz).1).2 hv'
  · -- a compact piece of the complement of `O`
    push Not at hcase
    set F := P '' (closure Δ \ W) with hF
    have e1 : closure Δ \ W ⊆ Δ := fun y hy =>
      (hfr hy.1).resolve_right fun h1 => hy.2 (hCW (h0 h1))
    have hFc : IsCompact F :=
      (hΔc.diff hWo).image_of_continuousOn (hPc.mono (sdiff_subset.trans hΔS))
    have hFO : Disjoint F O :=
      disjoint_left.2 (by rintro _ ⟨y, hy, rfl⟩ h1; exact hy.2 ⟨hΔS hy.1, h1⟩)
    have hFn : F.Nonempty :=
      ⟨P x, x, ⟨subset_closure hxΔ, fun h1 => hcase x hxΔ hxC h1.2⟩, rfl⟩
    have hUo : IsOpen (O ∪ F) :=
      by
      have : O ∪ F = O ∪ P '' Δ :=
        by
        refine
          Subset.antisymm (union_subset_union_right _ (image_mono e1))
            (union_subset subset_union_left ?_)
        rintro _ ⟨y, hy, rfl⟩
        by_cases h1 : P y ∈ O
        · exact .inl h1
        · exact .inr ⟨y, ⟨subset_closure hy, fun h2 => h1 h2.2⟩, rfl⟩
      rw [this]; exact hO.union (hop Δ (subset_closure.trans hΔS) hΔo)
    have noclopen : ∀ Z : Set ℂ, IsOpen Z → IsCompact Z → Z.Nonempty → False :=
      fun Z h1 h2 h3 =>
      NormedSpace.unbounded_univ ℝ ℂ
        ((IsClopen.eq_univ ⟨h2.isClosed, h1⟩ h3) ▸ h2.isBounded)
    by_cases h1 : ((O' \ O) ∩ F).Nonempty
    · have h2 : O' \ O ⊆ F := by
        by_contra hnot
        obtain ⟨a, ha, haF⟩ := not_subset.1 hnot
        obtain ⟨b, hb, hb'⟩ := h1
        obtain ⟨v, hv, hv1, hv2⟩ :=
          hr _ _ hUo hFc.isClosed.isOpen_compl
            (fun v hv => by
              by_cases h : v ∈ F
              · exact .inl (.inr h)
              · exact .inr h)
            ⟨b, hb, .inr hb'⟩ ⟨a, ha, haF⟩
        exact hv1.elim hv.2 hv2
      have e2 : O ∪ F = F ∪ κ :=
        Subset.antisymm (union_subset (hOκ.trans subset_union_right) subset_union_left)
          (union_subset subset_union_right fun v hv =>
            by
            by_cases h : v ∈ O
            · exact .inl h
            · exact .inr (h2 ⟨hκO hv, h⟩))
      exact noclopen _ hUo (e2 ▸ hFc.union hκ) (hFn.mono subset_union_right)
    · have e2 : F = (O ∪ F) ∩ κᶜ := by
        ext v; constructor
        · exact fun hv => ⟨.inr hv, fun h2 => h1 ⟨v, ⟨hκO h2, disjoint_left.1 hFO hv⟩, hv⟩⟩
        · rintro ⟨h2 | h2, h3⟩
          · exact absurd (hOκ h2) h3
          · exact h2
      exact noclopen F (e2 ▸ hUo.inter hκ.isClosed.isOpen_compl) hFc hFn

/-! ## 3. The neighbourhoods `K' ∪ E(S t)` of the filled-in set -/

variable {V 𝔅 B : Set ℂ} {h : ℝ} {P : ℂ → ℂ} {D K' : Set ℂ} {ρ E : ℂ → ℂ}

/-- `K'` with the lower part of the annulus -/
def dn (K' : Set ℂ) (E : ℂ → ℂ) (t : ℝ) : Set ℂ := K' ∪ E '' S t

section
variable (F : Fl.Filled V 𝔅 B h P D K' ρ E)
include F

lemma dn_sub {t : ℝ} (ht : t ≤ h) : dn K' E t ⊆ D :=
  union_subset F.sub (by rintro _ ⟨z, hz, rfl⟩; exact (F.e_maps (S_mono ht hz)).1)

lemma e_open {G : Set ℂ} (hG : IsOpen G) (hGS : G ⊆ S h) : IsOpen (E '' G) :=
  open_img (isOpen_S h) F.e_holo (fun _ hz => F.e_deriv hz) hG hGS

lemma dn_open {t : ℝ} (h0 : 0 < t) (ht : t ≤ h) : IsOpen (dn K' E t) :=
  by
  obtain ⟨O, o1, o2, o3⟩ := F.e_near h0
  have e : dn K' E t = O ∪ E '' S t :=
    by
    refine
      Subset.antisymm (union_subset_union_left _ o2)
        (union_subset (fun u hu => ?_) subset_union_right)
    by_cases h1 : u ∈ K'
    · exact .inl h1
    · obtain ⟨z, hz, hz', e⟩ := o3 u hu h1; exact .inr ⟨z, ⟨hz.1, hz'⟩, e⟩
  rw [e]; exact o1.union (e_open F (isOpen_S t) (S_mono ht))

/-- the height of a point of the annulus -/
lemma e_height {t : ℝ} {z : ℂ} (hz : z ∈ S h) (ht : t ≤ h) (h1 : E z ∈ dn K' E t) : z ∈ S t := by
  rcases h1 with h1 | ⟨w, hw, e⟩
  · exact absurd h1 (F.e_maps hz).2
  · obtain ⟨n, rfl⟩ := F.e_inj w (S_mono ht hw) z hz e
    exact ⟨by simpa using hw.1, by simpa using hw.2⟩

/-- the closed neighbourhood is compact -/
lemma dn_cpt {t : ℝ} (ht : t < h) : IsCompact (K' ∪ E '' {z | 0 < z.im ∧ z.im ≤ t}) :=
  by
  have hsub : K' ∪ E '' {z | 0 < z.im ∧ z.im ≤ t} ⊆ D :=
    union_subset F.sub
      (by rintro _ ⟨z, hz, rfl⟩; exact (F.e_maps ⟨hz.1, hz.2.trans_lt ht⟩).1)
  refine
    Metric.isCompact_of_isClosed_isBounded (isClosed_of_closure_subset fun x hx => ?_)
      (F.bdd.subset hsub)
  by_cases hxK : x ∈ K'
  · exact .inl hxK
  obtain ⟨O, U, o1, u1, o2, u2, hd⟩ :=
    SeparatedNhds.of_isCompact_isClosed F.cpt (isClosed_singleton (x := x))
      (disjoint_singleton_right.2 hxK)
  obtain ⟨ε, hε, e1⟩ := F.e_low O o1 o2
  set Q : Set ℂ := Icc (0 : ℝ) 1 ×ℂ Icc ε t with hQ
  have hQS : ∀ z ∈ Q, 0 < z.im ∧ z.im ≤ t := fun z hz =>
    ⟨hε.trans_le (mem_reProdIm.1 hz).2.1, (mem_reProdIm.1 hz).2.2⟩
  have hQc : IsCompact (E '' Q) :=
    (isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn
      (F.e_holo.continuousOn.mono fun z hz => ⟨(hQS z hz).1, (hQS z hz).2.trans_lt ht⟩)
  by_cases hxQ : x ∈ E '' Q
  · exact .inr (image_mono (fun z hz => hQS z hz) hxQ)
  exfalso
  obtain ⟨y, ⟨hyU, hyQ⟩, hy⟩ :=
    mem_closure_iff.1 hx _ (u1.inter hQc.isClosed.isOpen_compl) ⟨u2 rfl, hxQ⟩
  rcases hy with hy | ⟨z, hz, rfl⟩
  · exact disjoint_left.1 hd (o2 hy) hyU
  have hzS : z ∈ S h := ⟨hz.1, hz.2.trans_lt ht⟩
  by_cases h1 : z.im < ε
  · exact disjoint_left.1 hd (e1 z hzS h1) hyU
  obtain ⟨n, hn⟩ := exists_red z
  exact
    hyQ
      ⟨z + n, mem_reProdIm.2 ⟨hn, by simpa using not_lt.1 h1, by simpa using hz.2⟩,
        F.e_int hzS n⟩

lemma dn_conn {t : ℝ} (h0 : 0 < t) (ht : t ≤ h) : IsPreconnected (dn K' E t) :=
  by
  have h1 : IsPreconnected (E '' S t) :=
    (convex_S t).isPreconnected.image _ (F.e_holo.continuousOn.mono (S_mono ht))
  obtain ⟨k, hk, hk'⟩ : (K' ∩ closure (E '' S t)).Nonempty :=
    by
    by_contra hne
    rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hne
    obtain ⟨O, o1, o2, o3⟩ := F.e_near h0
    have e : K' = O ∩ (closure (E '' S t))ᶜ :=
      by
      ext u; constructor
      · exact fun hu => ⟨o2 hu, disjoint_left.1 hne hu⟩
      · rintro ⟨hu, hu'⟩
        by_contra h2
        obtain ⟨z, hz, hz', e⟩ := o3 u hu h2
        exact hu' (subset_closure ⟨z, ⟨hz.1, hz'⟩, e⟩)
    have h2 : IsOpen K' := by rw [e]; exact o1.inter isClosed_closure.isOpen_compl
    exact
      NormedSpace.unbounded_univ ℝ ℂ
        ((IsClopen.eq_univ ⟨F.cpt.isClosed, h2⟩ F.conn.nonempty) ▸ F.cpt.isBounded)
  have h3 : IsPreconnected (insert k (E '' S t)) :=
    h1.subset_closure (subset_insert _ _) (insert_subset hk' subset_closure)
  have h4 := F.conn.isPreconnected.union k hk (mem_insert _ _) h3
  have e : dn K' E t = K' ∪ insert k (E '' S t) :=
    by
    rw [dn]; ext u; simp only [mem_union, mem_insert_iff]; constructor
    · rintro (h | h); exacts [.inl h, .inr (.inr h)]
    · rintro (h | rfl | h); exacts [.inl h, .inl hk, .inr h]
  rw [e]; exact h4

/-- a lift of the strip chart to the annular cover -/
structure ELift (P₁ E : ℂ → ℂ) (h h₁ : ℝ) (L : ℂ → ℂ) : Prop where
  cont : ContinuousOn L (S h)
  maps : MapsTo L (S h) (S h₁)
  eq : ∀ z ∈ S h, P₁ (L z) = E z

omit F in
lemma ELift.shift {P₁ E : ℂ → ℂ} {h h₁ : ℝ} {L : ℂ → ℂ} (H : ELift P₁ E h h₁ L)
    (hE : ∀ z ∈ S h, ∀ n : ℤ, E (z + n) = E z) (n : ℤ) :
    ELift P₁ E h h₁ fun z => L (z + n) :=
  by
  have hm : ∀ z ∈ S h, z + n ∈ S h := fun z hz => ⟨by simpa using hz.1, by simpa using hz.2⟩
  exact
    ⟨H.cont.comp (by fun_prop) hm, fun z hz => H.maps (hm z hz), fun z hz => by
      rw [H.eq _ (hm z hz), hE z hz]⟩

variable {C' Ci' : Set ℂ} {h₁ : ℝ} {P₁ : ℂ → ℂ} (A₁ : Height.AnnularCover D C' Ci' h₁ P₁)
  (hC' : C' ⊆ K')
include A₁ hC'

/-- each point off `K'` is on a lift of the strip chart -/
lemma exists_elift {z : ℂ} (hz : z ∈ S h₁) (hz' : P₁ z ∉ K') :
    ∃ L, ELift P₁ E h h₁ L ∧ ∃ w ∈ S h, L w = z ∧ E w = P₁ z :=
  by
  have Y := ac_img A₁
  obtain ⟨hm, -⟩ := A₁.cover
  obtain ⟨w, hw, e⟩ := F.e_onto' (hm hz).1 hz'
  have hE : MapsTo E (S h) (P₁ '' S h₁) := fun v hv =>
    subset_img A₁ ((convex_S h).isPreconnected.image _ F.e_holo.continuousOn)
      (by rintro _ ⟨v, hv, rfl⟩; exact ⟨(F.e_maps hv).1, fun h => (F.e_maps hv).2 (hC' h)⟩)
      ⟨P₁ z, ⟨w, hw, e⟩, z, hz, rfl⟩ ⟨v, hv, rfl⟩
  obtain ⟨L, l1, l2, l3, l4⟩ :=
    Y.lift _ (convex_S h) E F.e_holo.continuousOn hE w hw z hz e.symm
  exact ⟨L, ⟨l1, l2, l3⟩, w, hw, l4, e⟩

/-- **The part of the strip over `K' ∪ E(S t)` is connected.** -/
theorem pre_conn {t : ℝ} (h0 : 0 < t) (ht : t ≤ h) :
    IsPreconnected (S h₁ ∩ P₁ ⁻¹' dn K' E t) :=
  by
  have Y := ac_img A₁
  obtain ⟨hm, -⟩ := A₁.cover
  have hEn : ∀ z ∈ S h, ∀ n : ℤ, E (z + n) = E z := fun z hz n => F.e_int hz n
  set W := S h₁ ∩ P₁ ⁻¹' dn K' E t with hW
  have hWo : IsOpen W :=
    A₁.holo.continuousOn.isOpen_inter_preimage (isOpen_S h₁) (dn_open F h0 ht)
  have low : ∀ L, ELift P₁ E h h₁ L → ∀ z ∈ S h, L z ∈ W → z ∈ S t := fun L hL z hz h1 =>
    e_height F hz ht (by have := h1.2; rwa [mem_preimage, hL.eq z hz] at this)
  have inW : ∀ L, ELift P₁ E h h₁ L → L '' S t ⊆ W :=
    by
    rintro L hL _ ⟨z, hz, rfl⟩
    exact ⟨hL.maps (S_mono ht hz), .inr ⟨z, hz, (hL.eq z (S_mono ht hz)).symm⟩⟩
  have pc : ∀ L, ELift P₁ E h h₁ L → IsPreconnected (L '' S t) := fun L hL =>
    (convex_S t).isPreconnected.image _
      (hL.cont.mono (S_mono ht))
        -- two lifts with a common point have the same lower part
  have same :
    ∀ L L',
      ELift P₁ E h h₁ L →
        ELift P₁ E h h₁ L' → ∀ w ∈ S h, ∀ w' ∈ S h, L w = L' w' → L '' S t ⊆ L' '' S t :=
    fun L L' hL hL' w hw w' hw' e =>
    by
    obtain ⟨n, rfl⟩ := F.e_inj w hw w' hw' (by rw [← hL.eq w hw, e, hL'.eq w' hw'])
    have h2 := hL'.shift hEn n
    have h3 :=
      Y.uniq (convex_S h).isPreconnected hL.cont h2.cont hL.maps
        (fun z hz => by rw [hL.eq z hz, h2.eq z hz]) hw e
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z + n, ⟨by simpa using hz.1, by simpa using hz.2⟩, (h3 z (S_mono ht hz)).symm⟩
  have ne : ∀ L : ℂ → ℂ, (L '' S t).Nonempty := fun L => ⟨_, _, mid_mem h0, rfl⟩
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv huv hdis
  set up : Set ℂ → Set ℂ := fun A =>
    (W ∩ A) ∪ ⋃ L ∈ {L | ELift P₁ E h h₁ L ∧ L '' S t ⊆ A}, L '' S h with hup
  have upo : ∀ A, IsOpen A → IsOpen (up A) := fun A hA =>
    (hWo.inter hA).union
      (isOpen_biUnion fun L hL =>
        by
        have h2 := Y.lift_diff (isOpen_S h) F.e_holo hL.1.cont hL.1.maps hL.1.eq
        refine
          open_img (isOpen_S h) h2 (fun z hz h3 => F.e_deriv hz ?_) (isOpen_S h) Subset.rfl
        have h4 :=
          (Y.diff.differentiableAt ((isOpen_S h₁).mem_nhds (hL.1.maps hz))).hasDerivAt.comp
            z (h2.differentiableAt ((isOpen_S h).mem_nhds hz)).hasDerivAt
        rw [h3, mul_zero] at h4
        exact
          (h4.congr_of_eventuallyEq
              (by
                filter_upwards [(isOpen_S h).mem_nhds hz] with y hy using
                  (hL.1.eq y hy).symm)).deriv)
  have cover : S h₁ ⊆ up u ∪ up v := fun z hz =>
    by
    by_cases h1 : P₁ z ∈ K'
    · have hzW : z ∈ W := ⟨hz, .inl h1⟩
      exact (huv hzW).imp (fun h => .inl ⟨hzW, h⟩) fun h => .inl ⟨hzW, h⟩
    · obtain ⟨L, hL, w, hw, e, -⟩ := exists_elift F A₁ hC' hz h1
      have h2 :=
        isPreconnected_iff_subset_of_disjoint.1 (pc L hL) u v hu hv ((inW L hL).trans huv)
          (eq_empty_of_subset_empty (hdis ▸ inter_subset_inter_left _ (inW L hL)))
      exact
        h2.imp
          (fun h3 =>
            .inr
              (mem_biUnion (show L ∈ {L | ELift P₁ E h h₁ L ∧ L '' S t ⊆ u} from ⟨hL, h3⟩)
                ⟨w, hw, e⟩))
          fun h3 =>
          .inr
            (mem_biUnion (show L ∈ {L | ELift P₁ E h h₁ L ∧ L '' S t ⊆ v} from ⟨hL, h3⟩)
              ⟨w, hw, e⟩)
  have no : ∀ x ∈ W, x ∈ u → x ∈ v → False := fun x hx h1 h2 =>
    (hdis ▸ (⟨hx, h1, h2⟩ : x ∈ W ∩ (u ∩ v)) : x ∈ (∅ : Set ℂ))
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨a, ha, hau⟩ := not_subset.1 hcon.1
  obtain ⟨b, hb, hbv⟩ := not_subset.1 hcon.2
  obtain ⟨z, hz, hzu, hzv⟩ :=
    (convex_S h₁).isPreconnected _ _ (upo u hu) (upo v hv) cover
      ⟨b, hb.1, .inl ⟨hb, (huv hb).resolve_right hbv⟩⟩
      ⟨a, ha.1, .inl ⟨ha, (huv ha).resolve_left hau⟩⟩
  have mix :
    ∀ A A' : Set ℂ,
      z ∈ W ∩ A → z ∈ ⋃ L ∈ {L | ELift P₁ E h h₁ L ∧ L '' S t ⊆ A'}, L '' S h → z ∈ A' :=
    fun A A' h1 h2 => by
    obtain ⟨L, hL, w, hw, rfl⟩ := mem_iUnion₂.1 h2
    exact hL.2 ⟨w, low L hL.1 w hw h1.1, rfl⟩
  rcases hzu with hzu | hzu <;> rcases hzv with hzv | hzv
  · exact no z hzu.1 hzu.2 hzv.2
  · exact no z hzu.1 hzu.2 (mix _ _ hzu hzv)
  · exact no z hzv.1 (mix _ _ hzv hzu) hzv.2
  · obtain ⟨L, hL, w, hw, e⟩ := mem_iUnion₂.1 hzu
    obtain ⟨L', hL', w', hw', e'⟩ := mem_iUnion₂.1 hzv
    obtain ⟨x, hx⟩ := ne L
    exact
      no x (inW L hL.1 hx) (hL.2 hx)
        (hL'.2 (same L L' hL.1 hL'.1 w hw w' hw' (e.trans e'.symm) hx))

end

/-! ## 4. The lift is injective -/

/--
**[Dep, Lemma 1]: the lift `T` of `ρ : D → V` to the annular covers is injective over a
neighbourhood of `K'`.**
-/
theorem lift_inj (F : Fl.Filled V 𝔅 B h P D K' ρ E) {Bn Ci Ci' : Set ℂ} {h₁ h₂ : ℝ}
    {P₁ P₂ T : ℂ → ℂ} (hBn : (B ∩ Bn).Nonempty)
    (A₁ : Height.AnnularCover D (K' ∩ ρ ⁻¹' Bn) Ci' h₁ P₁)
    (A₂ : Height.AnnularCover V Bn Ci h₂ P₂) (hT : ContinuousOn T (S h₁))
    (hTm : MapsTo T (S h₁) (S h₂)) (hTe : ∀ z ∈ S h₁, P₂ (T z) = ρ (P₁ z)) {t t' : ℝ}
    (h0 : 0 < t) (ht : t < t') (ht' : t' ≤ h) (hi : InjOn ρ (dn K' E t')) :
    InjOn T (S h₁ ∩ P₁ ⁻¹' dn K' E t) :=
  by
  have Y₁ := ac_img A₁
  obtain ⟨hm₁, -⟩ := A₁.cover
  obtain ⟨hm₂, -⟩ := A₂.cover
  have hth : t ≤ h := ht.le.trans ht'
  have hmono : dn K' E t ⊆ dn K' E t' :=
    union_subset_union_right _ (image_mono (S_mono ht.le))
  have hD : dn K' E t' ⊆ D := dn_sub F ht'
  have hop : ∀ G ⊆ D, IsOpen G → IsOpen (ρ '' G) := fun G hG ho =>
    open_img F.d_open F.holo F.imm ho hG
  have o1 := dn_open F h0 hth
  have o2 := dn_open F (h0.trans ht) ht'
  set W := S h₁ ∩ P₁ ⁻¹' dn K' E t with hW
  have hWc : IsPreconnected W := pre_conn F A₁ inter_subset_left h0 hth
  intro z hz z' hz' he
  set W₂ := S h₂ ∩ P₂ ⁻¹' (ρ '' dn K' E t) with hW₂
  have hTW : T '' W ⊆ W₂ := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨hTm hx.1, ?_⟩
    rw [mem_preimage, hTe x hx.1]
    exact mem_image_of_mem _ hx.2
  set C := connectedComponentIn W₂ (T z) with hC
  have hTC : T '' W ⊆ C :=
    (hWc.image _ (hT.mono inter_subset_left)).subset_connectedComponentIn ⟨z, hz, rfl⟩ hTW
  have hCW : C ⊆ W₂ := connectedComponentIn_subset _ _
  have hCo : IsOpen C :=
    (A₂.holo.continuousOn.isOpen_inter_preimage (isOpen_S h₂)
        (hop _ (hmono.trans hD) o1)).connectedComponentIn
  have hhull : Unif.Hull C :=
    by
    refine
      comp_hull A₂ (O' := ρ '' dn K' E t') (κ := ρ '' (K' ∪ E '' {z | 0 < z.im ∧ z.im ≤ t}))
        (hop _ (hmono.trans hD) o1)
        ((dn_conn F h0 hth).image _ (F.holo.continuousOn.mono (hmono.trans hD))) ?_
        ((dn_cpt F (ht.trans_le ht')).image_of_continuousOn (F.holo.continuousOn.mono ?_))
        (image_mono (union_subset_union_right _ (image_mono fun z hz => ⟨hz.1, hz.2.le⟩)))
        (image_mono
          (union_subset_union_right _ (image_mono fun z hz => ⟨hz.1, hz.2.trans_lt ht⟩)))
        ?_ _
    · obtain ⟨x, hx, hx'⟩ := hBn
      rw [← F.img] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨_, ⟨y, .inl hy, rfl⟩, hx'⟩
    · exact
        union_subset F.sub
          (by rintro _ ⟨z, hz, rfl⟩; exact (F.e_maps ⟨hz.1, hz.2.trans_lt (ht.trans_le ht')⟩).1)
    · have e :
        ρ '' dn K' E t' \ ρ '' dn K' E t =
          (fun z => ρ (E z)) '' {z | t ≤ z.im ∧ z.im < t'} :=
        by
        ext x; constructor
        · rintro ⟨⟨y, hy | ⟨w, hw, rfl⟩, rfl⟩, h2⟩
          · exact absurd ⟨y, .inl hy, rfl⟩ h2
          · exact
              ⟨w, ⟨not_lt.1 fun h3 => h2 ⟨_, .inr ⟨w, ⟨hw.1, h3⟩, rfl⟩, rfl⟩, hw.2⟩, rfl⟩
        · rintro ⟨w, hw, rfl⟩
          have hwS : w ∈ S t' := ⟨h0.trans_le hw.1, hw.2⟩
          have hwt : E w ∈ dn K' E t' := .inr ⟨w, hwS, rfl⟩
          refine ⟨⟨_, hwt, rfl⟩, fun ⟨y, hy, e⟩ => ?_⟩
          rw [hi (hmono hy) hwt e] at hy
          exact absurd (e_height F (S_mono ht' hwS) hth hy).2 (not_lt.2 hw.1)
      rw [e]
      have hcv : Convex ℝ {z : ℂ | t ≤ z.im ∧ z.im < t'} :=
        (convex_halfSpace_im_ge t).inter (convex_halfSpace_im_lt t')
      have hs : {z : ℂ | t ≤ z.im ∧ z.im < t'} ⊆ S h := fun w hw =>
        ⟨h0.trans_le hw.1, hw.2.trans_le ht'⟩
      exact
        hcv.isPreconnected.image _
          (F.holo.continuousOn.comp (F.e_holo.continuousOn.mono hs) fun w hw =>
            (F.e_maps (hs hw)).1)
            -- the inverse
  obtain ⟨σ, s1, s2, s3, s4, s5⟩ :=
    Fl.exists_inv o1 (F.holo.mono (hmono.trans hD)) (hi.mono hmono)
  have hzC : T z ∈ C := hTC ⟨z, hz, rfl⟩
  have hgc : ContinuousOn (fun w => σ (P₂ w)) C :=
    s2.continuousOn.comp (A₂.holo.continuousOn.mono (hCW.trans inter_subset_left))
      fun w hw => (hCW hw).2
  have hgT : ∀ x ∈ W, σ (P₂ (T x)) = P₁ x := fun x hx => by rw [hTe x hx.1, s5 _ hx.2]
  have hgm : MapsTo (fun w => σ (P₂ w)) C (P₁ '' S h₁) := fun w hw =>
    by
    refine
      subset_img A₁ (isPreconnected_connectedComponentIn.image _ hgc) ?_
        ⟨P₁ z, ⟨T z, hzC, hgT z hz⟩, z, hz.1, rfl⟩ ⟨w, hw, rfl⟩
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨hD (hmono (s3 (hCW hv).2)), fun h2 => (hm₂ (hCW hv).1).2 ?_⟩
    have h3 : ρ (σ (P₂ v)) ∈ Bn := h2.2
    rwa [s4 _ (hCW hv).2] at h3
  obtain ⟨R, r1, r2, r3, r4⟩ :=
    lift_sc Y₁ hCo isPreconnected_connectedComponentIn
      (fun hu => absurd ((hCW (hu ▸ mem_univ (0 : ℂ))).1.1) (by simp)) hhull hgc hgm hzC
      hz.1 (hgT z hz).symm
  have key :=
    Y₁.uniq hWc (f := fun x => R (T x)) (g := id)
      (r1.comp (hT.mono inter_subset_left) fun x hx => hTC ⟨x, hx, rfl⟩) continuousOn_id
      (fun x hx => r2 (hTC ⟨x, hx, rfl⟩))
      (fun x hx => by rw [r3 _ (hTC ⟨x, hx, rfl⟩), hgT x hx]; rfl) hz r4
  have k1 := key z hz
  have k2 := key z' hz'
  simp only [id] at k1 k2
  rw [← k1, he, k2]

end MLC.Wd
