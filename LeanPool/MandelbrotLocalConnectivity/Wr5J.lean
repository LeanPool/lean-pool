/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WyP
public import LeanPool.MandelbrotLocalConnectivity.WvJ
public import LeanPool.MandelbrotLocalConnectivity.WxC
public import LeanPool.MandelbrotLocalConnectivity.WzA

/-!
# Waves, E5, part J: lifts of a curve and its parts

* `ext_ends`: a curve with a limit at its start, extended to a closed interval;
* `esc_nt`: the part of a curve along which it leaves the second cover, as a nontrivial curve of
  `D ∖ K'`;
* `gap`: between two times in disjoint closed sets there is an open interval whose ends are in the
  two sets and that misses both;
* `isl_cv`, **`isl_step`**: a curve that meets two islands has a part that is nontrivial for the
  cover of the first island, in one of the two directions;
* `comp_cl`: a component of `f^{-M}(Lit)` in `Y` and the rest are closed.
-/

public section

open Set Filter Topology Metric Complex Function
open scoped Real

namespace MLC.Wr5
open MLC.Funnel MLC.CoverFacts MLC.CanonProof MLC.Pw MLC.Delay MLC.FinOrb MLC.Rg MLC.PBw
  MLC.Fl MLC.Wd MLC.Wy MLC.Wv
open MLC.HC MLC.StarRot
open MLC.Btt (Rb)
open MLC.Wz (part part_part)

/-- a curve with a limit at its start, on a closed interval -/
lemma ext_ends {g : Cv} {z₀ : ℂ} (h0 : Tendsto g.γ (𝓝[>] g.a) (𝓝 z₀)) {u : ℝ}
    (hu : u < g.b) :
    ∃ α : ℝ → ℂ, ContinuousOn α (Icc g.a u) ∧ α g.a = z₀ ∧ ∀ t, g.a < t → α t = g.γ t := by
  classical
  refine
    ⟨update g.γ g.a z₀, fun t ht => ?_, update_self .., fun t ht => update_of_ne ht.ne' _ _⟩
  have ev : ∀ t, g.a < t → update g.γ g.a z₀ t = g.γ t := fun t ht =>
    update_of_ne ht.ne' _ _
  rcases ht.1.eq_or_lt with e | h1
  · rw [← e]
    have h3 : Tendsto (update g.γ g.a z₀) (𝓝[>] g.a) (𝓝 z₀) :=
      h0.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs using (ev s hs).symm)
    have h4 : Icc g.a u ⊆ insert g.a (Ioi g.a) := fun s hs => hs.1.eq_or_lt.imp Eq.symm id
    rw [ContinuousWithinAt, update_self]
    refine Tendsto.mono_left ?_ (nhdsWithin_mono _ h4)
    rw [nhdsWithin_insert]
    exact
      tendsto_sup.2
        ⟨by rw [tendsto_pure_left]; intro s hs; rw [update_self]; exact mem_of_mem_nhds hs,
          h3⟩
  · have h3 : ContinuousAt g.γ t := g.cont.continuousAt (Ioo_mem_nhds h1 (ht.2.trans_lt hu))
    exact
      (h3.congr
          (by
            filter_upwards [lt_mem_nhds h1] with s hs using
              (ev s hs).symm)).continuousWithinAt

/-- **The part along which the curve leaves the second cover.** -/
theorem esc_nt {U 𝒦 K₀ : Set ℂ} {h : ℝ} {P : ℂ → ℂ} {D K' : Set ℂ} {r E : ℂ → ℂ}
    (F : Filled U 𝒦 K₀ h P D K' r E) (g : Cv) {τ₁ τ₂ : ℝ} (h1 : g.a ≤ τ₁) (h2 : τ₁ < τ₂)
    (h3 : τ₂ ≤ g.b) {k : ℝ → ℂ} (kc : ContinuousOn k (Ioo τ₁ τ₂))
    (km : ∀ t ∈ Ioo τ₁ τ₂, k t ∈ S h ∧ P (k t) = g.γ t)
    (k0 : Tendsto (fun t => (k t).im) (𝓝[>] τ₁) (𝓝 0))
    (k1 : Tendsto (fun t => (k t).im) (𝓝[<] τ₂) (𝓝 h)) :
    ∃ κ', Img r κ' (part g h1 h2 h3) ∧ Nontriv E h κ' :=
  by
  have eD : ∀ t ∈ Ioo τ₁ τ₂, E (k t) ∈ D := fun t ht => (F.e_maps (km t ht).1).1
  have ec : ContinuousOn (fun t => E (k t)) (Ioo τ₁ τ₂) :=
    F.e_holo.continuousOn.comp kc fun t ht => (km t ht).1
  have er : ∀ t ∈ Ioo τ₁ τ₂, r (E (k t)) = g.γ t := fun t ht => by
    rw [F.e_lift _ (km t ht).1, (km t ht).2]
  exact
    ⟨(part g h1 h2 h3).lift F.d_open F.holo F.imm (g := fun t => E (k t)) ec fun t ht =>
        ⟨eD t ht, er t ht⟩,
      ⟨rfl, rfl, fun t ht => (er t ht).symm⟩, k, ⟨kc, fun t ht => ⟨(km t ht).1, rfl⟩, k0⟩,
      k1⟩

/-- the last gap between two closed sets -/
lemma gap {α : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hα : ContinuousOn α (Icc a b))
    {K₁ K₂ : Set ℂ} (h1 : IsClosed K₁) (h2 : IsClosed K₂) (hd : Disjoint K₁ K₂)
    (ha : α a ∈ K₁) (hb : α b ∈ K₂) :
    ∃ τ₁ τ₂,
      a ≤ τ₁ ∧ τ₁ < τ₂ ∧ τ₂ ≤ b ∧ α τ₁ ∈ K₁ ∧ α τ₂ ∈ K₂ ∧ ∀ t ∈ Ioo τ₁ τ₂, α t ∉ K₁ ∪ K₂ :=
  by
  have cp :
    ∀ {c d : ℝ} {L : Set ℂ},
      Icc c d ⊆ Icc a b → IsClosed L → IsCompact (Icc c d ∩ α ⁻¹' L) :=
    fun hs hL =>
    isCompact_Icc.of_isClosed_subset
      ((hα.mono hs).preimage_isClosed_of_isClosed isClosed_Icc hL) inter_subset_left
  obtain ⟨τ₂, ⟨x1, x2⟩, x3⟩ := (cp Subset.rfl h2).exists_isLeast ⟨b, ⟨hab, le_rfl⟩, hb⟩
  obtain ⟨τ₁, ⟨y1, y2⟩, y3⟩ :=
    (cp (Icc_subset_Icc_right x1.2) h1).exists_isGreatest ⟨a, ⟨le_rfl, x1.1⟩, ha⟩
  have hτ : τ₁ < τ₂ :=
    lt_of_le_of_ne y1.2 fun e => disjoint_left.1 hd (e ▸ y2 : α τ₂ ∈ K₁) x2
  refine ⟨τ₁, τ₂, y1.1, hτ, x1.2, y2, x2, fun t ht => ?_⟩
  rintro (h | h)
  · exact absurd (y3 ⟨⟨y1.1.trans ht.1.le, ht.2.le⟩, h⟩) (not_le.2 ht.1)
  · exact absurd (x3 ⟨⟨y1.1.trans ht.1.le, ht.2.le.trans x1.2⟩, h⟩) (not_le.2 ht.2)

/-- **A curve from the island to the rest is nontrivial.** -/
theorem isl_cv {U 𝒦 K₁ : Set ℂ} {h : ℝ} {Q : ℂ → ℂ} (H : Height.AnnularCover U 𝒦 K₁ h Q)
    (hK : K₁ ⊆ 𝒦) (h1 : IsClosed K₁) (κ : Cv) (hκ : In κ (U \ 𝒦)) {p₁ p₂ : ℂ} (hp : p₁ ∈ K₁)
    (hp' : p₂ ∈ 𝒦 \ K₁) (l1 : Tendsto κ.γ (𝓝[>] κ.a) (𝓝 p₁))
    (l2 : Tendsto κ.γ (𝓝[<] κ.b) (𝓝 p₂)) : Nontriv Q h κ :=
  by
  have A := Wd.ac_img H
  obtain ⟨hm, -⟩ := H.cover
  have hd : Disjoint K₁ (Q '' S h) :=
    disjoint_left.2 fun x hx ⟨w, hw, e⟩ => (hm hw).2 (e ▸ hK hx)
  have hY : MapsTo κ.γ (Ioo κ.a κ.b) (Q '' S h) :=
    by
    refine
      mapsTo_iff_image_subset.2
        (Wd.subset_img H (isPreconnected_Ioo.image _ κ.cont) (mapsTo_iff_image_subset.1 hκ)
          ?_)
    obtain ⟨O, o1, o2, o3⟩ := A.onto 1 one_pos
    obtain ⟨t, t1, t2⟩ :=
      ((show ∀ᶠ t in 𝓝[>] κ.a, κ.γ t ∈ O from l1 (o1.mem_nhds (o2 hp))).and
          (show ∀ᶠ t in 𝓝[>] κ.a, t ∈ Ioo κ.a κ.b from Ioo_mem_nhdsGT κ.lt)).exists
    obtain ⟨z, z1, -, z2⟩ := o3 _ t1 fun h3 => (hκ t t2).2 (hK h3)
    exact ⟨_, mem_image_of_mem _ t2, z, z1, z2⟩
  obtain ⟨k, k1, k2, k3⟩ := start_low A κ.lt κ.cont hY hd hp l1
  exact
    ⟨k, ⟨k1, k2, k3⟩,
      end_high A h1 κ.lt k2 hp'.2 (fun ⟨w, hw, e⟩ => (hm hw).2 (e ▸ hp'.1)) l2⟩

/--
**A curve that meets two islands has a part that is nontrivial for the first one**, in one of the
two directions. The part does not depend on the cover.
-/
theorem isl_step {U 𝒦 K₁ : Set ℂ} (hK : K₁ ⊆ 𝒦) (h1 : IsClosed K₁) (h2 : IsClosed (𝒦 \ K₁))
    (g : Cv) {u : ℝ} (hu : u ≤ g.b) {α : ℝ → ℂ} (αc : ContinuousOn α (Icc g.a u))
    (αU : MapsTo α (Icc g.a u) U) (αg : ∀ t, g.a < t → α t = g.γ t) {τ τ' : ℝ}
    (hτ : τ ∈ Icc g.a u) (hτ' : τ' ∈ Icc g.a u) (a1 : α τ ∈ K₁) (a2 : α τ' ∈ 𝒦 \ K₁) :
    ∃ κ : Cv,
      Part κ g ∧
        κ.b ≤ u ∧
          ∀ h Q,
            Height.AnnularCover U 𝒦 K₁ h Q →
              ∃ κ' : Cv,
                Nontriv Q h κ' ∧
                  (κ' = κ ∨
                    (∀ y ∈ Ioo κ.a κ.b, κ'.γ (κ.a + κ.b - y) = κ.γ y) ∧
                      κ'.a = κ.a ∧ κ'.b = κ.b) :=
  by
  -- the part between two times
  have pt :
    ∀ {σ₁ σ₂ : ℝ} (b1 : g.a ≤ σ₁) (b2 : σ₁ < σ₂) (b3 : σ₂ ≤ u),
      (∀ t ∈ Ioo σ₁ σ₂, α t ∉ 𝒦) →
        In (part g b1 b2 (b3.trans hu)) (U \ 𝒦) ∧
          Tendsto (part g b1 b2 (b3.trans hu)).γ (𝓝[>] σ₁) (𝓝 (α σ₁)) ∧
            Tendsto (part g b1 b2 (b3.trans hu)).γ (𝓝[<] σ₂) (𝓝 (α σ₂)) :=
    fun {σ₁ σ₂} b1 b2 b3 hn =>
    by
    have sI : Ioo σ₁ σ₂ ⊆ Icc g.a u := fun t ht => ⟨b1.trans ht.1.le, ht.2.le.trans b3⟩
    have eg : ∀ t ∈ Ioo σ₁ σ₂, α t = g.γ t := fun t ht => αg t (b1.trans_lt ht.1)
    refine
      ⟨fun t ht => by change g.γ t ∈ _; rw [← eg t ht]; exact ⟨αU (sI ht), hn t ht⟩, ?_, ?_⟩
    · refine
        ((αc σ₁ ⟨b1, b2.le.trans b3⟩).mono_left
              (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsGT b2) sI))).congr'
          ?_
      filter_upwards [Ioo_mem_nhdsGT b2] with t ht using eg t ht
    · refine
        ((αc σ₂ ⟨b1.trans b2.le, b3⟩).mono_left
              (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsLT b2) sI))).congr'
          ?_
      filter_upwards [Ioo_mem_nhdsLT b2] with t ht using eg t ht
  have un : K₁ ∪ 𝒦 \ K₁ = 𝒦 := union_sdiff_cancel hK
  rcases le_total τ τ' with hle | hle
  · obtain ⟨σ₁, σ₂, b1, b2, b3, b4, b5, b6⟩ :=
      gap hle (αc.mono (Icc_subset_Icc hτ.1 hτ'.2)) h1 h2 disjoint_sdiff_right a1 a2
    rw [un] at b6
    obtain ⟨c1, c2, c3⟩ := pt (hτ.1.trans b1) b2 (b3.trans hτ'.2) b6
    exact
      ⟨_, part_part g _ _ _, b3.trans hτ'.2, fun h Q H =>
        ⟨_, isl_cv H hK h1 _ c1 b4 b5 c2 c3, .inl rfl⟩⟩
  · obtain ⟨σ₁, σ₂, b1, b2, b3, b4, b5, b6⟩ :=
      gap hle (αc.mono (Icc_subset_Icc hτ'.1 hτ.2)) h2 h1 disjoint_sdiff_left a2 a1
    rw [union_comm, un] at b6
    obtain ⟨c1, c2, c3⟩ := pt (hτ'.1.trans b1) b2 (b3.trans hτ.2) b6
    refine
      ⟨_, part_part g (hτ'.1.trans b1) b2 ((b3.trans hτ.2).trans hu), b3.trans hτ.2,
        fun h Q H =>
        ⟨Wv.rev (part g (hτ'.1.trans b1) b2 ((b3.trans hτ.2).trans hu)), ?_,
          .inr ⟨fun y _ => ?_, rfl, rfl⟩⟩⟩
    · exact
        isl_cv H hK h1 _
          (fun t ht =>
            c1 _
              ⟨by have := ht.2; change t < σ₂ at this; change σ₁ < σ₁ + σ₂ - t; linarith, by
                have := ht.1; change σ₁ < t at this; change σ₁ + σ₂ - t < σ₂; linarith⟩)
          b5 b4 (rev_start c3) (rev_end c2)
    · change g.γ (σ₁ + σ₂ - (σ₁ + σ₂ - y)) = g.γ y
      rw [sub_sub_cancel]

section
variable {b : ℕ} {c : ℂ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {ρ y : ℕ → ℂ} {J l p : ℕ} [NeZero p]
  {U : ℕ → Set ℂ} {C L : ℕ → ZMod p → Set ℂ} {Y : ℕ → Set ℂ} {pr fs is : ℕ → ℂ → ℂ}

/-- a component of `f^{-M}(Lit)` in `Y` and the rest are closed -/
theorem comp_cl (H : Lvs b c n t t' ρ y) (Z : Stage c n J l p U C L Y pr fs is) (m k M : ℕ)
    (z : ℂ) :
    IsClosed (Y k ∩ pr k ⁻¹' connectedComponentIn ((f c)^[M] ⁻¹' Lit c (n (m + 1))) z) ∧
      IsClosed
        ((Y k ∩ pr k ⁻¹' ((f c)^[M] ⁻¹' Lit c (n (m + 1)))) \
          (Y k ∩ pr k ⁻¹' connectedComponentIn ((f c)^[M] ⁻¹' Lit c (n (m + 1))) z)) :=
  by
  have Ch := H.ch (m + 1) (by omega)
  have : NeZero (n (m + 1 - 1)) := ⟨(H.pos _).ne'⟩
  obtain ⟨D, G⟩ := cage_chain Ch
  have hL := lit_iUnion Ch
  obtain ⟨_, P, E, F⟩ := Z.proj.cover k
  set A := (f c)^[M] ⁻¹' Lit c (n (m + 1)) with hA
  have Ac : IsClosed A := (pre_cpt H m M).isClosed
  have fin : (connectedComponentIn A '' A).Finite := by rw [hA, hL]; exact G.fin_s M
  have cl : ∀ B, IsClosed B → IsClosed (Y k ∩ pr k ⁻¹' B) := fun B hB =>
    (F.holo.continuousOn.mono F.sub).preimage_isClosed_of_isClosed F.cpt.isClosed hB
  refine ⟨cl _ (Bd.closed_comp Ac), ?_⟩
  have e :
    (Y k ∩ pr k ⁻¹' A) \ (Y k ∩ pr k ⁻¹' connectedComponentIn A z) =
      Y k ∩
        pr k ⁻¹' ⋃₀ {B | B ∈ connectedComponentIn A '' A ∧ B ≠ connectedComponentIn A z} :=
    by
    ext w; constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact
        ⟨h1, _, ⟨⟨_, h2, rfl⟩, fun e => h3 ⟨h1, e ▸ mem_connectedComponentIn h2⟩⟩,
          mem_connectedComponentIn h2⟩
    · rintro ⟨h1, B, ⟨⟨q, h2, rfl⟩, h3⟩, h4⟩
      exact
        ⟨⟨h1, (connectedComponentIn_subset A q h4 : pr k w ∈ A)⟩, fun h5 =>
          h3 ((connectedComponentIn_eq h4).trans (connectedComponentIn_eq h5.2).symm)⟩
  rw [e]
  refine
    cl _
      (Set.Finite.isClosed_sUnion
        (show {B | B ∈ connectedComponentIn A '' A ∧ B ≠ connectedComponentIn A z}.Finite
          from fin.subset fun B hB => hB.1)
        ?_)
  rintro B ⟨⟨q, -, rfl⟩, -⟩
  exact Bd.closed_comp Ac
end

end MLC.Wr5
