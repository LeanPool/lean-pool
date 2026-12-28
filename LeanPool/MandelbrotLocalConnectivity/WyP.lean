/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Wr5C
public import LeanPool.MandelbrotLocalConnectivity.FlO
public import LeanPool.MandelbrotLocalConnectivity.PwB

/-!
# Lifts of curves to a filled cover, and to the strip of an island

* `lift_max`: a curve lifts through a local homeomorphism `r : D → ℂ` up to the end, or the lift
  leaves every compact subset of `D`.
* `start_low`: a curve that starts on `K` lifts to the strip of `K`, from the lower line.
* **`lift_or`**: a curve that starts on the core of a filled cover lifts to `D`, or a part of it
  goes in the strip from the lower line to the top.
* **`isl_nt`**: a curve from an island to another part of `𝒦` has a part that goes in the strip of
  the island from the lower line to the top.
-/

public section

open Set Filter Topology Metric Complex Function

namespace MLC.Wy
open MLC.Funnel MLC.CoverFacts MLC.CanonProof

/-- a curve lifts, or its lift leaves every compact set -/
theorem lift_max {D : Set ℂ} {r : ℂ → ℂ} (hD : IsOpen D) (hr : DifferentiableOn ℂ r D)
    (hr' : ∀ z ∈ D, deriv r z ≠ 0) {α : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hα : ContinuousOn α (Icc a b)) {w₀ : ℂ} (hw : w₀ ∈ D) (h0 : r w₀ = α a) :
    (∃ β : ℝ → ℂ,
        ContinuousOn β (Icc a b) ∧
          MapsTo β (Icc a b) D ∧ (∀ t ∈ Icc a b, r (β t) = α t) ∧ β a = w₀) ∨
      ∃ τ ∈ Ioc a b,
        ∃ β : ℝ → ℂ,
          ContinuousOn β (Ico a τ) ∧
            MapsTo β (Ico a τ) D ∧
              (∀ t ∈ Ico a τ, r (β t) = α t) ∧
                β a = w₀ ∧ ∀ B, IsCompact B → B ⊆ D → ∀ᶠ t in 𝓝[<] τ, β t ∉ B :=
  by
  classical
  set L : ℝ → (ℝ → ℂ) → Prop := fun τ β =>
    ContinuousOn β (Icc a τ) ∧
      MapsTo β (Icc a τ) D ∧ (∀ t ∈ Icc a τ, r (β t) = α t) ∧ β a = w₀ with
    hL
  set G : Set ℝ := {τ | τ ∈ Icc a b ∧ ∃ β, L τ β} with hG
  have aG : a ∈ G :=
    ⟨⟨le_rfl, hab⟩, fun _ => w₀, continuousOn_const, fun _ _ => hw, fun t ht => by
      rw [show t = a from le_antisymm ht.2 ht.1]; exact h0, rfl⟩
  have mono : ∀ {τ τ' β}, L τ' β → τ ≤ τ' → L τ β := fun {τ τ' β} ⟨a1, a2, a3, a4⟩ h =>
    ⟨a1.mono (Icc_subset_Icc_right h), a2.mono_left (Icc_subset_Icc_right h), fun t ht =>
      a3 t ⟨ht.1, ht.2.trans h⟩, a4⟩
  have agree : ∀ {τ β β'}, a ≤ τ → L τ β → L τ β' → EqOn β β' (Icc a τ) :=
    fun {τ β β'} h ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ =>
    Fl.lift_uniq hD isPreconnected_Icc hr hr' a1 b1 a2
      (fun t ht => by rw [a3 t ht, b3 t ht]) (left_mem_Icc.2 h)
      (by rw [a4, b4])
        -- one step
  have step :
    ∀ {t₀ t₁ β V},
      L t₀ β →
        t₀ ∈ Icc a b →
          IsOpen V →
            V ⊆ D →
              InjOn r V →
                β t₀ ∈ V → t₀ ≤ t₁ → t₁ ≤ b → MapsTo α (Icc t₀ t₁) (r '' V) → t₁ ∈ G :=
    fun {t₀ t₁ β V} hβ ht₀ hV hVD hVi h1 h2 h3 h4 =>
    by
    obtain ⟨σ, s1, s2, s3, s4, s5⟩ := Fl.exists_inv hV (hr.mono hVD) hVi
    obtain ⟨a1, a2, a3, a4⟩ := hβ
    have e0 : σ (α t₀) = β t₀ := by rw [← a3 t₀ ⟨ht₀.1, le_rfl⟩, s5 _ h1]
    have c1 : ContinuousOn (fun t => σ (α t)) (Icc t₀ t₁) :=
      s2.continuousOn.comp (hα.mono (Icc_subset_Icc ht₀.1 h3)) h4
    refine
      ⟨⟨ht₀.1.trans h2, h3⟩, fun t => if t ≤ t₀ then β t else σ (α t), ?_, fun t ht => ?_,
        fun t ht => ?_, by simp only [ht₀.1, ite_true]; exact a4⟩
    · rw [← Icc_union_Icc_eq_Icc ht₀.1 h2]
      refine
        ContinuousOn.union_of_isClosed (a1.congr fun t ht => by simp only [ht.2, ite_true])
          (c1.congr fun t ht => ?_) isClosed_Icc isClosed_Icc
      by_cases h5 : t ≤ t₀
      · rw [show t = t₀ from le_antisymm h5 ht.1]; simp only [le_rfl, ite_true];
        exact e0.symm
      · simp only [h5, ite_false]
    · by_cases h5 : t ≤ t₀
      · simp only [h5, ite_true]; exact a2 ⟨ht.1, h5⟩
      · simp only [h5, ite_false]; exact hVD (s3 (h4 ⟨(not_le.1 h5).le, ht.2⟩))
    · by_cases h5 : t ≤ t₀
      · simp only [h5, ite_true]; exact a3 t ⟨ht.1, h5⟩
      · simp only [h5, ite_false]; exact s4 _ (h4 ⟨(not_le.1 h5).le, ht.2⟩)
  have hbd : BddAbove G := ⟨b, fun τ h => h.1.2⟩
  set τ := sSup G with hτ
  have haτ : a ≤ τ := le_csSup hbd aG
  have hτb : τ ≤ b := csSup_le ⟨a, aG⟩ fun τ h => h.1.2
  have low : ∀ t, a ≤ t → t < τ → t ∈ G := fun t h1 h2 =>
    by
    obtain ⟨τ', ⟨h3, β, h4⟩, h5⟩ := exists_lt_of_lt_csSup ⟨a, aG⟩ h2
    exact
      ⟨⟨h1, h5.le.trans h3.2⟩, β, mono h4 h5.le⟩
        -- a local inverse and a time interval
  have loc :
    ∀ x ∈ D,
      r x = α τ →
        ∃ V,
          IsOpen V ∧
            x ∈ V ∧
              V ⊆ D ∧ InjOn r V ∧ ∃ δ > 0, ∀ t ∈ Icc a b, |t - τ| < δ → α t ∈ r '' V :=
    fun x hx e =>
    by
    obtain ⟨V, v1, v2, v3, v4⟩ := Fl.inj_near hD hr hx (hr' x hx)
    have h1 :=
      (hα τ ⟨haτ, hτb⟩)
        ((Chains.open_image (hr.mono v3) v4 v1 Subset.rfl).mem_nhds ⟨x, v2, e⟩)
    obtain ⟨δ, d1, d2⟩ := Metric.mem_nhdsWithin_iff.1 h1
    exact
      ⟨V, v1, v2, v3, v4, δ, d1, fun t ht h2 =>
        d2 ⟨by rw [mem_ball, Real.dist_eq]; exact h2, ht⟩⟩
  by_cases hmem : τ ∈ G
  · obtain ⟨-, β, hβ⟩ := id hmem
    rcases hτb.eq_or_lt with h1 | h1
    · left; rw [h1] at hβ; exact ⟨β, hβ⟩
    exfalso
    obtain ⟨V, v1, v2, v3, v4, δ, d1, d2⟩ :=
      loc (β τ) (hβ.2.1 ⟨haτ, le_rfl⟩) (hβ.2.2.1 τ ⟨haτ, le_rfl⟩)
    have h2 : τ < min (τ + δ / 2) b := lt_min (by linarith) h1
    have h3 := step hβ ⟨haτ, hτb⟩ v1 v3 v4 v2 h2.le (min_le_right _ _) fun t ht => d2 t ⟨haτ.trans
        ht.1, ht.2.trans (min_le_right _ _)⟩ (by
      rw [abs_of_nonneg (by linarith [ht.1])];
            linarith [ht.2.trans (min_le_left _ _)])
    exact absurd (le_csSup hbd h3) (not_le.2 h2)
  right
  have hlt : a < τ := lt_of_le_of_ne haτ fun h => hmem (h ▸ aG)
  choose! B hB using fun t (h : t ∈ G) => h.2
  set β : ℝ → ℂ := fun t => B t t with hβ
  have eq : ∀ {t'}, a ≤ t' → t' < τ → EqOn β (B t') (Icc a t') := fun {t'} h1 h2 t ht =>
    agree ht.1 (hB t (low t ht.1 (ht.2.trans_lt h2))) (mono (hB t' (low t' h1 h2)) ht.2)
      ⟨ht.1, le_rfl⟩
  have mid : ∀ t ∈ Ico a τ, t < (t + τ) / 2 ∧ (t + τ) / 2 < τ := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.2]⟩
  have hLt : ∀ t', a ≤ t' → t' < τ → L t' β := fun t' h1 h2 =>
    by
    obtain ⟨a1, a2, a3, a4⟩ := hB t' (low t' h1 h2)
    have e := eq h1 h2
    exact
      ⟨a1.congr e, fun t ht => by rw [e ht]; exact a2 ht, fun t ht => by
        rw [e ht]
        exact a3 t ht, by rw [e ⟨le_rfl, h1⟩]; exact a4⟩
  refine
    ⟨τ, ⟨hlt, hτb⟩, β, fun t ht => ?_, fun t ht => (hLt t ht.1 ht.2).2.1 ⟨ht.1, le_rfl⟩,
      fun t ht => (hLt t ht.1 ht.2).2.2.1 t ⟨ht.1, le_rfl⟩, (hLt a le_rfl hlt).2.2.2,
      fun K hK hKD => ?_⟩
  · obtain ⟨m1, m2⟩ := mid t ht
    have h1 := (hLt _ (ht.1.trans m1.le) m2).1 t ⟨ht.1, m1.le⟩
    refine h1.mono_of_mem_nhdsWithin ?_
    filter_upwards [inter_mem_nhdsWithin (Ico a τ) (Iio_mem_nhds m1)] with x hx using
      ⟨hx.1.1, (mem_Iio.1 hx.2).le⟩
  · by_contra hcon
    have hf : ∃ᶠ t in 𝓝[<] τ, β t ∈ K := fun h => hcon h
    obtain ⟨x, hx, hcl⟩ := hK.exists_mapClusterPt_of_frequently hf
    have ev : ∀ t₀ < τ, ∀ᶠ t in 𝓝[<] τ, t ∈ Ioo t₀ τ := fun t₀ h => Ioo_mem_nhdsLT h
    have hαl : Tendsto α (𝓝[<] τ) (𝓝 (α τ)) :=
      by
      refine (hα τ ⟨haτ, hτb⟩).mono_left (nhdsWithin_le_iff.2 ?_)
      filter_upwards [ev a hlt] with t ht using ⟨ht.1.le, ht.2.le.trans hτb⟩
    have hrx : r x = α τ := by
      by_contra hne
      obtain ⟨O, O', o1, o2, o3, o4, o5⟩ := t2_separation hne
      have h1 : r ⁻¹' O ∈ 𝓝 x :=
        (hr.continuousOn.continuousAt (hD.mem_nhds (hKD hx))).preimage_mem_nhds
          (o1.mem_nhds o3)
      obtain ⟨t, h2, h3, h4⟩ :=
        ((mapClusterPt_iff_frequently.1 hcl _ h1).and_eventually
            (Filter.Eventually.and (hαl (o2.mem_nhds o4)) (ev a hlt))).exists
      exact
        disjoint_left.1 o5 (show r (β t) ∈ O from h2)
          (by rw [(hLt t h4.1.le h4.2).2.2.1 t ⟨h4.1.le, le_rfl⟩]; exact h3)
    obtain ⟨V, v1, v2, v3, v4, δ, d1, d2⟩ := loc x (hKD hx) hrx
    obtain ⟨t₀, h2, h3⟩ :=
      ((mapClusterPt_iff_frequently.1 hcl _ (v1.mem_nhds v2)).and_eventually
          (ev (max a (τ - δ)) (max_lt hlt (by linarith)))).exists
    have h4 : a < t₀ := (le_max_left _ _).trans_lt h3.1
    have h5 : τ - δ < t₀ := (le_max_right _ _).trans_lt h3.1
    exact
      hmem
        (step (hLt t₀ h4.le h3.2) ⟨h4.le, h3.2.le.trans hτb⟩ v1 v3 v4 h2 h3.2.le hτb
          fun t ht =>
          d2 t ⟨h4.le.trans ht.1, ht.2.trans hτb⟩
            (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]))

section
variable {K Y : Set ℂ} {P : ℂ → ℂ} {h : ℝ}

/-- lifts of curves to an annular cover -/
lemma curve_lift (A : AC K Y P h) {g : ℝ → ℂ} {τ₁ τ₂ t₀ : ℝ}
    (hg : ContinuousOn g (Ioo τ₁ τ₂)) (hm : MapsTo g (Ioo τ₁ τ₂) Y) (ht : t₀ ∈ Ioo τ₁ τ₂)
    {z₀ : ℂ} (hz : z₀ ∈ S h) (e : P z₀ = g t₀) :
    ∃ k : ℝ → ℂ,
      ContinuousOn k (Ioo τ₁ τ₂) ∧
        (∀ t ∈ Ioo τ₁ τ₂, k t ∈ S h ∧ P (k t) = g t) ∧ k t₀ = z₀ :=
  by
  set I₀ : Set ℂ := re ⁻¹' Ioo τ₁ τ₂ with hI
  have hof : ∀ s ∈ Ioo τ₁ τ₂, ((s : ℝ) : ℂ) ∈ I₀ := fun s hs => by simpa [hI] using hs
  obtain ⟨G, g1, g2, g3, g4⟩ :=
    A.lift I₀ ((convex_Ioo τ₁ τ₂).linear_preimage reLm) (fun z => g z.re)
      (hg.comp continuous_re.continuousOn fun z hz => hz) (fun z hz => hm hz) (t₀ : ℂ)
      (hof t₀ ht) z₀ hz (by simpa using e)
  exact
    ⟨fun s => G s, g1.comp continuous_ofReal.continuousOn hof, fun s hs =>
      ⟨g2 (hof s hs), by have := g3 _ (hof s hs); simpa using this⟩, g4⟩

/-- **a curve that starts on `K` lifts from the lower line** -/
theorem start_low (A : AC K Y P h) {g : ℝ → ℂ} {τ₁ τ₂ : ℝ} (hτ : τ₁ < τ₂)
    (hg : ContinuousOn g (Ioo τ₁ τ₂)) (hm : MapsTo g (Ioo τ₁ τ₂) Y) (hd : Disjoint K Y)
    {p : ℂ} (hp : p ∈ K) (hl : Tendsto g (𝓝[>] τ₁) (𝓝 p)) :
    ∃ k : ℝ → ℂ,
      ContinuousOn k (Ioo τ₁ τ₂) ∧
        (∀ t ∈ Ioo τ₁ τ₂, k t ∈ S h ∧ P (k t) = g t) ∧
          Tendsto (fun t => (k t).im) (𝓝[>] τ₁) (𝓝 0) :=
  by
  obtain ⟨ε, e0, hi⟩ := A.inj
  have near : ∀ η > 0, ∀ᶠ t in 𝓝[>] τ₁, ∃ z ∈ S h, z.im < η ∧ P z = g t := fun η hη =>
    by
    obtain ⟨O, o1, o2, o3⟩ := A.onto η hη
    filter_upwards [hl (o1.mem_nhds (o2 hp)), Ioo_mem_nhdsGT hτ] with t h1 h2
    exact o3 _ h1 fun h3 => disjoint_left.1 hd h3 (hm h2)
  obtain ⟨T, hT, hT'⟩ :=
    (mem_nhdsGT_iff_exists_Ioo_subset' hτ).1 (near (ε / 2) (half_pos e0))
  have hT : τ₁ < T := hT
  set T' := min T τ₂ with hT''
  have h1 : τ₁ < T' := lt_min hT hτ
  have sub : ∀ t ∈ Ioo τ₁ T', t ∈ Ioo τ₁ τ₂ ∧ ∃ z ∈ S h, z.im < ε / 2 ∧ P z = g t :=
    fun t ht =>
    ⟨⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩, hT' ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩⟩
  have hm0 : (τ₁ + T') / 2 ∈ Ioo τ₁ T' := ⟨by linarith, by linarith⟩
  obtain ⟨m0, z₀, z1, z2, z3⟩ := sub _ hm0
  obtain ⟨k, k1, k2, k3⟩ := curve_lift A hg hm m0 z1 z3
  have hki : ContinuousOn (fun t => (k t).im) (Ioo τ₁ T') :=
    continuous_im.comp_continuousOn
      (k1.mono fun t ht => (sub t ht).1)
        -- a low point over `g t` is `k t` up to an integer, if `k t` is low
  have key :
    ∀ t ∈ Ioo τ₁ T', (k t).im < ε → ∀ z ∈ S h, z.im < ε → P z = g t → z.im = (k t).im :=
    fun t ht h2 z hz h3 h4 =>
    by
    obtain ⟨n, hn⟩ :=
      hi _ (k2 t (sub t ht).1).1 z hz h2 h3 (by rw [(k2 t (sub t ht).1).2, h4])
    rw [hn]; simp
  have all : ∀ t ∈ Ioo τ₁ T', (k t).im < ε :=
    by
    have hsub : Ioo τ₁ T' ⊆ {t | t ∈ Ioo τ₁ T' ∧ (k t).im < 3 * ε / 4} :=
      by
      refine
        isPreconnected_Ioo.subset_left_of_subset_union (v :=
          {t | t ∈ Ioo τ₁ T' ∧ ε / 2 < (k t).im})
          (hki.isOpen_inter_preimage isOpen_Ioo isOpen_Iio)
          (hki.isOpen_inter_preimage isOpen_Ioo isOpen_Ioi) ?_ ?_ ⟨_, hm0, hm0, ?_⟩
      · refine disjoint_left.2 fun t h2 h3 => ?_
        obtain ⟨-, z, y1, y2, y3⟩ := sub t h2.1
        have := key t h2.1 (by linarith [h2.2]) z y1 (by linarith) y3
        linarith [h3.2]
      · intro t ht
        by_cases h2 : (k t).im < 3 * ε / 4
        · exact .inl ⟨ht, h2⟩
        · exact .inr ⟨ht, by linarith [not_lt.1 h2]⟩
      · rw [k3]; linarith
    exact fun t ht => by linarith [(hsub ht).2]
  refine ⟨k, k1, k2, tendsto_order.2 ⟨fun η hη => ?_, fun η hη => ?_⟩⟩
  · filter_upwards [Ioo_mem_nhdsGT hτ] with t ht using hη.trans (k2 t ht).1.1
  · filter_upwards [near (min η ε) (lt_min hη e0), Ioo_mem_nhdsGT h1] with t ⟨z, y1, y2, y3⟩
      ht
    rw [← key t ht (all t ht) z y1 (y2.trans_le (min_le_right _ _)) y3];
    exact y2.trans_le (min_le_left _ _)

/-- a curve that leaves `K ∪ Y` elsewhere leaves the strip at the top -/
theorem end_high (A : AC K Y P h) (hK : IsClosed K) {g k : ℝ → ℂ} {τ₁ τ₂ : ℝ} (hτ : τ₁ < τ₂)
    (hk : ∀ t ∈ Ioo τ₁ τ₂, k t ∈ S h ∧ P (k t) = g t) {q : ℂ} (hq : q ∉ K) (hq' : q ∉ Y)
    (hl : Tendsto g (𝓝[<] τ₂) (𝓝 q)) : Tendsto (fun t => (k t).im) (𝓝[<] τ₂) (𝓝 h) :=
  by
  refine tendsto_order.2 ⟨fun s hs => ?_, fun s hs => ?_⟩
  swap
  · filter_upwards [Ioo_mem_nhdsLT hτ] with t ht using (hk t ht).1.2.trans hs
  obtain ⟨ρ, r0, hr⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hK.isOpen_compl.mem_nhds hq)
  obtain ⟨ε, e0, he⟩ :=
    A.low (closedBall q ρ)ᶜ isClosed_closedBall.isOpen_compl fun z hz h1 => hr h1 hz
  set B : Set ℂ := Icc (0 : ℝ) 1 ×ℂ Icc ε s with hB
  have hBS : B ⊆ S h := fun z hz => ⟨e0.trans_le hz.2.1, hz.2.2.trans_lt hs⟩
  have hPB : IsCompact (P '' B) :=
    (isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn
      (A.diff.continuousOn.mono hBS)
  have hqB : q ∉ P '' B := by rintro ⟨z, hz, rfl⟩; exact hq' (A.maps (hBS hz))
  filter_upwards [hl (closedBall_mem_nhds q r0),
    hl (hPB.isClosed.isOpen_compl.mem_nhds hqB), Ioo_mem_nhdsLT hτ] with t h1 h2 h3
  obtain ⟨k1, k2⟩ := hk t h3
  by_contra! hcon
  have h4 : ε ≤ (k t).im := by
    by_contra! h5
    exact he _ k1 h5 (by rw [k2]; exact h1)
  refine h2 ⟨k t + ((-⌊(k t).re⌋ : ℤ) : ℂ), ⟨⟨?_, ?_⟩, ?_, ?_⟩, by
        rw [← k2]
        exact Pw.per_int A.period _ _ k1⟩
  · simp only [add_re, intCast_re]; push_cast; linarith [Int.floor_le (k t).re]
  · simp only [add_re, intCast_re]; push_cast; linarith [Int.lt_floor_add_one (k t).re]
  · simpa using h4
  · simpa using hcon
end

/--
**A curve that starts on the core of a filled cover** lifts to the disk, or a part of it goes in
the strip from the lower line to the top.
-/
theorem lift_or {U 𝒦 K : Set ℂ} {h : ℝ} {P : ℂ → ℂ} {D K' : Set ℂ} {r E : ℂ → ℂ}
    (F : Fl.Filled U 𝒦 K h P D K' r E) {α : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hα : ContinuousOn α (Icc a b)) {w₀ : ℂ} (hw : w₀ ∈ K') (h0 : α a = r w₀) :
    (∃ β : ℝ → ℂ,
        ContinuousOn β (Icc a b) ∧
          MapsTo β (Icc a b) D ∧ (∀ t ∈ Icc a b, r (β t) = α t) ∧ β a = w₀) ∨
      ∃ τ₁ τ₂,
        a ≤ τ₁ ∧
          τ₁ < τ₂ ∧
            τ₂ ≤ b ∧
              ∃ k : ℝ → ℂ,
                ContinuousOn k (Ioo τ₁ τ₂) ∧
                  (∀ t ∈ Ioo τ₁ τ₂, k t ∈ S h ∧ P (k t) = α t) ∧
                    Tendsto (fun t => (k t).im) (𝓝[>] τ₁) (𝓝 0) ∧
                      Tendsto (fun t => (k t).im) (𝓝[<] τ₂) (𝓝 h) :=
  by
  refine (lift_max F.d_open F.holo F.imm hab hα (F.sub hw) h0.symm).imp_right ?_
  rintro ⟨τ₂, ⟨h1, h2⟩, β, b1, b2, b3, b4, b5⟩
  obtain ⟨t₁, h3, h4⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' h1).1 (b5 K' F.cpt F.sub)
  have h3 : t₁ < τ₂ := h3
  set m := max a t₁ with hm
  have m1 : m < τ₂ := max_lt h1 h3
  have m2 : a ≤ m := le_max_left _ _
  have sm : Icc a m ⊆ Ico a τ₂ := fun t ht => ⟨ht.1, ht.2.trans_lt m1⟩
  have hZ : IsCompact (Icc a m ∩ β ⁻¹' K') :=
    isCompact_Icc.of_isClosed_subset
      ((b1.mono sm).preimage_isClosed_of_isClosed isClosed_Icc F.cpt.isClosed)
      inter_subset_left
  obtain ⟨τ₁, ⟨z1, z2⟩, z3⟩ :=
    hZ.exists_isGreatest ⟨a, ⟨le_rfl, m2⟩, by rw [mem_preimage, b4]; exact hw⟩
  have hτ : τ₁ < τ₂ := z1.2.trans_lt m1
  have sI : Ioo τ₁ τ₂ ⊆ Ico a τ₂ := fun t ht => ⟨z1.1.trans ht.1.le, ht.2⟩
  have hY : MapsTo β (Ioo τ₁ τ₂) (D \ K') := fun t ht =>
    ⟨b2 (sI ht), fun h5 => by
      by_cases h6 : t ≤ m
      · exact absurd (z3 ⟨⟨(sI ht).1, h6⟩, h5⟩) (not_le.2 ht.1)
      · exact h4 ⟨(le_max_right a t₁).trans_lt (not_le.1 h6), ht.2⟩ h5⟩
  have hl : Tendsto β (𝓝[>] τ₁) (𝓝 (β τ₁)) :=
    by
    refine (b1 τ₁ (sm z1)).mono_left (nhdsWithin_le_iff.2 ?_)
    filter_upwards [Ioo_mem_nhdsGT hτ] with t ht using sI ht
  obtain ⟨k, k1, k2, k3⟩ := start_low F.e_ac hτ (b1.mono sI) hY disjoint_sdiff_right z2 hl
  refine
    ⟨τ₁, τ₂, z1.1, hτ, h2, k, k1, fun t ht =>
      ⟨(k2 t ht).1, by rw [← F.e_lift _ (k2 t ht).1, (k2 t ht).2, b3 t (sI ht)]⟩, k3,
      tendsto_order.2 ⟨fun s hs => ?_, fun s hs => ?_⟩⟩
  · filter_upwards [b5 _ (Wr5.low_cpt F.cpt F.e_ac hs)
        (union_subset F.sub (by rintro _ ⟨z, hz, rfl⟩; exact (F.e_ac.maps hz.1).1)),
      Ioo_mem_nhdsLT hτ] with t h5 h6
    by_contra! h7
    exact h5 (.inr ⟨k t, ⟨(k2 t h6).1, h7⟩, (k2 t h6).2⟩)
  · filter_upwards [Ioo_mem_nhdsLT hτ] with t ht using (k2 t ht).1.2.trans hs

end MLC.Wy
