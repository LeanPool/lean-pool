/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.QuadMapB
public import LeanPool.MandelbrotLocalConnectivity.TwoCoords
public import LeanPool.MandelbrotLocalConnectivity.CanonD

/-!
# The conformal map of a quadrilateral (see `MLC/QuadMap.lean`)

`quadMap : CanonProof.QuadMap`, without hypotheses.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real

noncomputable section
namespace MLC.QuadMap
open MLC.Funnel MLC.Surf MLC.CanonProof

variable {c L T : ℝ} {z : ℂ}

/-- the rectangle -/
def R (L T : ℝ) : Set ℂ := Ioo (-L) L ×ℂ Ioo 0 T

/-! ## 6. Limits -/

/-- a filter along which `F` tends to a value off the lines `Re = ±L` lives on a compact set
-/
lemma cpt (hc : 0 < c) (B : Bd c L T) {l : Filter ℂ} (hl : Cl ∈ l) {w : ℂ}
    (hw : -L < w.re ∧ w.re < L) (h : Tendsto (F c) l (𝓝 w)) :
    ∃ K, IsCompact K ∧ K ⊆ Cl ∧ K ∈ l :=
  by
  obtain ⟨ε, hε, h1, h2⟩ : ∃ ε > 0, w.re + ε ≤ L - ε ∧ -L + ε ≤ w.re - ε :=
    ⟨min (L - w.re) (w.re + L) / 2, by
      have := lt_min (sub_pos.2 hw.2) (by linarith [hw.1] : 0 < w.re + L); linarith, by
      linarith [min_le_left (L - w.re) (w.re + L)], by
      linarith [min_le_right (L - w.re) (w.re + L)]⟩
  obtain ⟨X, hX⟩ := F_ends hc B.lim hε
  refine ⟨Icc (-X) X ×ℂ Icc 0 π, isCompact_Icc.reProdIm isCompact_Icc, fun z hz => hz.2, ?_⟩
  filter_upwards [hl, h (ball_mem_nhds w hε)] with z hz hb
  have h3 := (abs_re_le_norm _).trans_lt (mem_ball_iff_norm.1 hb)
  rw [sub_re, abs_lt] at h3
  refine ⟨⟨?_, ?_⟩, hz⟩
  · by_contra! hlt
    have h4 := (abs_re_le_norm _).trans_lt ((hX z hz).2 hlt.le)
    rw [add_re, ofReal_re, abs_lt] at h4
    linarith [h3.1, h4.2]
  · by_contra! hlt
    have h4 := (abs_re_le_norm _).trans_lt ((hX z hz).1 hlt.le)
    rw [sub_re, ofReal_re, abs_lt] at h4
    linarith [h3.2, h4.1]

lemma clust (hc : 0 < c) {l : Filter ℂ} (hl : Cl ∈ l) {w : ℂ} (h : Tendsto (F c) l (𝓝 w))
    (hz : z ∈ Cl) (hz' : ClusterPt z l) : F c z = w :=
  by
  have : NeBot (𝓝 z ⊓ l) := hz'
  have h1 : 𝓝 z ⊓ l ≤ 𝓝[Cl] z := inf_le_inf_left _ (le_principal_iff.2 hl)
  exact
    tendsto_nhds_unique ((F_cont hc z hz).tendsto.mono_left h1) (h.mono_left inf_le_right)

/--
if the boundary value has only one preimage in the closed strip, the filter converges to it
-/
lemma lim_of (hc : 0 < c) (B : Bd c L T) {l : Filter ℂ} [NeBot l] (hl : Cl ∈ l) {w : ℂ}
    (hw : -L < w.re ∧ w.re < L) (h : Tendsto (F c) l (𝓝 w))
    (hu : ∀ x ∈ Cl, ∀ y ∈ Cl, F c x = w → F c y = w → x = y) :
    ∃ z ∈ Cl, F c z = w ∧ l ≤ 𝓝 z :=
  by
  obtain ⟨K, hK, hKC, hKl⟩ := cpt hc B hl hw h
  obtain ⟨z, hz, hz'⟩ := hK.exists_clusterPt (le_principal_iff.2 hKl)
  have h1 := clust hc hl h (hKC hz) hz'
  exact
    ⟨z, hKC hz, h1,
      hK.le_nhds_of_unique_clusterPt hKl fun x hx hx' =>
        hu x (hKC hx) z (hKC hz) (clust hc hl h (hKC hx) hx') h1⟩

lemma eq_pt (z : ℂ) {y : ℝ} (h : z.im = y) : z = z.re + y * I := by rw [← h, re_add_im]

/-- the three positions of a point of the closed strip -/
lemma cases_Cl (hz : z ∈ Cl) : z = (z.re : ℂ) ∨ z ∈ S π ∨ z = z.re + π * I := by
  rcases hz.1.eq_or_lt with h | h
  · left; simpa using eq_pt z h.symm
  · rcases hz.2.eq_or_lt with h' | h'
    · exact .inr (.inr (eq_pt z h'))
    · exact .inr (.inl ⟨h, h'⟩)

/-- the upper line goes to the three other sides -/
lemma top_cases (B : Bd c L T) (x : ℝ) :
    0 < (u c x).im ∧ (x ∈ Ioo (-c) c ∧ (u c x).im = T ∨ (u c x).re = L ∨ (u c x).re = -L) :=
  by
  rcases le_or_gt x (-c) with h | h
  · exact ⟨(B.left x h).2.1, .inr (.inr (B.left x h).1)⟩
  · rcases le_or_gt c x with h' | h'
    · exact ⟨(B.right x h').2.1, .inr (.inl (B.right x h').1)⟩
    · have := B.mid x ⟨h.le, h'.le⟩
      exact ⟨this ▸ B.T_pos, .inl ⟨⟨h, h'⟩, this⟩⟩

/-- points over the open lower side -/
lemma over_bot (hc : 0 < c) (B : Bd c L T) (hz : z ∈ Cl) (h : (F c z).im = 0) : z = (z.re : ℂ) := by
  rcases cases_Cl hz with h1 | h1 | h1
  · exact h1
  · exact absurd h (B.inside hc h1).2.1.ne'
  · have h2 := (top_cases B z.re).1
    rw [u, ← h1, h] at h2
    exact absurd h2 (lt_irrefl _)

/-- points over the open upper side -/
lemma over_top (hc : 0 < c) (B : Bd c L T) (hz : z ∈ Cl) (h : (F c z).im = T)
    (hw : -L < (F c z).re ∧ (F c z).re < L) : z = z.re + π * I ∧ z.re ∈ Ioo (-c) c :=
  by
  rcases cases_Cl hz with h1 | h1 | h1
  · rw [h1, F_real] at h
    exact absurd h B.T_pos.ne
  · exact absurd h (B.inside hc h1).2.2.ne
  · have h2 := (top_cases B z.re).2
    rw [u, ← h1] at h2
    rcases h2 with h2 | h2 | h2
    · exact ⟨h1, h2.1⟩
    · exact absurd h2 hw.2.ne
    · exact absurd h2 hw.1.ne'

/-! ## 7. The inverse -/

lemma F_surj (hc : 0 < c) (B : Bd c L T) : F c '' S π = R L T :=
  by
  have hsub : F c '' S π ⊆ R L T := by rintro _ ⟨z, hz, rfl⟩; exact B.inside hc hz
  have hd : DifferentiableOn ℂ (F c) (S π) := fun z hz =>
    (F_deriv (S_sub_Dd hz)).differentiableAt.differentiableWithinAt
  have hpre : IsPreconnected (R L T) :=
    (((convex_Ioo (-L) L).linear_preimage reLm).inter
        ((convex_Ioo 0 T).linear_preimage imLm)).isPreconnected
  have ho : IsOpen (F c '' S π) :=
    by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z, hz, rfl⟩
    have hs : HasStrictDerivAt (F c) (G c z) z :=
      by
      have h1 := (hd.analyticAt ((isOpen_S π).mem_nhds hz)).hasStrictDerivAt
      rwa [(F_deriv (S_sub_Dd hz)).deriv] at h1
    have h0 : G c z ≠ 0 := fun h => by
      have := G_re_pos (c := c) (S_sub_Dd hz)
      rw [h] at this
      exact lt_irrefl _ this
    rw [← hs.map_nhds_eq h0]
    exact image_mem_map ((isOpen_S π).mem_nhds hz)
  have hne : (R L T ∩ F c '' S π).Nonempty :=
    by
    have h1 : ((0 : ℝ) + (π / 2 : ℝ) * I : ℂ) ∈ S π :=
      by
        constructor <;> rw [(pt _ _).2] <;> linarith [Real.pi_pos]
    exact ⟨_, hsub (mem_image_of_mem _ h1), mem_image_of_mem _ h1⟩
  refine hsub.antisymm (hpre.subset_of_closure_inter_subset ho hne ?_)
  rintro w ⟨hw, hwR⟩
  obtain ⟨x, hx, hxw⟩ := mem_closure_iff_seq_limit.1 hw
  choose y hy hyx using hx
  have hl : Cl ∈ map y atTop := mem_map.2 (Eventually.of_forall fun n => S_sub_Cl (hy n))
  have ht : Tendsto (F c) (map y atTop) (𝓝 w) := by
    rw [tendsto_map'_iff]
    exact hxw.congr fun n => (hyx n).symm
  obtain ⟨K, hK, hKC, hKl⟩ := cpt hc B hl hwR.1 ht
  obtain ⟨z, hz, hz'⟩ := hK.exists_clusterPt (le_principal_iff.2 hKl)
  have h1 := clust hc hl ht (hKC hz) hz'
  rcases cases_Cl (hKC hz) with h2 | h2 | h2
  · have h3 : (F c z).im = 0 := by rw [h2]; exact F_real c _
    exact absurd (h1 ▸ h3) hwR.2.1.ne'
  · exact ⟨z, h2, h1⟩
  · have h3 := (top_cases B z.re).2
    rw [u, ← h2, h1] at h3
    rcases h3 with h3 | h3 | h3
    · exact absurd h3.2 hwR.2.2.ne
    · exact absurd h3 hwR.1.2.ne
    · exact absurd h3 hwR.1.1.ne'

/-- the inverse with its limits on the two horizontal sides -/
structure Inv (c L T : ℝ) (E : ℂ → ℂ) : Prop where
  d : DifferentiableOn ℂ E (R L T)
  m : MapsTo E (R L T) (S π)
  r : ∀ w ∈ R L T, F c (E w) = w
  l : ∀ z ∈ S π, E (F c z) = z
  lo :
    ∀ {l : Filter ℝ} [NeBot l] {p : ℝ → ℂ} {s : ℝ},
      (∀ᶠ y in l, p y ∈ R L T) →
        s ∈ Ioo (-L) L →
          Tendsto p l (𝓝 (s : ℂ)) → ∃ x : ℝ, Tendsto (fun y => E (p y)) l (𝓝 (x : ℂ))
  hi :
    ∀ {l : Filter ℝ} [NeBot l] {p : ℝ → ℂ} {s : ℝ},
      (∀ᶠ y in l, p y ∈ R L T) →
        s ∈ Ioo (-L) L →
          Tendsto p l (𝓝 (s + T * I : ℂ)) →
            ∃ x ∈ Ioo (-c) c, Tendsto (fun y => E (p y)) l (𝓝 (x + π * I : ℂ))

lemma exists_inv (hc : 0 < c) (B : Bd c L T) : ∃ E, Inv c L T E :=
  by
  have hd : DifferentiableOn ℂ (F c) (S π) := fun z hz =>
    (F_deriv (S_sub_Dd hz)).differentiableAt.differentiableWithinAt
  have hi : InjOn (F c) (S π) := (F_inj c).mono S_sub_Dd
  obtain ⟨h1, h2⟩ := Two.inv_holo (isOpen_S π) hd hi
  rw [F_surj hc B] at h1 h2
  generalize hE : invFunOn (F c) (S π) = E at h1 h2
  have hEl : ∀ z ∈ S π, E (F c z) = z := fun z hz => hE ▸ hi.leftInvOn_invFunOn hz
  have key :
    ∀ {l : Filter ℝ} {p : ℝ → ℂ} {w : ℂ},
      (∀ᶠ y in l, p y ∈ R L T) →
        Tendsto p l (𝓝 w) →
          Cl ∈ map (fun y => E (p y)) l ∧ Tendsto (F c) (map (fun y => E (p y)) l) (𝓝 w) :=
    fun {l p w} hp ht => by
    refine ⟨?_, ?_⟩
    · exact mem_map.2 (hp.mono fun y hy => S_sub_Cl (h1 _ hy).1)
    · rw [tendsto_map'_iff]
      refine ht.congr' ?_
      filter_upwards [hp] with y hy using (h1 _ hy).2.symm
  refine ⟨E, h2, fun w hw => (h1 w hw).1, fun w hw => (h1 w hw).2, hEl, ?_, ?_⟩
  · intro l _ p s hp hs ht
    obtain ⟨k1, k2⟩ := key hp ht
    obtain ⟨z, hz, hzw, hlz⟩ :=
      lim_of hc B k1 (by rw [ofReal_re]; exact hs) k2 fun x hx y hy ex ey =>
        by
        have e1 := over_bot hc B hx (by rw [ex, ofReal_im])
        have e2 := over_bot hc B hy (by rw [ey, ofReal_im])
        rw [e1, e2]
        rw [e1] at ex
        rw [e2] at ey
        exact
          congrArg ofReal
            ((re_mono0 c).injective (a₁ := x.re) (a₂ := y.re) (by rw [ex, ey]))
    exact ⟨z.re, by rw [← over_bot hc B hz (by rw [hzw, ofReal_im])]; exact hlz⟩
  · intro l _ p s hp hs ht
    obtain ⟨k1, k2⟩ := key hp ht
    have hst := pt s T
    have ov : ∀ x ∈ Cl, F c x = s + T * I → x = x.re + π * I ∧ x.re ∈ Ioo (-c) c :=
      fun x hx ex => over_top hc B hx (by rw [ex, hst.2]) (by rw [ex, hst.1]; exact hs)
    obtain ⟨z, hz, hzw, hlz⟩ :=
      lim_of hc B k1 (by rw [hst.1]; exact hs) k2 fun x hx y hy ex ey =>
        by
        obtain ⟨e1, i1⟩ := ov x hx ex
        obtain ⟨e2, i2⟩ := ov y hy ey
        rw [e1] at ex
        rw [e2] at ey
        rw [e1, e2,
          B.mono.injOn (Ioo_subset_Icc_self i1) (Ioo_subset_Icc_self i2)
            (by dsimp only [u]; rw [ex, ey])]
    obtain ⟨e1, i1⟩ := ov z hz hzw
    exact ⟨z.re, i1, by rw [← e1]; exact hlz⟩

/-! ## 8. The scaling -/

lemma scale (k m : ℝ) (z : ℂ) :
    ((k : ℂ) * (z - m)).re = k * (z.re - m) ∧ ((k : ℂ) * (z - m)).im = k * z.im := by simp

lemma unscale (k m : ℝ) (z : ℂ) :
    ((k : ℂ) * z + m).re = k * z.re + m ∧ ((k : ℂ) * z + m).im = k * z.im := by simp

lemma norml (L T : ℝ) (w : ℂ) :
    ((w + L) / T).re = (w.re + L) / T ∧ ((w + L) / T).im = w.im / T := by
  rw [div_ofReal_re, div_ofReal_im]; simp

lemma unnorml (L T : ℝ) (w : ℂ) :
    ((T : ℂ) * w - L).re = T * w.re - L ∧ ((T : ℂ) * w - L).im = T * w.im := by simp

/-- **The conformal map of a quadrilateral**: `CanonProof.QuadMap` holds. -/
theorem quadMap : QuadMap := by
  intro h a b hh hab
  obtain ⟨k, hk⟩ : ∃ k, k = π / h := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (a + b) / 2 := ⟨_, rfl⟩
  obtain ⟨c, hcd⟩ : ∃ c, c = k * ((b - a) / 2) := ⟨_, rfl⟩
  have k0 : 0 < k := hk ▸ div_pos Real.pi_pos hh
  have kh : k * h = π := by rw [hk]; field_simp
  have kh' : k⁻¹ * π = h := by rw [← kh]; field_simp
  have hc : 0 < c := hcd ▸ mul_pos k0 (by linarith)
  obtain ⟨L, T, B⟩ := exists_bd hc
  obtain ⟨E, V⟩ := exists_inv hc B
  have T0 := B.T_pos
  have T0' : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 T0.ne'
  have k0' : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 k0.ne'
  have sS : ∀ z ∈ S h, (k : ℂ) * (z - m) ∈ S π := fun z hz =>
    ⟨by rw [(scale k m z).2]; exact mul_pos k0 hz.1,
      by rw [(scale k m z).2, ← kh]; exact mul_lt_mul_of_pos_left hz.2 k0⟩
  have sR : ∀ w ∈ Bx (2 * L / T), (T : ℂ) * w - L ∈ R L T := fun w hw =>
    by
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hw
    rw [lt_div_iff₀ T0] at a2
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [(unnorml L T w).1]; nlinarith
    · rw [(unnorml L T w).1]; linarith
    · rw [(unnorml L T w).2]; positivity
    · rw [(unnorml L T w).2]; nlinarith
  have sB : ∀ w ∈ R L T, (w + L) / T ∈ Bx (2 * L / T) := fun w hw =>
    by
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hw
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [(norml L T w).1]; exact div_pos (by linarith) T0
    · rw [(norml L T w).1]; exact div_lt_div_of_pos_right (by linarith) T0
    · rw [(norml L T w).2]; exact div_pos a3 T0
    · rw [(norml L T w).2]; exact (div_lt_one T0).2 a4
  have sI : ∀ w ∈ S π, ((k⁻¹ : ℝ) : ℂ) * w + m ∈ S h := fun w hw =>
    ⟨by rw [(unscale _ m w).2]; exact mul_pos (inv_pos.2 k0) hw.1, by
      rw [(unscale _ m w).2, ← kh']; exact mul_lt_mul_of_pos_left hw.2 (inv_pos.2 k0)⟩
  have e1 : ∀ w : ℂ, (k : ℂ) * (((k⁻¹ : ℝ) : ℂ) * w + m - m) = w := fun w => by
    push_cast
    field_simp
    ring
  have e2 : ∀ z : ℂ, ((k⁻¹ : ℝ) : ℂ) * ((k : ℂ) * (z - m)) + m = z := fun z => by
    push_cast
    field_simp
    ring
  have e3 : ∀ w : ℂ, ((T : ℂ) * w - L + L) / T = w := fun w => by field_simp; ring
  have e4 : ∀ w : ℂ, (T : ℂ) * ((w + L) / T) - L = w := fun w => by
    field_simp
    ring
      -- boundary values of `Ψ`
  have bd :
    ∀ p : ℂ,
      (k : ℂ) * (p - m) ∈ Cl →
        Tendsto (fun z => F c (k * (z - m))) (𝓝[S h] p) (𝓝 (F c (k * (p - m)))) :=
    fun p hp =>
    by
    refine (F_cont hc _ hp).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact (Continuous.tendsto (by fun_prop) p).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz using S_sub_Cl (sS z hz)
  have tp : ∀ v : ℝ, (k : ℂ) * ((v : ℂ) + h * I - m) = ((k * (v - m) : ℝ) : ℂ) + π * I :=
    fun v => by rw [← kh]; push_cast; ring
  have bt :
    ∀ v : ℝ,
      Tendsto (fun z => F c (k * (z - m))) (𝓝[S h] ((v : ℂ) + h * I))
        (𝓝 (u c (k * (v - m)))) :=
    fun v =>
    by
    have := bd (v + h * I) (by rw [tp]; exact pt_Cl ⟨Real.pi_pos.le, le_rfl⟩)
    rwa [tp] at this
  have re' :
    ∀ {l : Filter ℂ} {f : ℂ → ℂ} {w : ℂ},
      Tendsto f l (𝓝 w) → Tendsto (fun z => ((f z + L) / T).re) l (𝓝 ((w.re + L) / T)) :=
    fun {l f w} ht => by
      simp only [(norml L T _).1]
      exact (((continuous_re.tendsto w).comp ht).add_const L).div_const T
  have im' :
    ∀ {l : Filter ℂ} {f : ℂ → ℂ} {w : ℂ},
      Tendsto f l (𝓝 w) → Tendsto (fun z => ((f z + L) / T).im) l (𝓝 (w.im / T)) :=
    fun {l f w} ht => by
      simp only [(norml L T _).2]
      exact ((continuous_im.tendsto w).comp ht).div_const T
  have un :
    ∀ {l : Filter ℝ} {f : ℝ → ℂ} {w : ℂ},
      Tendsto f l (𝓝 w) →
        Tendsto (fun y => ((k⁻¹ : ℝ) : ℂ) * f y + m) l (𝓝 (((k⁻¹ : ℝ) : ℂ) * w + m)) :=
    fun {l f w} ht => (ht.const_mul _).add_const _
  have xs : ∀ x ∈ Ioo 0 (2 * L / T), T * x - L ∈ Ioo (-L) L := fun x hx =>
    by
    have := (lt_div_iff₀ T0).1 hx.2
    exact ⟨by nlinarith [mul_pos T0 hx.1], by linarith⟩
  have pl :
    ∀ x y₀ : ℝ,
      ∀ s : Set ℝ,
        Tendsto (fun y : ℝ => (T : ℂ) * (x + y * I) - L) (𝓝[s] y₀)
          (𝓝 ((T : ℂ) * (x + y₀ * I) - L)) :=
    fun x y₀ s => (Continuous.tendsto (by fun_prop) y₀).mono_left nhdsWithin_le_nhds
  refine
    ⟨2 * L / T, fun w => ((k⁻¹ : ℝ) : ℂ) * E (T * w - L) + m, fun z =>
      (F c (k * (z - m)) + L) / T, ?_⟩
  constructor
  · exact div_pos (by linarith [B.L_pos]) T0
  · exact ((V.d.comp (by fun_prop) sR).const_mul _).add_const _
  · refine DifferentiableOn.div_const (DifferentiableOn.add_const _ ?_) _
    have hd : DifferentiableOn ℂ (F c) (S π) := fun z hz =>
      (F_deriv (S_sub_Dd hz)).differentiableAt.differentiableWithinAt
    exact hd.comp (by fun_prop) sS
  · exact fun w hw => sI _ (V.m (sR w hw))
  · exact fun z hz => sB _ (B.inside hc (sS z hz))
  · intro w hw
    rw [e1, V.r _ (sR w hw), e3]
  · intro z hz
    rw [e4, V.l _ (sS z hz), e2]
  · intro x hx
    have h1 : (T : ℂ) * (x + (0 : ℝ) * I) - L = ((T * x - L : ℝ) : ℂ) := by push_cast; ring
    have h2 := pl x 0 (Ioi 0)
    rw [h1] at h2
    obtain ⟨v, hv⟩ := V.lo ((pt_ev hx).1.mono fun y hy => sR _ hy) (xs x hx) h2
    exact ⟨k⁻¹ * v + m, by have := un hv; push_cast at this ⊢; exact this⟩
  · intro x hx
    have h1 : (T : ℂ) * (x + (1 : ℝ) * I) - L = ((T * x - L : ℝ) : ℂ) + T * I := by
      push_cast; ring
    have h2 := pl x 1 (Iio 1)
    rw [h1] at h2
    obtain ⟨v, ⟨v1, v2⟩, hv⟩ := V.hi ((pt_ev hx).2.mono fun y hy => sR _ hy) (xs x hx) h2
    have q1 : k⁻¹ * c = (b - a) / 2 := by rw [hcd]; field_simp
    have q2 := mul_lt_mul_of_pos_left v1 (inv_pos.2 k0)
    have q3 := mul_lt_mul_of_pos_left v2 (inv_pos.2 k0)
    rw [mul_neg, q1] at q2
    rw [q1] at q3
    refine ⟨k⁻¹ * v + m, ⟨by linarith, by linarith⟩, ?_⟩
    have h3 : ((k⁻¹ * v + m : ℝ) : ℂ) + h * I = ((k⁻¹ : ℝ) : ℂ) * (v + π * I) + m := by
      rw [← kh']; push_cast; ring
    rw [h3]; exact un hv
  · intro v
    have h1 : (k : ℂ) * ((v : ℂ) - m) = ((k * (v - m) : ℝ) : ℂ) := by push_cast; ring
    have h2 :=
      im'
        (bd v
          (by rw [h1]; exact ⟨by rw [ofReal_im], by rw [ofReal_im]; exact Real.pi_pos.le⟩))
    rwa [h1, F_real, zero_div] at h2
  · intro v hv
    have h2 := im' (bt v)
    rwa [B.mid _ ⟨by rw [hcd]; nlinarith [hv.1], by rw [hcd]; nlinarith [hv.2]⟩,
      div_self T0.ne'] at h2
  · intro v hv
    have h2 := re' (bt v)
    rwa [(B.left _ (by rw [hcd]; nlinarith)).1, neg_add_cancel, zero_div] at h2
  · intro v hv
    have h2 := re' (bt v)
    rwa [(B.right _ (by rw [hcd]; nlinarith)).1, ← two_mul] at h2

end MLC.QuadMap
