/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PwF
public import LeanPool.MandelbrotLocalConnectivity.QuadMapC
public import LeanPool.MandelbrotLocalConnectivity.WvH

/-!
# Families of arcs between intervals of the line, and their transfer

`notes-review/WaveBd-blueprint.md`, A1 and A2.

* `Pr h I J`: the curves of the strip `S h` from `I` to `J`; `om h u v`: the width of the arcs
  over `(u, v)` with both ends in one turn.
* `pair_mono`: **a holomorphic map of strips does not decrease the width of a pair of intervals**,
  also if it is not injective.
* `over_le`: **the arcs over `(u, v)` that make at most `2 ^ k` turns downstairs have width at
  most `om h' u v + 6 k`** (`DL-waves.md`, Lemma 2, with the transfer).
-/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal

namespace MLC.Wv
open MLC.Funnel MLC.CanonProof MLC.Pw MLC.Lc

/-! ## 1. Reversed curves -/

/-- the curve, read backwards -/
noncomputable def rev (c : Cv) : Cv where
  a := c.a
  b := c.b
  γ s := c.γ (c.a + c.b - s)
  γ' s := -c.γ' (c.a + c.b - s)
  X := (fun s => c.a + c.b - s) ⁻¹' c.X
  lt := c.lt
  cont := c.cont.comp (by fun_prop) fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  cnt := c.cnt.preimage (sub_right_injective)
  der s hs := by
    have h1 := c.der (c.a + c.b - s) ⟨⟨by linarith [hs.1.2], by linarith [hs.1.1]⟩, hs.2⟩
    simpa [Function.comp_def] using h1.scomp s ((hasDerivAt_id s).const_sub (c.a + c.b))

lemma rev_len (c : Cv) (ρ : ℂ → ℝ≥0∞) : (rev c).len ρ = c.len ρ :=
  by
  have h1 : MeasurePreserving (fun s : ℝ => c.a + c.b - s) volume volume :=
    Measure.measurePreserving_sub_left volume (c.a + c.b)
  have h2 : (fun s : ℝ => c.a + c.b - s) ⁻¹' Ioo c.a c.b = Ioo c.a c.b := by
    ext s; simp only [mem_preimage, mem_Ioo];
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  have h3 :=
    h1.setLIntegral_comp_preimage_emb (Homeomorph.subLeft (c.a + c.b)).measurableEmbedding
      (fun s => ρ (c.γ s) * ENNReal.ofReal ‖c.γ' s‖) (Ioo c.a c.b)
  rw [h2] at h3
  rw [Cv.len, Cv.len, ← h3]
  exact setLIntegral_congr_fun measurableSet_Ioo fun s _ => by simp [rev]

lemma pw_rev {Γ Γ' : Set Cv} (h : ∀ c ∈ Γ, rev c ∈ Γ') : pw Γ ≤ pw Γ' :=
  le_pw fun ρ hρ => pw_le ⟨hρ.1, fun c hc => (hρ.2 _ (h c hc)).trans (rev_len c ρ).le⟩

lemma rev_start {c : Cv} {l : Filter ℂ} (h : Tendsto c.γ (𝓝[<] c.b) l) :
    Tendsto (rev c).γ (𝓝[>] (rev c).a) l :=
  by
  refine h.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · exact
      (((continuous_const.sub continuous_id).tendsto' c.a c.b
            (add_sub_cancel_left _ _)).mono_left
        nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have : c.a < s := hs
    exact mem_Iio.2 (by linarith)

lemma rev_end {c : Cv} {l : Filter ℂ} (h : Tendsto c.γ (𝓝[>] c.a) l) :
    Tendsto (rev c).γ (𝓝[<] (rev c).b) l :=
  by
  refine h.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
  · exact
      (((continuous_const.sub continuous_id).tendsto' c.b c.a
            (add_sub_cancel_right _ _)).mono_left
        nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin] with s hs
    have : s < c.b := hs
    exact mem_Ioi.2 (by linarith)

lemma rev_in {c : Cv} {D : Set ℂ} (h : In c D) : In (rev c) D := by
  intro s hs
  change s ∈ Ioo c.a c.b at hs
  exact h _ ⟨by linarith only [hs.2], by linarith only [hs.1]⟩

/-! ## 2. Pairs of intervals -/

/-- the curves of the strip from `I` to `J` -/
def Pr (h : ℝ) (I J : Set ℝ) : Set Cv :=
  {c |
    In c (S h) ∧
      ∃ x ∈ I,
        ∃ y ∈ J, Tendsto c.γ (𝓝[>] c.a) (𝓝 (x : ℂ)) ∧ Tendsto c.γ (𝓝[<] c.b) (𝓝 (y : ℂ))}
/-- the width of the arcs over `(u, v)` with both ends in one turn -/
noncomputable def om (h u v : ℝ) : ℝ≥0∞ := pw (Pr h (Icc (v - 1) u) (Icc v (u + 1)))

/--
`χ` maps the strip `S h` to `S h'`, with the boundary values `β` on the lower line; not
necessarily injective
-/
structure Bm (χ : ℂ → ℂ) (h h' : ℝ) (β : ℝ ≃o ℝ) : Prop where
  pos : 0 < h
  pos' : 0 < h'
  hol : DifferentiableOn ℂ χ (S h)
  maps : MapsTo χ (S h) (S h')
  lim : ∀ x : ℝ, Tendsto χ (𝓝[S h] (x : ℂ)) (𝓝 (β x : ℂ))

lemma pr_mono {h : ℝ} {I J I' J' : Set ℝ} (h1 : I ⊆ I') (h2 : J ⊆ J') :
    pw (Pr h I J) ≤ pw (Pr h I' J') :=
  pw_mono fun _ ⟨hc, x, hx, y, hy, h3⟩ => ⟨hc, x, h1 hx, y, h2 hy, h3⟩

/-- the curves of the strip that end at one given point of the line have width 0 -/
lemma pt_zero (h x : ℝ) :
    pw
        {c |
          In c (S h) ∧
            (Tendsto c.γ (𝓝[>] c.a) (𝓝 (x : ℂ)) ∨ Tendsto c.γ (𝓝[<] c.b) (𝓝 (x : ℂ)))} =
      0 :=
  pw_eq_zero (cuspM_meas x) (cusp_area x) fun c hc =>
    cusp_len c
      (fun t ht e => by
        have := (hc.1 t ht).1; rw [e, ofReal_im] at this
        exact lt_irrefl _ this)
      hc.2

/-- the end points of the intervals do not matter -/
lemma pr_open {h s t u v : ℝ} :
    pw (Pr h (Icc s t) (Icc u v)) ≤ pw (Pr h (Ioo s t) (Ioo u v)) :=
  by
  set E : ℝ → Set Cv := fun x =>
    {c |
      In c (S h) ∧
        (Tendsto c.γ (𝓝[>] c.a) (𝓝 (x : ℂ)) ∨ Tendsto c.γ (𝓝[<] c.b) (𝓝 (x : ℂ)))} with
    hE
  have h1 :
    Pr h (Icc s t) (Icc u v) ⊆ Pr h (Ioo s t) (Ioo u v) ∪ ((E s ∪ E t) ∪ (E u ∪ E v)) :=
    by
    rintro c ⟨hc, x, hx, y, hy, h2, h3⟩
    rcases hx.1.eq_or_lt with rfl | hx1
    · exact .inr (.inl (.inl ⟨hc, .inl h2⟩))
    rcases hx.2.eq_or_lt with rfl | hx2
    · exact .inr (.inl (.inr ⟨hc, .inl h2⟩))
    rcases hy.1.eq_or_lt with rfl | hy1
    · exact .inr (.inr (.inl ⟨hc, .inr h3⟩))
    rcases hy.2.eq_or_lt with rfl | hy2
    · exact .inr (.inr (.inr ⟨hc, .inr h3⟩))
    exact .inl ⟨hc, x, ⟨hx1, hx2⟩, y, ⟨hy1, hy2⟩, h2, h3⟩
  have h0 : ∀ x, pw (E x) = 0 := pt_zero h
  have h2 : ∀ A B : Set Cv, pw A = 0 → pw B = 0 → pw (A ∪ B) = 0 := fun A B hA hB =>
    le_antisymm ((pw_union_le _ _).trans (by simp [hA, hB])) zero_le
  refine (pw_mono h1).trans ((pw_union_le _ _).trans ?_)
  rw [h2 _ _ (h2 _ _ (h0 _) (h0 _)) (h2 _ _ (h0 _) (h0 _)), add_zero]

lemma pr_fam (h : ℝ) (I J : Set ℝ) : Pr h I J = Fam (S h) (sideA h I) (sideB h id J) :=
  by
  ext c; constructor
  · rintro ⟨hc, x, hx, y, hy, h1, h2⟩
    exact
      ⟨hc,
        ⟨_, ⟨x, hx, rfl⟩,
          tendsto_nhdsWithin_iff.2
            ⟨h1, by filter_upwards [Ioo_mem_nhdsGT c.lt] with s hs using hc s hs⟩⟩,
        _, ⟨y, hy, rfl⟩,
        tendsto_sideB.2
          ⟨h2, by filter_upwards [Ioo_mem_nhdsLT c.lt] with s hs using hc s hs⟩⟩
  · rintro ⟨hc, ⟨_, ⟨x, hx, rfl⟩, h1⟩, _, ⟨y, hy, rfl⟩, h2⟩
    exact ⟨hc, x, hx, y, hy, (tendsto_nhdsWithin_iff.1 h1).1, (tendsto_sideB.1 h2).1⟩

/-- **A holomorphic map of strips does not decrease the width of a pair of intervals.** -/
theorem pair_mono {χ : ℂ → ℂ} {h h' : ℝ} {β : ℝ ≃o ℝ} (H : Bm χ h h' β) {s t u v : ℝ}
    (hst : s < t) (huv : u < v) :
    pw (Pr h (β ⁻¹' Icc s t) (β ⁻¹' Icc u v)) ≤ pw (Pr h' (Icc s t) (Icc u v)) :=
  by
  have e : ∀ s t, β ⁻¹' Icc s t = Icc (β.symm s) (β.symm t) := fun s t => by
    ext x
    simp only [mem_preimage, mem_Icc, β.symm_apply_le, β.le_symm_apply]
  have L : ∀ h, CanonProof.Lift id id h h id id := fun h =>
    ⟨differentiableOn_id, mapsTo_id _, differentiableOn_id, mapsTo_id _, fun _ _ => rfl,
      fun _ _ => rfl, fun _ _ => rfl⟩
  have key : ∀ {s t x : ℝ}, x ∈ Ioo (β.symm s) (β.symm t) → β x ∈ Ioo s t :=
    fun {s t x} hx => ⟨(β.symm_apply_lt).1 hx.1, (β.lt_symm_apply).1 hx.2⟩
  rw [e, e]
  refine pr_open.trans (le_trans ?_ (pr_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
  rw [pr_fam, pr_fam]
  exact
    side_mono MLC.QuadMap.quadMap H.pos H.pos H.pos' H.pos' (L h) (L h')
      (β.symm.strictMono hst) (β.symm.strictMono huv) hst huv H.hol H.maps (fun _ _ => rfl)
      (fun x hx => ⟨_, key hx, H.lim x⟩) fun x hx => ⟨_, key hx, H.lim x⟩

/-! ## 3. Arcs over an interval -/

lemma dyad (k : ℕ) {r : ℝ} (h1 : 1 < r) (h2 : r ≤ 2 ^ k) :
    ∃ i < k, 2 ^ i ≤ r ∧ r ≤ 2 ^ (i + 1) := by
  induction k with
  | zero => rw [pow_zero] at h2; linarith
  | succ k ih =>
    rcases le_total r (2 ^ k) with h | h
    · obtain ⟨i, hi, h3⟩ := ih h; exact ⟨i, by omega, h3⟩
    · exact ⟨k, by omega, h, h2⟩

/-- far arcs, for a pair of intervals -/
lemma far_pair {h r s t u v : ℝ} (hr : 0 < r) (hst : t = s + r) (hd : t + r ≤ u) :
    pw (Pr h (Icc s t) (Icc u v)) ≤ 3 :=
  by
  refine (pw_mono ?_).trans (far_arcs (h := h) (x₀ := s) hr)
  rintro c ⟨hc, x, hx, y, hy, h1, h2⟩
  exact
    ⟨hc, x, y, by rwa [← hst], fun z hz => by
      rw [← hst] at hz
      exact le_trans (by linarith [hz.2, hy.1]) (le_abs_self _), h1, h2⟩

lemma far_pair' {h r s t u v : ℝ} (hr : 0 < r) (huv : v = u + r) (hd : t + r ≤ u) :
    pw (Pr h (Icc s t) (Icc u v)) ≤ 3 :=
  by
  refine (pw_rev ?_).trans (far_arcs (h := h) (x₀ := u) hr)
  rintro c ⟨hc, x, hx, y, hy, h1, h2⟩
  exact
    ⟨rev_in hc, y, x, by rwa [← huv], fun z hz => by
      rw [← huv] at hz; rw [abs_sub_comm]
      exact le_trans (by linarith [hz.1, hx.2]) (le_abs_self _), rev_start h2, rev_end h1⟩

/-- **The arcs over `(u, v)` that make at most `2 ^ k` turns downstairs.** -/
theorem over_le {χ : ℂ → ℂ} {h h' : ℝ} {β : ℝ ≃o ℝ} (H : Bm χ h h' β) (k : ℕ) {u v : ℝ}
    (huv : u < v) (hvu : v < u + 1) :
    pw
        {c |
          In c (S h) ∧
            ∃ x y : ℝ,
              β x ≤ u ∧
                v ≤ β y ∧
                  β y ≤ β x + 2 ^ k ∧
                    Tendsto c.γ (𝓝[>] c.a) (𝓝 (x : ℂ)) ∧
                      Tendsto c.γ (𝓝[<] c.b) (𝓝 (y : ℂ))} ≤
      om h' u v + 6 * k :=
  by
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  let A : Fin k → Set Cv := fun i =>
    Pr h (β ⁻¹' Icc (v - 2 ^ (i.val + 1)) (v - 2 ^ i.val)) (β ⁻¹' Icc v (v + 2 ^ k))
  let B : Fin k → Set Cv := fun i =>
    Pr h (β ⁻¹' Icc (u - 2 ^ k) u) (β ⁻¹' Icc (u + 2 ^ i.val) (u + 2 ^ (i.val + 1)))
  have hA : ∀ i, pw (A i) ≤ 3 := fun i =>
    by
    have h2 : (0 : ℝ) < 2 ^ i.val := by positivity
    have h3 : (2 : ℝ) ^ (i.val + 1) = 2 * 2 ^ i.val := pow_succ' _ _
    exact
      (pair_mono H (by linarith) (by linarith)).trans
        (far_pair h2 (by linarith) (by linarith))
  have hB : ∀ i, pw (B i) ≤ 3 := fun i =>
    by
    have h2 : (0 : ℝ) < 2 ^ i.val := by positivity
    have h3 : (2 : ℝ) ^ (i.val + 1) = 2 * 2 ^ i.val := pow_succ' _ _
    exact
      (pair_mono H (by linarith) (by linarith)).trans
        (far_pair' h2 (by linarith) (by linarith))
  have h0 : pw (Pr h (β ⁻¹' Icc (v - 1) u) (β ⁻¹' Icc v (u + 1))) ≤ om h' u v :=
    pair_mono H (by linarith) (by linarith)
  have sum : ∀ G : Fin k → Set Cv, (∀ i, pw (G i) ≤ 3) → pw (⋃ i, G i) ≤ 3 * k :=
    fun G hG =>
    (w2 G).trans
      (by
        rw [tsum_fintype]
        exact (Finset.sum_le_sum fun i _ => hG i).trans (by simp [mul_comm]))
  refine
    (pw_mono (Γ' :=
          Pr h (β ⁻¹' Icc (v - 1) u) (β ⁻¹' Icc v (u + 1)) ∪ ((⋃ i, A i) ∪ ⋃ i, B i))
          ?_).trans
      ?_
  · rintro c ⟨hc, x, y, h1, h2, h3, h4, h5⟩
    by_cases hx : v - 1 ≤ β x
    · by_cases hy : β y ≤ u + 1
      · exact .inl ⟨hc, x, ⟨hx, h1⟩, y, ⟨h2, hy⟩, h4, h5⟩
      · obtain ⟨i, hi, i1, i2⟩ := dyad k (r := β y - u) (by linarith) (by linarith)
        exact
          .inr
            (.inr
              (mem_iUnion.2
                ⟨⟨i, hi⟩, hc, x, ⟨by linarith, h1⟩, y,
                  ⟨by simp only; linarith, by simp only; linarith⟩, h4, h5⟩))
    · obtain ⟨i, hi, i1, i2⟩ := dyad k (r := v - β x) (by linarith) (by linarith)
      exact
        .inr
          (.inl
            (mem_iUnion.2
              ⟨⟨i, hi⟩, hc, x, ⟨by simp only; linarith, by simp only; linarith⟩, y,
                ⟨h2, by linarith⟩, h4, h5⟩))
  · refine
      (pw_union_le _ _).trans
        (add_le_add h0
          ((pw_union_le _ _).trans
            ((add_le_add (sum A hA) (sum B hB)).trans (le_of_eq ?_))))
    ring

end MLC.Wv
