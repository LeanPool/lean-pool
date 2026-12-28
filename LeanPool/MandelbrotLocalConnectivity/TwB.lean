/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.TwA
public import LeanPool.MandelbrotLocalConnectivity.PwD

/-!
# The lifts of an immersion to the annular covers

`notes-review/AL-blueprint-A.md`, package B4. `g : U' → U` is an immersion as in `Tw.Imm`, `P'`
and `P` are the annular covers of `U' ∖ ⋃ K' i` at `K' i` and of `U ∖ ⋃ K i` at `K i`, on the
strips `S h'`, `S h`.

* `Bd J m h b`: `J : S m → S h` is holomorphic with `J (z + 1) = J z + 1`, and has the boundary
  values `b` on the lower line, an increasing bijection of `ℝ`.
* `exists_bd`: such a `b` exists for each `J` that is low at the lower line (`Funnel.Hol`), by
  reflection.
* `Imm.exists_lift`: **`g ∘ P' = P ∘ J` with a `J` of this kind.** `Imm.height`: `h' ≤ h`, that is
  `W_i(U) ≤ W_i(U')`.
* `Imm.exists_change`: a change of the covers upstairs induces one downstairs.
* `side_le`: **(G1.3) for the tower**: the side class `(b⁻¹ I, b⁻¹ J)` upstairs has at most the
  width of `(I, J)`. The marks upstairs are BY DEFINITION the preimages under `b` of those
  downstairs; so nothing has to be shown
  about where marks go.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function
open scoped Real

namespace MLC.Tw
open MLC.CanonProof MLC.CoverFacts MLC.Funnel

/-- `J` lifts a map of cylinders of degree one, with boundary values `b` at the lower line -/
structure Bd (J : ℂ → ℂ) (m h : ℝ) (b : ℝ ≃o ℝ) : Prop where
  hol : Hol J m h
  per : ∀ x, b (x + 1) = b x + 1
  lim : ∀ x : ℝ, Tendsto J (𝓝[S m] (x : ℂ)) (𝓝 (b x : ℂ))

theorem exists_bd {J : ℂ → ℂ} {m h : ℝ} (hm : 0 < m) (H : Hol J m h) : ∃ b, Bd J m h b :=
  by
  have hπ := Real.pi_pos
  obtain ⟨G, L, hG⟩ := (H.half (x₀ := m / 2) (by positivity) (by linarith)).exists_lift
  have hdiff : ∀ s : ℂ, -(m / 2) < s.re → s.re < m → DifferentiableAt ℂ G s :=
    fun s h1 h2 =>
    L.diffAt h1
      (by linarith)
        -- the boundary map
  let B : ℝ → ℝ := fun x => -(2 * π)⁻¹ * (G (((-x : ℝ) : ℂ) * I)).im
  have e : ∀ z ∈ S m, J z = -(2 * π * I)⁻¹ * G (-I * z) := fun z hz =>
    by
    have h1 : I * (-I * z) = z := by linear_combination (-z) * I_mul_I
    have h2 := hG (-I * z) (by simpa using hz.1)
    simp only [h1] at h2
    rw [h2]; field_simp
  have eB : ∀ x : ℝ, -(2 * π * I)⁻¹ * G (-I * x) = (B x : ℂ) := fun x =>
    by
    have h1 : (-I * x : ℂ) = ((-x : ℝ) : ℂ) * I := by push_cast; ring
    have h2 : (G (((-x : ℝ) : ℂ) * I)).re = 0 := L.re_zero _ (by simp)
    have h3 : G (((-x : ℝ) : ℂ) * I) = (G (((-x : ℝ) : ℂ) * I)).im * I :=
      by
      conv_lhs => rw [← re_add_im (G _), h2]
      simp
    rw [h1, h3]
    simp only [B]
    push_cast
    field_simp
  have lim : ∀ x : ℝ, Tendsto J (𝓝[S m] (x : ℂ)) (𝓝 (B x : ℂ)) := fun x =>
    by
    have hreal : (-I * (x : ℂ)).re = 0 := by simp
    have h1 : ContinuousAt (fun z : ℂ => -(2 * π * I)⁻¹ * G (-I * z)) x :=
      ((hdiff (-I * x) (by rw [hreal]; linarith) (by rwa [hreal])).continuousAt.comp
              (by fun_prop : ContinuousAt (fun z : ℂ => -I * z) x)).const_mul
          _ |>.congr
        (by rfl)
    have h2 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := S m))
    rw [eB] at h2
    exact h2.congr' (by filter_upwards [self_mem_nhdsWithin] with z hz using (e z hz).symm)
  have hd : ∀ x : ℝ, HasDerivAt B ((2 * π)⁻¹ * (deriv G (((-x : ℝ) : ℂ) * I)).re) x :=
    fun x =>
    by
    have h1 :
      HasDerivAt B (-(2 * π)⁻¹ * ((-1 : ℝ) • (deriv G (((-x : ℝ) : ℂ) * I)).re)) x :=
      ((L.hasDerivAt_im (-x)).scomp x (hasDerivAt_neg x)).const_mul (-(2 * π)⁻¹)
    convert h1 using 1; rw [smul_eq_mul]; ring
  have hpos : ∀ x : ℝ, 0 < (2 * π)⁻¹ * (deriv G (((-x : ℝ) : ℂ) * I)).re := fun x =>
    by
    have := (L.deriv_bounds (-x)).1
    exact mul_pos (by positivity) (lt_of_lt_of_le (by positivity) this)
  have hmono : StrictMono B := strictMono_of_hasDerivAt_pos hd hpos
  have hcont : Continuous B := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hper : ∀ x, B (x + 1) = B x + 1 := fun x =>
    by
    have hreal : (((-(x + 1) : ℝ) : ℂ) * I).re = 0 := by simp
    have h1 := L.period (((-(x + 1) : ℝ) : ℂ) * I) (by rw [hreal]; linarith)
      (by rw [hreal]; linarith only [hm])
    rw [show ((-(x + 1) : ℝ) : ℂ) * I + (1 : ℝ) * I = ((-x : ℝ) : ℂ) * I by push_cast; ring] at h1
    simp only [B]; rw [h1]; simp; field_simp; ring
  have hint : ∀ (n : ℕ) (x : ℝ), B (x + n) = B x + n := fun n x => by
    induction n with
    | zero => simp
    | succ n ih => push_cast; rw [← add_assoc, hper, ih]; ring
  have hsurj : Surjective B :=
    hcont.surjective
      (tendsto_atTop.2 fun M =>
        by
        obtain ⟨n, hn⟩ := exists_nat_ge (M - B 0)
        filter_upwards [eventually_ge_atTop ((0 : ℝ) + n)] with x hx
        have := hmono.monotone hx; rw [hint] at this; linarith)
      (tendsto_atBot.2 fun M =>
        by
        obtain ⟨n, hn⟩ := exists_nat_ge (B 0 - M)
        filter_upwards [eventually_le_atBot (-(n : ℝ))] with x hx
        have h1 := hmono.monotone hx
        have h2 := hint n (-n)
        rw [neg_add_cancel] at h2; linarith)
  exact ⟨StrictMono.orderIsoOfSurjective B hmono hsurj, H, hper, lim⟩

/-! ## 1. The lift -/
section
variable {ι : Type*} {U U' : Set ℂ} {K K' : ι → Set ℂ} {g : ℂ → ℂ}

lemma Imm.off (A : Imm U' K' U K g) {z : ℂ} (hz : z ∈ U' \ ⋃ i, K' i) : g z ∈ U \ ⋃ i, K i := by
  refine ⟨A.maps hz.1, fun h => hz.2 ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 h
  exact mem_iUnion.2 ⟨i, A.pre i ▸ ⟨hz.1, hi⟩⟩

/-- **The lift of `g` to the annular covers at `K' i`, `K i`.** -/
theorem Imm.exists_lift (A : Imm U' K' U K g) {i : ι} {P P' : ℂ → ℂ} {h h' : ℝ}
    (hP' : AC (K' i) (U' \ ⋃ j, K' j) P' h') (hP : AC (K i) (U \ ⋃ j, K j) P h) :
    ∃ J b, Bd J h' h b ∧ ∀ z ∈ S h', P (J z) = g (P' z) :=
  by
  obtain ⟨O, o1, o2, o3, o4⟩ := A.near i
  have hm := hP'.h_pos
  have hc : ContinuousOn g U' := A.holo.continuousOn
  have hgo : ∀ V ⊆ O, IsOpen V → IsOpen (g '' V) := fun V hV ho =>
    isOpen_iff_mem_nhds.2
      (by
        rintro _ ⟨z, hz, rfl⟩
        have h1 := (A.holo.mono o3).analyticAt (o1.mem_nhds (hV hz))
        rw [← h1.hasStrictDerivAt.map_nhds_eq (A.imm z (o3 (hV hz)))];
        exact image_mem_map (ho.mem_nhds hz))
  have hE : DifferentiableOn ℂ (fun z => g (P' z)) (S h') :=
    A.holo.comp hP'.diff fun z hz => (hP'.maps hz).1
  obtain ⟨J, J1, J2⟩ :=
    hP.lift_LM (disjoint_left.2 fun x hx h => h.2 (mem_iUnion.2 ⟨i, hx⟩)) hm (E := fun z =>
      g (P' z)) hE.continuousOn (fun z hz => A.off (hP'.maps hz))
      (fun z hz => by simp only [hP'.period z hz])
      (fun V hV hKV =>
        by
        obtain ⟨ε, h1, h2⟩ :=
          hP'.low (O ∩ g ⁻¹' V) ((hc.mono o3).isOpen_inter_preimage o1 hV) fun z hz =>
            ⟨o2 hz, hKV (A.img i ▸ mem_image_of_mem _ hz)⟩
        exact ⟨ε, h1, fun z hz h3 => (h2 z hz h3).2⟩)
      (by
        obtain ⟨ε, h1, h2⟩ := hP'.inj
        obtain ⟨δ, h3, h4⟩ := hP'.low O o1 o2
        exact
          ⟨min ε δ, lt_min h1 h3, fun z hz w hw k1 k2 k3 =>
            h2 z hz w hw (k1.trans_le (min_le_left _ _)) (k2.trans_le (min_le_left _ _))
              (o4 (h4 z hz (k1.trans_le (min_le_right _ _)))
                (h4 w hw (k2.trans_le (min_le_right _ _))) k3)⟩)
      (fun t ht => by
        obtain ⟨V, h1, h2, h3⟩ := hP'.onto t ht
        refine ⟨g '' (V ∩ O), hgo _ inter_subset_right (h1.inter o1), fun x hx => ?_, ?_⟩
        · rw [← A.img i] at hx; obtain ⟨z, hz, rfl⟩ := hx; exact ⟨z, ⟨h2 hz, o2 hz⟩, rfl⟩
        · rintro _ ⟨z, hz, rfl⟩ h4
          obtain ⟨w, hw, hw', rfl⟩ := h3 z hz.1 fun h => h4 (A.img i ▸ mem_image_of_mem _ h)
          exact ⟨w, hw, hw', rfl⟩)
      ⟨1, one_pos, hE.mono inter_subset_left⟩
  have hJ : DifferentiableOn ℂ J (S h') := hP.lift_diff (isOpen_S h') hE J1.cont J1.maps J2
  obtain ⟨b, hb⟩ := exists_bd hm (J := J) (h := h) ⟨hJ, J1.period, J1.maps, J1.lower⟩
  exact ⟨J, b, hb, J2⟩

/-- **The local widths increase under the immersion**: `1 / h ≤ 1 / h'`. -/
theorem Imm.height (A : Imm U' K' U K g) {i : ι} {P P' : ℂ → ℂ} {h h' : ℝ}
    (hP' : AC (K' i) (U' \ ⋃ j, K' j) P' h') (hP : AC (K i) (U \ ⋃ j, K j) P h) : h' ≤ h :=
  by
  obtain ⟨J, b, hb, -⟩ := A.exists_lift hP' hP
  exact Height.le_of_hol hP'.h_pos hb.hol

/-- comparison of two annular covers of one domain -/
lemma ac_lift {Y K₁ K₂ : Set ℂ} {P₁ P₂ : ℂ → ℂ} {h₁ h₂ : ℝ} (A : AC K₁ Y P₁ h₁)
    (B : AC K₂ Y P₂ h₂) {z w : ℂ} (hz : z ∈ S h₁) (hw : w ∈ S h₂) (he : P₁ z = P₂ w) :
    ∃ T T', Lift P₁ P₂ h₁ h₂ T T' ∧ T z = w :=
  by
  obtain ⟨T, t1, t2, t3, t4⟩ :=
    B.lift _ (convex_S h₁) P₁ A.diff.continuousOn A.maps z hz w hw he.symm
  obtain ⟨T', s1, s2, s3, s4⟩ :=
    A.lift _ (convex_S h₂) P₂ B.diff.continuousOn B.maps w hw z hz he
  refine
    ⟨T, T',
      ⟨B.lift_diff (isOpen_S _) A.diff t1 t2 t3, t2,
        A.lift_diff (isOpen_S _) B.diff s1 s2 s3, s2, ?_, ?_, t3⟩,
      t4⟩
  · exact
      A.uniq (convex_S h₁).isPreconnected (s1.comp t1 t2) continuousOn_id (s2.comp t2)
        (fun x hx => by rw [s3 _ (t2 hx), t3 x hx]) hz (by rw [t4, s4])
  · exact
      B.uniq (convex_S h₂).isPreconnected (t1.comp s1 s2) continuousOn_id (t2.comp s2)
        (fun x hx => by rw [t3 _ (s2 hx), s3 x hx]) hw (by rw [s4, t4])

/-- **A change `T` of the covers upstairs induces a change `T₀` of the covers downstairs.**
-/
theorem Imm.exists_change (_A : Imm U' K' U K g) {i j : ι} {Pi Pj Pi' Pj' : ℂ → ℂ}
    {hi hj hi' hj' : ℝ} (Bi' : AC (K' i) (U' \ ⋃ k, K' k) Pi' hi')
    (_Bj' : AC (K' j) (U' \ ⋃ k, K' k) Pj' hj') (Bi : AC (K i) (U \ ⋃ k, K k) Pi hi)
    (Bj : AC (K j) (U \ ⋃ k, K k) Pj hj) {Ji Jj : ℂ → ℂ} {bi bj : ℝ ≃o ℝ}
    (ci : Bd Ji hi' hi bi) (ei : ∀ z ∈ S hi', Pi (Ji z) = g (Pi' z)) (cj : Bd Jj hj' hj bj)
    (ej : ∀ z ∈ S hj', Pj (Jj z) = g (Pj' z)) {T T' : ℂ → ℂ}
    (L : Lift Pi' Pj' hi' hj' T T') :
    ∃ T₀ T₀', Lift Pi Pj hi hj T₀ T₀' ∧ ∀ z ∈ S hi', Jj (T z) = T₀ (Ji z) :=
  by
  have hz := mid_mem Bi'.h_pos
  have e : ∀ z ∈ S hi', Pi (Ji z) = Pj (Jj (T z)) := fun z hz => by
    rw [ei z hz, ej _ (L.m hz), L.c z hz]
  obtain ⟨T₀, T₀', L₀, h1⟩ :=
    ac_lift Bi Bj (ci.hol.maps _ hz) (cj.hol.maps _ (L.m hz)) (e _ hz)
  refine ⟨T₀, T₀', L₀, ?_⟩
  exact
    Bj.uniq (convex_S hi').isPreconnected
      (cj.hol.diff.continuousOn.comp L.d.continuousOn L.m)
      (L₀.d.continuousOn.comp ci.hol.diff.continuousOn ci.hol.maps)
      (fun z hz => cj.hol.maps _ (L.m hz))
      (fun z hz => by rw [← e z hz, L₀.c _ (ci.hol.maps _ hz)]) hz h1.symm

end

/-- **(G1.3) for lifts with boundary values.** -/
theorem side_le (hQ : QuadMap) {P₁ P₂ Q₁ Q₂ T T' T₀ T₀' J₁ J₂ : ℂ → ℂ} {h₁ h₂ k₁ k₂ : ℝ}
    {b₁ b₂ : ℝ ≃o ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (L : Lift P₁ P₂ h₁ h₂ T T') (L₀ : Lift Q₁ Q₂ k₁ k₂ T₀ T₀') (c₁ : Bd J₁ h₁ k₁ b₁)
    (c₂ : Bd J₂ h₂ k₂ b₂) (hc : ∀ z ∈ S h₁, J₂ (T z) = T₀ (J₁ z)) {s t u v : ℝ}
    (hst : s < t) (huv : u < v) :
    Pw.pw
        (Pw.Fam (S h₁) (Pw.sideA h₁ (Ioo (b₁.symm s) (b₁.symm t)))
          (Pw.sideB h₁ T (Ioo (b₂.symm u) (b₂.symm v)))) ≤
      Pw.pw (Pw.Fam (S k₁) (Pw.sideA k₁ (Ioo s t)) (Pw.sideB k₁ T₀ (Ioo u v))) :=
  by
  have key : ∀ (b : ℝ ≃o ℝ) {s t x : ℝ}, x ∈ Ioo (b.symm s) (b.symm t) → b x ∈ Ioo s t :=
    fun b {s t x} hx => ⟨(b.symm_apply_lt).1 hx.1, (b.lt_symm_apply).1 hx.2⟩
  exact
    Pw.side_mono hQ hh₁ hh₂ hk₁ hk₂ L L₀ (b₁.symm.strictMono hst) (b₂.symm.strictMono huv)
      hst huv c₁.hol.diff c₁.hol.maps hc (fun x hx => ⟨_, key b₁ hx, c₁.lim x⟩) fun x hx =>
      ⟨_, key b₂ hx, c₂.lim x⟩

end MLC.Tw
