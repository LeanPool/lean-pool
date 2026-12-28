/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WvJ
public import LeanPool.MandelbrotLocalConnectivity.ArmLoop

/-!
# The Wave Lemma, part G: lifts of curves through a map of strips

`χ : S h' → S h` is holomorphic without critical points, commutes with `z ↦ z + 1`, has the
boundary values `β` on the lower line, and is a homeomorphism near the lower line. It is not a
covering: a lift of a curve can leave `S h'` through the top.

* `Cm.lift`: the lift that starts at the lower line is complete, or it goes to the top.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.Wy
open MLC.Funnel

/-- A periodic strip map with nonvanishing derivative and a one-to-one lower collar. -/
structure Cm (χ : ℂ → ℂ) (h' h : ℝ) (β : ℝ ≃o ℝ) : Prop extends Wv.Bm χ h' h β where
  ne : ∀ z ∈ S h', deriv χ z ≠ 0
  per : ∀ z ∈ S h', χ (z + 1) = χ z + 1
  low :
    ∃ ε > 0,
      ∃ δ > 0,
        ε < h' ∧
          InjOn χ {z | z ∈ S h' ∧ z.im < ε} ∧
            ∀ w ∈ S h, w.im < δ → ∃ z ∈ S h', z.im < ε ∧ χ z = w

namespace Cm
variable {χ : ℂ → ℂ} {h h' : ℝ} {β : ℝ ≃o ℝ}

lemma per_int (C : Cm χ h' h β) {z : ℂ} (hz : z ∈ S h') (n : ℤ) : χ (z + n) = χ z + n :=
  by
  have hn : ∀ n : ℕ, ∀ z ∈ S h', χ (z + n) = χ z + n := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      intro z hz
      have heq : z + ((n + 1 : ℕ) : ℂ) = z + n + 1 := by push_cast; ring
      rw [heq, C.per _ (by simpa [S] using hz), ih z hz]
      push_cast
      ring
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact_mod_cast hn m z hz
  · have := hn m (z + ((-m : ℤ) : ℂ)) (by simpa [S] using hz)
    push_cast at this ⊢
    rw [show z + -(m : ℂ) + m = z by ring] at this
    rw [this]; ring

/-- below the top, `χ` moves the points a bounded distance -/
lemma bdd (C : Cm χ h' h β) {ε : ℝ} (hε : 0 < ε) :
    ∃ B, ∀ z ∈ S h', z.im ≤ h' - ε → ‖χ z - z‖ ≤ B :=
  by
  have key : ∃ B, ∀ z ∈ (Icc (0 : ℝ) 1 ×ℂ Icc 0 (h' - ε)) ∩ S h', ‖χ z - z‖ ≤ B :=
    by
    refine
      (isCompact_Icc.reProdIm isCompact_Icc).induction_on (p := fun s =>
        ∃ B, ∀ z ∈ s ∩ S h', ‖χ z - z‖ ≤ B) ⟨0, by simp⟩
        (fun s t hst ⟨B, hB⟩ => ⟨B, fun z hz => hB z ⟨hst hz.1, hz.2⟩⟩)
        (fun s t ⟨B, hB⟩ ⟨B', hB'⟩ =>
          ⟨max B B', fun z hz =>
            hz.1.elim (fun h => (hB z ⟨h, hz.2⟩).trans (le_max_left _ _)) fun h =>
              (hB' z ⟨h, hz.2⟩).trans (le_max_right _ _)⟩)
        fun z hz => ?_
    obtain ⟨w, hw⟩ : ∃ w, Tendsto χ (𝓝[S h'] z) (𝓝 w) :=
      by
      rcases hz.2.1.eq_or_lt with h1 | h1
      · have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using h1.symm)
        rw [e]; exact ⟨_, C.lim _⟩
      · exact ⟨_, C.hol.continuousOn z ⟨h1, by linarith [hz.2.2]⟩⟩
    have h1 : Tendsto (fun x => ‖χ x - x‖) (𝓝[S h'] z) (𝓝 ‖w - z‖) :=
      (hw.sub (tendsto_id.mono_left nhdsWithin_le_nhds)).norm
    obtain ⟨O, hO, h2⟩ :=
      mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (h1.eventually_le_const (lt_add_one _))
    exact ⟨O, mem_nhdsWithin_of_mem_nhds hO, _, fun x hx => h2 hx⟩
  obtain ⟨B, hB⟩ := key
  refine ⟨B, fun z hz h1 => ?_⟩
  have h2 := hB (z - ⌊z.re⌋) ⟨⟨?_, ?_⟩, by simpa [S] using hz⟩
  · have h3 := C.per_int hz (-⌊z.re⌋)
    push_cast at h3
    rw [sub_eq_add_neg z, h3] at h2; convert h2 using 2; ring
  · change (z - ⌊z.re⌋ : ℂ).re ∈ Icc (0 : ℝ) 1
    simp only [sub_re, intCast_re];
    exact ⟨by linarith [Int.floor_le z.re], by linarith [Int.lt_floor_add_one z.re]⟩
  · change (z - ⌊z.re⌋ : ℂ).im ∈ Icc (0 : ℝ) (h' - ε)
    simpa using ⟨hz.1.le, h1⟩

/-- a cluster point of a lift -/
lemma clus (C : Cm χ h' h β) {l : Filter ℝ} {g ℓ : ℝ → ℂ} {w : ℂ} (hl : ∀ᶠ t in l,
    g t ∈ S h' ∧ χ (g t) = ℓ t) (hw : Tendsto ℓ l (𝓝 w)) {ε : ℝ} (hε : 0 < ε) (hf : ∃ᶠ t in l,
    (g t).im ≤ h' - ε) :
    ∃ z, MapClusterPt z l g ∧ 0 ≤ z.im ∧ z.im < h' := by
  obtain ⟨B, hB⟩ := C.bdd hε
  have h1 : ∃ᶠ t in l, g t ∈ closedBall 0 (‖w‖ + 1 + B) ∩ {z | z.im ∈ Icc 0 (h' - ε)} := by
    refine (hf.and_eventually (hl.and (hw.norm.eventually_le_const (lt_add_one _)))).mono ?_
    rintro t ⟨a1, ⟨a2, a3⟩, a4⟩
    refine ⟨mem_closedBall_zero_iff.2 ?_, a2.1.le, a1⟩
    have h2 := hB _ a2 a1
    rw [a3] at h2
    calc ‖g t‖ = ‖ℓ t - (ℓ t - g t)‖ := by congr 1; ring
      _ ≤ ‖ℓ t‖ + ‖ℓ t - g t‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add a4 h2
  obtain ⟨z, hz, h2⟩ := ((isCompact_closedBall (0 : ℂ) (‖w‖ + 1 + B)).inter_right
      (isClosed_Icc.preimage continuous_im)).exists_mapClusterPt_of_frequently h1
  exact ⟨z, h2, hz.2.1, by linarith [hz.2.2]⟩

/-- the value at a cluster point -/
lemma clus_val {l : Filter ℝ} {g ℓ : ℝ → ℂ} {z w : ℂ}
    (hl : ∀ᶠ t in l, g t ∈ S h' ∧ χ (g t) = ℓ t) (hw : Tendsto ℓ l (𝓝 w))
    (hz : MapClusterPt z l g) {v : ℂ} (hv : Tendsto χ (𝓝[S h'] z) (𝓝 v)) : v = w :=
  by
  have h1 : MapClusterPt z (l ⊓ 𝓟 {t | g t ∈ S h' ∧ χ (g t) = ℓ t}) g := by
    rwa [inf_of_le_left (le_principal_iff.2 hl)]
  obtain ⟨U, hU, h2⟩ := mapClusterPt_iff_ultrafilter.1 h1
  have h3 : ∀ᶠ t in (U : Filter ℝ), g t ∈ S h' ∧ χ (g t) = ℓ t :=
    hU (mem_inf_of_right (mem_principal_self _))
  have h4 : Tendsto (fun t => χ (g t)) U (𝓝 v) :=
    hv.comp (tendsto_nhdsWithin_iff.2 ⟨h2, h3.mono fun t ht => ht.1⟩)
  exact
    tendsto_nhds_unique (h4.congr' (h3.mono fun t ht => ht.2))
      (hw.mono_left (hU.trans inf_le_left))

/-- a lift near a real point, away from the top -/
lemma to_real (C : Cm χ h' h β) {l : Filter ℝ} {g ℓ : ℝ → ℂ} {x : ℝ} (hl : ∀ᶠ t in l,
    g t ∈ S h' ∧ χ (g t) = ℓ t) (hw : Tendsto ℓ l (𝓝 (x : ℂ))) {ε : ℝ} (hε : 0 < ε)
    (hf : ∀ᶠ t in l, (g t).im ≤ h' - ε) :
    Tendsto g l (𝓝 ((β.symm x : ℝ) : ℂ)) := by
  obtain ⟨B, hB⟩ := C.bdd hε
  have h1 : ∀ᶠ t in l, g t ∈ closedBall 0 (‖(x : ℂ)‖ + 1 + B) ∩ {z | z.im ∈ Icc 0 (h' - ε)} := by
    filter_upwards [hf, hl, hw.norm.eventually_le_const (lt_add_one _)] with t a1 ⟨a2, a3⟩ a4
    refine ⟨mem_closedBall_zero_iff.2 ?_, a2.1.le, a1⟩
    have h2 := hB _ a2 a1
    rw [a3] at h2
    calc ‖g t‖ = ‖ℓ t - (ℓ t - g t)‖ := by congr 1; ring
      _ ≤ ‖ℓ t‖ + ‖ℓ t - g t‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add a4 h2
  refine ((isCompact_closedBall (0 : ℂ) (‖(x : ℂ)‖ + 1 + B)).inter_right (isClosed_Icc.preimage
      continuous_im)).tendsto_nhds_of_unique_mapClusterPt h1 fun z hz h2 => ?_
  rcases hz.2.1.eq_or_lt with h3 | h3
  · have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using h3.symm)
    have h4 := clus_val hl hw h2 (by rw [e]; exact C.lim z.re)
    rw [e]; congr 1; rw [OrderIso.eq_symm_apply]; exact_mod_cast h4
  · have hzS : z ∈ S h' := ⟨h3, by linarith [hz.2.2]⟩
    have h4 := clus_val hl hw h2 (C.hol.continuousOn z hzS)
    have h5 := (C.maps hzS).1
    rw [h4, ofReal_im] at h5; exact absurd h5 (lt_irrefl _)

/-- `χ` is locally a homeomorphism -/
lemma loc (C : Cm χ h' h β) {z : ℂ} (hz : z ∈ S h') :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, z ∈ e.source ∧ e.source ⊆ S h' ∧ ∀ x, e x = χ x :=
  by
  have h1 : HasStrictDerivAt χ (deriv χ z) z :=
    (C.hol.analyticAt ((isOpen_S h').mem_nhds hz)).hasStrictDerivAt
  have h2 := h1.hasStrictFDerivAt_equiv (C.ne z hz)
  refine
    ⟨(h2.toOpenPartialHomeomorph χ).restrOpen (S h') (isOpen_S h'),
      ⟨h2.mem_toOpenPartialHomeomorph_source, hz⟩, fun x hx => hx.2, fun x => rfl⟩

/-- two lifts that agree at one time agree -/
lemma uniq (C : Cm χ h' h β) {I : Set ℝ} (hI : IsPreconnected I) {g g' : ℝ → ℂ}
    (h1 : ContinuousOn g I) (h2 : ContinuousOn g' I) (hg : ∀ t ∈ I, g t ∈ S h')
    (he : ∀ t ∈ I, χ (g t) = χ (g' t)) {t₀ : ℝ} (ht : t₀ ∈ I) (h0 : g t₀ = g' t₀) :
    EqOn g g' I :=
  by
  refine ArmLoop.lift_eq hI h1 h2 (q := χ) (fun t ht => ?_) he ht h0
  obtain ⟨e, e1, -, e3⟩ := C.loc (hg t ht)
  exact ⟨e.source, e.open_source, e1, fun a ha b hb h => e.injOn ha hb (by rw [e3, e3, h])⟩

/-- the lift near the start -/
lemma start (C : Cm χ h' h β) {ℓ : ℝ → ℂ} {x : ℝ} (hc : ContinuousOn ℓ (Ioo 0 1))
    (hm : ∀ t ∈ Ioo (0 : ℝ) 1, ℓ t ∈ S h) (h0 : Tendsto ℓ (𝓝[>] 0) (𝓝 (x : ℂ))) :
    ∃ T ∈ Ioo (0 : ℝ) 1,
      ∃ g,
        ContinuousOn g (Ioo 0 T) ∧
          (∀ t ∈ Ioo 0 T, g t ∈ S h' ∧ χ (g t) = ℓ t) ∧
            Tendsto g (𝓝[>] 0) (𝓝 ((β.symm x : ℝ) : ℂ)) :=
  by
  obtain ⟨ε, ε0, δ, δ0, hε, hi, hs⟩ := C.low
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), (ℓ t).im < δ :=
    ((continuous_im.tendsto (x : ℂ)).comp h0).eventually_lt_const (by simpa using δ0)
  obtain ⟨T, hT, hT'⟩ :=
    (mem_nhdsGT_iff_exists_Ioo_subset' one_pos).1
      (h1.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)))
  have T0 : (0 : ℝ) < T := hT
  have T1 : T < 1 := by
    by_contra! h2
    have := (hT' (show 3 / 4 ∈ Ioo 0 T from ⟨by norm_num, by linarith⟩)).2.2
    norm_num at this
  have sub : ∀ t ∈ Ioo 0 T, t ∈ Ioo (0 : ℝ) 1 := fun t ht => ⟨ht.1, ht.2.trans T1⟩
  have hex : ∀ t : ℝ, ∃ z, t ∈ Ioo 0 T → (z ∈ S h' ∧ z.im < ε) ∧ χ z = ℓ t := fun t =>
    by
    by_cases ht : t ∈ Ioo 0 T
    · obtain ⟨z, a1, a2, a3⟩ := hs _ (hm t (sub t ht)) (hT' ht).1
      exact ⟨z, fun _ => ⟨⟨a1, a2⟩, a3⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose g hg using hex
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 T := Ioo_mem_nhdsGT T0
  refine
    ⟨T, ⟨T0, T1⟩, g, fun t ht => ?_, fun t ht => ⟨(hg t ht).1.1, (hg t ht).2⟩,
      C.to_real (hev.mono fun t ht => ⟨(hg t ht).1.1, (hg t ht).2⟩) h0 (ε := h' - ε)
        (by linarith) (hev.mono fun t ht => by linarith [(hg t ht).1.2])⟩
  obtain ⟨⟨a1, a2⟩, a3⟩ := hg t ht
  obtain ⟨e, e1, e2, e3⟩ := C.loc a1
  have b1 : ContinuousAt ℓ t := hc.continuousAt (Ioo_mem_nhds (sub t ht).1 (sub t ht).2)
  have et : e.symm (ℓ t) = g t := by rw [← a3, ← e3, e.left_inv e1]
  have b2 : Tendsto (fun s => e.symm (ℓ s)) (𝓝 t) (𝓝 (g t)) :=
    by
    have := (e.continuousAt_symm (e.map_source e1)).tendsto
    rw [e3, a3, et] at this; exact this.comp b1
  have b3 : ∀ᶠ s in 𝓝 t, ℓ s ∈ e.target :=
    b1.eventually (e.open_target.mem_nhds (by rw [← a3, ← e3]; exact e.map_source e1))
  have b4 : ∀ᶠ s in 𝓝 t, (e.symm (ℓ s)).im < ε :=
    ((continuous_im.tendsto _).comp b2).eventually_lt_const a2
  refine (b2.congr' ?_ : Tendsto g (𝓝 t) _).mono_left nhdsWithin_le_nhds
  filter_upwards [b3, b4, Ioo_mem_nhds ht.1 ht.2] with s c1 c2 c3
  have c4 := hg s c3
  exact hi ⟨e2 (e.map_target c1), c2⟩ c4.1 (by rw [c4.2, ← e3, e.right_inv c1])

/-- **The lift of a curve.** -/
theorem lift (C : Cm χ h' h β) {ℓ : ℝ → ℂ} {x y : ℝ} (hc : ContinuousOn ℓ (Ioo 0 1))
    (hm : ∀ t ∈ Ioo (0 : ℝ) 1, ℓ t ∈ S h) (h0 : Tendsto ℓ (𝓝[>] 0) (𝓝 (x : ℂ)))
    (h1 : Tendsto ℓ (𝓝[<] 1) (𝓝 (y : ℂ))) :
    ∃ T ∈ Ioc (0 : ℝ) 1,
      ∃ g,
        ContinuousOn g (Ioo 0 T) ∧
          (∀ t ∈ Ioo 0 T, g t ∈ S h' ∧ χ (g t) = ℓ t) ∧
            Tendsto g (𝓝[>] 0) (𝓝 ((β.symm x : ℝ) : ℂ)) ∧
              (T = 1 ∧ Tendsto g (𝓝[<] T) (𝓝 ((β.symm y : ℝ) : ℂ)) ∨
                Tendsto (fun t => (g t).im) (𝓝[<] T) (𝓝 h')) :=
  by
  set P : ℝ → (ℝ → ℂ) → Prop := fun T g =>
    ContinuousOn g (Ioo 0 T) ∧
      (∀ t ∈ Ioo 0 T, g t ∈ S h' ∧ χ (g t) = ℓ t) ∧
        Tendsto g (𝓝[>] 0) (𝓝 ((β.symm x : ℝ) : ℂ)) with
    hP
  set G : Set ℝ := {T | T ∈ Ioc (0 : ℝ) 1 ∧ ∃ g, P T g} with hG
  have hne : G.Nonempty := by obtain ⟨T, hT, h2⟩ := C.start hc hm h0; exact ⟨T, ⟨hT.1, hT.2.le⟩, h2⟩
  have hbd : BddAbove G := ⟨1, fun T hT => hT.1.2⟩
  have agree : ∀ {T T' g g'}, P T g → P T' g' → T ≤ T' → 0 < T → EqOn g g' (Ioo 0 T) :=
    fun {T T' g g'} ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ hTT T0 =>
    by
    have hs : Ioo 0 T ⊆ Ioo 0 T' := Ioo_subset_Ioo_right hTT
    obtain ⟨ε, ε0, δ, δ0, hε, hi, -⟩ := C.low
    have c1 :
      ∀ {g : ℝ → ℂ},
        Tendsto g (𝓝[>] 0) (𝓝 ((β.symm x : ℝ) : ℂ)) → ∀ᶠ t in 𝓝[>] (0 : ℝ), (g t).im < ε :=
      fun {g} h =>
      ((continuous_im.tendsto _).comp h).eventually_lt_const (by simpa using ε0)
    obtain ⟨t, k1, k2, k3⟩ := ((c1 a3).and ((c1 b3).and (Ioo_mem_nhdsGT T0))).exists
    exact
      C.uniq isPreconnected_Ioo a1 (b1.mono hs) (fun s hs => (a2 s hs).1)
        (fun s hs' => by rw [(a2 s hs').2, (b2 s (hs hs')).2]) k3
        (hi ⟨(a2 t k3).1, k1⟩ ⟨(b2 t (hs k3)).1, k2⟩
          (by rw [(a2 t k3).2, (b2 t (hs k3)).2]))
  set τ := sSup G with hτ
  have τ0 : 0 < τ := by obtain ⟨T, hT⟩ := hne; exact hT.1.1.trans_le (le_csSup hbd hT)
  have τ1 : τ ≤ 1 :=
    csSup_le hne fun T hT =>
      hT.1.2
        -- the lift up to `τ`
  obtain ⟨g, hg⟩ : ∃ g, P τ g :=
    by
    have hex : ∀ t : ℝ, ∃ T, ∃ g, t < τ → t < T ∧ T ∈ Ioc (0 : ℝ) 1 ∧ P T g := fun t =>
      by
      by_cases ht : t < τ
      · obtain ⟨T, ⟨hT, g, hg⟩, h2⟩ := exists_lt_of_lt_csSup hne ht;
        exact ⟨T, g, fun _ => ⟨h2, hT, hg⟩⟩
      · exact ⟨0, 0, fun h => absurd h ht⟩
    choose T k hk using hex
    have loc : ∀ t ∈ Ioo 0 τ, ∀ s ∈ Ioo 0 (T t), s < τ → k s s = k t s :=
      fun t ht s hs hsτ => by
      obtain ⟨a1, a2, a3⟩ := hk t ht.2
      obtain ⟨b1, b2, b3⟩ := hk s hsτ
      rcases le_total (T s) (T t) with h | h
      · exact agree b3 a3 h b2.1 ⟨hs.1, b1⟩
      · exact (agree a3 b3 h a2.1 hs).symm
    refine ⟨fun t => k t t, fun t ht => ?_, fun t ht => ?_, ?_⟩
    · obtain ⟨a1, a2, a3⟩ := hk t ht.2
      have h2 : ContinuousAt (k t) t := a3.1.continuousAt (Ioo_mem_nhds ht.1 a1)
      refine (h2.congr ?_).continuousWithinAt
      filter_upwards [Ioo_mem_nhds ht.1 a1, Iio_mem_nhds ht.2] with s hs hs' using
        (loc t ht s hs hs').symm
    · obtain ⟨a1, a2, a3⟩ := hk t ht.2
      exact a3.2.1 t ⟨ht.1, a1⟩
    · have ht : τ / 2 ∈ Ioo 0 τ := ⟨by linarith, by linarith⟩
      obtain ⟨a1, a2, a3⟩ := hk _ ht.2
      refine a3.2.2.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT a2.1, Ioo_mem_nhdsGT τ0] with s hs hs' using
        (loc _ ht s hs hs'.2).symm
  refine ⟨τ, ⟨τ0, τ1⟩, g, hg.1, hg.2.1, hg.2.2, ?_⟩
  by_cases htop : Tendsto (fun t => (g t).im) (𝓝[<] τ) (𝓝 h')
  · exact .inr htop
  left
  have hev : ∀ᶠ t in 𝓝[<] τ, t ∈ Ioo 0 τ := Ioo_mem_nhdsLT τ0
  have hlf : ∀ᶠ t in 𝓝[<] τ, g t ∈ S h' ∧ χ (g t) = ℓ t := hev.mono hg.2.1
  obtain ⟨ε, ε0, hε, hf⟩ : ∃ ε > 0, ε < h' ∧ ∃ᶠ t in 𝓝[<] τ, (g t).im ≤ h' - ε :=
    by
    by_contra! hcon
    refine
      htop
        (tendsto_order.2 ⟨fun a ha => ?_, fun a ha => hlf.mono fun t ht => ht.1.2.trans ha⟩)
    have h2 :=
      hcon (min (h' - a) (h' / 2)) (lt_min (by linarith) (by linarith [C.pos]))
        ((min_le_right _ _).trans_lt (by linarith [C.pos]))
    filter_upwards [h2] with t ht
    linarith [min_le_left (h' - a) (h' / 2)]
  rcases τ1.eq_or_lt with e | τ1
  · have h1' : Tendsto ℓ (𝓝[<] τ) (𝓝 (y : ℂ)) := by rw [e]; exact h1
    refine ⟨e, C.to_real (ε := ε) hlf h1' ε0 ?_⟩
    by_contra hcon
    rw [not_eventually] at hcon
    have h2 : ∃ᶠ t in 𝓝[<] τ, (g t).im = h' - ε :=
      by
      rw [frequently_iff]
      intro U hU
      obtain ⟨a, ha, haU⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' τ0).1 (inter_mem hU hev)
      have hI : ∀ᶠ t in 𝓝[<] τ, t ∈ Ioo a τ := Ioo_mem_nhdsLT ha
      obtain ⟨t, k1, k2⟩ := (hf.and_eventually hI).exists
      obtain ⟨t', k3, k4⟩ := (hcon.and_eventually hI).exists
      obtain ⟨s, k5, k6⟩ :=
        isPreconnected_Ioo.intermediate_value k2 k4
          (continuous_im.comp_continuousOn (hg.1.mono fun s hs => (haU hs).2))
          (show h' - ε ∈ Icc _ _ from ⟨k1, (not_le.1 k3).le⟩)
      exact ⟨s, (haU k5).1, k6⟩
    set l' := 𝓝[<] τ ⊓ 𝓟 {t | (g t).im = h' - ε} with hl'
    have : l'.NeBot := frequently_mem_iff_neBot.1 h2
    have k1 : ∀ᶠ t in l', (g t).im = h' - ε := mem_inf_of_right (mem_principal_self _)
    obtain ⟨z, k2, k3, k4⟩ :=
      C.clus (l := l') (hlf.filter_mono inf_le_left) (h1'.mono_left inf_le_left) ε0
        (k1.mono fun t ht => ht.le).frequently
    have k5 : z.im = h' - ε :=
      by
      have : z ∈ closure {w : ℂ | w.im = h' - ε} :=
        mem_closure_iff_clusterPt.2 (ClusterPt.mono k2 (le_principal_iff.2 k1))
      exact (isClosed_eq continuous_im continuous_const).closure_subset this
    have hzS : z ∈ S h' := ⟨by rw [k5]; linarith, k4⟩
    have k6 :=
      clus_val (hlf.filter_mono inf_le_left) (h1'.mono_left inf_le_left) k2
        (C.hol.continuousOn z hzS)
    have k7 := (C.maps hzS).1
    rw [k6, ofReal_im] at k7; exact lt_irrefl _ k7
  exfalso
  have hτI : τ ∈ Ioo (0 : ℝ) 1 := ⟨τ0, τ1⟩
  have b1 : ContinuousAt ℓ τ := hc.continuousAt (Ioo_mem_nhds τ0 τ1)
  have b2 : Tendsto ℓ (𝓝[<] τ) (𝓝 (ℓ τ)) := b1.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨z, k2, k3, k4⟩ := C.clus hlf b2 ε0 hf
  have hzS : z ∈ S h' := by
    refine ⟨k3.lt_of_ne fun e => ?_, k4⟩
    have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using e.symm)
    have h4 := clus_val hlf b2 k2 (by rw [e]; exact C.lim z.re)
    have h5 := (hm τ hτI).1
    rw [← h4, ofReal_im] at h5; exact lt_irrefl _ h5
  have k6 := clus_val hlf b2 k2 (C.hol.continuousOn z hzS)
  obtain ⟨e, e1, e2, e3⟩ := C.loc hzS
  have b3 : ∀ᶠ s in 𝓝 τ, ℓ s ∈ e.target :=
    b1.eventually (e.open_target.mem_nhds (by rw [← k6, ← e3]; exact e.map_source e1))
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff_ball.1 (b3.and (Ioo_mem_nhds τ0 τ1))
  have hδ' : ∀ s ∈ Ioo (τ - δ) (τ + δ), ℓ s ∈ e.target ∧ s ∈ Ioo (0 : ℝ) 1 := fun s hs =>
    hδ s (by rw [Real.ball_eq_Ioo]; exact hs)
  have kc : ContinuousOn (fun s => e.symm (ℓ s)) (Ioo (τ - δ) (τ + δ)) :=
    e.continuousOn_symm.comp (hc.mono fun s hs => (hδ' s hs).2) fun s hs => (hδ' s hs).1
  have kl : ∀ s ∈ Ioo (τ - δ) (τ + δ), e.symm (ℓ s) ∈ S h' ∧ χ (e.symm (ℓ s)) = ℓ s :=
    fun s hs => ⟨e2 (e.map_target (hδ' s hs).1), by rw [← e3, e.right_inv (hδ' s hs).1]⟩
  obtain ⟨t₁, k7, k8⟩ :=
    ((k2.frequently (e.open_source.mem_nhds e1)).and_eventually
        (Ioo_mem_nhdsLT (show τ - δ < τ by linarith))).exists
  have hsub : ∀ s ∈ Ioo (τ - δ) τ, s ∈ Ioo (τ - δ) (τ + δ) ∧ s ∈ Ioo 0 τ := fun s hs =>
    ⟨⟨hs.1, by linarith [hs.2]⟩, (hδ' s ⟨hs.1, by linarith [hs.2]⟩).2.1, hs.2⟩
  have k9 : EqOn g (fun s => e.symm (ℓ s)) (Ioo (τ - δ) τ) :=
    C.uniq isPreconnected_Ioo (hg.1.mono fun s hs => (hsub s hs).2)
      (kc.mono fun s hs => (hsub s hs).1) (fun s hs => (hg.2.1 s (hsub s hs).2).1)
      (fun s hs => by rw [(hg.2.1 s (hsub s hs).2).2, (kl s (hsub s hs).1).2]) k8
      (by rw [← (hg.2.1 t₁ (hsub t₁ k8).2).2, ← e3, e.left_inv k7])
  have hT : min (τ + δ) 1 ∈ G :=
    by
    refine
      ⟨⟨lt_min (by linarith) one_pos, min_le_right _ _⟩, fun s =>
        if s < τ then g s else e.symm (ℓ s), fun s hs => ?_, fun s hs => ?_, ?_⟩
    · have hs2 : s < τ + δ := hs.2.trans_le (min_le_left _ _)
      rcases lt_or_ge s τ with h | h
      · refine ((hg.1.continuousAt (Ioo_mem_nhds hs.1 h)).congr ?_).continuousWithinAt
        filter_upwards [Iio_mem_nhds h] with r hr using (ite_eq_left hr).symm
      · have hs1 : τ - δ < s := by linarith
        refine ((kc.continuousAt (Ioo_mem_nhds hs1 hs2)).congr ?_).continuousWithinAt
        filter_upwards [Ioi_mem_nhds hs1] with r hr
        split_ifs with h'
        · exact (k9 ⟨hr, h'⟩).symm
        · rfl
    · have hs2 : s < τ + δ := hs.2.trans_le (min_le_left _ _)
      simp only
      split_ifs with h
      · exact hg.2.1 s ⟨hs.1, h⟩
      · exact kl s ⟨by linarith, hs2⟩
    · refine hg.2.2.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT τ0] with s hs using (ite_eq_left hs.2).symm
  have := le_csSup hbd hT
  rcases min_choice (τ + δ) 1 with h | h <;> rw [h] at this <;> linarith

end Cm

end MLC.Wy
