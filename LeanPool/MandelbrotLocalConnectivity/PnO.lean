/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.NcF
public import LeanPool.MandelbrotLocalConnectivity.PnM

/-!
# Two maps that agree near a full continuum give the same words

`notes-review/AL-blueprint-B.md`, T14, part 3: the field `word` of `Pair`.

* `ext_log`: a continuous self-map `G` of `{|w| > 1}` that is the identity near the unit circle is
  `w ↦ w exp (M w)` with `M` continuous, `M = 0` near the circle.
* `ret_htpy`: a map `F` of the plane that is the identity near a full continuum `Q` and maps the
  complement of `Q` into itself is homotopic to the identity, by a homotopy that is constant on
  `Q` and maps the complement of `Q` into itself. (There is
  no twist to exclude, since nothing is fixed at the outer end.)
* `word_same`: so, for curves with ends in `Q` that avoid the cusps, `Θ'` and `A` give the same
  words.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function

namespace MLC.Pn
open MLC.CanonProof MLC.Annul MLC.StarRot MLC.Nc

/-- the exterior of the unit disk -/
def Ex1 : Set ℂ := {w | 1 < ‖w‖}

theorem ext_log {G : ℂ → ℂ} {R : ℝ} (hR : 1 < R) (cG : ContinuousOn G Ex1)
    (mG : MapsTo G Ex1 Ex1) (e : ∀ w ∈ Ex1, ‖w‖ < R → G w = w) :
    ∃ M : ℂ → ℂ,
      ContinuousOn M Ex1 ∧
        (∀ w ∈ Ex1, G w = w * exp (M w)) ∧ ∀ w ∈ Ex1, ‖w‖ < (1 + R) / 2 → M w = 0 :=
  by
  set r := (1 + R) / 2 with hr
  have r1 : 1 < r := by rw [hr]; linarith
  have r2 : r < R := by rw [hr]; linarith
      -- the contraction to the ring at the circle
  let A := ↥Ex1
  let nm : unitInterval × A → ℝ := fun q =>
    q.1 * ‖(q.2 : ℂ)‖ + (1 - q.1) * min ‖(q.2 : ℂ)‖ r
  have p0 : ∀ q : A, 0 < ‖(q : ℂ)‖ := fun q => one_pos.trans q.property
  have cnm : Continuous nm :=
    by
    have h1 : Continuous fun q : unitInterval × A => ‖(q.2 : ℂ)‖ :=
      (continuous_subtypeVal.comp continuous_snd).norm
    have h2 : Continuous fun q : unitInterval × A => (q.1 : ℝ) :=
      continuous_subtypeVal.comp continuous_fst
    exact (h2.mul h1).add ((continuous_const.sub h2).mul (h1.min continuous_const))
  have nm1 : ∀ q, 1 < nm q := fun q =>
    by
    have h1 := q.1.property.1; have h2 := q.1.property.2
    have h3 : 1 < ‖(q.2 : ℂ)‖ := q.2.property
    have h4 : 1 < min ‖(q.2 : ℂ)‖ r := lt_min h3 r1
    change 1 < (q.1 : ℝ) * ‖(q.2 : ℂ)‖ + (1 - q.1) * min ‖(q.2 : ℂ)‖ r
    rcases h1.eq_or_lt with h | h
    · rw [← h]; linarith
    · nlinarith [mul_pos h (sub_pos.2 h3), mul_nonneg (sub_nonneg.2 h2) (sub_pos.2 h4).le]
  let σ : unitInterval × A → ℂ := fun q => (nm q / ‖(q.2 : ℂ)‖ : ℝ) * q.2
  have cσ : Continuous σ :=
    (continuous_ofReal.comp
          (cnm.div (continuous_subtypeVal.comp continuous_snd).norm fun q =>
            (p0 q.2).ne')).mul
      (continuous_subtypeVal.comp continuous_snd)
  have nσ : ∀ q, ‖σ q‖ = nm q := fun q =>
    by
    have h := nm1 q
    change ‖((nm q / ‖(q.2 : ℂ)‖ : ℝ) : ℂ) * q.2‖ = _
    rw [norm_mul, norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) (p0 q.2).le),
      div_mul_cancel₀ _ (p0 q.2).ne']
  have mσ : ∀ q, σ q ∈ Ex1 := fun q => by change 1 < ‖σ q‖; rw [nσ]; exact nm1 q
  have σ1 : ∀ q : A, σ (1, q) = q := fun q =>
    by
    have : nm (1, q) = ‖(q : ℂ)‖ := by simp [nm]
    change ((nm (1, q) / ‖(q : ℂ)‖ : ℝ) : ℂ) * q = q;
    rw [this, div_self (p0 q).ne', ofReal_one, one_mul]
  have σ0 : ∀ q : A, ‖σ (0, q)‖ < R := fun q => by rw [nσ]; simpa [nm] using Or.inr r2
  have σr : ∀ (v : unitInterval) (q : A), ‖(q : ℂ)‖ < r → σ (v, q) = q := fun v q h =>
    by
    have : nm (v, q) = ‖(q : ℂ)‖ := by
      change (v : ℝ) * _ + (1 - v) * min _ _ = _
      rw [min_eq_left h.le]; ring
    change ((nm (v, q) / ‖(q : ℂ)‖ : ℝ) : ℂ) * q = q;
    rw [this, div_self (p0 q).ne', ofReal_one, one_mul]
  have ne : ∀ {w}, w ∈ Ex1 → w ≠ 0 := fun {w} hw h => by
    rw [h] at hw
    exact absurd (show (1 : ℝ) < ‖(0 : ℂ)‖ from hw) (by simp)
  have g0 : ∀ q, G (σ q) / σ q ≠ 0 := fun q => div_ne_zero (ne (mG (mσ q))) (ne (mσ q))
  let H : C(unitInterval × A, { z : ℂ // z ≠ 0 }) :=
    ⟨fun q => ⟨G (σ q) / σ q, g0 q⟩,
      ((cG.comp_continuous cσ mσ).div cσ fun q => ne (mσ q)).subtype_mk g0⟩
  let b : C(A, ℂ) := ContinuousMap.const _ 0
  have h0 : ∀ q, H (0, q) = (⟨exp (b q), exp_ne_zero _⟩ : { z : ℂ // z ≠ 0 }) := fun q =>
    Subtype.ext
      (by
        change G (σ (0, q)) / σ (0, q) = exp 0
        rw [e _ (mσ _) (σ0 q), div_self (ne (mσ _)), exp_zero])
  let L := isCoveringMap_exp.liftHomotopy H b h0
  have hL : ∀ q, exp (L q) = G (σ q) / σ q := fun q =>
    congrArg Subtype.val (congrFun (isCoveringMap_exp.liftHomotopy_lifts H b h0) q)
  have hLr : ∀ q : A, ‖(q : ℂ)‖ < r → L (1, q) = 0 := fun q h =>
    by
    have h1 :=
      isCoveringMap_exp.eq_of_comp_eq (g₁ := fun v : unitInterval => L (v, q)) (g₂ :=
        fun _ => 0) (L.continuous.comp (by fun_prop)) continuous_const
        (funext fun v =>
          Subtype.ext
            (by
              change exp (L (v, q)) = exp 0
              rw [hL, σr v q h, e _ q.property (h.trans r2), div_self (ne q.property), exp_zero]))
        0 (isCoveringMap_exp.liftHomotopy_zero H b h0 q)
    exact congrFun h1 1
  classical
  have e1 : ∀ w (h : w ∈ Ex1), (if h : w ∈ Ex1 then L (1, ⟨w, h⟩) else 0) = L (1, ⟨w, h⟩) :=
    fun w h => dite_eq_left h
  refine
    ⟨fun w => if h : w ∈ Ex1 then L (1, ⟨w, h⟩) else 0, ?_, fun w h => ?_, fun w h hw => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact
      (L.continuous.comp
            (by fun_prop : Continuous fun q : A => ((1 : unitInterval), q))).congr
        fun q => (e1 q q.property).symm
  · beta_reduce; rw [e1 w h, hL, σ1, mul_div_cancel₀ _ (ne h)]
  · beta_reduce; rw [e1 w h]; exact hLr _ hw

/-- **The homotopy.** -/
theorem ret_htpy {Q O : Set ℂ} {F : ℂ → ℂ} (hQ : IsCompact Q) (hc : IsConnected Q)
    (hf : IsPreconnected Qᶜ) (hn : Q.Nontrivial) (hO : IsOpen O) (hQO : Q ⊆ O)
    (cF : Continuous F) (e : ∀ w ∈ O, F w = w) (mF : ∀ w ∉ Q, F w ∉ Q) :
    ∃ G : ℝ × ℂ → ℂ,
      ContinuousOn G (Icc 0 1 ×ˢ univ) ∧
        (∀ w, G (0, w) = w) ∧
          (∀ w, G (1, w) = F w) ∧
            (∀ v, ∀ w ∈ Q, G (v, w) = w) ∧ ∀ v ∈ Icc (0 : ℝ) 1, ∀ w ∉ Q, G (v, w) ∉ Q :=
  by
  obtain ⟨φ, Θ, X⟩ := extRiemann Nc.rm Q hQ hc hf hn
  obtain ⟨ρ, hρ, far⟩ := X.far hO hQO
  have cφ : ContinuousOn φ Ex1 := X.φ_diff.continuousOn
  have mφ : ∀ w ∈ Ex1, φ w ∉ Q := X.φ_notMem
  have mΘ : ∀ u ∉ Q, Θ u ∈ Ex1 := X.Θ_norm
  obtain ⟨M, m1, m2, m3⟩ :=
    ext_log (G := fun w => Θ (F (φ w))) (Real.one_lt_exp_iff.2 hρ)
      (X.Θ_contOn.comp (cF.comp_continuousOn cφ) fun w hw => mF _ (mφ w hw))
      (fun w hw => mΘ _ (mF _ (mφ w hw))) fun w hw h => by rw [e _ (far w hw h), X.Θ_φ w hw]
  set r := (1 + Real.exp ρ) / 2 with hr
  have r1 : 1 < r := by have := Real.one_lt_exp_iff.2 hρ; rw [hr]; linarith
      -- in the coordinate of the exterior
  have key : ∀ v ∈ Icc (0 : ℝ) 1, ∀ w ∈ Ex1, w * exp (v * M w) ∈ Ex1 := fun v hv w hw =>
    by
    have h1 : 1 < ‖w‖ := hw
    have h2 : 1 < ‖w * exp (M w)‖ := by rw [← m2 w hw]; exact mΘ _ (mF _ (mφ w hw))
    change 1 < ‖w * exp (v * M w)‖
    rw [norm_mul, norm_exp, ← Real.exp_log (one_pos.trans h1), ← Real.exp_add,
      Real.one_lt_exp_iff] at h2 ⊢
    have h3 := Real.log_pos h1
    rw [re_ofReal_mul]
    rcases hv.1.eq_or_lt with h | h
    · rw [← h]; linarith
    · nlinarith [mul_pos h h2, mul_nonneg (sub_nonneg.2 hv.2) h3.le]
  classical
  have g0 : ∀ v, ∀ w ∈ Q, (if w ∈ Q then w else φ (Θ w * exp (v * M (Θ w)))) = w :=
    fun v w h => ite_eq_left h
  have g1 :
    ∀ (v : ℝ),
      ∀ w ∉ Q,
        (if w ∈ Q then w else φ (Θ w * exp (v * M (Θ w)))) = φ (Θ w * exp (v * M (Θ w))) :=
    fun v w h => ite_eq_right h
  refine
    ⟨fun q => if q.2 ∈ Q then q.2 else φ (Θ q.2 * exp (q.1 * M (Θ q.2))), ?_, fun w => ?_,
      fun w => ?_, fun v w hw => g0 v w hw, fun v hv w hw => by
        beta_reduce
        rw [g1 v w hw]
        exact mφ _ (key v hv _ (mΘ w hw))⟩
  · rintro ⟨v, w⟩ ⟨hv, -⟩
    by_cases hw : w ∈ Q
    · have h1 :
        ∀ᶠ q : ℝ × ℂ in 𝓝 (v, w),
          (if q.2 ∈ Q then q.2 else φ (Θ q.2 * exp (q.1 * M (Θ q.2)))) = q.2 :=
        by
        filter_upwards [((continuous_snd (X := ℝ) (Y := ℂ)).tendsto (v, w)).eventually
            (X.near hw (sub_pos.2 r1))] with
          q hq
        by_cases h : q.2 ∈ Q
        · exact ite_eq_left h
        · rw [ite_eq_right h, m3 _ (mΘ _ h) (by have := hq h; linarith), mul_zero, exp_zero,
            mul_one, X.φ_Θ _ h]
      exact
        (continuous_snd.continuousAt.congr (h1.mono fun _ h => h.symm)).continuousWithinAt
    · have h1 : ∀ᶠ q : ℝ × ℂ in 𝓝 (v, w), q.2 ∉ Q :=
        continuous_snd.continuousAt.eventually (hQ.isClosed.isOpen_compl.mem_nhds hw)
      have h2 : ContinuousAt (fun q : ℝ × ℂ => Θ q.2) (v, w) :=
        ContinuousAt.comp (f := Prod.snd) (X.Θ_cont hw) continuous_snd.continuousAt
      have h3 : ContinuousAt (fun q : ℝ × ℂ => M (Θ q.2)) (v, w) :=
        ContinuousAt.comp (f := fun q : ℝ × ℂ => Θ q.2)
          (m1.continuousAt (Ext.isOpen_ext.mem_nhds (mΘ w hw))) h2
      have h4 : ContinuousAt (fun q : ℝ × ℂ => Θ q.2 * exp (q.1 * M (Θ q.2))) (v, w) :=
        h2.mul (((continuous_ofReal.comp continuous_fst).continuousAt.mul h3).cexp)
      have h5 : ContinuousAt (fun q : ℝ × ℂ => φ (Θ q.2 * exp (q.1 * M (Θ q.2)))) (v, w) :=
        ContinuousAt.comp (f := fun q : ℝ × ℂ => Θ q.2 * exp (q.1 * M (Θ q.2)))
          (cφ.continuousAt (Ext.isOpen_ext.mem_nhds (key v hv _ (mΘ w hw)))) h4
      exact (h5.congr (h1.mono fun q hq => (ite_eq_right hq).symm)).continuousWithinAt
  · by_cases hw : w ∈ Q
    · exact g0 0 w hw
    · beta_reduce; rw [g1 0 w hw, ofReal_zero, zero_mul, exp_zero, mul_one, X.φ_Θ w hw]
  · by_cases hw : w ∈ Q
    · exact (g0 ((1 : ℝ) : ℂ) w hw).trans (e w (hQO hw)).symm
    · beta_reduce;
      rw [g1 1 w hw, ofReal_one, one_mul, ← m2 _ (mΘ w hw), X.φ_Θ w hw, X.φ_Θ _ (mF w hw)]

/-! ## 2. Words -/
section
variable {p q : ℕ} [NeZero p] [NeZero q] {c : ℂ} {r : ℝ → ℝ → ℂ} {K : Pt p q → Set ℂ}
  {a : ZMod p → ℂ} {θ : Pt p q → ℝ}

omit [NeZero p] [NeZero q] in
/-- a reader of a constant map is constant -/
lemma rdr_const_map {X : Type*} [TopologicalSpace X] {G : X → ℂ} {s : Set X}
    {W : X → FL p q} (h : Rdr r θ G s W) (hs : IsPreconnected s) {u : ℂ}
    (hu : ∀ x ∈ s, G x = u) {x y : X} (hx : x ∈ s) (hy : y ∈ s) : W x = W y :=
  by
  have key : ∀ x ∈ s, ∀ᶠ y in 𝓝[s] x, W x = W y := fun x hx =>
    by
    obtain ⟨g, hg⟩ := h x hx
    have h1 := hg.self_of_nhdsWithin hx
    filter_upwards [hg, self_mem_nhdsWithin] with y hy hys
    by_cases ho : ∃ l, On r θ l (G x)
    · obtain ⟨l, hl⟩ := ho
      rw [hy.1 l hl, h1.1 l hl, hu x hx, hu y hys]
    · push Not at ho; rw [hy.2 ho, h1.2 ho]
  exact
    hs.induction₂ (fun x y => W x = W y) key (fun _ _ _ _ _ _ h1 h2 => h1.trans h2)
      (fun _ _ _ _ h => h.symm) hx hy

/--
**Homotopic curves have the same words**: `H` is a homotopy off the cusps, with fixed ends.
-/
theorem word_homotopy (N : NestP c r p q K a θ) {H : ℝ × ℝ → ℂ}
    (hc : ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1))
    (ha : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ j, H x ≠ a j) {u₀ u₁ : ℂ}
    (h0 : ∀ v ∈ Icc (0 : ℝ) 1, H (v, 0) = u₀) (h1 : ∀ v ∈ Icc (0 : ℝ) 1, H (v, 1) = u₁)
    (w : FL p q) : Wd r θ (fun t => H (0, t)) w ↔ Wd r θ (fun t => H (1, t)) w :=
  by
  obtain ⟨W, hW⟩ := readerE N ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)) hc ha
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have row : ∀ v ∈ Icc (0 : ℝ) 1, Rdr r θ (fun t => H (v, t)) (Icc 0 1) fun t => W (v, t) :=
    fun v hv => hW.comp (by fun_prop) fun t ht => ⟨hv, ht⟩
  have col : ∀ t ∈ Icc (0 : ℝ) 1, Rdr r θ (fun v => H (v, t)) (Icc 0 1) fun v => W (v, t) :=
    fun t ht => hW.comp (by fun_prop) fun v hv => ⟨hv, ht⟩
  have k0 : W (0, 0) = W (1, 0) := rdr_const_map (col 0 i0) isPreconnected_Icc h0 i0 i1
  have k1 : W (0, 1) = W (1, 1) := rdr_const_map (col 1 i1) isPreconnected_Icc h1 i0 i1
  have key :
    ∀ v ∈ Icc (0 : ℝ) 1,
      ∀ v' ∈ Icc (0 : ℝ) 1,
        W (v, 0) = W (v', 0) →
          W (v, 1) = W (v', 1) →
            Wd r θ (fun t => H (v, t)) w → Wd r θ (fun t => H (v', t)) w :=
    fun v hv v' hv' e e' h => by
    have h2 := h.unique (row v hv)
    exact
      ⟨fun t => (W (v', 0))⁻¹ * W (v', t), (row v' hv').mul _, inv_mul_cancel _, by
        beta_reduce; rw [← e, ← e', h2, inv_mul_cancel_left]⟩
  exact ⟨key 0 i0 1 i1 k0 k1, key 1 i1 0 i0 k0.symm k1.symm⟩

/--
**The field `word` of `Pair`.** `Θ'` and `A` agree near the full continuum `Y`, that contains the
preimages of the cusps, and `A` maps the rest of the disk off `A(Y)`.
-/
theorem word_same (N : NestP c r p q K a θ) {U' Y O : Set ℂ} {Θ' A : ℂ → ℂ} (M : Ho U' Θ')
    (hY : IsCompact Y) (hc : IsConnected Y) (hf : IsPreconnected Yᶜ) (hn : Y.Nontrivial)
    (hO : IsOpen O) (hYO : Y ⊆ O) (hOU : O ⊆ U') (cA : ContinuousOn A U') (e : EqOn Θ' A O)
    (off : ∀ z ∈ U', A z ∈ A '' Y → z ∈ Y) (ha : ∀ j, a j ∈ Θ' '' Y) {γ : ℝ → ℂ}
    (hγ : ContinuousOn γ (Icc 0 1))
    (hm : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U' ∧ ∀ j, Θ' (γ t) ≠ a j) (h0 : γ 0 ∈ Y) (h1 : γ 1 ∈ Y)
    (w : FL p q) : Wd r θ (fun t => Θ' (γ t)) w ↔ Wd r θ (fun t => A (γ t)) w :=
  by
  obtain ⟨Λ, l1, l2, l3⟩ := M.exists_inv
  have hYU := hYO.trans hOU
  have eY : Θ' '' Y = A '' Y := (e.mono hYO).image_eq
  obtain ⟨G, g1, g2, g3, g4, g5⟩ :=
    ret_htpy (Q := Θ' '' Y) (O := Θ' '' O) (F := fun w => A (Λ w))
      (hY.image_of_continuousOn (M.cont.mono hYU)) (hc.image _ (M.cont.mono hYU))
      (Tn.borsuk _ _ hY hf (M.cont.mono hYU) (M.inj.mono hYU))
      (hn.image_of_injOn (M.inj.mono hYU)) (M.opn O hOU hO) (image_mono hYO)
      (cA.comp_continuous l1 fun w => (l2 w).1)
      (by rintro _ ⟨u, hu, rfl⟩; rw [l3 u (hOU hu), ← e hu]) fun w hw h =>
      hw (by rw [eY] at h; exact ⟨Λ w, off _ (l2 w).1 h, (l2 w).2⟩)
  have hG :=
    word_homotopy N (H := fun x => G (x.1, Θ' (γ x.2))) (u₀ := Θ' (γ 0)) (u₁ := Θ' (γ 1))
      (g1.comp
        (continuousOn_fst.prodMk
          ((M.cont.comp hγ fun t ht => (hm t ht).1).comp continuousOn_snd fun x hx => hx.2))
        fun x hx => ⟨hx.1, trivial⟩)
      (fun x hx j h => ?_) (fun v _ => g4 v _ (mem_image_of_mem _ h0))
      (fun v _ => g4 v _ (mem_image_of_mem _ h1)) w
  · have i : ∀ t ∈ Icc (0 : ℝ) 1, G (1, Θ' (γ t)) = A (γ t) := fun t ht => by
      rw [g3, l3 _ (hm t ht).1]
    simp only [g2] at hG
    exact
      hG.trans
        ⟨fun ⟨W, b1, b2⟩ => ⟨W, b1.congr (fun t ht => (i t ht).symm) fun _ _ => rfl, b2⟩,
          fun ⟨W, b1, b2⟩ => ⟨W, b1.congr i fun _ _ => rfl, b2⟩⟩
  · beta_reduce  at h
    by_cases hz : Θ' (γ x.2) ∈ Θ' '' Y
    · rw [g4 _ _ hz] at h; exact (hm _ hx.2).2 j h
    · exact g5 _ hx.1 _ hz (h ▸ ha j)
end

end MLC.Pn
