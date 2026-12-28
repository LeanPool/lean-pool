/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Wr5C
public import LeanPool.MandelbrotLocalConnectivity.Wr5D
public import LeanPool.MandelbrotLocalConnectivity.Wr5E

/-!
# Waves, E5, part F: marks and regions

`C : Wy.Dsk c D r A P h`: a disk with a projection, a full continuum `A`, the cover `P` of `D ∖
A`. A mark (`Wv.Rm`) of the ray `θ` is the end of a lift of the ray in the strip. `Pic` puts the
strip of `D ∖ A`, that of the
plane outside `r '' A`, and that of the outside of the filled Julia set into one picture; in the
last one the rays are vertical lines, and the lines cannot change places (`Wr5D`).

* **`marks`**: there is a relation `L θ x` ("`x` is the mark of the lift number 0 of `θ`"),
  decreasing in `θ`, with `L (θ + k) (x - k)`;
* **`between`**: a low neighborhood of a point between the marks `u < v` of the rays `θ₂`, `θ₁`
  goes into the region between the rays `θ₁ < θ₂`;
* **`in_side`**: a curve that ends at `x` and is in this region near its end has `u + k ≤ x ≤ v +
  k` for an integer `k`.
-/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.Wr5
open MLC.Funnel MLC.CoverFacts MLC.CanonProof MLC.Wy MLC.FinOrb MLC.StarRot MLC.Wv
open MLC.Prim (fill)
open MLC.Btt (Rb)
open MLC.Delay (Om)

variable {c : ℂ} {D A : Set ℂ} {r P : ℂ → ℂ} {h : ℝ}

/-- the three strips -/
structure Pic (c : ℂ) (A : Set ℂ) (r P : ℂ → ℂ) (h h₁ : ℝ) (P₁ : ℂ → ℂ) (m : ℝ) (χ : ℂ → ℂ)
    (β : ℝ ≃o ℝ) (η : ℂ → ℂ) : Prop where
  pl : Dsk c (Om c 0) id (r '' A) P₁ h₁
  m0 : 0 < m
  mh : m ≤ h
  bd : Tw.Bd χ m h₁ β
  comm : ∀ z ∈ S m, P₁ (χ z) = r (P z)
  et : Et η hf h₁ 1
  eq : ∀ z ∈ S hf, P₁ (η z) = Ef c z

theorem exists_pic (hc : c ∈ M) (C : Dsk c D r A P h) :
    ∃ h₁ P₁ m χ β η, Pic c A r P h h₁ P₁ m χ β η :=
  by
  obtain ⟨h₁, P₁, H, m, χ, β, m0, mh, bd, e⟩ := chart hc C
  have hT : r '' A ⊆ fill c := C.fill
  have F := fill_dsk hc (H.ntr.mono hT)
  obtain ⟨η, h1, h2⟩ := exists_et F.cpt hT (fill_om c) H.cpt F.ac H.ac F.fib H.fib
  exact ⟨h₁, P₁, m, χ, β, η, H, m0, mh, bd, e, h1, h2⟩

namespace Pic
variable {h₁ m : ℝ} {P₁ χ η : ℂ → ℂ} {β : ℝ ≃o ℝ} (X : Pic c A r P h h₁ P₁ m χ β η)
include X

/-- `x` is the mark of the lift number 0 -/
def L (_X : Pic c A r P h h₁ P₁ m χ β η) (θ x : ℝ) : Prop :=
  Tendsto (fun y : ℝ => η (((-θ : ℝ) : ℂ) + y * I)) (𝓝[>] 0) (𝓝 (β x : ℂ))

lemma eta_int {z : ℂ} (hz : z ∈ S hf) (n : ℤ) : η (z + n) = η z + n := by
  simpa using Funnel.per_int (f := η) (c := 1) (fun z hz => by simpa using X.et.per z hz) hz n

lemma beta_int (x : ℝ) (n : ℤ) : β (x + n) = β x + n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih => push_cast at ih ⊢; rw [← add_assoc, X.bd.per, ih]; ring
  | pred i ih =>
    push_cast at ih ⊢
    have := X.bd.per (x + (-(i : ℝ) - 1))
    rw [show x + (-(i : ℝ) - 1) + 1 = x + -(i : ℝ) by ring, ih] at this; linarith

omit X in
lemma line_mem {θ y : ℝ} (h0 : 0 < y) (h1 : y < hf) : (((-θ : ℝ) : ℂ) + y * I) ∈ S hf :=
  Et.vl_mem ⟨h0, h1⟩

lemma line_eq {θ y : ℝ} (h0 : 0 < y) (h1 : y < hf) :
    P₁ (η (((-θ : ℝ) : ℂ) + y * I)) = Rb c θ (2 * π * y) := by
  rw [X.eq _ (line_mem h0 h1)]; unfold Ef; congr 1 <;> simp

lemma l_add {θ x : ℝ} (H : X.L θ x) (k : ℤ) : X.L (θ + k) (x - k) := by
  have h1 := H.add_const (-(k : ℂ))
  have e : ((β (x - k) : ℝ) : ℂ) = (β x : ℂ) + -(k : ℂ) := by
    have := X.beta_int x (-k); push_cast at this; rw [sub_eq_add_neg, this]; push_cast; ring
  unfold L; rw [e]
  refine h1.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hf_pos] with y hy
  have := X.eta_int (line_mem (θ := θ) hy.1 hy.2) (-k)
  push_cast at this ⊢
  rw [← this]; congr 1; ring

lemma l_mono {θ θ' x x' : ℝ} (H : X.L θ x) (H' : X.L θ' x') (hθ : θ < θ') : x' ≤ x := by
  have := mono X.et (neg_lt_neg hθ) H' H
  exact β.le_iff_le.1 this

lemma l_uniq {θ x x' : ℝ} (H : X.L θ x) (H' : X.L θ x') : x = x' := by
  have := tendsto_nhds_unique H H'
  exact β.injective (by exact_mod_cast this)

/-- each mark is the mark of a lift number 0 of `θ + k` -/
theorem l_of_rm {θ x : ℝ} (H : Rm c r P h θ x) : ∃ k : ℤ, X.L (θ + k) x :=
  by
  have hπ : (0 : ℝ) < 2 * π := by positivity
  obtain ⟨ε, h0, g, g1, g2, g3⟩ := H
  have him : Tendsto (fun s => (g s).im) (𝓝[>] 0) (𝓝 0) :=
    by
    have := (continuous_im.tendsto _).comp g3
    rw [ofReal_im] at this; exact this
  have ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 ε ∧ (g s).im < m :=
    (show ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 ε from Ioo_mem_nhdsGT h0).and
      (him.eventually_lt_const X.m0)
  obtain ⟨ε₁, e1, e2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ev
  have e1 : 0 < ε₁ := e1
  set ε' := min ε₁ 1
  have hε' : 0 < ε' := lt_min e1 one_pos
  have gm : ∀ s ∈ Ioo 0 ε', g s ∈ S m ∧ s ∈ Ioo 0 ε := fun s hs =>
    by
    have := e2 ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
    exact ⟨⟨(g2 s this.1).1.1, this.2⟩, this.1⟩
  have sm : ∀ s ∈ Ioo 0 ε', 0 < s / (2 * π) ∧ s / (2 * π) < hf := fun s hs =>
    ⟨div_pos hs.1 hπ, div_lt_div_of_pos_right (hs.2.trans_le (min_le_right _ _)) hπ⟩
  set C₀ : Set ℂ := {ζ | ζ.re ∈ Ioo 0 ε'} with hC₀
  have cC : Convex ℝ C₀ := (convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt ε')
  have eq :
    ∀ s ∈ Ioo 0 ε', P₁ (χ (g s)) = P₁ (η (((-θ : ℝ) : ℂ) + (s / (2 * π) : ℝ) * I)) :=
    fun s hs => by
    rw [X.comm _ (gm s hs).1, (g2 s (gm s hs).2).2, X.line_eq (sm s hs).1 (sm s hs).2];
    congr 1; field_simp
  have ms : ε' / 2 ∈ Ioo 0 ε' := ⟨by linarith, by linarith⟩
  have ma : ∀ s ∈ Ioo 0 ε', χ (g s) ∈ S h₁ := fun s hs => X.bd.hol.maps _ (gm s hs).1
  have mb : ∀ s ∈ Ioo 0 ε', η (((-θ : ℝ) : ℂ) + (s / (2 * π) : ℝ) * I) ∈ S h₁ := fun s hs =>
    X.et.maps (line_mem (sm s hs).1 (sm s hs).2)
  obtain ⟨k, hk⟩ := X.pl.fib _ (mb _ ms) _ (ma _ ms) (eq _ ms).symm
  have hP : ∀ z ∈ S h₁, P₁ (z + k) = P₁ z := fun z hz => by
    rw [Funnel.per_int (f := P₁) (c := 0)
        (fun z hz => by rw [X.pl.ac.period z hz, add_zero]) hz];
    ring
  have key :=
    X.pl.ac.uniq cC.isPreconnected (f := fun ζ => χ (g ζ.re)) (g := fun ζ =>
      η (((-θ : ℝ) : ℂ) + (ζ.re / (2 * π) : ℝ) * I) + k)
      (X.bd.hol.diff.continuousOn.comp
        (g1.comp continuous_re.continuousOn fun ζ hζ => (gm _ hζ).2) fun ζ hζ =>
        (gm _ hζ).1)
      ((X.et.hol.continuousOn.comp (g := η) (f := fun ζ : ℂ =>
            ((-θ : ℝ) : ℂ) + (ζ.re / (2 * π) : ℝ) * I) (by fun_prop) fun ζ hζ =>
            line_mem (sm _ hζ).1 (sm _ hζ).2).add
        continuousOn_const)
      (fun ζ hζ => ma _ hζ) (fun ζ hζ => by rw [hP _ (mb _ hζ)]; exact eq _ hζ) (t₀ :=
      ((ε' / 2 : ℝ) : ℂ)) (show _ ∈ Ioo 0 ε' by rw [ofReal_re]; exact ms)
      (by simp only [ofReal_re]; exact hk)
  refine ⟨-k, ?_⟩
  have h1 : Tendsto (fun y : ℝ => χ (g (2 * π * y))) (𝓝[>] 0) (𝓝 (β x : ℂ)) :=
    by
    have t1 : Tendsto (fun s => χ (g s)) (𝓝[>] 0) (𝓝 (β x : ℂ)) :=
      (X.bd.lim x).comp
        (tendsto_nhdsWithin_iff.2
          ⟨g3, by filter_upwards [Ioo_mem_nhdsGT hε'] with s hs using (gm s hs).1⟩)
    refine
      t1.comp
        (tendsto_nhdsWithin_iff.2
          ⟨?_, by filter_upwards [self_mem_nhdsWithin] with y hy using mul_pos hπ hy⟩)
    exact
      ((by fun_prop : Continuous fun y : ℝ => 2 * π * y).tendsto' 0 _ (by simp)).mono_left
        nhdsWithin_le_nhds
  refine h1.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show 0 < ε' / (2 * π) by positivity)] with y hy
  have hs : 2 * π * y ∈ Ioo 0 ε' :=
    ⟨mul_pos hπ hy.1, by rw [mul_comm]; exact (lt_div_iff₀ hπ).1 hy.2⟩
  have h2 := key ((2 * π * y : ℝ) : ℂ) (show _ ∈ Ioo 0 ε' by rw [ofReal_re]; exact hs)
  simp only [ofReal_re] at h2
  rw [h2, ← X.eta_int (line_mem (sm _ hs).1 (sm _ hs).2)]
  congr 1
  rw [show 2 * π * y / (2 * π) = y by field_simp]; push_cast; ring

/-- two marks in one turn belong to the same lift number -/
lemma same {θ₁ θ₂ u v : ℝ} (h1 : θ₁ < θ₂) (h2 : θ₂ < θ₁ + 1) (H2 : Rm c r P h θ₂ u)
    (H1 : Rm c r P h θ₁ v) (h3 : u < v) (h4 : v < u + 1) :
    ∃ a : ℤ, X.L (θ₂ + a) u ∧ X.L (θ₁ + a) v :=
  by
  obtain ⟨a, ha⟩ := X.l_of_rm H2
  obtain ⟨b, hb⟩ := X.l_of_rm H1
  have h5 : θ₁ + b < θ₂ + a := by
    by_contra! hcon
    rcases hcon.eq_or_lt with e | e
    · rw [← e] at hb; exact h3.ne (X.l_uniq ha hb)
    · exact absurd (X.l_mono ha hb e) (not_le.2 h3)
  have h6 : b ≤ a := by
    have : (b : ℝ) < a + 1 := by linarith
    exact Int.lt_add_one_iff.1 (by exact_mod_cast this)
  have h7 : a ≤ b := by
    by_contra! hcon
    have h8 : (b : ℝ) + 1 ≤ a := by exact_mod_cast hcon
    have h9 := X.l_add ha (-1)
    push_cast at h9
    have := X.l_mono hb h9 (by linarith)
    linarith
  obtain rfl := le_antisymm h6 h7
  exact ⟨b, ha, hb⟩

theorem between (hc : c ∈ M) {W : Set ℂ} (hW : W ⊆ r '' A) {θ₁ θ₂ u v : ℝ} {z z' : ℂ} (hz : z ∈ W)
    (hz' : z' ∈ W) (h1 : θ₁ < θ₂) (h2 : θ₂ < θ₁ + 1) (H2 : Rm c r P h θ₂ u) (H1 : Rm c r P h θ₁ v)
    (h3 : u < v) (h4 : v < u + 1) :
    ∀ s ∈ Ioo u v, ∀ᶠ w in 𝓝[S h] (s : ℂ), r (P w) ∈ Rgn c W z z' θ₁ θ₂ := fun s hs => by
  have Y := dynM hc
  have hWf : W ⊆ fill c := hW.trans (by have := X.pl.fill; rwa [image_id] at this)
  obtain ⟨a, L2, L1⟩ := X.same h1 h2 H2 H1 h3 h4
  obtain ⟨Z, z1, z2, z3, z4⟩ := btw X.et (show -(θ₂ + a) < -(θ₁ + a) by linarith) L2 L1
  have hhf := hf_pos
  -- the rays do not meet the region
  have off : ∀ w ∈ Z, ∀ θ : ℝ, (∀ k : ℤ, θ + k ∉ Ioo θ₁ θ₂) → ∀ t > 0, P₁ w ≠ Rb c θ t :=
      fun w hw θ hθ t ht e => by
    have h5 : t < 1 := by have := om_iff.1 (X.pl.ac.maps (z1 hw)).1; rwa [e, Btt.Rb_gr hc _ ht]
        at this
    have h6 : 0 < t / (2 * π) := by positivity
    have h7 : t / (2 * π) < hf := div_lt_div_of_pos_right h5 (by positivity)
    have e2 := X.line_eq (θ := θ) h6 h7
    rw [show 2 * π * (t / (2 * π)) = t by field_simp, ← e] at e2
    obtain ⟨k, hk⟩ := X.pl.fib _ (X.et.maps (line_mem h6 h7)) _ (z1 hw) e2
    rw [← X.eta_int (line_mem h6 h7)] at hk
    have h8 := (z3 _ (add_mem (line_mem h6 h7) k)).1 (hk ▸ hw)
    simp only [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero, intCast_re, mem_Ioo]
        at h8
    exact hθ (-k - a) (by push_cast; constructor <;> linarith [h8.1, h8.2])
  -- the box of the rays between
  set B := (fun q : ℝ × ℝ => Rb c q.1 q.2) '' (Ioo θ₁ θ₂ ×ˢ Ioi 0) with hB
  have mid : (θ₁ + θ₂) / 2 ∈ Ioo θ₁ θ₂ := ⟨by linarith, by linarith⟩
  have hBo : B ⊆ (W ∪ (ry (Rb c) z θ₁ ∪ ry (Rb c) z' θ₂))ᶜ := by
    rintro _ ⟨q, ⟨hq, hq'⟩, rfl⟩ h
    rcases h with h | h | h
    · exact Y.esc _ _ hq' (hWf h)
    · obtain ⟨k, hk⟩ := Y.ray_mem_ry (hWf hz) hq' h
      exact int_no (k := k) (by linarith [hq.1, hq.2]) (by linarith [hq.1])
    · obtain ⟨k, hk⟩ := Y.ray_mem_ry (hWf hz') hq' h
      exact int_no (k := -k) (by push_cast; linarith [hq.1, hq.2]) (by push_cast; linarith [hq.2])
  have nof : ∀ k : ℤ, θ₁ + k ∉ Ioo θ₁ θ₂ := fun k hk => int_no (k := -k) (by push_cast; linarith
      [hk.2]) (by push_cast; linarith [hk.1])
  have nof' : ∀ k : ℤ, θ₂ + k ∉ Ioo θ₁ θ₂ := fun k hk => int_no (k := k) (by linarith [hk.1])
      (by linarith [hk.2])
  have hZo : P₁ '' Z ⊆ (W ∪ (ry (Rb c) z θ₁ ∪ ry (Rb c) z' θ₂))ᶜ := by
    rintro _ ⟨w, hw, rfl⟩ h
    have h5 := (X.pl.ac.maps (z1 hw)).2
    rcases h with h | (h | ⟨t, ht, h⟩) | (h | ⟨t, ht, h⟩)
    · exact h5 (hW h)
    · exact h5 (by rw [h]; exact hW hz)
    · exact off w hw θ₁ nof t ht h.symm
    · exact h5 (by rw [h]; exact hW hz')
    · exact off w hw θ₂ nof' t ht h.symm
  have y0 : 0 < hf / 2 := by positivity
  have y1 : hf / 2 < hf := by linarith
  have mz : η (((-((θ₁ + θ₂) / 2 + a) : ℝ) : ℂ) + (hf / 2 : ℝ) * I) ∈ Z := (z3 _ (line_mem y0
      y1)).2 (by simp; constructor <;> linarith)
  have hZR : P₁ '' Z ⊆ Rgn c W z z' θ₁ θ₂ := by
    have cn : IsPreconnected (B ∪ P₁ '' Z) := by
      refine IsPreconnected.union (Rb c ((θ₁ + θ₂) / 2) (2 * π * (hf / 2))) ⟨(_, _), ⟨mid,
          mem_Ioi.2 (show 0 < 2 * π * (hf / 2) by positivity)⟩, rfl⟩ ⟨_, mz, ?_⟩ (Y.box_conn _ _)
          (z2.image _ (X.pl.ac.diff.continuousOn.mono z1))
      rw [X.line_eq y0 y1]; exact Y.add _ a (by positivity)
    exact subset_union_right.trans (cn.subset_connectedComponentIn (.inl ⟨((θ₁ + θ₂) / 2, 1),
        ⟨mid, mem_Ioi.2 one_pos⟩, rfl⟩) (union_subset hBo hZo))
  -- the low neighborhood
  have h5 := (tendsto_nhdsWithin_iff.2 ⟨X.bd.lim s,
    by filter_upwards [self_mem_nhdsWithin] with w hw using
    X.bd.hol.maps _ hw⟩ : Tendsto χ (𝓝[S m] (s : ℂ)) (𝓝[S h₁] (β s : ℂ))).eventually
    (z4 (β s) ⟨β.strictMono hs.1, β.strictMono hs.2⟩)
  have h6 : 𝓝[S h] (s : ℂ) ≤ 𝓝[S m] (s : ℂ) := by
    refine le_inf inf_le_left (le_principal_iff.2 ?_)
    have : ∀ᶠ w in 𝓝 (s : ℂ), w.im < m := (continuous_im.tendsto _).eventually_lt_const (by simpa
        using X.m0)
    filter_upwards [self_mem_nhdsWithin, this.filter_mono nhdsWithin_le_nhds] with w hw hw' using
        ⟨hw.1, hw'⟩
  filter_upwards [h5.filter_mono h6, h6 self_mem_nhdsWithin] with w h7 h8
  rw [← X.comm w h8]; exact hZR (mem_image_of_mem _ h7)
end Pic

/-- **The marks of all rays**, with the number of the lift. -/
theorem marks (hc : c ∈ M) (C : Dsk c D r A P h) :
    ∃ L : ℝ → ℝ → Prop,
      (∀ θ x, Rm c r P h θ x → ∃ k : ℤ, L (θ + k) x) ∧
        (∀ θ x, ∀ k : ℤ, L θ x → L (θ + k) (x - k)) ∧
          (∀ θ θ' x x', L θ x → L θ' x' → θ < θ' → x' ≤ x) ∧
            ∀ θ x x', L θ x → L θ x' → x = x' :=
  by
  obtain ⟨h₁, P₁, m, χ, β, η, X⟩ := exists_pic hc C
  exact
    ⟨X.L, fun _ _ H => X.l_of_rm H, fun _ _ k H => X.l_add H k, fun _ _ _ _ H H' h =>
      X.l_mono H H' h, fun _ _ _ H H' => X.l_uniq H H'⟩

/-- **Between two marks one is between the rays.** -/
theorem between (hc : c ∈ M) (C : Dsk c D r A P h) {W : Set ℂ} (hW : W ⊆ r '' A)
    {θ₁ θ₂ u v : ℝ} {z z' : ℂ} (hz : z ∈ W) (hz' : z' ∈ W) (h1 : θ₁ < θ₂) (h2 : θ₂ < θ₁ + 1)
    (H2 : Rm c r P h θ₂ u) (H1 : Rm c r P h θ₁ v) (h3 : u < v) (h4 : v < u + 1) :
    ∀ s ∈ Ioo u v, ∀ᶠ w in 𝓝[S h] (s : ℂ), r (P w) ∈ Rgn c W z z' θ₁ θ₂ :=
  by
  obtain ⟨h₁, P₁, m, χ, β, η, X⟩ := exists_pic hc C
  exact X.between hc hW hz hz' h1 h2 H2 H1 h3 h4

end MLC.Wr5
