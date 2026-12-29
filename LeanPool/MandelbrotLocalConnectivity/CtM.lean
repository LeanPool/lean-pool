/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CtJ
public import LeanPool.MandelbrotLocalConnectivity.CtF
public import LeanPool.MandelbrotLocalConnectivity.SurfaceTrimD

/-!
# The last segment of an escaping lift, and lifts over the domain below the exit height

* `esc_push`: if `V = g⁻¹(U)`, `g = F 0 ∘ ⋯ ∘ F (n-1)`, then `g ∘ γ ℓ` leaves every compact subset
  of `U` for an escaping leaf `ℓ`.
* `last_seg` (for `EscData.d_last`): so there is a LAST height `m` with `g (γ ℓ m)` in a given
  compact set `A ⊆ U`; the last segment is `(m, s ℓ)`.
* `im_top` (for `EscData.lift_last`): in the annular cover, a curve whose image leaves every
  compact subset of `U` goes to the upper boundary line. It cannot oscillate.
* `under_contr`, `exists_lift_c`: the domain `{(x, y) : q < x < r, 0 < y < s x}` is contractible
  if `s` is bounded below by some `ε > 0`; nothing else is needed of `s`. So maps of it lift to
  coverings.
  This takes the place of the full rectangles in `SurfaceCoverM`.
-/

@[expose] public section

open Set Filter Topology Complex Metric Function

noncomputable section
namespace MLC.Ct
open MLC.Surf MLC.Tw
open Funnel (S)

/-! ## 1. The last segment -/

section Last
variable {F : ℕ → ℂ → ℂ} {x : ℕ → ℂ} {p : ℕ} [NeZero p] {K : ZMod p → Set ℂ} {n : ℕ}
  {U V : Set ℂ} {lw : ZMod p → ℝ} {Ce : ℝ} {D : Canon U K lw Ce} {φ : ℂ → ℂ}
  {K' : ZMod p → Set ℂ}

lemma ft_cont' (hF : ∀ k, Dbl (F k) (x k)) (k n : ℕ) : Continuous (ft F k n) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih => exact ih.comp (hF (k + n)).cont

lemma ft_proper (hF : ∀ k, Dbl (F k) (x k)) (k n : ℕ) : IsProperMap (ft F k n) := by
  induction n with
  | zero => exact isProperMap_id
  | succ n ih => exact ih.comp (hF (k + n)).proper

lemma esc_push (hF : ∀ k, Dbl (F k) (x k)) (hV : V = ft F 0 n ⁻¹' U) (Γ : Lifts D φ V K')
    {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Γ.Esc) {A : Set ℂ} (hA : A ⊆ U) (hAc : IsCompact A) :
    ∀ᶠ y in 𝓝[<] Γ.s ℓ, ft F 0 n (Γ.γ (ℓ, y)) ∉ A :=
  hℓ.2 (ft F 0 n ⁻¹' A) (hV ▸ preimage_mono hA) ((ft_proper hF 0 n).isCompact_preimage hAc)

lemma Lifts.cont_leaf (Γ : Lifts D φ V K') {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Lv D.XH) :
    ContinuousOn (fun y => Γ.γ (ℓ, y)) (Ioo 0 (Γ.s ℓ)) :=
  by
  have hc : Continuous fun y : ℝ => ((ℓ.2 : ℂ) + y * I) := by fun_prop
  have h1 :=
    (Γ.hol ℓ.1).continuousOn.comp hc.continuousOn (s := Ioo 0 (Γ.s ℓ)) fun y hy =>
      by
      refine ⟨leaf_mem hℓ ⟨hy.1, hy.2.trans_le (Γ.s_mem ℓ hℓ).2⟩, ?_⟩
      simpa using hy.2
  refine h1.congr fun y _ => ?_
  simp

end Last

/-! ## 2. The upper end of the annular cover -/

lemma cover_int {U 𝒦 K₀ : Set ℂ} {h : ℝ} {P : ℂ → ℂ} (H : Height.AnnularCover U 𝒦 K₀ h P)
    {z : ℂ} (hz : z ∈ S h) (m : ℤ) : P (z + m) = P z :=
  by
  have hS : ∀ m : ℤ, z + m ∈ S h := fun m => by simpa [S] using hz
  induction m with
  | zero => simp
  | succ i ih => rw [← ih, ← H.period _ (hS i)]; congr 1; push_cast; ring
  | pred i ih => rw [← ih, ← H.period _ (hS (-i - 1))]; congr 1; push_cast; ring

/--
**A curve that leaves the compact subsets of `U` goes to the upper boundary line of its annular
cover.**
-/
theorem im_top {U 𝒦 K₀ : Set ℂ} {h : ℝ} {P : ℂ → ℂ} (H : Height.AnnularCover U 𝒦 K₀ h P)
    (hK : K₀ ⊆ U) {ι : Type*} {l : Filter ι} {ψ : ι → ℂ} (hψ : ∀ᶠ y in l, ψ y ∈ S h)
    (hesc : ∀ A ⊆ U, IsCompact A → ∀ᶠ y in l, P (ψ y) ∉ A) :
    Tendsto (fun y => (ψ y).im) l (𝓝 h) :=
  by
  obtain ⟨hm, -⟩ := H.cover
  have hh := H.pos
  refine tendsto_order.2 ⟨fun r hr => ?_, fun r hr => hψ.mono fun y hy => hy.2.trans hr⟩
  have h1 : IsCompact (P '' (Icc 0 1 ×ℂ Icc (h / 4) r)) :=
    (isCompact_Icc.reProdIm isCompact_Icc).image_of_continuousOn
      (H.holo.continuousOn.mono fun z hz => ⟨by linarith [hz.2.1], hz.2.2.trans_lt hr⟩)
  have h2 : IsCompact (Funnel.Dc K₀ P (h / 4)) :=
    H.collar.isCompact_Dc (by linarith) (by linarith)
  have h3 : P '' (Icc 0 1 ×ℂ Icc (h / 4) r) ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩; exact (hm ⟨by linarith [hz.2.1], hz.2.2.trans_lt hr⟩).1
  have h4 : Funnel.Dc K₀ P (h / 4) ⊆ U :=
    by
    rintro z (hz | ⟨w, hw, rfl⟩)
    · exact hK hz
    · exact (hm ⟨hw.1, by linarith [hw.2]⟩).1
  filter_upwards [hψ, hesc _ (union_subset h4 h3) (h2.union h1)] with y hy hn
  by_contra hyr
  push Not at hyr
  refine hn ?_
  rcases le_or_gt (ψ y).im (h / 4) with h5 | h5
  · exact .inl (.inr ⟨_, ⟨hy.1, h5⟩, rfl⟩)
  · refine
      .inr
        ⟨ψ y + ((-⌊(ψ y).re⌋ : ℤ) : ℂ),
          ⟨⟨?_, ?_⟩, by simpa using h5.le, by simpa using hyr⟩, cover_int H hy _⟩
    · simp; linarith [Int.floor_le (ψ y).re]
    · simp; linarith [Int.lt_floor_add_one (ψ y).re]

/-! ## 3. The domain below a function -/

/-- the points over `(q, r)` below `s` -/
def Und (q r : ℝ) (s : ℝ → ℝ) : Set ℂ := {w | w.re ∈ Ioo q r ∧ w.im ∈ Ioo 0 (s w.re)}

/--
`s` need not be continuous or measurable: push down to the height `ε`, then along the horizontal
line.
-/
theorem under_contr {q r ε : ℝ} {s : ℝ → ℝ} (hqr : q < r) (hε : 0 < ε)
    (hs : ∀ x ∈ Ioo q r, ε < s x) : ContractibleSpace (Und q r s) :=
  by
  rw [contractible_iff_id_nullhomotopic]
  let c : ℝ := (q + r) / 2
  have hc : c ∈ Ioo q r := ⟨by simp only [c]; linarith, by simp only [c]; linarith⟩
  have m1 :
    ∀ (t : unitInterval) (w : Und q r s),
      ((w.val.re : ℂ) + ((1 - t) * w.val.im + t * ε : ℝ) * I) ∈ Und q r s :=
    fun t w => by
    have h1 := w.property.1; have h2 := w.property.2; have h3 := hs _ h1; have t0 : (0 : ℝ) ≤ t :=
        t.property.1;
    have t1 : (0 : ℝ) ≤ 1 - t := sub_nonneg.2 t.property.2
    refine ⟨by rw [re_pt]; exact h1, ?_⟩
    rw [re_pt, im_pt]
    exact (convex_Ioo 0 (s w.val.re)) h2 ⟨hε, h3⟩ t1 t0 (sub_add_cancel _ _)
  have m2 :
    ∀ (t : unitInterval) (w : Und q r s),
      ((((1 - t) * w.val.re + t * c : ℝ) : ℂ) + (ε : ℝ) * I) ∈ Und q r s :=
    fun t w => by
    have h1 := w.property.1; have t0 : (0 : ℝ) ≤ t := t.property.1;
    have t1 : (0 : ℝ) ≤ 1 - t := sub_nonneg.2 t.property.2
    have h2 : (1 - (t : ℝ)) * w.val.re + t * c ∈ Ioo q r :=
      (convex_Ioo q r) h1 hc t1 t0 (sub_add_cancel _ _)
    exact ⟨by rw [re_pt]; exact h2, by rw [re_pt, im_pt]; exact ⟨hε, hs _ h2⟩⟩
  let mid : C(Und q r s, Und q r s) := ⟨fun w => ⟨_, m1 1 w⟩, by fun_prop⟩
  let pt : Und q r s := ⟨(c : ℂ) + (ε : ℝ) * I, by
    change (↑c + ↑ε * I : ℂ).re ∈ Ioo q r ∧
      0 < (↑c + ↑ε * I : ℂ).im ∧ (↑c + ↑ε * I : ℂ).im < s (↑c + ↑ε * I : ℂ).re
    rw [re_pt, im_pt]
    exact ⟨hc, hε, hs _ hc⟩⟩
  have H1 : (ContinuousMap.id (Und q r s)).Homotopic mid :=
    ⟨{  toFun := fun z => ⟨_, m1 z.1 z.2⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun w => Subtype.ext (by simp)
        map_one_left := fun w => rfl }⟩
  have H2 : mid.Homotopic (ContinuousMap.const _ pt) :=
    ⟨{  toFun := fun z => ⟨_, m2 z.1 z.2⟩
        continuous_toFun := by fun_prop
        map_zero_left := fun w => Subtype.ext (by simp [mid])
        map_one_left := fun w => Subtype.ext (by simp [pt]) }⟩
  exact ⟨pt, H1.trans H2⟩

/-- `Surf.exists_lift` for a contractible open set in place of a convex one -/
theorem exists_lift_c {E X E' : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {G : E → X} {T : Set X}
    (h : IsCoveringMapOn G T) {C : Set E'} [ContractibleSpace C] (hCo : IsOpen C)
    {f : E' → X} (hf : ContinuousOn f C) (hfT : MapsTo f C T) {a : E'} (ha : a ∈ C) {e : E}
    (he : G e = f a) : ∃ F : E' → E, ContinuousOn F C ∧ F a = e ∧ ∀ x ∈ C, G (F x) = f x :=
  by
  classical
  have : LocallyPathConnectedSpace C := hCo.locallyPathConnectedSpace
  obtain ⟨F, ⟨h1, h2⟩, -⟩ :=
    h.isCoveringMap_restrictPreimage.existsUnique_continuousMap_lifts
      ⟨fun x : C => (⟨f x, hfT x.property⟩ : T),
        (continuousOn_iff_continuous_domRestrict.1 hf).subtype_mk _⟩
      ⟨a, ha⟩ ⟨e, by rw [mem_preimage, he]; exact hfT ha⟩ (Subtype.ext he)
  refine ⟨fun x => if hx : x ∈ C then (F ⟨x, hx⟩).val else e, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtypeVal.comp F.continuous).congr fun x => ?_
    simp [Set.domRestrict]
  · simp [ha, h1]
  · intro x hx; simp only [hx, dite_true]; exact congrArg Subtype.val (congrFun h2 ⟨x, hx⟩)

end MLC.Ct
