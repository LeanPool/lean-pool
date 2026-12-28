/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.FlA

/-!
# The class of the periodic lift

`Wave.near` and `Lifted.near` (`FlA`) ask for curves of one class in every neighborhood of two
little sets. The topological half gives this at time 0, with a fixed point `x₀` of the strip over
the star
point (`StarNear`). Here: **`near_lift`**, the same at time `t` upstairs, for the lift that takes
`x₀` into both little sets.

* `trap`: let `A` be an isolated part of `F⁻¹(B)`. A connected set that meets `A` and is mapped
  close to `B` stays close to `A`.
* `Little.iso_t`: `L t i` is an isolated part of the preimage of `L 0 (i + t)` under `𝐟^t`.
-/

public section

open Set Filter Topology Complex Metric Function

namespace MLC.Fl
open MLC.Funnel MLC.CanonProof MLC.Tw

/--
connected sets that are mapped close to `B` stay close to an isolated part `A` of `F⁻¹(B)`; it is
enough that they come close to `A` once
-/
theorem trap' {F : ℂ → ℂ} {V A B O W : Set ℂ} (hV : IsOpen V) (hF : ContinuousOn F V)
    (hA : IsCompact A) (hAV : A ⊆ V) (hO : IsOpen O) (hAO : A ⊆ O) (hi : O ∩ F ⁻¹' B ⊆ A)
    (hW : IsOpen W) (hAW : A ⊆ W) :
    ∃ O' W',
      IsOpen O' ∧
        B ⊆ O' ∧
          IsOpen W' ∧
            A ⊆ W' ∧
              ∀ T ⊆ V, IsPreconnected T → MapsTo F T O' → (T ∩ W').Nonempty → T ⊆ W :=
  by
  obtain ⟨M, m1, m2, m3⟩ :=
    exists_compact_between hA ((hO.inter hW).inter hV) fun x hx =>
      ⟨⟨hAO hx, hAW hx⟩, hAV hx⟩
  have h1 : IsCompact (F '' (M \ interior M)) :=
    (m1.diff isOpen_interior).image_of_continuousOn (hF.mono fun x hx => (m3 hx.1).2)
  refine
    ⟨(F '' (M \ interior M))ᶜ, interior M, h1.isClosed.isOpen_compl, ?_, isOpen_interior,
      m2, fun T hTV hT hTm hTA => ?_⟩
  · rintro x hx ⟨y, hy, rfl⟩
    exact hy.2 (m2 (hi ⟨(m3 hy.1).1.1, hx⟩))
  · have h2 : T ⊆ interior M ∪ Mᶜ := fun x hx =>
      by
      by_cases h : x ∈ M
      · exact .inl (by_contra fun h' => hTm hx ⟨x, ⟨h, h'⟩, rfl⟩)
      · exact .inr h
    have h3 :=
      hT.subset_left_of_subset_union isOpen_interior m1.isClosed.isOpen_compl
        (disjoint_left.2 fun x hx h => h (interior_subset hx)) h2 hTA
    exact fun x hx => (m3 (interior_subset (h3 hx))).1.2

theorem trap {F : ℂ → ℂ} {V A B O W : Set ℂ} (hV : IsOpen V) (hF : ContinuousOn F V)
    (hA : IsCompact A) (hAV : A ⊆ V) (hO : IsOpen O) (hAO : A ⊆ O) (hi : O ∩ F ⁻¹' B ⊆ A)
    (hW : IsOpen W) (hAW : A ⊆ W) :
    ∃ O',
      IsOpen O' ∧
        B ⊆ O' ∧ ∀ T ⊆ V, IsPreconnected T → MapsTo F T O' → (T ∩ A).Nonempty → T ⊆ W :=
  by
  obtain ⟨O', W', h1, h2, -, h4, h5⟩ := trap' hV hF hA hAV hO hAO hi hW hAW
  exact
    ⟨O', h1, h2, fun T t1 t2 t3 t4 =>
      h5 T t1 t2 t3 (t4.mono (inter_subset_inter_right _ h4))⟩

variable {p : ℕ} [NeZero p] {U : ℕ → Set ℂ} {C L : ℕ → ZMod p → Set ℂ} {fs is : ℕ → ℂ → ℂ}

theorem Little.iso_t (T : Tower p U C fs is) (H : Little U C L fs is) (t : ℕ) :
    ∀ i, ∃ O, IsOpen O ∧ L t i ⊆ O ∧ O ⊆ U t ∧ O ∩ ft fs 0 t ⁻¹' L 0 (i + t) ⊆ L t i := by
  induction t with
  | zero =>
    exact fun i => ⟨U 0, T.opn 0, H.sub' 0 i, Subset.rfl, fun z hz => by simpa using hz.2⟩
  | succ t ih =>
    intro i
    obtain ⟨O, o1, o2, o3⟩ := H.iso t i
    obtain ⟨O', q1, q2, q3, q4⟩ := ih (i + 1)
    refine
      ⟨O ∩ (U (t + 1) ∩ fs t ⁻¹' O'),
        o1.inter ((T.f_holo t).continuousOn.isOpen_inter_preimage (T.opn _) q1), fun z hz =>
        ⟨o2 hz, H.sub' _ i hz, q2 (H.cyc t i ▸ mem_image_of_mem _ hz)⟩, fun z hz => hz.2.1,
        fun z hz => o3 ⟨hz.1.1, q4 ⟨hz.1.2.2, ?_⟩⟩⟩
    have h1 : ft fs 0 (t + 1) z ∈ L 0 (i + (t + 1 : ℕ)) := hz.2
    rw [ft_succ, zero_add] at h1
    change ft fs 0 t (fs t z) ∈ L 0 (i + 1 + t)
    convert h1 using 2; push_cast; ring

/--
**The class of the periodic lift.** `H`: the class `b` has curves through the point over `x₀`,
whose two halves are close to `L 0 b.e` and to `L 0 b.f`. `Pt` is a lift of `P b.e` by `𝐟^t` that
takes `x₀` into
`L t b.e ∩ L t b.f`. Then the class of `Pt` has curves close to `L t b.e ∪ L t b.f`. -/
theorem near_lift (T : Tower p U C fs is) (HL : Little U C L fs is) {P : ZMod p → ℂ → ℂ}
    {h : ZMod p → ℝ} {b : Arc P h} {t : ℕ} (ht : (t : ZMod p) = 0) {Pt : ℂ → ℂ}
    (hc : ContinuousOn Pt (S (h b.e))) (hm : MapsTo Pt (S (h b.e)) (U t))
    (he : ∀ z ∈ S (h b.e), ft fs 0 t (Pt z) = P b.e z) {x₀ : ℂ} (h1 : Pt x₀ ∈ L t b.e)
    (h2 : Pt x₀ ∈ L t b.f)
    (H :
      ∀ O O',
        IsOpen O →
          IsOpen O' →
            L 0 b.e ⊆ O →
              L 0 b.f ⊆ O' →
                ∃ g,
                  Thr b g 0 1 ∧
                    g (1 / 2) = x₀ ∧
                      (∀ y ∈ Ioc (0 : ℝ) (1 / 2), P b.e (g y) ∈ O) ∧
                        ∀ y ∈ Ico (1 / 2 : ℝ) 1, P b.e (g y) ∈ O') :
    Near b Pt (L t b.e ∪ L t b.f) := by
  intro W hW hWL
  have hF : ContinuousOn (ft fs 0 t) (U t) := by have := (T.ft_holo 0 t).continuousOn; rwa
      [zero_add] at this
  have key :
    ∀ i,
      L t i ⊆ W →
        ∃ O',
          IsOpen O' ∧
            L 0 i ⊆ O' ∧
              ∀ Q ⊆ U t,
                IsPreconnected Q → MapsTo (ft fs 0 t) Q O' → (Q ∩ L t i).Nonempty → Q ⊆ W :=
    fun i hi => by
    obtain ⟨O, o1, o2, o3, o4⟩ := HL.iso_t T t i
    rw [ht, add_zero] at o4
    exact trap (T.opn t) hF (HL.cpt t i) (HL.sub' t i) o1 o2 o4 hW hi
  obtain ⟨O, o1, o2, o3⟩ := key b.e (subset_union_left.trans hWL)
  obtain ⟨O', q1, q2, q3⟩ := key b.f (subset_union_right.trans hWL)
  obtain ⟨g, g1, g2, g3, g4⟩ := H O O' o1 q1 o2 q2
  have hPg : ContinuousOn (fun y => Pt (g y)) (Ioo 0 1) := hc.comp g1.1 g1.2.1
  have s1 : Ioc (0 : ℝ) (1 / 2) ⊆ Ioo 0 1 := fun y hy => ⟨hy.1, by linarith [hy.2]⟩
  have s2 : Ico (1 / 2 : ℝ) 1 ⊆ Ioo 0 1 := fun y hy => ⟨by linarith [hy.1], hy.2⟩
  have k1 :=
    o3 ((fun y => Pt (g y)) '' Ioc 0 (1 / 2))
      (by rintro _ ⟨y, hy, rfl⟩; exact hm (g1.2.1 y (s1 hy)))
      (isPreconnected_Ioc.image _ (hPg.mono s1))
      (by rintro _ ⟨y, hy, rfl⟩; simp only [he _ (g1.2.1 y (s1 hy))]; exact g3 y hy)
      ⟨_, ⟨1 / 2, by norm_num, rfl⟩, by simp only [g2]; exact h1⟩
  have k2 :=
    q3 ((fun y => Pt (g y)) '' Ico (1 / 2) 1)
      (by rintro _ ⟨y, hy, rfl⟩; exact hm (g1.2.1 y (s2 hy)))
      (isPreconnected_Ico.image _ (hPg.mono s2))
      (by rintro _ ⟨y, hy, rfl⟩; simp only [he _ (g1.2.1 y (s2 hy))]; exact g4 y hy)
      ⟨_, ⟨1 / 2, by norm_num, rfl⟩, by simp only [g2]; exact h2⟩
  refine ⟨g, g1, fun y hy => ?_⟩
  rcases le_total y (1 / 2) with h | h
  · exact k1 ⟨y, ⟨hy.1, h⟩, rfl⟩
  · exact k2 ⟨y, ⟨h, hy.2⟩, rfl⟩

end MLC.Fl
