/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SfG
public import LeanPool.MandelbrotLocalConnectivity.SfH
public import Mathlib.Topology.Metrizable.Urysohn

/-!
# Strips around disjoint proper lines

* `inj_nhds`: a locally injective map that is an embedding on `C` is injective on a neighborhood
  of `C`;
* `line_lift`: a proper simple line in a surface `T` with universal covering `P : ℂ → T` is `x ↦ P
  (k (x))` for a homeomorphism `k` of the plane;
* **`exists_strips`**: disjoint proper simple lines `ℓ i` in `T` are the center lines of disjoint
  strips.
-/

public section

open Set Filter Topology Metric Complex Function

namespace MLC.Sf
open MLC.Uz

/-- **Injectivity near a set.** -/
theorem inj_nhds {X T : Type} [MetricSpace X] [MetricSpace T] {f : X → T}
    (hf : Continuous f) {C : Set X} (hl : ∀ c ∈ C, ∃ R > 0, InjOn f (ball c R))
    (hC : IsEmbedding (C.domRestrict f)) : ∃ O : Set X, IsOpen O ∧ C ⊆ O ∧ InjOn f O :=
  by
  have h1 :
    ∀ c : C,
      ∃ R r : ℝ,
        0 < r ∧
          r ≤ R / 4 ∧
            InjOn f (ball (c : X) R) ∧
              ∀ c' : C, dist (f c') (f c) < 3 * r → dist (c' : X) c < R / 2 :=
    fun c => by
    obtain ⟨R, hR, hi⟩ := hl c c.property
    have h2 : ball c (R / 2) ∈ 𝓝 c := ball_mem_nhds _ (half_pos hR)
    rw [hC.isInducing.nhds_eq_comap, mem_comap] at h2
    obtain ⟨V, hV, hV'⟩ := h2
    obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
    refine
      ⟨R, min (R / 4) (ε / 3), lt_min (by linarith) (by linarith), min_le_left _ _, hi,
        fun c' hc' => ?_⟩
    exact
      hV'
        (hεV
          (show f c' ∈ ball (f c) ε from
            hc'.trans_le (by linarith [min_le_right (R / 4) (ε / 3)])))
  choose R r hr hrR hi hd using h1
  refine
    ⟨⋃ c : C, ball (c : X) (r c) ∩ f ⁻¹' ball (f c) (r c),
      isOpen_iUnion fun c => isOpen_ball.inter (isOpen_ball.preimage hf), fun c hc =>
      mem_iUnion.2 ⟨⟨c, hc⟩, mem_ball_self (hr _), mem_ball_self (hr _)⟩, ?_⟩
  have key :
    ∀ (c c' : C) (x x' : X),
      x ∈ ball (c : X) (r c) ∩ f ⁻¹' ball (f c) (r c) →
        x' ∈ ball (c' : X) (r c') ∩ f ⁻¹' ball (f c') (r c') →
          f x = f x' → r c' ≤ r c → x = x' :=
    fun c c' x x' hx hx' e hle =>
    by
    have h2 : dist (f c') (f c) < 3 * r c :=
      by
      have a1 : dist (f x) (f c) < r c := hx.2
      have a2 : dist (f x') (f c') < r c' := hx'.2
      have a3 := dist_triangle_left (f c') (f c) (f x)
      rw [e] at a3 a1; linarith [hr c]
    have h3 := hd c c' h2
    refine hi c (mem_ball.2 ?_) (mem_ball.2 ?_) e
    · have := mem_ball.1 hx.1; linarith [hrR c, hr c]
    · have := mem_ball.1 hx'.1; have := dist_triangle x' (c' : X) c; linarith [hrR c, hr c]
  intro x hx x' hx' e
  obtain ⟨c, hc⟩ := mem_iUnion.1 hx
  obtain ⟨c', hc'⟩ := mem_iUnion.1 hx'
  rcases le_total (r c') (r c) with h | h
  · exact key c c' x x' hc hc' e h
  · exact (key c' c x' x hc' hc e.symm h).symm

/-- **Lifts of proper lines** are standard lines, up to a homeomorphism of the plane. -/
theorem line_lift {T : Type} [TopologicalSpace T] {P : ℂ → T}
    (hP : IsCoveringMap P) (hs : Surjective P) {ℓ : ℝ → T} (hℓ : IsClosedEmbedding ℓ) :
    ∃ k : ℂ ≃ₜ ℂ, ∀ x : ℝ, P (k x) = ℓ x :=
  by
  obtain ⟨e, he⟩ := hs (ℓ 0)
  obtain ⟨L, ⟨-, h1⟩, -⟩ :=
    hP.existsUnique_continuousMap_lifts (⟨ℓ, hℓ.continuous⟩ : C(ℝ, T)) 0 e he
  have h1' : P ∘ L = ℓ := h1
  have h2 : IsClosedEmbedding L :=
    by
    have h3 : IsProperMap L :=
      isProperMap_of_comp_of_t2 L.continuous hP.continuous
        (by rw [h1']; exact hℓ.isProperMap)
    exact
      .of_continuous_injective_isClosedMap L.continuous
        (Injective.of_comp (f := P) (by rw [h1']; exact hℓ.injective)) h3.isClosedMap
  obtain ⟨k, hk⟩ := line_std h2
  exact ⟨k.symm, fun x => by rw [← hk x, k.symm_apply_apply]; exact congrFun h1' x⟩

/-- an open embedding of the line onto `(-1, 1)` -/
lemma exists_chi : ∃ χ : ℝ → ℝ, IsOpenEmbedding χ ∧ χ 0 = 0 ∧ ∀ y, |χ y| < 1 :=
  by
  let a : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).trans (Homeomorph.subRight 1)
  have ha : ∀ y, a y = 2 * y - 1 := fun _ => rfl
  refine
    ⟨fun y => a (lg.symm y),
      a.isOpenEmbedding.comp
        (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp lg.symm.isOpenEmbedding),
      ?_, fun y => ?_⟩
  · have : ((lg.symm 0 : Ioo (0 : ℝ) 1) : ℝ) = 2⁻¹ := Real.sigmoid_zero
    change a _ = 0
    rw [ha, this]; norm_num
  · change |a _| < 1
    rw [ha, abs_lt]; constructor <;> linarith [(lg.symm y).property.1, (lg.symm y).property.2]

/-- **Strips around proper lines.** -/
theorem exists_strips {T : Type} [TopologicalSpace T] [T2Space T] [SecondCountableTopology T]
    [LocallyCompactSpace T] [PathConnectedSpace T] (hT : Hyp T) {N : ℕ} {ℓ : Fin N → ℝ → T}
    (h : ∀ i, IsClosedEmbedding (ℓ i))
    (hd : ∀ i j, i ≠ j → Disjoint (range (ℓ i)) (range (ℓ j))) : ∃ X : Strips T N, ∀ i x, X.B (i,
        x, 0) = ℓ i x := by
  classical
  let _ : MetricSpace (Fin N) := TopologicalSpace.metrizableSpaceMetric (Fin N)
  let _ : MetricSpace T := TopologicalSpace.metrizableSpaceMetric T
  obtain ⟨P, hP, hs⟩ := hT.univ_cov
  choose k hk using fun i => line_lift hP hs (h i)
  let q : ℝ × ℝ ≃ₜ ℂ := equivRealProdCLM.toHomeomorph.symm
  have hq : ∀ x, q (x, 0) = x := fun x => Complex.ext rfl rfl
  let E : Fin N × ℝ × ℝ → T := fun z => P (k z.1 (q z.2))
  have hEl : IsLocalHomeomorph E := by
    have h1 : IsLocalHomeomorph fun z : Fin N × ℝ × ℝ => k z.1 (q z.2) := by
      rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
      intro z _
      have e1 : IsOpenEmbedding (Prod.mk z.1 : ℝ × ℝ → Fin N × ℝ × ℝ) := ⟨isEmbedding_prodMkRight
          z.1, by
        have : range (Prod.mk z.1 : ℝ × ℝ → Fin N × ℝ × ℝ) = Prod.fst ⁻¹' {z.1} := by
          ext w; exact ⟨by rintro ⟨x, rfl⟩; rfl, fun h => ⟨w.2, Prod.ext (Eq.symm h) rfl⟩⟩
        rw [this]; exact (isOpen_discrete _).preimage continuous_fst⟩
      have e2 : IsLocalHomeomorphOn ((fun z : Fin N × ℝ × ℝ => k z.1 (q z.2)) ∘ (Prod.mk z.1 : ℝ ×
          ℝ → Fin N × ℝ × ℝ)) univ := (q.trans (k z.1)).isLocalHomeomorph.isLocalHomeomorphOn
      exact e2.of_comp_right e1.isLocalHomeomorph.isLocalHomeomorphOn z ⟨z.2, trivial, rfl⟩
    exact hP.isLocalHomeomorph.comp h1
  have hE0 : ∀ i x, E (i, x, 0) = ℓ i x := fun i x => by change P (k i (q (x, 0))) = _; rw [hq, hk]
  let C : Set (Fin N × ℝ × ℝ) := {z | z.2.2 = 0}
  have hCc : IsClosed C := isClosed_singleton.preimage (continuous_snd.comp continuous_snd)
  have hEC : IsClosedEmbedding (C.domRestrict E) := by
    have hC : ∀ c : C, C.domRestrict E c = ℓ c.val.1 c.val.2.1 := fun ⟨⟨i, x, y⟩, hy⟩ => by
      obtain rfl : y = 0 := hy
      exact hE0 i x
    refine .of_continuous_injective_isClosedMap (hEl.continuous.comp continuous_subtypeVal)
        (fun c c' e => ?_) fun A hA => ?_
    · rw [hC, hC] at e
      obtain ⟨⟨i, x, y⟩, hy⟩ := c
      obtain ⟨⟨j, x', y'⟩, hy'⟩ := c'
      obtain rfl : y = 0 := hy
      obtain rfl : y' = 0 := hy'
      by_cases hij : i = j
      · subst hij; obtain rfl := (h i).injective e; rfl
      · exact absurd e (disjoint_left.1 (hd i j hij) ⟨x, rfl⟩ |> fun h1 h2 => h1 (h2 ▸ ⟨x', rfl⟩))
    · have h1 : C.domRestrict E '' A = ⋃ i, ℓ i '' ((fun x => (⟨(i, x, 0), rfl⟩ : C)) ⁻¹' A) := by
        ext t; constructor
        · rintro ⟨⟨⟨i, x, y⟩, hy⟩, hz, rfl⟩
          obtain rfl : y = 0 := hy
          exact mem_iUnion.2 ⟨i, x, hz, (hE0 i x).symm⟩
        · intro ht
          obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 ht
          exact ⟨_, hx, hE0 i x⟩
      rw [h1]
      exact isClosed_iUnion_of_finite fun i => (h i).isClosedMap _ (hA.preimage (by fun_prop))
  obtain ⟨O, hO, hCO, hOi⟩ := inj_nhds hEl.continuous (C := C) (fun c _ => by
    obtain ⟨U, hU, hcU, hUi⟩ := hEl.isLocallyInjective c
    obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 hU c hcU
    exact ⟨R, hR, fun a ha b hb e => hUi (hRU ha) (hRU hb) e⟩) hEC.isEmbedding
  -- the width
  let O' : Set (Fin N × ℝ × ℝ) := O ∩ {z | |z.2.2| < 1}
  have hO' : IsOpen O' := hO.inter (isOpen_lt (by fun_prop) continuous_const)
  let ρ : Fin N × ℝ → ℝ := fun p => infDist ((p.1, p.2, 0) : Fin N × ℝ × ℝ) O'ᶜ
  have hρ : Continuous ρ := (continuous_infDist_pt _).comp (by fun_prop)
  have hρ0 : ∀ p, 0 < ρ p := fun p => by
    have h1 : (O'ᶜ).Nonempty := ⟨(p.1, 0, 1), fun h => by simpa using h.2⟩
    refine (hO'.isClosed_compl.notMem_iff_infDist_pos h1).1 fun h => h ⟨hCO rfl, by simp⟩
  have hρO : ∀ i x y, |y| < ρ (i, x) → ((i, x, y) : Fin N × ℝ × ℝ) ∈ O := fun i x y hy => by
    by_contra hc
    have h1 : ((i, x, y) : Fin N × ℝ × ℝ) ∈ O'ᶜ := fun h => hc h.1
    have h2 := infDist_le_dist_of_mem (x := ((i, x, 0) : Fin N × ℝ × ℝ)) h1
    have h3 : dist ((i, x, 0) : Fin N × ℝ × ℝ) (i, x, y) = |y| := by simp [Prod.dist_eq]
    rw [h3] at h2; exact absurd hy (not_lt.2 h2)
  obtain ⟨χ, hχ, hχ0, hχ1⟩ := exists_chi
  let μ : Fin N × ℝ × ℝ → Fin N × ℝ × ℝ := fun z => (z.1, z.2.1, ρ (z.1, z.2.1) * χ z.2.2)
  have hρ' : Continuous fun z : Fin N × ℝ × ℝ => ρ (z.1, z.2.1) := hρ.comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd))
  have hμ : IsOpenEmbedding μ := by
    let a : (Fin N × ℝ × ℝ) ≃ₜ (Fin N × ℝ × ℝ) :=
      { toFun := fun z => (z.1, z.2.1, ρ (z.1, z.2.1) * z.2.2)
        invFun := fun z => (z.1, z.2.1, (ρ (z.1, z.2.1))⁻¹ * z.2.2)
        left_inv := fun z => by simp [(hρ0 _).ne']
        right_inv := fun z => by simp [(hρ0 _).ne']
        continuous_toFun := continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
            (hρ'.mul (continuous_snd.comp continuous_snd)))
        continuous_invFun := continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
            ((hρ'.inv₀ fun z => (hρ0 _).ne').mul (continuous_snd.comp continuous_snd))) }
    have h1 : IsOpenEmbedding (Prod.map id (Prod.map id χ) : Fin N × ℝ × ℝ → Fin N × ℝ × ℝ) :=
        .prodMap .id (.prodMap .id hχ)
    exact a.isOpenEmbedding.comp h1
  have hμO : ∀ z, μ z ∈ O := fun z => hρO _ _ _ (by
    rw [abs_mul, abs_of_pos (hρ0 _)]; exact mul_lt_of_lt_one_right (hρ0 _) (hχ1 _))
  have hμ0 : ∀ i x, μ (i, x, 0) = (i, x, 0) := fun i x => by simp [μ, hχ0]
  have hB : ∀ i x, (E ∘ μ) (i, x, 0) = ℓ i x := fun i x => by rw [comp_apply, hμ0, hE0]
  refine ⟨⟨E ∘ μ, .of_continuous_injective_isOpenMap (hEl.continuous.comp hμ.continuous)
      (fun z w e => hμ.injective (hOi (hμO z) (hμO w) e)) (hEl.isOpenMap.comp hμ.isOpenMap), ?_⟩,
      hB⟩
  have : (E ∘ μ) '' {z | z.2.2 = 0} = ⋃ i, range (ℓ i) := by
    ext t; constructor
    · rintro ⟨⟨i, x, _⟩, rfl, rfl⟩; exact mem_iUnion.2 ⟨i, x, (hB i x).symm⟩
    · intro ht; obtain ⟨i, x, rfl⟩ := mem_iUnion.1 ht; exact ⟨(i, x, 0), rfl, hB i x⟩
  rw [this]; exact isClosed_iUnion_of_finite fun i => (h i).isClosed_range

end MLC.Sf
