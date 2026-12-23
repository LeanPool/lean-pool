/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Pure.Separated.Prelude
public import LeanPool.SolaUnique.Paper.Pure.Patch.Boundary
public import LeanPool.SolaUnique.Paper.Pure.Foldlem
public import LeanPool.SolaUnique.Library.Geometry.LipschitzDomain.Extension
public import LeanPool.SolaUnique.Library.Geometry.ChartPullback.Integral
public import LeanPool.SolaUnique.Library.Common.Sobolev.DomainRestriction
public import Mathlib.Analysis.Calculus.Rademacher
public import LeanPool.SolaUnique.Paper.Ratio.Localprop
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Separated: Step2 -/

public section

open Filter MeasureTheory Topology
open scoped ContDiff NNReal

namespace PLaplace.Paper.prop_separated

private theorem restrict_recession {n : ℕ} {Ω Q : TopologicalSpace.Opens (Fin n → ℝ)}
    (hQ : Q ≤ Ω) {p : ℝ} {hp : 2 < p} {hpn : p < n}
    {b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    (hb : IsCenteredFieldWithRecessionRate Ω p hp hpn b) :
    IsCenteredFieldWithRecessionRate Q p hp hpn b := by
  have hμ := Measure.restrict_mono (μ := (volume : Measure (Fin n → ℝ))) hQ le_rfl
  have carat : ∀ a, IsCaratheodory Ω a → IsCaratheodory Q a :=
    fun _ ha => ⟨fun z => (ha.1 z).mono_measure hμ, ae_mono hμ ha.2⟩
  obtain ⟨ν, Λ, hν, hνΛ, ⟨hbM, hbν, hbν1, hbΛ1, hbstr⟩,
    A, E, rate, heq, hA, hE, hAhom, hbdd, hant, hnon, herr, hint⟩ := hb
  exact ⟨ν, Λ, hν, hνΛ, ⟨carat _ hbM, hbν, hbν1, hbΛ1, ae_mono hμ hbstr⟩,
    A, E, rate, fun x hx => heq x (hQ hx), carat _ hA, carat _ hE, ae_mono hμ hAhom,
    hbdd, hant, hnon, ae_mono hμ herr, hint⟩

private theorem restrict_patch_sign {n : ℕ} (Q : TopologicalSpace.Opens (Fin n → ℝ))
    (p : ℝ) [Fact (1 ≤ p)] (ms : Fin 2 → ℕ → Radon.LocalSigned Q) (m : Radon.LocalSigned Q)
    (htype : (∃ i : Fin 4,
      (∀ ι j, (if i = 0 ∨ i = 2 then (ms ι j).neg else (ms ι j).pos) = 0) ∧
      (if i = 0 ∨ i = 2 then m.neg else m.pos) = 0 ∧
      ((i = 0 ∨ i = 1) → ∀ E : Set Q, MeasurableSet E →
        IsPolar p (Subtype.val '' E) → (if i = 0 ∨ i = 2 then m.pos else m.neg) E = 0) ∧
      ((i = 2 ∨ i = 3) → ∃ E : Set Q, MeasurableSet E ∧
        IsPolar p (Subtype.val '' E) ∧ (if i = 0 ∨ i = 2 then m.pos else m.neg) Eᶜ = 0)) ∨
      (m.pos = 0 ∧ m.neg = 0 ∧ ∀ᶠ j in atTop, ∀ ι, (ms ι j).pos = 0 ∧ (ms ι j).neg = 0)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      (∀ D : TopologicalSpace.Opens (Fin n → ℝ), IsCompact (closure D.1) → closure D.1 ⊆ Q →
        ∃ jD : ℕ, ∀ i : Fin 2, i.val < 2 → ∀ j : ℕ, jD ≤ j →
          (σ = 1 → (ms i j).neg (Subtype.val ⁻¹' D.1) = 0) ∧
          (σ = -1 → (ms i j).pos (Subtype.val ⁻¹' D.1) = 0)) ∧
      ((∃ N : Set Q, MeasurableSet N ∧ IsPolar p (Subtype.val '' N) ∧
          m.pos Nᶜ = 0 ∧ m.neg Nᶜ = 0) ∨
        (∀ E : Set Q, MeasurableSet E → IsPolar p (Subtype.val '' E) →
          m.pos E = 0 ∧ m.neg E = 0)) := by
  rcases htype with ⟨i, hs, hzero, hd, hc⟩ | ⟨hpos, hneg, hev⟩
  · refine ⟨separationSign i, ?_, ?_, ?_⟩
    · unfold separationSign
      split <;> simp
    · intro D _ _
      refine ⟨0, fun ι _ j _ => ?_⟩
      have hz := hs ι j
      by_cases hi : i = 0 ∨ i = 2
      · rw [ite_eq_left hi] at hz
        norm_num [separationSign, hi, hz]
      · rw [ite_eq_right hi] at hz
        norm_num [separationSign, hi, hz]
    · fin_cases i
      · have hd₀ := hd (by decide)
        right
        norm_num at hzero hd₀
        exact fun E hE hpE => ⟨hd₀ E hE hpE, by simp [hzero]⟩
      · have hd₁ := hd (by decide)
        right
        norm_num at hzero hd₁
        exact fun E hE hpE => ⟨by simp [hzero], hd₁ E hE hpE⟩
      · obtain ⟨E, hE, hpE, hz⟩ := hc (by decide)
        left
        norm_num at hzero hz
        exact ⟨E, hE, hpE, hz, by simp [hzero]⟩
      · obtain ⟨E, hE, hpE, hz⟩ := hc (by decide)
        left
        norm_num at hzero hz
        exact ⟨E, hE, hpE, by simp [hzero], hz⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine ⟨1, Or.inl rfl, fun D _ _ => ⟨N, fun ι _ j hj => ?_⟩, Or.inr ?_⟩
    · norm_num [(hN j hj ι).2]
    · intro E _ _
      simp [hpos, hneg]

private theorem absLast_of_ne {d : ℕ} (y : Fin (d + 1) → ℝ) {i : Fin (d + 1)}
    (hi : i ≠ Fin.last d) : X8_absLast y i = y i := by
  by_cases h : 0 ≤ y (Fin.last d)
  · rw [X8_absLast_of_nonneg h]
  · rw [X8_absLast_of_neg (not_le.mp h), X4_reflectLast_apply, ite_eq_right hi]

private theorem absLast_reflect {d : ℕ} (y : Fin (d + 1) → ℝ) :
    X8_absLast (reflectLast y) = X8_absLast y := by
  funext i
  by_cases hi : i = Fin.last d
  · subst i
    rw [X8_absLast_last, X8_absLast_last, X4_reflectLast_last, abs_neg]
  · rw [absLast_of_ne _ hi, absLast_of_ne _ hi, X4_reflectLast_apply, ite_eq_right hi]

private theorem absLast_lipschitz {d : ℕ} : LipschitzWith 1 (X8_absLast (k := d)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [NNReal.coe_one, one_mul]
  apply (dist_pi_le_iff (dist_nonneg : 0 ≤ dist x y)).2
  intro i
  by_cases hi : i = Fin.last d
  · subst i
    rw [X8_absLast_last, X8_absLast_last]
    have h : dist (|x (Fin.last d)|) (|y (Fin.last d)|) ≤ dist (x (Fin.last d)) (y (Fin.last d))
        := by
      simp only [Real.dist_eq]
      exact abs_abs_sub_abs_le_abs_sub _ _
    exact h.trans (dist_le_pi_dist x y (Fin.last d))
  · rw [absLast_of_ne _ hi, absLast_of_ne _ hi]
    exact dist_le_pi_dist x y i

private theorem inv_last_nonneg {d : ℕ} {Ω : TopologicalSpace.Opens (Fin (d + 1) → ℝ)}
    {Ψ : OpenPartialHomeomorph (Fin (d + 1) → ℝ) (Fin (d + 1) → ℝ)}
    {O : Set (Fin (d + 1) → ℝ)} (hO : IsFoldPatch Ω Ψ O) {y : Fin (d + 1) → ℝ}
    (hy : y ∈ Ψ.symm '' O) : 0 ≤ y (Fin.last d) := by
  obtain ⟨x, hx, rfl⟩ := hy
  have hx' := hO.2.1 hx
  have hs := Ψ.map_target hx'.1
  by_contra! hneg
  obtain ⟨hsource, _, _, _, hlow⟩ := hO.1
  have himg : Ψ (Ψ.symm x) ∈ Ψ.target \ closure (Ω : Set (Fin (d + 1) → ℝ)) := by
    rw [← hlow]
    exact ⟨Ψ.symm x, ⟨hsource ▸ hs, hneg⟩, rfl⟩
  exact himg.2 ((Ψ.right_inv hx'.1).symm ▸ hx'.2)

private theorem absLast_mem_patch {d : ℕ} {Ω : TopologicalSpace.Opens (Fin (d + 1) → ℝ)}
    {Ψ : OpenPartialHomeomorph (Fin (d + 1) → ℝ) (Fin (d + 1) → ℝ)}
    {O : Set (Fin (d + 1) → ℝ)} (hO : IsFoldPatch Ω Ψ O) {y : Fin (d + 1) → ℝ}
    (hy : y ∈ foldedPatch Ω Ψ O hO) : X8_absLast y ∈ Ψ.symm '' O := by
  rcases hy with hy | ⟨z, hz, rfl⟩
  · simpa only [X8_absLast_of_nonneg (inv_last_nonneg hO hy)] using hy
  · simpa only [absLast_reflect, X8_absLast_of_nonneg (inv_last_nonneg hO hz)] using hz

private theorem fold_value {d : ℕ} {Ω : TopologicalSpace.Opens (Fin (d + 1) → ℝ)}
    {Ψ : OpenPartialHomeomorph (Fin (d + 1) → ℝ) (Fin (d + 1) → ℝ)}
    {O : Set (Fin (d + 1) → ℝ)} (hO : IsFoldPatch Ω Ψ O)
    (v : (Fin (d + 1) → ℝ) → ℝ) {y : Fin (d + 1) → ℝ}
    (hy : y ∈ foldedPatch Ω Ψ O hO) : foldFunction Ω Ψ O hO v y = v (Ψ (X8_absLast y)) := by
  rw [foldFunction, ite_eq_left hy]
  by_cases h : 0 ≤ y (Fin.last d)
  · rw [ite_eq_left h, X8_absLast_of_nonneg h]
  · rw [ite_eq_right h, X8_absLast_of_neg (not_le.mp h)]

private theorem fold_cutoff {d : ℕ} {Ω : TopologicalSpace.Opens (Fin (d + 1) → ℝ)}
    {Ψ : OpenPartialHomeomorph (Fin (d + 1) → ℝ) (Fin (d + 1) → ℝ)}
    {B : TopologicalSpace.Opens (Fin (d + 1) → ℝ)} (hB : B ≤ ⟨Ψ.target, Ψ.open_target⟩)
    (hO : IsFoldPatch Ω Ψ ((B : Set (Fin (d + 1) → ℝ)) ∩ closure (Ω : Set (Fin (d + 1) → ℝ))))
    {L₁ L₂ : NNReal} (hL : LipPair Ψ L₁ L₂)
    (η : (Fin (d + 1) → ℝ) → ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ B) (hη0 : ∀ x, 0 ≤ η x) :
    let O := (B : Set (Fin (d + 1) → ℝ)) ∩ closure (Ω : Set (Fin (d + 1) → ℝ))
    let Q := foldedPatch Ω Ψ O hO
    let ζ := foldFunction Ω Ψ O hO η
    (∀ y, 0 ≤ ζ y) ∧ (∃ L : NNReal, LipschitzWith L ζ) ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ Q := by
  let O := (B : Set (Fin (d + 1) → ℝ)) ∩ closure (Ω : Set (Fin (d + 1) → ℝ))
  let Q := foldedPatch Ω Ψ O hO
  let ζ := foldFunction Ω Ψ O hO η
  have hζval (y : Fin (d + 1) → ℝ) (hy : y ∈ Q) : ζ y = η (Ψ (X8_absLast y)) :=
    fold_value hO η hy
  have hQo : IsOpen Q := foldedPatch_isOpen Ω Ψ O hO
  let C₀ := tsupport η ∩ closure (Ω : Set (Fin (d + 1) → ℝ))
  let C₁ := Ψ.symm '' C₀
  let C := C₁ ∪ reflectLast '' C₁
  have hC₀O : C₀ ⊆ O := fun _ hx => ⟨hηs hx.1, hx.2⟩
  have hC₁ : IsCompact C₁ := (hηc.inter_right isClosed_closure).image_of_continuousOn
    (Ψ.continuousOn_symm.mono (fun _ hx => hB (hηs hx.1)))
  have hC : IsCompact C := hC₁.union (hC₁.image X4_continuous_reflectLast)
  have hCQ : C ⊆ Q := Set.union_subset_union (Set.image_mono hC₀O)
    (Set.image_mono (Set.image_mono hC₀O))
  have hzero : ∀ y ∉ C, ζ y = 0 := by
    intro y hy
    by_cases hq : y ∈ Q
    · rw [hζval y hq]
      obtain ⟨x, hx, hx'⟩ := absLast_mem_patch hO hq
      have hxval : Ψ (X8_absLast y) = x := by rw [← hx', Ψ.right_inv (hB hx.1)]
      rw [hxval]
      apply image_eq_zero_of_notMem_tsupport
      intro hxs
      apply hy
      have hmem : X8_absLast y ∈ C₁ := ⟨x, ⟨hxs, hx.2⟩, hx'⟩
      by_cases hnn : 0 ≤ y (Fin.last d)
      · rw [X8_absLast_of_nonneg hnn] at hmem
        exact Or.inl hmem
      · rw [X8_absLast_of_neg (not_le.mp hnn)] at hmem
        exact Or.inr ⟨reflectLast y, hmem, X4_reflectLast_reflectLast y⟩
    · exact ite_eq_right hq
  have hsup : tsupport ζ ⊆ C := closure_minimal (fun y hy => by
    by_contra hn
    exact hy (hzero y hn)) hC.isClosed
  have hnon y : 0 ≤ ζ y := by
    by_cases hy : y ∈ Q
    · rw [hζval y hy]
      exact hη0 _
    · rw [hzero y (fun h => hy (hCQ h))]
  refine ⟨hnon, ?_, hC.of_isClosed_subset (isClosed_tsupport _) hsup, hsup.trans hCQ⟩
  obtain ⟨L, hLη⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hηc hη (by simp)
  have hpoints : Set.MapsTo X8_absLast Q Ψ.source := by
    intro y hy
    obtain ⟨x, hx, hx'⟩ := absLast_mem_patch hO hy
    rw [← hx']
    exact Ψ.map_target (hB hx.1)
  have hcomp := (hLη.comp_lipschitzOnWith (X8_lipschitzOnWith hL.1)).comp
    absLast_lipschitz.lipschitzOnWith hpoints
  have hLQ : LipschitzOnWith (L * (L₁ * (d + 1 : ℕ)) * 1) ζ Q := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [hζval x hx, hζval y hy]
    exact hcomp.dist_le_mul x hx y hy
  obtain ⟨ε, hε, hεQ⟩ := hC.exists_thickening_subset_open hQo hCQ
  obtain ⟨M, hM⟩ := hηc.exists_bound_of_continuous hη.continuous
  let A : NNReal := max (L * (L₁ * (d + 1 : ℕ)) * 1) (M / ε).toNNReal
  have hcross : ∀ x y, x ∈ Q → y ∉ Q → dist (ζ x) (ζ y) ≤ (A : ℝ) * dist x y := by
    intro x y hx hy
    rw [hzero y (fun h => hy (hCQ h)), dist_zero_right]
    by_cases hxC : x ∈ C
    · have hεd : ε ≤ dist x y := le_of_not_gt (fun h => hy (hεQ
        (Metric.mem_thickening_iff.2 ⟨x, hxC, dist_comm x y ▸ h⟩)))
      have hbound : ‖ζ x‖ ≤ M := by rw [hζval x hx]; exact hM _
      have hA : M / ε ≤ (A : ℝ) :=
        (Real.le_coe_toNNReal _).trans (by
          exact_mod_cast (show (M / ε).toNNReal ≤ A from le_max_right _ _))
      exact hbound.trans (((div_le_iff₀ hε).1 hA).trans (mul_le_mul_of_nonneg_left hεd A.2))
    · rw [hzero x hxC, norm_zero]
      positivity
  refine ⟨A, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  change dist (ζ x) (ζ y) ≤ (A : ℝ) * dist x y
  by_cases hx : x ∈ Q <;> by_cases hy : y ∈ Q
  · exact (hLQ.dist_le_mul x hx y hy).trans (mul_le_mul_of_nonneg_right
      (show ((L * (L₁ * (d + 1 : ℕ)) * 1 : NNReal) : ℝ) ≤ A by exact_mod_cast le_max_left _ _)
      dist_nonneg)
  · exact hcross x y hx hy
  · rw [dist_comm (ζ x), dist_comm x]
    exact hcross y x hy hx
  · rw [hzero x (fun h => hx (hCQ h)), hzero y (fun h => hy (hCQ h)), dist_self]
    positivity

private theorem fold_preimage_invariant {d : ℕ} (Ω : TopologicalSpace.Opens (Fin (d + 1) → ℝ))
    (Ψ : OpenPartialHomeomorph (Fin (d + 1) → ℝ) (Fin (d + 1) → ℝ))
    (O : Set (Fin (d + 1) → ℝ)) (hO : IsFoldPatch Ω Ψ O) :
    reflectLast ⁻¹' foldedPatch Ω Ψ O hO = foldedPatch Ω Ψ O hO := by
  ext y
  constructor
  · intro hy
    rw [← foldedPatch_reflect Ω Ψ O hO]
    exact ⟨reflectLast y, hy, X4_reflectLast_reflectLast y⟩
  · intro hy
    change reflectLast y ∈ foldedPatch Ω Ψ O hO
    rw [← foldedPatch_reflect Ω Ψ O hO]
    exact ⟨y, hy, rfl⟩

private theorem fold_upper_image {d : ℕ} (Ω : TopologicalSpace.Opens (Fin (d + 1) → ℝ))
    (Ψ : OpenPartialHomeomorph (Fin (d + 1) → ℝ) (Fin (d + 1) → ℝ))
    (O : Set (Fin (d + 1) → ℝ)) (hO : IsFoldPatch Ω Ψ O) :
    ⇑Ψ '' (foldedPatch Ω Ψ O hO ∩ {y | 0 < y (Fin.last d)}) = O ∩ Ω := by
  obtain ⟨hsource, _, hup, _, _⟩ := hO.1
  rw [← hsource] at hup
  ext x
  constructor
  · rintro ⟨y, ⟨hy, hpos⟩, rfl⟩
    obtain ⟨z, hz, hz'⟩ := absLast_mem_patch hO hy
    rw [X8_absLast_of_nonneg hpos.le] at hz'
    have ht := (hO.2.1 hz).1
    have hsrc : y ∈ Ψ.source := hz' ▸ Ψ.map_target ht
    have hx : Ψ y ∈ Ψ.target ∩ Ω := hup ▸ ⟨y, ⟨hsrc, hpos⟩, rfl⟩
    exact ⟨by rw [← hz', Ψ.right_inv ht]; exact hz, hx.2⟩
  · rintro ⟨hx, hxΩ⟩
    have ht := (hO.2.1 hx).1
    have he : x ∈ ⇑Ψ '' (Ψ.source ∩ {y | 0 < y (Fin.last d)}) := hup.symm ▸ ⟨ht, hxΩ⟩
    obtain ⟨y, ⟨hsrc, hpos⟩, rfl⟩ := he
    exact ⟨y, ⟨Or.inl ⟨Ψ y, hx, Ψ.left_inv hsrc⟩, hpos⟩, rfl⟩

private theorem folded_chart_integral {d : ℕ}
    {Ψ : OpenPartialHomeomorph (Fin (d + 1) → ℝ) (Fin (d + 1) → ℝ)}
    {A B : NNReal} (hlip : LipPair Ψ A B) (Q V : TopologicalSpace.Opens (Fin (d + 1) → ℝ))
    (hQsub : (Q : Set (Fin (d + 1) → ℝ)) ⊆ Ψ.source) (hR : reflectLast ⁻¹' (Q : Set (Fin (d + 1)
        → ℝ)) = Q)
    (himg : ⇑Ψ '' ((Q ⊓ upperHalfSpace d : TopologicalSpace.Opens _) : Set (Fin (d + 1) → ℝ)) =
        (V : Set (Fin (d + 1) → ℝ)))
    {F f : (Fin (d + 1) → ℝ) → ℝ} (hF : IntegrableOn F (Q : Set (Fin (d + 1) → ℝ)))
    (hupper : ∀ᵐ y ∂volume.restrict ((Q ⊓ upperHalfSpace d : TopologicalSpace.Opens _) : Set
        (Fin (d + 1) → ℝ)),
      F y = |(chartJacobian Ψ y).det| * f (Ψ y))
    (heven : (fun y => F (reflectLast y)) =ᵐ[volume.restrict (Q : Set (Fin (d + 1) → ℝ))] F) :
    IntegrableOn f (V : Set (Fin (d + 1) → ℝ)) ∧ (∫ y in (Q : Set (Fin (d + 1) → ℝ)), F y) = 2 *
        ∫ x in (V : Set (Fin (d + 1) → ℝ)), f x := by
  let H := Q ⊓ upperHalfSpace d
  have hHQ : (H : Set (Fin (d + 1) → ℝ)) ⊆ Q := X4_Hp_subset Q
  have hHsrc := hHQ.trans hQsub
  obtain ⟨S, hSsub, hSm, hSd, hSa, _⟩ := X2_exists_good_set hlip
  let S' := (H : Set (Fin (d + 1) → ℝ)) ∩ S
  have hS'a : (H : Set (Fin (d + 1) → ℝ)) =ᵐ[volume] S' := by
    filter_upwards [hSa] with x hx
    exact ⟨fun h => ⟨h, hx.mp (hHsrc h)⟩, fun h => h.1⟩
  have hS'd : ∀ y ∈ S', HasFDerivWithinAt Ψ (fderiv ℝ Ψ y) S' y :=
    fun y hy => (hSd y hy.2).hasFDerivAt.hasFDerivWithinAt
  have hS'm := H.isOpen.measurableSet.inter hSm
  have hS'inj := Ψ.injOn.mono (Set.inter_subset_right.trans hSsub : S' ⊆ Ψ.source)
  have himga : (V : Set (Fin (d + 1) → ℝ)) =ᵐ[volume] (Ψ '' S') := by
    rw [← himg, ae_eq_set]
    refine ⟨?_, ?_⟩
    · have hnull := (jacobian_inverse_ae hlip).1
      refine measure_mono_null (fun x hx => ?_)
        (hnull ((H : Set (Fin (d + 1) → ℝ)) \ S') (Set.sdiff_subset.trans hHsrc) (ae_eq_set.1
            hS'a).1)
      obtain ⟨y, hy, rfl⟩ := hx.1
      exact ⟨y, ⟨hy, fun h => hx.2 ⟨y, h, rfl⟩⟩, rfl⟩
    · rw [Set.sdiff_eq_empty.2 (Set.image_mono Set.inter_subset_left), measure_empty]
  have hFu := hF.mono_set hHQ
  have hupperEq : F =ᵐ[volume.restrict (H : Set (Fin (d + 1) → ℝ))]
      fun y => |(chartJacobian Ψ y).det| * f (Ψ y) := hupper
  have hIu : IntegrableOn (fun y => |(chartJacobian Ψ y).det| * f (Ψ y)) (H : Set (Fin (d + 1) →
      ℝ)) :=
    hFu.congr hupperEq
  have hIs : IntegrableOn (fun y => |(chartJacobian Ψ y).det| * f (Ψ y)) S' :=
    hIu.congr_set_ae hS'a.symm
  have hJ (y : Fin (d + 1) → ℝ) : (chartJacobian Ψ y).det = (fderiv ℝ Ψ y).det :=
    X2_jacobian_det_eq Ψ y
  have hIf := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS'm hS'd hS'inj f).2
    (by simpa only [← hJ, smul_eq_mul] using hIs)
  have heq : (∫ x in (V : Set (Fin (d + 1) → ℝ)), f x) = ∫ y in (H : Set (Fin (d + 1) → ℝ)), F y
      := by
    rw [setIntegral_congr_set himga, setIntegral_congr_set hS'a,
      integral_image_eq_integral_abs_det_fderiv_smul volume hS'm hS'd hS'inj f]
    simp only [← hJ, smul_eq_mul]
    exact integral_congr_ae (ae_mono (Measure.restrict_mono Set.inter_subset_left le_rfl)
        hupperEq.symm)
  refine ⟨hIf.congr_set_ae himga, ?_⟩
  rw [X4_integral_split Q hR hF, heq,
    integral_congr_ae (ae_mono (Measure.restrict_mono hHQ le_rfl) heven), two_mul]

private theorem fold_pair_difference {d : ℕ} {Ω : TopologicalSpace.Opens (Fin (d + 1) → ℝ)}
    {Ψ : OpenPartialHomeomorph (Fin (d + 1) → ℝ) (Fin (d + 1) → ℝ)}
    {O : Set (Fin (d + 1) → ℝ)} (hO : IsFoldPatch Ω Ψ O)
    {Q V : TopologicalSpace.Opens (Fin (d + 1) → ℝ)}
    (hV : (V : Set (Fin (d + 1) → ℝ)) = O ∩ Ω) (hQ : (Q : Set (Fin (d + 1) → ℝ)) = foldedPatch Ω
        Ψ O hO)
    (hΩb : Bornology.IsBounded (Ω : Set (Fin (d + 1) → ℝ))) (hΩc : IsConnected (Ω : Set (Fin (d
        + 1) → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin (d + 1) → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (hp : 2 < p) (hpn : p < ((d + 1 : ℕ) : ℝ))
    (b : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ))
    (u : Fin 2 → (Fin (d + 1) → ℝ) → ℝ)
    (G H : Fin 2 → (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ))
    (hu : ∀ ι, MemSobolev V 1 le_rfl (u ι) (G ι))
    (hH : ∀ ι, HasWeakGradient Q (foldFunction Ω Ψ O hO (u ι)) (H ι))
    (φ : (Fin (d + 1) → ℝ) → ℝ) (Dφ DφΨ : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ))
    (hφ : MemSobolev V 1 le_rfl φ Dφ)
    (hφΨ : HasWeakGradient Q (foldFunction Ω Ψ O hO φ) DφΨ) :
    let FΨ := fun y => dot (fluxDifference (foldField Ω Ψ hO.1 b) H y) (DφΨ y)
    (∀ᵐ y ∂volume.restrict ((Q ⊓ upperHalfSpace d : TopologicalSpace.Opens _) : Set (Fin (d + 1)
        → ℝ)),
      FΨ y = |(chartJacobian Ψ y).det| * dot (fluxDifference b G (Ψ y)) (Dφ (Ψ y))) ∧
    (∀ᵐ y ∂volume.restrict (Q : Set (Fin (d + 1) → ℝ)), FΨ (reflectLast y) = FΨ y) := by
  have hfold := foldlem Ω hΩb hΩc hΩL p hp hpn Ψ O hO V hV Q hQ
  have hpair := hfold.2.2.2.2.2.1
  have h₀ := hpair b (u 0) φ (G 0) Dφ (hu 0) hφ (H 0) DφΨ (hH 0) hφΨ
  have h₁ := hpair b (u 1) φ (G 1) Dφ (hu 1) hφ (H 1) DφΨ (hH 1) hφΨ
  constructor
  · filter_upwards [h₀.1, h₁.1] with y hy₀ hy₁
    simp only [fluxDifference, dot_sub_left]
    rw [hy₀, hy₁, mul_sub]
  · filter_upwards [h₀.2.1, h₁.2.1] with y hy₀ hy₁
    simp only [fluxDifference, dot_sub_left]
    rw [hy₀, hy₁]

private theorem fold_sub {d : ℕ} {Ω : TopologicalSpace.Opens (Fin (d + 1) → ℝ)}
    {Ψ : OpenPartialHomeomorph (Fin (d + 1) → ℝ) (Fin (d + 1) → ℝ)}
    {O : Set (Fin (d + 1) → ℝ)} (hO : IsFoldPatch Ω Ψ O)
    (u v : (Fin (d + 1) → ℝ) → ℝ) :
    foldFunction Ω Ψ O hO (fun x => u x - v x) =
      fun y => foldFunction Ω Ψ O hO u y - foldFunction Ω Ψ O hO v y := by
  funext y
  unfold foldFunction
  split_ifs <;> simp

private theorem fold_recession {d : ℕ} {Ω Q V : TopologicalSpace.Opens (Fin (d + 1) → ℝ)}
    (hΩb : Bornology.IsBounded (Ω : Set (Fin (d + 1) → ℝ))) (hΩc : IsConnected (Ω : Set (Fin (d
        + 1) → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin (d + 1) → ℝ))) (p : ℝ) [Fact (1 ≤ p)]
    (hp : 2 < p) (hpn : p < ((d + 1 : ℕ) : ℝ))
    (b : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ))
    (hb : IsCenteredFieldWithRecessionRate Ω p hp hpn b)
    (Ψ : OpenPartialHomeomorph (Fin (d + 1) → ℝ) (Fin (d + 1) → ℝ)) (O : Set (Fin (d + 1) → ℝ))
    (hO : IsFoldPatch Ω Ψ O) (hV : (V : Set (Fin (d + 1) → ℝ)) = O ∩ Ω)
    (hQ : (Q : Set (Fin (d + 1) → ℝ)) = foldedPatch Ω Ψ O hO) (hQsrc : (Q : Set (Fin (d + 1) →
        ℝ)) ⊆ Ψ.source)
    {L : NNReal} (hlip : LipPair Ψ L L) :
    IsCenteredFieldWithRecessionRate Q p hp hpn (foldField Ω Ψ hO.1 b) := by
  obtain ⟨ν, Λ, hν, hνΛ, hbstruct, A, E, rate, hr⟩ := hb
  obtain ⟨ν', Λ', hν', hνΛ', rate', hfold⟩ :=
    (foldlem Ω hΩb hΩc hΩL p hp hpn Ψ O hO V hV Q hQ).2.2.2.2.1 ν Λ hν hνΛ rate L
  have hstruct := hfold Ω Ψ hO.1 hlip b A E ⟨hbstruct, hr⟩
  have hrec : IsCenteredFieldWithRecessionRate (openBox (n := d + 1) (fun _ => -1) (fun _ => 1))
      p hp hpn (foldField Ω Ψ hO.1 b) :=
    ⟨ν', Λ', hν', hνΛ', hstruct.1, foldField Ω Ψ hO.1 A, foldField Ω Ψ hO.1 E, rate', hstruct.2⟩
  have hsource : Ψ.source = (openBox (n := d + 1) (fun _ => -1) (fun _ => 1) : Set (Fin (d + 1)
      → ℝ)) := hO.1.1
  exact restrict_recession (hQsrc.trans hsource.subset) hrec

/-- `prop:separated#step2`. On a Neumann boundary patch use the folded
cutoff in the local comparison. The folded left side is twice its counterpart on `Ω`.
Both terms on each side are integrable. -/
theorem step2 {d : ℕ} (Ω : TopologicalSpace.Opens (Fin (d + 1) → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin (d + 1) → ℝ))) (hΩc : IsConnected (Ω : Set (Fin (d
        + 1) → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin (d + 1) → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < ((d + 1 : ℕ) : ℝ))
    (b : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ))
    (hb : IsCenteredFieldWithRecessionRate Ω p hp hpn b)
    (K : Fin 4 → Set ↥(Problem.neumann.carrier Ω)) (lam : Fin 4 → FiniteMeasure
        ↥(Problem.neumann.carrier Ω))
    (hsep : IsSeparatedMeasure p hp .neumann Ω hΩb K lam)
    (f : Fin 2 → ℕ → (Fin (d + 1) → ℝ) → ℝ)
    (hf : ∀ ι, IsAdaptedSequence p hp hpn .neumann Ω hΩb b hb K lam hsep (f ι))
    (U : Fin 2 → ℕ → SobolevSpace Ω p) (hU : EnergyEquations .neumann Ω hΩb hΩL p b f U)
    (hbdry : ∀ ι j, ∫ x in (Ω : Set (Fin (d + 1) → ℝ)), (U ι j).value x = 0)
    (u : Fin 2 → (Fin (d + 1) → ℝ) → ℝ) (G : Fin 2 → (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ))
    (hconv : StrongLimits Ω p hp hpn U u G)
    (x₀ : Fin (d + 1) → ℝ) (r : ℝ) (hr : 0 < r) (hx₀ : x₀ ∈ frontier (Ω : Set (Fin (d + 1) → ℝ)))
    (Ψ : OpenPartialHomeomorph (Fin (d + 1) → ℝ) (Fin (d + 1) → ℝ)) (hΨ : IsBoundaryChart Ω Ψ)
    (hB : closure (euclidBall x₀ r : Set (Fin (d + 1) → ℝ)) ⊆ Ψ.target)
    (htype : PatchType .neumann Ω K hsep.compact hsep.disjoint
      ((euclidBall x₀ r : Set (Fin (d + 1) → ℝ)) ∩ closure (Ω : Set (Fin (d + 1) → ℝ))))
    (η : (Fin (d + 1) → ℝ) → ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ (euclidBall x₀ r : Set (Fin (d + 1) → ℝ))) (hη0 : ∀ x, 0 ≤ η x) :
    let O := (euclidBall x₀ r : Set (Fin (d + 1) → ℝ)) ∩ closure (Ω : Set (Fin (d + 1) → ℝ))
    ∀ hO : IsFoldPatch Ω Ψ O,
    let Q := foldedPatch Ω Ψ O hO
    let ζ := foldFunction Ω Ψ O hO η
    let uΨ := fun (ι : Fin 2) => foldFunction Ω Ψ O hO (u ι)
    let bΨ := foldField Ω Ψ hO.1 b
    (∀ y, 0 ≤ ζ y) ∧ (∃ L : NNReal, LipschitzWith L ζ) ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ Q ∧
    ∃ H : Fin 2 → (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ),
      (∀ ι, HasWeakGradient ⟨Q, foldedPatch_isOpen Ω Ψ O hO⟩ (uΨ ι) (H ι)) ∧
      ∀ (k : ℝ) (hk : 0 < k),
        let IF := fun y => ζ y * bandIntegrand bΨ uΨ H k y
        let JF := cutoffIntegrand bΨ uΨ H k hk ζ
        let IΩ := fun x => η x * bandIntegrand b u G k x
        let JΩ := cutoffIntegrand b u G k hk η
        IntegrableOn IF Q ∧ IntegrableOn JF Q ∧
        (∫ y in Q, IF y) + (∫ y in Q, JF y) ≤ 0 ∧
        IntegrableOn IΩ (Ω : Set (Fin (d + 1) → ℝ)) ∧ IntegrableOn JΩ (Ω : Set (Fin (d + 1) → ℝ)) ∧
        (∫ y in Q, IF y) + (∫ y in Q, JF y) = 2 * ((∫ x in (Ω : Set (Fin (d + 1) → ℝ)), IΩ x) +
            (∫ x in (Ω : Set (Fin (d + 1) → ℝ)), JΩ x)) ∧
        (∫ x in (Ω : Set (Fin (d + 1) → ℝ)), IΩ x) + (∫ x in (Ω : Set (Fin (d + 1) → ℝ)), JΩ x)
            ≤ 0 := by
  intro O hO
  let B := euclidBall x₀ r
  let Q : TopologicalSpace.Opens (Fin (d + 1) → ℝ) := ⟨_, foldedPatch_isOpen Ω Ψ O hO⟩
  let V := B ⊓ Ω
  have hV : (V : Set (Fin (d + 1) → ℝ)) = O ∩ Ω := by
    ext x
    exact ⟨fun hx => ⟨⟨hx.1, subset_closure hx.2⟩, hx.2⟩, fun hx => ⟨hx.1.1, hx.2⟩⟩
  let ζ := foldFunction Ω Ψ O hO η
  let uΨ := fun (ι : Fin 2) => foldFunction Ω Ψ O hO (u ι)
  let bΨ := foldField Ω Ψ hO.1 b
  let vSeq : Fin 2 → ℕ → (Fin (d + 1) → ℝ) → ℝ :=
    fun ι j => foldFunction Ω Ψ O hO (fun x => (U ι j).value x)
  let ms : Fin 2 → ℕ → Radon.LocalSigned Q := fun ι j => localDatum Q (foldMeasure Ω Ψ O hO
    (((volume.restrict (Ω : Set (Fin (d + 1) → ℝ))).comap
      (Subtype.val : ↥(closure (Ω : Set (Fin (d + 1) → ℝ))) → (Fin (d + 1) → ℝ))).withDensityᵥ
      (fun x => f ι j (x : Fin (d + 1) → ℝ))))
  let m := localDatum Q (foldMeasure Ω Ψ O hO
    ((separatedCombination .neumann Ω lam).map (Set.inclusion (carrier_subset_closure .neumann Ω))))
  obtain ⟨hL, hm, hu, htypes⟩ := lem_patch.boundary .neumann Ω hΩb hΩc hΩL p hp hpn b hb K lam hsep
    2 (by decide) f hf U hU hbdry u G hconv rfl x₀ r hr hx₀ Ψ hΨ hB hO Q rfl ms m
    (fun _ _ => ⟨rfl, rfl⟩) ⟨rfl, rfl⟩
  have hsign := restrict_patch_sign Q p ms m (by
    rcases htype with ⟨i, hi, _hunique⟩ | hfree
    · exact Or.inl ⟨i, htypes.1 i hi⟩
    · exact Or.inr (htypes.2 hfree))
  choose H hH using hu
  obtain ⟨hsource, ⟨L₁, L₂, hLip⟩, _, _, _⟩ := hΨ
  let M := max L₁ L₂
  have hLipM : LipPair Ψ M M := by
    refine ⟨fun x hx y hy => (hLip.1 x hx y hy).trans ?_, fun x hx y hy => (hLip.2 x hx y
        hy).trans ?_⟩
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left L₁ L₂) (Real.sqrt_nonneg _)
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right L₁ L₂) (Real.sqrt_nonneg _)
  have hBsub : (B : Set (Fin (d + 1) → ℝ)) ⊆ Ψ.target := subset_closure.trans hB
  have hQsub : (Q : Set (Fin (d + 1) → ℝ)) ⊆ Ψ.source := by
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩ | ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    · exact Ψ.map_target (hBsub hx.1)
    · have hs := Ψ.map_target (hBsub hx.1)
      rwa [hsource, ← Set.mem_preimage, X8_reflect_box, ← hsource]
  have hrec := fold_recession hΩb hΩc hΩL p hp hpn b hb Ψ O hO hV rfl hQsub hLipM
  have hR : reflectLast ⁻¹' (Q : Set (Fin (d + 1) → ℝ)) = Q := fold_preimage_invariant Ω Ψ O hO
  have himg : ⇑Ψ '' ((Q ⊓ upperHalfSpace d : TopologicalSpace.Opens _) : Set (Fin (d + 1) → ℝ))
      = (V : Set (Fin (d + 1) → ℝ)) :=
    (fold_upper_image Ω Ψ O hO).trans hV.symm
  obtain ⟨hζ0, hζL, hζc, hζs⟩ := fold_cutoff (B := B) hBsub hO hLip η hη hηc hηs hη0
  have hs : 1 < sStar (d + 1) p hp hpn := by
    have := (sStar_spec (d + 1) p hp hpn).1
    linarith
  have hHG (ι : Fin 2) : HasWeakGradient Q (uΨ ι) (H ι) := by
    obtain ⟨_, _, hc, _⟩ := hH ι
    exact (hc 1 le_rfl hs).1.2.2
  refine ⟨hζ0, hζL, hζc, hζs, H, hHG, ?_⟩
  have hUV (ι : Fin 2) : MemSobolev V 1 le_rfl (u ι) (G ι) := by
    obtain ⟨hv, hvG, hvW⟩ := (hconv ι 1 le_rfl hs).1
    exact ⟨hv.mono_measure (Measure.restrict_mono Set.inter_subset_right le_rfl),
      hvG.mono_measure (Measure.restrict_mono Set.inter_subset_right le_rfl),
      hasWeakGradient_restrict Set.inter_subset_right hvW (EventuallyEq.refl _ _)
        (ae_of_all _ fun _ _ => rfl)⟩
  let w := fun x => u 0 x - u 1 x
  let Dw := fun x => G 0 x - G 1 x
  let DwΨ := fun y => H 0 y - H 1 y
  have hw : MemSobolev V 1 le_rfl w Dw :=
    ⟨(hUV 0).1.sub (hUV 1).1, (hUV 0).2.1.sub (hUV 1).2.1, hasWeakGradient_sub (hUV 0).2.2 (hUV
        1).2.2⟩
  have hwΨ : HasWeakGradient Q (foldFunction Ω Ψ O hO w) DwΨ := by
    rw [show w = (fun x => u 0 x - u 1 x) from rfl, fold_sub]
    exact hasWeakGradient_sub (hHG 0) (hHG 1)
  let Dη := fun x => WithLp.ofLp (smoothGradient η x)
  let Dζ := fun y => WithLp.ofLp (smoothGradient ζ y)
  have hDη : MemSobolev V 1 le_rfl η Dη := by
    refine ⟨(hη.continuous.memLp_of_hasCompactSupport (μ := volume) hηc).restrict _, ?_,
      hasWeakGradient_of_contDiff hη⟩
    have hi := (continuous_smoothGradient hη).memLp_of_hasCompactSupport (μ := volume)
      (hasCompactSupport_smoothGradient hηc) (p := ENNReal.ofReal 1)
    exact ((EuclideanSpace.equiv (Fin (d + 1)) ℝ).toContinuousLinearMap.comp_memLp' hi).restrict _
  have hDζ : HasWeakGradient Q ζ Dζ := by
    obtain ⟨L, hLipζ⟩ := hζL
    refine hasWeakGradient_congr_ae_coord (hasWeakGradient_of_lipschitz hLipζ)
      (EventuallyEq.refl _ _) ?_
    filter_upwards [ae_restrict_of_ae (hLipζ.ae_differentiableAt (μ := volume))] with y hy i
    exact hy.lineDeriv_eq_fderiv
  have hPairW := fold_pair_difference hO hV (Q := Q) rfl hΩb hΩc hΩL p hp hpn b u G H hUV hHG
    w Dw DwΨ hw hwΨ
  have hPairη := fold_pair_difference hO hV (Q := Q) rfl hΩb hΩc hΩL p hp hpn b u G H hUV hHG
    η Dη Dζ hDη hDζ
  have hvalues (y : Fin (d + 1) → ℝ) (hy : y ∈ (Q : Set (Fin (d + 1) → ℝ))) (hpos : 0 < y
      (Fin.last d)) :
      (∀ ι, uΨ ι y = u ι (Ψ y)) ∧ ζ y = η (Ψ y) := by
    simp only [uΨ, ζ, fold_value hO _ hy, X8_absLast_of_nonneg hpos.le, implies_true, and_self]
  have heven (y : Fin (d + 1) → ℝ) (hy : y ∈ (Q : Set (Fin (d + 1) → ℝ))) :
      (∀ ι, uΨ ι (reflectLast y) = uΨ ι y) ∧ ζ (reflectLast y) = ζ y := by
    have hyR : reflectLast y ∈ (Q : Set (Fin (d + 1) → ℝ)) := by rwa [← Set.mem_preimage, hR]
    simp only [uΨ, ζ, fold_value hO _ hy, fold_value hO _ hyR, absLast_reflect, implies_true,
        and_self]
  intro k hk
  let IF := fun y => ζ y * bandIntegrand bΨ uΨ H k y
  let JF := cutoffIntegrand bΨ uΨ H k hk ζ
  let IΩ := fun x => η x * bandIntegrand b u G k x
  let JΩ := cutoffIntegrand b u G k hk η
  obtain ⟨hiF, hjF, hleF, -⟩ := localprop Q p hp hpn bΨ 2 (by decide) ms vSeq hL hrec m hm
    (uΨ 0) (uΨ 1) (H 0) (H 1) (hH 0) (hH 1) hsign k hk ζ hζ0 hζL hζc hζs
  have hiup : ∀ᵐ y ∂volume.restrict ((Q ⊓ upperHalfSpace d : TopologicalSpace.Opens _) : Set
      (Fin (d + 1) → ℝ)),
      IF y = |(chartJacobian Ψ y).det| * IΩ (Ψ y) := by
    filter_upwards [hPairW.1, ae_restrict_mem (X4_measurableSet_Hp Q)] with y hy hyQ
    obtain ⟨huy, hηy⟩ := hvalues y hyQ.1 hyQ.2
    simp only [IF, IΩ, bandIntegrand, huy, hηy]
    split_ifs with h
    · change η (Ψ y) * dot (fluxDifference bΨ H y) (DwΨ y) = _
      rw [hy]
      ring
    · simp
  have hjup : ∀ᵐ y ∂volume.restrict ((Q ⊓ upperHalfSpace d : TopologicalSpace.Opens _) : Set
      (Fin (d + 1) → ℝ)),
      JF y = |(chartJacobian Ψ y).det| * JΩ (Ψ y) := by
    filter_upwards [hPairη.1, ae_restrict_mem (X4_measurableSet_Hp Q)] with y hy hyQ
    have huy := (hvalues y hyQ.1 hyQ.2).1
    change trunc k hk (uΨ 0 y - uΨ 1 y) * dot (fluxDifference bΨ H y) (Dζ y) = _
    rw [huy 0, huy 1, hy]
    ring
  have hiEven : (fun y => IF (reflectLast y)) =ᵐ[volume.restrict (Q : Set (Fin (d + 1) → ℝ))] IF
      := by
    filter_upwards [hPairW.2, ae_restrict_mem Q.isOpen.measurableSet] with y hy hyQ
    obtain ⟨huR, hζR⟩ := heven y hyQ
    change ζ (reflectLast y) * (if |uΨ 0 (reflectLast y) - uΨ 1 (reflectLast y)| < k then
      dot (fluxDifference bΨ H (reflectLast y)) (DwΨ (reflectLast y)) else 0) = _
    rw [huR 0, huR 1, hζR, hy]
  have hjEven : (fun y => JF (reflectLast y)) =ᵐ[volume.restrict (Q : Set (Fin (d + 1) → ℝ))] JF
      := by
    filter_upwards [hPairη.2, ae_restrict_mem Q.isOpen.measurableSet] with y hy hyQ
    have huR := (heven y hyQ).1
    change trunc k hk (uΨ 0 (reflectLast y) - uΨ 1 (reflectLast y)) *
      dot (fluxDifference bΨ H (reflectLast y)) (Dζ (reflectLast y)) = _
    rw [huR 0, huR 1, hy]
  obtain ⟨hiV, hei⟩ := folded_chart_integral hLip Q V hQsub hR himg hiF hiup hiEven
  obtain ⟨hjV, hej⟩ := folded_chart_integral hLip Q V hQsub hR himg hjF hjup hjEven
  have hVB (x : Fin (d + 1) → ℝ) (hx : x ∈ (Ω : Set (Fin (d + 1) → ℝ))) (hxV : x ∉ (V : Set (Fin
      (d + 1) → ℝ))) : x ∉ (B : Set (Fin (d + 1) → ℝ)) :=
    fun hxB => hxV ⟨hxB, hx⟩
  have hI0 : ∀ x ∈ (Ω : Set (Fin (d + 1) → ℝ)), x ∉ (V : Set (Fin (d + 1) → ℝ)) → IΩ x = 0 :=
      fun x hx hxV => by
    have hzero := image_eq_zero_of_notMem_tsupport (fun h => hVB x hx hxV (hηs h))
    simp [IΩ, hzero]
  have hJ0 : ∀ x ∈ (Ω : Set (Fin (d + 1) → ℝ)), x ∉ (V : Set (Fin (d + 1) → ℝ)) → JΩ x = 0 :=
      fun x hx hxV => by
    have hd : Dη x = 0 := by
      change WithLp.ofLp (smoothGradient η x) = 0
      rw [ofLp_smoothGradient, fderiv_eq_zero_of_notMem hηs (hVB x hx hxV)]
      rfl
    change trunc k hk (u 0 x - u 1 x) * dot (fluxDifference b G x) (Dη x) = 0
    rw [hd, dot_zero, mul_zero]
  have transfer (a : (Fin (d + 1) → ℝ) → ℝ) (ha : IntegrableOn a (V : Set (Fin (d + 1) → ℝ)))
      (ha0 : ∀ x ∈ (Ω : Set (Fin (d + 1) → ℝ)), x ∉ (V : Set (Fin (d + 1) → ℝ)) → a x = 0) :
      IntegrableOn a (Ω : Set (Fin (d + 1) → ℝ)) ∧ (∫ x in (V : Set (Fin (d + 1) → ℝ)), a x) = ∫
          x in (Ω : Set (Fin (d + 1) → ℝ)), a x := by
    have hi : IntegrableOn ((V : Set (Fin (d + 1) → ℝ)).indicator a) (Ω : Set (Fin (d + 1) → ℝ))
        := by
      have hVΩ : (V : Set (Fin (d + 1) → ℝ)) ⊆ Ω := Set.inter_subset_right
      rw [integrableOn_indicator_iff V.isOpen.measurableSet.nullMeasurableSet,
          Set.inter_eq_left.2 hVΩ]
      exact ha
    refine ⟨hi.congr ?_, (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Ω.isOpen.measurableSet
      Set.inter_subset_right (fun x hx => ha0 x hx.1 hx.2)).symm⟩
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    by_cases hxV : x ∈ (V : Set (Fin (d + 1) → ℝ))
    · exact Set.indicator_of_mem hxV _
    · rw [Set.indicator_of_notMem hxV, ha0 x hx hxV]
  obtain ⟨hiΩ, hiEq⟩ := transfer IΩ hiV hI0
  obtain ⟨hjΩ, hjEq⟩ := transfer JΩ hjV hJ0
  have hdouble : (∫ y in (Q : Set (Fin (d + 1) → ℝ)), IF y) + (∫ y in (Q : Set (Fin (d + 1) →
      ℝ)), JF y) =
      2 * ((∫ x in (Ω : Set (Fin (d + 1) → ℝ)), IΩ x) + (∫ x in (Ω : Set (Fin (d + 1) → ℝ)), JΩ
          x)) := by
    rw [hei, hej, hiEq, hjEq, mul_add]
  exact ⟨hiF, hjF, hleF, hiΩ, hjΩ, hdouble, by linarith⟩

end PLaplace.Paper.prop_separated

end
