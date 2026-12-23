/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Pure.BPsi
public import LeanPool.SolaUnique.Frozen.Sobolev.MemSobolev
public import LeanPool.SolaUnique.Frozen.Capacity.IsPolar
public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiContinuousOn
public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiRepOn
public import LeanPool.SolaUnique.Frozen.Capacity.QuasiEverywhereOn
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

public import LeanPool.SolaUnique.Paper.Pure.Foldlem.Sobolev
public import LeanPool.SolaUnique.Paper.Prelim.CapEquiv
public import LeanPool.SolaUnique.Paper.Prelim.Qc.QeSubsequence
public import LeanPool.SolaUnique.Paper.Appendix.A1
public import LeanPool.SolaUnique.Library.Geometry.LipschitzDomain.AmbientDensity

/-!
# Folding, polar sets and quasi continuous representatives (`foldlem#capacity`)

Clause (fo5) of Lemma `foldlem`: a set
`E ⊂ O` is polar if and only if `Ψ⁻¹(E) ∪ R(Ψ⁻¹(E))` is polar; `α_Ψ` does not charge polar sets if
`α ⌞ O` does not, and is carried by a polar set if `α ⌞ O` is; for `w ∈ W^{1,p}(Ω) ∩ L^∞(Ω)` the
quasi continuous representative of `w_Ψ` is `(w̃)_Ψ` quasi everywhere in `O_Ψ`.

The clause (fo5) of `foldlem`, word for word, with the hypotheses it uses: the bounded Lipschitz
domain `Ω`, the boundary chart `(𝒰, Ψ)` and the relatively open `O ⊂ 𝒰 ∩ Ω̄` (`IsFoldPatch`), and
the folded patch `O_Ψ` as an `Opens` `OΨ`. As there, the two measure statements are read with total
variations, and the last one holds for every quasi continuous representative of `w_Ψ` on `O_Ψ` and
the fold of every quasi continuous representative of `w` on `Ω̄` (`IsQuasiRepOn`).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace PLaplace.Paper

private theorem reflection_polar {k : ℕ} {p : ℝ} [Fact (1 ≤ p)]
    (hp : 2 < p) (hpn : p < ((k + 1 : ℕ) : ℝ))
    {E : Set (Fin (k + 1) → ℝ)} (hE : IsPolar p E) :
    IsPolar p (reflectLast '' E) := by
  let R : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ) :=
    { toFun := reflectLast, invFun := reflectLast
      source := Set.univ, target := Set.univ
      map_source' := fun _ _ => Set.mem_univ _
      map_target' := fun _ _ => Set.mem_univ _
      left_inv' := fun x _ => X4_reflectLast_reflectLast x
      right_inv' := fun x _ => X4_reflectLast_reflectLast x
      continuousOn_toFun := X4_continuous_reflectLast.continuousOn
      continuousOn_invFun := X4_continuous_reflectLast.continuousOn
      open_source := isOpen_univ, open_target := isOpen_univ }
  have hlen (a : Fin (k + 1) → ℝ) : len (reflectLast a) = len a := by
    unfold len dot
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [X4_reflectLast_apply]
    split_ifs <;> simp
  have hsub (x y : Fin (k + 1) → ℝ) :
      reflectLast x - reflectLast y = reflectLast (x - y) := by
    simp only [← X4_coe_reflL, map_sub]
  have h1 (x y : Fin (k + 1) → ℝ) :
      len (reflectLast x - reflectLast y) ≤ ((1 : NNReal) : ℝ) * len (x - y) := by
    simp only [NNReal.coe_one, one_mul, hsub, hlen, le_rfl]
  exact ((lem_cap_equiv.{0} p hp hpn).1.2.2.2 R 1 1
    ⟨fun x _ y _ => h1 x y, fun x _ y _ => h1 x y⟩).2 E (Set.subset_univ _) hE

private theorem polar_fold_iff {k : ℕ} {Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < ((k + 1 : ℕ) : ℝ))
    {Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)}
    {O E : Set (Fin (k + 1) → ℝ)} (hO : IsFoldPatch Ω Ψ O) (hE : E ⊆ O) :
    IsPolar p E ↔ IsPolar p (Ψ.symm '' E ∪ reflectLast '' (Ψ.symm '' E)) := by
  obtain ⟨L₁, L₂, hL⟩ := hO.1.2.1
  have ht : E ⊆ Ψ.target := fun _ hx => (hO.2.1 (hE hx)).1
  have hh := (lem_cap_equiv.{0} p hp hpn).1.2.2.2
  constructor
  · intro he
    have h' := (hh Ψ.symm L₂ L₁ ⟨hL.2, hL.1⟩).2 E ht he
    exact isPolar_union (by linarith) h' (reflection_polar hp hpn h')
  · intro he
    have h' := isPolar_mono Set.subset_union_left he
    have hss : Ψ.symm '' E ⊆ Ψ.source := by
      rintro _ ⟨x, hx, rfl⟩
      exact Ψ.map_target (ht hx)
    have h'' := (hh Ψ L₁ L₂ hL).2 (Ψ.symm '' E) hss h'
    have heq : ⇑Ψ '' (Ψ.symm '' E) = E := by
      ext x
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        rwa [Ψ.right_inv (ht hz)]
      · intro hx
        exact ⟨Ψ.symm x, Set.mem_image_of_mem _ hx, Ψ.right_inv (ht hx)⟩
    rwa [heq] at h''

private theorem patch_measurable {k : ℕ} {Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
    {Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)}
    {O : Set (Fin (k + 1) → ℝ)} (hO : IsFoldPatch Ω Ψ O) : MeasurableSet O := by
  obtain ⟨W, hW, rfl⟩ := hO.2.2
  exact hW.measurableSet.inter isClosed_closure.measurableSet

private theorem measurable_inverseOn_patch {k : ℕ}
    {Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
    {Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)}
    {O : Set (Fin (k + 1) → ℝ)} (hO : IsFoldPatch Ω Ψ O) :
    let D := closure (Ω : Set (Fin (k + 1) → ℝ))
    letI : DecidablePred (· ∈ O) := Classical.decPred _
    Measurable (fun x : D => if (x : Fin (k + 1) → ℝ) ∈ O then Ψ.symm x else 0) := by
  classical
  intro D
  let A : Set D := Subtype.val ⁻¹' O
  have hm : MeasurableSet A := measurable_subtype_coe (patch_measurable hO)
  apply measurable_of_restrict_of_restrict_compl hm
  · have hc : Continuous fun x : A => Ψ.symm (x.1 : Fin (k + 1) → ℝ) :=
      Ψ.continuousOn_symm.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
        fun x => (hO.2.1 x.2).1
    convert hc.measurable using 1
    funext x
    exact ite_eq_left x.2
  · convert (measurable_const : Measurable fun _ : (Aᶜ : Set D) => (0 : Fin (k + 1) → ℝ)) using 1
    funext x
    exact ite_eq_right x.2

private theorem fold_null_of_preimages {k : ℕ}
    {Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
    {Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)}
    {O : Set (Fin (k + 1) → ℝ)} (hO : IsFoldPatch Ω Ψ O)
    (α : SignedMeasure ↥(closure (Ω : Set (Fin (k + 1) → ℝ))))
    {F : Set (Fin (k + 1) → ℝ)} (hF : MeasurableSet F)
    (hn₁ : α.totalVariation {x | (x : Fin (k + 1) → ℝ) ∈ O ∧ Ψ.symm x ∈ F} = 0)
    (hn₂ : α.totalVariation {x | (x : Fin (k + 1) → ℝ) ∈ O ∧ reflectLast (Ψ.symm x) ∈ F} = 0) :
    (foldMeasure Ω Ψ O hO α).totalVariation F = 0 := by
  classical
  let A : Set ↥(closure (Ω : Set (Fin (k + 1) → ℝ))) := Subtype.val ⁻¹' O
  let g : ↥(closure (Ω : Set (Fin (k + 1) → ℝ))) → (Fin (k + 1) → ℝ) :=
    fun x => if (x : Fin (k + 1) → ℝ) ∈ O then Ψ.symm x else 0
  let μ := α.restrict A
  let β := μ.map g
  have hA : MeasurableSet A := measurable_subtype_coe (patch_measurable hO)
  have hg : Measurable g := measurable_inverseOn_patch hO
  have hR : Measurable (reflectLast : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ)) :=
    X4_continuous_reflectLast.measurable
  have hnull (S : Set (Fin (k + 1) → ℝ)) (hS : MeasurableSet S)
      (h0 : α.totalVariation {x | (x : Fin (k + 1) → ℝ) ∈ O ∧ Ψ.symm x ∈ S} = 0) :
      β.variation S = 0 := by
    have hβ : β.variation ≤ μ.variation.map g := VectorMeasure.variation_map_le
    have hl := Measure.le_iff.mp hβ S hS
    have he : g ⁻¹' S ∩ A = {x : ↥(closure (Ω : Set (Fin (k + 1) → ℝ))) |
        (x : Fin (k + 1) → ℝ) ∈ O ∧ Ψ.symm x ∈ S} := by
      apply Set.ext
      intro x
      constructor
      · rintro ⟨hxS, hxO⟩
        change g x ∈ S at hxS
        rw [show g x = Ψ.symm x from ite_eq_left hxO] at hxS
        exact ⟨hxO, hxS⟩
      · rintro ⟨hxO, hxS⟩
        refine ⟨?_, hxO⟩
        change g x ∈ S
        rwa [show g x = Ψ.symm x from ite_eq_left hxO]
    rw [SignedMeasure.totalVariation_eq_variation] at h0
    rw [Measure.map_apply hg hS, VectorMeasure.variation_restrict hA, Measure.restrict_apply (hg
        hS),
      he, h0] at hl
    exact le_antisymm hl bot_le
  have hl := Measure.le_iff.mp (VectorMeasure.variation_add_le (μ := β) (ν := β.map
      reflectLast)) F hF
  have h₂ : (β.map reflectLast).variation F ≤ β.variation (reflectLast ⁻¹' F) := by
    simpa only [Measure.map_apply hR hF] using Measure.le_iff.mp
      (VectorMeasure.variation_map_le (μ := β) (φ := reflectLast)) F hF
  rw [SignedMeasure.totalVariation_eq_variation]
  change (β + β.map reflectLast).variation F = 0
  apply le_antisymm _ bot_le
  apply hl.trans
  rw [add_apply, hnull F hF hn₁, zero_add]
  exact h₂.trans_eq (hnull _ (hR hF) hn₂)

private theorem loc_of_mem {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} {hp : 1 ≤ p} {v : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (h : MemSobolev D p hp v G) : MemSobolevLoc D p hp v G :=
  ⟨fun _ _ hV => h.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl),
    fun _ _ hV => h.2.1.mono_measure (Measure.restrict_mono (subset_closure.trans hV) le_rfl),
        h.2.2⟩

private theorem sub_jet {n : ℕ} {D : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} {hp : 1 ≤ p} {u v : (Fin n → ℝ) → ℝ} {G H : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : MemSobolev D p hp u G) (hv : MemSobolev D p hp v H) :
    MemSobolev D p hp (u - v) (G - H) :=
  ⟨hu.1.sub hv.1, hu.2.1.sub hv.2.1, hasWeakGradient_sub hu.2.2 hv.2.2⟩

private theorem upright_image {k : ℕ} {Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
    {Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)}
    {O : Set (Fin (k + 1) → ℝ)} (hO : IsFoldPatch Ω Ψ O)
    {y : Fin (k + 1) → ℝ} (hy : y ∈ foldedPatch Ω Ψ O hO) :
    X8_absLast y ∈ Ψ.symm '' O := by
  have hn {x : Fin (k + 1) → ℝ} (hx : x ∈ O) : 0 ≤ Ψ.symm x (Fin.last k) := by
    by_contra! h
    have hm := Ψ.map_target (hO.2.1 hx).1
    rw [hO.1.1] at hm
    have hbad : x ∈ Ψ.target \ closure (Ω : Set (Fin (k + 1) → ℝ)) := by
      rw [← hO.1.2.2.2.2]
      exact ⟨Ψ.symm x, ⟨hm, h⟩, Ψ.right_inv (hO.2.1 hx).1⟩
    exact hbad.2 (hO.2.1 hx).2
  rcases hy with ⟨x, hx, rfl⟩ | ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  · rw [X8_absLast_of_nonneg (hn hx)]
    exact Set.mem_image_of_mem _ hx
  · rcases (hn hx).eq_or_lt with h | h
    · rw [X4_reflectLast_of_last_eq_zero h.symm, X8_absLast_of_nonneg (hn hx)]
      exact Set.mem_image_of_mem _ hx
    · rw [X8_absLast_of_neg (by rw [X4_reflectLast_last]; exact neg_neg_of_pos h),
        X4_reflectLast_reflectLast]
      exact Set.mem_image_of_mem _ hx

private theorem fold_evaluate {k : ℕ} {Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
    {Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)}
    {O : Set (Fin (k + 1) → ℝ)} (hO : IsFoldPatch Ω Ψ O)
    (f : (Fin (k + 1) → ℝ) → ℝ) {y : Fin (k + 1) → ℝ}
    (hy : y ∈ foldedPatch Ω Ψ O hO) :
    foldFunction Ω Ψ O hO f y = f (Ψ (X8_absLast y)) := by
  classical
  rw [foldFunction, ite_eq_left hy]
  split_ifs with h
  · rw [X8_absLast_of_nonneg h]
  · rw [X8_absLast_of_neg (lt_of_not_ge h)]

private theorem fold_sub {k : ℕ} {Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ)}
    {Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ)}
    {O : Set (Fin (k + 1) → ℝ)} (hO : IsFoldPatch Ω Ψ O)
    (f g : (Fin (k + 1) → ℝ) → ℝ) :
    foldFunction Ω Ψ O hO (f - g) = foldFunction Ω Ψ O hO f - foldFunction Ω Ψ O hO g := by
  classical
  funext y
  simp only [foldFunction, Pi.sub_apply]
  split_ifs <;> simp only [sub_zero]

private theorem approximation_bound {n : ℕ} {Ω D : TopologicalSpace.Opens (Fin n → ℝ)}
    (hD : (D : Set (Fin n → ℝ)) ⊆ Ω) {p : ℝ} [Fact (1 ≤ p)]
    {u w : SobolevSpace Ω p} {v : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hv : u.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] v)
    (hG : (fun x => WithLp.ofLp (u.grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] G) :
    eLpNorm (v - ⇑w.value) (ENNReal.ofReal p) (volume.restrict (D : Set (Fin n → ℝ))) +
      eLpNorm (G - fun x => WithLp.ofLp (w.grad x)) (ENNReal.ofReal p)
        (volume.restrict (D : Set (Fin n → ℝ))) ≤ ENNReal.ofReal (2 * ‖u - w‖) := by
  have hm := Measure.restrict_mono (μ := volume) hD le_rfl
  have hvd : (u - w).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] v - ⇑w.value := by
    change ⇑(u.value - w.value) =ᵐ[_] v - ⇑w.value
    filter_upwards [Lp.coeFn_sub u.value w.value, hv] with x hx hx'
    simpa only [Pi.sub_apply, hx'] using hx
  have hgd : (fun x => WithLp.ofLp ((u - w).grad x)) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      G - fun x => WithLp.ofLp (w.grad x) := by
    change (fun x => WithLp.ofLp ((u.grad - w.grad) x)) =ᵐ[_] _
    filter_upwards [Lp.coeFn_sub u.grad w.grad, hG] with x hx hx'
    simp only [Pi.sub_apply, hx, WithLp.ofLp_sub, hx']
  have h1 : ‖(u - w).value‖ ≤ ‖u - w‖ := WithLp.norm_fst_le (x := (u - w).1)
  have h2 : ‖(u - w).grad‖ ≤ ‖u - w‖ := WithLp.norm_snd_le (x := (u - w).1)
  have h3 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (f := fun x => WithLp.ofLp ((u - w).grad x)) (g := ⇑(u - w).grad) (c := (1 : ℝ))
    ((memSobolev_of_sobolevSpace (u - w)).2.1.aestronglyMeasurable)
    (Eventually.of_forall fun x => by
      rw [one_mul]
      calc
        ‖WithLp.ofLp ((u - w).grad x)‖ ≤ len (WithLp.ofLp ((u - w).grad x)) := norm_le_len _
        _ = _ := by rw [← norm_toLp_eq_len, WithLp.toLp_ofLp])
    (ENNReal.ofReal p)
  calc
    _ ≤ eLpNorm (v - ⇑w.value) (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ))) +
        eLpNorm (G - fun x => WithLp.ofLp (w.grad x)) (ENNReal.ofReal p)
          (volume.restrict (Ω : Set (Fin n → ℝ))) :=
      add_le_add (eLpNorm_mono_measure _ hm) (eLpNorm_mono_measure _ hm)
    _ ≤ ‖(u - w).value‖ₑ + ‖(u - w).grad‖ₑ := by
      rw [← eLpNorm_congr_ae hvd, ← eLpNorm_congr_ae hgd, Lp.eNorm_def, Lp.eNorm_def]
      exact add_le_add le_rfl (by simpa using h3)
    _ ≤ _ := by
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by linarith)

private theorem representative_eq {k : ℕ} (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin (k + 1) → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin (k + 1) → ℝ)))
    {p : ℝ} [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < ((k + 1 : ℕ) : ℝ))
    (Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ))
    (O : Set (Fin (k + 1) → ℝ)) (hO : IsFoldPatch Ω Ψ O)
    (Q : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hQ : (Q : Set (Fin (k + 1) → ℝ)) = foldedPatch Ω Ψ O hO)
    (w : SobolevSpace Ω p) {f F : (Fin (k + 1) → ℝ) → ℝ}
    (hf : IsQuasiRepOn p Problem.neumann Ω hΩb hΩL w f)
    (hF : IsQuasiContinuousOn p (Q : Set (Fin (k + 1) → ℝ)) F)
    (hFa : F =ᵐ[volume.restrict (Q : Set (Fin (k + 1) → ℝ))]
      foldFunction Ω Ψ O hO (fun x => w.value x)) :
    QuasiEverywhereOn p (Q : Set (Fin (k + 1) → ℝ))
      (fun y => F y = foldFunction Ω Ψ O hO f y) := by
  classical
  let hr : 1 ≤ p := Fact.out
  have hDopen : IsOpen (O ∩ (Ω : Set (Fin (k + 1) → ℝ))) := by
    obtain ⟨W, hW, hOW⟩ := hO.2.2
    rw [hOW, Set.inter_assoc, Set.inter_eq_right.mpr subset_closure]
    exact hW.inter Ω.isOpen
  let D : TopologicalSpace.Opens (Fin (k + 1) → ℝ) := ⟨_, hDopen⟩
  have hD : (D : Set (Fin (k + 1) → ℝ)) ⊆ Ω := Set.inter_subset_right
  have hm := Measure.restrict_mono (μ := volume) hD le_rfl
  obtain ⟨φ, wExt, s, t, hφ, hExt, hs, ht, _⟩ := exists_ambient_smooth_approx Ω hΩb hΩL p w
  have hp₁ : 1 < p := by linarith
  obtain ⟨_, ⟨hExists, hSub⟩, _⟩ := A1.{0} hp hpn
  obtain ⟨fExt, hfExt, _⟩ := hExists wExt
  have hReps j : IsQuasiContinuousRep p (s j) (φ j) :=
    ⟨isQuasiContinuousOn_of_continuous hp₁ Set.univ (hφ j).1.continuous, (hφ j).2.2.1.symm⟩
  obtain ⟨a, ha, haq⟩ := hSub wExt s hs fExt φ hfExt hReps
  have hEq := hf.2.2 wExt fExt hExt hfExt
  let W : (Fin (k + 1) → ℝ) → ℝ := fun x => w.value x
  let Z : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) := fun x => WithLp.ofLp (w.grad x)
  let v : ℕ → (Fin (k + 1) → ℝ) → ℝ := φ ∘ a
  let J : ℕ → (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) :=
    fun j x i => fderiv ℝ (v j) x (Pi.single i 1)
  have hv j : MemSobolev D p hr (v j) (J j) := by
    have hz := memSobolev_of_sobolevSpace (t (a j))
    have hvt := (hφ (a j)).2.2.2.2.1
    have hjt := (hφ (a j)).2.2.2.2.2
    exact ⟨(hz.1.ae_eq hvt).mono_measure hm, (hz.2.1.ae_eq hjt).mono_measure hm,
      hasWeakGradient_mono (hasWeakGradient_congr_ae hz.2.2 hvt hjt) hD⟩
  have hw : MemSobolev D p hr W Z := by
    have hz := memSobolev_of_sobolevSpace w
    exact ⟨hz.1.mono_measure hm, hz.2.1.mono_measure hm, hasWeakGradient_mono hz.2.2 hD⟩
  let fold := foldFunction Ω Ψ O hO
  obtain ⟨L₁, L₂, hL⟩ := hO.1.2.1
  obtain ⟨c, _, hfold⟩ := (foldlem.sobolev Ω Ψ O hO).1 p hr L₁ L₂
  obtain ⟨G, hG, _⟩ := hfold Ω Ψ O hO hL D Q rfl hQ W Z hw
  have hex j : ∃ V, MemSobolev Q p hr (fold (v j)) V := by
    obtain ⟨V, hV, _⟩ := hfold Ω Ψ O hO hL D Q rfl hQ (v j) (J j) (hv j)
    exact ⟨V, hV⟩
  choose Vs hVs using hex
  have hnorm j :
      eLpNorm (fold (v j) - fold W) (ENNReal.ofReal p) (volume.restrict (Q : Set (Fin (k + 1) →
          ℝ))) +
      eLpNorm (Vs j - G) (ENNReal.ofReal p) (volume.restrict (Q : Set (Fin (k + 1) → ℝ))) ≤
        ENNReal.ofReal c * ENNReal.ofReal (2 * ‖t (a j) - w‖) := by
    obtain ⟨H, hH, hn, _⟩ := hfold Ω Ψ O hO hL D Q rfl hQ (v j - W) (J j - Z) (sub_jet (hv j) hw)
    rw [fold_sub hO] at hn hH
    have he := weakGradient_ae_eq_of_memLpLoc (loc_of_mem (sub_jet (hVs j) hG)) (loc_of_mem hH)
    rw [eLpNorm_congr_ae he]
    exact hn.trans (by
      gcongr
      exact approximation_bound hD (hφ (a j)).2.2.2.2.1 (hφ (a j)).2.2.2.2.2)
  have hb : Tendsto (fun j => ENNReal.ofReal c * ENNReal.ofReal (2 * ‖t (a j) - w‖)) atTop (𝓝 0)
      := by
    have hn : Tendsto (fun j => ‖t (a j) - w‖) atTop (𝓝 0) := by
      simpa only [sub_self, norm_zero, Function.comp_apply] using ((ht.comp
          ha.tendsto_atTop).sub (tendsto_const_nhds (x := w))).norm
    have he : Tendsto (fun j => ENNReal.ofReal (2 * ‖t (a j) - w‖)) atTop (𝓝 0) := by
      simpa only [mul_zero, ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal (tendsto_const_nhds.mul hn : Tendsto (fun j => 2 * ‖t (a j) - w‖)
            _ _)
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul he (Or.inr ENNReal.ofReal_ne_top)
  have hconv (V : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
      (_ : IsCompact (closure (V : Set (Fin (k + 1) → ℝ))))
      (hV : closure (V : Set (Fin (k + 1) → ℝ)) ⊆ Q) :
      Tendsto (fun j => eLpNorm (fold (v j) - fold W) (ENNReal.ofReal p)
        (volume.restrict (V : Set (Fin (k + 1) → ℝ)))) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (Vs j - G) (ENNReal.ofReal p)
        (volume.restrict (V : Set (Fin (k + 1) → ℝ)))) atTop (𝓝 0) := by
    have hle := Measure.restrict_mono (μ := volume) (subset_closure.trans hV) le_rfl
    constructor <;> refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
      (fun _ => bot_le) fun j => (eLpNorm_mono_measure _ hle).trans (le_trans ?_ (hnorm j))
    · exact le_add_right le_rfl
    · exact le_add_left le_rfl
  obtain ⟨b, hbmono, hbq⟩ := (lem_qc.qe_subsequence p hp hpn).2 Q (fold W) G (fold ∘ v) Vs
    (loc_of_mem hG) (fun j => loc_of_mem (hVs j)) hconv
  have hcont j : ContinuousOn (fold (v j)) (Q : Set (Fin (k + 1) → ℝ)) := by
    have hsx : Set.MapsTo X8_absLast (Q : Set (Fin (k + 1) → ℝ)) Ψ.source := by
      intro y hy
      rw [hQ] at hy
      obtain ⟨x, hx, hx'⟩ := upright_image hO hy
      rw [← hx']
      exact Ψ.map_target (hO.2.1 hx).1
    have H := ((hφ (a j)).1.continuous.comp_continuousOn
      (Ψ.continuousOn.comp X8_continuous_absLast.continuousOn hsx))
    exact H.congr fun y hy => fold_evaluate hO (v j) (hQ ▸ hy)
  have hcontQC j : IsQuasiContinuousOn p (Q : Set (Fin (k + 1) → ℝ)) ((fold ∘ v) j) := by
    intro ε hε
    refine ⟨∅, isOpen_empty, ?_, ?_⟩
    · rw [capacity_empty hp₁]
      exact ENNReal.ofReal_pos.mpr hε
    · simpa only [Set.sdiff_empty, Function.comp_apply] using hcont j
  have hq := hbq F (fold ∘ v) hF hFa hcontQC (fun _ => EventuallyEq.rfl)
  let E : Set (Fin (k + 1) → ℝ) :=
    O ∩ ({x | x ∈ closure (Ω : Set (Fin (k + 1) → ℝ)) ∧ f x ≠ fExt x} ∪
      {x | x ∈ Set.univ ∧ ¬ Tendsto (fun j => v j x) atTop (𝓝 (fExt x))})
  have hEp : IsPolar p E := isPolar_mono Set.inter_subset_right (isPolar_union hp₁ hEq haq)
  have hEp' := (polar_fold_iff hp hpn hO (Set.inter_subset_left : E ⊆ O)).mp hEp
  change IsPolar p _
  refine isPolar_mono ?_ (isPolar_union hp₁ hq hEp')
  rintro y ⟨hyQ, hyne⟩
  by_cases hx : X8_absLast y ∈ Ψ.symm '' E
  · right
    by_cases h : 0 ≤ y (Fin.last k)
    · exact Or.inl (X8_absLast_of_nonneg h ▸ hx)
    · exact Or.inr ⟨X8_absLast y, hx, by rw [X8_absLast_of_neg (lt_of_not_ge h),
        X4_reflectLast_reflectLast]⟩
  · have hy : y ∈ foldedPatch Ω Ψ O hO := hQ ▸ hyQ
    obtain ⟨x, hxO, hx'⟩ := upright_image hO hy
    have hxE : x ∉ E := fun he => hx ⟨x, he, hx'⟩
    have hxF : f x = fExt x := by
      by_contra! hn
      exact hxE ⟨hxO, Or.inl ⟨(hO.2.1 hxO).2, hn⟩⟩
    have hxlim : Tendsto (fun j => v j x) atTop (𝓝 (f x)) := by
      rw [hxF]
      by_contra! hn
      exact hxE ⟨hxO, Or.inr ⟨Set.mem_univ _, hn⟩⟩
    have heval (g : (Fin (k + 1) → ℝ) → ℝ) : fold g y = g x := by
      change foldFunction Ω Ψ O hO g y = g x
      rw [fold_evaluate hO g hy, ← hx', Ψ.right_inv (hO.2.1 hxO).1]
    left
    refine ⟨hyQ, fun hlim => hyne ?_⟩
    have hlim' : Tendsto (fun j => v (b j) x) atTop (𝓝 (F y)) := by
      convert hlim using 1
      funext j
      exact (heval (v (b j))).symm
    exact (tendsto_nhds_unique hlim' (hxlim.comp hbmono.tendsto_atTop)).trans (heval f).symm

/-- `foldlem#capacity` (clause (fo5) of `foldlem`): folding transfers polar
sets, the measure types "does not charge polar sets" and "carried by a polar set", and quasi
continuous representatives of bounded `W^{1,p}(Ω)` functions. -/
theorem foldlem.capacity {k : ℕ} (Ω : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin (k + 1) → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin (k + 1) → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < ((k + 1 : ℕ) : ℝ))
    (Ψ : OpenPartialHomeomorph (Fin (k + 1) → ℝ) (Fin (k + 1) → ℝ))
    (O : Set (Fin (k + 1) → ℝ)) (hO : IsFoldPatch Ω Ψ O)
    (OΨ : TopologicalSpace.Opens (Fin (k + 1) → ℝ))
    (hOΨ : (OΨ : Set (Fin (k + 1) → ℝ)) = foldedPatch Ω Ψ O hO) :
    (∀ E : Set (Fin (k + 1) → ℝ), E ⊆ O →
      (IsPolar p E ↔ IsPolar p (Ψ.symm '' E ∪ reflectLast '' (Ψ.symm '' E)))) ∧
    (∀ α : SignedMeasure ↥(closure (Ω : Set (Fin (k + 1) → ℝ))),
      (∀ E : Set ↥(closure (Ω : Set (Fin (k + 1) → ℝ))), MeasurableSet E →
        IsPolar p (Subtype.val '' E) → α.totalVariation (E ∩ Subtype.val ⁻¹' O) = 0) →
      ∀ F : Set (Fin (k + 1) → ℝ), MeasurableSet F → IsPolar p F →
        (foldMeasure Ω Ψ O hO α).totalVariation F = 0) ∧
    (∀ α : SignedMeasure ↥(closure (Ω : Set (Fin (k + 1) → ℝ))),
      (∃ E : Set ↥(closure (Ω : Set (Fin (k + 1) → ℝ))), MeasurableSet E ∧
        IsPolar p (Subtype.val '' E) ∧ α.totalVariation (Eᶜ ∩ Subtype.val ⁻¹' O) = 0) →
      ∃ F : Set (Fin (k + 1) → ℝ), MeasurableSet F ∧ IsPolar p F ∧
        (foldMeasure Ω Ψ O hO α).totalVariation Fᶜ = 0) ∧
    (∀ w : SobolevSpace Ω p, MemLp w.value ⊤ (volume.restrict (Ω : Set (Fin (k + 1) → ℝ))) →
      ∀ f : (Fin (k + 1) → ℝ) → ℝ, IsQuasiRepOn p Problem.neumann Ω hΩb hΩL w f →
      ∀ F : (Fin (k + 1) → ℝ) → ℝ, IsQuasiContinuousOn p (OΨ : Set (Fin (k + 1) → ℝ)) F →
        F =ᵐ[volume.restrict (OΨ : Set (Fin (k + 1) → ℝ))]
          foldFunction Ω Ψ O hO (fun x => w.value x) →
        QuasiEverywhereOn p (OΨ : Set (Fin (k + 1) → ℝ))
          (fun y => F y = foldFunction Ω Ψ O hO f y)) := by
  classical
  have hp₁ : 1 < p := by linarith
  let D := closure (Ω : Set (Fin (k + 1) → ℝ))
  let A : Set D := Subtype.val ⁻¹' O
  let g : D → (Fin (k + 1) → ℝ) :=
    fun x => if (x : Fin (k + 1) → ℝ) ∈ O then Ψ.symm x else 0
  have hA : MeasurableSet A := measurable_subtype_coe (patch_measurable hO)
  have hg : Measurable g := measurable_inverseOn_patch hO
  have hR : Measurable (reflectLast : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ)) :=
    X4_continuous_reflectLast.measurable
  refine ⟨fun E hE => polar_fold_iff hp hpn hO hE, ?_, ?_, ?_⟩
  · intro α hα F hF hFp
    let V := F ∪ reflectLast '' F
    have hV : MeasurableSet V := hF.union (X4_measurableEmbedding.measurableSet_image.mpr hF)
    have hVp : IsPolar p V := isPolar_union hp₁ hFp (reflection_polar hp hpn hFp)
    let E := g ⁻¹' V ∩ A
    have hE : MeasurableSet E := (hg hV).inter hA
    have hEO : Subtype.val '' E ⊆ O := by rintro x ⟨z, hz, rfl⟩; exact hz.2
    have hEp : IsPolar p (Subtype.val '' E) := by
      refine (polar_fold_iff hp hpn hO hEO).mpr (isPolar_mono ?_ hVp)
      have hs : Ψ.symm '' (Subtype.val '' E) ⊆ V := by
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        have h : g x ∈ V := hx.1
        have hgx : g x = Ψ.symm x := ite_eq_left hx.2
        exact hgx ▸ h
      refine Set.union_subset hs ((Set.image_mono hs).trans ?_)
      change reflectLast '' (F ∪ reflectLast '' F) ⊆ F ∪ reflectLast '' F
      rw [Set.image_union, Set.image_image, show (fun x => reflectLast (reflectLast x)) = id from
        funext X4_reflectLast_reflectLast, Set.image_id]
      exact Set.union_comm _ _ |>.subset
    have hn := hα E hE hEp
    apply fold_null_of_preimages hO α hF
    · apply measure_mono_null _ hn
      intro x hx
      change _ ∧ _
      refine ⟨⟨?_, hx.1⟩, hx.1⟩
      change g x ∈ V
      rw [show g x = Ψ.symm x from ite_eq_left hx.1]
      exact Or.inl hx.2
    · apply measure_mono_null _ hn
      intro x hx
      change _ ∧ _
      refine ⟨⟨?_, hx.1⟩, hx.1⟩
      change g x ∈ V
      rw [show g x = Ψ.symm x from ite_eq_left hx.1]
      exact Or.inr ⟨reflectLast (Ψ.symm x), hx.2, X4_reflectLast_reflectLast _⟩
  · intro α hα
    obtain ⟨E, hE, hEp, hEn⟩ := hα
    let K := Subtype.val '' (E ∩ A)
    let F := Ψ.symm '' K ∪ reflectLast '' (Ψ.symm '' K)
    have hKO : K ⊆ O := by rintro x ⟨z, hz, rfl⟩; exact hz.2
    have hK : MeasurableSet K :=
      (MeasurableEmbedding.subtype_coe isClosed_closure.measurableSet).measurableSet_image.mpr
          (hE.inter hA)
    have hKi : MeasurableSet (Ψ.symm '' K) := by
      rw [Ψ.symm_image_eq_source_inter_preimage (fun x hx => (hO.2.1 (hKO hx)).1)]
      have h := Ψ.continuousOn.measurable_piecewise
        (continuousOn_const (c := (0 : Fin (k + 1) → ℝ))) Ψ.open_source.measurableSet
      refine (Ψ.open_source.measurableSet.inter (h hK)).congr ?_
      apply Set.ext
      intro x
      simp only [Set.mem_inter_iff, Set.mem_preimage]
      exact and_congr_right (fun hx => by rw [Set.piecewise_eq_of_mem _ _ _ hx])
    have hFm : MeasurableSet F := hKi.union (X4_measurableEmbedding.measurableSet_image.mpr hKi)
    refine ⟨F, hFm, (polar_fold_iff hp hpn hO hKO).mp (isPolar_mono (Set.image_mono
      Set.inter_subset_left) hEp), ?_⟩
    apply fold_null_of_preimages hO α hFm.compl
    · apply measure_mono_null _ hEn
      intro x hx
      change _ ∧ _
      refine ⟨fun he => hx.2 (Or.inl ?_), hx.1⟩
      exact ⟨x, ⟨x, ⟨he, hx.1⟩, rfl⟩, rfl⟩
    · apply measure_mono_null _ hEn
      intro x hx
      change _ ∧ _
      refine ⟨fun he => hx.2 (Or.inr ?_), hx.1⟩
      exact Set.mem_image_of_mem reflectLast ⟨x, ⟨x, ⟨he, hx.1⟩, rfl⟩, rfl⟩
  · intro w _ f hf F hF hFa
    exact representative_eq Ω hΩb hΩL hp hpn Ψ O hO OΨ hOΨ w hf hF hFa

end PLaplace.Paper

end
