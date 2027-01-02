/-
Copyright (c) 2026 Christophe Vuong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christophe Vuong
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Coordinates indexed by faces

A `k`-uniform hypergraphon is a function of `2 ^ k - 2` coordinates, one for each nonempty proper
subset of `Fin k`. This file has these coordinates, on any vertex set, and two maps that preserve
the product of the uniform measures.

## Main definitions

* `LowerFace V k`: the nonempty finite subsets of `V` with fewer than `k` elements.
* `pullback φ x`: the coordinates `x` read along an embedding `φ` of the vertices.

## Main results

* `measurePreserving_pullback`: `pullback φ` preserves the uniform measure.
* `measurePreserving_diagonal`: so does reading each coordinate in a copy chosen in advance.
* `abs_integral_le_of_forall_pullback`: a bound for the integral over the faces of `k` vertices,
  the others being fixed, bounds the whole integral.

## References

* Y. Zhao, *Hypergraph limits: a regularity approach*, Random Structures Algorithms 47 (2015),
  205-226, doi:10.1002/rsa.20537, for the coordinates of a hypergraphon.
-/

@[expose] public section

open MeasureTheory unitInterval

namespace HypergraphLimits

variable {V V' : Type*} {k : ℕ}

/-- The nonempty finite subsets of `V` with fewer than `k` elements. -/
abbrev LowerFace (V : Type*) (k : ℕ) : Type _ := {s : Finset V // s.Nonempty ∧ s.card < k}

namespace LowerFace

/-- The image of a face under an embedding of the vertices. -/
def map (φ : V ↪ V') (s : LowerFace V k) : LowerFace V' k :=
  ⟨s.val.map φ, s.property.1.map, by simpa using s.property.2⟩

@[simp] theorem coe_map (φ : V ↪ V') (s : LowerFace V k) : (s.map φ).val = s.val.map φ := rfl

theorem map_injective (φ : V ↪ V') : Function.Injective (map φ : LowerFace V k → LowerFace V' k) :=
  fun _ _ h => Subtype.ext (Finset.map_injective φ (congrArg Subtype.val h))

end LowerFace

/-- The face of a single vertex. -/
def vertexFace (hk : 1 < k) (v : V) : LowerFace V k := ⟨{v}, by simp, by simpa using hk⟩

@[simp] theorem map_vertexFace (hk : 1 < k) (φ : V ↪ V') (v : V) :
    (vertexFace hk v).map φ = vertexFace hk (φ v) :=
  Subtype.ext (Finset.map_singleton φ v)

/-- The coordinates of a point read along an embedding of the vertices. -/
def pullback (φ : V ↪ V') (x : LowerFace V' k → I) : LowerFace V k → I := fun s => x (s.map φ)

@[simp] theorem pullback_apply (φ : V ↪ V') (x : LowerFace V' k → I) (s : LowerFace V k) :
    pullback φ x s = x (s.map φ) := rfl

theorem measurable_pullback (φ : V ↪ V') :
    Measurable (pullback φ : (LowerFace V' k → I) → LowerFace V k → I) :=
  Measurable.of_eval fun s => measurable_pi_apply (s.map φ)

/-- `pullback φ` preserves the uniform measure. -/
theorem measurePreserving_pullback [Fintype V] [Fintype V'] (φ : V ↪ V') :
    MeasurePreserving (pullback φ : (LowerFace V' k → I) → LowerFace V k → I) := by
  classical
  refine ⟨measurable_pullback φ, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply (measurable_pullback φ) (MeasurableSet.univ_pi hs)]
  have hpre : (pullback φ : (LowerFace V' k → I) → LowerFace V k → I) ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ fun t => ⋂ (a : LowerFace V k) (_ : a.map φ = t), s a := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_imp_iff, pullback_apply,
      Set.mem_iInter]
    exact ⟨fun h t a ha => ha ▸ h a, fun h a => h _ a rfl⟩
  rw [hpre, volume_pi_pi]
  have hone : ∀ t ∉ Finset.univ.image (LowerFace.map φ : LowerFace V k → LowerFace V' k),
      volume (⋂ (a : LowerFace V k) (_ : a.map φ = t), s a) = 1 := by
    intro t ht
    have : (⋂ (a : LowerFace V k) (_ : a.map φ = t), s a) = Set.univ := by
      simp only [Set.iInter_eq_univ]
      exact fun a ha => absurd (Finset.mem_image.2 ⟨a, Finset.mem_univ a, ha⟩) ht
    rw [this, measure_univ]
  rw [← Finset.prod_subset (Finset.subset_univ _) fun t _ ht => hone t ht,
    Finset.prod_image (LowerFace.map_injective φ).injOn]
  refine Finset.prod_congr rfl fun a _ => congrArg _ ?_
  ext y
  simp only [Set.mem_iInter]
  exact ⟨fun h => h a rfl, fun h b hb => LowerFace.map_injective φ hb ▸ h⟩

/-- Reading the coordinate `j` in the copy number `b j` of the coordinates preserves the measure. -/
theorem measurePreserving_diagonal {J : Type*} [Fintype J] [Fintype V] (b : J → V) :
    MeasurePreserving (fun (x : V → J → I) (j : J) => x (b j) j) := by
  classical
  have hm : Measurable fun (x : V → J → I) (j : J) => x (b j) j :=
    Measurable.of_eval fun j => (measurable_pi_apply j).comp (measurable_pi_apply (b j))
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun (x : V → J → I) (j : J) => x (b j) j) ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ fun v => Set.pi Set.univ fun j => if b j = v then s j else Set.univ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_imp_iff]
    refine ⟨fun h v j => ?_, fun h j => by simpa using h (b j) j⟩
    split_ifs with hj
    · exact hj ▸ h j
    · trivial
  rw [hpre, volume_pi_pi]
  simp_rw [volume_pi_pi]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.prod_eq_single (b j) (fun v _ hv => by simp [hv.symm]) (by simp)]
  simp

section Fubini

variable [Fintype V]

/-- Integrating over all coordinates is integrating first over the coordinates of the image of `g`,
then over the others. A bound for the inner integral bounds the whole. -/
theorem abs_integral_le_of_forall_section {A J : Type*} [Fintype A] [Fintype J] {g : A → J}
    (hg : Function.Injective g) {f : (J → I) → ℝ} (hf : Measurable f) {C δ : ℝ}
    (hC : ∀ x, |f x| ≤ C)
    (h : ∀ G : (A → I) → J → I, Measurable G → (∀ y s, G y (g s) = y s) →
      (∀ y y' t, (∀ s, g s = t → y s = y' s) → G y t = G y' t) → |∫ y, f (G y)| ≤ δ) :
    |∫ x, f x| ≤ δ := by
  classical
  let p : J → Prop := fun t => ∃ s, g s = t
  let e : A ≃ {t // p t} := Equiv.ofInjective _ hg
  let A := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : J => I) p
  let B := MeasurableEquiv.piCongrLeft (fun _ : {t // p t} => I) e
  have hA : MeasurePreserving A.symm :=
    (volume_preserving_piEquivPiSubtypeProd (fun _ : J => I) p).symm
  have hB : MeasurePreserving B := volume_measurePreserving_piCongrLeft (fun _ => I) e
  have hint : Integrable (fun q => f (A.symm q)) := by
    refine Integrable.of_bound (hf.comp A.symm.measurable).aestronglyMeasurable C
      (ae_of_all _ fun q => ?_)
    exact hC _
  have hB' : ∀ y s, B y (e s) = y s := fun y s =>
    Equiv.piCongrLeft_apply_apply (fun _ : {t // p t} => I) e y s
  rw [← hA.integral_comp' f, Measure.volume_eq_prod, integral_prod_symm _ hint]
  have hz : ∀ z : {t // ¬ p t} → I, |∫ w, f (A.symm (w, z))| ≤ δ := by
    intro z
    rw [← hB.integral_comp' fun w => f (A.symm (w, z))]
    refine h (fun y => A.symm (B y, z))
      (A.symm.measurable.comp (B.measurable.prodMk measurable_const)) (fun y s => ?_) ?_
    · have hs : p (g s) := ⟨s, rfl⟩
      change (if h : p (g s) then B y ⟨_, h⟩ else z ⟨_, h⟩) = y s
      rw [dite_eq_left hs]
      exact hB' y s
    · intro y y' t hy
      change (if h : p t then B y ⟨_, h⟩ else z ⟨_, h⟩) =
        (if h : p t then B y' ⟨_, h⟩ else z ⟨_, h⟩)
      by_cases ht : p t
      · obtain ⟨s, rfl⟩ := ht
        have hs : p (g s) := ⟨s, rfl⟩
        rw [dite_eq_left hs, dite_eq_left hs]
        exact (hB' y s).trans ((hy s rfl).trans (hB' y' s).symm)
      · rw [dite_eq_right ht, dite_eq_right ht]
  have := norm_integral_le_of_norm_le_const (μ := (volume : Measure ({t // ¬ p t} → I)))
    (f := fun z => ∫ w, f (A.symm (w, z))) (ae_of_all _ hz)
  simpa using this

/-- `abs_integral_le_of_forall_section` for the coordinates of the faces of the image of `φ`. -/
theorem abs_integral_le_of_forall_pullback (φ : Fin k ↪ V) {f : (LowerFace V k → I) → ℝ}
    (hf : Measurable f) {C δ : ℝ} (hC : ∀ x, |f x| ≤ C)
    (h : ∀ G : (LowerFace (Fin k) k → I) → LowerFace V k → I, Measurable G →
      (∀ y, pullback φ (G y) = y) →
      (∀ y y' t, (∀ s, s.map φ = t → y s = y' s) → G y t = G y' t) →
      |∫ y, f (G y)| ≤ δ) :
    |∫ x, f x| ≤ δ :=
  abs_integral_le_of_forall_section (LowerFace.map_injective φ) hf hC fun G hG hGy =>
    h G hG fun y => funext (hGy y)

end Fubini

end HypergraphLimits
