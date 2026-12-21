/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.SkorokhodBinaryCodeSampling
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.SkorokhodPrefixLaw

/-! # Skorokhod uniform code law -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
namespace PathLaws

/-- Exact binary-code sampling from a uniform variable, an ingredient supplied by
Lean for the Skorokhod representation cited in DOV Lemma L:Sn-tight, where the
coupling yields almost sure convergence on compact sets. -/
theorem exists_uniform_binary_code_law_sampler
    (ν : Measure (ℕ → Bool)) [IsProbabilityMeasure ν] :
    let w (p : List Bool) := (ν {v | List.ofFn
      (fun i : Fin p.length => v i.val) = p}).toReal
    let ρ := (volume : Measure ℝ).restrict (Ico 0 1)
    ∃ (lo : List Bool → ℝ) (sample : ℝ → ℕ → Bool),
      lo [] = 0 ∧ Measurable sample ∧ ρ.map sample = ν ∧
      (∀ p b, lo (p ++ [b]) =
        lo p + if b then w (p ++ [false]) else 0) ∧
      ∀ (p : List Bool) u, u ∈ Ico (0 : ℝ) 1 →
        (List.ofFn (fun i : Fin p.length => sample u i.val) = p ↔
          u ∈ Ico (lo p) (lo p + w p)) := by
  classical
  let C (p : List Bool) : Set (ℕ → Bool) :=
    {v | List.ofFn (fun i : Fin p.length => v i.val) = p}
  let w (p : List Bool) : ℝ := (ν (C p)).toReal
  have hCmeas (p : List Bool) : MeasurableSet (C p) := by
    have hm : Measurable (fun v : ℕ → Bool => fun i : Fin p.length => v i.val) :=
      .of_eval fun i => measurable_pi_apply i.val
    have heq : C p = (fun v : ℕ → Bool => fun i : Fin p.length => v i.val) ⁻¹'
        {fun i : Fin p.length => p.get i} := by
      ext v
      change List.ofFn (fun i : Fin p.length => v i.val) = p ↔
        (fun i : Fin p.length => v i.val) = p.get
      simpa only [List.ofFn_get] using
        (List.ofFn_inj (f := fun i : Fin p.length => v i.val) (g := p.get))
    rw [heq]
    exact hm (MeasurableSet.singleton _)
  -- A prefix decomposes into its two disjoint snoc cylinders.
  have hsnoc (p : List Bool) (b : Bool) (v : ℕ → Bool) :
      v ∈ C (p ++ [b]) ↔ v ∈ C p ∧ v p.length = b := by
    simp only [C, mem_ofPred_eq, List.length_append, List.length_singleton]
    rw [List.ofFn_succ']
    simp only [Fin.val_cast, Fin.val_castSucc, Fin.val_last, ← List.concat_eq_append,
      List.concat_inj]
  have hsplit (p : List Bool) : C p = C (p ++ [false]) ∪ C (p ++ [true]) := by
    ext v
    simp only [mem_union, hsnoc]
    cases v p.length <;> simp
  have hdisj (p : List Bool) : Disjoint (C (p ++ [false])) (C (p ++ [true])) := by
    apply Set.disjoint_left.mpr
    intro v hf ht
    have hf' := (hsnoc p false v).mp hf
    have ht' := (hsnoc p true v).mp ht
    exact Bool.noConfusion (hf'.2.symm.trans ht'.2)
  have hw : ∀ p, 0 ≤ w p := fun p => ENNReal.toReal_nonneg
  have hroot : w [] = 1 := by simp [w, C]
  have hchildren (p : List Bool) : w (p ++ [false]) + w (p ++ [true]) = w p := by
    have h := measure_union (μ := ν) (hdisj p) (hCmeas (p ++ [true]))
    rw [← hsplit p] at h
    dsimp [w]
    rw [← ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _), ← h]
  -- The interval construction has the prescribed masses on the subtype.
  obtain ⟨lo, f, hlo, hf, hrec, hinter, hmass⟩ :=
    exists_binary_prefix_interval_sampler w hw hroot hchildren
  let m : Measure (Ico (0 : ℝ) 1) := Measure.comap ((↑) : Ico (0 : ℝ) 1 → ℝ) volume
  have hmmap : m.map ((↑) : Ico (0 : ℝ) 1 → ℝ) =
      (volume : Measure ℝ).restrict (Ico 0 1) := map_comap_subtype_coe measurableSet_Ico volume
  have hmfinite : IsFiniteMeasure m := by
    refine ⟨?_⟩
    rw [comap_subtype_coe_apply measurableSet_Ico]
    have hi : ((↑) : Ico (0 : ℝ) 1 → ℝ) '' Set.univ = Ico 0 1 := by simpa only [Set.image_univ]
      using (Subtype.range_coe (s := Ico (0 : ℝ) 1))
    rw [hi, Real.volume_Ico]
    simp
  let : IsFiniteMeasure m := hmfinite
  have hlaw : m.map f = ν := by
    apply binary_code_measure_ext_prefix
    intro p
    have hp : MeasurableSet (C p) := hCmeas p
    rw [Measure.map_apply hf hp]
    change m {u | List.ofFn (fun i : Fin p.length => f u i.val) = p} = ν (C p)
    rw [hmass p, ENNReal.ofReal_toReal (measure_ne_top ν _)]
  -- Extend by the zero code and transfer the subtype law to restricted volume.
  let sample : ℝ → ℕ → Bool := fun x => if h : x ∈ Ico (0 : ℝ) 1 then f ⟨x, h⟩ else fun _ => false
  have hs : Measurable sample := by
    exact Measurable.dite hf measurable_const measurableSet_Ico
  have hcomp : sample ∘ ((↑) : Ico (0 : ℝ) 1 → ℝ) = f := by
    funext u
    exact dite_eq_left u.property
  have hmap : ((volume : Measure ℝ).restrict (Ico 0 1)).map sample = ν := by
    rw [← hmmap, Measure.map_map hs measurable_subtype_coe, hcomp, hlaw]
  refine ⟨lo, sample, hlo, hs, hmap, hrec, ?_⟩
  intro p u hu
  have he : sample u = f ⟨u, hu⟩ := dite_eq_left hu
  simpa only [he, w, C] using hinter p ⟨u, hu⟩

end PathLaws
