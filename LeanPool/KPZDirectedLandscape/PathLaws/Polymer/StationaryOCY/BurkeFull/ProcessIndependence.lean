/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.ProcessLaw
public import Mathlib.Data.Finset.Sum

/-! # Process independence -/

@[expose] public section

/-!
# Joint process independence along a down-right path

Finite corner laws extend through the cylinder sigma-algebras, and the
upper-environment induction closes Z, `cor:Burke`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology ENNReal

namespace PathLaws.StationaryOCY.BF.Burke

/-- Strict upper horizontal increments in Z, `eq:upper-path-variables`. -/
abbrev UpperIncrement {n : ℕ+} (x : DownRightPath n) :=
  (k : {k : Fin (n.val + 1) // 0 < k.val}) ×
    {st : horizontalInterval x k.val × horizontalInterval x k.val // st.1.val < st.2.val}

/-- Upper increment and ratio observations in Z, `eq:upper-path-variables`. -/
abbrev UpperObservation {n : ℕ+} (x : DownRightPath n) :=
  UpperIncrement x ⊕ {i : Fin n.val // 0 < i.val}

/-- An upper observation at its guarded parameter; Z, `eq:upper-path-variables`. -/
noncomputable def upperObservation {β : PositiveReal} {n : ℕ+}
    (M : Model β n.val) (x : DownRightPath n) : UpperObservation x → ℝ
  | .inl ⟨k, st⟩ => horizontal M x k.val st.val.2 - horizontal M x k.val st.val.1
  | .inr i => G M (x.val i.val) i.val

/-- Upper observations are measurable; Z, `cor:Burke`, cylinder passage. -/
theorem measurable_upperObservation {β : PositiveReal} {n : ℕ+}
    (x : DownRightPath n) (j : UpperObservation x) :
    Measurable (fun M : Model β n.val => upperObservation M x j) := by
  cases j with
  | inl j => exact (measurable_horizontal x _ _).sub (measurable_horizontal x _ _)
  | inr i => exact measurable_ratio _ _

/-- Every finite upper cylinder factors through one of the allowed corner
vectors; Z, `eq:upper-path-variables` and `cor:Burke`. -/
theorem encode_upper {β : PositiveReal} {n : ℕ+} (x : DownRightPath n)
    (I : Finset (UpperObservation x)) :
    ∃ (p q : ℕ) (k : Fin p → Fin (n.val + 1)) (_hk : ∀ r, 0 < (k r).val)
      (s t : (r : Fin p) → horizontalInterval x (k r))
      (_hst : ∀ r, (s r).val < (t r).val) (ℓ : Fin q → Fin n.val)
      (_hinj : Function.Injective ℓ) (_hpos : ∀ r, 0 < (ℓ r).val)
      (R : (Fin (p + q) → ℝ) → (I → ℝ)),
      Measurable R ∧ ∀ M : Model β n.val,
        R (U M x k s t ℓ) = fun i => upperObservation M x i.val := by
  classical
  let p := Fintype.card I.toLeft
  let q := Fintype.card I.toRight
  let e : Fin p ≃ I.toLeft := (Fintype.equivFin I.toLeft).symm
  let d : Fin q ≃ I.toRight := (Fintype.equivFin I.toRight).symm
  let k (r : Fin p) := (e r).val.1.val
  let s (r : Fin p) : horizontalInterval x (k r) := (e r).val.2.val.1
  let t (r : Fin p) : horizontalInterval x (k r) := (e r).val.2.val.2
  let ℓ (r : Fin q) := (d r).val.val
  let v : I → Fin (p + q) := fun i => match i with
    | ⟨.inl j, hj⟩ => Fin.castAdd q (e.symm ⟨j, Finset.mem_toLeft.mpr hj⟩)
    | ⟨.inr j, hj⟩ => Fin.natAdd p (d.symm ⟨j, Finset.mem_toRight.mpr hj⟩)
  have hinj : Function.Injective ℓ := by
    intro i j hij
    apply d.injective
    exact Subtype.ext (Subtype.ext hij)
  refine ⟨p, q, k, fun r => (e r).val.1.property, s, t,
    fun r => (e r).val.2.property, ℓ, hinj, fun r => (d r).val.property,
    fun z i => z (v i), Measurable.of_eval (fun i => measurable_pi_apply (v i)), ?_⟩
  intro M
  funext i
  rcases i with ⟨j, hj⟩
  cases j with
  | inl j =>
    change U M x k s t ℓ (Fin.castAdd q (e.symm ⟨j, Finset.mem_toLeft.mpr hj⟩)) = _
    rw [U, Fin.append_left]
    change upperObservation M x (.inl (e (e.symm ⟨j, Finset.mem_toLeft.mpr hj⟩)).val) = _
    rw [e.apply_symm_apply]
  | inr j =>
    change U M x k s t ℓ (Fin.natAdd p (d.symm ⟨j, Finset.mem_toRight.mpr hj⟩)) = _
    rw [U, Fin.append_right]
    change upperObservation M x (.inr (d (d.symm ⟨j, Finset.mem_toRight.mpr hj⟩)).val) = _
    rw [d.apply_symm_apply]

/-- A noninitial horizontal index is positive; Z, `eq:upper-path-variables`. -/
theorem positive_inl {n : ℕ+} {k : Fin (n.val + 1)}
    (h : (Sum.inl k : Fin (n.val + 1) ⊕ Fin n.val) ≠ .inl 0) : 0 < k.val := by
  by_contra hk
  apply h
  congr 1
  apply Fin.ext
  simp only [Fin.val_zero]
  omega

/-- A noninitial ratio index is positive; Z, `eq:upper-path-variables`. -/
theorem positive_inr {n : ℕ+} {i : Fin n.val}
    (h : (Sum.inr i : Fin (n.val + 1) ⊕ Fin n.val) ≠ .inr 0) : 0 < i.val := by
  by_contra hi
  apply h
  congr 1
  apply Fin.ext
  simp only [Fin.val_zero]
  omega

/-- Recover the upper paths from their strict increments and their zero
initial values, retaining all upper ratios; Z, `cor:Burke`. -/
noncomputable def recoverUpper {n : ℕ+} (x : DownRightPath n)
    (v : UpperObservation x → ℝ) : (j : UpperIndex n) → OutputSpace x j.val
  | ⟨.inl k, hk⟩ => fun s => if hs : s.val = 0 then 0 else
      v (.inl ⟨⟨k, positive_inl hk.1⟩,
        ⟨(⟨0, zero_mem_interval x k⟩, s), pos_iff_ne_zero.mpr hs⟩⟩)
  | ⟨.inr i, hi⟩ => v (.inr ⟨i, positive_inr hi.2⟩)

/-- The reconstruction uses only evaluation maps;
Z, `cor:Burke`, the cylinder sigma-algebra of each horizontal process. -/
theorem measurable_recoverUpper {n : ℕ+} (x : DownRightPath n) :
    Measurable (recoverUpper x) := by
  apply Measurable.of_eval
  rintro ⟨j, hj⟩
  cases j with
  | inl k =>
    apply Measurable.of_eval
    intro s
    dsimp only [recoverUpper]
    split
    · exact measurable_const
    · exact measurable_pi_apply _
  | inr i => exact measurable_pi_apply _

/-- All upper coordinates are recovered pointwise, including degenerate
horizontal intervals; Z, `cor:Burke`. -/
theorem recoverUpper_observation {β : PositiveReal} {n : ℕ+}
    (M : Model β n.val) (x : DownRightPath n) :
    recoverUpper x (upperObservation M x) = fun j : UpperIndex n => pathOutput x j.val M := by
  funext ⟨j, hj⟩
  cases j with
  | inl k =>
    funext s
    dsimp only [recoverUpper]
    split
    · rename_i hs
      have he : s = ⟨0, zero_mem_interval x k⟩ := Subtype.ext hs
      change 0 = horizontal M x k s
      rw [he, horizontal_zero]
    · change horizontal M x k s - horizontal M x k ⟨0, zero_mem_interval x k⟩ = horizontal M x k s
      rw [horizontal_zero, sub_zero]
  | inr i => rfl

/-- Output random elements are measurable in their product sigma-algebras;
Z, `cor:Burke`, cylinder extension. -/
theorem measurable_pathOutput {β : PositiveReal} {n : ℕ+} (x : DownRightPath n)
    (j : Fin (n.val + 1) ⊕ Fin n.val) : Measurable (pathOutput (β := β) x j) := by
  cases j with
  | inl k => exact Measurable.of_eval (fun s => measurable_horizontal x k s)
  | inr i => exact measurable_ratio _ _

/-- The induction hypothesis transports to the current upper intervals;
Z, `cor:Burke`, restriction of the upper model's bottom horizontal path. -/
theorem drop_upper_independent {β : PositiveReal} {n : ℕ+}
    (P : Measure (Model β (n.val + 1))) [IsProbabilityMeasure P]
    (x : DownRightPath ⟨n.val + 1, by omega⟩)
    (hi : iIndepFun (pathOutput (dropPath x)) (P.map dropModel)) :
    iIndepFun (m := fun j : UpperIndex ⟨n.val + 1, by omega⟩ =>
      outputSpaceMeasurable (n := ⟨n.val + 1, by omega⟩) x j.val)
      (fun j : UpperIndex ⟨n.val + 1, by omega⟩ =>
      fun M => pathOutput (n := ⟨n.val + 1, by omega⟩) x j.val M) P := by
  classical
  have hp := pullback_independent P dropModel measurable_dropModel (pathOutput (dropPath x))
    (fun j => (measurable_pathOutput (dropPath x) j).aemeasurable) hi
  let r : (j : Fin (n.val + 1) ⊕ Fin n.val) →
      OutputSpace (dropPath x) j → OutputSpace (n := ⟨n.val + 1, by omega⟩) x (upperSucc (n := n)
        j).val := fun j => by
    cases j with
    | inl k => exact fun w s => w ⟨s.val, dropPath_interval x k s.property⟩
    | inr i => exact id
  have mr (j) : @Measurable (OutputSpace (dropPath x) j)
      (OutputSpace (n := ⟨n.val + 1, by omega⟩) x (upperSucc (n := n) j).val)
      (outputSpaceMeasurable (dropPath x) j)
      (outputSpaceMeasurable (n := ⟨n.val + 1, by omega⟩) x (upperSucc (n := n) j).val) (r j) := by
    cases j with
    | inl k =>
      change Measurable (fun w : horizontalInterval (dropPath x) k → ℝ =>
        fun s : horizontalInterval (n := ⟨n.val + 1, by omega⟩) x k.succ =>
          w ⟨s.val, dropPath_interval x k s.property⟩)
      exact Measurable.of_eval fun s => measurable_pi_apply
        (⟨s.val, dropPath_interval x k s.property⟩ : horizontalInterval (dropPath x) k)
    | inr i => exact measurable_id
  have he (j) (M : Model β (n.val + 1)) :
      r j (pathOutput (dropPath x) j (dropModel M)) =
        pathOutput (n := ⟨n.val + 1, by omega⟩) x (upperSucc (n := n) j).val M := by
    cases j with
    | inl k => funext s; exact dropPath_horizontal M x k s
    | inr i => exact dropModel_G M (x.val i.succ) i
  have hc := hp.comp (mγ := fun j => outputSpaceMeasurable (n := ⟨n.val + 1, by omega⟩)
    x (upperSucc (n := n) j).val) r mr
  have hh : iIndepFun (m := fun j => outputSpaceMeasurable (n := ⟨n.val + 1, by omega⟩)
      x (upperSucc (n := n) j).val) (fun j => fun M : Model β (n.val + 1) =>
      pathOutput (n := ⟨n.val + 1, by omega⟩) x (upperSucc (n := n) j).val M) P :=
    hc.congr (fun j => Filter.Eventually.of_forall (he j))
  exact iIndepFun.of_precomp (upperSucc_surjective (n := n)) hh

/-- In the one-level base case the upper family has one coordinate;
Z, `cor:Burke`. -/
theorem base_upper_independent {β : PositiveReal}
    (P : Measure (Model β 1)) [IsProbabilityMeasure P]
    (x : DownRightPath ⟨1, by omega⟩) :
    iIndepFun (m := fun j : UpperIndex ⟨1, by omega⟩ =>
      outputSpaceMeasurable (n := ⟨1, by omega⟩) x j.val)
      (fun j : UpperIndex ⟨1, by omega⟩ =>
      fun M => pathOutput (n := ⟨1, by omega⟩) x j.val M) P := by
  have hv (j : UpperIndex ⟨1, by omega⟩) : j.val = .inl (Fin.last 1) := by
    rcases j with ⟨j, hj⟩
    cases j with
    | inl k =>
      apply congrArg Sum.inl
      apply Fin.ext
      have hp := positive_inl (n := ⟨1, by omega⟩) hj.1
      have hb := k.isLt
      change k.val = 1
      change k.val < 2 at hb
      omega
    | inr i =>
      change Fin 1 at i
      have hz : i = 0 := Fin.ext (by have := i.isLt; change i.val = 0; omega)
      exact (hj.2 (congrArg Sum.inr hz)).elim
  have : Subsingleton (UpperIndex ⟨1, by omega⟩) :=
    ⟨fun i j => Subtype.ext ((hv i).trans (hv j).symm)⟩
  exact iIndepFun.of_subsingleton

variable (h_corner_product_law : ∀ {β : PositiveReal} {n : ℕ+}
    (P : Measure (Model β n.val)) [IsProbabilityMeasure P]
    (_hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (_hind : iIndepFun (fun i M => M.val i) P)
    (x : DownRightPath n) {p q m : ℕ}
    (k : Fin p → Fin (n.val + 1)) (_hk : ∀ r, 0 < (k r).val)
    (s t : (r : Fin p) → horizontalInterval x (k r))
    (_hst : ∀ r, (s r).val < (t r).val)
    (ℓ : Fin q → Fin n.val) (_hℓ : Function.Injective ℓ)
    (_hℓ0 : ∀ r, 0 < (ℓ r).val)
    (a : Fin (m + 1) → ℝ) (_ha : StrictMono a)
    (_ha0 : a 0 = x.val 0),
    HasLaw
      (fun M => (U M x k s t ℓ, (X M a, G M (x.val 0) 0)))
      ((P.map (fun M => U M x k s t ℓ)).prod
        ((Measure.pi (fun j : Fin m =>
          gaussianReal 0
            ⟨a j.succ - a j.castSucc,
              (sub_pos.mpr (_ha j.castSucc_lt_succ)).le⟩)).prod
          (gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹))) P)

include h_corner_product_law

/-- A corner mesh and its ratio are independent of every finite upper
cylinder; Z, `eq:one-corner-product-law`. -/
theorem finite_upper_indep_mesh_of_deps {β : PositiveReal} {n : ℕ+}
    (P : Measure (Model β n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i M => M.val i) P) (x : DownRightPath n)
    (I : Finset (UpperObservation x)) {m : ℕ}
    (a : Fin (m + 1) → ℝ) (ha : StrictMono a) (ha0 : a 0 = x.val 0) :
    IndepFun (fun M (i : I) => upperObservation M x i.val)
      (fun M => (X M a, G M (x.val 0) 0)) P := by
  obtain ⟨p, q, k, hk, s, t, hst, ℓ, hinj, hpos, R, mR, hR⟩ := encode_upper (β := β) x I
  have hl := h_corner_product_law P hB hind x k hk s t hst ℓ hinj hpos a ha ha0
  have ml := hl.aemeasurable
  have mu := measurable_fst.comp_aemeasurable ml
  have mv := measurable_snd.comp_aemeasurable ml
  have hlower := lowest_mesh_law_of_deps h_corner_product_law P hB hind x a ha ha0
  have hi : IndepFun (fun M => U M x k s t ℓ)
      (fun M => (X M a, G M (x.val 0) 0)) P := by
    apply (indepFun_iff_map_prod_eq_prod_map_map mu mv).mpr
    change P.map (fun M => (U M x k s t ℓ, (X M a, G M (x.val 0) 0))) =
      (P.map (fun M => U M x k s t ℓ)).prod (P.map (fun M => (X M a, G M (x.val 0) 0)))
    rw [hlower.map_eq]
    exact hl.map_eq
  have hr := hi.comp mR measurable_id
  change IndepFun (fun M => R (U M x k s t ℓ)) (fun M => (X M a, G M (x.val 0) 0)) P at hr
  have he : (fun M => R (U M x k s t ℓ)) = (fun M i => upperObservation M x i.val) := funext hR
  rw [he] at hr
  exact hr

/-- The lowest horizontal process is independent of its ratio;
Z, `cor:Burke`, finite meshes followed by cylinder extension. -/
theorem lowest_process_indep_ratio_of_deps {β : PositiveReal} {n : ℕ+}
    (P : Measure (Model β n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i M => M.val i) P) (x : DownRightPath n) :
    IndepFun (fun M => horizontal M x 0) (fun M => G M (x.val 0) 0) P := by
  apply IndepFun.process_indepFun (fun s => measurable_horizontal x 0 s) (measurable_ratio _ _)
  intro I
  obtain ⟨m, a, ha, ha0, R, mR, hR⟩ := reconstruct_lowest_mesh (β := β) x (fun i : I => i.val)
  have hi := (lowest_mesh_properties_of_deps h_corner_product_law P hB hind x a ha ha0).2.2
  simpa only [Function.comp_def, hR, id_eq] using hi.comp mR measurable_id

/-- Every upper cylinder is independent of every lowest path/ratio cylinder;
Z, `cor:Burke`, using the arbitrary upper vector in the corner law. -/
theorem observation_processes_indep_of_deps {β : PositiveReal} {n : ℕ+}
    (P : Measure (Model β n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i M => M.val i) P) (x : DownRightPath n) :
    IndepFun (fun M => upperObservation M x)
      (fun M (j : horizontalInterval x 0 ⊕ Unit) =>
        Sum.elim (horizontal M x 0) (fun _ => G M (x.val 0) 0) j) P := by
  apply IndepFun.process_indepFun_process (measurable_upperObservation x)
    (fun j => by cases j with
      | inl s => exact measurable_horizontal x 0 s
      | inr u => exact measurable_ratio _ _)
  intro I J
  classical
  obtain ⟨m, a, ha, ha0, R, mR, hR⟩ :=
    reconstruct_lowest_mesh (β := β) x (fun s : J.toLeft => s.val)
  let T : ((Fin m → ℝ) × ℝ) → (J → ℝ) := fun z j => match j with
    | ⟨.inl s, hs⟩ => R z.1 ⟨s, Finset.mem_toLeft.mpr hs⟩
    | ⟨.inr _, _⟩ => z.2
  have mT : Measurable T := by
    apply Measurable.of_eval
    rintro ⟨j, hj⟩
    cases j with
    | inl s => exact (measurable_pi_apply _).comp (mR.comp measurable_fst)
    | inr u => exact measurable_snd
  have he (M : Model β n.val) : T (X M a, G M (x.val 0) 0) =
      fun j : J => Sum.elim (horizontal M x 0) (fun _ => G M (x.val 0) 0) j.val := by
    funext ⟨j, hj⟩
    cases j with
    | inl s => exact congrFun (hR M) ⟨s, Finset.mem_toLeft.mpr hj⟩
    | inr u => rfl
  have hi := finite_upper_indep_mesh_of_deps h_corner_product_law P hB hind x I a ha ha0
  simpa only [Function.comp_def, he, id_eq] using hi.comp measurable_id mT

/-- The entire upper family is independent of the lowest horizontal path
and ratio; Z, `cor:Burke`, extension from finite cylinders. -/
theorem upper_process_indep_lowest_of_deps {β : PositiveReal} {n : ℕ+}
    (P : Measure (Model β n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i M => M.val i) P) (x : DownRightPath n) :
    IndepFun (fun M (j : UpperIndex n) => pathOutput x j.val M)
      (fun M => (horizontal M x 0, G M (x.val 0) 0)) P := by
  have hi := observation_processes_indep_of_deps h_corner_product_law P hB hind x
  have hm : Measurable (fun w : (horizontalInterval x 0 ⊕ Unit) → ℝ =>
      ((fun s => w (.inl s)), w (.inr ()))) := by
    apply Measurable.prodMk
    · exact Measurable.of_eval fun s => measurable_pi_apply (Sum.inl s : horizontalInterval x 0 ⊕
      Unit)
    · exact measurable_pi_apply (Sum.inr () : horizontalInterval x 0 ⊕ Unit)
  have hh := hi.comp (measurable_recoverUpper x) hm
  change IndepFun (fun M => recoverUpper x (upperObservation M x))
    (fun M => (horizontal M x 0, G M (x.val 0) 0)) P at hh
  rw [show (fun M : Model β n.val => recoverUpper x (upperObservation M x)) =
    (fun M (j : UpperIndex n) => pathOutput x j.val M) from
      funext (fun M => recoverUpper_observation M x)] at hh
  exact hh

/-- Append the two independent lowest outputs to the upper independent
family; Z, `cor:Burke`, one step of the corner induction. -/
theorem peel_independent_of_deps {β : PositiveReal} {n : ℕ+}
    (P : Measure (Model β n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i M => M.val i) P) (x : DownRightPath n)
    (hupper : iIndepFun (fun j : UpperIndex n => fun M => pathOutput x j.val M) P) :
    iIndepFun (pathOutput x) P := by
  classical
  let f := fun j : UpperIndex n ⊕ (Unit ⊕ Unit) => pathOutput (β := β) x (peelIndex n j)
  have mf (j) : Measurable (f j) := measurable_pathOutput x _
  have hp := lowest_process_indep_ratio_of_deps h_corner_product_law P hB hind x
  have hl : iIndepFun (fun j : Unit ⊕ Unit => f (.inr j)) P := by
    apply independent_sum P _ (fun j => mf (.inr j))
      iIndepFun.of_subsingleton iIndepFun.of_subsingleton
    exact hp.comp (Measurable.of_eval fun _ : Unit => measurable_id)
      (Measurable.of_eval fun _ : Unit => measurable_id)
  let T : ((horizontalInterval x 0 → ℝ) × ℝ) →
      ((j : Unit ⊕ Unit) → OutputSpace x (peelIndex n (.inr j))) := fun z j => by
    cases j with
    | inl u => exact z.1
    | inr u => exact z.2
  have mT : Measurable T := by
    apply Measurable.of_eval
    intro j
    cases j with
    | inl u => exact measurable_fst
    | inr u => exact measurable_snd
  have hb := (upper_process_indep_lowest_of_deps h_corner_product_law P hB hind x).comp
    measurable_id mT
  have hb' : IndepFun (fun M i => f (.inl i) M) (fun M j => f (.inr j) M) P := by
    apply hb.congr
    · exact Filter.Eventually.of_forall fun M => rfl
    · apply Filter.Eventually.of_forall
      intro M
      funext j
      cases j <;> rfl
  have hh : iIndepFun f P := independent_sum P f mf hupper hl hb'
  exact iIndepFun.of_precomp (peelIndex_surjective n) hh

private theorem burke_nat (m : ℕ) :
    ∀ (β : PositiveReal) (P : Measure (Model β (m + 1))) [IsProbabilityMeasure P]
      (_hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
      (_hind : iIndepFun (fun i M => M.val i) P)
      (x : DownRightPath ⟨m + 1, Nat.succ_pos m⟩),
      iIndepFun (m := fun j => outputSpaceMeasurable (n := ⟨m + 1, Nat.succ_pos m⟩) x j)
        (pathOutput (β := β) (n := ⟨m + 1, Nat.succ_pos m⟩) x) P ∧
        (∀ k, is_standard_brownian_on (horizontalInterval (n := ⟨m + 1, Nat.succ_pos m⟩) x k)
          (fun s M => horizontal (β := β) (n := ⟨m + 1, Nat.succ_pos m⟩) M x k s) P) ∧
        (∀ i, HasLaw (fun M => G M (x.val i) i) (gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹) P) ∧
        (∀ᵐ M ∂P, ∀ k, Continuous (horizontal (β := β) (n := ⟨m + 1, Nat.succ_pos m⟩) M x k)) := by
  induction m with
  | zero =>
    intro β P inst hB hind x
    have : IsProbabilityMeasure P := inst
    -- At one level the upper family is the single reversed Brownian input.
    refine ⟨@peel_independent_of_deps h_corner_product_law β ⟨1, by omega⟩ P inst hB hind x
      (base_upper_independent P x), ?_, ?_, @horizontal_continuous_ae β ⟨1, by omega⟩ P inst hB x⟩
    · intro k
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
      · exact (@lowest_horizontal_brownian_of_deps h_corner_product_law β
          ⟨1, by omega⟩ P inst hB hind x)
      · have hk : k.succ = Fin.last 1 := Fin.ext (by
          have hb := k.isLt
          change k.val < 1 at hb
          change k.val + 1 = 1
          omega)
        rw [hk]
        exact @terminal_horizontal_brownian β ⟨1, by omega⟩ P inst hB x
    · intro i
      change Fin 1 at i
      have hi : i = 0 := Fin.ext (by have := i.isLt; change i.val = 0; omega)
      subst i
      exact @lowest_ratio_law_of_deps h_corner_product_law β ⟨1, by omega⟩ P inst hB hind x
  | succ m ih =>
    intro β P inst hB hind x
    have : IsProbabilityMeasure P := inst
    let n : ℕ+ := ⟨m + 1, by omega⟩
    let ns : ℕ+ := ⟨m + 2, by omega⟩
    have md : Measurable (dropModel (β := β) (n := m + 1)) := measurable_dropModel
    have qP : IsProbabilityMeasure (P.map dropModel) :=
      (Measure.isProbabilityMeasure_map_iff md.aemeasurable).mpr inferInstance
    -- Remove B₀, relabel the upper cuts, and apply the induction hypothesis.
    obtain ⟨hBu, hindu⟩ := dropModel_inputs P hB hind
    have H := @ih β (P.map dropModel) qP hBu hindu (dropPath (n := n) x)
    have hu := @drop_upper_independent β n P inst x H.1
    refine ⟨@peel_independent_of_deps h_corner_product_law β ns P inst hB hind x hu,
      ?_, ?_, @horizontal_continuous_ae β ns P inst hB x⟩
    · intro k
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
      · exact @lowest_horizontal_brownian_of_deps h_corner_product_law β ns P inst hB hind x
      · -- The upper bottom path is restricted to the current middle interval.
        have hr := brownian_restrict (P.map dropModel)
          (fun s M => horizontal (n := n) M (dropPath (n := n) x) k s) (H.2.1 k)
          (dropPath_interval (n := n) x k) (zero_mem_interval (n := ns) x k.succ)
        have hp := brownian_pullback P dropModel md _ hr
        have he : (fun s (M : Model β ns.val) => horizontal (n := ns) M x k.succ s) =
            (fun s (M : Model β ns.val) => horizontal (n := n) (dropModel M) (dropPath (n := n) x) k
              ⟨s.val, dropPath_interval (n := n) x k s.property⟩) :=
          funext (fun s => funext (fun M => (dropPath_horizontal (n := n) M x k s).symm))
        rw [he]
        exact hp
    · intro i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
      · exact @lowest_ratio_law_of_deps h_corner_product_law β ns P inst hB hind x
      · have hl := (H.2.2.1 i).fun_comp (hasLaw_map md.aemeasurable)
        exact hl.congr (Filter.Eventually.of_forall
          (fun M => (dropModel_G M (x.val i.succ) i).symm))

end PathLaws.StationaryOCY.BF.Burke

namespace PathLaws.StationaryOCY.BF

/-- The full Burke property follows from the approved corner product law;
Z, `cor:Burke`. -/
theorem burke_full_of_deps (h_corner_product_law : ∀ {β : PositiveReal} {n : ℕ+}
    (P : Measure (Model β n.val)) [IsProbabilityMeasure P]
    (_hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (_hind : iIndepFun (fun i M => M.val i) P)
    (x : DownRightPath n) {p q m : ℕ}
    (k : Fin p → Fin (n.val + 1)) (_hk : ∀ r, 0 < (k r).val)
    (s t : (r : Fin p) → horizontalInterval x (k r))
    (_hst : ∀ r, (s r).val < (t r).val)
    (ℓ : Fin q → Fin n.val) (_hℓ : Function.Injective ℓ)
    (_hℓ0 : ∀ r, 0 < (ℓ r).val)
    (a : Fin (m + 1) → ℝ) (_ha : StrictMono a)
    (_ha0 : a 0 = x.val 0),
    HasLaw
      (fun M => (U M x k s t ℓ, (X M a, G M (x.val 0) 0)))
      ((P.map (fun M => U M x k s t ℓ)).prod
        ((Measure.pi (fun j : Fin m =>
          gaussianReal 0
            ⟨a j.succ - a j.castSucc,
              (sub_pos.mpr (_ha j.castSucc_lt_succ)).le⟩)).prod
          (gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹))) P)
    (n : ℕ+) (β : PositiveReal)
    (P : Measure (Model β n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i => fun M : Model β n.val => M.val i) P)
    (x : DownRightPath n) :
    iIndepFun (pathOutput x) P ∧
      (∀ k, is_standard_brownian_on (horizontalInterval x k) (fun s M => horizontal M x k s) P) ∧
      (∀ i, HasLaw (fun M => G M (x.val i) i) (gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹) P) ∧
      (∀ᵐ M ∂P, ∀ k, Continuous (horizontal M x k)) := by
  have hP : IsProbabilityMeasure P := inferInstance
  rcases n with ⟨n, hn⟩
  cases n with
  | zero => omega
  | succ m =>
    have : IsProbabilityMeasure P := hP
    exact @Burke.burke_nat h_corner_product_law m β P hP hB hind x

end PathLaws.StationaryOCY.BF
