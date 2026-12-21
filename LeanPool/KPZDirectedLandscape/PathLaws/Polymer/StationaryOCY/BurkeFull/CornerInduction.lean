/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.StationaryOCY.BurkeFull.Notation
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.BigOperators.Fin

/-! # Corner induction -/

@[expose] public section

/-!
# Removing the lowest corner

The deterministic relabeling used in Z, `cor:Burke`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology ENNReal

namespace PathLaws.StationaryOCY.BF.Burke

private theorem jump_cast {d e : ℕ} (h : d = e) (γ : JumpTimes d)
    (j : Fin (e + 1)) :
    jump (fun i => γ (Fin.cast h.symm i)) j =
      jump γ (Fin.cast (congrArg (fun m => m + 1) h.symm) j) := by
  subst e
  rfl

private theorem shifted_H {n : ℕ} (B : Environment (n + 1)) (u : ℝ)
    (k : Fin (n + 1)) (γ : JumpTimes (n + 1 - k.succ.val)) :
    H B u k.succ γ = H (fun i : Fin (n + 1) => B i.succ) u k
      (fun j => γ (Fin.cast (by simp only [Fin.val_succ, Nat.add_sub_add_right]) j)) := by
  let hd : n + 1 - k.succ.val = n - k.val := by
    simp only [Fin.val_succ, Nat.add_sub_add_right]
  unfold H
  simp only [jump_cast hd]
  congr 1
  · congr 2
    apply congrArg (jump γ)
    apply Fin.ext
    exact hd
  · apply Fintype.sum_equiv (finCongr hd)
    intro j
    congr 2
    · congr 1
      apply Fin.ext
      simp only [Fin.val_succ, finCongr_apply, Fin.val_cast]
      omega
    · congr 1
      apply Fin.ext
      simp only [Fin.val_succ, finCongr_apply, Fin.val_cast]
      omega

private theorem reference_transport {β : PositiveReal} {d e : ℕ} (h : d = e)
    (f : JumpTimes d → ℝ) (g : JumpTimes e → ℝ)
    (hf : Integrable f (reference β d))
    (he : ∀ γ, f γ = g (fun j => γ (Fin.cast h.symm j))) :
    Integrable g (reference β e) ∧
      (∫ γ, f γ ∂reference β d) = ∫ γ, g γ ∂reference β e := by
  subst e
  have hfg : f = g := funext he
  exact ⟨hfg ▸ hf, congrArg (fun v => ∫ γ, v γ ∂reference β d) hfg⟩

/-- The upper environment retains all positive partition integrals;
Z, `cor:Burke`, removal of the lowest input. -/
theorem drop_domain {β : PositiveReal} {n : ℕ} (M : Model β (n + 1)) :
    integral_domain β (fun i : Fin (n + 1) => M.val i.succ) := by
  intro u k
  have hd : n + 1 - k.succ.val = n - k.val := by
    simp only [Fin.val_succ, Nat.add_sub_add_right]
  have ht := reference_transport hd (weight β M.val u k.succ)
    (weight β (fun i : Fin (n + 1) => M.val i.succ) u k)
    (M.property u k.succ).1 (fun γ => congrArg
      (fun v => Real.exp (β.val * v)) (shifted_H M.val u k γ))
  refine ⟨ht.1, ?_⟩
  have hp := (M.property u k.succ).2
  rw [ht.2, hd] at hp
  exact hp

/-- Removing the first input preserves the guarded integral domain;
Z, `cor:Burke`, induction on the terminal level. -/
def dropModel {β : PositiveReal} {n : ℕ} (M : Model β (n + 1)) : Model β n :=
  ⟨fun i => M.val i.succ, drop_domain M⟩

/-- The upper model is a measurable coordinate projection;
Z, `eq:upper-environment-measurability`. -/
theorem measurable_dropModel {β : PositiveReal} {n : ℕ} :
    Measurable (dropModel (β := β) (n := n)) := by
  unfold dropModel
  apply Measurable.subtype_mk
  exact Measurable.of_eval fun i : Fin (n + 1) =>
    (measurable_pi_apply i.succ).comp measurable_subtype_coe

/-- Relabeling leaves the upper partition functions unchanged;
Z, `cor:Burke`, upper-environment induction. -/
theorem dropModel_Z {β : PositiveReal} {n : ℕ} (M : Model β (n + 1))
    (u : ℝ) (k : Fin (n + 1)) : Z (dropModel M) u k = Z M u k.succ := by
  have hd : n + 1 - k.succ.val = n - k.val := by
    simp only [Fin.val_succ, Nat.add_sub_add_right]
  have ht := reference_transport hd (weight β M.val u k.succ)
    (weight β (fun i : Fin (n + 1) => M.val i.succ) u k)
    (M.property u k.succ).1 (fun γ => congrArg
      (fun v => Real.exp (β.val * v)) (shifted_H M.val u k γ))
  unfold Z
  rw [ht.2, hd]
  rfl

/-- Relabeling leaves upper free energies unchanged;
Z, `cor:Burke`. -/
theorem dropModel_F {β : PositiveReal} {n : ℕ} (M : Model β (n + 1))
    (u : ℝ) (k : Fin (n + 1)) : F (dropModel M) u k = F M u k.succ := by
  rw [F, F, dropModel_Z]

/-- Relabeling leaves upper ratios unchanged;
Z, `cor:Burke`. -/
theorem dropModel_G {β : PositiveReal} {n : ℕ} (M : Model β (n + 1))
    (u : ℝ) (i : Fin n) : G (dropModel M) u i = G M u i.succ := by
  simp only [G, dropModel_Z, Fin.succ_castSucc]

/-- The upper-model law still has independent standard Brownian inputs;
Z, `cor:Burke`, induction applied to the upper environment. -/
theorem dropModel_inputs {β : PositiveReal} {n : ℕ}
    (P : Measure (Model β (n + 1))) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i M => M.val i) P) :
    (∀ i, IsTwoSidedBrownianReal (fun M : Model β n => M.val i)
      (P.map dropModel)) ∧
    iIndepFun (fun i (M : Model β n) => M.val i) (P.map dropModel) := by
  have he (i : Fin (n + 1)) : Measurable (fun M : Model β n => M.val i) :=
    (measurable_pi_apply i).comp measurable_subtype_coe
  have he' (i : Fin (n + 2)) : Measurable (fun M : Model β (n + 1) => M.val i) :=
    (measurable_pi_apply i).comp measurable_subtype_coe
  constructor
  · intro i
    have hi : IdentDistrib (fun M : Model β (n + 1) => M.val i.succ)
        (fun M : Model β n => M.val i) P (P.map dropModel) :=
      ⟨(he' _).aemeasurable, (he _).aemeasurable, by
        rw [Measure.map_map (he i) measurable_dropModel]
        rfl⟩
    exact (isTwoSidedBrownianReal_iff_drift_one_zero_provider _ _).mpr
      (brownian_drift_of_identDistrib
        ((isTwoSidedBrownianReal_iff_drift_one_zero_provider _ _).mp (hB i.succ)) hi)
  · apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (he i).aemeasurable)).mpr
    rw [Measure.map_map (Measurable.of_eval he) measurable_dropModel]
    have hi := (hind.precomp (Fin.succ_injective (n + 1))).map_fun_eq_pi_map
      (fun i : Fin (n + 1) => (he' i.succ).aemeasurable)
    change P.map (fun M (i : Fin (n + 1)) => M.val i.succ) = _
    rw [hi]
    congr 1
    funext i
    rw [Measure.map_map (he i) measurable_dropModel]
    rfl

/-- Delete the lowest cut and relabel the remaining cuts;
Z, `cor:Burke`, upper-path induction. -/
def dropPath {n : ℕ+} (x : DownRightPath ⟨n.val + 1, by omega⟩) : DownRightPath n :=
  ⟨fun i => x.val i.succ, fun _ _ hij => x.property (Fin.succ_le_succ_iff.mpr hij)⟩

/-- The current upper interval embeds in the relabeled interval. At the
lowest upper level this restricts a half-line to the current middle
interval, which may have length zero; Z, `cor:Burke`. -/
theorem dropPath_interval {n : ℕ+} (x : DownRightPath ⟨n.val + 1, by omega⟩)
    (k : Fin (n.val + 1)) :
    horizontalInterval x k.succ ⊆ horizontalInterval (dropPath x) k := by
  intro s hs
  unfold horizontalInterval at hs ⊢
  split
  · rename_i hk
    split at hs
    · change (s : ℝ) ≤ x.val (⟨k.val - 1, by omega⟩ : Fin n.val).succ -
        x.val (⟨k.val, hk.2⟩ : Fin n.val).succ
      have hi : (⟨k.val - 1, by omega⟩ : Fin n.val).succ =
          (⟨k.succ.val - 1, by simp only [Fin.val_succ]; omega⟩ : Fin (n.val + 1)) := by
        apply Fin.ext
        simp only [Fin.val_succ]
        omega
      rw [hi]
      exact hs
    · rename_i hnot
      have hh : 0 < k.succ.val ∧ k.succ.val < n.val + 1 := by
        simp only [Fin.val_succ]
        omega
      exact (hnot hh).elim
  · exact mem_univ s

/-- Upper horizontal outputs agree after restricting the bottom interval
of the relabeled model; Z, `cor:Burke`, induction on the terminal level. -/
theorem dropPath_horizontal {β : PositiveReal} {n : ℕ+}
    (M : Model β (n.val + 1)) (x : DownRightPath ⟨n.val + 1, by omega⟩)
    (k : Fin (n.val + 1)) (s : horizontalInterval x k.succ) :
    horizontal (dropModel M) (dropPath x) k ⟨s.val, dropPath_interval x k s.property⟩ =
      horizontal M x k.succ s := by
  unfold horizontal horizontalAlong
  split
  · rename_i hk
    subst k
    simp only [dropPath, dropModel_F]
    split
    · rename_i hz
      have hh := congrArg Fin.val hz
      change 1 = 0 at hh
      omega
    · split
      · rename_i ht
        change 1 = n.val + 1 at ht
        have := n.pos
        omega
      · rfl
  · rename_i hk
    split
    · rename_i ht
      simp only [dropPath, dropModel_F]
      split
      · rename_i hz
        have hh := congrArg Fin.val hz
        change k.val + 1 = 0 at hh
        omega
      · split
        · have hi : (⟨n.val - 1, by have := n.pos; omega⟩ : Fin n.val).succ =
              (⟨n.val + 1 - 1, by omega⟩ : Fin (n.val + 1)) := by
            apply Fin.ext
            simp only [Fin.val_succ]
            have := n.pos
            omega
          rw [hi]
          simp only [PNat.mk_coe]
        · rename_i hnot
          have hh : k.succ.val = n.val + 1 := by
            simp only [Fin.val_succ]
            omega
          exact (hnot hh).elim
    · rename_i ht
      simp only [dropPath, dropModel_F]
      split
      · rename_i hz
        have hh := congrArg Fin.val hz
        change k.val + 1 = 0 at hh
        omega
      · split
        · rename_i hterm
          have hh : k.val = n.val := by
            change k.val + 1 = n.val + 1 at hterm
            omega
          exact (ht hh).elim
        · rfl

section CornerLaw

private theorem probability_mesh {m : ℕ} (a : Fin (m + 1) → ℝ) (ha : StrictMono a) :
    IsProbabilityMeasure (Measure.pi (fun j : Fin m => gaussianReal 0
      ⟨a j.succ - a j.castSucc, (sub_pos.mpr (ha j.castSucc_lt_succ)).le⟩)) :=
  @Measure.pi.instIsProbabilityMeasure (Fin m) (fun _ => ℝ) _ _ _
    (fun j => instIsProbabilityMeasureGaussianReal 0
      ⟨a j.succ - a j.castSucc, (sub_pos.mpr (ha j.castSucc_lt_succ)).le⟩)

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

/-- The lowest mesh and ratio have their full product law;
Z, `eq:one-corner-product-law`, with no upper observations. -/
theorem lowest_mesh_law_of_deps {β : PositiveReal} {n : ℕ+}
    (P : Measure (Model β n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i M => M.val i) P)
    (x : DownRightPath n) {m : ℕ}
    (a : Fin (m + 1) → ℝ) (ha : StrictMono a) (ha0 : a 0 = x.val 0) :
    HasLaw (fun M => (X M a, G M (x.val 0) 0))
      ((Measure.pi (fun j : Fin m => gaussianReal 0
        ⟨a j.succ - a j.castSucc, (sub_pos.mpr (ha j.castSucc_lt_succ)).le⟩)).prod
        (gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹)) P := by
  let k : Fin 0 → Fin (n.val + 1) := Fin.elim0
  let s : (r : Fin 0) → horizontalInterval x (k r) := fun r => Fin.elim0 r
  let ℓ : Fin 0 → Fin n.val := Fin.elim0
  have hu : Measurable (fun M : Model β n.val => U M x k s s ℓ) :=
    Measurable.of_eval fun r => Fin.elim0 r
  have : IsProbabilityMeasure (P.map (fun M => U M x k s s ℓ)) :=
    (Measure.isProbabilityMeasure_map_iff hu.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹) :=
    isProbabilityMeasure_gammaMeasure (inv_pos.mpr β.property) (inv_pos.mpr (sq_pos_of_pos
      β.property))
  have : IsProbabilityMeasure (Measure.pi (fun j : Fin m => gaussianReal 0
      ⟨a j.succ - a j.castSucc, (sub_pos.mpr (ha j.castSucc_lt_succ)).le⟩)) :=
    probability_mesh a ha
  have hl := h_corner_product_law P hB hind x k (fun r => Fin.elim0 r)
    s s (fun r => Fin.elim0 r) ℓ (fun r => Fin.elim0 r)
    (fun r => Fin.elim0 r) a ha ha0
  exact (measurePreserving_snd (ν :=
    (Measure.pi (fun j : Fin m => gaussianReal 0
      ⟨a j.succ - a j.castSucc, (sub_pos.mpr (ha j.castSucc_lt_succ)).le⟩)).prod
        (gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹))).hasLaw.fun_comp hl

/-- Mesh increments have their Gaussian laws and are independent of one
another and of the ratio; Z, `eq:one-corner-product-law`. -/
theorem lowest_mesh_properties_of_deps {β : PositiveReal} {n : ℕ+}
    (P : Measure (Model β n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i M => M.val i) P)
    (x : DownRightPath n) {m : ℕ}
    (a : Fin (m + 1) → ℝ) (ha : StrictMono a) (ha0 : a 0 = x.val 0) :
    iIndepFun (fun j M => X M a j) P ∧
      (∀ j, HasLaw (fun M => X M a j)
        (gaussianReal 0 ⟨a j.succ - a j.castSucc,
          (sub_pos.mpr (ha j.castSucc_lt_succ)).le⟩) P) ∧
      IndepFun (fun M => X M a) (fun M => G M (x.val 0) 0) P := by
  let μ (j : Fin m) := gaussianReal 0
    ⟨a j.succ - a j.castSucc, (sub_pos.mpr (ha j.castSucc_lt_succ)).le⟩
  have hμ (j : Fin m) : IsProbabilityMeasure (μ j) :=
    instIsProbabilityMeasureGaussianReal _ _
  have : IsProbabilityMeasure (Measure.pi μ) :=
    @Measure.pi.instIsProbabilityMeasure (Fin m) (fun _ => ℝ) _ _ μ hμ
  have : IsProbabilityMeasure (gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹) :=
    isProbabilityMeasure_gammaMeasure (inv_pos.mpr β.property) (inv_pos.mpr (sq_pos_of_pos
      β.property))
  have hl := lowest_mesh_law_of_deps h_corner_product_law P hB hind x a ha ha0
  have hx : HasLaw (fun M => X M a) (Measure.pi μ) P :=
    (measurePreserving_fst (μ := Measure.pi μ)
      (ν := gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹)).hasLaw.fun_comp hl
  have hg : HasLaw (fun M => G M (x.val 0) 0)
      (gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹) P :=
    (measurePreserving_snd (μ := Measure.pi μ)
      (ν := gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹)).hasLaw.fun_comp hl
  have he (j : Fin m) : HasLaw (fun M => X M a j) (μ j) P :=
    (measurePreserving_eval μ j).hasLaw.fun_comp hx
  refine ⟨?_, he, ?_⟩
  · apply (iIndepFun_iff_map_fun_eq_pi_map (fun j => (he j).aemeasurable)).mpr
    change P.map (fun M => X M a) = _
    rw [hx.map_eq]
    congr 1
    funext j
    exact (he j).map_eq.symm
  · apply (indepFun_iff_map_prod_eq_prod_map_map hx.aemeasurable hg.aemeasurable).mpr
    rw [hx.map_eq, hg.map_eq]
    exact hl.map_eq

/-- The ratio at the lowest corner has the stated Gamma law;
Z, `eq:gamma-law`, including the empty Gaussian mesh. -/
theorem lowest_ratio_law_of_deps {β : PositiveReal} {n : ℕ+}
    (P : Measure (Model β n.val)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
    (hind : iIndepFun (fun i M => M.val i) P) (x : DownRightPath n) :
    HasLaw (fun M => G M (x.val 0) 0)
      (gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹) P := by
  have : IsProbabilityMeasure (gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹) :=
    isProbabilityMeasure_gammaMeasure (inv_pos.mpr β.property) (inv_pos.mpr (sq_pos_of_pos
      β.property))
  let a : Fin (0 + 1) → ℝ := fun _ => x.val 0
  have ha : StrictMono a := by
    intro i j hij
    have := i.isLt
    have := j.isLt
    change i.val < j.val at hij
    omega
  have hl := lowest_mesh_law_of_deps h_corner_product_law P hB hind x a ha rfl
  have : IsProbabilityMeasure (Measure.pi (fun j : Fin 0 => gaussianReal 0
      ⟨a j.succ - a j.castSucc, (sub_pos.mpr (ha j.castSucc_lt_succ)).le⟩)) :=
    probability_mesh a ha
  exact (measurePreserving_snd (ν := gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹)).hasLaw.fun_comp hl

end CornerLaw

/-- Every finite set of lowest horizontal evaluations is a measurable
function of a strictly ordered corner mesh; Z, `cor:Burke`, finite-dimensional passage. -/
theorem reconstruct_lowest_mesh {β : PositiveReal} {n : ℕ+} {ι : Type*} [Finite ι]
    (x : DownRightPath n) (t : ι → horizontalInterval x 0) :
    ∃ (m : ℕ) (a : Fin (m + 1) → ℝ) (_ha : StrictMono a), a 0 = x.val 0 ∧
      ∃ R : (Fin m → ℝ) → (ι → ℝ), Measurable R ∧
        ∀ M : Model β n.val, R (X M a) = fun i => horizontal M x 0 (t i) := by
  classical
  let _ := Fintype.ofFinite ι
  let S : Finset ℝ := insert (x.val 0)
    (Finset.univ.image (fun i => x.val 0 + ((t i).val : ℝ)))
  have hmem : x.val 0 ∈ S := Finset.mem_insert_self _ _
  let m := S.card - 1
  have hm : S.card = m + 1 := by
    have := Finset.card_pos.mpr ⟨_, hmem⟩
    dsimp only [m]
    omega
  let e : Fin (m + 1) ≃o S := S.orderIsoOfFin hm
  let a : Fin (m + 1) → ℝ := fun j => (e j).val
  have ha : StrictMono a := fun _ _ h => e.strictMono h
  have ha0 : a 0 = x.val 0 := by
    apply le_antisymm
    · have hh := ha.monotone (Fin.zero_le (e.symm ⟨x.val 0, hmem⟩))
      change a 0 ≤ (e (e.symm ⟨x.val 0, hmem⟩)).val at hh
      simpa only [e.apply_symm_apply] using hh
    · have hh := (e 0).property
      rcases Finset.mem_insert.mp hh with heq | hh
      · exact heq.ge
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hh
        change x.val 0 ≤ a 0
        dsimp only [a]
        rw [← hi]
        exact le_add_of_nonneg_right (t i).val.coe_nonneg
  have ht (i : ι) : x.val 0 + ((t i).val : ℝ) ∈ S :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  let r (i : ι) : Fin (m + 1) := e.symm ⟨_, ht i⟩
  have har (i : ι) : a (r i) = x.val 0 + ((t i).val : ℝ) :=
    congrArg Subtype.val (e.apply_symm_apply ⟨_, ht i⟩)
  have hs (M : Model β n.val) (j : Fin (m + 1)) :
      Fin.partialSum (X M a) j = F M (a j) 0 - F M (a 0) 0 := by
    induction j using Fin.induction with
    | zero => simp only [Fin.partialSum_zero, sub_self]
    | succ j ih => rw [Fin.partialSum_succ, ih]; unfold X; ring
  have hmeas (j : Fin (m + 1)) : Measurable (fun z : Fin m → ℝ => Fin.partialSum z j) := by
    induction j using Fin.induction with
    | zero => simpa only [Fin.partialSum_zero] using (measurable_const : Measurable (fun _ : Fin m
      → ℝ => (0 : ℝ)))
    | succ j ih =>
      simp only [Fin.partialSum_succ]
      change Measurable ((fun z : Fin m → ℝ => Fin.partialSum z j.castSucc) + fun z => z j)
      exact ih.add (measurable_pi_apply j)
  refine ⟨m, a, ha, ha0, fun z i => Fin.partialSum z (r i),
    Measurable.of_eval (fun i => hmeas (r i)), ?_⟩
  intro M
  funext i
  change Fin.partialSum (X M a) (r i) = horizontal M x 0 (t i)
  rw [hs, har, ha0]
  rfl

/-- Independent finite families remain mutually independent when their
whole tuples are independent; the block assembly in Z, `cor:Burke`. -/
theorem independent_sum {Ω ι κ : Type*} [MeasurableSpace Ω] [Finite ι] [Finite κ]
    {E : ι ⊕ κ → Type*} [∀ j, MeasurableSpace (E j)]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (f : (j : ι ⊕ κ) → Ω → E j) (mf : ∀ j, Measurable (f j))
    (hf : iIndepFun (fun i => f (.inl i)) P)
    (hg : iIndepFun (fun j => f (.inr j)) P)
    (hfg : IndepFun (fun ω i => f (.inl i) ω) (fun ω j => f (.inr j) ω) P) :
    iIndepFun f P := by
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun j => (mf j).aemeasurable)).mpr
  apply (MeasurableEquiv.sumPiEquivProdPi E).map_measurableEquiv_injective
  rw [Measure.map_map (MeasurableEquiv.sumPiEquivProdPi E).measurable (Measurable.of_eval mf),
    (measurePreserving_sumPiEquivProdPi (fun j => P.map (f j))).map_eq]
  change P.map (fun ω => ((fun i => f (.inl i) ω), fun j => f (.inr j) ω)) = _
  rw [hfg.map_prod_eq_prod_map_map (Measurable.of_eval (fun i => mf (.inl i))).aemeasurable
    (Measurable.of_eval (fun j => mf (.inr j))).aemeasurable,
    hf.map_fun_eq_pi_map (fun i => (mf (.inl i)).aemeasurable),
    hg.map_fun_eq_pi_map (fun j => (mf (.inr j)).aemeasurable)]

/-- The indices left after peeling the lowest horizontal and ratio;
Z, `cor:Burke`. -/
abbrev UpperIndex (n : ℕ+) :=
  {j : Fin (n.val + 1) ⊕ Fin n.val // j ≠ .inl 0 ∧ j ≠ .inr 0}


/-- Successor indices enumerate the remaining family;
Z, `cor:Burke`, decrease the level indices by one. -/
def upperSucc {n : ℕ+} : (Fin (n.val + 1) ⊕ Fin n.val) → UpperIndex ⟨n.val + 1, by omega⟩
  | .inl k => ⟨.inl k.succ, ⟨fun h => Fin.succ_ne_zero k (Sum.inl.inj h), Sum.inl_ne_inr⟩⟩
  | .inr i => ⟨.inr i.succ, ⟨Sum.inr_ne_inl, fun h => Fin.succ_ne_zero i (Sum.inr.inj h)⟩⟩

/-- Every upper coordinate comes from the relabeled path;
Z, `cor:Burke`, the upper-environment induction. -/
theorem upperSucc_surjective {n : ℕ+} : Function.Surjective (upperSucc (n := n)) := by
  rintro ⟨j, hj⟩
  cases j with
  | inl k =>
    rcases Fin.eq_zero_or_eq_succ k with hk | ⟨k, rfl⟩
    · exact (hj.1 (congrArg Sum.inl hk)).elim
    · exact ⟨.inl k, Subtype.ext rfl⟩
  | inr i =>
    rcases Fin.eq_zero_or_eq_succ i with hi | ⟨i, rfl⟩
    · exact (hj.2 (congrArg Sum.inr hi)).elim
    · exact ⟨.inr i, Subtype.ext rfl⟩

/-- Pulling back a finite independent family along its probability-space
map preserves independence; Z, `cor:Burke`, relabeling the environment law. -/
theorem pullback_independent {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [Finite ι] {E : ι → Type*} [∀ i, MeasurableSpace (E i)]
    (P : Measure Ω) [IsProbabilityMeasure P] (d : Ω → Ω') (md : Measurable d)
    (f : (i : ι) → Ω' → E i) (mf : ∀ i, AEMeasurable (f i) (P.map d))
    (hi : iIndepFun f (P.map d)) : iIndepFun (fun i ω => f i (d ω)) P := by
  let _ := Fintype.ofFinite ι
  apply (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (mf i).comp_aemeasurable md.aemeasurable)).mpr
  change P.map ((fun y i => f i y) ∘ d) = Measure.pi (fun i => P.map (f i ∘ d))
  rw [← AEMeasurable.map_map_of_aemeasurable (AEMeasurable.of_eval mf) md.aemeasurable,
    hi.map_fun_eq_pi_map mf]
  congr 1
  funext i
  exact AEMeasurable.map_map_of_aemeasurable (mf i) md.aemeasurable

/-- The peeled indexing lists the upper outputs and the two lowest outputs;
Z, `cor:Burke`. -/
def peelIndex (n : ℕ+) : UpperIndex n ⊕ (Unit ⊕ Unit) → Fin (n.val + 1) ⊕ Fin n.val
  | .inl j => j.val
  | .inr (.inl _) => .inl 0
  | .inr (.inr _) => .inr 0

/-- Peeling retains every output coordinate; Z, `cor:Burke`. -/
theorem peelIndex_surjective (n : ℕ+) : Function.Surjective (peelIndex n) := by
  intro j
  by_cases h0 : j = .inl 0
  · exact ⟨.inr (.inl ()), h0.symm⟩
  · by_cases h1 : j = .inr 0
    · exact ⟨.inr (.inr ()), h1.symm⟩
    · exact ⟨.inl ⟨j, h0, h1⟩, rfl⟩

end PathLaws.StationaryOCY.BF.Burke
