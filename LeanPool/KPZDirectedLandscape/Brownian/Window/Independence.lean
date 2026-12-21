/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Brownian.Window.Coordinates
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.MeasureTheory.Constructions.Cylinders

/-! Independent increment cells determine the joint law of finite window
evaluations. The measurable cylinder π-systems then give path independence. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZDirectedLandscape.Brownian

/-- A product of block laws flattens to the product of its cell laws. -/
private theorem map_uncurry_cells {ι : Type*} [Fintype ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] (ν : (Σ i, κ i) → Measure ℝ)
    [∀ j, IsProbabilityMeasure (ν j)] :
    (Measure.pi (fun i => Measure.pi (fun j => ν ⟨i, j⟩))).map
      (fun f (j : Σ i, κ i) => f j.1 j.2) = Measure.pi ν := by
  let flatten := (MeasurableEquiv.piCurry (fun (i : ι) (_ : κ i) => ℝ)).symm
  apply Eq.symm
  refine Measure.pi_eq fun A hA => ?_
  have hrect : flatten ⁻¹' (univ.pi A) = univ.pi (fun i => univ.pi (fun j => A ⟨i, j⟩)) := by
    ext x
    simp only [mem_preimage, mem_univ_pi, Sigma.forall]
    rfl
  change (Measure.pi (fun i => Measure.pi (fun j => ν ⟨i, j⟩))).map flatten (univ.pi A) = _
  rw [Measure.map_apply flatten.measurable (.univ_pi hA), hrect, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_sigma (fun j : Σ i, κ i => ν j (A j))).symm

private theorem indep_cell_blocks {ι Ω : Type*} [Finite ι] {κ : ι → Type*}
    [∀ i, Finite (κ i)] [MeasurableSpace Ω] {μ : Measure Ω}
    {X : (Σ i, κ i) → Ω → ℝ} (hX : ∀ j, Measurable (X j))
    (hind : iIndepFun X μ) :
    iIndepFun (fun i f j => X ⟨i, j⟩ f) μ := by
  let : Fintype ι := Fintype.ofFinite ι
  let : ∀ i, Fintype (κ i) := fun i => Fintype.ofFinite (κ i)
  have := hind.isProbabilityMeasure
  let ν j := μ.map (X j)
  let block (i : ι) := Measure.pi (fun j : κ i => ν ⟨i, j⟩)
  let e := MeasurableEquiv.piCurry (fun (i : ι) (_ : κ i) => ℝ)
  let Y (f : Ω) (i : ι) (j : κ i) := X ⟨i, j⟩ f
  have hY : Measurable Y := .of_eval fun i => .of_eval fun j => hX ⟨i, j⟩
  have (j : Σ i, κ i) : IsProbabilityMeasure (ν j) :=
    (Measure.isProbabilityMeasure_map_iff (hX j).aemeasurable).2 inferInstance
  have hflat := hind.map_fun_eq_pi_map (fun j => (hX j).aemeasurable)
  have hmap : (Measure.pi block).map e.symm = Measure.pi ν := map_uncurry_cells ν
  have hcurry : μ.map Y = Measure.pi block := by
    calc
      μ.map Y = (μ.map (fun f j => X j f)).map e :=
        (Measure.map_map e.measurable (.of_eval hX)).symm
      _ = ((Measure.pi block).map e.symm).map e := by
        rw [hflat, hmap]
      _ = Measure.pi block := by
        rw [Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm, Measure.map_id]
  have hmarg (i : ι) : μ.map (fun f => Y f i) = block i := by
    change μ.map ((fun z => z i) ∘ Y) = block i
    rw [← Measure.map_map (measurable_pi_apply i) hY, hcurry]
    exact (measurePreserving_eval block i).map_eq
  apply (iIndepFun_iff_map_fun_eq_pi_map (fun i =>
    ((measurable_pi_apply i).comp hY).aemeasurable)).2
  change μ.map Y = Measure.pi (fun i => μ.map (fun f => Y f i))
  simp_rw [hmarg, hcurry]

private theorem sum_prefix_differences {n : ℕ} (u : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    (∑ l : Fin n, if l.val < j.val then u l.succ - u l.castSucc else 0) = u j - u 0 := by
  induction j using Fin.induction with
  | zero => simp
  | succ i ih =>
    let g (l : Fin n) := u l.succ - u l.castSucc
    have hstep : (∑ l : Fin n, if l.val < i.succ.val then g l else 0) -
        (∑ l : Fin n, if l.val < i.castSucc.val then g l else 0) = g i := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · simp
      · intro l _ hl
        have hne : l.val ≠ i.val := fun h => hl (Fin.ext h)
        have he : l.val < i.val + 1 ↔ l.val < i.val := by omega
        simp only [Fin.val_succ, Fin.val_castSucc, he, sub_self]
      · simp
    rw [ih] at hstep
    dsimp only [g] at hstep
    linarith only [hstep]

/-- Collect the queried offsets and zero in each window and sort them. The
resulting cells lie within their own window interiors, including when two
windows touch. A singleton list has no cells. -/
private theorem indep_window_coordinates {d : ℝ≥0} {m : ℝ} {W : PathLaw}
    (hW : is_two_sided_brownian d m W) {k : ℕ} (s : Fin k → ℝ) (T : Fin k → ℝ≥0)
    (hdisj : Pairwise fun i j => Disjoint (Ioo (s i) (s i + T i)) (Ioo (s j) (s j + T j)))
    (Q : (i : Fin k) → Finset (Icc (0 : ℝ) (T i : ℝ))) :
    iIndepFun (fun i (f : C(ℝ, ℝ)) (q : Q i) => window (s i) (T i) f q)
      (W : Measure C(ℝ, ℝ)) := by
  classical
  let J (i : Fin k) := insert 0 ((Q i).image Subtype.val)
  have hzero (i : Fin k) : 0 ∈ J i := Finset.mem_insert_self _ _
  have hbounds (i : Fin k) (x : J i) : (x : ℝ) ∈ Icc 0 (T i : ℝ) := by
    rcases Finset.mem_insert.mp x.property with h | h
    · rw [h]
      exact ⟨le_rfl, (T i).coe_nonneg⟩
    · obtain ⟨q, _, hq⟩ := Finset.mem_image.mp h
      rw [← hq]
      exact q.property
  let n (i : Fin k) := (J i).card - 1
  have hn (i : Fin k) : (J i).card = n i + 1 := by
    have hp := Finset.card_pos.mpr (show (J i).Nonempty from ⟨0, hzero i⟩)
    dsimp only [n]
    omega
  let e (i : Fin k) := (J i).orderIsoOfFin (hn i)
  let p (i : Fin k) (j : Fin (n i + 1)) : ℝ := s i + (e i j : ℝ)
  have hp (i : Fin k) : StrictMono (p i) := fun _ _ h =>
    add_lt_add_right (show (e i _ : ℝ) < (e i _ : ℝ) from (e i).strictMono h) (s i)
  have hstart (i : Fin k) : p i 0 = s i := by
    have he := (e i).monotone (Fin.zero_le ((e i).symm ⟨0, hzero i⟩))
    rw [OrderIso.apply_symm_apply] at he
    have h : (e i 0 : ℝ) ≤ 0 := he
    rw [show p i 0 = s i + (e i 0 : ℝ) from rfl, le_antisymm h (hbounds i (e i 0)).1, add_zero]
  let lo (j : Σ i, Fin (n i)) := p j.1 j.2.castSucc
  let hi (j : Σ i, Fin (n i)) := p j.1 j.2.succ
  have hsub (j : Σ i, Fin (n i)) : Ioo (lo j) (hi j) ⊆ Ioo (s j.1) (s j.1 + T j.1) :=
    Ioo_subset_Ioo (le_add_of_nonneg_right (hbounds _ _).1) (add_le_add_right (hbounds j.1 (e j.1
      j.2.succ)).2 (s j.1))
  have hcells : Pairwise fun j l => Disjoint (Ioo (lo j) (hi j)) (Ioo (lo l) (hi l)) := by
    rintro ⟨i, j⟩ ⟨l, r⟩ hne
    by_cases h : i = l
    · subst l
      have hjr : j ≠ r := fun he => hne (by subst r; rfl)
      have separated {a b : Fin (n i)} (hab : a < b) :
          Disjoint (Ioo (p i a.castSucc) (p i a.succ)) (Ioo (p i b.castSucc) (p i b.succ)) := by
        have hgap : p i a.succ ≤ p i b.castSucc := (hp i).monotone (by
          change a.val + 1 ≤ b.val
          exact Nat.succ_le_of_lt hab)
        exact Set.disjoint_left.mpr fun _ hx hy => (hx.2.trans_le hgap).not_ge hy.1.le
      exact (lt_or_gt_of_ne hjr).elim separated (fun hlt => (separated hlt).symm)
    · exact (hdisj h).mono (hsub _) (hsub _)
  let X (j : Σ i, Fin (n i)) (f : C(ℝ, ℝ)) := f (hi j) - f (lo j)
  let η := (Fintype.equivFin (Σ i, Fin (n i))).symm
  have hind : iIndepFun X (W : Measure C(ℝ, ℝ)) := by
    apply iIndepFun.of_precomp (g := η) η.surjective
    exact hW.2.2 _ (lo ∘ η) (hi ∘ η)
      (fun j => hp _ (by change (η j).2.val < (η j).2.val + 1; omega))
      (fun _ _ h => hcells (fun he => h (η.injective he)))
  let site (i : Fin k) (q : Q i) :=
    (e i).symm ⟨(q.1 : ℝ), Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨q.1, q.property, rfl⟩)⟩
  let read (i : Fin k) (v : Fin (n i) → ℝ) (q : Q i) :=
    ∑ j : Fin (n i), if j.val < (site i q).val then v j else 0
  have hread (i : Fin k) : Measurable (read i) := by
    apply Measurable.of_eval
    intro q
    refine Finset.measurable_sum _ fun j _ => ?_
    split_ifs
    · exact measurable_pi_apply j
    · exact measurable_const
  have hblock := indep_cell_blocks (fun j =>
    (ContinuousMap.measurable_eval (hi j)).sub (ContinuousMap.measurable_eval (lo j))) hind
  refine (hblock.comp read hread).congr fun i => Filter.Eventually.of_forall fun f => ?_
  funext q
  change (∑ j : Fin (n i), if j.val < (site i q).val then
    f (p i j.succ) - f (p i j.castSucc) else 0) = f (s i + (q.1 : ℝ)) - f (s i)
  rw [sum_prefix_differences (fun j => f (p i j)), hstart]
  simp only [p, site, OrderIso.apply_symm_apply]

private theorem path_eval_comap (T : ℝ≥0) :
    MeasurableSpace.comap (fun (g : C(Icc (0 : ℝ) (T : ℝ), ℝ)) t => g t)
      MeasurableSpace.pi = (inferInstance : MeasurableSpace C(Icc (0 : ℝ) (T : ℝ), ℝ)) := by
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
  simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  rfl

theorem iIndepFun_windows {d : ℝ≥0} {m : ℝ} {W : PathLaw}
    (hW : is_two_sided_brownian d m W) (k : ℕ) (s : Fin k → ℝ) (T : Fin k → ℝ≥0)
    (hdisj : Pairwise fun i j => Disjoint (Ioo (s i) (s i + T i)) (Ioo (s j) (s j + T j))) :
    iIndepFun (fun i => window (s i) (T i)) (W : Measure C(ℝ, ℝ)) := by
  classical
  let eval (i : Fin k) (f : C(ℝ, ℝ)) (t : Icc (0 : ℝ) (T i : ℝ)) := window (s i) (T i) f t
  let π (i : Fin k) := (fun A => eval i ⁻¹' A) '' measurableCylinders (fun _ => ℝ)
  change iIndep (fun i => MeasurableSpace.comap (window (s i) (T i)) inferInstance) _
  refine iIndepSets.iIndep (fun i => (measurable_window (s i) (T i)).comap_le)
    π (fun i => isPiSystem_measurableCylinders.comap (eval i)) ?_ ?_
  · intro i
    rw [← MeasurableSpace.comap_generateFrom, generateFrom_measurableCylinders]
    rw [← path_eval_comap (T i), MeasurableSpace.comap_comp]
    rfl
  · rw [iIndepSets_iff]
    intro S A hA
    have hcyl (i : Fin k) : ∃ (Q : Finset (Icc (0 : ℝ) (T i : ℝ)))
        (B : Set (Q → ℝ)), MeasurableSet B ∧
        (i ∈ S → A i = (fun f (q : Q) => eval i f q) ⁻¹' B) := by
      by_cases hi : i ∈ S
      · obtain ⟨C, hC, hpre⟩ := hA i hi
        obtain ⟨Q, B, hB, rfl⟩ := (mem_measurableCylinders C).mp hC
        exact ⟨Q, B, hB, fun _ => hpre.symm⟩
      · exact ⟨∅, univ, MeasurableSet.univ, fun h => (hi h).elim⟩
    choose Q B hB hEq using hcyl
    have hInter : (⋂ i ∈ S, A i) = ⋂ i ∈ S, (fun f (q : Q i) => eval i f q) ⁻¹' B i := by
      ext f
      simp only [mem_iInter]
      exact ⟨fun h i hi => hEq i hi ▸ h i hi, fun h i hi => (hEq i hi).symm ▸ h i hi⟩
    rw [hInter, (indep_window_coordinates hW s T hdisj Q).measure_inter_preimage_eq_mul
      S (fun i _ => hB i)]
    exact Finset.prod_congr rfl fun i hi => congrArg (W : Measure C(ℝ, ℝ)) (hEq i hi).symm

theorem indepFun_eval_window {d : ℝ≥0} {m : ℝ} {W : PathLaw}
    (hW : is_two_sided_brownian d m W) {a : ℝ} (ha : 0 ≤ a) (T : ℝ≥0) :
    IndepFun (fun f : C(ℝ, ℝ) => f a) (window a T) (W : Measure C(ℝ, ℝ)) := by
  let A : ℝ≥0 := ⟨a, ha⟩
  let s : Fin 2 → ℝ := ![0, a]
  let L : Fin 2 → ℝ≥0 := ![A, T]
  have hdisj : Pairwise fun i j => Disjoint (Ioo (s i) (s i + L i)) (Ioo (s j) (s j + L j)) := by
    have h : Disjoint (Ioo (0 : ℝ) a) (Ioo a (a + T)) :=
      Set.disjoint_left.mpr fun _ hx hy => hx.2.not_ge hy.1.le
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change Disjoint (Ioo 0 (0 + a)) (Ioo a (a + T))
      rw [zero_add]
      exact h
    · change Disjoint (Ioo a (a + T)) (Ioo 0 (0 + a))
      rw [zero_add]
      exact h.symm
    · exact (hij rfl).elim
  have hind := (iIndepFun_windows hW 2 s L hdisj).indepFun (i := 0) (j := 1) (by decide)
  change IndepFun (window 0 A) (window a T) (W : Measure C(ℝ, ℝ)) at hind
  let endpoint : Icc (0 : ℝ) (A : ℝ) := ⟨a, ha, le_rfl⟩
  refine (hind.comp (ContinuousMap.measurable_eval endpoint) measurable_id).congr ?_
    Filter.EventuallyEq.rfl
  filter_upwards [hW.1] with f hf
  change f (0 + a) - f 0 = f a
  rw [zero_add, hf, sub_zero]

end KPZDirectedLandscape.Brownian
