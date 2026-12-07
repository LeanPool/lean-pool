/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3Concentration
public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3Good
public import LeanPool.FiniteStateNormality.Agafonov.WeightedProduct
public import LeanPool.FiniteStateNormality.Agafonov.NivenBoundary
public import LeanPool.FiniteStateNormality.Agafonov.Becher.Bch54AcceptedRecords
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Fintype.Pi

/-!
# Finite pattern concentration
Álvarez, Becher and Carton, JCSS 103 (2019), Lemma 16.
Fully contained occurrences are separated into residue classes.
Within each class the selected coordinates are injective, so the
product law factors into independent finite blocks. The boundary
loss is explicit, and no independence between residue classes is used.
-/

@[expose] public section

namespace Agafonov.Becher.A3
open scoped BigOperators ENNReal
open Filter Topology MeasureTheory
noncomputable section
/-! ## Uniformity of the total finite emission (Proposition 17) -/
/-- Use the same transition table with a different starting state. -/
def rebaseDriver {a : ℕ} {Q : Type} (M : CompleteDriver a a Q) (p : Q) :
    CompleteDriver a a Q := ⟨p,M.table⟩
private def offsetCursor {Q : Type} (c d : Cursors Q) : Cursors Q :=
  ⟨d.state,c.left+d.left,c.right+d.right⟩
private theorem next_offset {a : ℕ} {Q : Type} (M : CompleteDriver a a Q)
    (x y : ℕ → Fin a) (c d : Cursors Q) :
    M.next x y (offsetCursor c d) =
      offsetCursor c ((rebaseDriver M c.state).next
        (fun i => x (c.left+i)) (fun i => y (c.right+i)) d) := by
  cases h : M.table d.state with
  | inl f =>
      simp [CompleteDriver.next,offsetCursor,rebaseDriver,h,Nat.add_assoc]
  | inr f =>
      simp [CompleteDriver.next,offsetCursor,rebaseDriver,h,Nat.add_assoc]

private theorem run_rebase {a : ℕ} {Q : Type} (M : CompleteDriver a a Q)
    (x y : ℕ → Fin a) (T t : ℕ) :
    M.run x y (T+t) =
      offsetCursor (M.run x y T)
        ((rebaseDriver M (M.run x y T).state).run
          (fun i => x ((M.run x y T).left+i))
          (fun i => y ((M.run x y T).right+i)) t) := by
  let c := M.run x y T
  let B := rebaseDriver M c.state
  let X := fun i => x (c.left+i)
  let Y := fun i => y (c.right+i)
  change M.run x y (T+t) = offsetCursor c (B.run X Y t)
  induction t with
  | zero =>
      change c = ⟨c.state,c.left+0,c.right+0⟩
      rfl
  | succ t ih =>
      change M.next x y (M.run x y (T+t)) =
        offsetCursor c (B.next X Y (B.run X Y t))
      rw [ih]
      exact next_offset M x y c (B.run X Y t)
private theorem label_offset {a : ℕ} {Q : Type} (M : CompleteDriver a a Q)
    (x y : ℕ → Fin a) (c d : Cursors Q) :
    M.readLabel x y (offsetCursor c d) =
      (rebaseDriver M c.state).readLabel
        (fun i => x (c.left+i)) (fun i => y (c.right+i)) d := by
  cases h : M.table d.state with
  | inl f => simp [CompleteDriver.readLabel,offsetCursor,rebaseDriver,h]
  | inr f => simp [CompleteDriver.readLabel,offsetCursor,rebaseDriver,h]

private theorem emission_rebase {a : ℕ} {Q : Type} (M : CompleteDriver a a Q)
    (x y : ℕ → Fin a) (T t : ℕ) :
    M.emission x y (T+t) =
      (rebaseDriver M (M.run x y T).state).emission
        (fun i => x ((M.run x y T).left+i))
        (fun i => y ((M.run x y T).right+i)) t := by
  unfold CompleteDriver.emission
  rw [run_rebase M x y T t]
  rw [label_offset]
private theorem prefix_cons {a : ℕ} (x : ℕ → Fin a) (n : ℕ) :
    prefixList x (n+1) = x 0 :: prefixList (fun i => x (i+1)) n := by
  unfold prefixList
  rw [List.ofFn_succ]
  rfl
private theorem emission_cons_left {a : ℕ} {Q : Type} (M : CompleteDriver a a Q)
    (x y : ℕ → Fin a) (n : ℕ) (f : Fin a → Q) (hf : M.table M.start = .inl f) :
    M.emissionPrefix x y (n+1) = x 0 ::
      (rebaseDriver M (f (x 0))).emissionPrefix (fun i => x (i+1)) y n := by
  have hrun : M.run x y 1 = ⟨f (x 0),1,0⟩ := by
    simp [CompleteDriver.run,CompleteDriver.next,hf]
  have hzero : M.emission x y 0 = x 0 := by
    simp [CompleteDriver.emission,CompleteDriver.readLabel,CompleteDriver.run,hf]
  have htail : (fun i => M.emission x y (i+1)) =
      (rebaseDriver M (f (x 0))).emission (fun i => x (i+1)) y := by
    funext i
    have h := emission_rebase M x y 1 i
    rw [hrun] at h
    simpa only [Nat.add_comm 1, Nat.zero_add] using h
  unfold CompleteDriver.emissionPrefix
  rw [prefix_cons, hzero, htail]
private theorem emission_cons_right {a : ℕ} {Q : Type} (M : CompleteDriver a a Q)
    (x y : ℕ → Fin a) (n : ℕ) (f : Fin a → Q) (hf : M.table M.start = .inr f) :
    M.emissionPrefix x y (n+1) = y 0 ::
      (rebaseDriver M (f (y 0))).emissionPrefix x (fun i => y (i+1)) n := by
  have hrun : M.run x y 1 = ⟨f (y 0),0,1⟩ := by
    simp [CompleteDriver.run,CompleteDriver.next,hf]
  have hzero : M.emission x y 0 = y 0 := by
    simp [CompleteDriver.emission,CompleteDriver.readLabel,CompleteDriver.run,hf]
  have htail : (fun i => M.emission x y (i+1)) =
      (rebaseDriver M (f (y 0))).emission x (fun i => y (i+1)) := by
    funext i
    have h := emission_rebase M x y 1 i
    rw [hrun] at h
    simpa only [Nat.add_comm 1, Nat.zero_add] using h
  unfold CompleteDriver.emissionPrefix
  rw [prefix_cons, hzero, htail]
/-- Recover the unique two consumed words from a proposed output.
A total copying schedule chooses the source of the next letter before
seeing that letter. -/
def emissionSplit {a : ℕ} {Q : Type} :
    CompleteDriver a a Q → List (Fin a) → PrefixPair a
  | _, [] => ([],[])
  | M, c::u =>
      match M.table M.start with
      | .inl f =>
          let v := emissionSplit (rebaseDriver M (f c)) u
          (c::v.1,v.2)
      | .inr f =>
          let v := emissionSplit (rebaseDriver M (f c)) u
          (v.1,c::v.2)
theorem emissionSplit_length {a : ℕ} {Q : Type} (M : CompleteDriver a a Q)
    (u : List (Fin a)) :
    (emissionSplit M u).1.length + (emissionSplit M u).2.length = u.length := by
  induction u generalizing M with
  | nil => rfl
  | cons c u ih =>
      cases hf : M.table M.start with
      | inl f =>
          rw [emissionSplit,hf]
          have hh := ih (rebaseDriver M (f c))
          simp only [List.length_cons]
          omega
      | inr f =>
          rw [emissionSplit,hf]
          have hh := ih (rebaseDriver M (f c))
          simp only [List.length_cons]
          omega
/-- Cylinder of sequences beginning with the specified finite word. -/
def prefixCylinder {a : ℕ} (u : List (Fin a)) : Set (ℕ → Fin a) :=
  {x | prefixList x u.length = u}
private theorem prefixCylinder_cons {a : ℕ} (x : ℕ → Fin a) (c : Fin a)
    (u : List (Fin a)) :
    x ∈ prefixCylinder (c::u) ↔ x 0 = c ∧ (fun i => x (i+1)) ∈ prefixCylinder u := by
  change prefixList x (u.length+1) = c::u ↔
    x 0 = c ∧ prefixList (fun i => x (i+1)) u.length = u
  rw [prefix_cons,List.cons.injEq]
/-- The preimage of one finite emitted word is exactly one rectangle
of input prefix cylinders, with total consumed length equal to the
output length. This does not require productivity of both tapes. -/
theorem emissionSplit_spec {a : ℕ} {Q : Type} (M : CompleteDriver a a Q)
    (x y : ℕ → Fin a) (u : List (Fin a)) :
    M.emissionPrefix x y u.length = u ↔
      x ∈ prefixCylinder (emissionSplit M u).1 ∧ y ∈ prefixCylinder (emissionSplit M u).2 := by
  induction u generalizing M x y with
  | nil => simp [CompleteDriver.emissionPrefix,prefixList,emissionSplit,prefixCylinder]
  | cons c u ih =>
      cases hf : M.table M.start with
      | inl f =>
          rw [List.length_cons,emission_cons_left M x y u.length f hf,List.cons.injEq,
            emissionSplit,hf,prefixCylinder_cons]
          constructor
          · rintro ⟨h,hrest⟩
            rw [h] at hrest
            obtain ⟨hl,hr⟩ := (ih (rebaseDriver M (f c)) (fun i => x (i+1)) y).mp hrest
            exact ⟨⟨h,hl⟩,hr⟩
          · rintro ⟨⟨h,hl⟩,hr⟩
            refine ⟨h,?_⟩
            rw [h]
            exact (ih (rebaseDriver M (f c)) (fun i => x (i+1)) y).mpr ⟨hl,hr⟩
      | inr f =>
          rw [List.length_cons,emission_cons_right M x y u.length f hf,List.cons.injEq,
            emissionSplit,hf,prefixCylinder_cons]
          constructor
          · rintro ⟨h,hrest⟩
            rw [h] at hrest
            obtain ⟨hl,hr⟩ := (ih (rebaseDriver M (f c)) x (fun i => y (i+1))).mp hrest
            exact ⟨hl,h,hr⟩
          · rintro ⟨hl,h,hr⟩
            refine ⟨h,?_⟩
            rw [h]
            exact (ih (rebaseDriver M (f c)) x (fun i => y (i+1))).mpr ⟨hl,hr⟩
private theorem prefixCylinder_atom {a : ℕ} (u : List (Fin a)) :
    prefixCylinder u = DoobSelection.atom u.length u.get := by
  ext x
  change List.ofFn (fun i : Fin u.length => x i) = u ↔
    (fun i : Fin u.length => x i) = u.get
  constructor
  · intro h
    exact List.ofFn_injective (h.trans (List.ofFn_get u).symm)
  · intro h
    rw [h,List.ofFn_get]
private theorem prefixCylinder_measurable {a : ℕ} (u : List (Fin a)) :
    MeasurableSet (prefixCylinder u) := by
  rw [prefixCylinder_atom]
  exact DoobSelection.measurableSet_atom _ _
private theorem prefixCylinder_real {a : ℕ} (ha : 0 < a) (u : List (Fin a)) :
    (unifMeasure a ha).real (prefixCylinder u) = ((a : ℝ)^u.length)⁻¹ := by
  classical
  have he : prefixCylinder u = prefixCylinderUnion ({u.get} : Finset (Fin u.length → Fin a)) := by
    rw [prefixCylinder_atom]
    ext x
    change (fun i : Fin u.length => x i) = u.get ↔
      (fun i : Fin u.length => x i) ∈ ({u.get} : Finset (Fin u.length → Fin a))
    exact Finset.mem_singleton.symm
  rw [Measure.real,he,prefixCylinderUnion_measure ha]
  simp only [Finset.card_singleton,Nat.cast_one,one_mul]
  exact ENNReal.toReal_ofReal (by positivity)
private def emissionAtom {a n : ℕ} {Q : Type} (M : CompleteDriver a a Q)
    (v : Fin n → Fin a) : Set (StreamPair a) :=
  {p | M.emissionPrefix p.1 p.2 n = List.ofFn v}
private theorem emissionAtom_rectangle {a n : ℕ} {Q : Type} (M : CompleteDriver a a Q)
    (v : Fin n → Fin a) :
    emissionAtom M v =
      prefixCylinder (emissionSplit M (List.ofFn v)).1 ×ˢ
        prefixCylinder (emissionSplit M (List.ofFn v)).2 := by
  ext p
  have h := emissionSplit_spec M p.1 p.2 (List.ofFn v)
  rw [List.length_ofFn] at h
  exact h
private theorem emissionAtom_measurable {a n : ℕ} {Q : Type} (M : CompleteDriver a a Q)
    (v : Fin n → Fin a) : MeasurableSet (emissionAtom M v) := by
  rw [emissionAtom_rectangle]
  exact (prefixCylinder_measurable _).prod (prefixCylinder_measurable _)
private theorem emissionAtom_real {a n : ℕ} {Q : Type} (ha : 0 < a)
    (M : CompleteDriver a a Q) (v : Fin n → Fin a) :
    (pairMeasure a ha).real (emissionAtom M v) = ((a : ℝ)^n)⁻¹ := by
  let : IsProbabilityMeasure (unifMeasure a ha) := by
    unfold unifMeasure
    infer_instance
  rw [emissionAtom_rectangle,pairMeasure,measureReal_prod_prod,
    prefixCylinder_real ha,prefixCylinder_real ha]
  have h := emissionSplit_length M (List.ofFn v)
  rw [List.length_ofFn] at h
  have hp : (a : ℝ)^(emissionSplit M (List.ofFn v)).1.length *
      (a : ℝ)^(emissionSplit M (List.ofFn v)).2.length = (a : ℝ)^n := by
    rw [← pow_add,h]
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  rw [← hp]
  have hleft : (a : ℝ)^(emissionSplit M (List.ofFn v)).1.length ≠ 0 :=
    (pow_pos haR _).ne'
  have hright : (a : ℝ)^(emissionSplit M (List.ofFn v)).2.length ≠ 0 :=
    (pow_pos haR _).ne'
  field_simp [hleft,hright]
private theorem emissionAtom_disjoint {a n : ℕ} {Q : Type} (M : CompleteDriver a a Q) :
    Pairwise (fun v w : Fin n → Fin a => Disjoint (emissionAtom M v) (emissionAtom M w)) := by
  intro v w hvw
  apply Set.disjoint_left.mpr
  intro p hp hq
  change M.emissionPrefix p.1 p.2 n = List.ofFn v at hp
  change M.emissionPrefix p.1 p.2 n = List.ofFn w at hq
  exact hvw (List.ofFn_injective (hp.symm.trans hq))
/-- Exact bad mass for a complete driver, valid even for permanent
left or right readers. -/
theorem emission_bad_mass (a n : ℕ) (ha : 0 < a) (q : ℕ)
    (M : CompleteDriver a a (Fin q)) (u : List (Fin a)) (ε : ℝ) :
    MeasurableSet (goodEvent M ε u n) ∧
      (pairMeasure a ha).real (goodEvent M ε u n)ᶜ =
        (badWordCount u n ε : ℝ) / (a : ℝ)^n := by
  classical
  let : IsProbabilityMeasure (pairMeasure a ha) := by
    unfold pairMeasure unifMeasure
    infer_instance
  let S : Finset (Fin n → Fin a) := Finset.univ.filter (fun v =>
    ε * (n : ℝ) ≤ |(containedCount u (List.ofFn v) : ℝ) - (n : ℝ)/(a : ℝ)^u.length|)
  have hS : S.card = badWordCount u n ε := rfl
  have he : (goodEvent M ε u n)ᶜ = ⋃ v : S, emissionAtom M v.val := by
    ext p
    change ¬ |(containedCount u (M.emissionPrefix p.1 p.2 n) : ℝ) -
      (n : ℝ)/(a : ℝ)^u.length| < ε*(n : ℝ) ↔ _
    constructor
    · intro hp
      let v : Fin n → Fin a := fun i => M.emission p.1 p.2 i
      have hv : v ∈ S := by
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _,le_of_not_gt hp⟩
      exact Set.mem_iUnion.mpr ⟨⟨v,hv⟩,rfl⟩
    · intro hp
      obtain ⟨v,hv⟩ := Set.mem_iUnion.mp hp
      change M.emissionPrefix p.1 p.2 n = List.ofFn v.val at hv
      rw [hv]
      exact not_lt.mpr (Finset.mem_filter.mp v.property).2
  have hm : MeasurableSet (goodEvent M ε u n)ᶜ := by
    rw [he]
    exact MeasurableSet.iUnion (fun v : S => emissionAtom_measurable M v.val)
  refine ⟨by simpa only [compl_compl] using hm.compl,?_⟩
  have hpairs : Pairwise (fun (i j : S) => Disjoint (emissionAtom M i.val)
      (emissionAtom M j.val)) := by
    intro i j hij
    exact emissionAtom_disjoint M (fun h => hij (Subtype.ext h))
  rw [he,measureReal_iUnion_fintype hpairs (fun v => emissionAtom_measurable M v.val)]
  simp only [emissionAtom_real ha M,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,Fintype.card_coe,hS,div_eq_mul_inv]
/-- The exact total-emission cylinder calculation needed by
Proposition 17. -/
theorem uniformEmissionMass_holds : UniformEmissionMassStatement := by
  intro a n ha q M u ε
  let : IsProbabilityMeasure (pairMeasure a ha) := by
    unfold pairMeasure unifMeasure
    infer_instance
  obtain ⟨hm,hb⟩ := emission_bad_mass a n ha q M u ε
  have h := measureReal_add_measureReal_compl (μ := pairMeasure a ha) hm
  rw [hb,probReal_univ] at h
  change (pairMeasure a ha).real (goodEvent M ε u n) =
    1 - (badWordCount u n ε : ℝ)/(a : ℝ)^n
  linarith
/-- Proposition 17, using the previously separated cylinder and
concentration proofs. -/
theorem singleMachineGoodMassStatement_holds : singleMachineGoodMassStatement :=
  singleMachineGoodMass_of_lemmas fixedPatternConcentrationStatement_holds uniformEmissionMass_holds
end
end Agafonov.Becher.A3
