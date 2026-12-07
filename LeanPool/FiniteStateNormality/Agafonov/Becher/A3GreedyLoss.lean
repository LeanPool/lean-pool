/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3Good
public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3Thresholds
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Scaled greedy cylinder loss

Álvarez, Becher and Carton (2019), Algorithm 5.22 and Theorem 2.
The exhaustive integer count equals the Bernoulli mass of the
prefix rectangle intersected with the finite family of good tests.
Partitioning that rectangle and taking its largest child gives the
scaled loss bound, including the initial stage.
-/

@[expose] public section



namespace Agafonov.Becher.A3

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

private def Agree {a : ℕ} (H : ℕ) (z w : StreamPair a) : Prop :=
  ∀ i < H, z.1 i = w.1 i ∧ z.2 i = w.2 i

private theorem prefix_eq_of_agree {a H n : ℕ}
    {x y : ℕ → Fin a} (hn : n ≤ H)
    (h : ∀ i < H, x i = y i) : prefixList x n = prefixList y n := by
  change List.ofFn (fun i : Fin n => x i) = List.ofFn (fun i : Fin n => y i)
  exact congrArg List.ofFn (funext (fun i : Fin n => h i.val (i.isLt.trans_le hn)))

/-- The emitted word of length n is determined by the first n letters
on both tapes: the two consumed words have total length n. -/
private theorem emission_eq_of_agree {a H n : ℕ} {Q : Type}
    (M : CompleteDriver a a Q) {z w : StreamPair a}
    (hn : n ≤ H) (h : Agree H z w) :
    M.emissionPrefix z.1 z.2 n = M.emissionPrefix w.1 w.2 n := by
  let u := M.emissionPrefix z.1 z.2 n
  have hu : u.length = n := prefix_length _ _
  have hw : M.emissionPrefix z.1 z.2 u.length = u := by
    rw [hu]
  have hp := (emissionSplit_spec M z.1 z.2 u).mp hw
  change prefixList z.1 (emissionSplit M u).1.length = (emissionSplit M u).1 ∧
    prefixList z.2 (emissionSplit M u).2.length = (emissionSplit M u).2 at hp
  have hlen := emissionSplit_length M u
  have hl : (emissionSplit M u).1.length ≤ H := by omega
  have hr : (emissionSplit M u).2.length ≤ H := by omega
  have heL := prefix_eq_of_agree hl (fun i hi => (h i hi).1)
  have heR := prefix_eq_of_agree hr (fun i hi => (h i hi).2)
  have hpw := (emissionSplit_spec M w.1 w.2 u).mpr
    ⟨heL.symm.trans hp.1, heR.symm.trans hp.2⟩
  rw [hu] at hpw
  exact hpw.symm

private theorem rationalGood_agree (a : ℕ) (ha : 0 < a) (s H : ℕ)
    (hH : a ^ s ≤ H) {z w : StreamPair a} (h : Agree H z w) :
    rationalGood a ha s z.1 z.2 = rationalGood a ha s w.1 w.2 := by
  unfold rationalGood
  apply List.all_congr rfl
  intro i
  rw [emission_eq_of_agree (enumerateDriver a i).2 hH h]

private theorem allRationalGood_agree (a : ℕ) (ha : 0 < a) (h : 2 ≤ a)
    (j H : ℕ) (hH : horizon a j ≤ H)
    {z w : StreamPair a} (he : Agree H z w) :
    allRationalGood a ha j z.1 z.2 = allRationalGood a ha j w.1 w.2 := by
  have ht (i : ℕ) (hi : i < j) :
      rationalGood a ha (96+i+1) z.1 z.2 =
        rationalGood a ha (96+i+1) w.1 w.2 := by
    apply rationalGood_agree a ha _ H _ he
    apply le_trans _ hH
    change a^(96+i+1) ≤ a^(96+j)
    exact Nat.pow_le_pow_of_le (by omega : 1 < a) (by omega)
  apply Bool.eq_iff_iff.mpr
  simp only [allRationalGood, List.all_eq_true, List.mem_range]
  constructor
  · intro hz i hi
    rw [← ht i hi]
    exact hz i hi
  · intro hw i hi
    rw [ht i hi]
    exact hw i hi

private abbrev DepthCode (a H : ℕ) := Fin (a^H) × Fin (a^H)

private def radixVector (a : ℕ) (ha : 0 < a) (H : ℕ)
    (c : Fin (a ^ H)) : Fin H → Fin a :=
  fun i => digit a ha c.val i.val

/-- The existing exhaustive radix enumeration is a bijection, since
the code space and the word space have equal finite cardinality. -/
private theorem radixVector_surjective (a : ℕ) (ha : 0 < a) (H : ℕ) :
    Function.Surjective (radixVector a ha H) := by
  intro v
  obtain ⟨c, hc, hw⟩ := codedWord_surjective a ha (List.ofFn v)
  rw [List.length_ofFn] at hc hw
  refine ⟨⟨c,hc⟩, ?_⟩
  apply List.ofFn_injective
  exact hw

private theorem radixVector_injective (a : ℕ) (ha : 0 < a) (H : ℕ) :
    Function.Injective (radixVector a ha H) := by
  let e : Fin (a^H) ≃ (Fin H → Fin a) :=
    Fintype.equivOfCardEq (by simp)
  exact (radixVector_surjective a ha H).injective_of_finite e

private def codePair {a H : ℕ} (ha : 0 < a) (c : DepthCode a H) :
    StreamPair a :=
  (digit a ha c.1.val, digit a ha c.2.val)

private def depthAtom {a H : ℕ} (ha : 0 < a) (c : DepthCode a H) :
    Set (StreamPair a) :=
  DoobSelection.atom H (radixVector a ha H c.1) ×ˢ
    DoobSelection.atom H (radixVector a ha H c.2)

private theorem depthAtom_mem {a H : ℕ} (ha : 0 < a)
    (c : DepthCode a H) (z : StreamPair a) :
    z ∈ depthAtom ha c ↔ Agree H z (codePair ha c) := by
  change ((fun i : Fin H => z.1 i) = radixVector a ha H c.1) ∧
    ((fun i : Fin H => z.2 i) = radixVector a ha H c.2) ↔ _
  constructor
  · intro h i hi
    exact ⟨congrFun h.1 ⟨i,hi⟩, congrFun h.2 ⟨i,hi⟩⟩
  · intro h
    exact ⟨funext (fun i : Fin H => (h i.val i.isLt).1),
      funext (fun i : Fin H => (h i.val i.isLt).2)⟩

private theorem depthAtom_cover {a : ℕ} (ha : 0 < a) (H : ℕ)
    (z : StreamPair a) : ∃ c : DepthCode a H, z ∈ depthAtom ha c := by
  obtain ⟨i,hi⟩ := radixVector_surjective a ha H (fun t : Fin H => z.1 t)
  obtain ⟨k,hk⟩ := radixVector_surjective a ha H (fun t : Fin H => z.2 t)
  refine ⟨(i,k), (depthAtom_mem ha (i,k) z).mpr ?_⟩
  intro t ht
  exact ⟨(congrFun hi ⟨t,ht⟩).symm, (congrFun hk ⟨t,ht⟩).symm⟩

private theorem depthAtom_disjoint {a H : ℕ} (ha : 0 < a) :
    Pairwise (fun c d : DepthCode a H => Disjoint (depthAtom ha c) (depthAtom ha d)) := by
  intro c d hcd
  apply Set.disjoint_left.mpr
  intro z hz hw
  have h := (depthAtom_mem ha c z).mp hz
  have g := (depthAtom_mem ha d z).mp hw
  apply hcd
  apply Prod.ext
  · apply radixVector_injective a ha H
    funext i
    exact ((h i.val i.isLt).1).symm.trans (g i.val i.isLt).1
  · apply radixVector_injective a ha H
    funext i
    exact ((h i.val i.isLt).2).symm.trans (g i.val i.isLt).2

private theorem depthAtom_measurable {a H : ℕ} (ha : 0 < a)
    (c : DepthCode a H) : MeasurableSet (depthAtom ha c) :=
  (DoobSelection.measurableSet_atom _ _).prod (DoobSelection.measurableSet_atom _ _)

private theorem wordAtom_real {a H : ℕ} (ha : 0 < a) (v : Fin H → Fin a) :
    (unifMeasure a ha).real (DoobSelection.atom H v) = ((a : ℝ)^H)⁻¹ := by
  classical
  have he : DoobSelection.atom H v =
      prefixCylinderUnion ({v} : Finset (Fin H → Fin a)) := by
    ext x
    change (fun i : Fin H => x i) = v ↔
      (fun i : Fin H => x i) ∈ ({v} : Finset (Fin H → Fin a))
    exact Finset.mem_singleton.symm
  rw [Measure.real,he,prefixCylinderUnion_measure ha]
  simp only [Finset.card_singleton,Nat.cast_one,one_mul]
  exact ENNReal.toReal_ofReal (by positivity)

private theorem depthAtom_real {a H : ℕ} (ha : 0 < a) (c : DepthCode a H) :
    (pairMeasure a ha).real (depthAtom ha c) = ((a : ℝ)^(2*H))⁻¹ := by
  let : IsProbabilityMeasure (unifMeasure a ha) := by
    unfold unifMeasure
    infer_instance
  rw [depthAtom,pairMeasure,measureReal_prod_prod,wordAtom_real ha,wordAtom_real ha]
  rw [two_mul,pow_add,mul_inv_rev]

private def selectedAtom {a H : ℕ} (ha : 0 < a)
    (B : StreamPair a → Bool) (c : DepthCode a H) : Set (StreamPair a) :=
  if B (codePair ha c) = true then depthAtom ha c else ∅

/-- Algorithm 5.22: any Boolean test depending on a bounded input
prefix has exactly its exhaustive counting probability. -/
private theorem finite_event_measure (a : ℕ) (ha : 0 < a) (H : ℕ)
    (B : StreamPair a → Bool)
    (hB : ∀ z w, Agree H z w → B z = B w) :
    MeasurableSet {z | B z = true} ∧
      (pairMeasure a ha).real {z | B z = true} =
        ((∑ c : DepthCode a H, (if B (codePair ha c) = true then 1 else 0) : ℕ) : ℝ) /
          (a : ℝ)^(2*H) := by
  classical
  let : IsProbabilityMeasure (pairMeasure a ha) := by
    unfold pairMeasure unifMeasure
    infer_instance
  have he : {z | B z = true} = ⋃ c : DepthCode a H, selectedAtom ha B c := by
    ext z
    change B z = true ↔ z ∈ ⋃ c : DepthCode a H, selectedAtom ha B c
    constructor
    · intro hz
      obtain ⟨c,hc⟩ := depthAtom_cover ha H z
      have hh := hB z (codePair ha c) ((depthAtom_mem ha c z).mp hc)
      have hcB : B (codePair ha c) = true := hh.symm.trans hz
      exact Set.mem_iUnion.mpr ⟨c, by simpa only [selectedAtom,ite_eq_left hcB] using hc⟩
    · intro hz
      obtain ⟨c,hc⟩ := Set.mem_iUnion.mp hz
      by_cases hcB : B (codePair ha c) = true
      · rw [selectedAtom,ite_eq_left hcB] at hc
        exact (hB z (codePair ha c) ((depthAtom_mem ha c z).mp hc)).trans hcB
      · simp [selectedAtom,hcB] at hc
  have hm (c : DepthCode a H) : MeasurableSet (selectedAtom ha B c) := by
    by_cases h : B (codePair ha c) = true
    · rw [selectedAtom,ite_eq_left h]
      exact depthAtom_measurable ha c
    · simp [selectedAtom,h]
  have hd : Pairwise (fun c d : DepthCode a H =>
      Disjoint (selectedAtom ha B c) (selectedAtom ha B d)) := by
    intro c d hcd
    by_cases hc : B (codePair ha c) = true
    · by_cases hg : B (codePair ha d) = true
      · simp only [selectedAtom,ite_eq_left hc,ite_eq_left hg]
        exact depthAtom_disjoint ha hcd
      · simp [selectedAtom,hg]
    · simp [selectedAtom,hc]
  constructor
  · rw [he]
    exact MeasurableSet.iUnion hm
  · rw [he,measureReal_iUnion_fintype hd hm,Nat.cast_sum,div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro c _
    by_cases h : B (codePair ha c) = true
    · simp [selectedAtom,h,depthAtom_real]
    · simp [selectedAtom,h]

private def prefixEvent {a : ℕ} (p : PrefixPair a) : Set (StreamPair a) :=
  {z | prefixList z.1 p.1.length = p.1 ∧ prefixList z.2 p.2.length = p.2}

private def stageEvent (a : ℕ) (ha : 0 < a) (j : ℕ)
    (p : PrefixPair a) : Set (StreamPair a) :=
  prefixEvent p ∩ rationalIntersection a ha j

private def stageTest (a : ℕ) (ha : 0 < a) (j : ℕ)
    (p : PrefixPair a) (z : StreamPair a) : Bool :=
  (prefixList z.1 p.1.length == p.1) &&
    (prefixList z.2 p.2.length == p.2) && allRationalGood a ha j z.1 z.2

private theorem stageTest_spec (a : ℕ) (ha : 0 < a) (j : ℕ)
    (p : PrefixPair a) (z : StreamPair a) :
    stageTest a ha j p z = true ↔ z ∈ stageEvent a ha j p := by
  simp [stageTest,stageEvent,prefixEvent,rationalIntersection,and_assoc]

private theorem stageTest_agree (a : ℕ) (ha : 0 < a) (h : 2 ≤ a)
    (j H : ℕ) (p : PrefixPair a) (hH : horizon a j ≤ H)
    (hl : p.1.length ≤ H) (hr : p.2.length ≤ H)
    (z w : StreamPair a) (he : Agree H z w) :
    stageTest a ha j p z = stageTest a ha j p w := by
  unfold stageTest
  rw [prefix_eq_of_agree hl (fun i hi => (he i hi).1),
    prefix_eq_of_agree hr (fun i hi => (he i hi).2),
    allRationalGood_agree a ha h j H hH he]

private theorem foldRange_sum (f : ℕ → ℕ) (n acc : ℕ) :
    (List.range n).foldl (fun x i => x+f i) acc =
      acc + ∑ i ∈ Finset.range n, f i := by
  induction n generalizing acc with
  | zero => simp
  | succ n ih =>
      simp [List.range_succ,ih,Finset.sum_range_succ,Nat.add_assoc]

/-- Convert the two executable range folds to an indicator sum,
without replacing the specified enumeration by a different one. -/
private theorem cylinderCount_sum (a : ℕ) (ha : 0 < a) (j : ℕ)
    (p : PrefixPair a) :
    cylinderCount a ha j p =
      ∑ c : DepthCode a (horizon a (j+1)),
        (if stageTest a ha (j+1) p (codePair ha c) = true then 1 else 0) := by
  let H := horizon a (j+1)
  let test : ℕ → ℕ → Bool := fun i k =>
    stageTest a ha (j+1) p (digit a ha i,digit a ha k)
  let F : ℕ → ℕ → ℕ := fun i k => if test i k = true then 1 else 0
  have hinner (acc i : ℕ) :
      (List.range (a^H)).foldl
        (fun x k => if test i k = true then x+1 else x) acc =
          acc + ∑ k ∈ Finset.range (a^H), F i k := by
    have he : (fun (x k : ℕ) => if test i k = true then x+1 else x) =
        (fun x k => x+F i k) := by
      funext x k
      by_cases h : test i k = true <;> simp [F,h]
    rw [he,foldRange_sum]
  change (List.range (a^H)).foldl (fun acc i =>
    (List.range (a^H)).foldl
      (fun x k => if test i k = true then x+1 else x) acc) 0 = _
  have he : (fun (acc i : ℕ) =>
      (List.range (a^H)).foldl
        (fun x k => if test i k = true then x+1 else x) acc) =
      (fun acc i => acc + ∑ k ∈ Finset.range (a^H), F i k) := by
    funext acc i
    exact hinner acc i
  rw [he,foldRange_sum,zero_add,Fintype.sum_prod_type]
  change (∑ i ∈ Finset.range (a^H), ∑ k ∈ Finset.range (a^H), F i k) =
    ∑ i : Fin (a^H), ∑ k : Fin (a^H), F i.val k.val
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ k ∈ Finset.range (a^H), F i k) (a^H)]
  apply Finset.sum_congr rfl
  intro i _
  exact (Fin.sum_univ_eq_sum_range (F i.val) (a^H)).symm

private theorem cylinderCount_measure (a : ℕ) (ha : 0 < a) (h : 2 ≤ a)
    (j : ℕ) (p : PrefixPair a)
    (hl : p.1.length ≤ horizon a (j + 1)) (hr : p.2.length ≤ horizon a (j + 1)) :
    MeasurableSet (stageEvent a ha (j+1) p) ∧
      (pairMeasure a ha).real (stageEvent a ha (j+1) p) =
        (cylinderCount a ha j p : ℝ)/(a : ℝ)^(2*horizon a (j+1)) := by
  have hm := finite_event_measure a ha (horizon a (j+1))
    (stageTest a ha (j+1) p)
    (stageTest_agree a ha h (j+1) _ p le_rfl hl hr)
  have he : {z | stageTest a ha (j+1) p z = true} =
      stageEvent a ha (j+1) p := by
    ext z
    exact stageTest_spec a ha (j+1) p z
  rw [he,← cylinderCount_sum a ha j p] at hm
  exact hm

private theorem stage_length_le (a j : ℕ) (h : 2 ≤ a) : j ≤ horizon a j := by
  change j ≤ a^(96+j)
  exact (show j ≤ 96+j by omega).trans
    (Nat.lt_pow_self (n := 96+j) (by omega : 1 < a)).le

private theorem prefixes_fit (a : ℕ) (ha : 0 < a) (h : 2 ≤ a) (j : ℕ) :
    (prefixes a ha j).1.length ≤ horizon a j ∧
      (prefixes a ha j).2.length ≤ horizon a j := by
  obtain ⟨hl,hr⟩ := prefixes_lengths a ha j
  have hh := stage_length_le a j h
  exact ⟨by omega,by omega⟩

private theorem chosenMass_measure (a : ℕ) (ha : 0 < a) (h : 2 ≤ a) (j : ℕ) :
    chosenMass a ha j = (pairMeasure a ha).real
      (stageEvent a ha j (prefixes a ha j)) := by
  let : IsProbabilityMeasure (pairMeasure a ha) := by
    unfold pairMeasure unifMeasure
    infer_instance
  cases j with
  | zero =>
      have he : stageEvent a ha 0 (prefixes a ha 0) = Set.univ := by
        ext z
        simp [stageEvent,prefixEvent,rationalIntersection,prefixes,allRationalGood_zero]
      rw [chosenMass,he,probReal_univ]
  | succ j =>
      have hp := prefixes_fit a ha h (j+1)
      exact (cylinderCount_measure a ha h j _ hp.1 hp.2).2.symm

private theorem prefix_append_letter {a : ℕ} (x : ℕ → Fin a)
    (u : List (Fin a)) (c : Fin a) :
    prefixList x (u++[c]).length = u++[c] ↔
      prefixList x u.length = u ∧ x u.length = c := by
  have hs : prefixList (fun i => x (u.length+i)) 1 = [x u.length] := by
    simp [prefixList,List.ofFn_succ]
  rw [List.length_append,List.length_singleton,prefix_add,hs]
  constructor
  · intro h
    obtain ⟨hl,hr⟩ := List.append_inj h (prefix_length x u.length)
    exact ⟨hl,(List.cons.inj hr).1⟩
  · rintro ⟨hl,hc⟩
    rw [hl,hc]

private def sideLetter {a : ℕ} (j : ℕ) (p : PrefixPair a)
    (z : StreamPair a) : Fin a :=
  if j%2=0 then z.1 p.1.length else z.2 p.2.length

private theorem child_event_iff (a : ℕ) (ha : 0 < a) (j k : ℕ)
    (p : PrefixPair a) (c : Fin a) (z : StreamPair a) :
    z ∈ stageEvent a ha k (child j p c) ↔
      z ∈ stageEvent a ha k p ∧ sideLetter j p z = c := by
  by_cases h : j%2=0
  · have hc : child j p c = (p.1 ++ [c], p.2) := ite_eq_left h
    rw [hc]
    simp only [sideLetter,ite_eq_left h,stageEvent,prefixEvent,
      Set.mem_inter_iff,Set.mem_ofPred_eq,prefix_append_letter]
    tauto
  · have hc : child j p c = (p.1, p.2 ++ [c]) := ite_eq_right h
    rw [hc]
    simp only [sideLetter,ite_eq_right h,stageEvent,prefixEvent,
      Set.mem_inter_iff,Set.mem_ofPred_eq,prefix_append_letter]
    tauto

private theorem child_event_union (a : ℕ) (ha : 0 < a) (j k : ℕ)
    (p : PrefixPair a) :
    stageEvent a ha k p = ⋃ c : Fin a, stageEvent a ha k (child j p c) := by
  ext z
  constructor
  · intro hz
    exact Set.mem_iUnion.mpr ⟨sideLetter j p z,
      (child_event_iff a ha j k p _ z).mpr ⟨hz,rfl⟩⟩
  · intro hz
    obtain ⟨c,hc⟩ := Set.mem_iUnion.mp hz
    exact ((child_event_iff a ha j k p c z).mp hc).1

private theorem child_event_disjoint (a : ℕ) (ha : 0 < a) (j k : ℕ)
    (p : PrefixPair a) :
    Pairwise (fun c d : Fin a => Disjoint
      (stageEvent a ha k (child j p c)) (stageEvent a ha k (child j p d))) := by
  intro c d hcd
  apply Set.disjoint_left.mpr
  intro z hz hw
  have hc := ((child_event_iff a ha j k p c z).mp hz).2
  have hd := ((child_event_iff a ha j k p d z).mp hw).2
  exact hcd (hc.symm.trans hd)

private def stageConstraint (a : ℕ) (ha : 0 < a) (j : ℕ) : Set (StreamPair a) :=
  {z | rationalGood a ha (96+j+1) z.1 z.2 = true}

private theorem allRationalGood_succ_iff (a : ℕ) (ha : 0 < a) (j : ℕ)
    (z : StreamPair a) :
    allRationalGood a ha (j+1) z.1 z.2 = true ↔
      allRationalGood a ha j z.1 z.2 = true ∧
        rationalGood a ha (96+j+1) z.1 z.2 = true := by
  unfold allRationalGood
  rw [List.range_succ,List.all_append]
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]

private theorem stage_event_succ (a : ℕ) (ha : 0 < a) (j : ℕ)
    (p : PrefixPair a) :
    stageEvent a ha (j+1) p =
      stageEvent a ha j p ∩ stageConstraint a ha j := by
  ext z
  simp only [stageEvent,prefixEvent,rationalIntersection,stageConstraint,
    Set.mem_inter_iff,Set.mem_ofPred_eq,allRationalGood_succ_iff]
  tauto

/-- The first actual test is at exponent 97, so the rational threshold
applies even at the stage indexed by zero. -/
private theorem stageConstraint_bad (a : ℕ) (ha : 0 < a) (h : 2 ≤ a) (j : ℕ) :
    MeasurableSet (stageConstraint a ha j) ∧
      (pairMeasure a ha).real (stageConstraint a ha j)ᶜ ≤
        (((horizon a (j+1) : ℕ) : ℝ)^2)⁻¹ := by
  let : IsProbabilityMeasure (pairMeasure a ha) := by
    unfold pairMeasure unifMeasure
    infer_instance
  have hH : a^(96+j+1) ≤ horizon a (j+1) := by
    change a^(96+j+1) ≤ a^(96+(j+1))
    exact Nat.pow_le_pow_of_le (by omega : 1 < a) (by omega)
  have hm : MeasurableSet (stageConstraint a ha j) :=
    (finite_event_measure a ha (horizon a (j+1))
      (fun z => rationalGood a ha (96+j+1) z.1 z.2)
      (fun _ _ he => rationalGood_agree a ha _ _ hH he)).1
  have he : stageConstraint a ha j =
      goodSet a (((a : ℝ)^((96+j+1)/4))⁻¹)
        (a^(96+j+1)) ((96+j+1)/4) (a^(96+j+1)) := by
    ext z
    exact rationalGoodSpecStatement_holds a ha h (96+j+1) z.1 z.2
  have hb := (rationalThresholdStatement_holds a (96+j+1) ha h (by omega)).2
  rw [← he] at hb
  have hbudget : 1 - (((horizon a (j+1) : ℕ) : ℝ)^2)⁻¹ ≤
      (pairMeasure a ha).real (stageConstraint a ha j) := by
    change 1 - (((a^(96+(j+1)) : ℕ) : ℝ)^2)⁻¹ ≤ _
    have hex : 96+(j+1) = 96+j+1 := by omega
    rw [hex]
    exact hb
  have hc := measureReal_add_measureReal_compl (μ := pairMeasure a ha) hm
  rw [probReal_univ] at hc
  exact ⟨hm,by linarith only [hc,hbudget]⟩

/-- The absolute threshold loss remains below the prescribed geometric
budget after multiplying by the reciprocal parent-cylinder mass. -/
private theorem scaled_threshold (a : ℕ) (ha : 0 < a) (h : 2 ≤ a) (j : ℕ) :
    (a : ℝ)^j * (((horizon a (j+1) : ℕ) : ℝ)^2)⁻¹ ≤
      (1/8 : ℝ)*(1/2 : ℝ)^j := by
  let H : ℝ := (horizon a (j+1) : ℝ)
  have hpos : 0 < H := by
    change 0 < ((a^(96+(j+1)) : ℕ) : ℝ)
    positivity
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have hpow : (a : ℝ)^j ≤ H := by
    change (a : ℝ)^j ≤ ((a^(96+(j+1)) : ℕ) : ℝ)
    rw [Nat.cast_pow]
    exact pow_le_pow_right₀ haR (by omega)
  have hlarge : (8 : ℝ)*(2 : ℝ)^j ≤ H := by
    calc
      _ = (2 : ℝ)^(j+3) := by rw [pow_add]; norm_num [mul_comm]
      _ ≤ (a : ℝ)^(j+3) := by exact_mod_cast (Nat.pow_le_pow_left h (j+3))
      _ ≤ H := by
        change (a : ℝ)^(j+3) ≤ ((a^(96+(j+1)) : ℕ) : ℝ)
        rw [Nat.cast_pow]
        exact pow_le_pow_right₀ haR (by omega)
  change (a : ℝ)^j * (H^2)⁻¹ ≤ (1/8 : ℝ)*(1/2 : ℝ)^j
  calc
    _ ≤ H*(H^2)⁻¹ := mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = H⁻¹ := by
      rw [pow_two,mul_inv_rev,← mul_assoc,mul_inv_cancel₀ hpos.ne',one_mul]
    _ ≤ ((8 : ℝ)*(2 : ℝ)^j)⁻¹ :=
      (inv_le_inv₀ hpos (by positivity)).mpr hlarge
    _ = _ := by
      rw [mul_inv_rev,← inv_pow]
      norm_num [one_div,mul_comm]

/-- Algorithm 5.22: the maximal child receives at least one alphabet
share of the mass left after the next rational constraint. The
threshold bound is strong enough for the frozen scaled loss. -/
theorem GreedyScaledLossStatement_holds : GreedyScaledLossStatement := by
  intro a ha h j
  let : IsProbabilityMeasure (pairMeasure a ha) := by
    unfold pairMeasure unifMeasure
    infer_instance
  let p := prefixes a ha j
  let b := bestLetter a ha j p
  have hp := prefixes_lengths a ha j
  change p.1.length = (j+1)/2 ∧ p.2.length = j/2 at hp
  have hH := stage_length_le a (j+1) h
  have hchild (d : Fin a) :
      (child j p d).1.length ≤ horizon a (j+1) ∧
        (child j p d).2.length ≤ horizon a (j+1) := by
    by_cases he : j%2=0
    · have hc : child j p d = (p.1 ++ [d], p.2) := ite_eq_left he
      rw [hc]
      change (p.1 ++ [d]).length ≤ _ ∧ p.2.length ≤ _
      rw [List.length_append, List.length_singleton]
      exact ⟨by omega,by omega⟩
    · have hc : child j p d = (p.1, p.2 ++ [d]) := ite_eq_right he
      rw [hc]
      change p.1.length ≤ _ ∧ (p.2 ++ [d]).length ≤ _
      rw [List.length_append, List.length_singleton]
      exact ⟨by omega,by omega⟩
  have hcylinder (d : Fin a) :=
    cylinderCount_measure a ha h j (child j p d) (hchild d).1 (hchild d).2
  have hchosen : (pairMeasure a ha).real (stageEvent a ha (j+1) (child j p b)) =
      chosenMass a ha (j+1) := (hcylinder b).2
  have hmax (d : Fin a) :
      (pairMeasure a ha).real (stageEvent a ha (j+1) (child j p d)) ≤
        chosenMass a ha (j+1) := by
    rw [← hchosen,(hcylinder d).2,(hcylinder b).2]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast (bestLetter_spec a ha j p).1 d) (by positivity)
  have havg : (pairMeasure a ha).real (stageEvent a ha (j+1) p) ≤
      (a : ℝ)*chosenMass a ha (j+1) := by
    rw [child_event_union a ha j (j+1) p,
      measureReal_iUnion_fintype (child_event_disjoint a ha j (j+1) p)
        (fun d => (hcylinder d).1)]
    calc
      _ ≤ ∑ _d : Fin a, chosenMass a ha (j+1) :=
        Finset.sum_le_sum (fun d _ => hmax d)
      _ = _ := by simp [nsmul_eq_mul]
  have hgood := stageConstraint_bad a ha h j
  have hsub : stageEvent a ha j p \ stageConstraint a ha j ⊆
      (stageConstraint a ha j)ᶜ := fun _ hz => hz.2
  have hdif := measureReal_mono (μ := pairMeasure a ha) hsub
  have hparent : chosenMass a ha j =
      (pairMeasure a ha).real (stageEvent a ha j p) := chosenMass_measure a ha h j
  have hsplit := measureReal_inter_add_sdiff (μ := pairMeasure a ha)
    (s := stageEvent a ha j p) hgood.1
  rw [← stage_event_succ a ha j p,← hparent] at hsplit
  have hdrop : chosenMass a ha j ≤ (a : ℝ)*chosenMass a ha (j+1) +
      (((horizon a (j+1) : ℕ) : ℝ)^2)⁻¹ := by
    linarith only [hsplit,hdif,hgood.2,havg]
  have hmul := mul_le_mul_of_nonneg_left hdrop
    (pow_nonneg (Nat.cast_nonneg a : (0 : ℝ) ≤ a) j)
  rw [mul_add] at hmul
  calc
    (a : ℝ)^(j+1)*chosenMass a ha (j+1) =
        (a : ℝ)^j*((a : ℝ)*chosenMass a ha (j+1)) := by rw [pow_succ,mul_assoc]
    _ ≥ (a : ℝ)^j*chosenMass a ha j - (1/8 : ℝ)*(1/2 : ℝ)^j := by
      linarith only [hmul,scaled_threshold a ha h j]

end

end Agafonov.Becher.A3
