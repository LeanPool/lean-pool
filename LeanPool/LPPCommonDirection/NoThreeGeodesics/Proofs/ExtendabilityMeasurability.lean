/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.NoThreeGeodesics
public import LeanPool.LPPCommonDirection.LPP_Foundations.Model.Paths.Split
public import LeanPool.LPPCommonDirection.LPP_Foundations.Model.Paths.Translate
public import LeanPool.LPPCommonDirection.LPP_Foundations.Model.LastPassage.Translate
public import LeanPool.LPPCommonDirection.LPP_Foundations.Probability.PassageMeasurable
public import LeanPool.LPPCommonDirection.NoThreeGeodesics.Proofs.PathTransport
import Mathlib.Data.Fintype.Pigeonhole
import Lean.Elab.Tactic.Omega

/-!
# Measurability of the extendability event

Compatible prefixes extracted from arbitrarily long finite geodesics define a semi-infinite
geodesic. This identifies extendability with a countable intersection of measurable finite-path
tests. This supports Lemma 6.2(b) of *Geodesics with a common direction in the planar corner
growth model*.
-/

@[expose] public section

open MeasureTheory Set LPPDifferentiability

namespace LPP.NoThreeGeodesics

private abbrev PathAt (u : Lattice) (n : ℕ) :=
  Σ d : {d : ℕ × ℕ // d.1 + d.2 = n}, Path u d.val

private instance finiteDisplacement (n : ℕ) :
    Finite {d : ℕ × ℕ // d.1 + d.2 = n} := by
  apply Finite.of_injective
    (fun d => (⟨d.val.1, by omega⟩ : Fin (n + 1)))
  intro a b hab
  apply Subtype.ext
  have hf : a.val.1 = b.val.1 := congrArg Fin.val hab
  apply Prod.ext
  · exact hf
  · omega

private noncomputable instance pathAtFintype (u : Lattice) (n : ℕ) :
    Fintype (PathAt u n) := Fintype.ofFinite _

private def pathAtPrefix {u : Lattice} {m n : ℕ} (p : PathAt u n) (hmn : m ≤ n) :
    PathAt u m := by
  let k : Fin (p.1.val.1 + p.1.val.2 + 1) := ⟨m, by
    have hn := p.1.property
    omega⟩
  refine ⟨⟨p.2.splitDisplacement k, ?_⟩, p.2.prefixPath k⟩
  simpa [k] using p.2.splitDisplacement_length k

private def PathAtHasPrefix {u : Lattice} {d : ℕ × ℕ}
    (σ : Path u d) (n : ℕ) (p : PathAt u (d.1 + d.2 + 1 + n)) : Prop :=
  ∀ i : Fin (d.1 + d.2 + 1),
    p.2.vertex ⟨i.val, by
      have hn := p.1.property
      omega⟩ = σ.vertex i

private def GoodPrefixPath {u : Lattice} {d : ℕ × ℕ}
    (ω : Environment) (σ : Path u d) (n : ℕ) : Type :=
  {p : PathAt u (d.1 + d.2 + 1 + n) //
    PathAtHasPrefix σ n p ∧ pathWeight ω p.2 = lastPassage ω u p.1.val}

private instance finiteGoodPrefixPath {u : Lattice} {d : ℕ × ℕ}
    (ω : Environment) (σ : Path u d) (n : ℕ) :
    Finite (GoodPrefixPath ω σ n) :=
  Finite.of_injective Subtype.val (fun p q h =>
    Subtype.ext (a1 := p) (a2 := q) h)
private theorem measurableSet_finitePrefixTest {u : Lattice} {d : ℕ × ℕ}
    (σ : Path u d) (n : ℕ) :
    MeasurableSet {ω : Environment | Nonempty (GoodPrefixPath ω σ n)} := by
  classical
  have hset :
      {ω : Environment | Nonempty (GoodPrefixPath ω σ n)} =
        {ω | ∃ p : PathAt u (d.1 + d.2 + 1 + n),
          PathAtHasPrefix σ n p ∧
            pathWeight ω p.2 = lastPassage ω u p.1.val} := by
    ext ω
    constructor
    · rintro ⟨⟨p, hp⟩⟩
      exact ⟨p, hp.1, hp.2⟩
    · rintro ⟨p, hp, hmax⟩
      exact ⟨⟨p, ⟨hp, hmax⟩⟩⟩
  rw [hset]
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro p
  by_cases hp : PathAtHasPrefix σ n p
  · simpa [hp] using
      (measurableSet_eq_fun (measurable_pathWeight p.2)
        (measurable_lastPassage u p.1.val))
  · simp [hp]
private def goodPrefixPathProjection {u : Lattice} {d : ℕ × ℕ}
    (ω : Environment) (σ : Path u d) {i j : ℕ} (hij : i ≤ j)
    (p : GoodPrefixPath ω σ j) : GoodPrefixPath ω σ i := by
  let q := pathAtPrefix p.val (by omega : d.1 + d.2 + 1 + i ≤ d.1 + d.2 + 1 + j)
  refine ⟨q, ?_, ?_⟩
  · intro k
    change q.2.vertex ⟨k.val, by
      have hk := k.isLt
      have hq := q.1.property
      omega⟩ = σ.vertex k
    simp only [q, pathAtPrefix, Path.prefixPath]
    exact p.property.1 k
  · change pathWeight ω (p.val.2.prefixPath
      ⟨d.1 + d.2 + 1 + i, by
        have hp := p.val.1.property
        omega⟩) = lastPassage ω u
        (p.val.2.splitDisplacement
          ⟨d.1 + d.2 + 1 + i, by
            have hp := p.val.1.property
            omega⟩)
    exact (p.val.2.maximizing_segments ω p.property.2
      ⟨d.1 + d.2 + 1 + i, by
        have hp := p.val.1.property
        omega⟩).1
private def pathAtVertex {u : Lattice} {n : ℕ} (p : PathAt u n)
    (i : Fin (n + 1)) : Lattice :=
  p.2.vertex ⟨i.val, by
    have hi := i.isLt
    have hp := p.1.property
    omega⟩
private theorem pathAtVertex_eq {u : Lattice} {n : ℕ} (p q : PathAt u n)
    (h : p = q) (i : Fin (n + 1)) : pathAtVertex p i = pathAtVertex q i := by
  cases h
  rfl
private theorem pathAtVertex_prefix {u : Lattice} {m n : ℕ}
    (p : PathAt u n) (hmn : m ≤ n) (i : Fin (m + 1)) :
    pathAtVertex (pathAtPrefix p hmn) i = pathAtVertex p ⟨i.val, by omega⟩ := by
  rfl
private noncomputable def chosenGoodPrefixPath {u : Lattice} {d : ℕ × ℕ}
    (ω : Environment) (σ : Path u d)
    (htest : ∀ n, Nonempty (GoodPrefixPath ω σ n)) (n : ℕ) :
    GoodPrefixPath ω σ n := Classical.choice (htest n)
/- Each stage keeps an infinite set of witness lengths with the same stabilized finite prefix.
The stored prefixes make the stages agree under restriction. -/
private structure FiniteWitnessStage {u : Lattice} {d : ℕ × ℕ}
    (ω : Environment) (σ : Path u d)
    (htest : ∀ n, Nonempty (GoodPrefixPath ω σ n)) (k : ℕ) where
  indices : Set ℕ
  infinite : indices.Infinite
  long : ∀ n, n ∈ indices → k ≤ n
  levelPath : ∀ j, j ≤ k → GoodPrefixPath ω σ j
  coherent : ∀ {i j} (hij : i ≤ j) (hj : j ≤ k),
    ∀ t : Fin (d.1 + d.2 + 1 + i + 1),
      pathAtVertex (levelPath j hj).val ⟨t.val, by omega⟩ =
        pathAtVertex (levelPath i (by omega)).val t
  stable : ∀ (n : ℕ) (hn : n ∈ indices),
    goodPrefixPathProjection ω σ (long n hn)
      (chosenGoodPrefixPath ω σ htest n) = levelPath k (le_rfl)
private theorem goodPrefixPathProjection_vertex {u : Lattice} {d : ℕ × ℕ}
    (ω : Environment) (σ : Path u d) {i j : ℕ} (hij : i ≤ j)
    (p : GoodPrefixPath ω σ j) (t : Fin (d.1 + d.2 + 1 + i + 1)) :
    pathAtVertex (goodPrefixPathProjection ω σ hij p).val t =
      pathAtVertex p.val ⟨t.val, by omega⟩ := by
  change pathAtVertex (pathAtPrefix p.val (by omega)) t = _
  exact pathAtVertex_prefix p.val (by omega) t
private theorem finiteWitnessStage_vertex_eq {u : Lattice} {d : ℕ × ℕ}
    (ω : Environment) (σ : Path u d)
    (htest : ∀ n, Nonempty (GoodPrefixPath ω σ n)) {k : ℕ}
    (stage : FiniteWitnessStage ω σ htest k) {n : ℕ} (hn : n ∈ stage.indices)
    (t : Fin (d.1 + d.2 + 1 + k + 1)) :
    pathAtVertex (chosenGoodPrefixPath ω σ htest n).val ⟨t.val, by
      have hnk := stage.long n hn
      omega⟩ =
      pathAtVertex (stage.levelPath k le_rfl).val t := by
  have hnk : k ≤ n := stage.long n hn
  have hpath := congrArg Subtype.val (stage.stable n hn)
  calc
    pathAtVertex (chosenGoodPrefixPath ω σ htest n).val ⟨t.val, by
      have hnk := stage.long n hn
      omega⟩ =
        pathAtVertex (goodPrefixPathProjection ω σ (stage.long n hn)
          (chosenGoodPrefixPath ω σ htest n)).val t := by
            symm
            exact goodPrefixPathProjection_vertex ω σ (stage.long n hn)
              (chosenGoodPrefixPath ω σ htest n) t
    _ = pathAtVertex (stage.levelPath k le_rfl).val t :=
          pathAtVertex_eq _ _ hpath t
private noncomputable def finiteWitnessStageZero {u : Lattice} {d : ℕ × ℕ}
    (ω : Environment) (σ : Path u d)
    (htest : ∀ n, Nonempty (GoodPrefixPath ω σ n)) :
    FiniteWitnessStage ω σ htest 0 := by
  classical
  -- Lemma 6.2(b): a finite set of possible prefixes fixes the initial prefix on infinitely many
  -- lengths.
  let candidates : ℕ → GoodPrefixPath ω σ 0 := fun n =>
    goodPrefixPathProjection ω σ (Nat.zero_le n)
      (chosenGoodPrefixPath ω σ htest n)
  let fiber := Finite.exists_infinite_fiber candidates
  let p := Classical.choose fiber
  have hp := Classical.choose_spec fiber
  let indices : Set ℕ := {n | candidates n = p}
  have hinfinite : indices.Infinite := by
    have hfiber : (candidates ⁻¹' {p}).Infinite :=
      Set.infinite_coe_iff.1 (by simpa [p] using hp)
    simpa [indices, Set.preimage, Set.mem_singleton_iff] using hfiber
  let newPaths : ∀ j, j ≤ 0 → GoodPrefixPath ω σ j := fun j hj => by
    have hj0 : j = 0 := by omega
    subst j
    exact p
  refine
    { indices := indices
      infinite := hinfinite
      long := ?_
      levelPath := newPaths
      coherent := ?_
      stable := ?_ }
  · intro n hn
    omega
  · intro i j hij hj t
    have hj0 : j = 0 := by omega
    have hi0 : i = 0 := by omega
    subst j
    subst i
    rfl
  · intro n hn
    change candidates n = p
    exact hn
private noncomputable def extendFiniteWitnessStage {u : Lattice} {d : ℕ × ℕ}
    (ω : Environment) (σ : Path u d)
    (htest : ∀ n, Nonempty (GoodPrefixPath ω σ n)) {k : ℕ}
    (stage : FiniteWitnessStage ω σ htest k) :
    FiniteWitnessStage ω σ htest (k + 1) := by
  classical
  -- Admissible lengths are the preceding infinite set after removing those too short for the next
  -- prefix.
  let admissible : Set ℕ := stage.indices \ Set.Iio (k + 1)
  have hadmissible : admissible.Infinite :=
    stage.infinite.sdiff (Set.finite_Iio (k + 1))
  haveI : Infinite admissible := hadmissible.to_subtype
  have hlong : ∀ n : admissible, k + 1 ≤ n.val := by
    intro n
    have hnot := (Set.mem_sdiff n.val).mp n.property |>.2
    simpa only [Set.mem_Iio, not_lt] using hnot
  -- Lemma 6.2(b): extract a common next prefix after discarding witnesses too short for it.
  let candidates : admissible → GoodPrefixPath ω σ (k + 1) := fun n =>
    goodPrefixPathProjection ω σ (hlong n)
      (chosenGoodPrefixPath ω σ htest n.val)
  let fiber := Finite.exists_infinite_fiber candidates
  let p := Classical.choose fiber
  have hp := Classical.choose_spec fiber
  let indices : Set ℕ := Subtype.val '' (candidates ⁻¹' {p})
  have hfiber : (candidates ⁻¹' {p}).Infinite :=
    Set.infinite_coe_iff.1 (by simpa [p] using hp)
  have hinfinite : indices.Infinite := by
    change (Subtype.val '' (candidates ⁻¹' {p})).Infinite
    exact hfiber.image (Set.injOn_of_injective Subtype.val_injective)
  have htop : ∀ t : Fin (d.1 + d.2 + 1 + k + 1),
      pathAtVertex p.val ⟨t.val, by omega⟩ =
        pathAtVertex (stage.levelPath k le_rfl).val t := by
    intro t
    obtain ⟨a, ha⟩ := hp.nonempty
    have haIndices := (Set.mem_sdiff a.val).mp a.property |>.1
    have haLong : k + 1 ≤ a.val := by
      have hnot := (Set.mem_sdiff a.val).mp a.property |>.2
      simpa only [Set.mem_Iio, not_lt] using hnot
    have hcandidate : candidates a = p := by simpa using ha
    have hpath := congrArg Subtype.val hcandidate
    calc
      pathAtVertex p.val ⟨t.val, by omega⟩ =
          pathAtVertex (candidates a).val ⟨t.val, by omega⟩ := by
            symm
            exact pathAtVertex_eq _ _ hpath ⟨t.val, by omega⟩
      _ = pathAtVertex (chosenGoodPrefixPath ω σ htest a.val).val
          ⟨t.val, by omega⟩ :=
            by
              simpa [candidates] using
                (goodPrefixPathProjection_vertex ω σ (i := k + 1) (j := a.val)
                  haLong (chosenGoodPrefixPath ω σ htest a.val)
                  ⟨t.val, by omega⟩)
      _ = pathAtVertex (stage.levelPath k le_rfl).val t :=
            finiteWitnessStage_vertex_eq ω σ htest stage haIndices t
  let newPaths : ∀ j, j ≤ k + 1 → GoodPrefixPath ω σ j := fun j hj =>
    if hjk : j ≤ k then stage.levelPath j hjk else by
      have hjEq : j = k + 1 := by omega
      subst j
      exact p
  have hprefixTop : newPaths (k + 1) (le_rfl) = p := by
    simp [newPaths, Nat.not_le_of_gt (Nat.lt_succ_self k)]
  refine
    { indices := indices
      infinite := hinfinite
      long := ?_
      levelPath := newPaths
      coherent := ?_
      stable := ?_ }
  · rintro n ⟨a, ha, rfl⟩
    exact hlong a
  · intro i j hij hj t
    by_cases hjk : j ≤ k
    · have hik : i ≤ k := hij.trans hjk
      simpa only [newPaths, dite_eq_left hjk, dite_eq_left hik] using stage.coherent hij hjk t
    · have hjEq : j = k + 1 := by omega
      subst j
      by_cases hik : i ≤ k
      · rw [hprefixTop]
        simp only [newPaths, hik]
        exact (htop ⟨t.val, by omega⟩).trans (stage.coherent hik le_rfl t)
      · have hiEq : i = k + 1 := by omega
        subst i
        rw [hprefixTop]
  · rintro n ⟨a, ha, rfl⟩
    simpa [candidates, newPaths, Nat.not_le_of_gt (Nat.lt_succ_self k)] using ha
private noncomputable def finiteWitnessDiagonalStages {u : Lattice} {d : ℕ × ℕ}
    (ω : Environment) (σ : Path u d)
    (htest : ∀ n, Nonempty (GoodPrefixPath ω σ n)) :
    (k : ℕ) → FiniteWitnessStage ω σ htest k
  | 0 => finiteWitnessStageZero ω σ htest
  | k + 1 =>
      extendFiniteWitnessStage ω σ htest
        (finiteWitnessDiagonalStages ω σ htest k)
private theorem finiteWitnessDiagonalStages_prefix_vertex {u : Lattice} {d : ℕ × ℕ}
    (ω : Environment) (σ : Path u d)
    (htest : ∀ n, Nonempty (GoodPrefixPath ω σ n)) {i j : ℕ} (hij : i ≤ j)
    (t : Fin (d.1 + d.2 + 1 + i + 1)) :
    pathAtVertex ((finiteWitnessDiagonalStages ω σ htest j).levelPath i hij).val t =
      pathAtVertex ((finiteWitnessDiagonalStages ω σ htest i).levelPath i le_rfl).val t := by
  induction j generalizing i with
  | zero =>
      have hi : i = 0 := by omega
      subst i
      rfl
  | succ j ih =>
      by_cases hik : i ≤ j
      · have hretain :
            pathAtVertex ((finiteWitnessDiagonalStages ω σ htest (j + 1)).levelPath i
                (by omega)).val t =
              pathAtVertex ((finiteWitnessDiagonalStages ω σ htest j).levelPath i hik).val t := by
          simp [finiteWitnessDiagonalStages, extendFiniteWitnessStage, hik]
        exact hretain.trans (ih hik t)
      · have hi : i = j + 1 := by omega
        subst i
        rfl
private theorem finiteWitnessDiagonal_vertex_eq {u : Lattice} {d : ℕ × ℕ}
    (ω : Environment) (σ : Path u d)
    (htest : ∀ n, Nonempty (GoodPrefixPath ω σ n)) {i j : ℕ} (hij : i ≤ j)
    (t : Fin (d.1 + d.2 + 1 + i + 1)) :
    pathAtVertex ((finiteWitnessDiagonalStages ω σ htest j).levelPath j le_rfl).val
      ⟨t.val, by omega⟩ =
      pathAtVertex ((finiteWitnessDiagonalStages ω σ htest i).levelPath i le_rfl).val t := by
  let later := finiteWitnessDiagonalStages ω σ htest j
  let earlier := finiteWitnessDiagonalStages ω σ htest i
  calc
    pathAtVertex (later.levelPath j le_rfl).val ⟨t.val, by omega⟩ =
        pathAtVertex (later.levelPath i hij).val t :=
          later.coherent hij le_rfl t
    _ = pathAtVertex (earlier.levelPath i le_rfl).val t :=
          finiteWitnessDiagonalStages_prefix_vertex ω σ htest hij t
private theorem extendable_of_finitePrefixTests {u : Lattice} {d : ℕ × ℕ}
    (ω : Environment) (σ : Path u d)
    (htest : ∀ n, Nonempty (GoodPrefixPath ω σ n)) : IsExtendablePrefix ω σ := by
  classical
  -- Lemma 6.2(b): compatible stabilized prefixes define the diagonal limit path.
  let stages := finiteWitnessDiagonalStages ω σ htest
  let γ : ℕ → Lattice := fun n =>
    pathAtVertex ((stages n).levelPath n le_rfl).val ⟨n, by omega⟩
  refine ⟨γ, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · change pathAtVertex ((stages 0).levelPath 0 le_rfl).val 0 = u
      exact ((stages 0).levelPath 0 le_rfl).val.2.start
    · intro n
      let r := (stages (n + 1)).levelPath (n + 1) le_rfl
      let p := r.val.2
      let disp := r.val.1.val
      have hlen := r.val.1.property
      change disp.1 + disp.2 = d.1 + d.2 + 1 + (n + 1) at hlen
      let edge : Fin (disp.1 + disp.2) := ⟨n, by
        have hbound : n < d.1 + d.2 + 1 + (n + 1) := by omega
        rw [hlen]
        exact hbound⟩
      have hstep := p.step edge
      have hsucc : edge.succ =
          (⟨n + 1, by
            rw [hlen]
            omega⟩ : Fin (disp.1 + disp.2 + 1)) := by
        apply Fin.ext
        rfl
      have hcast : edge.castSucc =
          (⟨n, by
            rw [hlen]
            omega⟩ : Fin (disp.1 + disp.2 + 1)) := by
        apply Fin.ext
        rfl
      rw [hsucc, hcast] at hstep
      have hnextIndex : n + 1 < disp.1 + disp.2 + 1 := by
        rw [hlen]
        omega
      have hnext : γ (n + 1) = p.vertex edge.succ := by
        change r.val.2.vertex ⟨n + 1, hnextIndex⟩ = p.vertex edge.succ
        apply congrArg p.vertex
        apply Fin.ext
        rfl
      have hprev : γ n = p.vertex edge.castSucc := by
        have hsame := finiteWitnessDiagonal_vertex_eq ω σ htest (Nat.le_succ n)
          ⟨n, by
            have hn := ((stages (n + 1)).levelPath (n + 1) le_rfl).val.1.property
            omega⟩
        simpa [stages, γ, p, r, edge, pathAtVertex] using hsame.symm
      rcases hstep with he | hn
      · left
        calc
          γ (n + 1) = p.vertex edge.succ := hnext
          _ = p.vertex edge.castSucc + (1, 0) := he
          _ = γ n + (1, 0) := by rw [← hprev]
      · right
        calc
          γ (n + 1) = p.vertex edge.succ := hnext
          _ = p.vertex edge.castSucc + (0, 1) := hn
          _ = γ n + (0, 1) := by rw [← hprev]
    · intro m N hN
      let r := (stages (m + N)).levelPath (m + N) le_rfl
      let p := r.val.2
      let k₀ : Fin (r.val.1.val.1 + r.val.1.val.2 + 1) := ⟨m, by
        have hr := r.val.1.property
        omega⟩
      let s := p.suffix k₀
      let e := r.val.1.val - p.splitDisplacement k₀
      let k₁ : Fin (e.1 + e.2 + 1) := ⟨N, by
        have hs := p.suffix_length k₀
        have hklen := p.splitDisplacement_length k₀
        have htotal := r.val.1.property
        have hkval : k₀.val = m := rfl
        have hs' : e.1 + e.2 = r.val.1.val.1 + r.val.1.val.2 - k₀.val := by
          simpa [e] using hs
        have heq : e.1 + e.2 = d.1 + d.2 + 1 + N := by omega
        omega⟩
      let q := s.prefixPath k₁
      let dseg := s.splitDisplacement k₁
      -- Restrict the finite geodesic twice; its maximizing-segment property persists.
      have hpmax := r.property.2
      have hsmax := p.maximizing_segments ω hpmax k₀ |>.2
      have hqmax := s.maximizing_segments ω hsmax k₁ |>.1
      have hstart : γ m = p.vertex k₀ := by
        simpa [stages, r, γ, k₀, pathAtVertex] using
          (finiteWitnessDiagonal_vertex_eq ω σ htest (Nat.le_add_right m N)
            ⟨m, by
              have hr := r.val.1.property
              omega⟩).symm
      let q' : Path (γ m) dseg :=
        { vertex := q.vertex
          start := by simpa only [hstart] using q.start
          finish := by simpa only [hstart] using q.finish
          step := q.step }
      refine ⟨dseg,
        q', ?_, ?_, ?_⟩
      · exact s.splitDisplacement_length k₁
      · intro i
        have hlen : dseg.1 + dseg.2 = N := by
          simpa [dseg, k₁] using s.splitDisplacement_length k₁
        have hiN : i.val ≤ N := by
          apply Nat.le_of_lt_succ
          simpa [hlen] using i.isLt
        have hij : m + i.val ≤ m + N := by omega
        have hcoord := finiteWitnessDiagonal_vertex_eq ω σ htest hij
          ⟨m + i.val, by
            have hfi := ((stages (m + N)).levelPath (m + N) le_rfl).val.1.property
            omega⟩
        change q.vertex i = γ (m + i.val)
        have htrace : q.vertex i = p.vertex
            ⟨m + i.val, by
              have hr := r.val.1.property
              have hi := i.isLt
              omega⟩ := by
          apply congrArg p.vertex
          apply Fin.ext
          simp [s, k₀, Path.suffix]
        rw [htrace]
        simpa [stages, r, p, γ, pathAtVertex] using hcoord
      · calc
          pathWeight ω q' = pathWeight ω q := rfl
          _ = lastPassage ω (p.vertex k₀) dseg := hqmax
          _ = lastPassage ω (γ m) dseg := by
            exact congrArg (fun x => lastPassage ω x dseg) hstart.symm
  · intro k
    -- The diagonal path retains every prescribed-prefix vertex.
    change pathAtVertex ((stages k).levelPath k le_rfl).val ⟨k, by omega⟩ = σ.vertex k
    simpa [pathAtVertex] using ((stages k).levelPath k le_rfl).property.1 k
private theorem finitePrefixTest_of_extendable {u : Lattice} {d : ℕ × ℕ}
    (ω : Environment) (σ : Path u d) (h : IsExtendablePrefix ω σ) :
    ∀ n, Nonempty (GoodPrefixPath ω σ n) := by
  obtain ⟨π, hπ, hprefix⟩ := h
  change GeodesicGeometry.IsSemiInfiniteGeodesic ω u π at hπ
  rcases hπ with ⟨hstart, hup, hmax⟩
  intro n
  let N := d.1 + d.2 + 1 + n
  obtain ⟨d', p, hlength, htrace, hweight⟩ := hmax 0 N (by dsimp [N]; omega)
  let hp : Path u d' := hstart ▸ p
  have hvertex (i : Fin (d'.1 + d'.2 + 1)) : hp.vertex i = p.vertex i := by
    dsimp [hp]
    cases hstart
    rfl
  let q : PathAt u N := ⟨⟨d', by simpa [N] using hlength⟩, hp⟩
  refine ⟨⟨q, ?_, ?_⟩⟩
  · intro i
    have hi : i.val < d'.1 + d'.2 + 1 := by
      have hlen := hlength
      dsimp [N] at hlen
      omega
    calc
      hp.vertex ⟨i.val, hi⟩ = p.vertex ⟨i.val, hi⟩ := hvertex _
      _ = π i.val := by simpa only [Nat.zero_add] using htrace ⟨i.val, hi⟩
      _ = σ.vertex i := hprefix i
  · calc
      pathWeight ω hp = pathWeight ω p := by
        unfold pathWeight
        apply Finset.sum_congr rfl
        intro i _
        exact congrArg ω (hvertex i.castSucc)
      _ = lastPassage ω u d' := by simpa [hstart] using hweight
private theorem extendable_prefix_iff_finitePrefixTests {u : Lattice} {d : ℕ × ℕ}
    (ω : Environment) (σ : Path u d) :
    IsExtendablePrefix ω σ ↔ ∀ n, Nonempty (GoodPrefixPath ω σ n) := by
  constructor
  · exact finitePrefixTest_of_extendable ω σ
  · exact extendable_of_finitePrefixTests ω σ
-- Each finite test compares one of finitely many path weights with its passage maximum.
/-- Lemma 6.2(b): the extendability domain is a countable intersection of finite path tests. -/
theorem measurableSet_extendableEnvironments {u : Lattice} {d : ℕ × ℕ}
    (σ : Path u d) : MeasurableSet (extendableEnvironments σ) := by
  classical
  have htests : extendableEnvironments σ =
      ⋂ n, {ω : WeightEnvironment | Nonempty (GoodPrefixPath ω σ n)} := by
    ext ω
    simp only [extendableEnvironments, Set.mem_ofPred_eq, Set.mem_iInter]
    exact extendable_prefix_iff_finitePrefixTests ω σ
  rw [htests]
  exact MeasurableSet.iInter fun n => measurableSet_finitePrefixTest σ n
end LPP.NoThreeGeodesics
