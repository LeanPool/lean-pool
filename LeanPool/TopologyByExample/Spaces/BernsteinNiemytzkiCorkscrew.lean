/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.NiemytzkiPlane
public import LeanPool.TopologyByExample.Theorems.DoubleJonesConnected
public import LeanPool.TopologyByExample.Theorems.UpperPlaneMetacompactExamples
public import LeanPool.TopologyByExample.Theorems.BernsteinRecursion
public import LeanPool.TopologyByExample.Theorems.CardinalityBounds
public import Mathlib.Analysis.Real.Cardinality

/-!
# The Bernstein–Niemytzki corkscrew and its deleted variant

We partition the real line into a Bernstein set `B` and its complement `Bᶜ` such that every
countable intersection of dense open subsets of `ℝ` meets both `B` and `Bᶜ` in a dense subset
of `ℝ`. Applying the double Jones construction to the Niemytzki plane with alternating gluing
loci `H = axisPt '' B` and `K = axisPt '' Bᶜ` produces two regular, locally arc-connected,
arc-connected, countably metacompact spaces that fail to be completely regular:

* `TopologyByExample.BernsteinNiemytzkiCorkscrew.Space` (with both ideal ends): every continuous
  real-valued function takes the same value at both ends, so the space is not functionally
  Hausdorff (and not strongly connected).
* `TopologyByExample.BernsteinNiemytzkiCorkscrew.Deleted` (with the lower ideal end removed):
  every pair of distinct points is separated by a continuous `[0, 1]`-valued function, so the
  space is functionally Hausdorff, yet it remains non-completely-regular.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set Filter Topology TopologicalSpace Cardinal
open scoped unitInterval

namespace TopologyByExample.BernsteinNiemytzkiCorkscrew

/-! ### A comeagre-dense Bernstein partition of `ℝ` -/

/-- A dense open subset of `ℝ`. -/
abbrev DenseOpen := {S : Set ℝ // IsOpen S ∧ Dense S}

/-- A target set for the Bernstein recursion: a countable intersection of dense open sets
restricted to a nonempty rational open interval. -/
abbrev Target := (ℕ → DenseOpen) × {p : ℚ × ℚ // p.1 < p.2}

/-- The subset of `ℝ` specified by a target: a countable intersection of dense open sets
intersected with a rational open interval. -/
def targetSet (t : Target) : Set ℝ :=
  (⋂ k : ℕ, (t.1 k).val) ∩ Ioo (t.2.val.1 : ℝ) (t.2.val.2 : ℝ)

private theorem split_interval {S : Set ℝ} (hSo : IsOpen S) (hSd : Dense S)
    {a b : ℝ} (hab : a < b) :
    ∃ l₁ r₁ l₂ r₂ : ℝ, a < l₁ ∧ l₁ < r₁ ∧ r₁ < l₂ ∧ l₂ < r₂ ∧ r₂ < b ∧
      Icc l₁ r₁ ⊆ S ∧ Icc l₂ r₂ ⊆ S := by
  let m : ℝ := (a + b) / 2
  have ham : a < m := by dsimp only [m]; linarith
  have hmb : m < b := by dsimp only [m]; linarith
  obtain ⟨x₁, hx₁I, hx₁S⟩ :=
    hSd.inter_open_nonempty (Ioo a m) isOpen_Ioo ⟨(a + m) / 2, by linarith, by linarith⟩
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.mp (hSo.inter isOpen_Ioo) x₁ ⟨hx₁S, hx₁I⟩
  obtain ⟨x₂, hx₂I, hx₂S⟩ :=
    hSd.inter_open_nonempty (Ioo m b) isOpen_Ioo ⟨(m + b) / 2, by linarith, by linarith⟩
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.isOpen_iff.mp (hSo.inter isOpen_Ioo) x₂ ⟨hx₂S, hx₂I⟩
  let δ₁ := ε₁ / 2
  let δ₂ := ε₂ / 2
  have hδ₁ : 0 < δ₁ := half_pos hε₁
  have hδ₂ : 0 < δ₂ := half_pos hε₂
  have hδ₁_lt : δ₁ < ε₁ := half_lt_self hε₁
  have hδ₂_lt : δ₂ < ε₂ := half_lt_self hε₂
  have hsub₁ : Icc (x₁ - δ₁) (x₁ + δ₁) ⊆ S ∩ Ioo a m := fun y hy ↦ hball₁ (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  have hsub₂ : Icc (x₂ - δ₂) (x₂ + δ₂) ⊆ S ∩ Ioo m b := fun y hy ↦ hball₂ (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  have h1l := (hsub₁ ⟨le_rfl, by linarith⟩).2
  have h1r := (hsub₁ ⟨by linarith, le_rfl⟩).2
  have h2l := (hsub₂ ⟨le_rfl, by linarith⟩).2
  have h2r := (hsub₂ ⟨by linarith, le_rfl⟩).2
  refine ⟨x₁ - δ₁, x₁ + δ₁, x₂ - δ₂, x₂ + δ₂, h1l.1, by linarith,
    h1r.2.trans h2l.1, by linarith, h2r.2,
    fun y hy ↦ (hsub₁ hy).1, fun y hy ↦ (hsub₂ hy).1⟩

private def treeNext (S : DenseOpen) (p : {p : ℝ × ℝ // p.1 < p.2}) (b : Bool) :
    {p : ℝ × ℝ // p.1 < p.2} :=
  let h := split_interval S.property.1 S.property.2 p.property
  if b then ⟨(h.choose_spec.choose_spec.choose, h.choose_spec.choose_spec.choose_spec.choose),
    h.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1⟩
  else ⟨(h.choose, h.choose_spec.choose),
    h.choose_spec.choose_spec.choose_spec.choose_spec.2.1⟩

private theorem treeNext_spec (S : DenseOpen) (p : {p : ℝ × ℝ // p.1 < p.2}) :
    p.val.1 < (treeNext S p false).val.1 ∧
    (treeNext S p false).val.1 < (treeNext S p false).val.2 ∧
    (treeNext S p false).val.2 < (treeNext S p true).val.1 ∧
    (treeNext S p true).val.1 < (treeNext S p true).val.2 ∧
    (treeNext S p true).val.2 < p.val.2 ∧
    Icc (treeNext S p false).val.1 (treeNext S p false).val.2 ⊆ S.val ∧
    Icc (treeNext S p true).val.1 (treeNext S p true).val.2 ⊆ S.val := by
  dsimp only [treeNext]
  exact (split_interval S.property.1 S.property.2 p.property).choose_spec.choose_spec
    |>.choose_spec.choose_spec

private def treeStep (U : ℕ → DenseOpen) (a b : ℝ) (hab : a < b) :
    (n : ℕ) → (Fin n → Bool) → {p : ℝ × ℝ // p.1 < p.2}
  | 0, _ => ⟨(a, b), hab⟩
  | n + 1, f => treeNext (U n) (treeStep U a b hab n (Fin.init f)) (f (Fin.last n))

/-- Every target set has cardinality continuum. -/
theorem cardinal_targetSet (t : Target) : #(targetSet t) = continuum := by
  apply le_antisymm
  · rw [← Cardinal.mk_real]
    exact mk_subtype_le _
  · let a : ℝ := t.2.val.1
    let b : ℝ := t.2.val.2
    have hab : a < b := by dsimp only [a, b]; exact_mod_cast t.2.property
    let cell := treeStep t.1 a b hab
    let left (α : ℕ → Bool) (n : ℕ) : ℝ := (cell n (fun i ↦ α i)).val.1
    let right (α : ℕ → Bool) (n : ℕ) : ℝ := (cell n (fun i ↦ α i)).val.2
    have hstep (α : ℕ → Bool) (n : ℕ) :
        left α n < left α (n + 1) ∧ left α (n + 1) < right α (n + 1) ∧
        right α (n + 1) < right α n ∧
        Icc (left α (n + 1)) (right α (n + 1)) ⊆ (t.1 n).val := by
      have hinit : Fin.init (fun i : Fin (n + 1) ↦ α i) = fun i : Fin n ↦ α i := by
        ext i; simp [Fin.init]
      have hrec : cell (n + 1) (fun i ↦ α i) = treeNext (t.1 n) (cell n (fun i ↦ α i)) (α n) := by
        change treeNext (t.1 n) (cell n (Fin.init (fun i ↦ α i))) (α (Fin.last n)) = _
        rw [hinit, Fin.val_last]
      obtain ⟨h1, h2, h3, h4, h5, hsub1, hsub2⟩ := treeNext_spec (t.1 n) (cell n (fun i ↦ α i))
      dsimp only [left, right]
      rw [hrec]
      cases hα : α n
      · exact ⟨h1, h2, h3.trans (h4.trans h5), hsub1⟩
      · exact ⟨h1.trans (h2.trans h3), h4, h5, hsub2⟩
    have hL_mono (α : ℕ → Bool) : StrictMono (left α) :=
      strictMono_nat_of_lt_succ fun n ↦ (hstep α n).1
    have hR_anti (α : ℕ → Bool) : StrictAnti (right α) :=
      strictAnti_nat_of_succ_lt fun n ↦ (hstep α n).2.2.1
    have hLR (α : ℕ → Bool) (n m : ℕ) : left α n ≤ right α m := by
      let k := max n m + 1
      have h1 : left α n ≤ left α k := (hL_mono α).monotone (Nat.le_succ_of_le (le_max_left n m))
      have h2 : left α k < right α k := (hstep α (max n m)).2.1
      have h3 : right α k ≤ right α m :=
        (hR_anti α).antitone (Nat.le_succ_of_le (le_max_right n m))
      linarith
    let pt (α : ℕ → Bool) : ℝ := ⨆ n, left α n
    have hbdd (α : ℕ → Bool) : BddAbove (range (left α)) :=
      ⟨right α 0, by rintro _ ⟨n, rfl⟩; exact hLR α n 0⟩
    have hpt_mem_Icc (α : ℕ → Bool) (m : ℕ) : pt α ∈ Icc (left α m) (right α m) :=
      ⟨le_ciSup (hbdd α) m, ciSup_le fun n ↦ hLR α n m⟩
    have hpt_mem (α : ℕ → Bool) : pt α ∈ targetSet t := by
      refine ⟨mem_iInter.mpr fun k ↦ (hstep α k).2.2.2 (hpt_mem_Icc α (k + 1)), ?_, ?_⟩
      · have h0 : left α 0 = a := rfl
        have h1 := (hstep α 0).1
        have h2 := (hpt_mem_Icc α 1).1
        linarith
      · have h0 : right α 0 = b := rfl
        have h1 := (hstep α 0).2.2.1
        have h2 := (hpt_mem_Icc α 1).2
        linarith
    have hpt_inj : Function.Injective pt := by
      classical
      intro α β hαβ
      by_contra hne
      have hex : ∃ n, α n ≠ β n := by
        by_contra hall
        exact hne (funext fun n ↦ by_contra fun h ↦ hall ⟨n, h⟩)
      let n := Nat.find hex
      have hn_ne : α n ≠ β n := Nat.find_spec hex
      have hn_eq : ∀ i : Fin n, α i = β i := fun i ↦
        by_contra fun h ↦ Nat.find_min hex i.isLt h
      have hinit_eq : (fun i : Fin n ↦ α i) = fun i : Fin n ↦ β i := funext hn_eq
      have hrecA : cell (n + 1) (fun i ↦ α i) =
          treeNext (t.1 n) (cell n (fun i ↦ α i)) (α n) := by
        change treeNext (t.1 n) (cell n (Fin.init (fun i ↦ α i))) (α (Fin.last n)) = _
        have hinit : Fin.init (fun i : Fin (n + 1) ↦ α i) = fun i : Fin n ↦ α i := by
          ext i; simp [Fin.init]
        rw [hinit, Fin.val_last]
      have hrecB : cell (n + 1) (fun i ↦ β i) =
          treeNext (t.1 n) (cell n (fun i ↦ α i)) (β n) := by
        change treeNext (t.1 n) (cell n (Fin.init (fun i ↦ β i))) (β (Fin.last n)) = _
        have hinit : Fin.init (fun i : Fin (n + 1) ↦ β i) = fun i : Fin n ↦ α i := by
          ext i; simp [Fin.init, hn_eq i]
        rw [hinit, Fin.val_last]
      have hgap := (treeNext_spec (t.1 n) (cell n (fun i ↦ α i))).2.2.1
      have pA := hpt_mem_Icc α (n + 1)
      have pB := hpt_mem_Icc β (n + 1)
      cases hαn : α n <;> cases hβn : β n
      · exact hn_ne (hαn.trans hβn.symm)
      · have hrA : right α (n + 1) = (treeNext (t.1 n) (cell n (fun i ↦ α i)) false).val.2 := by
          change (cell (n + 1) (fun i ↦ α i)).val.2 = _; rw [hrecA, hαn]
        have hlB : left β (n + 1) = (treeNext (t.1 n) (cell n (fun i ↦ α i)) true).val.1 := by
          change (cell (n + 1) (fun i ↦ β i)).val.1 = _; rw [hrecB, hβn]
        linarith [pA.2, pB.1, hαβ, hgap, hrA, hlB]
      · have hlA : left α (n + 1) = (treeNext (t.1 n) (cell n (fun i ↦ α i)) true).val.1 := by
          change (cell (n + 1) (fun i ↦ α i)).val.1 = _; rw [hrecA, hαn]
        have hrB : right β (n + 1) = (treeNext (t.1 n) (cell n (fun i ↦ α i)) false).val.2 := by
          change (cell (n + 1) (fun i ↦ β i)).val.2 = _; rw [hrecB, hβn]
        linarith [pA.1, pB.2, hαβ, hgap, hlA, hrB]
      · exact hn_ne (hαn.trans hβn.symm)
    have hcard : #(ℕ → Bool) = continuum := by
      simp only [mk_arrow, mk_bool, mk_nat, lift_ofNat, lift_aleph0, two_power_aleph0]
    rw [← hcard]
    exact mk_le_of_injective (f := fun α ↦ (⟨pt α, hpt_mem α⟩ : targetSet t))
      fun α β h ↦ hpt_inj (congrArg Subtype.val h)

private theorem cardinal_denseOpen_le : #DenseOpen ≤ continuum := by
  obtain ⟨B, hBc, -, hBb⟩ := TopologicalSpace.exists_countable_basis ℝ
  let φ (S : DenseOpen) : Set B := {b : B | b.val ⊆ S.val}
  have hopen_eq (S : DenseOpen) : S.val = ⋃₀ {U | U ∈ B ∧ U ⊆ S.val} := by
    obtain ⟨S₁, hS₁B, hS₁⟩ := hBb.open_eq_sUnion S.property.1
    ext x
    constructor
    · intro hx
      rw [hS₁] at hx
      obtain ⟨U, hUS₁, hxU⟩ := hx
      exact ⟨U, ⟨hS₁B hUS₁, hS₁.symm ▸ subset_sUnion_of_mem hUS₁⟩, hxU⟩
    · rintro ⟨U, ⟨-, hUS⟩, hxU⟩
      exact hUS hxU
  have hφ : Function.Injective φ := by
    intro S T hST
    apply Subtype.ext
    rw [hopen_eq S, hopen_eq T]
    congr 1
    ext U
    constructor
    · rintro ⟨hUB, hUS⟩
      have hmem : (⟨U, hUB⟩ : B) ∈ φ T := hST ▸ hUS
      exact ⟨hUB, hmem⟩
    · rintro ⟨hUB, hUT⟩
      have hmem : (⟨U, hUB⟩ : B) ∈ φ S := hST.symm ▸ hUT
      exact ⟨hUB, hmem⟩
  calc #DenseOpen ≤ #(Set B) := mk_le_of_injective hφ
    _ = 2 ^ #B := mk_set
    _ ≤ 2 ^ ℵ₀ := power_le_power_left two_ne_zero (le_aleph0_iff_set_countable.mpr hBc)
    _ = continuum := two_power_aleph0

/-- There are at most continuum many recursion targets. -/
theorem cardinal_target_le : #Target ≤ continuum := by
  have h1 : #(ℕ → DenseOpen) ≤ continuum := by
    calc #(ℕ → DenseOpen) = #DenseOpen ^ ℵ₀ := by simp
      _ ≤ continuum ^ ℵ₀ := power_le_power_right cardinal_denseOpen_le
      _ = continuum := by
        rw [← two_power_aleph0, ← power_mul, aleph0_mul_aleph0]
  have h2 : #{p : ℚ × ℚ // p.1 < p.2} ≤ continuum :=
    (mk_subtype_le _).trans ((mk_le_aleph0 (α := ℚ × ℚ)).trans aleph0_le_continuum)
  rw [mk_prod]
  simpa only [lift_id] using (mul_le_mul' h1 h2).trans (by rw [continuum_mul_self])

/-- An enumeration of all recursion targets by the initial ordinal of cardinality continuum. -/
def targetEnum : BernsteinRecursion.Index → Target := by
  haveI : Nonempty Target :=
    ⟨(fun _ ↦ ⟨univ, isOpen_univ, dense_univ⟩, ⟨(0, 1), zero_lt_one⟩)⟩
  have hle : #Target ≤ #BernsteinRecursion.Index := by
    rw [BernsteinRecursion.cardinal_index]
    exact cardinal_target_le
  exact Function.invFun hle.some

private theorem targetEnum_surjective : Function.Surjective targetEnum := by
  have : Nonempty Target :=
    ⟨(fun _ ↦ ⟨univ, isOpen_univ, dense_univ⟩, ⟨(0, 1), zero_lt_one⟩)⟩
  have hle : #Target ≤ #BernsteinRecursion.Index := by
    rw [BernsteinRecursion.cardinal_index]
    exact cardinal_target_le
  exact Function.invFun_surjective hle.some.injective

/-- The Bernstein subset of `ℝ` constructed by transfinite recursion so that every countable
intersection of dense open subsets of `ℝ` meets both `bernstein` and `bernsteinᶜ` densely. -/
def bernstein : Set ℝ :=
  range fun a ↦
    (BernsteinRecursion.pairs (fun a ↦ targetSet (targetEnum a))
      (fun a ↦ cardinal_targetSet (targetEnum a)) a).1

/-- Every countable intersection of dense open subsets of `ℝ` meets `bernstein` densely. -/
theorem dense_inter_bernstein {U : ℕ → Set ℝ} (hU : ∀ k, IsOpen (U k) ∧ Dense (U k)) :
    Dense ((⋂ k, U k) ∩ bernstein) := by
  refine dense_iff_inter_open.mpr fun V hVo ⟨x, hxV⟩ ↦ ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hVo x hxV
  obtain ⟨p, hxp, hpx⟩ := exists_rat_btwn (show x - ε < x by linarith)
  obtain ⟨q, hxq, hqx⟩ := exists_rat_btwn (show x < x + ε by linarith)
  let t : Target := (fun k ↦ ⟨U k, hU k⟩, ⟨(p, q), by exact_mod_cast hpx.trans hxq⟩)
  obtain ⟨a, ha⟩ := targetEnum_surjective t
  let C : BernsteinRecursion.Index → Set ℝ := fun b ↦ targetSet (targetEnum b)
  let hC : ∀ b, #(C b) = continuum := fun b ↦ cardinal_targetSet (targetEnum b)
  let y := (BernsteinRecursion.pairs C hC a).1
  have hyT : y ∈ targetSet t := by
    have hmem : y ∈ C a := (BernsteinRecursion.pairs_spec C hC a).1
    simpa only [C, ha] using hmem
  have hyV : y ∈ V := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hyT.2.1], by linarith [hyT.2.2]⟩)
  exact ⟨y, hyV, hyT.1, ⟨a, rfl⟩⟩

/-- Every countable intersection of dense open subsets of `ℝ` meets `bernsteinᶜ` densely. -/
theorem dense_inter_compl_bernstein {U : ℕ → Set ℝ} (hU : ∀ k, IsOpen (U k) ∧ Dense (U k)) :
    Dense ((⋂ k, U k) ∩ bernsteinᶜ) := by
  refine dense_iff_inter_open.mpr fun V hVo ⟨x, hxV⟩ ↦ ?_
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hVo x hxV
  obtain ⟨p, hxp, hpx⟩ := exists_rat_btwn (show x - ε < x by linarith)
  obtain ⟨q, hxq, hqx⟩ := exists_rat_btwn (show x < x + ε by linarith)
  let t : Target := (fun k ↦ ⟨U k, hU k⟩, ⟨(p, q), by exact_mod_cast hpx.trans hxq⟩)
  obtain ⟨a, ha⟩ := targetEnum_surjective t
  let C : BernsteinRecursion.Index → Set ℝ := fun b ↦ targetSet (targetEnum b)
  let hC : ∀ b, #(C b) = continuum := fun b ↦ cardinal_targetSet (targetEnum b)
  let y := (BernsteinRecursion.pairs C hC a).2
  have hyT : y ∈ targetSet t := by
    have hmem : y ∈ C a := (BernsteinRecursion.pairs_spec C hC a).2.1
    simpa only [C, ha] using hmem
  have hyC : y ∈ bernsteinᶜ :=
    disjoint_right.mp (BernsteinRecursion.disjoint_ranges C hC) ⟨a, rfl⟩
  have hyV : y ∈ V := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hyT.2.1], by linarith [hyT.2.2]⟩)
  exact ⟨y, hyV, hyT.1, hyC⟩

/-- The Bernstein set is nonempty. -/
theorem bernstein_nonempty : bernstein.Nonempty := by
  obtain ⟨x, -, hx⟩ := (dense_inter_bernstein (U := fun _ ↦ univ)
    (fun _ ↦ ⟨isOpen_univ, dense_univ⟩)).nonempty
  exact ⟨x, hx⟩

/-- The complement of the Bernstein set is nonempty. -/
theorem compl_bernstein_nonempty : bernsteinᶜ.Nonempty := by
  obtain ⟨x, -, hx⟩ := (dense_inter_compl_bernstein (U := fun _ ↦ univ)
    (fun _ ↦ ⟨isOpen_univ, dense_univ⟩)).nonempty
  exact ⟨x, hx⟩

/-! ### Niemytzki Baire propagation -/

/-- If a continuous real function on the Niemytzki plane is bounded above by `a` on a
Euclidean-dense subset of the `x`-axis, then the set of axis points where it stays at most `a`
contains a countable intersection of dense open subsets of `ℝ`. -/
theorem exists_dense_open_iInter_le (g : C(Niemytzki, ℝ)) (a : ℝ) {S : Set ℝ} (hS : Dense S)
    (hSa : ∀ x ∈ S, g (Niemytzki.axisPt x) ≤ a) :
    ∃ U : ℕ → Set ℝ, (∀ k, IsOpen (U k) ∧ Dense (U k)) ∧
      (⋂ k, U k) ⊆ {x : ℝ | g (Niemytzki.axisPt x) ≤ a} := by
  let E (m k : ℕ) : Set ℝ :=
    {x : ℝ | ∀ p ∈ Niemytzki.disc x (1 / ((k : ℝ) + 1)), a + 1 / ((m : ℝ) + 1) < g p}
  have hcover : ∀ x : ℝ, a < g (Niemytzki.axisPt x) → ∃ m k, x ∈ E m k := by
    intro x hx
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
    have hga : a + 1 / ((m : ℝ) + 1) < g (Niemytzki.axisPt x) := by linarith
    have hnhds : g ⁻¹' Ioi (a + 1 / ((m : ℝ) + 1)) ∈ 𝓝 (Niemytzki.axisPt x) :=
      (isOpen_Ioi.preimage g.continuous).mem_nhds hga
    obtain ⟨r, hr, hrsub⟩ := (Niemytzki.hasBasis_nhds_axisPt x).mem_iff.mp hnhds
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr
    refine ⟨m, k, fun p hp ↦ hrsub (Or.inr (Niemytzki.disc_mono hk.le hp))⟩
  have hdense (m k : ℕ) : Dense (closure (E m k))ᶜ := by
    rw [← interior_eq_empty_iff_dense_compl]
    apply eq_empty_of_forall_notMem
    intro x₀ hx₀
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
    let u := x₀ - ε
    let v := x₀ + ε
    have huv_sub : Ioo u v ⊆ closure (E m k) := by
      intro x hx
      refine interior_subset (hball ?_)
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1, show u = x₀ - ε from rfl],
        by linarith [hx.2, show v = x₀ + ε from rfl]⟩
    let u' := (2 * u + v) / 3
    let v' := (u + 2 * v) / 3
    have hu_lt : u < u' := by dsimp only [u', u, v]; linarith
    have hv_lt : v' < v := by dsimp only [v', u, v]; linarith
    have hu'v' : u' < v' := by dsimp only [u', v', u, v]; linarith
    let r : ℝ := 1 / ((k : ℝ) + 1)
    have hr : 0 < r := by dsimp only [r]; positivity
    have hstrip : ∀ p : Niemytzki, p.toPlane.1 ∈ Ioo u' v' →
        0 < p.toPlane.2 → p.toPlane.2 < r → a + 1 / ((m : ℝ) + 1) < g p := by
      intro p hpx hpy0 hpyr
      have hpx_uv : p.toPlane.1 ∈ Ioo u v :=
        ⟨hu_lt.trans hpx.1, hpx.2.trans hv_lt⟩
      let δ := min (min (p.toPlane.1 - u) (v - p.toPlane.1)) (min 1 (r * p.toPlane.2 / 2))
      have hδ : 0 < δ := lt_min (lt_min (sub_pos.mpr hpx_uv.1) (sub_pos.mpr hpx_uv.2))
        (lt_min zero_lt_one (by positivity))
      obtain ⟨x, hxE, hxd⟩ := Metric.mem_closure_iff.mp (huv_sub hpx_uv) δ hδ
      rw [Real.dist_eq] at hxd
      have habs1 : |p.toPlane.1 - x| ≤ 1 :=
        hxd.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      have habs2 : |p.toPlane.1 - x| < r * p.toPlane.2 / 2 :=
        hxd.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hsq : (p.toPlane.1 - x) ^ 2 < r * p.toPlane.2 := by
        rw [← sq_abs]
        have hnn : 0 ≤ |p.toPlane.1 - x| := abs_nonneg _
        nlinarith [mul_le_mul_of_nonneg_left habs1 hnn]
      have hdisc : p ∈ Niemytzki.disc x r := by
        change (p.toPlane.1 - x) ^ 2 + p.toPlane.2 ^ 2 < 2 * r * p.toPlane.2
        nlinarith
      exact hxE p hdisc
    obtain ⟨s, hsI, hsS⟩ := hS.inter_open_nonempty (Ioo u' v') isOpen_Ioo
      ⟨(u' + v') / 2, by linarith, by linarith⟩
    have hgs : g (Niemytzki.axisPt s) < a + 1 / ((m : ℝ) + 1) := by
      have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith [hSa s hsS]
    have hnhds : g ⁻¹' Iio (a + 1 / ((m : ℝ) + 1)) ∈ 𝓝 (Niemytzki.axisPt s) :=
      (isOpen_Iio.preimage g.continuous).mem_nhds hgs
    obtain ⟨ρ, hρ, hρsub⟩ := (Niemytzki.hasBasis_nhds_axisPt s).mem_iff.mp hnhds
    let t := min (r / 2) ρ
    have ht0 : 0 < t := lt_min (half_pos hr) hρ
    have htr : t < r := (min_le_left _ _).trans_lt (half_lt_self hr)
    have ht2ρ : t < 2 * ρ := (min_le_right _ _).trans_lt (by linarith)
    let p := Niemytzki.ofPlane (s, t)
    have hgt : a + 1 / ((m : ℝ) + 1) < g p := by
      apply hstrip p
      · simpa [p, Niemytzki.toPlane_ofPlane (q := (s, t)) ht0.le] using hsI
      · simpa [p, Niemytzki.toPlane_ofPlane (q := (s, t)) ht0.le] using ht0
      · simpa [p, Niemytzki.toPlane_ofPlane (q := (s, t)) ht0.le] using htr
    have hlt : g p < a + 1 / ((m : ℝ) + 1) :=
      hρsub (Or.inr (Niemytzki.ofPlane_mem_disc ht0 ht2ρ))
    linarith
  refine ⟨fun n ↦ (closure (E (Nat.unpair n).1 (Nat.unpair n).2))ᶜ,
    fun n ↦ ⟨isClosed_closure.isOpen_compl, hdense _ _⟩, fun x hx ↦ ?_⟩
  by_contra hlt
  have hgt : a < g (Niemytzki.axisPt x) := not_le.mp hlt
  obtain ⟨m, k, hmk⟩ := hcover x hgt
  have hmem := mem_iInter.mp hx (Nat.pair m k)
  rw [Nat.unpair_pair] at hmem
  exact hmem (subset_closure hmk)

/-! ### The corkscrew and deleted corkscrew -/

/-- The `x`-axis embedding into the Niemytzki plane is injective. -/
theorem axisPt_injective : Function.Injective Niemytzki.axisPt := fun x y h ↦ by
  have := congrArg (fun p ↦ p.toPlane.1) h
  simpa using this

/-- Every subset of the `x`-axis is closed in the Niemytzki plane. -/
theorem isClosed_axisPt_image (A : Set ℝ) : IsClosed (Niemytzki.axisPt '' A) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro p hp
  by_cases h : p.toPlane.2 = 0
  · obtain ⟨x, rfl⟩ : ∃ x, p = Niemytzki.axisPt x := ⟨_, Niemytzki.eq_axisPt h⟩
    refine mem_of_superset ((Niemytzki.hasBasis_nhds_axisPt x).mem_of_mem one_pos) ?_
    rintro q (rfl | hq) ⟨y, hyA, hyq⟩
    · exact hp ⟨y, hyA, hyq⟩
    · exact Niemytzki.notMem_disc_of_mem_axis (hyq ▸ (by simp [Niemytzki.axis])) hq
  · refine mem_of_superset (Niemytzki.isOpen_compl_axis.mem_nhds h) ?_
    rintro q hq ⟨y, -, rfl⟩
    exact hq (by simp [Niemytzki.axis])

/-- The alternating gluing data on the Niemytzki plane: even-to-odd levels glue along the
Bernstein part `H` of the `x`-axis and odd-to-even levels glue along its complement `K`. -/
def gluing : DoubleJones.Data Niemytzki where
  H := Niemytzki.axisPt '' bernstein
  K := Niemytzki.axisPt '' bernsteinᶜ
  closedH := isClosed_axisPt_image bernstein
  closedK := isClosed_axisPt_image bernsteinᶜ
  disjoint := disjoint_left.mpr fun _ ⟨_, hx, hpx⟩ ⟨_, hy, hpy⟩ ↦
    hy (axisPt_injective (hpy.trans hpx.symm) ▸ hx)

private theorem gluing_H_nonempty : gluing.H.Nonempty := bernstein_nonempty.image _

private theorem gluing_K_nonempty : gluing.K.Nonempty := compl_bernstein_nonempty.image _

/-- The Bernstein–Niemytzki corkscrew (with both ideal ends). -/
abbrev Space := DoubleJones.Space gluing

/-- The deleted Bernstein–Niemytzki corkscrew (with the lower ideal end removed). -/
abbrev Deleted := DoubleJones.Data.DeletedSpace gluing

instance : Nontrivial Space := ⟨⟨.neg, .pos, by intro h; cases h⟩⟩

instance : Nontrivial Deleted :=
  ⟨⟨DoubleJones.Data.DeletedSpace.pos gluing,
    DoubleJones.Data.DeletedSpace.chart gluing 0 (Niemytzki.axisPt 0),
    fun h ↦ by cases congrArg Subtype.val h⟩⟩

/-! ### Ideal end coincidence and separation properties -/

private theorem ideal_values_le (f : C(Space, ℝ)) : f .pos ≤ f .neg := by
  by_contra hlt
  have hgt : f .neg < f .pos := not_le.mp hlt
  let c : ℝ := (f .neg + f .pos) / 2
  have hneg : f .neg < c := by dsimp only [c]; linarith
  have hpos : c < f .pos := by dsimp only [c]; linarith
  obtain ⟨N₁, hN₁⟩ := (gluing.isOpen_iff.mp (isOpen_Iio.preimage f.continuous)).2.1 hneg
  obtain ⟨N₂, hN₂⟩ := (gluing.isOpen_iff.mp (isOpen_Ioi.preimage f.continuous)).2.2 hpos
  have hind : ∀ k : ℕ, ∃ U : ℕ → Set ℝ, (∀ j, IsOpen (U j) ∧ Dense (U j)) ∧
      (⋂ j, U j) ⊆ {x : ℝ | f (gluing.chart (N₁ + k) (Niemytzki.axisPt x)) ≤ c} := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun _ ↦ univ, fun _ ↦ ⟨isOpen_univ, dense_univ⟩, fun x _ ↦ ?_⟩
      simpa using (hN₁ N₁ le_rfl (Niemytzki.axisPt x)).le
    | succ k ih =>
      obtain ⟨U, hU, hUsub⟩ := ih
      let g : C(Niemytzki, ℝ) :=
        ⟨fun p ↦ f (gluing.chart (N₁ + ((k + 1 : ℕ) : ℤ)) p),
          f.continuous.comp (gluing.continuous_chart _)⟩
      have hsucc : N₁ + ((k + 1 : ℕ) : ℤ) = (N₁ + k) + 1 := by omega
      by_cases hp : (N₁ + (k : ℤ)) % 2 = 0
      · refine exists_dense_open_iInter_le g c (dense_inter_bernstein hU) fun x ⟨hxU, hxB⟩ ↦ ?_
        change f (gluing.chart (N₁ + ((k + 1 : ℕ) : ℤ)) (Niemytzki.axisPt x)) ≤ c
        rw [hsucc, ← gluing.chart_add_one_of_even hp ⟨x, hxB, rfl⟩]
        exact hUsub hxU
      · refine exists_dense_open_iInter_le g c (dense_inter_compl_bernstein hU)
          fun x ⟨hxU, hxB⟩ ↦ ?_
        change f (gluing.chart (N₁ + ((k + 1 : ℕ) : ℤ)) (Niemytzki.axisPt x)) ≤ c
        rw [hsucc, ← gluing.chart_add_one_of_odd hp ⟨x, hxB, rfl⟩]
        exact hUsub hxU
  let k : ℕ := Int.toNat (N₂ - N₁)
  have hk : N₂ ≤ N₁ + k := by omega
  obtain ⟨U, hU, hUsub⟩ := hind k
  obtain ⟨x, hxU, -⟩ := (dense_inter_bernstein hU).nonempty
  have hle : f (gluing.chart (N₁ + k) (Niemytzki.axisPt x)) ≤ c := hUsub hxU
  have hgt2 : c < f (gluing.chart (N₁ + k) (Niemytzki.axisPt x)) := hN₂ _ hk _
  linarith

/-- Every continuous real-valued function on the Bernstein–Niemytzki corkscrew takes the same
value at both ideal ends. -/
theorem ideal_values_eq (f : C(Space, ℝ)) : f .neg = f .pos := by
  have h1 := ideal_values_le f
  have h2 := ideal_values_le ⟨fun x ↦ -f x, f.continuous.neg⟩
  change -f .pos ≤ -f .neg at h2
  linarith

/-- Every continuous `[0, 1]`-valued function on the Bernstein–Niemytzki corkscrew takes the
same value at both ideal ends. -/
theorem ideal_values_eq_unitInterval (f : C(Space, unitInterval)) : f .neg = f .pos :=
  Subtype.ext (ideal_values_eq ⟨fun x ↦ (f x : ℝ), continuous_subtype_val.comp f.continuous⟩)

/-- The two ideal ends of the Bernstein–Niemytzki corkscrew cannot be separated by a continuous
real-valued function. -/
theorem not_functionallyHausdorffSpace : ¬FunctionallyHausdorffSpace Space := by
  intro h
  obtain ⟨f, hf⟩ := functionallyHausdorffSpace_iff_real.mp h .neg .pos (by intro h; cases h)
  exact hf (ideal_values_eq f)

/-- The Bernstein–Niemytzki corkscrew is not strongly connected: a continuous bump supported on
level `0` off the `x`-axis is nonconstant. -/
theorem not_stronglyConnectedSpace : ¬StronglyConnectedSpace Space := by
  intro h
  let p₀ : Niemytzki := Niemytzki.ofPlane (0, 1)
  have hp₀ : p₀ ∉ Niemytzki.axis := by
    change (Niemytzki.ofPlane (0, 1)).toPlane.2 ≠ 0
    rw [Niemytzki.toPlane_ofPlane (q := (0, 1)) zero_le_one]
    exact one_ne_zero
  obtain ⟨g, hg, hgp, hgax⟩ :=
    CompletelyRegularSpace.completely_regular p₀ Niemytzki.axis Niemytzki.isClosed_axis hp₀
  let fFun : Space → ℝ
    | .point k w => if k = 0 then (σ (g w) : ℝ) else 0
    | _ => 0
  have hf_chart (j : ℤ) (w : Niemytzki) :
      fFun (gluing.chart j w) = if j = 0 then (σ (g w) : ℝ) else 0 := by
    change (if gluing.slot j w = 0 then (σ (g w) : ℝ) else 0) = _
    by_cases hwH : w ∈ gluing.H
    · obtain ⟨x, -, rfl⟩ := hwH
      have hgw : g (Niemytzki.axisPt x) = 1 := hgax (by simp [Niemytzki.axis])
      simp [hgw]
    · by_cases hwK : w ∈ gluing.K
      · obtain ⟨x, -, rfl⟩ := hwK
        have hgw : g (Niemytzki.axisPt x) = 1 := hgax (by simp [Niemytzki.axis])
        simp [hgw]
      · simp [DoubleJones.Data.slot, hwH, hwK]
  have hf_cont : Continuous fFun := by
    refine continuous_def.mpr fun U hU ↦
      gluing.isOpen_iff.mpr ⟨fun j ↦ ?_, fun h0 ↦ ⟨-1, fun j hj w ↦ ?_⟩,
        fun h0 ↦ ⟨1, fun j hj w ↦ ?_⟩⟩
    · have hc : Continuous (fun w : Niemytzki ↦ if j = 0 then (σ (g w) : ℝ) else 0) := by
        by_cases hj : j = 0
        · simp only [hj, ↓reduceIte]
          exact continuous_subtype_val.comp (unitInterval.continuous_symm.comp hg)
        · simp only [hj, ↓reduceIte]; exact continuous_const
      have heq : fFun ∘ gluing.chart j = fun w ↦ if j = 0 then (σ (g w) : ℝ) else 0 :=
        funext (hf_chart j)
      change IsOpen ((fFun ∘ gluing.chart j) ⁻¹' U)
      rw [heq]
      exact hU.preimage hc
    · change fFun (gluing.chart j w) ∈ U
      rw [hf_chart]
      have hj' : j ≠ 0 := by omega
      simpa [hj'] using (show (0 : ℝ) ∈ U from h0)
    · change fFun (gluing.chart j w) ∈ U
      rw [hf_chart]
      have hj' : j ≠ 0 := by omega
      simpa [hj'] using (show (0 : ℝ) ∈ U from h0)
  have heq := h.apply_eq_apply ⟨fFun, hf_cont⟩ (gluing.chart 0 p₀) .pos
  change fFun (gluing.chart 0 p₀) = fFun .pos at heq
  rw [hf_chart] at heq
  simp [fFun, hgp] at heq

/-! ### Full corkscrew properties -/

/-- The Bernstein–Niemytzki corkscrew is regular. -/
theorem regularSpace : RegularSpace Space := inferInstance

/-- The Bernstein–Niemytzki corkscrew is Hausdorff. -/
theorem t2Space : T2Space Space := inferInstance

/-- The Bernstein–Niemytzki corkscrew is connected. -/
theorem connectedSpace : ConnectedSpace Space := by
  let _ : PathConnectedSpace Niemytzki := PathPreconnectedSpace.pathConnectedSpace
  exact gluing.connectedSpace gluing_H_nonempty gluing_K_nonempty

/-- The Bernstein–Niemytzki corkscrew is preconnected. -/
theorem preconnectedSpace : PreconnectedSpace Space :=
  connectedSpace.toPreconnectedSpace

/-- The Bernstein–Niemytzki corkscrew is locally connected. -/
theorem locallyConnectedSpace : LocallyConnectedSpace Space := by
  let _ : PathConnectedSpace Niemytzki := PathPreconnectedSpace.pathConnectedSpace
  exact gluing.locallyConnectedSpace gluing_H_nonempty gluing_K_nonempty

/-- The Bernstein–Niemytzki corkscrew is path connected. -/
theorem pathConnectedSpace : PathConnectedSpace Space := by
  let _ : PathConnectedSpace Niemytzki := PathPreconnectedSpace.pathConnectedSpace
  exact gluing.pathConnectedSpace gluing_H_nonempty gluing_K_nonempty

/-- The Bernstein–Niemytzki corkscrew is locally path connected. -/
theorem locallyPathConnectedSpace : LocallyPathConnectedSpace Space := by
  let _ : PathConnectedSpace Niemytzki := PathPreconnectedSpace.pathConnectedSpace
  exact gluing.locallyPathConnectedSpace gluing_H_nonempty gluing_K_nonempty

/-- The Bernstein–Niemytzki corkscrew is arc connected. -/
theorem arcConnectedSpace : ArcConnectedSpace Space := by
  let _ := pathConnectedSpace
  exact arcConnectedSpace_of_t2_pathPreconnected

/-- The Bernstein–Niemytzki corkscrew is locally arc connected. -/
theorem locallyArcConnectedSpace : LocallyArcConnectedSpace Space := by
  let _ := locallyPathConnectedSpace
  exact locallyArcConnectedSpace_of_t2_locallyPathConnected

/-- The Bernstein–Niemytzki corkscrew is countably metacompact. -/
theorem countablyMetacompactSpace : CountablyMetacompactSpace Space := by
  let _ := Niemytzki.countablyMetacompactSpace
  exact gluing.countablyMetacompactSpace

/-! ### Deleted corkscrew properties -/

namespace Deleted

/-- The deleted Bernstein–Niemytzki corkscrew is regular. -/
theorem regularSpace : RegularSpace Deleted := inferInstance

/-- The deleted Bernstein–Niemytzki corkscrew is Hausdorff. -/
theorem t2Space : T2Space Deleted := inferInstance

/-- The deleted Bernstein–Niemytzki corkscrew is functionally Hausdorff. -/
theorem functionallyHausdorffSpace : FunctionallyHausdorffSpace Deleted :=
  DoubleJones.Data.DeletedSpace.functionallyHausdorffSpace gluing

/-- The deleted Bernstein–Niemytzki corkscrew is not completely regular. -/
theorem not_completelyRegularSpace : ¬CompletelyRegularSpace Deleted :=
  DoubleJones.Data.DeletedSpace.not_completelyRegularSpace gluing ideal_values_eq_unitInterval

/-- The deleted Bernstein–Niemytzki corkscrew is connected. -/
theorem connectedSpace : ConnectedSpace Deleted := by
  let _ : PathConnectedSpace Niemytzki := PathPreconnectedSpace.pathConnectedSpace
  exact DoubleJones.Data.DeletedSpace.connectedSpace gluing gluing_H_nonempty gluing_K_nonempty

/-- The deleted Bernstein–Niemytzki corkscrew is preconnected. -/
theorem preconnectedSpace : PreconnectedSpace Deleted :=
  connectedSpace.toPreconnectedSpace

/-- The deleted Bernstein–Niemytzki corkscrew is locally connected. -/
theorem locallyConnectedSpace : LocallyConnectedSpace Deleted := by
  let _ : PathConnectedSpace Niemytzki := PathPreconnectedSpace.pathConnectedSpace
  exact DoubleJones.Data.DeletedSpace.locallyConnectedSpace gluing
    gluing_H_nonempty gluing_K_nonempty

/-- The deleted Bernstein–Niemytzki corkscrew is path connected. -/
theorem pathConnectedSpace : PathConnectedSpace Deleted := by
  let _ : PathConnectedSpace Niemytzki := PathPreconnectedSpace.pathConnectedSpace
  exact DoubleJones.Data.DeletedSpace.pathConnectedSpace gluing gluing_H_nonempty gluing_K_nonempty

/-- The deleted Bernstein–Niemytzki corkscrew is locally path connected. -/
theorem locallyPathConnectedSpace : LocallyPathConnectedSpace Deleted := by
  let _ : PathConnectedSpace Niemytzki := PathPreconnectedSpace.pathConnectedSpace
  exact DoubleJones.Data.DeletedSpace.locallyPathConnectedSpace gluing
    gluing_H_nonempty gluing_K_nonempty

/-- The deleted Bernstein–Niemytzki corkscrew is arc connected. -/
theorem arcConnectedSpace : ArcConnectedSpace Deleted := by
  let _ := pathConnectedSpace
  exact arcConnectedSpace_of_t2_pathPreconnected

/-- The deleted Bernstein–Niemytzki corkscrew is locally arc connected. -/
theorem locallyArcConnectedSpace : LocallyArcConnectedSpace Deleted := by
  let _ := locallyPathConnectedSpace
  exact locallyArcConnectedSpace_of_t2_locallyPathConnected

/-- The deleted Bernstein–Niemytzki corkscrew is countably metacompact. -/
theorem countablyMetacompactSpace : CountablyMetacompactSpace Deleted := by
  let _ := Niemytzki.countablyMetacompactSpace
  exact DoubleJones.Data.DeletedSpace.countablyMetacompactSpace gluing

end Deleted

end TopologyByExample.BernsteinNiemytzkiCorkscrew
