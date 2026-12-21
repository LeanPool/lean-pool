/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import LeanPool.OQP34.MoreParties

/-!
# Controls

Checks of the definitions, not used by the main theorems.

* The conclusions are not true for a trivial reason: the whole space, the empty set, single
  points and the local polytope are semialgebraic in exactly the sense the theorems use.
* The hypotheses can be met: `n`-party `C_q` is nonempty in the scenarios of Theorem B, and
  `C_q ⊆ C_qc` (`OQP34.multiFiniteTensorCorrelations_subset`). If a party has no outcomes
  while every party has a setting, `n`-party `C_qc` is empty, so the `Nonempty` hypotheses of
  Theorem B are needed. (If a party has no settings, the type of
  tables has a single element instead.)
* For two parties, the `n`-party `C_q` and `C_qc` of `OQP34.MoreParties` agree with PaperLib's,
  via `ρ` (`OQP34.dropParties`).
-/

@[expose] public section

noncomputable section

open CStarAlgebra ContinuousLinearMap
open scoped InnerProductSpace

namespace OQP34.Controls

open OQP34

/-! ### Semialgebraic sets of correlations exist in the same sense -/

/-- A two-party correlation table with three settings and outcomes per party. -/
abbrev Tab := BipartiteCorrelation Setting Setting Outcome Outcome

theorem univ_semialg : IsSemialgebraicBehaviorSet (Set.univ : Set Tab) := by
  unfold IsSemialgebraicBehaviorSet
  rw [Set.image_univ, (behaviorFlattenEquiv Setting Setting Outcome Outcome).surjective.range_eq]
  exact TauCeti.isSemialgebraic_univ

theorem empty_semialg : IsSemialgebraicBehaviorSet (∅ : Set Tab) := by
  unfold IsSemialgebraicBehaviorSet
  rw [Set.image_empty]
  exact TauCeti.isSemialgebraic_empty

theorem singleton_semialg (p : Tab) : IsSemialgebraicBehaviorSet ({p} : Set Tab) := by
  unfold IsSemialgebraicBehaviorSet
  rw [Set.image_singleton]
  exact TauCeti.isSemialgebraic_singleton _

/-- A deterministic table: Alice answers `f x`, Bob answers `g y`. -/
def det (k : (Setting → Outcome) × (Setting → Outcome)) : Tab :=
  fun x y a b => if k.1 x = a ∧ k.2 y = b then 1 else 0

/-- A pair of deterministic response functions, one for each party. -/
abbrev K := (Setting → Outcome) × (Setting → Outcome)

/-- The local polytope: convex combinations of the deterministic tables. -/
def LocalSet : Set Tab :=
  {p | ∃ w : K → ℝ, (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧
    p = fun x y a b => ∑ k, w k * det k x y a b}

theorem local_semialg : IsSemialgebraicBehaviorSet LocalSet := by
  classical
  have hS : TauCeti.IsSemialgebraic {w : K → ℝ | (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1} := by
    have h1 : TauCeti.IsSemialgebraic
        (⋂ k : K, {w : K → ℝ | 0 ≤ MvPolynomial.eval w (MvPolynomial.X k)}) :=
      .iInter fun k => TauCeti.isSemialgebraic_eval_nonneg _
    have h2 : TauCeti.IsSemialgebraic
        {w : K → ℝ | MvPolynomial.eval w (∑ k, MvPolynomial.X k - 1) = 0} :=
      TauCeti.isSemialgebraic_eval_eq_zero _
    convert h1.inter h2 using 1
    ext w
    simp [sub_eq_zero]
  have h := hS.image_eval (fun q : Setting × Setting × Outcome × Outcome =>
    ∑ k : K, MvPolynomial.C (det k q.1 q.2.1 q.2.2.1 q.2.2.2) * MvPolynomial.X k)
  unfold IsSemialgebraicBehaviorSet
  convert h using 1
  ext v
  constructor
  · rintro ⟨p, ⟨w, hw0, hw1, rfl⟩, rfl⟩
    exact ⟨w, ⟨hw0, hw1⟩, by funext q; simp [mul_comm]⟩
  · rintro ⟨w, ⟨hw0, hw1⟩, rfl⟩
    exact ⟨_, ⟨w, hw0, hw1, rfl⟩, by funext q; simp [mul_comm]⟩

/-- The local polytope is nonempty. -/
theorem local_nonempty : LocalSet.Nonempty := by
  classical
  refine ⟨_, fun k => if k = (fun _ => 0, fun _ => 0) then 1 else 0, fun k => ?_, ?_, rfl⟩
  · dsimp only
    split_ifs <;> norm_num
  · simp

theorem multi_univ_semialg {n : ℕ} (X A : Fin n → Type*) :
    IsSemialgebraicMultiSet (Set.univ : Set (MultiCorrelation X A)) := by
  unfold IsSemialgebraicMultiSet
  have : multiFlatten X A '' Set.univ = Set.univ := by
    rw [Set.image_univ]
    exact Set.range_eq_univ.2 fun v => ⟨fun x a => v (x, a), rfl⟩
  rw [this]
  exact TauCeti.isSemialgebraic_univ

theorem multi_empty_semialg {n : ℕ} (X A : Fin n → Type*) :
    IsSemialgebraicMultiSet (∅ : Set (MultiCorrelation X A)) := by
  unfold IsSemialgebraicMultiSet
  rw [Set.image_empty]
  exact TauCeti.isSemialgebraic_empty

/-! ### The hypotheses can be met, and `Nonempty` is needed -/

/-- `N`-party `C_q` is nonempty in the scenarios of Theorem B. -/
theorem multi_cq_nonempty {m : ℕ} {X A : Fin (m + 2) → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (X i)] [∀ i, Nonempty (A i)] :
    (MultiFiniteTensorCorrelations X A).Nonempty := by
  obtain ⟨p, hp⟩ := nonempty_finiteTensorCorrelations (X 0) (X 1) (A 0) (A 1)
  obtain ⟨q, hq, -⟩ := cq_subset_image_dropParties (fun j => Classical.arbitrary _) subset_rfl hp
  exact ⟨q, hq⟩

/-- If some party has no outcomes and every party has a setting (`x`), `N`-party `C_qc` is
empty (hence semialgebraic): the `Nonempty (A i)` hypothesis of Theorem B cannot be dropped. -/
theorem multi_cqc_empty_of_isEmpty {n : ℕ} {X A : Fin n → Type*} [∀ i, Fintype (A i)]
    (i : Fin n) [IsEmpty (A i)] (x : ∀ i, X i) :
    MultiCommutingOperatorCorrelations X A = ∅ := by
  ext p
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨H, _, _, _, E, ξ, hE, -, hξ, -⟩
  have h := (hE i).2.2 (x i)
  rw [Finset.univ_eq_empty, Finset.sum_empty] at h
  have h0 : ξ = 0 := by
    have := congrArg (fun T : H →L[ℂ] H => T ξ) h
    simpa using this.symm
  simp [h0] at hξ

/-! ### The `n`-party definitions agree with PaperLib's for two parties -/

/-- With no extra parties, `ρ` maps 2-party `MultiFiniteTensorCorrelations` INTO PaperLib's
`C_q` (the library proves the other inclusion), so the two `C_q` agree at `N = 2`. -/
theorem two_party_cq_consistency {X A : Fin (0 + 2) → Type*} [∀ i, Fintype (A i)]
    (z : (j : Fin 0) → X j.succ.succ) :
    dropParties z '' MultiFiniteTensorCorrelations X A ⊆
      FiniteTensorCorrelations (X 0) (X 1) (A 0) (A 1) := by
  rintro _ ⟨p, ⟨d, hd, E, ξ, hE, hξ, rfl⟩, rfl⟩
  obtain ⟨dA, dB, rfl⟩ : ∃ dA dB, d = liftDim 0 dA dB :=
    ⟨d 0, d 1, by
      funext i
      refine Fin.cases rfl (fun i => Fin.cases rfl (fun k => k.elim0) i) i⟩
  obtain ⟨η, rfl⟩ := (liftIso 0 dA dB).surjective ξ
  rw [dropParties_multiTable _ (fun i => isCompletePVMSystem_ampCLM i (hE i))]
  refine ⟨dA, dB, hd 0, hd 1, E 0, E 1, η, hE 0, hE 1, ?_, ?_⟩
  · rwa [LinearIsometryEquiv.norm_map] at hξ
  · have key : ∀ (T : EuclideanSpace ℂ (Fin dA) →L[ℂ] EuclideanSpace ℂ (Fin dA))
        (S : EuclideanSpace ℂ (Fin dB) →L[ℂ] EuclideanSpace ℂ (Fin dB)),
        (⟪liftIso 0 dA dB η, ampCLM (d := liftDim 0 dA dB) 0 T
          (ampCLM (d := liftDim 0 dA dB) 1 S (liftIso 0 dA dB η))⟫_ℂ).re =
        (⟪η, tensorLeftCLM T (tensorRightCLM S η)⟫_ℂ).re := by
      intro T S
      rw [ampCLM_one_liftIso, ampCLM_zero_liftIso, LinearIsometryEquiv.inner_map_map]
    funext x y a b
    exact key (E 0 x a) (E 1 y b)

/-- With no extra parties, every PaperLib `C_qc` correlation is `ρ` of a 2-party
`MultiCommutingOperatorCorrelations` one (the library proves the other inclusion). -/
theorem two_party_cqc_consistency {X A : Fin (0 + 2) → Type*} [∀ i, Fintype (A i)]
    (z : (j : Fin 0) → X j.succ.succ) :
    CommutingOperatorCorrelations (X 0) (X 1) (A 0) (A 1) ⊆
      dropParties z '' MultiCommutingOperatorCorrelations X A := by
  rintro p ⟨H, i1, i2, i3, E, F, ξ, hE, hF, hc, hξ, rfl⟩
  let E' : (i : Fin (0 + 2)) → X i → A i → H →L[ℂ] H := Fin.cons E (Fin.cons F fun j => j.elim0)
  have hE' : ∀ i, IsCompletePVMSystem H (E' i) := fun i =>
    Fin.cases hE (fun i => Fin.cases hF (fun j => j.elim0) i) i
  have hc' : ∀ i j : Fin (0 + 2), i ≠ j → ∀ x y a b,
      E' i x a * E' j y b = E' j y b * E' i x a := by
    intro i
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun k => k.elim0) i) i
    · intro j
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => k.elim0) j) j
      · intro h; exact absurd rfl h
      · intro _ x y a b; exact hc x y a b
    · intro j
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => k.elim0) j) j
      · intro _ x y a b; exact (hc y x b a).symm
      · intro h; exact absurd rfl h
  exact ⟨multiTable E' ξ, ⟨H, i1, i2, i3, E', ξ, hE', hc', hξ, rfl⟩,
    dropParties_multiTable E' hE' ξ z⟩

end OQP34.Controls
