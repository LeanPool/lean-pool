/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
/- Modified for Lean Pool.
The port adapts the upstream source to the pinned dependencies and repository layout.
-/

module

public import LeanPool.OQP34.TheoremA

/-!
# More settings and outcomes (Theorem A for larger alphabets, via Lemma 9)

`OQP34.not_isSemialgebraic_of_three_le`: Theorem A holds for every bipartite scenario in which
each party has at least 3 settings and at least 3 outcomes.

Both maps of Lemma 9 are classical post-processings: relabel settings along `g` and merge outcomes
along `f`. On a PVM this is `E'_{x',a'} = Σ_{f a = a'} E_{g x', a}`, again a PVM.
* Restriction `ρ`: keep three settings (`g` an injection of `Fin 3`) and merge outcomes onto
  `Fin 3` (`f` a left inverse of an injection `k : Fin 3 → A`).
* Embedding `ι`: settings by a left inverse of the injection, outcomes along `k`.
`ρ` maps `C_qc` into `C_qc`, `ι` maps `C_q` into `C_q`, and `ρ (ι p) = p` on `C_q`; `ρ` is
linear, so `ρ(C)` is semialgebraic when `C` is, and lies between `C_q` and `C_qc` of the 3-by-3
scenario. (That `ρ` preserves `C_q` and `ι` preserves `C_qc` is true but not needed and not
proved here.)
-/

@[expose] public section

noncomputable section

open CStarAlgebra ContinuousLinearMap
open scoped InnerProductSpace

namespace OQP34

/-! ### Post-processing a PVM -/

section PushPVM

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {X X' A A' : Type*} [Fintype A] [Fintype A'] [DecidableEq A']

/-- Relabel settings along `g`, merge outcomes along `f`. -/
def pushPVM (g : X' → X) (f : A → A') (E : X → A → H →L[ℂ] H) : X' → A' → H →L[ℂ] H :=
  fun x' a' => ∑ a ∈ Finset.univ.filter (fun a => f a = a'), E (g x') a

omit [Fintype A'] [DecidableEq A'] in
theorem sum_proj_mul_proj {E : X → A → H →L[ℂ] H} (hE : IsCompletePVMSystem H E) (x : X)
    (s : Finset A) (b : A) [Decidable (b ∈ s)] :
    (∑ a ∈ s, E x a) * E x b = if b ∈ s then E x b else 0 := by
  rw [Finset.sum_mul]
  split_ifs with hb
  · rw [Finset.sum_eq_single_of_mem b hb (fun a _ hab => hE.2.1 x a b hab)]
    exact (hE.1 x b).isIdempotentElem.eq
  · exact Finset.sum_eq_zero fun a ha => hE.2.1 x a b (fun h => hb (h ▸ ha))

omit [Fintype A'] [DecidableEq A'] in
theorem sum_proj_mul_sum_proj {E : X → A → H →L[ℂ] H} (hE : IsCompletePVMSystem H E) (x : X)
    [DecidableEq A] (s t : Finset A) :
    (∑ a ∈ s, E x a) * (∑ b ∈ t, E x b) = ∑ b ∈ s ∩ t, E x b := by
  rw [Finset.mul_sum]
  simp_rw [sum_proj_mul_proj hE x s]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_comm]

theorem isCompletePVMSystem_pushPVM {E : X → A → H →L[ℂ] H} (hE : IsCompletePVMSystem H E)
    (g : X' → X) (f : A → A') : IsCompletePVMSystem H (pushPVM g f E) := by
  classical
  refine ⟨fun x' a' => ⟨?_, ?_⟩, fun x' a₁ a₂ h => ?_, fun x' => ?_⟩
  · change pushPVM g f E x' a' * pushPVM g f E x' a' = pushPVM g f E x' a'
    simp only [pushPVM]
    rw [sum_proj_mul_sum_proj hE, Finset.inter_self]
  · exact isSelfAdjoint_sum _ fun a _ => (hE.1 _ a).isSelfAdjoint
  · simp only [pushPVM]
    rw [sum_proj_mul_sum_proj hE]
    convert Finset.sum_empty
    ext a; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false, not_and]
    intro h1 h2; exact h (h1 ▸ h2)
  · simp only [pushPVM]
    rw [Finset.sum_fiberwise Finset.univ f (fun a => E (g x') a), hE.2.2]

omit [CompleteSpace H] [Fintype A'] in
theorem commute_pushPVM {Y Y' B B' : Type*} [Fintype B] [DecidableEq B']
    {E : X → A → H →L[ℂ] H} {F : Y → B → H →L[ℂ] H}
    (hcomm : ∀ x y a b, E x a * F y b = F y b * E x a) (g : X' → X) (f : A → A')
    (g' : Y' → Y) (f' : B → B') :
    ∀ x y a b, pushPVM g f E x a * pushPVM g' f' F y b = pushPVM g' f' F y b * pushPVM g f E x a :=
  fun _ _ _ _ => (Commute.sum_left _ _ _ fun _ _ =>
    Commute.sum_right _ _ _ fun _ _ => hcomm _ _ _ _).eq

omit [CompleteSpace H] in
/-- Post-processing twice is post-processing along the composites. -/
theorem pushPVM_pushPVM {X'' A'' : Type*} [DecidableEq A'']
    (E : X → A → H →L[ℂ] H) (σ : X' → X) (k : A → A') (j : X'' → X') (m : A' → A'') :
    pushPVM j m (pushPVM σ k E) = pushPVM (σ ∘ j) (m ∘ k) E := by
  funext x a''
  simp only [pushPVM, Function.comp_apply]
  rw [Finset.sum_comm' (t' := Finset.univ.filter fun a => m (k a) = a'')
    (s' := fun a => {k a})]
  · simp
  · intro a' a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, rfl⟩; exact ⟨rfl, h1⟩
    · rintro ⟨rfl, h2⟩; exact ⟨h2, rfl⟩

omit [CompleteSpace H] [Fintype A'] [DecidableEq A'] in
theorem pushPVM_id [DecidableEq A] (E : X → A → H →L[ℂ] H) :
    pushPVM (fun x => x) (fun a => a) E = E := by
  funext x a
  simp [pushPVM, Finset.filter_eq']

end PushPVM

/-! ### Post-processing a correlation -/

section PushCorr

variable {X X' Y Y' A A' B B' : Type*} [Fintype A] [Fintype B] [DecidableEq A'] [DecidableEq B']

/-- `p'(a', b' | x', y') = Σ_{f a = a', f' b = b'} p(a, b | g x', g' y')`. -/
def pushCorr (gX : X' → X) (gY : Y' → Y) (fA : A → A') (fB : B → B')
    (p : BipartiteCorrelation X Y A B) : BipartiteCorrelation X' Y' A' B' :=
  fun x y a' b' => ∑ a ∈ Finset.univ.filter (fun a => fA a = a'),
    ∑ b ∈ Finset.univ.filter (fun b => fB b = b'), p (gX x) (gY y) a b

theorem pvmCorrelationTable_pushPVM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (E : X → A → H →L[ℂ] H) (F : Y → B → H →L[ℂ] H) (ξ : H) (gX : X' → X) (gY : Y' → Y)
    (fA : A → A') (fB : B → B') :
    pvmCorrelationTable (pushPVM gX fA E) (pushPVM gY fB F) ξ =
      pushCorr gX gY fA fB (pvmCorrelationTable E F ξ) := by
  funext x y a' b'
  simp only [pvmCorrelationTable_apply, pushCorr, pushPVM, Finset.sum_mul, Finset.mul_sum,
    sum_apply, inner_sum, Complex.re_sum]
  exact Finset.sum_comm

theorem isSemialgebraic_image_pushCorr [Finite X] [Finite Y] [Finite X'] [Finite Y']
    [Finite A'] [Finite B'] (gX : X' → X) (gY : Y' → Y) (fA : A → A') (fB : B → B')
    {C : Set (BipartiteCorrelation X Y A B)} (hC : IsSemialgebraicBehaviorSet C) :
    IsSemialgebraicBehaviorSet (pushCorr gX gY fA fB '' C) := by
  let P : X' × Y' × A' × B' → MvPolynomial (X × Y × A × B) ℝ := fun i =>
    ∑ a ∈ Finset.univ.filter (fun a => fA a = i.2.2.1),
      ∑ b ∈ Finset.univ.filter (fun b => fB b = i.2.2.2), MvPolynomial.X (gX i.1, gY i.2.1, a, b)
  have h := TauCeti.IsSemialgebraic.image_eval hC P
  unfold IsSemialgebraicBehaviorSet
  convert h using 1
  rw [Set.image_image, Set.image_image]
  refine Set.image_congr fun p _ => ?_
  funext i
  simp [P, pushCorr, MvPolynomial.eval_X, map_sum]

end PushCorr

/-! ### Theorem A for larger alphabets -/

/-- A type with at least three elements receives `Fin 3` with a left inverse. -/
theorem exists_fin_three_retract {T : Type*} [Fintype T] (hT : 3 ≤ Fintype.card T) :
    ∃ (j : Fin 3 → T) (r : T → Fin 3), ∀ i, r (j i) = i := by
  let j : Fin 3 → T := fun i => (Fintype.equivFin T).symm (Fin.castLE hT i)
  have hj : Function.Injective j := fun i i' h => by
    simpa [j, Fin.castLE_inj] using h
  exact ⟨j, Function.invFun j, Function.leftInverse_invFun hj⟩

/-- Theorem A for every bipartite scenario in which each party has at least 3 settings and at
least 3 outcomes. -/
theorem not_isSemialgebraic_of_three_le {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A]
    [Fintype B] (hX : 3 ≤ Fintype.card X) (hY : 3 ≤ Fintype.card Y) (hA : 3 ≤ Fintype.card A)
    (hB : 3 ≤ Fintype.card B) (C : Set (BipartiteCorrelation X Y A B))
    (hq : FiniteTensorCorrelations X Y A B ⊆ C) (hqc : C ⊆ CommutingOperatorCorrelations X Y A B) :
    ¬IsSemialgebraicBehaviorSet C := by
  classical
  intro hC
  -- injections of `Fin 3` and their left inverses
  obtain ⟨jX, σX, hX'⟩ := exists_fin_three_retract hX
  obtain ⟨jY, σY, hY'⟩ := exists_fin_three_retract hY
  obtain ⟨kA, mA, hA'⟩ := exists_fin_three_retract hA
  obtain ⟨kB, mB, hB'⟩ := exists_fin_three_retract hB
  refine not_isSemialgebraic_of_cq_subset_of_subset_cqc (pushCorr jX jY mA mB '' C) ?_ ?_
    (isSemialgebraic_image_pushCorr jX jY mA mB hC)
  · intro p hp
    obtain ⟨dA, dB, h1, h2, E, F, ξ, hE, hF, hξ, rfl⟩ := hp
    refine ⟨pvmCorrelationTable (fun x a => tensorLeftCLM (dB := dB) (pushPVM σX kA E x a))
      (fun y b => tensorRightCLM (dA := dA) (pushPVM σY kB F y b)) ξ,
      hq ⟨dA, dB, h1, h2, pushPVM σX kA E, pushPVM σY kB F, ξ,
        isCompletePVMSystem_pushPVM hE σX kA, isCompletePVMSystem_pushPVM hF σY kB, hξ, rfl⟩, ?_⟩
    have hL : (fun x a => tensorLeftCLM (dB := dB) (pushPVM σX kA E x a)) =
        pushPVM σX kA (fun x a => tensorLeftCLM (dB := dB) (E x a)) := by
      funext x a; simp only [pushPVM, tensorLeftCLM_sum]
    have hR : (fun y b => tensorRightCLM (dA := dA) (pushPVM σY kB F y b)) =
        pushPVM σY kB (fun y b => tensorRightCLM (dA := dA) (F y b)) := by
      funext y b; simp only [pushPVM, tensorRightCLM_sum]
    have hXid : σX ∘ jX = fun x => x := funext hX'
    have hYid : σY ∘ jY = fun y => y := funext hY'
    have hAid : mA ∘ kA = fun a => a := funext hA'
    have hBid : mB ∘ kB = fun b => b := funext hB'
    rw [hL, hR, ← pvmCorrelationTable_pushPVM, pushPVM_pushPVM, pushPVM_pushPVM, hXid, hYid, hAid,
      hBid, pushPVM_id, pushPVM_id]
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨H, i1, i2, i3, E, F, ξ, hE, hF, hcomm, hξ, rfl⟩ := hqc hp
    exact ⟨H, i1, i2, i3, pushPVM jX mA E, pushPVM jY mB F, ξ,
      isCompletePVMSystem_pushPVM hE jX mA, isCompletePVMSystem_pushPVM hF jY mB,
      commute_pushPVM hcomm jX mA jY mB, hξ, (pvmCorrelationTable_pushPVM E F ξ jX jY mA mB).symm⟩

/-- `C_qa` is not semialgebraic when each party has at least 3 settings and 3 outcomes. The
alphabets are in `Type`, as in PaperLib's
`approxTensorCorrelations_subset_commutingOperatorCorrelations`. -/
theorem not_isSemialgebraic_cqa_of_three_le {X Y A B : Type} [Fintype X] [Fintype Y]
    [Fintype A] [Fintype B] (hX : 3 ≤ Fintype.card X) (hY : 3 ≤ Fintype.card Y)
    (hA : 3 ≤ Fintype.card A) (hB : 3 ≤ Fintype.card B) :
    ¬IsSemialgebraicBehaviorSet (ApproxTensorCorrelations X Y A B) :=
  not_isSemialgebraic_of_three_le hX hY hA hB _ subset_closure
    (approxTensorCorrelations_subset_commutingOperatorCorrelations X Y A B)

end OQP34
