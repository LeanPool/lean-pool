/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section14.ResultsSupport
public import LeanPool.AbstractElementaryCategoricity.Section10.ResultsSupport

/-!
For κ = γ all pieces have size γ, so Theorem 12.2 applies at the chosen common level.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- A countable family of unbounded classes closed under strictly increasing countable suprema
has a common member above any given cardinal (Theorem 13.5's common level). -/
theorem exists_mem_iInter_eligible (T : ℕ → Set Cardinal.{u})
    (hT : ∀ n, EligibleSubclass Set.univ (T n)) (κ : Cardinal.{u}) :
    ∃ γ, κ ≤ γ ∧ ∀ n, γ ∈ T n := by
  classical
  let U : ℕ → Set Cardinal.{u} := fun n =>
    Nat.rec (T 0) (fun m prev => prev ∩ T (m + 1)) n
  have hU : ∀ n, EligibleSubclass Set.univ (U n) := by
    intro n
    induction n with
    | zero => exact hT 0
    | succ m ih => exact EligibleSubclass.inter ih (hT (m + 1))
  have hUanti : ∀ n m, n ≤ m → U m ⊆ U n := by
    intro n m hnm
    induction hnm with
    | refl => exact subset_rfl
    | step _ ih => exact fun x hx => ih hx.1
  have hUT : ∀ n, U n ⊆ T n := by
    intro n
    cases n with
    | zero => exact subset_rfl
    | succ m => exact fun x hx => hx.2
  let seq : ℕ → Cardinal.{u} := fun n =>
    Nat.rec (Classical.choose ((hU 0).2.1 κ))
      (fun m prev => Classical.choose ((hU (m + 1)).2.1 (Order.succ prev))) n
  have hmem : ∀ n, seq n ∈ U n := by
    intro n
    cases n with
    | zero => exact (Classical.choose_spec ((hU 0).2.1 κ)).2
    | succ m => exact (Classical.choose_spec ((hU (m + 1)).2.1 (Order.succ (seq m)))).2
  have hstep : ∀ m, Order.succ (seq m) ≤ seq (m + 1) := fun m =>
    (Classical.choose_spec ((hU (m + 1)).2.1 (Order.succ (seq m)))).1
  have hstrict : StrictMono seq :=
    strictMono_nat_of_lt_succ fun m => (Order.lt_succ _).trans_le (hstep m)
  refine ⟨sSup (Set.range seq), ?_, ?_⟩
  · exact (Classical.choose_spec ((hU 0).2.1 κ)).1.trans
      (le_csSup bddAbove_of_small ⟨0, rfl⟩)
  · intro j
    let tail : ℕ → Cardinal.{u} := fun n => seq (n + j)
    have htail : ∀ n, tail n ∈ U j := fun n => hUanti j (n + j) (Nat.le_add_left j n) (hmem _)
    have htailStrict : StrictMono tail := fun a b hab => hstrict (Nat.add_lt_add_right hab j)
    have hsup : sSup (Set.range tail) ∈ U j := (hU j).2.2.sup tail htail htailStrict
    have hsame : sSup (Set.range tail) = sSup (Set.range seq) := by
      apply le_antisymm
      · exact csSup_le_csSup bddAbove_of_small (Set.range_nonempty _)
          (by rintro _ ⟨n, rfl⟩; exact ⟨n + j, rfl⟩)
      · refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨n, rfl⟩
        exact (hstrict.monotone (Nat.le_add_right n j)).trans
          (le_csSup bddAbove_of_small ⟨n, rfl⟩)
    exact hUT j (hUanti j j le_rfl (hsame ▸ hsup))

theorem infra_14_3_base (K : AbstractElementaryClass.{u}) [CategoricalUnbounded K]
    (D : MinimalData K) (hD : D.ProductAxioms) (hD0 : D.LamClosed) (hls0 : ls K ≤ D.lam0)
    (κ0 : Cardinal.{u}) :
    ∃ γ : Cardinal.{u}, κ0 ≤ γ ∧ aleph0 ≤ γ ∧
      ∀ {n : ℕ} {L : Set (Finset (Fin n))} (_hL : Admissible n L)
        (A : CardinalAssignment n L γ)
        (_hconst : ∀ s, s ∈ L → A.kappa s = γ)
        (X Y : GeometricSystem K n L) (PX : X.IsPointed D) (PY : Y.IsPointed D)
        (_hassign : ∀ s (hs : s ∈ L),
          X.pieceRank s hs = A.kappa s ∧ Y.pieceRank s hs = A.kappa s)
        (h : PrescribedBoundaryIso K X Y), h.IsPointed PX PY →
          BoundaryExtendsToTop PX PY h := by
  classical
  -- Theorem 12.2 gives a closed unbounded class of good levels for each shape.
  have allk : ∀ k {L : Set (Finset (Fin k))}, Admissible k L →
      ∃ T : Set Cardinal.{u}, EligibleSubclass Set.univ T ∧
        ∀ μ ∈ T, ExactBoundaryLiftingAt D k L μ := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k IH =>
      intro L hL
      exact infra_12_2_step K D hD hD0 hls0 k (fun m hm L' hL' => IH m hm hL') hL
  let ι := Σ k : ℕ, Finset (Finset (Fin k))
  let Tf : ι → Set Cardinal.{u} := fun i =>
    if h : Admissible i.1 (↑i.2 : Set (Finset (Fin i.1))) then Classical.choose (allk i.1 h)
    else Set.univ
  have hTf : ∀ i, EligibleSubclass Set.univ (Tf i) := by
    intro i
    by_cases h : Admissible i.1 (↑i.2 : Set (Finset (Fin i.1)))
    · simp only [Tf, dite_eq_left h]
      exact (Classical.choose_spec (allk i.1 h)).1
    · simp only [Tf, dite_eq_right h]
      exact ⟨subset_rfl, fun κ => ⟨κ, le_rfl, trivial⟩, ⟨fun _ _ _ => trivial⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  obtain ⟨γ, hγκ, hγT⟩ := exists_mem_iInter_eligible (fun m => Tf (e m))
    (fun m => hTf (e m)) (max κ0 ℵ₀)
  have hγ : ℵ₀ ≤ γ := (le_max_right _ _).trans hγκ
  refine ⟨γ, (le_max_left _ _).trans hγκ, hγ, ?_⟩
  intro n L hL A hconst X Y PX PY hassign h hpt
  have hγmem : ∀ i, γ ∈ Tf i := by
    intro i
    obtain ⟨m, rfl⟩ := he i
    exact hγT m
  have hF : ∃ F : Finset (Finset (Fin n)), (↑F : Set (Finset (Fin n))) = L :=
    ⟨L.toFinset, by simp⟩
  obtain ⟨F, hFL⟩ := hF
  have hAd : Admissible n (↑F) := by simpa [hFL] using hL
  have hθ : γ ∈ Classical.choose (allk n hL) := by
    have h1 : γ ∈ Tf ⟨n, F⟩ := hγmem _
    simp only [Tf, dite_eq_left hAd] at h1
    have : Classical.choose (allk n hL) = Classical.choose (allk n hAd) := by
      subst hFL
      rfl
    rw [this]
    exact h1
  have hlift := (Classical.choose_spec (allk n hL)).2 γ hθ
  let X' : GeometricSystem K n L := { X with level := γ }
  let Y' : GeometricSystem K n L := { Y with level := γ }
  have hUX : X'.UniformAt γ := by
    refine ⟨rfl, ?_⟩
    intro s hs
    rw [(hassign s hs).1, hconst s hs]
  have hUY : Y'.UniformAt γ := by
    refine ⟨rfl, ?_⟩
    intro s hs
    rw [(hassign s hs).2, hconst s hs]
  let PX' : X'.IsPointed D :=
    { copy := PX.copy
      copy_strong := PX.copy_strong
      copy_delta := PX.copy_delta
      root_diagram := PX.root_diagram
      copy_comm := PX.copy_comm
      inP_eq := PX.inP_eq
      indep_eq := PX.indep_eq
      piece_disjoint := PX.piece_disjoint
      piece_indep := PX.piece_indep }
  let PY' : Y'.IsPointed D :=
    { copy := PY.copy
      copy_strong := PY.copy_strong
      copy_delta := PY.copy_delta
      root_diagram := PY.root_diagram
      copy_comm := PY.copy_comm
      inP_eq := PY.inP_eq
      indep_eq := PY.indep_eq
      piece_disjoint := PY.piece_disjoint
      piece_indep := PY.piece_indep }
  let h' : PrescribedBoundaryIso K X' Y' :=
    { onFace := h.onFace
      onFace_strong := h.onFace_strong
      comm := h.comm }
  have hpt' : h'.IsPointed PX' PY' := hpt
  obtain ⟨e, heS, heC, heF, heL⟩ := hlift X' Y' PX' PY' hUX hUY h' hpt'
  refine ⟨e Finset.univ, heS _, heC _, ?_⟩
  intro s hs x
  rw [heL s Finset.univ (Finset.subset_univ s) x, heF s hs x]

end
end AEC
