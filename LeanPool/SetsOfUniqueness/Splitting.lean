/-
Copyright (c) 2026 Peter Burton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Burton
-/
module

public import LeanPool.SetsOfUniqueness.Cutoff
public import LeanPool.SetsOfUniqueness.PlayerTwo

/-!
# The splitting theorem (PROOF.md, 9.4)

Let `E` be a Borel set such that no closed subset of `E` carries a nonzero pseudofunction. Then
every pseudofunction supported in a closed set `P` is a limit of pseudofunctions supported in closed
subsets of `P \ E` (`dense_split`). By Borel determinacy one player wins the game of 9.2: if II
wins, the tree lemma (9.1) gives the approximations (`Uniq/PlayerTwo.lean`), and I cannot win
(`not_one_wins`). The Union theorem follows.
-/

@[expose] public section

namespace Uniq

open Filter Topology MeasureTheory Set

/-- If `⟨f, T⟩ ≠ 0`, then `f • T ≠ 0`. -/
theorem pair_ne_zero_smul {f : Wiener} {T : PF} (h : pair f T ≠ 0) : f • T ≠ 0 := by
  intro h0; apply h; rw [pair, h0]; rfl

/-- A state of (9.4) in the case that player I wins by `σ`: a legal position `l` of odd length in
which I followed `σ`, a function `g`, and a closed set `H` inside the current one, such that
`(g u) • S` is supported in `H` for all `u` in the Wiener algebra. -/
structure St (S : PF) (P : TopologicalSpace.Closeds 𝕋) (σ : List Move → Move) where
  /-- The legal position: the moves made so far. -/
  l : List Move
  /-- The function by which `S` is multiplied. -/
  g : Wiener
  /-- The closed set, inside the current set of the game. -/
  H : Set 𝕋
  hl : l ∈ positions (.one 0 S P)
  hodd : Odd l.length
  hfol : ∀ (l' : List Move) (m : Move), l' ++ [m] <+: l → Even l'.length → m = σ l'
  hH : IsClosed H
  hHD : H ⊆ stSet (run (.one 0 S P) l)
  hsupp : ∀ u : Wiener, SuppIn ((g * u) • S) H

/-- The last function of player I if player II is to move; `0` in all other cases. -/
noncomputable def lastF : Option GState → Wiener
  | some (.two _ f _) => f
  | _ => 0

/-- (9.4) Player I has no winning strategy if no closed subset of `E` carries a nonzero
pseudofunction. -/
theorem not_one_wins (S : PF) (P : TopologicalSpace.Closeds 𝕋) (hS : SuppIn S P)
    (E : Set 𝕋) (hU : ∀ (T : PF) (F : Set 𝕋), IsClosed F → F ⊆ E → SuppIn T F → T = 0)
    (σ : List Move → Move)
    (hσ : ∀ l ∈ positions (.one 0 S P), Even l.length → l ++ [σ l] ∈ positions (.one 0 S P))
    (hwin : ∀ x : ℕ → Move, (∀ n, seg x n ∈ positions (.one 0 S P)) →
      (∀ n, Even n → x n = σ (seg x n)) → x ∈ winningSet (.one 0 S P) E) : False := by
  set s : GState := .one 0 S P with hs
  let X := St S P σ
  let val : X → PF := fun q => (q.g * lastF (run s q.l)) • S
  let H : X → Set 𝕋 := fun q => q.H
  let succ : X → Set X := fun q => {q' | ∃ (a φ : Wiener) (K : Set 𝕋) (hK : IsClosed K),
    (∀ x ∉ K, ev φ x = 0) ∧ q'.g = φ * q.g ∧ q'.H = q.H ∩ K ∧
    q'.l = q.l ++ [Sum.inr ((φ * q.g * a) • S, ⟨q.H ∩ K, q.hH.inter hK⟩)] ++
      [σ (q.l ++ [Sum.inr ((φ * q.g * a) • S, ⟨q.H ∩ K, q.hH.inter hK⟩)])]}
  -- the state at an element of `X`
  have hst : ∀ q : X, ∃ k b D, run s q.l = some (.two k b D) := fun q => by
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (show (run s q.l).isSome from q.hl)
    obtain ⟨k, T, D, rfl⟩ := (run_parity q.l t ht).2 q.hodd
    exact ⟨k, T, D, ht⟩
  -- the first move
  have hnil : ([] : List Move) ∈ positions s := nil_mem_positions s
  have h0 : [] ++ [σ []] ∈ positions s := hσ [] hnil (by simp)
  obtain ⟨f, hf, hfS, hrun0⟩ : ∃ f : Wiener, σ [] = Sum.inl f ∧ pair f S ≠ 0 ∧
      run s ([] ++ [σ []]) = some (.two 0 f P) := by
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (show (run s ([] ++ [σ []])).isSome from h0)
    rw [run_concat, run_nil] at ht
    have ht' : step s (σ []) = some t := ht
    rcases hm : σ [] with f | ⟨T, D⟩
    · rw [hm, hs] at ht'
      simp only [step] at ht'
      split_ifs at ht' with hp
      refine ⟨f, rfl, hp, ?_⟩
      rw [run_concat, run_nil]
      change step s (Sum.inl f) = _
      rw [hs]; simp only [step]; rw [ite_eq_left hp]
    · rw [hm, hs] at ht'; simp [step] at ht'
  let q₀ : X :=
    { l := [] ++ [σ []]
      g := 1
      H := P
      hl := h0
      hodd := by simp
      hfol := fun l' m h he => by
        rcases List.prefix_concat_iff.mp h with h3 | h3
        · obtain ⟨h4, h5⟩ := List.append_inj' h3 rfl
          cases h5; rw [h4]
        · have := h3.length_le; simp at this
      hH := P.isClosed
      hHD := by change (P : Set 𝕋) ⊆ stSet (run s _); rw [hrun0]; exact subset_rfl
      hsupp := fun u => by rw [one_mul]; exact hS.smul u }
  have hval0 : val q₀ = f • S := by
    change (1 * lastF (run s ([] ++ [σ []]))) • S = f • S
    rw [hrun0, one_mul]; rfl
  have hsupp : ∀ q, SuppIn (val q) (H q) := fun q => q.hsupp _
  have hmono : ∀ q, ∀ q' ∈ succ q, H q' ⊆ H q := by
    rintro q q' ⟨a, φ, K, hK, -, -, h, -⟩
    change q'.H ⊆ q.H
    rw [h]; exact inter_subset_left
  have happ : ∀ q, val q ∈ closure (Submodule.span ℂ (val '' succ q) : Set PF) := by
    intro q
    by_contra hcl
    obtain ⟨a, ha, ha0⟩ := exists_pair_ne_zero _ _ hcl
    obtain ⟨k, b, D, h⟩ := hst q
    have hvq : val q = (q.g * b) • S := by change (q.g * lastF (run s q.l)) • S = _; rw [h]; rfl
    rw [hvq] at ha
    obtain ⟨φ, K, hK, hd, hφ, hp⟩ := exists_localize (a • ((q.g * b) • S)) (pair_ne_zero_smul ha)
      ((2 : ℝ)⁻¹ ^ k) (by positivity)
    have hHD : q.H ⊆ (D : Set 𝕋) := by have := q.hHD; rw [h] at this; exact this
    set Tm : PF := (φ * q.g * a) • S with hTm
    set Dm : TopologicalSpace.Closeds 𝕋 := ⟨q.H ∩ K, q.hH.inter hK⟩ with hDm
    have hDc : (Dm : Set 𝕋) = q.H ∩ K := rfl
    -- the move of II is legal
    have hsm : SuppIn Tm (q.H ∩ K) := by
      rw [hTm, mul_assoc, mul_smul]; exact (q.hsupp a).smul_inter hK φ hφ
    have hpm : pair b Tm ≠ 0 := by
      have : pair b Tm = pair φ (a • ((q.g * b) • S)) := by
        rw [hTm]; simp only [pair, smul_smul]; congr 2; ring
      rw [this]; exact hp
    have hstep : step (.two k b D) (Sum.inr (Tm, Dm)) = some (.one (k + 1) Tm Dm) := by
      simp only [step]
      rw [ite_eq_left]
      refine ⟨?_, ?_, ?_, hpm⟩
      · change (Dm : Set 𝕋) ⊆ D; rw [hDc]; exact inter_subset_left.trans hHD
      · rw [hDc]; exact (Metric.diam_mono inter_subset_right (hK.isCompact.isBounded)).trans hd
      · rw [hDc]; exact hsm
    have hrun1 : run s (q.l ++ [Sum.inr (Tm, Dm)]) = some (.one (k + 1) Tm Dm) := by
      rw [run_concat, h]; exact hstep
    have hpos1 : q.l ++ [Sum.inr (Tm, Dm)] ∈ positions s := by
      change (run s _).isSome; rw [hrun1]; rfl
    have hev1 : Even (q.l ++ [Sum.inr (Tm, Dm)]).length := by
      rw [List.length_append, List.length_singleton]; exact q.hodd.add_one
    -- the answer of I
    have hpos2 := hσ _ hpos1 hev1
    obtain ⟨b', hb'1, hb'2, hrun2⟩ : ∃ b' : Wiener, σ (q.l ++ [Sum.inr (Tm, Dm)]) = Sum.inl b' ∧
        pair b' Tm ≠ 0 ∧ run s (q.l ++ [Sum.inr (Tm, Dm)] ++ [σ (q.l ++ [Sum.inr (Tm, Dm)])]) =
          some (.two (k + 1) b' Dm) := by
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (show (run s _).isSome from hpos2)
      rw [run_concat, hrun1] at ht
      have ht' : step (.one (k + 1) Tm Dm) (σ (q.l ++ [Sum.inr (Tm, Dm)])) = some t := ht
      rcases hm : σ (q.l ++ [Sum.inr (Tm, Dm)]) with f | ⟨T, D⟩
      · rw [hm] at ht'
        simp only [step] at ht'
        split_ifs at ht' with hp
        refine ⟨f, rfl, hp, ?_⟩
        rw [run_concat, hrun1]
        change step (.one (k + 1) Tm Dm) (Sum.inl f) = _
        simp only [step]; rw [ite_eq_left hp]
      · rw [hm] at ht'; simp [step] at ht'
    let q' : X :=
      { l := q.l ++ [Sum.inr (Tm, Dm)] ++ [σ (q.l ++ [Sum.inr (Tm, Dm)])]
        g := φ * q.g
        H := q.H ∩ K
        hl := hpos2
        hodd := by rw [List.length_append, List.length_singleton]; exact hev1.add_one
        hfol := fun l'' m h he => by
          rcases List.prefix_concat_iff.mp h with h3 | h3
          · obtain ⟨h4, h5⟩ := List.append_inj' h3 rfl
            cases h5; rw [h4]
          · rcases List.prefix_concat_iff.mp h3 with h3 | h3
            · obtain ⟨h4, h5⟩ := List.append_inj' h3 rfl
              rw [h4] at he
              exact absurd q.hodd (Nat.not_odd_iff_even.mpr he)
            · exact q.hfol l'' m h3 he
        hH := q.hH.inter hK
        hHD := by change q.H ∩ K ⊆ stSet (run s _); rw [hrun2]; exact subset_rfl
        hsupp := fun u => by
          rw [mul_assoc, mul_smul]; exact (q.hsupp u).smul_inter hK φ hφ }
    have hq' : q' ∈ succ q := ⟨a, φ, K, hK, hφ, rfl, rfl, rfl⟩
    have hvq' : val q' = (φ * q.g * b') • S := by
      change (φ * q.g * lastF (run s (q.l ++ [Sum.inr (Tm, Dm)] ++
        [σ (q.l ++ [Sum.inr (Tm, Dm)])]))) • S = _
      rw [hrun2]; rfl
    have h2 := ha0 (val q') (Submodule.subset_span (mem_image_of_mem val hq'))
    rw [hvq'] at h2
    apply hb'2
    rw [← h2, hTm]; simp only [pair, smul_smul]; congr 2; ring
  -- the end
  have hmain : ∀ ε : ℝ, 0 < ε → ‖f • S‖ ≤ ε := by
    intro ε hε
    obtain ⟨T, F, hF, hTF, hTS, hpath⟩ :=
      tree_lemma val H succ (fun q => q.hH) hsupp hmono happ q₀ ε hε
    have hFE : F ⊆ E := by
      intro x hx
      obtain ⟨p, hp0, hp1, hp2⟩ := hpath x hx
      have hlen : ∀ n, (p n).l.length = 2 * n + 1 := by
        intro n
        induction n with
        | zero => rw [hp0]; rfl
        | succ n ih =>
          obtain ⟨a, φ, K, hK, -, -, -, h⟩ := hp1 n
          rw [h]; simp [ih]; ring
      obtain ⟨y, hy⟩ := exists_limit (fun n => (p n).l) (fun n => by
        obtain ⟨a, φ, K, hK, -, -, -, h⟩ := hp1 n
        show (p n).l <+: (p (n+1)).l
        rw [h, List.append_assoc]; exact List.prefix_append _ _) (fun n => by
        show n ≤ (p n).l.length
        rw [hlen]; omega)
      have hy' : ∀ n, seg y (2 * n + 1) = (p n).l := fun n => by have := hy n; rwa [hlen] at this
      have hyl : ∀ n, seg y n ∈ positions s := fun n =>
        positions_prefix (by rw [hy' n]; exact (p n).hl) (seg_prefix y (by omega : n ≤ 2 * n + 1))
      have hwinx := hwin y hyl (fun n hn => by
        refine (p n).hfol (seg y n) (y n) ?_ (by rwa [show (seg y n).length = n by simp [seg]])
        rw [← hy', ← seg_succ]; exact seg_prefix y (by omega))
      obtain ⟨-, t, htE, ht⟩ := hwinx
      have hxall : ∀ n, x ∈ runSet s y n := by
        refine mem_runSet_of_cofinal hyl fun n => ⟨2 * n + 1, by omega, ?_⟩
        have := (p n).hHD (hp2 n)
        change x ∈ stSet (run s (seg y (2 * n + 1)))
        rw [hy']; exact this
      obtain ⟨t', ht'⟩ := exists_outcome S P y hyl
      rw [(ht' x).mp hxall, ← (ht' t).mp ht]; exact htE
    have hT0 := hU T F hF hFE hTF
    rw [hT0, hval0, zero_sub, norm_neg] at hTS
    exact hTS
  have hfS0 : f • S = 0 := norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε => by
    simpa using hmain ε hε)
  exact pair_ne_zero_smul hfS hfS0

/-- (9.4) The splitting theorem: if `E` is Borel and no closed subset of `E` carries a nonzero
pseudofunction, then every `S` supported in a closed set `P` is a limit of pseudofunctions supported
in closed subsets of `P \ E`. -/
theorem dense_split (P E : Set 𝕋) (hP : IsClosed P) (hE : MeasurableSet[borel 𝕋] E)
    (hU : ∀ (T : PF) (F : Set 𝕋), IsClosed F → F ⊆ E → SuppIn T F → T = 0)
    (S : PF) (hS : SuppIn S P) (ε : ℝ) (hε : 0 < ε) :
    ∃ (T : PF) (F : Set 𝕋), IsClosed F ∧ F ⊆ P \ E ∧ SuppIn T F ∧ ‖T - S‖ ≤ ε := by
  by_cases hS0 : S = 0
  · exact ⟨0, ∅, isClosed_empty, empty_subset _, suppIn_zero _, by simp [hS0, hε.le]⟩
  let P' : TopologicalSpace.Closeds 𝕋 := ⟨P, hP⟩
  rcases borel_determinacy_interface (positions (.one 0 S P')) (nil_mem_positions _)
    (mem_positions_of_append _) (exists_append_mem_positions S P' hS0 hS)
    (winningSet (.one 0 S P') E) (measurableSet_winningSet S P' E hE) with ⟨σ, h1, h2⟩ | ⟨τ, h1, h2⟩
  · exact (not_one_wins S P' hS E hU σ h1 h2).elim
  · exact exists_of_two_wins S P' hS E τ h1 h2 ε hε

end Uniq
