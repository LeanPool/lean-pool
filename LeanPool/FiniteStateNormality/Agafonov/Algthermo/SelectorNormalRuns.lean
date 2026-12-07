/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.SelectorCyclePotential
public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.SelectionRanks
public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.AdaptiveStateRecurrence
public import LeanPool.FiniteStateNormality.Agafonov.RecurrentComponent
public import LeanPool.FiniteStateNormality.Agafonov.WeightedNormalAlmostSure
public import LeanPool.FiniteStateNormality.Agafonov.NivenBoundary

/-!
# Normal runs of a finite selector

Physical retained counts agree with finite-word selection. Normal
input enters a closed communicating class, and a common forcing word
provides positive lower density of each specified state followed by
any specified finite word.
-/

@[expose] public section



namespace Agafonov.Algthermo

open Filter Topology Multihead
open scoped BigOperators

open Classical in
/-- The one-head selector decides from the physical pre-read state. -/
def selectorPhysicalFlag {b : ℕ} {Q : Type*}
    (S : Selector (Fin b) Q) (x : ℕ → Fin b) (n : ℕ) : Prop :=
  S.keep (S.run S.start (prefixList x n)) = true

open Classical in
/-- Finite-word selection agrees with physical selection, including
the empty horizon. -/
theorem selectorSelect_eq_selectedWord {b : ℕ} {Q : Type*}
    (S : Selector (Fin b) Q) (x : ℕ → Fin b) (n : ℕ) :
    S.select S.start (prefixList x n) =
      selectedWord x (selectorPhysicalFlag S x) n := by
  induction n with
  | zero => simp [selectedWord]
  | succ n ih =>
      rw [AdaptiveMultiheadGambler.prefixList_snoc', Selector.select_append,
        ih, selectedWord_succ]
      by_cases h : selectorPhysicalFlag S x n
      · have hk : S.keep (S.run S.start (prefixList x n)) = true := h
        simp [Selector.select, hk, h]
      · have hk : S.keep (S.run S.start (prefixList x n)) = false := by
          cases he : S.keep (S.run S.start (prefixList x n))
          · rfl
          · exact (h he).elim
        simp [Selector.select, hk, h]

open Classical in
/-- The literal finite-word length is the physical retained count. -/
theorem selectorRetained_eq_length {b : ℕ} {Q : Type*}
    (S : Selector (Fin b) Q) (x : ℕ → Fin b) (n : ℕ) :
    retained (selectorPhysicalFlag S x) n =
      (S.select S.start (prefixList x n)).length := by
  rw [selectorSelect_eq_selectedWord, selectedWord_length]

open Classical in
/-- The physical rank of a word segment increases by the selection
count of that segment, starting at the reached state. -/
theorem selectorRetained_add {b : ℕ} {Q : Type*}
    (S : Selector (Fin b) Q) (x : ℕ → Fin b) (n m : ℕ) :
    retained (selectorPhysicalFlag S x) (n + m) =
      retained (selectorPhysicalFlag S x) n +
        (S.select (S.run S.start (prefixList x n))
          (prefixList (fun i => x (n + i)) m)).length := by
  rw [selectorRetained_eq_length, selectorRetained_eq_length,
    prefix_add, Selector.select_append, List.length_append]

open Classical in
/-- Finite output consistency for the rank-indexed stream. -/
theorem selectorProduces_output {b : ℕ} {Q : Type*}
    (S : Selector (Fin b) Q) (x : ℕ → Fin b) :
    S.Produces x (output x (selectorPhysicalFlag S x)) := by
  intro n
  rw [← selectorRetained_eq_length, selectorSelect_eq_selectedWord,
    selectedWord_eq_output]

open Classical in
/-- A finite shift preserves and reflects ordinary normality. -/
theorem selectorNormal_shift_iff {b : ℕ} (hb : 0 < b)
    (x : ℕ → Fin b) (N : ℕ) :
    IsNormal (fun i => x (N + i)) ↔ IsNormal x := by
  let α := LetterDistribution.uniform b hb
  exact ((isWeightedNormal_uniform_iff hb _).symm).trans
    ((isWeightedNormal_shift_iff α x N).trans
      (isWeightedNormal_uniform_iff hb x))

open Classical in
/-- Each finite word extends to a normal stream. -/
theorem normal_extends_word {b : ℕ} (hb : 0 < b) (u : List (Fin b)) :
    ∃ x : ℕ → Fin b, IsNormal x ∧ prefixList x u.length = u := by
  obtain ⟨y, hy⟩ := exists_isNormal hb
  let x : ℕ → Fin b :=
    fun n => if hn : n < u.length then u[n] else y (n - u.length)
  have htail : (fun i => x (u.length + i)) = y := by
    funext i
    have hnot : ¬ u.length + i < u.length := by omega
    simp [x, hnot]
  have hy' : IsNormal (fun i => x (u.length + i)) := by
    rw [htail]
    exact hy
  refine ⟨x, (selectorNormal_shift_iff hb x u.length).mp hy', ?_⟩
  apply List.ext_getElem
  · exact prefix_length _ _
  · intro i _ hi
    simp only [prefixList, List.getElem_ofFn]
    exact (dite_eq_left hi : (if hn : i < u.length then u[i]
      else y (i - u.length)) = u[i])

open Classical in
private theorem selectorRun_foldl {α Q : Type}
    (S : Selector α Q) (s : Q) (w : List α) :
    S.run s w = w.foldl S.step s := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => exact ih (S.step s a)

open Classical in
/-- A closed letter class contains every finite continuation
of any of its states. -/
theorem selectorClass_run_mem {b q : ℕ}
    (S : Selector (Fin b) (Fin q)) (C : Finset (Fin q))
    (hC : ClosedLetterClass S.step C) (s : Fin q) (hs : s ∈ C)
    (w : List (Fin b)) :
    S.run s w ∈ C := by
  induction w generalizing s with
  | nil => exact hs
  | cons a w ih => exact ih (S.step s a) (hC.2.1 s hs a)

open Classical in
/-- Every normal run enters a reachable terminal letter class. -/
theorem selectorNormal_enters_class {b q : ℕ}
    (S : Selector (Fin b) (Fin q)) (x : ℕ → Fin b) (hx : IsNormal x) :
    ∃ C : Finset (Fin q), ClosedLetterClass S.step C ∧
      ∃ N, S.run S.start (prefixList x N) ∈ C := by
  classical
  obtain ⟨N, hclosed⟩ := S.normal_reaches_closedState hx
  let root := S.run S.start (prefixList x N)
  let C : Finset (Fin q) := Finset.univ.filter (S.Reaches root)
  have hmem (s : Fin q) : s ∈ C ↔ S.Reaches root s := by simp [C]
  have hroot : root ∈ C := (hmem root).2 (Selector.Reaches.refl S root)
  refine ⟨C, ⟨⟨root, hroot⟩, ?_, ?_⟩, N, hroot⟩
  · intro s hs a
    exact (hmem _).2 (((hmem s).1 hs).trans ⟨[a], rfl⟩)
  · intro s hs t ht
    obtain ⟨v, hv⟩ :=
      (hclosed s ((hmem s).1 hs)).trans ((hmem t).1 ht)
    exact ⟨v, (selectorRun_foldl S s v).symm.trans hv⟩

open Classical in
/-- After entry the actual run stays in the same closed letter class. -/
theorem selectorClass_later {b q : ℕ}
    (S : Selector (Fin b) (Fin q)) (C : Finset (Fin q))
    (hC : ClosedLetterClass S.step C) (x : ℕ → Fin b)
    {N n : ℕ} (hN : S.run S.start (prefixList x N) ∈ C)
    (hn : N ≤ n) :
    S.run S.start (prefixList x n) ∈ C := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [prefix_add, Selector.run_append]
  exact selectorClass_run_mem S C hC _ hN _

open Classical in
/-- A finite word forces a visit to a specified state followed by
a specified whole word, simultaneously from every start in the class. -/
theorem selectorClass_common_word {b q : ℕ}
    (S : Selector (Fin b) (Fin q)) (C : Finset (Fin q))
    (hC : ClosedLetterClass S.step C) (t : Fin q) (ht : t ∈ C)
    (v : List (Fin b)) :
    ∃ W : List (Fin b), ∀ s ∈ C, ∃ u z : List (Fin b),
      W = u ++ (v ++ z) ∧ S.run s u = t := by
  classical
  have build : ∀ T : Finset (Fin q), T ⊆ C →
      ∃ W : List (Fin b), ∀ s ∈ T, ∃ u z : List (Fin b),
        W = u ++ (v ++ z) ∧ S.run s u = t := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
        intro _
        exact ⟨[], by simp⟩
    | @insert s T _ ih =>
        intro hsub
        have hsC : s ∈ C := hsub (Finset.mem_insert_self _ _)
        have hTC : T ⊆ C :=
          fun r hr => hsub (Finset.mem_insert_of_mem hr)
        obtain ⟨W, hW⟩ := ih hTC
        have hinside := selectorClass_run_mem S C hC s hsC W
        obtain ⟨a, ha⟩ := hC.2.2 (S.run s W) hinside t ht
        have hroute : S.run (S.run s W) a = t :=
          (selectorRun_foldl S (S.run s W) a).trans ha
        refine ⟨(W ++ a) ++ v, ?_⟩
        intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hrT
        · refine ⟨W ++ a, [], ?_, ?_⟩
          · rw [List.append_nil]
          · rw [Selector.run_append]
            exact hroute
        · obtain ⟨u, z, hdecomp, hrun⟩ := hW r hrT
          refine ⟨u, (z ++ a) ++ v, ?_, hrun⟩
          rw [hdecomp]
          simp only [List.append_assoc]
  exact build C (fun _ hs => hs)

open Classical in
private theorem match_append {b : ℕ} (x : ℕ → Fin b)
    (u v : List (Fin b))
    (h : prefixList x (u.length + v.length) = u ++ v) :
    prefixList x u.length = u ∧
      prefixList (fun j => x (u.length + j)) v.length = v := by
  rw [prefix_add] at h
  exact List.append_inj h (prefix_length x u.length)

open Classical in
private theorem matched_forcing_word {b q : ℕ}
    (S : Selector (Fin b) (Fin q)) (C : Finset (Fin q))
    (hC : ClosedLetterClass S.step C) (x : ℕ → Fin b)
    {N : ℕ} (hN : S.run S.start (prefixList x N) ∈ C)
    (t : Fin q) (v W : List (Fin b))
    (hW : ∀ s ∈ C, ∃ u z : List (Fin b),
      W = u ++ (v ++ z) ∧ S.run s u = t)
    (i : ℕ)
    (hi : prefixList (fun j => x (N + i + j)) W.length = W) :
    ∃ j < N + W.length + 1,
      S.run S.start (prefixList x (i + j)) = t ∧
        prefixList (fun k => x (i + j + k)) v.length = v := by
  have hsC := selectorClass_later S C hC x hN (Nat.le_add_right N i)
  obtain ⟨u, z, he, hrun⟩ := hW _ hsC
  have hlen : W.length = u.length + (v ++ z).length := by
    rw [he, List.length_append]
  rw [hlen, he] at hi
  obtain ⟨hu, hvz⟩ := match_append (fun j => x (N + i + j)) u (v ++ z) hi
  rw [List.length_append] at hvz
  obtain ⟨hv, _⟩ := match_append
    (fun j => x (N + i + (u.length + j))) v z hvz
  refine ⟨N + u.length, by omega, ?_, ?_⟩
  · have htime : i + (N + u.length) = (N + i) + u.length := by omega
    rw [htime, prefix_add, Selector.run_append, hu]
    exact hrun
  · have htime : i + (N + u.length) = (N + i) + u.length := by omega
    rw [htime]
    simpa only [Nat.add_assoc] using hv

open Classical in
private def normalWordIndicator {b : ℕ}
    (x : ℕ → Fin b) (w : List (Fin b)) (i : ℕ) : ℕ :=
  if prefixList (fun j => x (i + j)) w.length == w then 1 else 0

open Classical in
private theorem normalBlockCount_sum {b : ℕ}
    (x : ℕ → Fin b) (w : List (Fin b)) (n : ℕ) :
    blockCount x w n = ∑ i ∈ Finset.range n, normalWordIndicator x w i := by
  induction n with
  | zero => simp [blockCount, normalWordIndicator]
  | succ n ih =>
      simp only [blockCount, List.range_succ, List.countP_append,
        List.countP_singleton, Finset.sum_range_succ, normalWordIndicator] at *
      rw [ih]

open Classical in
private theorem selectorRank_sum (P : ℕ → Prop) (n : ℕ) :
    retained P n = ∑ i ∈ Finset.range n, (if P i then 1 else 0 : ℕ) := by
  classical
  unfold retained
  calc
    _ = ∑ i ∈ (Finset.range n).filter P, (1 : ℕ) := by simp
    _ = _ := by rw [Finset.sum_filter]

open Classical in
private theorem shifted_sum_bound (F : ℕ → ℕ) (m L j : ℕ)
    (hj : j ≤ L) :
    (∑ i ∈ Finset.range m, F (i + j)) ≤
      ∑ i ∈ Finset.range (m + L), F i := by
  have ha : (∑ i ∈ Finset.range m, F (j + i)) ≤
      ∑ i ∈ Finset.range (j + m), F i := by
    rw [Finset.sum_range_add]
    omega
  have hb : (∑ i ∈ Finset.range (j + m), F i) ≤
      ∑ i ∈ Finset.range (m + L), F i :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  simpa only [Nat.add_comm] using le_trans ha hb

open Classical in
/-- A fixed normal word whose occurrences force a hit within a uniformly
bounded forward window gives positive lower physical density of hits. -/
theorem normalWord_forces_density {b : ℕ}
    (hb : 0 < b) (y : ℕ → Fin b) (hy : IsNormal y)
    (w : List (Fin b)) (P : ℕ → Prop) (L : ℕ) (hL : 0 < L)
    (hforce : ∀ i, prefixList (fun j => y (i + j)) w.length = w →
      ∃ j < L, P (i + j)) :
    PositiveDensity P := by
  classical
  let F : ℕ → ℕ := fun i => if P i then 1 else 0
  have hcount (m : ℕ) : blockCount y w m ≤ L * retained P (m + L) := by
    rw [normalBlockCount_sum]
    calc
      _ ≤ ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range L, F (i + j) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hhit : (prefixList (fun j => y (i + j)) w.length == w) = true
        · obtain ⟨j, hj, hp⟩ := hforce i (beq_iff_eq.mp hhit)
          have hs : F (i + j) ≤ ∑ k ∈ Finset.range L, F (i + k) :=
            Finset.single_le_sum (fun k _ => Nat.zero_le (F (i + k)))
              (Finset.mem_range.mpr hj)
          have hsingle : F (i + j) = 1 := ite_eq_left hp
          rw [hsingle] at hs
          simpa [normalWordIndicator, hhit] using hs
        · simp [normalWordIndicator, hhit]
      _ ≤ ∑ j ∈ Finset.range L, ∑ i ∈ Finset.range (m + L), F i := by
        rw [Finset.sum_comm]
        apply Finset.sum_le_sum
        intro j hj
        exact shifted_sum_bound F m L j (le_of_lt (Finset.mem_range.mp hj))
      _ = L * retained P (m + L) := by
        rw [selectorRank_sum]
        change (∑ _ ∈ Finset.range L, ∑ i ∈ Finset.range (m + L), F i) =
          L * ∑ i ∈ Finset.range (m + L), F i
        simp
  obtain ⟨N, hN⟩ := hy w 2 (by decide)
  let D : ℕ := 4 * b ^ w.length * L
  have hD : 0 < D :=
    Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hb _)) hL
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  refine ⟨(D : ℝ)⁻¹, inv_pos.mpr hDR, Filter.eventually_atTop.2
    ⟨max (N + L) (2 * L), ?_⟩⟩
  intro n hn
  have hNL : N + L ≤ n := (le_max_left _ _).trans hn
  have hLL : 2 * L ≤ n := (le_max_right _ _).trans hn
  let m := n - L
  have hmN : N ≤ m := by dsimp [m]; omega
  have hmL : m + L = n := by dsimp [m]; omega
  have hnm : n ≤ 2 * m := by dsimp [m]; omega
  have hnormal := hN m hmN
  have hlo : m ≤ 2 * (b ^ w.length * blockCount y w m) := by omega
  have hup := hcount m
  rw [hmL] at hup
  have hnat : n ≤ D * retained P n := by
    calc
      n ≤ 2 * m := hnm
      _ ≤ 2 * (2 * (b ^ w.length * blockCount y w m)) :=
        Nat.mul_le_mul_left _ hlo
      _ ≤ 2 * (2 * (b ^ w.length * (L * retained P n))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.mul_le_mul_left _ hup))
      _ = D * retained P n := by dsimp [D]; ring
  have hr : (n : ℝ) ≤ (D : ℝ) * (retained P n : ℝ) := by exact_mod_cast hnat
  have hnR : (0 : ℝ) < n := by
    exact_mod_cast (show 0 < n by omega)
  rw [frequency_eq_retained]
  apply (le_div_iff₀ hnR).2
  calc
    (D : ℝ)⁻¹ * (n : ℝ) = (n : ℝ) / (D : ℝ) := by
      rw [div_eq_mul_inv, mul_comm]
    _ ≤ (retained P n : ℝ) :=
      (div_le_iff₀ hDR).2 (hr.trans_eq (mul_comm _ _))

open Classical in
/-- Every whole word immediately after a specified state of the
eventual class occurs with positive lower density. This uses a
common forcing word and counts complete matches, not letter marginals. -/
theorem selectorClass_word_density {b q : ℕ}
    (hb : 0 < b) (S : Selector (Fin b) (Fin q))
    (C : Finset (Fin q)) (hC : ClosedLetterClass S.step C)
    (x : ℕ → Fin b) (hx : IsNormal x) (N : ℕ)
    (hN : S.run S.start (prefixList x N) ∈ C)
    (t : Fin q) (ht : t ∈ C) (v : List (Fin b)) :
    PositiveDensity (fun n =>
      S.run S.start (prefixList x n) = t ∧
        prefixList (fun j => x (n + j)) v.length = v) := by
  obtain ⟨W, hW⟩ := selectorClass_common_word S C hC t ht v
  have htail := (selectorNormal_shift_iff hb x N).mpr hx
  apply normalWord_forces_density hb (fun i => x (N + i)) htail W
    _ (N + W.length + 1) (by omega)
  intro i hi
  exact matched_forcing_word S C hC x hN t v W hW i
    (by simpa only [Nat.add_assoc] using hi)

open Classical in
/-- A retained state in an entered class gives proper output on any
normal continuation. -/
theorem selectorClass_positiveDensity {b q : ℕ}
    (hb : 0 < b) (S : Selector (Fin b) (Fin q))
    (C : Finset (Fin q)) (hC : ClosedLetterClass S.step C)
    (x : ℕ → Fin b) (hx : IsNormal x) (N : ℕ)
    (hN : S.run S.start (prefixList x N) ∈ C)
    (hkept : ∃ s ∈ C, S.keep s = true) :
    PositiveDensity (selectorPhysicalFlag S x) := by
  obtain ⟨s, hs, hk⟩ := hkept
  have hd := selectorClass_word_density hb S C hC x hx N hN s hs []
  apply positiveDensity_mono hd
  intro n hn
  unfold selectorPhysicalFlag
  rw [hn.1]
  exact hk

open Classical in
/-- Proper output cannot occur in an entered class with no kept state. -/
theorem selectorClass_exists_keep {b q : ℕ}
    (S : Selector (Fin b) (Fin q)) (C : Finset (Fin q))
    (hC : ClosedLetterClass S.step C) (x : ℕ → Fin b)
    (N : ℕ) (hN : S.run S.start (prefixList x N) ∈ C)
    (hp : PositiveDensity (selectorPhysicalFlag S x)) :
    ∃ s ∈ C, S.keep s = true := by
  obtain ⟨n, hn⟩ := positiveDensity_retained_unbounded
    (selectorPhysicalFlag S x) hp N
  have hpos : ∃ i, N ≤ i ∧ selectorPhysicalFlag S x i := by
    by_cases hex : ∃ i, N ≤ i ∧ selectorPhysicalFlag S x i
    · exact hex
    · exfalso
      have hsubset : (Finset.range n).filter (selectorPhysicalFlag S x) ⊆
          Finset.range N := by
        intro i hi
        have hflag := (Finset.mem_filter.mp hi).2
        apply Finset.mem_range.mpr
        exact lt_of_not_ge (fun hge => hex ⟨i, hge, hflag⟩)
      have hc : retained (selectorPhysicalFlag S x) n ≤ N := by
        unfold retained
        simpa only [Finset.card_range] using Finset.card_le_card hsubset
      exact (not_lt_of_ge hc) hn
  obtain ⟨i, hi, hk⟩ := hpos
  exact ⟨S.run S.start (prefixList x i),
    selectorClass_later S C hC x hN hi, hk⟩

end Agafonov.Algthermo
