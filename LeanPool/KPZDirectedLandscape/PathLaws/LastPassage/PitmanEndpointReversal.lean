/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteReversal
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteDisjointPathFamilies
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteDisjointFamilyVariationalSplit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PitmanGreeneEndpoint
import Mathlib.Tactic

/-! Finite jump-count preparation for endpoint reversal. -/

@[expose] public section
open scoped BigOperators NNReal

namespace PathLaws.DL

/-- DOV E:jump: immediately to the left of an interior time, the reached jumps
are exactly the jumps strictly before that time, simultaneously for a finite family. -/
theorem finite_jumps_reached_before {ι : Type*} [Finite ι] (t : ι → ℝ)
    {a x : ℝ} (hax : a < x) :
    ∃ u : ℝ, a < u ∧ u < x ∧ ∀ j, (t j ≤ u ↔ t j < x) := by
  let : Fintype ι := Fintype.ofFinite ι
  classical
  -- A finite collection of jumps below x has a common bound below x.
  have hfinite : ∀ s : Finset ι, ∃ u : ℝ, a < u ∧ u < x ∧
      ∀ j ∈ s, t j < x → t j ≤ u := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        obtain ⟨u, hau, hux⟩ := exists_between hax
        exact ⟨u, hau, hux, by simp⟩
    | @insert j s hj ih =>
        obtain ⟨u, hau, hux, hu⟩ := ih
        by_cases ht : t j < x
        · refine ⟨max u (t j), lt_of_lt_of_le hau (le_max_left _ _),
            max_lt hux ht, ?_⟩
          intro i hi hi'
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact le_max_right _ _
          · exact (hu i hi hi').trans (le_max_left _ _)
        · refine ⟨u, hau, hux, ?_⟩
          intro i hi hi'
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact (ht hi').elim
          · exact hu i hi hi'
  obtain ⟨u, hau, hux, hu⟩ := hfinite Finset.univ
  -- Strictness of u < x supplies the converse for every jump.
  exact ⟨u, hau, hux, fun j => ⟨fun hj => lt_of_le_of_lt hj hux,
    fun hj => hu j (Finset.mem_univ j) hj⟩⟩

/-- DOV E:jump: reflection exchanges reached jumps with the complement of
strictly earlier jumps, including jumps at the reflection point. -/
theorem reflected_jump_count {ι : Type*} [Fintype ι] (t : ι → ℝ) (z x : ℝ) :
    (Finset.univ.filter (fun j => t j < x)).card +
      (Finset.univ.filter (fun j => z - t j ≤ z - x)).card = Fintype.card ι := by
  classical
  -- The reflected inequality is precisely the complement of the strict inequality.
  have h : (Finset.univ.filter (fun j => z - t j ≤ z - x)) =
      Finset.univ.filter (fun j => ¬ t j < x) := by
    apply Finset.filter_congr
    intro j _
    constructor <;> intro hj <;> linarith
  rw [h, Finset.card_filter_add_card_filter_not, Finset.card_univ]

/-- DOV E:jump: a path's row equals its initial level less the number of
jump times reached at that time. -/
theorem path_value_eq_sub_reached {k : ℕ} {ℓ : ℤ} {xy : TimeInterval}
    (π : Path k ℓ xy) (t : jumpSimplex k xy) (ht : HasJumpTimes π t)
    (s : Set.Icc xy.val.1 xy.val.2) :
    π.val s = ℓ - ((Finset.univ.filter fun j => t.val j ≤ s.val).card : ℤ) := by
  classical
  -- The path bounds make the number of rows descended an integer between zero and k.
  have hb := path_value_bounds π s
  let n := (ℓ - π.val s).toNat
  have hn : (n : ℤ) = ℓ - π.val s := Int.toNat_of_nonneg (by omega)
  have hnk : n ≤ k := by omega
  -- A jump has been reached exactly when its index precedes that number.
  have hcut (j : Fin k) : t.val j ≤ s.val ↔ j.val < n := by
    have hj := ht j s
    dsimp [rowLevel] at hj
    constructor
    · intro h
      have h' := hj.2 h
      omega
    · intro h
      by_contra hc
      have h' := hj.1 (lt_of_not_ge hc)
      omega
  have hcard : (Finset.univ.filter fun j => t.val j ≤ s.val).card = n := by
    by_cases h : n < k
    · let j : Fin k := ⟨n, h⟩
      have he : (Finset.univ.filter fun j => t.val j ≤ s.val) = Finset.Iio j := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
        exact (hcut i).trans (by rfl)
      rw [he, Fin.card_Iio]
    · have he : (Finset.univ.filter fun j => t.val j ≤ s.val) = Finset.univ := by
        apply Finset.filter_eq_self.mpr
        intro i _
        apply (hcut i).2
        omega
      rw [he, Finset.card_univ, Fintype.card_fin]
      omega
  -- Substitute the count in the descended-row identity.
  rw [hcard]
  omega

/-- DOV E:jump: the reflected jump tuple has the complementary count,
including the reversal of its indices. -/
theorem reverse_jump_count {k : ℕ} (t : Fin k → ℝ) (z x : ℝ) :
    (Finset.univ.filter (fun j => t j < x)).card +
      (Finset.univ.filter (fun j => reverseJumpTuple z t j ≤ z - x)).card = k := by
  classical
  -- Reindex the reflected jumps by the reversing permutation.
  have he : (Finset.univ.filter (fun j => reverseJumpTuple z t j ≤ z - x)).card =
      (Finset.univ.filter (fun j => z - t j ≤ z - x)).card := by
    apply Finset.card_bij (fun j _ => j.rev)
    · intro j hj
      simpa [reverseJumpTuple] using hj
    · intro a _ b _ hab
      exact Fin.rev_injective hab
    · intro b hb
      refine ⟨b.rev, ?_, Fin.rev_rev b⟩
      simpa [reverseJumpTuple] using hb
  rw [he]
  simpa using reflected_jump_count t z x

/-- DOV E:jump and E:j-conds: reflecting the jumps and exchanging two
neighboring paths preserves their strict order on a common time interval. -/
theorem adjacentDisjoint_reverse {k : ℕ} {ℓ : ℤ} {xy : TimeInterval} (z : ℝ)
    (π ρ : Path k ℓ xy) (t u : jumpSimplex k xy)
    (hπ : HasJumpTimes π t) (hρ : HasJumpTimes ρ u)
    (π' ρ' : Path k ℓ (reverseTimeInterval z xy))
    (hπ' : HasJumpTimes π' (reverseJumpSimplexEquiv z xy t))
    (hρ' : HasJumpTimes ρ' (reverseJumpSimplexEquiv z xy u))
    (hd : AdjacentDisjoint π ρ) : AdjacentDisjoint ρ' π' := by
  classical
  intro s hs _
  -- The reflected point is interior to the original common interval.
  have hx : xy.val.1 < z - s ∧ z - s < xy.val.2 := by
    dsimp [reverseTimeInterval] at hs
    constructor <;> linarith [hs.1, hs.2]
  let v : Sum (Fin k) (Fin k) → ℝ := Sum.elim t.val u.val
  -- One earlier time sees all strictly earlier jumps of both paths.
  obtain ⟨a, ha, hax, hcounts⟩ := finite_jumps_reached_before v hx.1
  have hat : a < xy.val.2 := lt_trans hax hx.2
  have htv : (Finset.univ.filter fun j => t.val j ≤ a) =
      Finset.univ.filter (fun j => t.val j < z - s) := by
    apply Finset.filter_congr
    intro j _
    exact hcounts (Sum.inl j)
  have huv : (Finset.univ.filter fun j => u.val j ≤ a) =
      Finset.univ.filter (fun j => u.val j < z - s) := by
    apply Finset.filter_congr
    intro j _
    exact hcounts (Sum.inr j)
  -- The original ordering is a strict inequality of the reached counts.
  have hord := hd a ⟨ha, hat⟩ ⟨ha, hat⟩
  rw [path_value_eq_sub_reached π t hπ, path_value_eq_sub_reached ρ u hρ,
    htv, huv] at hord
  -- Reflection replaces each count by its complement, reversing the inequality.
  have htcount := reverse_jump_count t.val z (z - s)
  have hucount := reverse_jump_count u.val z (z - s)
  rw [path_value_eq_sub_reached ρ' _ hρ', path_value_eq_sub_reached π' _ hπ']
  simp only [sub_sub_cancel] at htcount hucount
  change ℓ - ((Finset.univ.filter fun j => reverseJumpTuple z u.val j ≤ s).card : ℤ) <
    ℓ - ((Finset.univ.filter fun j => reverseJumpTuple z t.val j ≤ s).card : ℤ)
  omega

/-- DOV E:j-conds: reflecting every jump tuple and reversing the family labels
constructs another disjoint family on the reflected common interval. -/
theorem disjointFamily_reverse {n k : ℕ} {ℓ : ℤ} (xy : TimeInterval) (z : ℝ)
    (π : DisjointPathFamily (fun _ : Fin n => k) (fun _ => ℓ) (fun _ => xy))
    (t : Fin n → jumpSimplex k xy) (ht : ∀ i, HasJumpTimes (π.val i) (t i)) :
    ∃ ρ : DisjointPathFamily (fun _ : Fin n => k) (fun _ => ℓ)
      (fun _ => reverseTimeInterval z xy),
      ∀ i, HasJumpTimes (ρ.val i) (reverseJumpSimplexEquiv z xy (t i.rev)) := by
  classical
  -- Construct the reversed paths from their reflected jump tuples.
  choose ρ hρ using fun i : Fin n =>
    jump_tuple_has_path ℓ (reverseJumpSimplexEquiv z xy (t i.rev))
  refine ⟨⟨ρ, ?_⟩, hρ⟩
  intro i
  let a : Fin n := ⟨i.val, by omega⟩
  let b : Fin n := ⟨i.val + 1, by omega⟩
  let j : Fin (n - 1) := ⟨n - 2 - i.val, by omega⟩
  have hja : (⟨j.val, by omega⟩ : Fin n) = b.rev := by
    apply Fin.ext
    simp only [Fin.val_rev]
    dsimp [j, b]
    omega
  have hjb : (⟨j.val + 1, by omega⟩ : Fin n) = a.rev := by
    apply Fin.ext
    simp only [Fin.val_rev]
    dsimp [j, a]
    omega
  -- Adjacent labels exchange order under the reversing permutation.
  have hd := π.property j
  rw [hja, hjb] at hd
  exact adjacentDisjoint_reverse z (π.val b.rev) (π.val a.rev)
    (t b.rev) (t a.rev) (ht b.rev) (ht a.rev) (ρ b) (ρ a) (hρ b) (hρ a) hd

/-- DOV L:rev-wm-fact and E:j-conds: every common-endpoint disjoint family
has a reflected family with the same total length. -/
theorem disjointFamilyLength_reverse_exists {n k : ℕ} {ℓ : ℤ}
    (f : RowProfiles k) (xy : TimeInterval) (z : ℝ)
    (t : DisjointFamilyJumps k ℓ (fun _ : Fin n => xy)) :
    ∃ u : DisjointFamilyJumps k ℓ (fun _ : Fin n => reverseTimeInterval z xy),
      disjointFamilyLength (R_z z f) _ u = disjointFamilyLength f _ t := by
  classical
  -- Reverse both the family labels and all jump tuples.
  obtain ⟨π, hπ⟩ := t.property
  obtain ⟨ρ, hρ⟩ := disjointFamily_reverse xy z π t.val hπ
  let u : DisjointFamilyJumps k ℓ (fun _ : Fin n => reverseTimeInterval z xy) :=
    ⟨fun i => reverseJumpSimplexEquiv z xy (t.val i.rev), ρ, hρ⟩
  refine ⟨u, ?_⟩
  -- Single-path length preservation followed by the family permutation.
  unfold disjointFamilyLength
  change (∑ i : Fin n, pathLength (R_z z f) (reverseTimeInterval z xy)
      (reverseJumpSimplexEquiv z xy (t.val i.rev))) = _
  simp_rw [pathLength_reverse]
  exact Equiv.sum_comp Fin.revPerm (fun i => pathLength f xy (t.val i))

/-- DOV L:rev-wm-fact and E:j-conds: simultaneous reflection preserves the
range of common-endpoint family lengths. -/
theorem range_disjointFamilyLength_reverse {n k : ℕ} {ℓ : ℤ}
    (f : RowProfiles k) (xy : TimeInterval) (z : ℝ) :
    Set.range (disjointFamilyLength (ℓ := ℓ) (R_z z f)
      (fun _ : Fin n => reverseTimeInterval z xy)) =
    Set.range (disjointFamilyLength (ℓ := ℓ) f (fun _ : Fin n => xy)) := by
  -- Apply the forward transport twice and use the two involutions.
  ext v
  constructor
  · rintro ⟨t, rfl⟩
    have h := disjointFamilyLength_reverse_exists (R_z z f)
      (reverseTimeInterval z xy) z t
    have hxy : reverseTimeInterval z (reverseTimeInterval z xy) = xy :=
      reverseTimeInterval_involutive z xy
    have hf : R_z z (R_z z f) = f := R_z_involutive z f
    rw [hxy, hf] at h
    obtain ⟨u, hu⟩ := h
    exact ⟨u, hu⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨u, hu⟩ := disjointFamilyLength_reverse_exists f xy z t
    exact ⟨u, hu⟩

private theorem reversal_endpoint_bounds {k : ℕ} {xy : TimeInterval}
    (t : jumpSimplex k xy) (i : Fin (k + 2)) :
    xy.val.1 ≤ PathLaws.Simplex.withEndpoints k xy.val.1 xy.val.2 t.val i ∧
      PathLaws.Simplex.withEndpoints k xy.val.1 xy.val.2 t.val i ≤ xy.val.2 := by
  -- The extended tuple consists only of jumps and the two endpoints.
  refine Fin.cases ?_ (fun j => ?_) i
  · exact ⟨le_rfl, xy.property⟩
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa only [PathLaws.Simplex.withEndpoints, Fin.succ_last, Fin.cons_last,
        Fin.snoc_last] using And.intro xy.property (le_refl xy.val.2)
    · simpa only [PathLaws.Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_castSucc] using
        And.intro (t.property.1.1 j) (t.property.1.2 j)

/-- DOV L:rev-wm-fact: adding row constants on the time interval preserves
all common-endpoint disjoint-family lengths. -/
theorem disjointFamilyLength_eq_of_row_constants {n k : ℕ} {ℓ : ℤ}
    (f g : RowProfiles k) (xy : TimeInterval) (c : Fin (k + 1) → ℝ)
    (h : ∀ j s, xy.val.1 ≤ s → s ≤ xy.val.2 → g j s = c j + f j s)
    (t : DisjointFamilyJumps k ℓ (fun _ : Fin n => xy)) :
    disjointFamilyLength g _ t = disjointFamilyLength f _ t := by
  -- Each row constant cancels between its entrance and exit times.
  unfold disjointFamilyLength
  apply Finset.sum_congr rfl
  intro i _
  unfold pathLength
  apply Finset.sum_congr rfl
  intro j _
  have ha := reversal_endpoint_bounds (t.val i) j.succ
  have hb := reversal_endpoint_bounds (t.val i) j.castSucc
  rw [h j _ ha.1 ha.2, h j _ hb.1 hb.2]
  ring

/-- DOV E:sWf-melon and L:rev-wm-fact: the endpoint prefix sums of a
zero-start path family and its reversed increments agree. -/
theorem pitman_reversal_prefix_sum (n k : ℕ) (hk : k ≤ n + 1) (ℓ : ℤ)
    (T : ℝ≥0) (f g : Fin (n + 1) → NonnegativePath)
    (hzero : ∀ i, f i 0 = 0)
    (hg : ∀ i s, g i s = f i.rev T - f i.rev (T - s)) :
    (∑ i : Fin k, pitmanCanonicalAction g ⟨i.val, by omega⟩ T) =
      ∑ i : Fin k, pitmanCanonicalAction f ⟨i.val, by omega⟩ T := by
  classical
  let xy : TimeInterval := ⟨(0, (T : ℝ)), T.coe_nonneg⟩
  let F : RowProfiles n := fun j =>
    ⟨fun s => f j.rev (Real.toNNReal s),
      (f j.rev).continuous.comp continuous_real_toNNReal⟩
  let G : RowProfiles n := fun j =>
    ⟨fun s => g j.rev (Real.toNNReal s),
      (g j.rev).continuous.comp continuous_real_toNNReal⟩
  have hxy : reverseTimeInterval (T : ℝ) xy = xy := by
    apply Subtype.ext
    simp [reverseTimeInterval, xy]
  -- The reversed input starts at zero.
  have hgzero : ∀ i, g i 0 = 0 := by
    intro i
    rw [hg]
    simp
  -- On [0,T], the input profiles differ from signed reversal by row constants.
  have hrow : ∀ j s, xy.val.1 ≤ s → s ≤ xy.val.2 →
      G j s = f j T + R_z (T : ℝ) F j s := by
    intro j s hs ht
    change 0 ≤ s at hs
    change s ≤ (T : ℝ) at ht
    have hst : Real.toNNReal s ≤ T := by
      apply NNReal.coe_le_coe.mp
      simpa [Real.toNNReal_of_nonneg hs] using ht
    have htime : T - Real.toNNReal s = Real.toNNReal ((T : ℝ) - s) := by
      apply NNReal.eq
      rw [NNReal.coe_sub hst]
      simp [Real.toNNReal_of_nonneg hs, Real.toNNReal_of_nonneg (sub_nonneg.mpr ht)]
    dsimp [G, F]
    rw [hg, Fin.rev_rev, htime, R_z_apply]
    simp only [Fin.rev_rev, ContinuousMap.coe_mk]
    ring
  -- Row constants cancel, and the reversal preserves the full length range.
  have hlength : disjointFamilyLength (ℓ := ℓ) G (fun _ : Fin k => xy) =
      disjointFamilyLength (ℓ := ℓ) (R_z (T : ℝ) F) (fun _ : Fin k => xy) := by
    funext t
    exact disjointFamilyLength_eq_of_row_constants _ _ xy (fun j => f j T) hrow t
  have hrange := range_disjointFamilyLength_reverse (n := k) (ℓ := ℓ) F xy (T : ℝ)
  rw [hxy] at hrange
  have hsup : disjointFamilyLastPassage G (fun _ : Fin k => xy)
      (endpoint_family_admissible n k hk ℓ (T : ℝ) T.coe_nonneg) =
      disjointFamilyLastPassage F (fun _ : Fin k => xy)
      (endpoint_family_admissible n k hk ℓ (T : ℝ) T.coe_nonneg) := by
    unfold disjointFamilyLastPassage
    rw [hlength, hrange]
  -- Greene's identity converts the two variational values to endpoint sums.
  exact (pitman_greene_endpoint_sum n k hk ℓ T g hgzero).symm.trans
    (hsup.trans (pitman_greene_endpoint_sum n k hk ℓ T f hzero))

/-- BBO Proposition 4.3 and Lemma 5.2: simultaneous coordinate and time
reversal preserves every endpoint of the canonical finite Pitman melon. -/
theorem pitmanCanonicalAction_endpoint_reverse (n : ℕ) (T : ℝ≥0)
    (f : Fin (n + 1) → NonnegativePath) (hzero : ∀ i, f i 0 = 0) :
    let g : Fin (n + 1) → NonnegativePath := fun i =>
      ⟨fun s => f i.rev T - f i.rev (T - s),
        continuous_const.sub ((f i.rev).continuous.comp (continuous_const.sub continuous_id))⟩
    ∀ i, pitmanCanonicalAction g i T = pitmanCanonicalAction f i T := by
  let g : Fin (n + 1) → NonnegativePath := fun i =>
    ⟨fun s => f i.rev T - f i.rev (T - s),
      continuous_const.sub ((f i.rev).continuous.comp (continuous_const.sub continuous_id))⟩
  change ∀ i, pitmanCanonicalAction g i T = pitmanCanonicalAction f i T
  intro i
  -- Consecutive Greene prefix sums differ by the selected coordinate.
  have hsmall := pitman_reversal_prefix_sum n i.val (by omega) 0 T f g hzero (by
    intro j s
    rfl)
  have hlarge := pitman_reversal_prefix_sum n (i.val + 1) (by omega) 0 T f g hzero (by
    intro j s
    rfl)
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hlarge
  have he : (⟨(Fin.last i.val).val, by omega⟩ : Fin (n + 1)) = i := Fin.ext rfl
  simp only [he, Fin.val_castSucc] at hlarge
  linarith

end PathLaws.DL

end
