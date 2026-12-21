/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.PitmanEndpointReversal
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.OrderedMelonMixedStart
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.OrderedMelonMixedEndComplement
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteExtremalPathTransport

/-! # Ordered melon reverse first passage -/

@[expose] public section

open scoped BigOperators NNReal

namespace PathLaws.DL

/-- DOV L:k-line-prior, endpoint-sum step: after reversing time and rows,
consecutive canonical endpoint sums differ by the original rank `k` endpoint.
The zero-based rank `k` corresponds to source row `k + 1` from the top. -/
theorem reverse_melon_endpoint_sum_difference (n k : ℕ) (hk : k ≤ n)
    (T : ℝ≥0) (f : Fin (n + 1) → NonnegativePath)
    (hzero : ∀ i, f i 0 = 0) :
    let g : Fin (n + 1) → NonnegativePath := fun i =>
      ⟨fun s => f i.rev T - f i.rev (T - s),
        continuous_const.sub ((f i.rev).continuous.comp (continuous_const.sub continuous_id))⟩
    (∑ i : Fin (k + 1), pitmanCanonicalAction g ⟨i.val, by omega⟩ T) -
      (∑ i : Fin k, pitmanCanonicalAction f ⟨i.val, by omega⟩ T) =
        pitmanCanonicalAction f ⟨k, by omega⟩ T := by
  -- Canonical endpoint reversal identifies each term of the longer sum.
  dsimp only
  have h := pitmanCanonicalAction_endpoint_reverse n T f hzero
  simp only at h
  simp_rw [h]
  -- The last term of the longer prefix is the selected endpoint.
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  ring

/-- DOV E:revv: reflection preserves disjointness for ordered interval endpoints. -/
theorem disjointFamily_reverse_mixed {n k : ℕ} {ℓ : ℤ} (xy : Fin n → TimeInterval) (z : ℝ)
    (hleft : Monotone (fun i => (xy i).val.1))
    (hright : Monotone (fun i => (xy i).val.2))
    (π : DisjointPathFamily (fun _ : Fin n => k) (fun _ => ℓ) xy)
    (t : ∀ i, jumpSimplex k (xy i)) (ht : ∀ i, HasJumpTimes (π.val i) (t i)) :
    ∃ ρ : DisjointPathFamily (fun _ : Fin n => k) (fun _ => ℓ)
      (fun i => reverseTimeInterval z (xy i.rev)),
      ∀ i, HasJumpTimes (ρ.val i) (reverseJumpSimplexEquiv z (xy i.rev) (t i.rev)) := by
  classical
  -- Reflect each tuple in its own interval and construct its path.
  choose ρ hρ using fun i : Fin n =>
    jump_tuple_has_path ℓ (reverseJumpSimplexEquiv z (xy i.rev) (t i.rev))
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
  -- Reflection exchanges each adjacent pair through the ordered-interval lemma.
  have hd := π.property j
  rw [hja, hjb] at hd
  have hstart : (xy b.rev).val.1 ≤ (xy a.rev).val.1 := by
    apply hleft
    change b.rev.val ≤ a.rev.val
    simp only [Fin.val_rev]
    dsimp [a, b]
    omega
  have hend : (xy b.rev).val.2 ≤ (xy a.rev).val.2 := by
    apply hright
    change b.rev.val ≤ a.rev.val
    simp only [Fin.val_rev]
    dsimp [a, b]
    omega
  exact (adjacentDisjoint_reverse_intervals z (π.val b.rev) (π.val a.rev)
    (t b.rev) (t a.rev) (ht b.rev) (ht a.rev) (ρ b) (ρ a) (hρ b) (hρ a)
    hstart hend).mp hd

/-- DOV E:revv: reflection preserves total family length when the interval
endpoints are ordered. -/
theorem disjointFamilyLength_reverse_mixed_exists {n k : ℕ} {ℓ : ℤ}
    (f : RowProfiles k) (xy : Fin n → TimeInterval) (z : ℝ)
    (hleft : Monotone (fun i => (xy i).val.1))
    (hright : Monotone (fun i => (xy i).val.2))
    (t : DisjointFamilyJumps k ℓ xy) :
    ∃ u : DisjointFamilyJumps k ℓ (fun i => reverseTimeInterval z (xy i.rev)),
      disjointFamilyLength (R_z z f) _ u = disjointFamilyLength f xy t := by
  classical
  -- Reverse the family, then preserve each path length and permute the sum.
  obtain ⟨π, hπ⟩ := t.property
  obtain ⟨ρ, hρ⟩ := disjointFamily_reverse_mixed xy z hleft hright π t.val hπ
  let u : DisjointFamilyJumps k ℓ (fun i => reverseTimeInterval z (xy i.rev)) :=
    ⟨fun i => reverseJumpSimplexEquiv z (xy i.rev) (t.val i.rev), ρ, hρ⟩
  refine ⟨u, ?_⟩
  unfold disjointFamilyLength
  change (∑ i : Fin n, pathLength (R_z z f) (reverseTimeInterval z (xy i.rev))
      (reverseJumpSimplexEquiv z (xy i.rev) (t.val i.rev))) = _
  simp_rw [pathLength_reverse]
  exact Equiv.sum_comp Fin.revPerm (fun i => pathLength f (xy i) (t.val i))

/-- DOV E:revv: reflection preserves attainable family lengths for ordered
interval endpoints, including degenerate intervals. -/
theorem range_disjointFamilyLength_reverse_mixed {n k : ℕ} {ℓ : ℤ}
    (f : RowProfiles k) (xy : Fin n → TimeInterval) (z : ℝ)
    (hleft : Monotone (fun i => (xy i).val.1))
    (hright : Monotone (fun i => (xy i).val.2)) :
    Set.range (disjointFamilyLength (ℓ := ℓ) (R_z z f)
      (fun i => reverseTimeInterval z (xy i.rev))) =
    Set.range (disjointFamilyLength (ℓ := ℓ) f xy) := by
  -- Apply the length-preserving transport twice, using both involutions.
  have hrevleft : Monotone (fun i : Fin n => (reverseTimeInterval z (xy i.rev)).val.1) := by
    intro i j hij
    change z - (xy i.rev).val.2 ≤ z - (xy j.rev).val.2
    have h := hright (Fin.rev_le_rev.mpr hij)
    linarith
  have hrevright : Monotone (fun i : Fin n => (reverseTimeInterval z (xy i.rev)).val.2) := by
    intro i j hij
    change z - (xy i.rev).val.1 ≤ z - (xy j.rev).val.1
    have h := hleft (Fin.rev_le_rev.mpr hij)
    linarith
  ext v
  constructor
  · rintro ⟨t, rfl⟩
    have h := disjointFamilyLength_reverse_mixed_exists (R_z z f)
      (fun i => reverseTimeInterval z (xy i.rev)) z hrevleft hrevright t
    have hxy : (fun i : Fin n => reverseTimeInterval z
        (reverseTimeInterval z (xy i.rev.rev))) = xy := by
      funext i
      simp only [Fin.rev_rev]
      exact reverseTimeInterval_involutive z (xy i)
    rw [hxy, R_z_involutive] at h
    obtain ⟨u, hu⟩ := h
    exact ⟨u, hu⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨u, hu⟩ := disjointFamilyLength_reverse_mixed_exists f xy z hleft hright t
    exact ⟨u, hu⟩

/-- DOV L:rev-wm-fact: row constants preserve mixed-interval family lengths,
extending `disjointFamilyLength_eq_of_row_constants` to individual intervals. -/
theorem disjointFamilyLength_mixed_eq_of_row_constants {n k : ℕ} {ℓ : ℤ}
    (f g : RowProfiles k) (xy : Fin n → TimeInterval) (c : Fin (k + 1) → ℝ)
    (h : ∀ i j s, (xy i).val.1 ≤ s → s ≤ (xy i).val.2 → g j s = c j + f j s)
    (t : DisjointFamilyJumps k ℓ xy) :
    disjointFamilyLength g xy t = disjointFamilyLength f xy t := by
  -- Reuse the common-interval transport on a singleton, then sum over paths.
  obtain ⟨π, hπ⟩ := t.property
  unfold disjointFamilyLength
  apply Finset.sum_congr rfl
  intro i _
  let singleton : DisjointFamilyJumps k ℓ (fun _ : Fin 1 => xy i) :=
    ⟨fun _ => t.val i, ⟨⟨fun _ => π.val i, by intro j; exact Fin.elim0 j⟩,
      fun _ => hπ i⟩⟩
  have hs := disjointFamilyLength_eq_of_row_constants f g (xy i) c
    (fun j s hs ht => h i j s hs ht) singleton
  simpa [disjointFamilyLength] using hs

/-- DOV E:revv: the mixed-family last-passage value is invariant under
simultaneous time and row reversal, by `range_disjointFamilyLength_reverse_mixed`. -/
theorem disjointFamilyLastPassage_reverse_mixed {n k : ℕ} {ℓ : ℤ}
    (f : RowProfiles k) (xy : Fin n → TimeInterval) (z : ℝ)
    (h : DisjointFamilyAdmissible k ℓ xy)
    (hr : DisjointFamilyAdmissible k ℓ (fun i => reverseTimeInterval z (xy i.rev))) :
    disjointFamilyLastPassage (R_z z f) _ hr = disjointFamilyLastPassage f xy h := by
  -- Identical length ranges have identical suprema.
  unfold disjointFamilyLastPassage
  rw [range_disjointFamilyLength_reverse_mixed f xy z h.1 h.2.1]

/-- DOV E:mathfrakf: the backwards first-passage length is zero when its
time interval degenerates, as in L:k-line-prior at `x = 0`. -/
theorem backwardFirstPassage_degenerate {k : ℕ} (f : RowProfiles k)
    (xy : TimeInterval) (hxy : xy.val.1 = xy.val.2) :
    backwardFirstPassage f xy = 0 := by
  -- The attained minimizer has zero length on the collapsed interval.
  obtain ⟨t, ht, _⟩ := backwardFirstPassage_attained f xy
  rw [← ht]
  exact mixed_start_degenerate_path_length k f xy hxy t

/-- DOV E:revv: the mixed-terminal endpoints reflect to the mixed-start
endpoints, with the exceptional interval in the last family position. -/
theorem mixedEndIntervals_reverse (k : ℕ) (x z : ℝ) (hx : 0 ≤ x) (hxz : x < z) :
    let xy := mixedEndIntervals k (z - x) z (by linarith) (by linarith)
    (∀ i : Fin k, reverseTimeInterval z (xy i.castSucc.rev) =
      ⟨(0, z), by linarith⟩) ∧
    reverseTimeInterval z (xy (Fin.last k).rev) = ⟨(x, z), hxz.le⟩ := by
  -- Reversal sends the first terminal exception to the last starting position.
  dsimp only
  constructor
  · intro i
    apply Subtype.ext
    simp only [reverseTimeInterval, mixedEndIntervals, Fin.val_rev, Fin.val_castSucc]
    have hi : k + 1 - (i.val + 1) ≠ 0 := by omega
    simp only [hi, ite_false, sub_self, sub_zero]
  · apply Subtype.ext
    simp [reverseTimeInterval, mixedEndIntervals]

/-- DOV E:revv: the reflected mixed-terminal family is admissible for
the mixed-start endpoints, including the boundary rank. -/
theorem mixedEndIntervals_reverse_admissible {n k : ℕ} (hk : k ≤ n) (ℓ : ℤ)
    (x z : ℝ) (hx : 0 ≤ x) (hxz : x < z) :
    let xy := mixedEndIntervals k (z - x) z (by linarith) (by linarith)
    DisjointFamilyAdmissible n ℓ (fun i => reverseTimeInterval z (xy i.rev)) := by
  dsimp only
  let xy := mixedEndIntervals k (z - x) z (by linarith) (by linarith)
  let uv := fun i : Fin (k + 1) => reverseTimeInterval z (xy i.rev)
  have he := mixedEndIntervals_reverse k x z hx hxz
  change (∀ i : Fin k, uv i.castSucc = ⟨(0, z), by linarith⟩) ∧
    uv (Fin.last k) = ⟨(x, z), hxz.le⟩ at he
  have hleft (i : Fin (k + 1)) : (uv i).val.1 = if i = Fin.last k then x else 0 := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [he.2, ↓reduceIte]
    · have hj : j.castSucc ≠ Fin.last k := by
        intro h
        have hv := congrArg Fin.val h
        simp only [Fin.val_castSucc, Fin.val_last] at hv
        omega
      simp only [hj, ↓reduceIte, he.1 j]
  have hright (i : Fin (k + 1)) : (uv i).val.2 = z := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [he.2]
    · rw [he.1 j]
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    change (uv i).val.1 ≤ (uv j).val.1
    rw [hleft, hleft]
    split_ifs with hi hj
    · exact le_rfl
    · have : j = Fin.last k := le_antisymm (Fin.le_last j) (by simpa only [hi] using hij)
      contradiction
    · exact hx
    · exact le_rfl
  · intro i j _
    change (uv i).val.2 ≤ (uv j).val.2
    rw [hright, hright]
  · -- Reflect an existing mixed-terminal disjoint family and its jump tuples.
    obtain ⟨t⟩ := (mixedEnd_admissible hk (show 0 < z - x by linarith)
      (show z - x ≤ z by linarith) ℓ).2.2
    obtain ⟨π, hπ⟩ := t.property
    have hm := mixedEnd_admissible hk (show 0 < z - x by linarith)
      (show z - x ≤ z by linarith) ℓ
    obtain ⟨ρ, hρ⟩ := disjointFamily_reverse_mixed xy z hm.1 hm.2.1 π t.val hπ
    exact ⟨⟨fun i => reverseJumpSimplexEquiv z (xy i.rev) (t.val i.rev), ρ, hρ⟩⟩

/-- DOV L:k-line-prior. For `n + 1` rows, the source's bottom row is physical
row `0`, and its row `k + 1` from the top is physical row `n - k`.
The canonical action lists rows from the top. The forward path uses the
bottom `n - k + 1` rows in physical order, and the backwards first-passage
simplex uses the top `k + 1` reversed-melon rows in source order.
The input is centered rowwise as in `pitman_greene_endpoint_sum_centered`. -/
theorem ordered_melon_reverse_firstPassage (n k : ℕ) (hk : k ≤ n)
    (x : ℝ) (z : ℝ≥0) (hx : 0 ≤ x) (hxz : x < (z : ℝ))
    (f : Fin (n + 1) → NonnegativePath) :
    let f₀ : Fin (n + 1) → NonnegativePath := fun i =>
      ⟨fun s => f i s - f i 0, (f i).continuous.sub continuous_const⟩
    let g : Fin (n + 1) → NonnegativePath := fun i =>
      ⟨fun s => f i.rev z - f i.rev (z - s),
        continuous_const.sub ((f i.rev).continuous.comp (continuous_const.sub continuous_id))⟩
    lastPassage (k := n - k)
      (fun j => ⟨fun s => pitmanCanonicalAction f₀ (⟨j.val, by omega⟩ : Fin (n + 1)).rev
        (Real.toNNReal s), (pitmanCanonicalAction f₀ (⟨j.val, by omega⟩ : Fin (n +
          1)).rev).continuous.comp continuous_real_toNNReal⟩)
      ⟨(x, (z : ℝ)), hxz.le⟩ =
      pitmanCanonicalAction f₀ ⟨k, by omega⟩ z -
        backwardFirstPassage (k := k)
          (fun i => ⟨fun s => pitmanCanonicalAction g ⟨i.val, i.isLt.trans_le (by omega)⟩
            (Real.toNNReal s),
            (pitmanCanonicalAction g ⟨i.val, i.isLt.trans_le (by omega)⟩).continuous.comp
              continuous_real_toNNReal⟩)
          ⟨((z : ℝ) - x, (z : ℝ)), by linarith⟩ := by
  -- Split the row count into the lower strip and the preceding top ranks.
  let a := n - k
  have hn : n = a + k := by dsimp [a]; omega
  clear_value a
  subst n
  intro f₀ g
  let Z : ℝ := z
  have hτ : 0 < Z - x := sub_pos.mpr hxz
  have hτZ : Z - x ≤ Z := sub_le_self Z hx
  let xy := mixedEndIntervals k (Z - x) Z hτ.le hτZ
  let uv := fun i : Fin (k + 1) => reverseTimeInterval Z (xy i.rev)
  let hend := mixedEnd_admissible hk hτ hτZ (0 : ℤ)
  let hstart := mixedEndIntervals_reverse_admissible hk 0 x Z hx hxz
  have he := mixedEndIntervals_reverse k x Z hx hxz
  change (∀ i : Fin k, uv i.castSucc = ⟨(0, Z), hx.trans hxz.le⟩) ∧
    uv (Fin.last k) = ⟨(x, Z), hxz.le⟩ at he
  let F : RowProfiles (a + k) := fun j =>
    ⟨fun s => f₀ j.rev (Real.toNNReal s),
      (f₀ j.rev).continuous.comp continuous_real_toNNReal⟩
  let G : RowProfiles (a + k) := fun j =>
    ⟨fun s => g j.rev (Real.toNNReal s),
      (g j.rev).continuous.comp continuous_real_toNNReal⟩
  let W (p : Fin (a + k + 1) → NonnegativePath) : RowProfiles (a + k) := fun j =>
    ⟨fun s => pitmanCanonicalAction p j.rev (Real.toNNReal s),
      (pitmanCanonicalAction p j.rev).continuous.comp continuous_real_toNNReal⟩
  have hf₀ : ∀ i, f₀ i 0 = 0 := fun _ => sub_self _
  have hg : ∀ i, g i 0 = 0 := by
    intro i
    simp [g]
  have hzero (p : Fin (a + k + 1) → NonnegativePath) (hp : ∀ i, p i 0 = 0) :
      ∀ j, W p j 0 = 0 := by
    intro j
    simpa only [W, ContinuousMap.coe_mk, Real.toNNReal_zero] using
      pitmanCanonicalAction_zero p hp j.rev
  have horder (p : Fin (a + k + 1) → NonnegativePath) (hp : ∀ i, p i 0 = 0) :
      ∀ j : Fin (a + k), ∀ s ∈ Set.Icc (0 : ℝ) Z, W p j.castSucc s ≤ W p j.succ s := by
    intro j s _
    have hj : (⟨j.succ.rev.val + 1, by
        simp only [Fin.val_rev, Fin.val_succ]; omega⟩ : Fin (a + k + 1)) = j.castSucc.rev := by
      apply Fin.ext
      simp only [Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
      omega
    change pitmanCanonicalAction p j.castSucc.rev (Real.toNNReal s) ≤
      pitmanCanonicalAction p j.succ.rev (Real.toNNReal s)
    simpa only [hj] using
      pitmanCanonicalAction_ordered p hp j.succ.rev
        (by simp only [Fin.val_rev, Fin.val_succ]; omega) (Real.toNNReal s)
  -- E:split-1 evaluates the mixed-start family on the forward melon.
  have hsplit := ordered_melon_mixed_start_split a k 0 x Z hx hxz (W f₀)
    (hzero f₀ hf₀) (horder f₀ hf₀) uv (funext he.1) he.2 hstart
  -- Remove the forward melon on the concrete mixed-start intervals.
  have hstart_nonneg (i : Fin (k + 1)) : 0 ≤ (uv i).val.1 := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [he.2]
      exact hx
    · rw [he.1 j]
  have hforward : disjointFamilyLastPassage F uv hstart =
      disjointFamilyLastPassage (W f₀) uv hstart :=
    pitmanCanonicalAction_multipath 0 f₀ uv hstart hstart_nonneg
  -- On each mixed-terminal interval, the shifted reverse input differs
  -- from signed reversal by the original centered endpoint on that row.
  have hrow (i : Fin (k + 1)) (j : Fin (a + k + 1)) (s : ℝ)
      (hs : (xy i).val.1 ≤ s) (ht : s ≤ (xy i).val.2) :
      G j s = f₀ j z + R_z Z F j s := by
    change 0 ≤ s at hs
    have hright : (xy i).val.2 ≤ Z := by
      change (if i.val = 0 then Z - x else Z) ≤ Z
      split_ifs
      · exact hτZ
      · exact le_rfl
    have hsZ := ht.trans hright
    have hst : Real.toNNReal s ≤ z := by
      apply NNReal.coe_le_coe.mp
      simpa only [Real.coe_toNNReal s hs] using hsZ
    have htime : z - Real.toNNReal s = Real.toNNReal (Z - s) := by
      apply NNReal.eq
      rw [NNReal.coe_sub hst, Real.coe_toNNReal s hs, Real.coe_toNNReal (Z - s) (sub_nonneg.mpr
        hsZ)]
    simp only [G, F, g, f₀, R_z_apply, ContinuousMap.coe_mk, Fin.rev_rev, htime]
    ring
  have hlength : disjointFamilyLength (ℓ := 0) G xy =
      disjointFamilyLength (ℓ := 0) (R_z Z F) xy := by
    funext t
    exact disjointFamilyLength_mixed_eq_of_row_constants _ _ xy (fun j => f₀ j z) hrow t
  have hshift : disjointFamilyLastPassage G xy hend =
      disjointFamilyLastPassage (R_z Z F) xy hend := by
    unfold disjointFamilyLastPassage
    rw [hlength]
  -- E:revv reflects the endpoints and restores the melon on the reverse input.
  have hreflect : disjointFamilyLastPassage (R_z Z F) xy hend =
      disjointFamilyLastPassage F uv hstart := by
    have hxy : (fun i : Fin (k + 1) => reverseTimeInterval Z (uv i.rev)) = xy := by
      funext i
      dsimp only [uv]
      rw [Fin.rev_rev, reverseTimeInterval_involutive]
    have h := disjointFamilyLastPassage_reverse_mixed F uv Z hstart
    exact (hxy ▸ h) hend
  have hreverse : disjointFamilyLastPassage G xy hend =
      disjointFamilyLastPassage (W g) xy hend :=
    pitmanCanonicalAction_multipath 0 g xy hend (fun _ => le_rfl)
  have htransport := hforward.symm.trans (hreflect.symm.trans (hshift.symm.trans hreverse))
  -- E:almost-fp and the complement evaluate the reversed mixed family.
  have hterminal := ordered_melon_mixed_end_complement hk 0 hτ hτZ (W g)
    (hzero g hg) (horder g hg)
  change disjointFamilyLastPassage (W g) xy hend = _ at hterminal
  have htop (p : Fin (a + k + 1) → NonnegativePath) (i : Fin (k + 1)) (s : ℝ) :
      W p ⟨a + k - i.val, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ s =
        pitmanCanonicalAction p ⟨i.val, i.isLt.trans_le (Nat.le_add_left (k + 1) a)⟩ (Real.toNNReal
          s) := by
    have hi : (⟨a + k - i.val, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ : Fin (a + k + 1)).rev =
        ⟨i.val, i.isLt.trans_le (Nat.le_add_left (k + 1) a)⟩ := by
      apply Fin.ext
      simp only [Fin.val_rev, Nat.add_sub_add_right]
      exact Nat.sub_sub_self ((Nat.le_of_lt_succ i.isLt).trans hk)
    change pitmanCanonicalAction p _ (Real.toNNReal s) = _
    rw [hi]
  have hback : mixedEndTopRows hk (W g) =
      (fun i => ⟨fun s => pitmanCanonicalAction g ⟨i.val, i.isLt.trans_le (Nat.le_add_left (k + 1)
        a)⟩ (Real.toNNReal s),
        (pitmanCanonicalAction g ⟨i.val, i.isLt.trans_le (Nat.le_add_left (k + 1)
          a)⟩).continuous.comp continuous_real_toNNReal⟩) := by
    funext i
    apply ContinuousMap.ext
    exact htop g i
  -- E:W-many cancels successive endpoint sums using canonical endpoint reversal.
  have hg₀ : g = (fun i : Fin (a + k + 1) =>
      (⟨fun s => f₀ i.rev z - f₀ i.rev (z - s),
        continuous_const.sub ((f₀ i.rev).continuous.comp (continuous_const.sub continuous_id))⟩ :
        NonnegativePath)) := by
    funext i
    apply ContinuousMap.ext
    intro s
    simp only [g, f₀, ContinuousMap.coe_mk]
    ring
  have hcancel := reverse_melon_endpoint_sum_difference (a + k) k hk z f₀ hf₀
  dsimp only at hcancel
  rw [← hg₀] at hcancel
  have hsum_start : (∑ i : Fin k, W f₀ ⟨a + k - i.val, Nat.lt_succ_of_le (Nat.sub_le _ _)⟩ Z) =
      ∑ i : Fin k, pitmanCanonicalAction f₀ ⟨i.val, by omega⟩ z := by
    apply Finset.sum_congr rfl
    intro i _
    simpa only [Fin.val_castSucc, Z, Real.toNNReal_coe] using htop f₀ i.castSucc Z
  rw [hsum_start, htransport] at hsplit
  simp only [hzero g hg, sub_zero, htop, Z, Real.toNNReal_coe] at hterminal
  rw [hterminal] at hsplit
  have hvalue : lastPassage (prefixRows (a := a) (b := k) (W f₀)) ⟨(x, Z), hxz.le⟩ =
      pitmanCanonicalAction f₀ ⟨k, by omega⟩ z -
        backwardFirstPassage (mixedEndTopRows hk (W g)) ⟨(Z - x, Z), hτZ⟩ := by
    linarith only [hsplit, hcancel]
  -- The bottom strip has exactly `a + 1` rows since `(a + k) - k = a`.
  let stripValue (b : ℕ) (hb : b ≤ a + k) : ℝ :=
    lastPassage (k := b) (fun j => W f₀ ⟨j.val, j.isLt.trans_le (Nat.succ_le_succ hb)⟩)
      ⟨(x, Z), hxz.le⟩
  have hstrip (b : ℕ) (hb : b ≤ a + k) (heq : b = a) :
      stripValue b hb = lastPassage (prefixRows (a := a) (b := k) (W f₀))
        ⟨(x, Z), hxz.le⟩ := by
    subst b
    rfl
  change stripValue (a + k - k) (Nat.sub_le _ _) = _
  rw [hstrip _ (Nat.sub_le _ _) (Nat.add_sub_cancel a k)]
  -- At x = 0 the forward interval is [0,z] and the backwards interval is [z,z].
  by_cases hxzero : x = 0
  · have hdeg : backwardFirstPassage (mixedEndTopRows hk (W g))
        ⟨(Z - x, Z), hτZ⟩ = 0 :=
      backwardFirstPassage_degenerate _ _ (by change Z - x = Z; rw [hxzero, sub_zero])
    rw [hdeg, sub_zero] at hvalue
    rw [hback] at hdeg
    rw [hdeg, sub_zero]
    exact hvalue
  · rw [hback] at hvalue
    exact hvalue

end PathLaws.DL

end
