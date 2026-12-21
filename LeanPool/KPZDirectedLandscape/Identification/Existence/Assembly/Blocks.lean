/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.Existence.Assembly.WedgeUnfold
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteCompositionMonotonicity
import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteExtrema

/-!
# The block structure of NQR's approximate narrow wedges

Nica–Quastel–Remenik's data for a finite wedge are constant on blocks of rows, one block for each
site. A path may start in a lower row and climb at time `0` at no cost, so last passage values
decrease in the start row and only the first row of each block matters. Hence the event that the
reflected Brownian motion at row `n` lies above a threshold is a condition on finitely many last
passage values, one for each site (`le_rbmPosition_nqrWedgeData_iff`).
-/

public section

open Set PathLaws PathLaws.DL

namespace KPZIdentification.Existence.Assembly

open KPZDirectedLandscape KPZIdentification.RBM.TasepLimit KPZIdentification.RBM.LimitKernel

private theorem lastPassage_degenerate_eq_zero {n : ℕ} (f : RowProfiles n) (a : ℝ) :
    lastPassage f ⟨(a, a), le_rfl⟩ = 0 := by
  obtain ⟨γ, hγ, _⟩ := lastPassage_attained_ordinary f ⟨(a, a), le_rfl⟩
  rw [← hγ]
  have he (j : Fin (n + 2)) : Simplex.withEndpoints n a a γ.val j = a := by
    refine Fin.cases rfl (fun i => ?_) j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_last]
    · simp only [Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_castSucc]
      exact le_antisymm (γ.property.1.2 i) (γ.property.1.1 i)
  simp only [pathLength, he, sub_self, Finset.sum_const_zero]

private theorem rbmLastPassage_add (W : ℤ → C(ℝ, ℝ)) {t : ℝ} (ht : 0 ≤ t) (ℓ k : ℕ) :
    rbmLastPassage W ht ℓ (ℓ + k) =
      lastPassage (k := k) (fun j : Fin (k + 1) => W ((ℓ : ℤ) + j)) ⟨(0, t), ht⟩ := by
  have h {m m' : ℕ} (hm : m = m') :
      lastPassage (k := m) (fun j : Fin (m + 1) => W ((ℓ : ℤ) + j)) ⟨(0, t), ht⟩ =
        lastPassage (k := m') (fun j : Fin (m' + 1) => W ((ℓ : ℤ) + j)) ⟨(0, t), ht⟩ := by
    subst hm
    rfl
  exact h (Nat.add_sub_cancel_left ℓ k)

/-- Last passage values decrease in the start row: a path from a higher row extends to a lower one
by jumps at time `0`. -/
theorem rbmLastPassage_anti_start (W : ℤ → C(ℝ, ℝ)) {t : ℝ} (ht : 0 ≤ t) {ℓ ℓ' n : ℕ}
    (h : ℓ' ≤ ℓ) (hn : ℓ ≤ n) : rbmLastPassage W ht ℓ n ≤ rbmLastPassage W ht ℓ' n := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [rbmLastPassage_add W ht (ℓ' + a) b, add_assoc ℓ' a b, rbmLastPassage_add W ht ℓ' (a + b)]
  have hc := lastPassage_common_row_le a b (fun j : Fin (a + b + 1) => W ((ℓ' : ℤ) + j))
    ⟨(0, t), ht⟩ ⟨0, le_rfl, ht⟩
  have h0 := lastPassage_degenerate_eq_zero
    (prefixRows (a := a) (b := b) fun j : Fin (a + b + 1) => W ((ℓ' : ℤ) + j)) 0
  have hrow : (commonRowSuffix (a := a) (b := b) fun j : Fin (a + b + 1) => W ((ℓ' : ℤ) + j)) =
      fun j : Fin (b + 1) => W (((ℓ' + a : ℕ) : ℤ) + j) := by
    funext j
    simp only [commonRowSuffix]
    congr 1
    push_cast
    ring
  rw [hrow] at hc
  have h1 : lastPassage (prefixRows (a := a) (b := b) fun j : Fin (a + b + 1) =>
      W ((ℓ' : ℤ) + j)) (TimeInterval.leftOfSeam ⟨(0, t), ht⟩ ⟨0, le_rfl, ht⟩) = 0 := h0
  rw [h1, zero_add] at hc
  exact hc

/-- The data value of the block of the site `s`. -/
@[expose] noncomputable def wedgeBlockValue (h : FiniteWedge) (ε : TASEP.Positive) (s : ℝ) : ℝ :=
  2 * ε.val⁻¹ * s - ε.val ^ (-(1 / 2) : ℝ) * nqrWedgeHeight h s

/-- For small `ε` the blocks are nonempty and the data are ordered. -/
structure WedgeBlocksOrdered (h : FiniteWedge) (ε : TASEP.Positive) : Prop where
  row_lt : ∀ s ∈ h.sites, ∀ s' ∈ h.sites, s' < s → nqrWedgeRow ε s < nqrWedgeRow ε s'
  value_le : ∀ s ∈ h.sites, ∀ s' ∈ h.sites, s' < s →
    wedgeBlockValue h ε s' ≤ wedgeBlockValue h ε s

variable {h : FiniteWedge} {ε : TASEP.Positive}

theorem nqrRightmostSite_mem (h : FiniteWedge) : nqrRightmostSite h ∈ h.sites :=
  h.sites.max'_mem h.nonempty

theorem WedgeBlocksOrdered.firstRow_le (H : WedgeBlocksOrdered h ε) {s : ℝ} (hs : s ∈ h.sites) :
    nqrWedgeFirstRow h ε ≤ nqrWedgeRow ε s := by
  rw [nqrWedgeFirstRow_eq]
  rcases (h.sites.le_max' s hs).lt_or_eq with hlt | he
  · exact (H.row_lt _ (nqrRightmostSite_mem h) _ hs hlt).le
  · exact (congrArg (nqrWedgeRow ε) he).ge

private theorem activeSet_finite (h : FiniteWedge) (ε : TASEP.Positive) (i : ℕ) :
    {s : ℝ | s ∈ h.sites ∧ nqrWedgeRow ε s ≤ i}.Finite :=
  h.sites.finite_toSet.subset fun _ hs => hs.1

private theorem activeSet_nonempty {i : ℕ} (hi : nqrWedgeFirstRow h ε ≤ i) :
    {s : ℝ | s ∈ h.sites ∧ nqrWedgeRow ε s ≤ i}.Nonempty :=
  ⟨nqrRightmostSite h, nqrRightmostSite_mem h, by rwa [← nqrWedgeFirstRow_eq]⟩

private theorem activeSite_spec {i : ℕ} (hi : nqrWedgeFirstRow h ε ≤ i) :
    nqrWedgeActiveSite h ε i ∈ h.sites ∧ nqrWedgeRow ε (nqrWedgeActiveSite h ε i) ≤ i := by
  rw [nqrWedgeActiveSite_eq]
  exact (activeSet_nonempty hi).csInf_mem (activeSet_finite h ε i)

private theorem activeSite_row (H : WedgeBlocksOrdered h ε) {s : ℝ} (hs : s ∈ h.sites) :
    nqrWedgeActiveSite h ε (nqrWedgeRow ε s) = s := by
  obtain ⟨hm, hr⟩ := activeSite_spec (H.firstRow_le hs)
  refine le_antisymm ?_ (not_lt.mp fun hlt => absurd (H.row_lt _ hs _ hm hlt) (not_lt.mpr hr))
  rw [nqrWedgeActiveSite_eq]
  exact csInf_le (activeSet_finite h ε _).bddBelow ⟨hs, le_rfl⟩

theorem nqrWedgeData_eq_blockValue (h : FiniteWedge) (ε : TASEP.Positive) (r : ℕ) :
    nqrWedgeData h ε r =
      wedgeBlockValue h ε (nqrWedgeActiveSite h ε (r - 1 + nqrWedgeFirstRow h ε)) :=
  nqrWedgeData_eq h ε r

/-- NQR's data are nonincreasing. -/
theorem WedgeBlocksOrdered.data_antitone (H : WedgeBlocksOrdered h ε) (i j : ℕ) (hij : i ≤ j) :
    nqrWedgeData h ε j ≤ nqrWedgeData h ε i := by
  rw [nqrWedgeData_eq_blockValue, nqrWedgeData_eq_blockValue]
  have hle : nqrWedgeActiveSite h ε (j - 1 + nqrWedgeFirstRow h ε) ≤
      nqrWedgeActiveSite h ε (i - 1 + nqrWedgeFirstRow h ε) := by
    rw [nqrWedgeActiveSite_eq, nqrWedgeActiveSite_eq]
    exact csInf_le_csInf (activeSet_finite h ε _).bddBelow
      (activeSet_nonempty (Nat.le_add_left _ _)) fun s hs => ⟨hs.1, hs.2.trans (by omega)⟩
  rcases hle.lt_or_eq with hlt | he
  · exact H.value_le _ (activeSite_spec (Nat.le_add_left _ _)).1 _
      (activeSite_spec (Nat.le_add_left _ _)).1 hlt
  · rw [he]

/-- **Reduction to the first row of each block.** For NQR's approximate narrow wedge, the reflected
Brownian motion at row `n` is at least `b` if and only if `b ≤ X₀ − G` for the paths started in the
first row of each block. -/
theorem le_rbmPosition_nqrWedgeData_iff (H : WedgeBlocksOrdered h ε) (W : ℤ → C(ℝ, ℝ)) {t : ℝ}
    (ht : 0 ≤ t) {n : ℕ} (hn : ∀ s ∈ h.sites, nqrWedgeRow ε s + 1 - nqrWedgeFirstRow h ε ≤ n)
    (b : ℝ) :
    b ≤ rbmPosition W (nqrWedgeData h ε) ht n ↔
      ∀ s ∈ h.sites, b ≤ wedgeBlockValue h ε s -
        rbmLastPassage W ht (nqrWedgeRow ε s + 1 - nqrWedgeFirstRow h ε) n := by
  have hn1 : 1 ≤ n := by
    have h1 := hn _ (nqrRightmostSite_mem h)
    have h2 := H.firstRow_le (nqrRightmostSite_mem h)
    omega
  have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
  unfold rbmPosition
  rw [le_ciInf_iff (Set.finite_range _).bddBelow]
  constructor
  · intro hb s hs
    have hf := H.firstRow_le hs
    have hsn := hn s hs
    have h1 := hb ⟨nqrWedgeRow ε s - nqrWedgeFirstRow h ε, by omega⟩
    have hrow : nqrWedgeRow ε s - nqrWedgeFirstRow h ε + 1 =
        nqrWedgeRow ε s + 1 - nqrWedgeFirstRow h ε := by omega
    simp only [hrow] at h1
    have hidx : nqrWedgeRow ε s + 1 - nqrWedgeFirstRow h ε - 1 + nqrWedgeFirstRow h ε =
        nqrWedgeRow ε s := by omega
    rwa [nqrWedgeData_eq_blockValue, hidx, activeSite_row H hs] at h1
  · intro hb i
    obtain ⟨hm, hr⟩ := activeSite_spec (h := h) (ε := ε)
      (Nat.le_add_left (nqrWedgeFirstRow h ε) ((i : ℕ) + 1 - 1))
    rw [nqrWedgeData_eq_blockValue]
    refine (hb _ hm).trans (sub_le_sub_left (rbmLastPassage_anti_start W ht ?_ i.isLt) _)
    omega

end KPZIdentification.Existence.Assembly

end
