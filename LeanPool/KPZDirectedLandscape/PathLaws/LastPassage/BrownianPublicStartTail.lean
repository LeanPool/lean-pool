/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianPublicTimeTail
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianSliceReadout

/-! # Brownian public start tail -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace PathLaws.DL

/-- Signed reindexing and reversed increments preserve independent Brownian rows,
by `IsTwoSidedBrownianReal.reversed_increments` and `iIndepFun.precomp`. -/
theorem brownian_signed_reversed_rows {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (B : ℤ → Ω → C(ℝ, ℝ))
    (hB : ∀ i, IsTwoSidedBrownianReal (B i) μ) (hind : iIndepFun B μ) :
    (∀ i, IsTwoSidedBrownianReal
      (fun ω => reversedIncrementPath 0 (B (-i) ω)) μ) ∧
    iIndepFun (fun i ω => reversedIncrementPath 0 (B (-i) ω)) μ := by
  -- Negation injectively reindexes the rows; deterministic reversal preserves independence.
  constructor
  · intro i
    exact ((hB (-i)).reversed_increments 0).1
  · exact (hind.precomp (show Function.Injective (fun i : ℤ => -i) from neg_injective)).comp
      (fun _ => reversedIncrementPath 0)
      (fun _ => (continuous_reversedIncrementPath 0).measurable)

/-- Rowwise additive constants cancel from last passage, by `pathLength` and
`lastPassage`; this applies to the zero anchors in signed Brownian reversal. -/
theorem lastPassage_add_row_constants {k : ℕ} (f g : RowProfiles k)
    (xy : TimeInterval) (c : Fin (k + 1) → ℝ)
    (hg : ∀ i x, g i x = f i x + c i) :
    lastPassage g xy = lastPassage f xy := by
  -- Each row contributes a difference, so its additive constant cancels.
  have hlength (t : jumpSimplex k xy) : pathLength g xy t = pathLength f xy t := by
    unfold pathLength
    apply Finset.sum_congr rfl
    intro i _
    rw [hg, hg]
    ring
  -- The two sets of path lengths, and hence their suprema, coincide.
  unfold lastPassage
  congr 1
  exact congrArg Set.range (funext hlength)

/-- Reflect a finite descending row block using `lastPassage_reverse` and
`lastPassage_add_row_constants`, including collapsed intervals. -/
theorem lastPassage_signed_reversal {k : ℕ} (B : ℤ → C(ℝ, ℝ))
    (ℓ : ℤ) (xy : TimeInterval) :
    lastPassage (fun i : Fin (k + 1) => B (ℓ - i.val)) xy =
      lastPassage (fun i : Fin (k + 1) =>
        reversedIncrementPath 0 (B (-(- (ℓ - k) - i.val))))
        (reverseTimeInterval 0 xy) := by
  let f : RowProfiles k := fun i => B (ℓ - i.val)
  let g : RowProfiles k := fun i =>
    reversedIncrementPath 0 (B (-(- (ℓ - k) - i.val)))
  have hrow (i : Fin (k + 1)) : -(- (ℓ - k) - (i.val : ℤ)) = ℓ - i.rev.val := by
    simp only [Fin.val_rev]
    have hi := i.isLt
    omega
  -- Reversal reverses the index; the remaining difference is the row value at zero.
  have hg (i : Fin (k + 1)) (x : ℝ) :
      g i x = R_z 0 f i x + B (ℓ - i.rev.val) 0 := by
    simp only [g, hrow, reversedIncrementPath_apply, R_z_apply, f, zero_sub]
    ring
  -- Cancel these constants and apply the deterministic last-passage reversal.
  exact (lastPassage_reverse 0 f xy).symm.trans
    (lastPassage_add_row_constants (R_z 0 f) g (reverseTimeInterval 0 xy)
      (fun i => B (ℓ - i.rev.val) 0) hg).symm

/-- The start-time increment has the terminal-time tail after signed reversal.
For grid times take `A = t + 2 * x * n ^ (-(1 : ℝ) / 3)`, `H = s - t`,
and labels `ℓ = -nt`, `j = -ns`. The longer block starts at `ℓ + d + 1`.
This uses `brownian_public_terminal_time_increment_tail` and
`lastPassage_signed_reversal`; see `runs/DL-PUBLIC-SLICE-447/spec.md`. -/
theorem brownian_public_start_time_increment_tail (b : ℝ) (hb : 0 < b) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
    ∀ (n H r x y A : ℝ) (hn : 1 ≤ n) (hH : 1 / b ≤ H)
      (hr : 1 / n ≤ r) (hHr : H + r ≤ 2 * b),
    ∀ (hx : |x| ≤ b) (hy : |y| ≤ b),
    ∀ (hscale : 2 * n ^ (-(1 : ℝ) / 3) * (2 * b + 1) ≤ 1 / (2 * b)),
    ∀ (a d : ℕ), (a : ℝ) = n * H → ((d + 1 : ℕ) : ℝ) = n * r →
    ∀ (ℓ j : ℤ), ℓ = j + (a : ℤ) →
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (B : ℤ → Ω → C(ℝ, ℝ)),
    (∀ i, IsTwoSidedBrownianReal (B i) μ) → iIndepFun B μ →
    ∀ m : ℝ, 0 < m →
    let Y := A + H + 2 * (y - x) * n ^ (-(1 : ℝ) / 3)
    let Δ := fun ω => n ^ ((1 : ℝ) / 6) *
      (lastPassage (fun i : Fin (a + d + 1 + 1) =>
        B (ℓ + (d + 1 : ℕ) - i.val) ω)
        ⟨(A - r, Y), by
          have hnpos : 0 < n := by linarith
          have hrpos : 0 < r := lt_of_lt_of_le (one_div_pos.mpr hnpos) hr
          have hg := brownian_public_terminal_time_geometry b n H r x y hb hn
            hH hrpos.le hHr hx hy hscale
          dsimp [Y]
          linarith [hg.1]⟩ - Real.sqrt n * (H + r + Y - (A - r))) -
      n ^ ((1 : ℝ) / 6) *
        (lastPassage (fun i : Fin (a + 1) => B (ℓ - i.val) ω)
          ⟨(A, Y), by
            have hnpos : 0 < n := by linarith
            have hrpos : 0 < r := lt_of_lt_of_le (one_div_pos.mpr hnpos) hr
            have hg := brownian_public_terminal_time_geometry b n H r x y hb hn
              hH hrpos.le hHr hx hy hscale
            dsimp [Y]
            linarith [hg.1]⟩ - Real.sqrt n * (H + Y - A))
    NullMeasurableSet {ω | m * r ^ ((1 : ℝ) / 6) < |Δ ω|} μ ∧
    μ.real {ω | m * r ^ ((1 : ℝ) / 6) < |Δ ω|} ≤
      K * Real.exp (-c * m ^ ((3 : ℝ) / 4)) := by
  -- The terminal estimate supplies constants uniform over the compact regime.
  obtain ⟨K, c, hK, hc, htail⟩ := brownian_public_terminal_time_increment_tail b hb
  refine ⟨K, c, hK, hc, ?_⟩
  intro n H r x y A hn hH hr hHr hx hy hscale a d ha hd ℓ j hℓ Ω _ μ _ B hB hind m hm
  let Y := A + H + 2 * (y - x) * n ^ (-(1 : ℝ) / 3)
  let R : ℤ → Ω → C(ℝ, ℝ) := fun i ω => reversedIncrementPath 0 (B (-i) ω)
  -- Reverse every signed row on the same probability space before applying the tail.
  have hrows := brownian_signed_reversed_rows μ B hB hind
  have hterminal := htail n H r (-y) (-x) (-Y) hn hH hr hHr
    (by simpa only [abs_neg] using hy) (by simpa only [abs_neg] using hx)
    hscale a d ha hd (-j) (-(ℓ + (d + 1 : ℕ))) (by omega)
    μ R hrows.1 hrows.2 m hm
  -- The reflected endpoints are exactly the terminal estimate's endpoints.
  have hendpoint : -Y + H + 2 * (-x - -y) * n ^ (-(1 : ℝ) / 3) = -A := by
    dsimp [Y]
    ring
  have hnpos : 0 < n := by linarith
  have hrpos : 0 < r := lt_of_lt_of_le (one_div_pos.mpr hnpos) hr
  have hAY : A ≤ Y := by
    dsimp [Y]
    have hg := brownian_public_terminal_time_geometry b n H r x y hb hn hH hrpos.le hHr hx hy hscale
    linarith [hg.1]
  have hlong : A - r ≤ Y := by linarith
  -- Both blocks reverse in the same environment, with the terminal row becoming the first row.
  have hlongrev (ω : Ω) :
      lastPassage (fun i : Fin (a + d + 1 + 1) => B (ℓ + (d + 1 : ℕ) - i.val) ω)
        ⟨(A - r, Y), hlong⟩ =
      lastPassage (fun i : Fin (a + d + 1 + 1) => R (-j - i.val) ω)
        ⟨(-Y, -A + r), by linarith⟩ := by
    have h := lastPassage_signed_reversal (k := a + d + 1) (fun i => B i ω) (ℓ + (d + 1 : ℕ))
      (⟨(A - r, Y), hlong⟩ : TimeInterval)
    have hlabel : - (ℓ + (d + 1 : ℕ) - (a + d + 1 : ℕ)) = -j := by omega
    simpa only [hlabel, reverseTimeInterval, zero_sub, neg_sub, R, show r - A = -A + r by ring]
      using h
  have hshortrev (ω : Ω) :
      lastPassage (fun i : Fin (a + 1) => B (ℓ - i.val) ω) ⟨(A, Y), hAY⟩ =
      prefixSliceValue R ⟨a + 1, by omega⟩ (-j) (-Y) (Y - A).toNNReal ω := by
    change lastPassage (fun i : Fin (a + 1) => B (ℓ - i.val) ω) ⟨(A, Y), hAY⟩ =
      lastPassage (fun i : Fin (a + 1) => R (-j - i.val) ω)
        ⟨(-Y, -Y + (Y - A).toNNReal), le_add_of_nonneg_right (Y - A).toNNReal.coe_nonneg⟩
    have h := lastPassage_signed_reversal (k := a) (fun i => B i ω) ℓ
      (⟨(A, Y), hAY⟩ : TimeInterval)
    have hlabel : -(ℓ - (a : ℤ)) = -j := by omega
    simpa only [hlabel, reverseTimeInterval, zero_sub, R, prefixSliceValue,
      Nat.add_sub_cancel, Real.coe_toNNReal _ (sub_nonneg.mpr hAY),
      show -Y + (Y - A) = -A by ring] using h
  -- Transfer the literal event and its probability through the pathwise identities.
  simp only [hendpoint, show -A - -Y = Y - A by ring] at hterminal
  simp only [← hlongrev, ← hshortrev,
    Real.coe_toNNReal _ (sub_nonneg.mpr hAY)] at hterminal
  have hcLong : H + r + (-A + r) - -Y = H + r + Y - (A - r) := by ring
  have hcShort : H + (Y - A) = H + Y - A := by ring
  rw [hcLong, hcShort] at hterminal
  simpa only [Y] using hterminal

end PathLaws.DL
end
