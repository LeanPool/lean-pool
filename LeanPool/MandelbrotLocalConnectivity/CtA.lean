/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Walks

/-!
# The count of the leaves: the mass of the rejected leaves

[Jas26a, Section 3] with free numbers: `g : U_N → U` is branched over the islands only, with at
most `τ` critical values in each island and degree at most `d` on each disk ([Jas26a]: `τ = 8`, `d
= 2 ^ 8`,
`MLC/WalksB.lean`). There is no lower bound for the local widths and no hypothesis about the total
mass of the leaves or about the end of a leaf that does not escape. The tools are in
`MLC/Walks.lean`.
Used for (AL): `notes-review/AL-average.md`, section 3 (package "Count").

* `card_dvd`, `card_critical`, `deg_le_pow`, `deg_prim_pow`: the degrees `2 ^ T` and the number
  `T` of critical values for a tower at the level `T p`.
* `Arcs`, `Base`: the hypotheses. `Base.mass_rejected_le'`: the rejected leaves.
-/

@[expose] public section

open Set MeasureTheory ENNReal
open scoped Finset
open MLC.Walks

noncomputable section
namespace MLC.Ct

/-- `d_* = (d!) ^ ((d!) ^ τ)`, the bound for the order of the local monodromy groups. -/
@[no_expose] def dS (d τ : ℕ) : ℕ := d.factorial ^ (d.factorial ^ τ)

theorem dS_def (d τ : ℕ) : dS d τ = d.factorial ^ (d.factorial ^ τ) := by
  unfold dS
  rfl

attribute [irreducible] dS

/-! ## Degrees in a tower, at the level `T p` -/

/-- `T p` consecutive numbers contain exactly `T` multiples of `p`. -/
theorem card_dvd (p j T : ℕ) (hp : 0 < p) : #{t ∈ Finset.range (T * p) | p ∣ j + t} = T := by
  have hper : Function.Periodic (fun t => p ∣ j + t) p := fun t => by simp [← add_assoc]
  have h0 : ∀ a, #{t ∈ Finset.Ico a (a + p) | p ∣ j + t} = 1 := fun a => by
    rw [Nat.filter_Ico_card_eq_of_periodic _ _ _ hper, Nat.count_eq_card_filter_range,
        Finset.card_eq_one]
    have hj := Nat.mod_lt j hp
    have hd := Nat.div_add_mod j p
    refine ⟨(p - j % p) % p, Finset.ext fun t => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    have e : p ∣ j + t ↔ p ∣ j % p + t := by rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
        Nat.mod_add_mod]
    rw [e]
    rcases Nat.eq_zero_or_pos (j % p) with h2 | h2
    · rw [h2, Nat.sub_zero, Nat.mod_self, Nat.zero_add]
      exact ⟨fun h => Nat.eq_zero_of_dvd_of_lt h.2 h.1, fun h => ⟨h ▸ hp, h ▸ dvd_zero p⟩⟩
    · rw [Nat.mod_eq_of_lt (by omega : p - j % p < p)]
      constructor
      · rintro ⟨h3, c, hc⟩
        have hc2 : c < 2 := by
          by_contra h4
          have : p * 2 ≤ p * c := Nat.mul_le_mul_left _ (by omega)
          omega
        interval_cases c <;> omega
      · rintro rfl
        exact ⟨by omega, by rw [Nat.add_sub_cancel' hj.le]⟩
  induction T with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.range_eq_Ico, ← Finset.Ico_union_Ico_eq_Ico (Nat.zero_le (m * p))
        (Nat.le_add_right _ p), Finset.filter_union,
      Finset.card_union_of_disjoint, h0, ← Finset.range_eq_Ico, ih]
    exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)

lemma card_zero (p : ℕ) [NeZero p] (T : ℕ) (j : ZMod p) : #{t ∈ Finset.range (T * p)
    | (j + (t : ℕ) : ZMod p) = 0} = T := by
  refine Eq.trans (congrArg Finset.card ?_) (card_dvd p j.val T (NeZero.pos p))
  ext t
  simp only [Finset.mem_filter, Finset.mem_range]
  refine and_congr_right fun _ => ?_
  rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [ZMod.natCast_zmod_val]

/-- The critical values `f^{k+1}(c_k)`, `k < T p`, that lie in the island `i`: exactly `T`. -/
theorem card_critical (p : ℕ) [NeZero p] (T : ℕ) (i : ZMod p) : #{k ∈ Finset.range (T * p)
    | ((k : ℕ) + 1 : ZMod p) = i} = T := by
  refine Eq.trans (congrArg Finset.card ?_) (card_zero p T (1 - i))
  ext t
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  rw [← sub_eq_zero]; constructor <;> intro h <;> rw [← h] <;> ring

/-! ## Arcs of the base -/

/--
The base surface `U \ K`: the oriented horizontal arcs of the support `S` with their canonical
weights
(before smoothing), and the local widths. -/
structure Arcs (p : ℕ) [NeZero p] (κ w Wout Cerr : ℝ) where
  /-- oriented horizontal arcs of positive weight -/
  Arc : Type
  /-- finitely many arcs -/
  [fin : Fintype Arc]
  /-- reversal of the orientation -/
  rev : Arc → Arc
  /-- initial end -/
  asrc : Arc → ZMod p
  /-- final end -/
  atgt : Arc → ZMod p
  /-- canonical weight in `U \ K` -/
  X : Arc → ℝ
  /-- canonical weight of the vertical arcs at `K_i` -/
  V : ZMod p → ℝ
  /-- local width `w_i` of `K_i` -/
  lw : ZMod p → ℝ
  /-- bookkeeping -/
  rev_rev : ∀ α, rev (rev α) = α
  /-- bookkeeping -/
  asrc_rev : ∀ α, asrc (rev α) = atgt α
  /-- weights do not depend on the orientation -/
  X_rev : ∀ α, X (rev α) = X α
  /-- weights are not negative -/
  X_nonneg : ∀ α, 0 ≤ X α
  /-- weights are not negative -/
  V_nonneg : ∀ i, 0 ≤ V i
  /-- an arc diagram has at most `3 |χ| ≤ 3p` arcs. `ACCEPTED` [Kah06, 2.2] -/
  card_arc : Fintype.card Arc ≤ 6 * p
  /-- `w` is the common scale of the local widths -/
  w_pos : 0 < w
  /-- the dilatation, assumed at most `1.05` in Theorem 3.1 -/
  κ_ge : 1 ≤ κ
  /-- assumption of Theorem 3.1 -/
  κ_le : κ ≤ 1.05
  /--
  `X|K_i ≤ w_i`, an arc with both ends at `K_i` counted twice. PREPRINT of other authors, not
  refereed [KL26, Thm 3.9], 2.3(d)
  -/
  inc_le : ∀ i, ∑ α with asrc α = i, X α + V i ≤ lw i
  /-- Lemma 2.2. `NEW` (McMullen's comparison argument) -/
  lw_le : ∀ i, lw i ≤ κ * w
  /--
  `∑ (w_i - X|K_i) = O(p)` with an absolute constant. PREPRINT of other authors, not refereed
  [KL26, Thm 3.9; KKL26, Thm A.3]; both are
    preprints of 2026 -/
  err : ∑ i, (lw i - (∑ α with asrc α = i, X α + V i)) ≤ Cerr * p
  /-- `‖X^v‖ ≤ W_out = 1/mod(A)`, first claim of Lemma 2.4. `NEW` (length-area, textbook) -/
  vert : ∑ i, V i ≤ Wout

attribute [instance] Arcs.fin

namespace Arcs
variable {p : ℕ} [NeZero p] {κ w Wout Cerr : ℝ} (S : Arcs p κ w Wout Cerr)

/-- `‖X^h‖`: every arc has two orientations. -/
def horiz : ℝ := (∑ α, S.X α) / 2

lemma sum_inc : ∑ i, ∑ α with S.asrc α = i, S.X α = ∑ α, S.X α :=
  Finset.sum_fiberwise _ _ _

/-- **Lemma 2.4**, upper bound. -/
theorem horiz_le : S.horiz ≤ p * κ * w / 2 :=
  by
  have h1 : ∑ i, (∑ α with S.asrc α = i, S.X α + S.V i) ≤ ∑ _i : ZMod p, κ * w :=
    Finset.sum_le_sum fun i _ => (S.inc_le i).trans (S.lw_le i)
  rw [Finset.sum_add_distrib, S.sum_inc, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul] at h1
  have h2 : 0 ≤ ∑ i, S.V i := Finset.sum_nonneg fun i _ => S.V_nonneg i
  rw [horiz]; linarith

/-- At most `⌊2/a⌋` oriented arcs of weight at least `a w` start at each end. -/
lemma card_big_src {a : ℝ} (ha : 0 < a) (i : ZMod p) :
    (Finset.univ.filter fun α => S.asrc α = i ∧ a * w ≤ S.X α).card ≤ nb a :=
  by
  refine Nat.le_floor ?_
  rw [le_div_iff₀ ha]
  have h1 :
    ((Finset.univ.filter fun α => S.asrc α = i ∧ a * w ≤ S.X α).card : ℝ) * (a * w) ≤
      ∑ α with S.asrc α = i, S.X α :=
    by
    rw [← nsmul_eq_mul]
    refine
      (Finset.card_nsmul_le_sum _ S.X _ fun α hα => (Finset.mem_filter.1 hα).2.2).trans ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun α hα => ?_) fun α _ _ => S.X_nonneg α
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hα).2.1⟩
  have h2 := S.inc_le i
  have h3 := S.lw_le i
  have h4 := S.V_nonneg i
  have h5 :
    ((Finset.univ.filter fun α => S.asrc α = i ∧ a * w ≤ S.X α).card : ℝ) * a * w ≤ 2 * w :=
    by nlinarith [S.κ_le, S.w_pos]
  exact le_of_mul_le_mul_right h5 S.w_pos

lemma card_big_tgt {a : ℝ} (ha : 0 < a) (i : ZMod p) :
    (Finset.univ.filter fun α => S.atgt α = i ∧ a * w ≤ S.X α).card ≤ nb a := by
  refine le_trans (Finset.card_le_card_of_injOn S.rev (fun α hα => ?_) fun α _ β _ h => ?_)
    (S.card_big_src ha i)
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hα ⊢
    rw [S.asrc_rev, S.X_rev]; exact hα
  · rw [← S.rev_rev α, h, S.rev_rev]

/--
The sum over the ends of the quantity (3.1) of Lemma 3.2 for the arcs of weight at least `t`.
-/
lemma sum_omega_le {t : ℝ} (ht : 0 ≤ t) :
    ∑ i,
        (S.lw i - ∑ α with S.asrc α = i ∧ t ≤ S.X α, S.X α +
            2 * (Finset.univ.filter fun α => S.asrc α = i ∧ t ≤ S.X α).card +
          2) ≤
      (Cerr + 14) * p + Wout + 6 * p * t :=
  by
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hc : (Fintype.card S.Arc : ℝ) ≤ 6 * p := by exact_mod_cast S.card_arc
  have h1 := S.err
  have h2 := S.vert
  have e1 :
    ∀ i,
      ∑ α with S.asrc α = i, S.X α =
        ∑ α with S.asrc α = i ∧ t ≤ S.X α, S.X α +
          ∑ α with S.asrc α = i ∧ ¬t ≤ S.X α, S.X α :=
    fun i => by
    rw [←
      Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun α => S.asrc α = i)
        (fun α => t ≤ S.X α),
      Finset.filter_filter, Finset.filter_filter]
  have e2 : ∑ i, ∑ α with S.asrc α = i ∧ ¬t ≤ S.X α, S.X α ≤ 6 * p * t :=
    by
    have : ∀ i, ∑ α with S.asrc α = i ∧ ¬t ≤ S.X α, S.X α ≤ ∑ α with S.asrc α = i, t :=
      fun i => by
      rw [← Finset.filter_filter]
      refine
        (Finset.sum_le_sum fun α hα => (not_le.1 (Finset.mem_filter.1 hα).2).le).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => ht
    refine (Finset.sum_le_sum fun i _ => this i).trans ?_
    rw [Finset.sum_fiberwise Finset.univ S.asrc fun _ => t, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc ht
  have e3 :
    ∑ i, ((Finset.univ.filter fun α => S.asrc α = i ∧ t ≤ S.X α).card : ℝ) ≤ 6 * p :=
    by
    refine le_trans ?_ hc
    have :
      ∀ i,
        ((Finset.univ.filter fun α => S.asrc α = i ∧ t ≤ S.X α).card : ℝ) ≤
          ∑ α with S.asrc α = i, (1 : ℝ) :=
      fun i => by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have :
        (Finset.univ.filter fun α => S.asrc α = i ∧ t ≤ S.X α) ⊆
          Finset.univ.filter fun α => S.asrc α = i :=
        fun α hα => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hα).2.1⟩
      exact_mod_cast Finset.card_le_card this
    refine (Finset.sum_le_sum fun i _ => this i).trans ?_
    rw [Finset.sum_fiberwise Finset.univ S.asrc fun _ => (1 : ℝ)]; simp
  simp only [e1] at h1
  have e4 : ∑ _i : ZMod p, (2 : ℝ) = 2 * p := by simp [ZMod.card, mul_comm]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h1 ⊢
  rw [e4]; linarith

lemma omega_nonneg (t : ℝ) (i : ZMod p) :
    0 ≤ S.lw i - ∑ α with S.asrc α = i ∧ t ≤ S.X α, S.X α +
      2 * (Finset.univ.filter fun α => S.asrc α = i ∧ t ≤ S.X α).card + 2 := by
  have h1 : ∑ α with S.asrc α = i ∧ t ≤ S.X α, S.X α ≤ ∑ α with S.asrc α = i, S.X α :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun α hα => Finset.mem_filter.2
      ⟨Finset.mem_univ _, (Finset.mem_filter.1 hα).2.1⟩) fun α _ _ => S.X_nonneg α
  have h2 := S.inc_le i
  have h3 := S.V_nonneg i
  have : (0 : ℝ) ≤ 2 * (Finset.univ.filter fun α => S.asrc α = i ∧ t ≤ S.X α).card := by positivity
  linarith

end Arcs

/-! ## The pullback, the disks, the segments and the leaves -/

/-- A branched covering `g : U_N → U`, branched over the islands `K_i` only, with at most `τ`
critical values in each `K_i` and of degree at most `d` on each disk, and
a family of lifted horizontal leaves. For (AL): `g = 𝐟^{τp}`, `d = 2^τ`.

`Leaf` is any set of leaves; `μ` is the transverse measure. Only non-trivial segments are
recorded. The constants do not depend on `p`. -/
structure Base (p : ℕ) [NeZero p] (τ d : ℕ) (κ w Wout Cerr : ℝ) extends Arcs p κ w Wout Cerr where
  /-- the `2^N` sheets of `g`; their number is never used -/
  Sheet : Type
  /-- `g` has finite degree -/
  [finSheet : Finite Sheet]
  /-- number of critical values of `g` -/
  nc : ℕ
  /-- the island that contains the `k`-th critical value -/
  idx : ℕ → ZMod p
  /-- at most `τ` critical values in each island -/
  card_idx : ∀ i, #{k ∈ Finset.range nc | idx k = i} ≤ τ
  /-- `loop k` is the monodromy of `g` around the `k`-th critical value, `k < nc` -/
  loop : ℕ → Equiv.Perm Sheet
  /-- `U_N` is connected. `ACCEPTED` -/
  trans : ∀ x y : Sheet, ∃ h ∈ Subgroup.closure (loop '' {k | k < nc}), h x = y
  /-- components of `g⁻¹(B)` -/
  Disk : Type
  /-- `Y` lies over `B_{ov Y}` -/
  ov : Disk → ZMod p
  /-- the disk over `B_i` that contains the sheet `x` -/
  dk : ZMod p → Sheet → Disk
  /-- bookkeeping -/
  over_dk : ∀ i x, ov (dk i x) = i
  /-- every disk contains a sheet. `ACCEPTED` (covering theory) -/
  dk_surj : ∀ Y, ∃ x, dk (ov Y) x = Y
  /-- disks over `B_i` are the orbits of the local monodromy group. `ACCEPTED` (covering theory) -/
  dk_eq : ∀ i x y, dk i x = dk i y ↔
    y ∈ MulAction.orbit (Subgroup.closure (loop '' {k | k < nc ∧ idx k = i})) x
  /-- the degree of `g` on the disk -/
  deg : Disk → ℕ
  /-- the degrees are bounded -/
  deg_le : ∀ Y, deg Y ≤ d
  /-- the size of an orbit is the degree of `g` on the disk. `ACCEPTED` (covering theory) -/
  comp_deg : ∀ i x, (MulAction.orbit
    (Subgroup.closure (loop '' {k | k < nc ∧ idx k = i})) x).ncard =
      deg (dk i x)
  /-- the primary disk over `B_i`: the one that contains the copy of `K_i` -/
  prim : ZMod p → Disk
  /-- the primary disk over `B_i` lies over `B_i` -/
  over_prim : ∀ i, ov (prim i) = i
  /-- oriented classes of non-trivial segments in `Z_N` -/
  Seg : Type
  /-- initial disk -/
  sSrc : Seg → Disk
  /-- final disk; `none` for a segment to the end of an escaping lift -/
  sTgt : Seg → Option Disk
  /-- image under `g`, if it is an oriented arc of the support `S` -/
  proj : Seg → Option Arc
  /-- `g` maps the initial end to the initial end -/
  proj_src : ∀ s α, proj s = some α → asrc α = ov (sSrc s)
  /-- `g` maps the final end to the final end -/
  proj_tgt : ∀ s α, proj s = some α → ∃ Y, sTgt s = some Y ∧ ov Y = atgt α
  /-- Lemma 3.4(a). `ACCEPTED` (path lifting) -/
  lift_card : ∀ Y α, {s | sSrc s = Y ∧ proj s = some α}.encard ≤ deg Y
  /-- the leaves -/
  Leaf : Type
  /-- their σ-algebra -/
  [mLeaf : MeasurableSpace Leaf]
  /-- the transverse measure -/
  μ : Measure Leaf
  /-- the canonical weights are finite -/
  [finμ : IsFiniteMeasure μ]
  /-- the transverse measure has no atoms -/
  noatom : ∀ ℓ, μ {ℓ} = 0
  /-- the lift of `ℓ` starts at the primary disk over `B_{start ℓ}` -/
  start : Leaf → ZMod p
  /-- number of non-trivial segments, finite by transversality. `NEW` (Section 3.2, Sard and
  Fubini) -/
  slen : Leaf → ℕ
  /-- no walk is empty: a trimmed lift is not homotopic into its starting disk. `NEW` (Section
  3.2) -/
  slen_pos : ∀ ℓ, 0 < slen ℓ
  /-- the non-trivial segments in order -/
  seg : Leaf → ℕ → Seg
  /-- the first one leaves the starting disk -/
  seg_start : ∀ ℓ, sSrc (seg ℓ 0) = prim (start ℓ)
  /-- each segment starts at the disk where the one before it ends; trivial segments do not change
  the disk (Section
  3.3) -/
  chain : ∀ ℓ n, n + 1 < slen ℓ → sTgt (seg ℓ n) = some (sSrc (seg ℓ (n + 1)))
  /-- the part of a lift that is counted starts after its last point in the primary disks, or it
  ends at the next one. `NEW` (Section 3.2) -/
  trim : ∀ ℓ n, 1 ≤ n → n < slen ℓ → ∀ i, sSrc (seg ℓ n) ≠ prim i
  /-- heights over which the `n`-th segment runs -/
  piece : Leaf → ℕ → Set ℝ
  /-- measurability -/
  piece_meas : ∀ ℓ n, MeasurableSet (piece ℓ n)
  /-- heights lie in `(0,1)` -/
  piece_sub : ∀ ℓ n, piece ℓ n ⊆ Ioo 0 1
  /-- distinct segments of one lift have disjoint interiors -/
  piece_disj : ∀ ℓ n n', n < slen ℓ → n' < slen ℓ → n ≠ n' → Disjoint (piece ℓ n) (piece ℓ n')
  /-- `U_N` with its area; `flow` is the family of trimmed lifts through `φ = ι`. `ACCEPTED`,
  given the lifting of
  Section 3.2 -/
  UN : Type
  /-- its σ-algebra -/
  [mUN : MeasurableSpace UN]
  /-- its area -/
  AN : Measure UN
  /-- the family of trimmed lifts; see `UN` -/
  flow : Flow μ AN (ENNReal.ofReal κ)
  /-- **Lemma 3.2** with the remark after it (lifts of `F` at a disk of degree `δ`) and the
  smoothing (error 2).
  `NEW`; the estimate in the annular cover is proved in `end_length`, `end_area`, `end_area_one`.
  The rest, lifting
  to the annular cover and pushing the metric down, is textbook -/
  end_metric : ∀ (Y : Disk) (F : Finset Arc), (∀ α ∈ F, asrc α = ov Y) →
    ∃ ρ : UN → ℝ≥0∞, Measurable ρ ∧
      ∫⁻ y, ρ y ^ 2 ∂AN ≤ ENNReal.ofReal (deg Y *
        (lw (ov Y) - ∑ α ∈ F, X α + 2 * #F + 2)) ∧
      ∀ ℓ n, n < slen ℓ → sSrc (seg ℓ n) = Y → (∀ α ∈ F, proj (seg ℓ n) ≠ some α) →
        1 ≤ flow.len ρ ℓ (piece ℓ n)
attribute [instance] Base.finSheet Base.mLeaf Base.finμ Base.mUN

namespace Base
variable {p : ℕ} [NeZero p] {τ d : ℕ} {κ w Wout Cerr : ℝ} (B : Base p τ d κ w Wout Cerr)

/-- The local monodromy group of `g` over the disk `B_i`. -/
def H (i : ZMod p) : Subgroup (Equiv.Perm B.Sheet) :=
  Subgroup.closure (B.loop '' {k | k < B.nc ∧ B.idx k = i})

/-- The monodromy group of `g`, which is the deck group of the Galois closure. -/
def Mon : Subgroup (Equiv.Perm B.Sheet) := Subgroup.closure (B.loop '' {k | k < B.nc})

/-- The disks met by the trimmed lift of `ℓ`, in order. -/
def dvis (ℓ : B.Leaf) : ℕ → Option B.Disk := vis B.sSrc B.sTgt (B.seg ℓ)

/-- A non-trivial segment is allowed for the cutoff `a`. -/
def Allowed (a : ℝ) (s : B.Seg) : Prop := ∃ α, B.proj s = some α ∧ a * w ≤ B.X α

/--
`ℓ` is rejected if, while it has met at most `m` distinct disks (its start included), it uses a
segment that
is not allowed for the cutoff of that number. -/
def Rejected (m : ℕ) (a : ℕ → ℝ) : Set B.Leaf :=
  {ℓ |
    ∃ n < B.slen ℓ,
      #(met (B.dvis ℓ) n) ≤ m ∧ ¬B.Allowed (a #(met (B.dvis ℓ) n)) (B.seg ℓ n)}

/-- `ℓ` reaches `m` distinct disks other than its start. -/
def Reaches (m : ℕ) : Set B.Leaf := {ℓ | ∃ n ≤ B.slen ℓ, m + 1 ≤ #(met (B.dvis ℓ) n)}

/-- The leaves of Proposition 3.10. -/
def Long (m : ℕ) (a : ℕ → ℝ) : Set B.Leaf := {ℓ | ℓ ∉ B.Rejected m a ∧ ℓ ∈ B.Reaches m}

lemma hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)

lemma deg_pos (Y : B.Disk) : 0 < B.deg Y := by
  obtain ⟨x, hx⟩ := B.dk_surj Y
  rw [← hx, ← B.comp_deg]
  exact (Set.ncard_pos (Set.toFinite _)).2 ⟨x, MulAction.mem_orbit_self x⟩

include B in
lemma d_pos : 0 < d := (B.deg_pos (B.prim 0)).trans_le (B.deg_le _)

lemma orbit_le (i : ZMod p) (x : B.Sheet) : (MulAction.orbit (B.H i) x).ncard ≤ d := by
  rw [H, B.comp_deg]; exact B.deg_le _

/-- **Lemma 3.6**: the local monodromy groups have order at most `d_* = (d!)^((d!)^τ)`. -/
theorem card_H_le (i : ZMod p) : Nat.card (B.H i) ≤ dS d τ := by
  rw [dS_def]
  have hset : {k | k < B.nc ∧ B.idx k = i} =
      ↑((Finset.range B.nc).filter fun k : ℕ => B.idx k = i) := by
    ext k; simp
  have hfin : {k | k < B.nc ∧ B.idx k = i}.Finite := by
    rw [hset]; exact Finset.finite_toSet _
  refine card_closure_le _ (hfin.image _) ?_ (B.orbit_le i)
  refine (Set.ncard_image_le hfin).trans ?_
  rw [hset, Set.ncard_coe_finset]; exact B.card_idx i

lemma dvis_zero (ℓ : B.Leaf) : B.dvis ℓ 0 = some (B.prim (B.start ℓ)) := by
  rw [← B.seg_start]; rfl

lemma dvis_eq (ℓ : B.Leaf) {n : ℕ} (hn : n < B.slen ℓ) :
    B.dvis ℓ n = some (B.sSrc (B.seg ℓ n)) := by
  cases n with
  | zero => rfl
  | succ n => exact B.chain ℓ n hn

/-- The disks over `B_i` at the end of `k` allowed segments from the primary disks. -/
lemma encard_reach_over_le {a : ℝ} (ha : 0 < a) :
    ∀ (k : ℕ) (i : ZMod p),
      {Y | Y ∈ Reach B.sSrc B.sTgt (B.Allowed a) (range B.prim) k ∧ B.ov Y = i}.encard ≤
        ((nb a * d) ^ k : ℕ)
  | 0, i =>
    by
    have :
      {Y | Y ∈ Reach B.sSrc B.sTgt (B.Allowed a) (range B.prim) 0 ∧ B.ov Y = i} ⊆
        {B.prim i} :=
      by
      rintro Y ⟨⟨j, rfl⟩, hj⟩
      rw [B.over_prim] at hj; rw [hj]; rfl
    refine (encard_le_encard this).trans ?_
    simp
  | k + 1, i =>
    by
    have h1 :
      some ''
          {Y | Y ∈ Reach B.sSrc B.sTgt (B.Allowed a) (range B.prim) (k + 1) ∧ B.ov Y = i} ⊆
        B.sTgt ''
          ⋃
            α ∈
              ((Finset.univ.filter fun α => B.atgt α = i ∧ a * w ≤ B.X α : Finset B.Arc) :
                Set B.Arc),
            ⋃
              Y ∈
                {Y |
                  Y ∈ Reach B.sSrc B.sTgt (B.Allowed a) (range B.prim) k ∧
                    B.ov Y = B.asrc α},
              {s | B.sSrc s = Y ∧ B.proj s = some α} :=
      by
      rintro _ ⟨Y, ⟨⟨s, hs, ⟨α, hα, hX⟩, hY⟩, hi⟩, rfl⟩
      refine
        ⟨s,
          mem_iUnion₂.2
            ⟨α, ?_, mem_iUnion₂.2 ⟨B.sSrc s, ⟨hs, (B.proj_src s α hα).symm⟩, rfl, hα⟩⟩,
          hY⟩
      obtain ⟨Y', h1, h2⟩ := B.proj_tgt s α hα
      rw [hY] at h1; obtain rfl := Option.some.inj h1
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact ⟨h2.symm.trans hi, hX⟩
    rw [← (Option.some_injective B.Disk).encard_image]
    refine (encard_le_encard h1).trans ((encard_image_le _ _).trans ?_)
    refine
      (encard_biUnion_le (a := nb a) (b := (nb a * d) ^ k * d) ?_ fun α _ => ?_).trans
        (le_of_eq ?_)
    · rw [encard_coe_eq_coe_finsetCard]; exact_mod_cast B.card_big_tgt ha _
    · exact
        encard_biUnion_le (encard_reach_over_le ha k _) fun Y _ =>
          (B.lift_card Y α).trans (by exact_mod_cast B.deg_le Y)
    · congr 1; ring

/-- `M_s` of Lemma 3.5, with `⌊2/a⌋` in place of `2/a`. -/
def Mn (d : ℕ) (a : ℕ → ℝ) (s : ℕ) : ℕ := ∑ k ∈ Finset.range s, (nb (a (s - 1)) * d) ^ k

/-- The mass of the leaves that leave `Y` by a segment that is not allowed. -/
lemma mass_exit_le {a : ℝ} (Y : B.Disk) :
    B.μ {ℓ | ∃ n < B.slen ℓ, B.sSrc (B.seg ℓ n) = Y ∧ ¬B.Allowed a (B.seg ℓ n)} ≤
      ENNReal.ofReal
        (κ *
          (d *
            (B.lw (B.ov Y) - ∑ α with B.asrc α = B.ov Y ∧ a * w ≤ B.X α, B.X α +
                2 * (Finset.univ.filter fun α => B.asrc α = B.ov Y ∧ a * w ≤ B.X α).card +
              2))) :=
  by
  have hκ : 0 ≤ κ := zero_le_one.trans B.κ_ge
  obtain ⟨ρ, hρ, hA, hl⟩ :=
    B.end_metric Y (Finset.univ.filter fun α => B.asrc α = B.ov Y ∧ a * w ≤ B.X α)
      fun α hα => (Finset.mem_filter.1 hα).2.1
  have h :=
    B.flow.length_area hρ (S :=
      {ℓ | ∃ n < B.slen ℓ, B.sSrc (B.seg ℓ n) = Y ∧ ¬B.Allowed a (B.seg ℓ n)}) (L := 1)
      (by
        rintro ℓ ⟨n, hn, hY, hna⟩
        refine
          (hl ℓ n hn hY fun α hα he => hna ⟨α, he, (Finset.mem_filter.1 hα).2.2⟩).trans ?_
        exact B.flow.len_mono_set (B.piece_sub ℓ n))
  rw [one_pow, one_mul] at h
  refine h.trans ?_
  rw [ENNReal.ofReal_mul hκ]
  gcongr
  refine hA.trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast B.deg_le Y) (B.omega_nonneg _ _)

/-- **Lemma 3.5**, the mass bound before the choice of the cutoffs. -/
theorem mass_rejected_le {m : ℕ} {a : ℕ → ℝ} (ha : ∀ s, 0 < a s) (hanti : Antitone a) :
    B.μ (B.Rejected m a) ≤ ENNReal.ofReal (∑ s ∈ Finset.Icc 1 m,
      κ * d * Mn d a s * ((Cerr + 14) * p + Wout + 6 * p * (a s * w))) := by
  classical
  have hκ : 0 ≤ κ := zero_le_one.trans B.κ_ge
  have hw := B.w_pos
  let om : ℕ → ZMod p → ℝ := fun s i => B.lw i - ∑ α with B.asrc α = i ∧ a s * w ≤ B.X α, B.X α +
        2 * (Finset.univ.filter fun α => B.asrc α = i ∧ a s * w ≤ B.X α).card + 2
  have hom : ∀ s i, 0 ≤ om s i := fun s i => B.omega_nonneg _ i
  let D : ℕ → ZMod p → Set B.Disk := fun s i => ⋃ k ∈ Finset.range s,
    {Y | Y ∈ Reach B.sSrc B.sTgt (B.Allowed (a (s - 1))) (range B.prim) k ∧ B.ov Y = i}
  have hD : ∀ s i, (D s i).encard ≤ (Mn d a s : ℕ) := by
    intro s i
    have : ∀ n, (⋃ k ∈ Finset.range n, {Y | Y ∈ Reach B.sSrc B.sTgt (B.Allowed (a (s - 1)))
        (range B.prim) k ∧ B.ov Y = i}).encard ≤ (∑ k ∈ Finset.range n, (nb (a (s - 1)) * d)
            ^ k : ℕ) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.range_add_one, Finset.set_biUnion_insert, Finset.sum_insert (by simp),
            Nat.cast_add]
        exact (encard_union_le _ _).trans (add_le_add (B.encard_reach_over_le (ha _) n i) ih)
    exact this s
  let Ex : ℕ → B.Disk → Set B.Leaf := fun s Y =>
    {ℓ | ∃ n < B.slen ℓ, B.sSrc (B.seg ℓ n) = Y ∧ ¬ B.Allowed (a s) (B.seg ℓ n)}
  -- a rejected leaf leaves one of these disks at the first segment that is not allowed
  have hcov : B.Rejected m a ⊆ ⋃ s ∈ Finset.Icc 1 m, ⋃ i ∈ (Finset.univ : Finset (ZMod p)),
      ⋃ Y ∈ D s i, Ex s Y := by
    intro ℓ hℓ
    have hex : ∃ n, n < B.slen ℓ ∧ #(met (B.dvis ℓ) n) ≤ m ∧
        ¬ B.Allowed (a #(met (B.dvis ℓ) n)) (B.seg ℓ n) := hℓ
    obtain ⟨hn, hm, hna⟩ := Nat.find_spec hex
    set n := Nat.find hex
    have hmin : ∀ i < n, B.Allowed (a #(met (B.dvis ℓ) i)) (B.seg ℓ i) := fun i hi => by
      by_contra hc
      exact Nat.find_min hex hi ⟨by omega, (Finset.card_le_card (met_mono _ hi.le)).trans hm, hc⟩
    have h1 : 1 ≤ #(met (B.dvis ℓ) n) := one_le_card_met (B.dvis_zero ℓ) n
    have hY : B.sSrc (B.seg ℓ n) ∈ met (B.dvis ℓ) n := mem_met.2 ⟨n, le_rfl, B.dvis_eq ℓ hn⟩
    obtain ⟨k, hk, hk'⟩ := met_subset_reach (src := B.sSrc) (tgt := B.sTgt) (ok :=
        fun s => B.Allowed (a s))
      (fun s s' x hs hx => by
        obtain ⟨α, h2, h3⟩ := hx
        exact ⟨α, h2, (mul_le_mul_of_nonneg_right (hanti hs) hw.le).trans h3⟩)
      (fun i hi => B.dvis_eq ℓ (hi.trans hn)) hmin _ hY
    refine mem_iUnion₂.2 ⟨#(met (B.dvis ℓ) n), Finset.mem_Icc.2 ⟨h1, hm⟩, mem_iUnion₂.2
      ⟨B.ov (B.sSrc (B.seg ℓ n)), Finset.mem_univ _, mem_iUnion₂.2 ⟨B.sSrc (B.seg ℓ n),
        mem_iUnion₂.2 ⟨k, Finset.mem_range.2 (lt_of_le_of_lt hk (Nat.sub_lt h1 one_pos)), ?_,
            rfl⟩, n, hn, rfl, hna⟩⟩⟩
    have hmonoS : ∀ (S S' : Set B.Disk) (ok : B.Seg → Prop), S ⊆ S' → ∀ k,
        Reach B.sSrc B.sTgt ok S k ⊆ Reach B.sSrc B.sTgt ok S' k := by
      intro S S' ok hS k
      induction k with
      | zero => exact hS
      | succ k ih => rintro y ⟨s, h2, h3, h4⟩; exact ⟨s, ih h2, h3, h4⟩
    refine hmonoS _ _ _ ?_ k hk'
    rw [singleton_subset_iff, B.seg_start]; exact ⟨_, rfl⟩
  have hmeas : ∀ s i, B.μ (⋃ Y ∈ D s i, Ex s Y) ≤ ENNReal.ofReal (Mn d a s * (κ * (d * om s i)))
      := by
    intro s i
    obtain ⟨hfin, hcard⟩ := Set.encard_le_coe_iff_finite_ncard_le.1 (hD s i)
    have : (⋃ Y ∈ D s i, Ex s Y) = ⋃ Y ∈ hfin.toFinset, Ex s Y := by simp
    rw [this]
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (κ * (d * om s i))) fun Y hY => ?_).trans
        ?_
    · have hY' : B.ov Y = i := by
        obtain ⟨k, -, h⟩ := mem_iUnion₂.1 (hfin.mem_toFinset.1 hY); exact h.2
      have := B.mass_exit_le (a := a s) Y
      rw [hY'] at this; exact this
    · rw [← Set.ncard_eq_toFinset_card _ hfin, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
      gcongr
  have hnn : ∀ s i, 0 ≤ Mn d a s * (κ * (d * om s i)) := fun s i => by
    have := hom s i; positivity
  calc B.μ (B.Rejected m a) ≤ _ := measure_mono hcov
    _ ≤ ∑ s ∈ Finset.Icc 1 m, ∑ i, ENNReal.ofReal (Mn d a s * (κ * (d * om s i))) :=
      (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun s _ =>
        (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun i _ => hmeas s i))
    _ = ENNReal.ofReal (∑ s ∈ Finset.Icc 1 m, ∑ i, Mn d a s * (κ * (d * om s i))) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun s _ => Finset.sum_nonneg fun i _ => hnn s i]
      exact Finset.sum_congr rfl fun s _ => (ENNReal.ofReal_sum_of_nonneg fun i _ => hnn s i).symm
    _ ≤ _ := by
      refine ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun s _ => ?_)
      have h1 := B.sum_omega_le (t := a s * w) (by have := ha s; positivity)
      calc _ = κ * d * Mn d a s * ∑ i, om s i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

end Base

/-- **Lemma 3.5**, with the cutoffs chosen. -/
theorem Base.mass_rejected_le' {p : ℕ} [NeZero p] {τ d : ℕ} {κ w Wout Cerr : ℝ}
    (B : Base p τ d κ w Wout Cerr) {η : ℝ} {m : ℕ} (hm : 1 ≤ m) (hC : 0 ≤ Cerr) {a : ℕ → ℝ}
    (ha : ∀ s, 0 < a s) (hanti : Antitone a)
    (hcut :
      ∀ s, 7 * d * (∑ k ∈ Finset.range (s + 1), (2 * d / a s) ^ k) * a (s + 1) ≤ η / m) :
    B.μ.real (B.Rejected m a) ≤
      η * (p * w) +
        (∑ s ∈ Finset.Icc 1 m, 2 * d * Base.Mn d a s * (Cerr + 14)) * (p + Wout) :=
  by
  have hκ1 := B.κ_ge
  have hκ2 := B.κ_le
  have hw := B.w_pos
  have hW : 0 ≤ Wout := (Finset.sum_nonneg fun i _ => B.V_nonneg i).trans B.vert
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hterm :
    ∀ s ∈ Finset.Icc 1 m,
      κ * d * Base.Mn d a s * ((Cerr + 14) * p + Wout + 6 * p * (a s * w)) ≤
        η / m * (p * w) + 2 * d * Base.Mn d a s * (Cerr + 14) * (p + Wout) :=
    by
    intro s hs
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by have := (Finset.mem_Icc.1 hs).1; omega⟩
    have hM : (Base.Mn d a (t + 1) : ℝ) ≤ ∑ k ∈ Finset.range (t + 1), (2 * d / a t) ^ k :=
      by
      rw [Base.Mn, Nat.add_sub_cancel]; push_cast
      refine Finset.sum_le_sum fun k _ => ?_
      have h1 : (nb (a t) : ℝ) ≤ 2 / a t := Nat.floor_le (by have := ha t; positivity)
      have h2 : (nb (a t) : ℝ) * d ≤ 2 * d / a t := by
        calc
          _ ≤ 2 / a t * d := by gcongr
          _ = _ := by ring
      gcongr
    have hM0 : (0 : ℝ) ≤ Base.Mn d a (t + 1) := Nat.cast_nonneg _
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    have ha1 := (ha (t + 1)).le
    have h1 : κ * d * Base.Mn d a (t + 1) * (6 * a (t + 1)) ≤ η / m :=
      by
      refine le_trans ?_ (hcut t)
      calc
        _ = (6 * κ) * (d * Base.Mn d a (t + 1) * a (t + 1)) := by ring
        _ ≤ 7 * (d * (∑ k ∈ Finset.range (t + 1), (2 * d / a t) ^ k) * a (t + 1)) := by
          gcongr; linarith
        _ = _ := by ring
    have h2 :
      κ * d * Base.Mn d a (t + 1) * ((Cerr + 14) * p + Wout) ≤
        2 * d * Base.Mn d a (t + 1) * (Cerr + 14) * (p + Wout) :=
      by
      calc
        _ ≤ 2 * d * Base.Mn d a (t + 1) * ((Cerr + 14) * p + (Cerr + 14) * Wout) :=
          by
          gcongr
          · linarith
          · nlinarith
        _ = _ := by ring
    calc
      _ =
          κ * d * Base.Mn d a (t + 1) * (6 * a (t + 1)) * (p * w) +
            κ * d * Base.Mn d a (t + 1) * ((Cerr + 14) * p + Wout) :=
        by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right h1 (by positivity)) h2
  have h3 :
    B.μ.real (B.Rejected m a) ≤
      ∑ s ∈ Finset.Icc 1 m,
        κ * d * Base.Mn d a s * ((Cerr + 14) * p + Wout + 6 * p * (a s * w)) :=
    by
    refine
      ENNReal.toReal_le_of_le_ofReal (Finset.sum_nonneg fun s _ => ?_)
        (B.mass_rejected_le ha hanti)
    have := ha s; positivity
  refine h3.trans ((Finset.sum_le_sum hterm).trans (le_of_eq ?_))
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, ← Finset.sum_mul]
  congr 1
  field_simp
end MLC.Ct
