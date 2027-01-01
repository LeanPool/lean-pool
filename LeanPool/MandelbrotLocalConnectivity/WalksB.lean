/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CtC

/-!
# The count of the walks for `g = f^{8p}`: [Jas26a, Section 3]

`Base` and `Cover` are the special case `τ = 8`, `d = 2 ^ 8` of the structures in `MLC/CtA.lean`,
`MLC/CtB.lean` (`Base.toCt`), so Lemmas 3.5 to 3.9 and Proposition 3.10 are those of `Ct`.
Here: Section 3.9 (`prop_3_11`, `amplification_of_upper`), which needs the lower bound of the
local widths, and a model that shows that the hypotheses can be satisfied.
-/

@[expose] public section

open Set MeasureTheory ENNReal
open scoped Finset

noncomputable section
namespace MLC.Walks

/--
The base surface `U \ K` for Jaswal's count: `Ct.Arcs`, and a lower bound for the local widths.
-/
structure Arcs (p : ℕ) [NeZero p] (κ w Wout Cerr : ℝ) extends toArcs₀ :
    Ct.Arcs p κ w Wout Cerr where
  /-- Lemma 2.2. `NEW` -/
  lw_ge : ∀ i, w / (2 * κ) ≤ lw i

namespace Arcs
variable {p : ℕ} [NeZero p] {κ w Wout Cerr : ℝ} (S : Arcs p κ w Wout Cerr)

/-- **Lemma 2.4**, lower bound. -/
theorem horiz_ge : p * w / (4 * κ) - Cerr * p / 2 - Wout / 2 ≤ S.horiz := by
  have h1 := S.err
  have h2 := S.vert
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, S.sum_inc] at h1
  have h3 : (p : ℝ) * (w / (2 * κ)) ≤ ∑ i, S.lw i := by
    have := Finset.card_nsmul_le_sum Finset.univ S.lw _ fun i _ => S.lw_ge i
    rwa [Finset.card_univ, ZMod.card, nsmul_eq_mul] at this
  have h4 : p * w / (4 * κ) = p * (w / (2 * κ)) / 2 := by
    have := S.κ_ge; field_simp; ring
  rw [Ct.Arcs.horiz, h4]; linarith

lemma X_le (α : S.Arc) : S.X α ≤ 2 * w :=
  by
  have h1 :=
    Finset.single_le_sum (f := S.X) (fun β _ => S.X_nonneg β)
      (Finset.mem_filter.2 ⟨Finset.mem_univ α, rfl⟩ :
        α ∈ Finset.univ.filter fun β => S.asrc β = S.asrc α)
  have h2 := S.inc_le (S.asrc α)
  have h3 := S.lw_le (S.asrc α)
  have h4 := S.V_nonneg (S.asrc α)
  nlinarith [S.κ_le, S.w_pos]

end Arcs

/-- The pullback `g = f^{8p} : U_N → U` and the trimmed lifts of the horizontal leaves (Sections
3.2 to 3.4).

`Leaf` is the set of leaves left after the discards of Section 3.2 (mass less than 1), `μ` the
transverse
measure. Only non-trivial segments are recorded. Every constant here is absolute, apart from
`Cerr`, which is a
parameter so that it can be fixed before `p`. -/
structure Base (p : ℕ) [NeZero p] (κ w Wout Cerr : ℝ) extends Arcs p κ w Wout Cerr where
  /-- components of the pullbacks (Lemma 2.1) -/
  tower : Tower p
  /-- the `2^N` sheets of `g`; their number is never used -/
  Sheet : Type
  /-- `g` has finite degree -/
  [finSheet : Finite Sheet]
  /-- `loop k` is the monodromy of `g` around the critical value `f^{k+1}(c_k)`, which lies in
  `K_{k+1}`, `k < 8p`.
  `NEW` (Lemma 2.1) and covering theory -/
  loop : ℕ → Equiv.Perm Sheet
  /-- `U_N` is connected. `ACCEPTED` -/
  trans : ∀ x y : Sheet, ∃ h ∈ Subgroup.closure (loop '' {k | k < 8 * p}), h x = y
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
    y ∈ MulAction.orbit (Subgroup.closure (loop '' {k | k < 8 * p ∧ ((k : ℕ) + 1 : ZMod p) = i})) x
  /-- the component of `g⁻¹(K)` in the disk -/
  comp : Disk → tower.C (8 * p)
  /-- the size of an orbit is the degree of `g` on the component. `ACCEPTED` (covering theory) -/
  comp_deg : ∀ i x, (MulAction.orbit
    (Subgroup.closure (loop '' {k | k < 8 * p ∧ ((k : ℕ) + 1 : ZMod p) = i})) x).ncard =
      tower.deg (8 * p) (comp (dk i x))
  /-- the primary disk over `B_i`: exactly one, as `N = 8p` is a multiple of `p` -/
  prim : ZMod p → Disk
  /-- the primary disk over `B_i` lies over `B_i` -/
  over_prim : ∀ i, ov (prim i) = i
  /-- it contains the primary component. `NEW` (Lemma 2.1) -/
  comp_prim : ∀ i, comp (prim i) = tower.prim (8 * p) i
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
  lift_card : ∀ Y α, {s | sSrc s = Y ∧ proj s = some α}.encard ≤ tower.deg (8 * p) (comp Y)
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
  /-- the total mass is `‖X^h‖`, less the discarded leaves of mass less than 1. `NEW` (Section
  3.2) -/
  mass_ge : (∑ α, X α) / 2 - 1 ≤ μ.real univ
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
  /-- a trimmed lift meets the primary disks only at its two ends. `NEW` (Section 3.2) -/
  trim : ∀ ℓ n, 1 ≤ n → n < slen ℓ → ∀ i, sSrc (seg ℓ n) ≠ prim i
  /-- a lift that does not escape ends at a primary disk. `NEW` (Section 3.2) -/
  ends : ∀ ℓ Y, sTgt (seg ℓ (slen ℓ - 1)) = some Y → ∃ i, Y = prim i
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
      ∫⁻ y, ρ y ^ 2 ∂AN ≤ ENNReal.ofReal (tower.deg (8 * p) (comp Y) *
        (lw (ov Y) - ∑ α ∈ F, X α + 2 * #F + 2)) ∧
      ∀ ℓ n, n < slen ℓ → sSrc (seg ℓ n) = Y → (∀ α ∈ F, proj (seg ℓ n) ≠ some α) →
        1 ≤ flow.len ρ ℓ (piece ℓ n)
  /-- 2.3(a), (b): a class of segments that lifts `α` is tested by a metric of area at most `X α +
  3`. `ACCEPTED`
  [Kah06, Lemmas 2.4, 2.5] -/
  test_metric : ∀ s α, proj s = some α → ∃ ρ : UN → ℝ≥0∞, Measurable ρ ∧
      ∫⁻ y, ρ y ^ 2 ∂AN ≤ ENNReal.ofReal (X α + 3) ∧
      ∀ ℓ n, n < slen ℓ → seg ℓ n = s → 1 ≤ flow.len ρ ℓ (piece ℓ n)

attribute [instance] Base.finSheet Base.mLeaf Base.finμ Base.mUN

namespace Base
variable {p : ℕ} [NeZero p] {κ w Wout Cerr : ℝ} (B : Base p κ w Wout Cerr)

lemma hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)

lemma deg_le (Y : B.Disk) : B.tower.deg (8 * p) (B.comp Y) ≤ dg := by
  obtain ⟨k, hk, h⟩ := B.tower.exists_deg_eq (hp (p := p)) _ le_rfl (B.comp Y)
  rw [h, dg_def]; exact Nat.pow_le_pow_right (by norm_num) hk

/--
**The special case**: `g = f^{8p}` has one critical value `f^{k+1}(c_k)` for each `k < 8p`, eight
in each island, and degree at most `2 ^ 8` on each disk.
-/
abbrev toCt : Ct.Base p 8 dg κ w Wout Cerr
    where
  toArcs := B.toArcs.toArcs₀
  Sheet := B.Sheet
  nc := 8 * p
  idx k := (k : ZMod p) + 1
  card_idx i := (Tower.card_critical_values (hp (p := p)) i).le
  loop := B.loop
  trans := B.trans
  Disk := B.Disk
  ov := B.ov
  dk := B.dk
  over_dk := B.over_dk
  dk_surj := B.dk_surj
  dk_eq := B.dk_eq
  deg Y := B.tower.deg (8 * p) (B.comp Y)
  deg_le := B.deg_le
  comp_deg := B.comp_deg
  prim := B.prim
  over_prim := B.over_prim
  Seg := B.Seg
  sSrc := B.sSrc
  sTgt := B.sTgt
  proj := B.proj
  proj_src := B.proj_src
  proj_tgt := B.proj_tgt
  lift_card := B.lift_card
  Leaf := B.Leaf
  μ := B.μ
  noatom := B.noatom
  start := B.start
  slen := B.slen
  slen_pos := B.slen_pos
  seg := B.seg
  seg_start := B.seg_start
  chain := B.chain
  trim := B.trim
  piece := B.piece
  piece_meas := B.piece_meas
  piece_sub := B.piece_sub
  piece_disj := B.piece_disj
  UN := B.UN
  AN := B.AN
  flow := B.flow
  end_metric := B.end_metric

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

lemma dvis_zero (ℓ : B.Leaf) : B.dvis ℓ 0 = some (B.prim (B.start ℓ)) := by
  rw [← B.seg_start]; rfl

lemma dvis_eq (ℓ : B.Leaf) {n : ℕ} (hn : n < B.slen ℓ) :
    B.dvis ℓ n = some (B.sSrc (B.seg ℓ n)) := by
  cases n with
  | zero => rfl
  | succ n => exact B.chain ℓ n hn

/-- The monodromy group of `g`. -/
abbrev Mon : Subgroup (Equiv.Perm B.Sheet) := B.toCt.Mon

/-- the bound for the number of disks in Lemma 3.5 -/
abbrev Mn (a : ℕ → ℝ) (s : ℕ) : ℕ := Ct.Base.Mn dg a s

/-- **Lemma 3.5**, the mass bound before the choice of the cutoffs. -/
theorem mass_rejected_le {m : ℕ} {a : ℕ → ℝ} (ha : ∀ s, 0 < a s) (hanti : Antitone a) :
    B.μ (B.Rejected m a) ≤
      ENNReal.ofReal
        (∑ s ∈ Finset.Icc 1 m,
          κ * dg * Mn a s * ((Cerr + 14) * p + Wout + 6 * p * (a s * w))) :=
  B.toCt.mass_rejected_le ha hanti

/-- Out-degree of the graph of disks and allowed segments. -/
lemma encard_out_le {a : ℝ} (ha : 0 < a) (Y : B.Disk) :
    {s | B.sSrc s = Y ∧ B.Allowed a s}.encard ≤ (nb a * dg : ℕ) :=
  by
  have h1 :
    {s | B.sSrc s = Y ∧ B.Allowed a s} ⊆
      ⋃
        α ∈
          ((Finset.univ.filter fun α => B.asrc α = B.ov Y ∧ a * w ≤ B.X α : Finset B.Arc) :
            Set B.Arc),
        {s | B.sSrc s = Y ∧ B.proj s = some α} :=
    by
    rintro s ⟨hs, α, hα, hX⟩
    refine mem_iUnion₂.2 ⟨α, ?_, hs, hα⟩
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨by rw [B.proj_src s α hα, hs], hX⟩
  refine (encard_le_encard h1).trans (encard_biUnion_le ?_ fun α _ => ?_)
  · rw [encard_coe_eq_coe_finsetCard]; exact_mod_cast B.card_big_src ha _
  · exact (B.lift_card Y α).trans (by exact_mod_cast B.deg_le Y)

end Base

/-- The Galois closure of `g`: `Ct.Cover` for the special case. -/
abbrev Cover {p : ℕ} [NeZero p] {κ w Wout Cerr : ℝ} (B : Base p κ w Wout Cerr)
    (T : ℕ → ℕ → ℕ → ℕ) :=
  Ct.Cover B.toCt T

/-- The additive constant of Proposition 3.10. -/
abbrev C310 (T : ℕ → ℕ → ℕ → ℕ) (m : ℕ) (a : ℝ) : ℝ := Ct.C310 dg 8 T m a

/--
**Proposition 3.10.** The leaves that are not rejected and reach `m` distinct disks other than the
start
have mass at most `4 κ d p w / m + C p`, where `C = C310 T m (a m)` does not depend on `p`, `w` or
the map.
-/
theorem Cover.mass_long_le {p : ℕ} [NeZero p] {κ w Wout Cerr : ℝ} {B : Base p κ w Wout Cerr}
    {T : ℕ → ℕ → ℕ → ℕ} (C : Cover B T) {m : ℕ} (hm : 1 ≤ m) {a : ℕ → ℝ} (ha : ∀ s, 0 < a s)
    (hanti : Antitone a) :
    B.μ.real (B.Long m a) ≤ 4 * κ * dg * (p * w) / m + C310 T m (a m) * p :=
  Ct.Cover.mass_long_le C hm ha hanti

/-! ## Section 3.9: finitely many walks -/

/-- `C₁` of Section 3.9. -/
def C1 (m : ℕ) (a : ℝ) : ℕ := (∑ k ∈ Finset.range m, (nb a * dg) ^ k) * (nb a * dg)

/-- `C' = ∑_{k ≤ r} (2 d / a_m)^k`. -/
def Cw (r : ℕ) (a : ℝ) : ℕ := ∑ k ∈ Finset.range (r + 1), (nb a * dg) ^ k

namespace Base
variable {p : ℕ} [NeZero p] {κ w Wout Cerr : ℝ} (B : Base p κ w Wout Cerr)

/-- The walk of a leaf: its non-trivial segments, in order. -/
def walk (ℓ : B.Leaf) : List B.Seg := (List.range (B.slen ℓ)).map (B.seg ℓ)

/-- Leaves that are not rejected and meet fewer than `m` disks other than the start. -/
def Short (m : ℕ) (a : ℕ → ℝ) : Set B.Leaf := {ℓ | ℓ ∉ B.Rejected m a ∧ ℓ ∉ B.Reaches m}

lemma walk_eq {ℓ ℓ' : B.Leaf} (h : B.walk ℓ = B.walk ℓ') :
    B.slen ℓ = B.slen ℓ' ∧ ∀ n < B.slen ℓ, B.seg ℓ n = B.seg ℓ' n := by
  have h1 : B.slen ℓ = B.slen ℓ' := by simpa [walk] using congrArg List.length h
  refine ⟨h1, fun n hn => ?_⟩
  have h2 := congrArg (fun l => l[n]?) h
  simp only [walk, List.getElem?_map, List.getElem?_range hn, List.getElem?_range (h1 ▸ hn),
    Option.map_some, Option.some.injEq] at h2
  exact h2

lemma dvis_congr {ℓ ℓ' : B.Leaf} (h : B.walk ℓ = B.walk ℓ') {n : ℕ} (hn : n ≤ B.slen ℓ) :
    B.dvis ℓ n = B.dvis ℓ' n := by
  obtain ⟨-, h2⟩ := B.walk_eq h
  cases n with
  | zero => simp only [dvis, vis, h2 0 (B.slen_pos ℓ)]
  | succ n => simp only [dvis, vis, h2 n (by omega)]

lemma met_congr {ℓ ℓ' : B.Leaf} (h : B.walk ℓ = B.walk ℓ') {n : ℕ} (hn : n ≤ B.slen ℓ) :
    met (B.dvis ℓ) n = met (B.dvis ℓ') n := by
  ext x; rw [mem_met, mem_met]
  exact exists_congr fun k => and_congr_right fun hk => by rw [B.dvis_congr h (hk.trans hn)]

lemma short_congr {m : ℕ} {a : ℕ → ℝ} {ℓ ℓ' : B.Leaf} (h : B.walk ℓ = B.walk ℓ')
    (hs : ℓ ∈ B.Short m a) : ℓ' ∈ B.Short m a :=
  by
  obtain ⟨h1, h2⟩ := B.walk_eq h
  refine
    ⟨fun ⟨n, hn, h3, h4⟩ => hs.1 ⟨n, h1 ▸ hn, ?_, ?_⟩, fun ⟨n, hn, h3⟩ =>
      hs.2 ⟨n, h1 ▸ hn, ?_⟩⟩
  · rw [B.met_congr h (h1 ▸ hn.le)]; exact h3
  · rw [B.met_congr h (h1 ▸ hn.le), h2 n (h1 ▸ hn)]; exact h4
  · rw [B.met_congr h (h1 ▸ hn)]; exact h3

lemma allowed_short {m : ℕ} {a : ℕ → ℝ} (hanti : Antitone a) {ℓ : B.Leaf}
    (h : ℓ ∈ B.Short m a) {n : ℕ} (hn : n < B.slen ℓ) : B.Allowed (a m) (B.seg ℓ n) :=
  by
  classical
  have h1 : #(met (B.dvis ℓ) n) ≤ m := by by_contra hc; exact h.2 ⟨n, hn.le, by omega⟩
  have h2 : B.Allowed (a #(met (B.dvis ℓ) n)) (B.seg ℓ n) := by
    by_contra hc
    exact h.1 ⟨n, hn, h1, hc⟩
  obtain ⟨α, h3, h4⟩ := h2
  exact ⟨α, h3, (mul_le_mul_of_nonneg_right (hanti h1) B.w_pos.le).trans h4⟩

lemma encard_prim_le : (range B.prim).encard ≤ (p : ℕ) := by
  rw [← image_univ]
  refine (encard_image_le _ _).trans ?_
  rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, ZMod.card]

/-- The non-trivial segments used by the leaves in `Short` lie in at most `C₁ p` classes. -/
lemma exists_classes {m : ℕ} {a : ℕ → ℝ} (ha : ∀ s, 0 < a s) (hanti : Antitone a) :
    ∃ E : Finset B.Seg,
      #E ≤ C1 m (a m) * p ∧
        (∀ s ∈ E, B.Allowed (a m) s) ∧ ∀ ℓ ∈ B.Short m a, ∀ n < B.slen ℓ, B.seg ℓ n ∈ E :=
  by
  set Vs : Set B.Disk :=
    ⋃ k ∈ Finset.range m, Reach B.sSrc B.sTgt (B.Allowed (a m)) (range B.prim) k
  have hVs : Vs.encard ≤ (∑ k ∈ Finset.range m, p * (nb (a m) * dg) ^ k : ℕ) :=
    encard_reach_lt_le B.encard_prim_le (fun Y => B.encard_out_le (ha m) Y) m
  have hEs := encard_biUnion_le hVs fun Y _ => B.encard_out_le (ha m) Y
  obtain ⟨hfin, hcard⟩ := Set.encard_le_coe_iff_finite_ncard_le.1 hEs
  refine ⟨hfin.toFinset, ?_, fun s hs => ?_, fun ℓ hℓ n hn => ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ hfin]
    refine hcard.trans (le_of_eq ?_)
    rw [C1, ← Finset.mul_sum]; ring
  · obtain ⟨Y, -, h⟩ := mem_iUnion₂.1 (hfin.mem_toFinset.1 hs); exact h.2
  · have hal := fun i (hi : i < n) => B.allowed_short hanti hℓ (hi.trans hn)
    obtain ⟨k, hk, hk'⟩ :=
      met_subset_reach (src := B.sSrc) (tgt := B.sTgt) (ok := fun _ => B.Allowed (a m))
        (fun _ _ _ _ h => h) (f := B.seg ℓ) (n := n) (fun i hi => B.dvis_eq ℓ (hi.trans hn))
        hal (B.sSrc (B.seg ℓ n)) (mem_met.2 ⟨n, le_rfl, B.dvis_eq ℓ hn⟩)
    have h1 : #(met (vis B.sSrc B.sTgt (B.seg ℓ)) n) ≤ m := by
      by_contra hc
      exact hℓ.2 ⟨n, hn.le, not_le.1 hc⟩
    have h2 : 1 ≤ #(met (vis B.sSrc B.sTgt (B.seg ℓ)) n) :=
      one_le_card_met (B.dvis_zero ℓ) n
    refine
      hfin.mem_toFinset.2
        (mem_iUnion₂.2
          ⟨_, mem_iUnion₂.2 ⟨k, Finset.mem_range.2 (by omega), ?_⟩, rfl,
            B.allowed_short hanti hℓ hn⟩)
    have hmonoS :
      ∀ (S S' : Set B.Disk) (ok : B.Seg → Prop),
        S ⊆ S' → ∀ k, Reach B.sSrc B.sTgt ok S k ⊆ Reach B.sSrc B.sTgt ok S' k :=
      by
      intro S S' ok hS k
      induction k with
      | zero => exact hS
      | succ k ih => rintro y ⟨s, h2, h3, h4⟩; exact ⟨s, ih h2, h3, h4⟩
    refine hmonoS _ _ _ ?_ k hk'
    rw [singleton_subset_iff, B.seg_start]; exact ⟨_, rfl⟩

/-- Walks with more than `r` non-trivial segments carry mass at most `κ C₁ p (2w+3) / r²`. -/
lemma mass_many_le {m r : ℕ} {a : ℕ → ℝ} (ha : ∀ s, 0 < a s) (hanti : Antitone a) :
    (r : ℝ≥0∞) ^ 2 * B.μ {ℓ | ℓ ∈ B.Short m a ∧ r < B.slen ℓ} ≤
      ENNReal.ofReal (κ * (C1 m (a m) * p * (2 * w + 3))) := by
  have hκ : 0 ≤ κ := zero_le_one.trans B.κ_ge
  obtain ⟨E, hE, hEa, hEs⟩ := B.exists_classes (m := m) ha hanti
  have hex : ∀ s : E, ∃ ρ : B.UN → ℝ≥0∞, Measurable ρ ∧
      ∫⁻ y, ρ y ^ 2 ∂B.AN ≤ ENNReal.ofReal (2 * w + 3) ∧
      ∀ ℓ n, n < B.slen ℓ → B.seg ℓ n = s → 1 ≤ B.flow.len ρ ℓ (B.piece ℓ n) := by
    rintro ⟨s, hs⟩
    obtain ⟨α, hα, -⟩ := hEa s hs
    obtain ⟨ρ, h1, h2, h3⟩ := B.test_metric s α hα
    exact ⟨ρ, h1, h2.trans (ENNReal.ofReal_le_ofReal (by linarith [B.X_le α])), h3⟩
  choose ρ hρ hA hl using hex
  have hmeas : Measurable fun y => ⨆ s, ρ s y := Measurable.iSup hρ
  have h := B.flow.length_area hmeas (S := {ℓ | ℓ ∈ B.Short m a ∧ r < B.slen ℓ}) (L := r) (by
    rintro ℓ ⟨hℓ, hr⟩
    calc (r : ℝ≥0∞) ≤ B.slen ℓ := by exact_mod_cast hr.le
      _ = ∑ _n ∈ Finset.range (B.slen ℓ), 1 := by simp
      _ ≤ ∑ n ∈ Finset.range (B.slen ℓ), B.flow.len (fun y => ⨆ s, ρ s y) ℓ (B.piece ℓ n) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn := Finset.mem_range.1 hn
          exact (hl ⟨_, hEs ℓ hℓ n hn⟩ ℓ n hn rfl).trans
            (B.flow.len_mono fun y => le_iSup (fun s => ρ s y) ⟨_, hEs ℓ hℓ n hn⟩)
      _ ≤ _ := B.flow.sum_len_le _ (fun n _ => B.piece_meas _ _)
          (fun n hn n' hn' hne =>
            B.piece_disj ℓ _ _ (Finset.mem_range.1 hn) (Finset.mem_range.1 hn') hne)
          fun n _ => B.piece_sub _ _)
  refine h.trans ?_
  rw [ENNReal.ofReal_mul hκ]
  gcongr
  calc _ ≤ ∫⁻ y, ∑ s, ρ s y ^ 2 ∂B.AN := by
        refine lintegral_mono fun y => ?_
        rcases isEmpty_or_nonempty E with h | h
        · simp
        · obtain ⟨s, h1⟩ := exists_eq_ciSup_of_finite (f := fun s => ρ s y)
          dsimp only
          rw [← h1]
          exact Finset.single_le_sum (f := fun s => ρ s y ^ 2)
            (fun _ _ => bot_le) (Finset.mem_univ s)
    _ = ∑ s, ∫⁻ y, ρ s y ^ 2 ∂B.AN := lintegral_finsetSum _ fun s _ => (hρ s).pow_const 2
    _ ≤ ∑ _s : E, ENNReal.ofReal (2 * w + 3) := Finset.sum_le_sum fun s _ => hA s
    _ = ENNReal.ofReal (#E * (2 * w + 3)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ _ := by
        have := B.w_pos
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
        exact_mod_cast hE

/--
A walk is determined by its primary start and its segments: at most `C' p` walks with at most `r`
non-trivial segments. -/
lemma encard_walks_le {m r : ℕ} {a : ℕ → ℝ} (ha : ∀ s, 0 < a s) (hanti : Antitone a) :
    (B.walk '' {ℓ | ℓ ∈ B.Short m a ∧ B.slen ℓ ≤ r}).encard ≤ (Cw r (a m) * p : ℕ) :=
  by
  set q := nb (a m) * dg
  let P : ℕ → Set (ZMod p × List B.Seg) := fun k =>
    {x | ∃ ℓ ∈ B.Short m a, k ≤ B.slen ℓ ∧ x = (B.start ℓ, (List.range k).map (B.seg ℓ))}
  have hP : ∀ k, (P k).encard ≤ (p * q ^ k : ℕ) :=
    by
    intro k
    induction k with
    |
      zero =>
      have : P 0 ⊆ (fun i => (i, [])) '' (univ : Set (ZMod p)) := by
        rintro _ ⟨ℓ, -, -, rfl⟩; exact ⟨B.start ℓ, mem_univ _, by simp⟩
      refine (encard_le_encard this).trans ((encard_image_le _ _).trans ?_)
      rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, ZMod.card]; simp
    | succ k
      ih =>
      have hrep :
        ∀ x ∈ P k,
          ∃ o : Option B.Disk,
            ∀ ℓ ∈ B.Short m a,
              k ≤ B.slen ℓ →
                x = (B.start ℓ, (List.range k).map (B.seg ℓ)) → B.dvis ℓ k = o :=
        by
        rintro _ ⟨ℓ, -, -, rfl⟩
        refine ⟨B.dvis ℓ k, fun ℓ' _ _ he => ?_⟩
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
        cases k with
        | zero => rw [B.dvis_zero, B.dvis_zero]; exact congrArg _ (congrArg _ h1.symm)
        | succ k =>
          have h3 := congrArg (fun l => l[k]?) h2
          simp only [List.getElem?_map, List.getElem?_range (Nat.lt_succ_self k),
            Option.map_some, Option.some.injEq] at h3
          simp only [dvis, vis, h3]
      choose! o ho using hrep
      have hsub :
        P (k + 1) ⊆
          ⋃ x ∈ P k,
            (fun s => (x.1, x.2 ++ [s])) ''
              {s | some (B.sSrc s) = o x ∧ B.Allowed (a m) s} :=
        by
        rintro _ ⟨ℓ, hℓ, hk, rfl⟩
        refine
          mem_iUnion₂.2
            ⟨(B.start ℓ, (List.range k).map (B.seg ℓ)), ⟨ℓ, hℓ, by omega, rfl⟩, B.seg ℓ k,
              ⟨?_, B.allowed_short hanti hℓ (by omega)⟩, ?_⟩
        · rw [← ho _ ⟨ℓ, hℓ, by omega, rfl⟩ ℓ hℓ (by omega) rfl, B.dvis_eq ℓ (by omega)]
        · simp [List.range_succ]
      have hstep :
        ∀ x ∈ P k,
          ((fun s => (x.1, x.2 ++ [s])) ''
                {s | some (B.sSrc s) = o x ∧ B.Allowed (a m) s}).encard ≤
            q :=
        by
        intro x _
        refine (encard_image_le _ _).trans ?_
        rcases h : o x with _ | Y
        · simp
        · refine le_trans (encard_le_encard fun s hs => ?_) (B.encard_out_le (ha m) Y)
          exact ⟨Option.some.inj hs.1, hs.2⟩
      refine
        (encard_le_encard hsub).trans ((encard_biUnion_le ih hstep).trans (le_of_eq ?_))
      rw [pow_succ, mul_assoc]
  have hsub :
    B.walk '' {ℓ | ℓ ∈ B.Short m a ∧ B.slen ℓ ≤ r} ⊆
      Prod.snd '' ⋃ k ∈ Finset.range (r + 1), P k :=
    by
    rintro _ ⟨ℓ, ⟨hℓ, hr⟩, rfl⟩
    exact
      ⟨(B.start ℓ, B.walk ℓ),
        mem_iUnion₂.2 ⟨B.slen ℓ, Finset.mem_range.2 (by omega), ℓ, hℓ, le_rfl, rfl⟩, rfl⟩
  refine (encard_le_encard hsub).trans ((encard_image_le _ _).trans ?_)
  have : ∀ n, (⋃ k ∈ Finset.range n, P k).encard ≤ (∑ k ∈ Finset.range n, p * q ^ k : ℕ) :=
    by
    intro n
    induction n with
    | zero => simp
    | succ n
      ih =>
      rw [Finset.range_add_one, Finset.set_biUnion_insert, Finset.sum_insert (by simp),
        Nat.cast_add]
      exact (encard_union_le _ _).trans (add_le_add (hP n) ih)
  refine (this _).trans (le_of_eq ?_)
  rw [← Finset.mul_sum, mul_comm]; rfl

end Base

/-- The properties of a family of retained leaves (Proposition 3.11), as used in Section 4: at
most `C' p`
walks; whole walk classes, each of mass at least `c w`; only segments allowed for the cutoff `am`,
at most `r` of
them; and the last disk is primary, so the walk is horizontal. -/
structure Retained {p : ℕ} [NeZero p] {κ w Wout Cerr : ℝ} (B : Base p κ w Wout Cerr) (C' r : ℕ)
    (c am : ℝ)
    (R : Set B.Leaf) : Prop where
  /-- at most `C' p` walks -/
  card_walks : (B.walk '' R).encard ≤ (C' * p : ℕ)
  /-- whole walk classes -/
  full : ∀ ℓ ∈ R, ∀ ℓ', B.walk ℓ' = B.walk ℓ → ℓ' ∈ R
  /-- each walk is carried by mass at least `c w` -/
  mass : ∀ ℓ ∈ R, c * w ≤ B.μ.real {ℓ' | B.walk ℓ' = B.walk ℓ}
  /-- every segment is allowed for the cutoff `am` -/
  allowed : ∀ ℓ ∈ R, ∀ n < B.slen ℓ, B.Allowed am (B.seg ℓ n)
  /-- at most `r` segments -/
  short : ∀ ℓ ∈ R, B.slen ℓ ≤ r
  /-- the walk ends at a primary disk -/
  ends : ∀ ℓ ∈ R, ∃ i, B.sTgt (B.seg ℓ (B.slen ℓ - 1)) = some (B.prim i)

/-- **Lemma 3.5**, with the cutoffs chosen. -/
theorem Base.mass_rejected_le' {p : ℕ} [NeZero p] {κ w Wout Cerr : ℝ}
    (B : Base p κ w Wout Cerr) {η : ℝ} {m : ℕ} (hm : 1 ≤ m) (hC : 0 ≤ Cerr) {a : ℕ → ℝ}
    (ha : ∀ s, 0 < a s) (hanti : Antitone a)
    (hcut :
      ∀ s, 7 * dg * (∑ k ∈ Finset.range (s + 1), (2 * dg / a s) ^ k) * a (s + 1) ≤ η / m) :
    B.μ.real (B.Rejected m a) ≤
      η * (p * w) +
        (∑ s ∈ Finset.Icc 1 m, 2 * dg * Base.Mn a s * (Cerr + 14)) * (p + Wout) :=
  by
  have hκ1 := B.κ_ge
  have hκ2 := B.κ_le
  have hw := B.w_pos
  have hW : 0 ≤ Wout := (Finset.sum_nonneg fun i _ => B.V_nonneg i).trans B.vert
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hterm :
    ∀ s ∈ Finset.Icc 1 m,
      κ * dg * Base.Mn a s * ((Cerr + 14) * p + Wout + 6 * p * (a s * w)) ≤
        η / m * (p * w) + 2 * dg * Base.Mn a s * (Cerr + 14) * (p + Wout) :=
    by
    intro s hs
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by have := (Finset.mem_Icc.1 hs).1; omega⟩
    have hM : (Base.Mn a (t + 1) : ℝ) ≤ ∑ k ∈ Finset.range (t + 1), (2 * dg / a t) ^ k :=
      by
      rw [Base.Mn, Ct.Base.Mn, Nat.add_sub_cancel]; push_cast
      refine Finset.sum_le_sum fun k _ => ?_
      have h1 : (nb (a t) : ℝ) ≤ 2 / a t := Nat.floor_le (by have := ha t; positivity)
      have h2 : (nb (a t) : ℝ) * dg ≤ 2 * dg / a t := by
        calc
          _ ≤ 2 / a t * dg := by gcongr
          _ = _ := by ring
      gcongr
    have hM0 : (0 : ℝ) ≤ Base.Mn a (t + 1) := Nat.cast_nonneg _
    have hd : (0 : ℝ) ≤ dg := Nat.cast_nonneg _
    have ha1 := (ha (t + 1)).le
    have h1 : κ * dg * Base.Mn a (t + 1) * (6 * a (t + 1)) ≤ η / m :=
      by
      refine le_trans ?_ (hcut t)
      calc
        _ = (6 * κ) * (dg * Base.Mn a (t + 1) * a (t + 1)) := by ring
        _ ≤ 7 * (dg * (∑ k ∈ Finset.range (t + 1), (2 * dg / a t) ^ k) * a (t + 1)) := by
          gcongr; linarith
        _ = _ := by ring
    have h2 :
      κ * dg * Base.Mn a (t + 1) * ((Cerr + 14) * p + Wout) ≤
        2 * dg * Base.Mn a (t + 1) * (Cerr + 14) * (p + Wout) :=
      by
      calc
        _ ≤ 2 * dg * Base.Mn a (t + 1) * ((Cerr + 14) * p + (Cerr + 14) * Wout) :=
          by
          gcongr
          · linarith
          · nlinarith
        _ = _ := by ring
    calc
      _ =
          κ * dg * Base.Mn a (t + 1) * (6 * a (t + 1)) * (p * w) +
            κ * dg * Base.Mn a (t + 1) * ((Cerr + 14) * p + Wout) :=
        by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right h1 (by positivity)) h2
  have h3 :
    B.μ.real (B.Rejected m a) ≤
      ∑ s ∈ Finset.Icc 1 m,
        κ * dg * Base.Mn a s * ((Cerr + 14) * p + Wout + 6 * p * (a s * w)) :=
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

/-- **Proposition 3.11.** All constants are fixed before `p`, in the order `m`, cutoffs, `r`, `c`.
The error
`o(pw)` of the paper is `K (p + W_out)` here; see `error_small`. The lower bound `1 ≤ w` replaces
"for large
`w`". -/
theorem prop_3_11 (T : ℕ → ℕ → ℕ → ℕ) {Cerr : ℝ} (hCerr : 0 ≤ Cerr) {η : ℝ} (hη : 0 < η) :
    ∃ (C' r : ℕ) (c am K : ℝ), 0 < c ∧ 0 < am ∧ 0 < K ∧
      ∀ (p : ℕ) [NeZero p] (κ w Wout : ℝ) (B : Base p κ w Wout Cerr) (_ : Cover B T), 1 ≤ w →
        ∃ R : Set B.Leaf, Retained B C' r c am R ∧
          p * w / (4 * κ) - 4 * η * (p * w) - K * (p + Wout) ≤ B.μ.real R := by
  classical
  have hd : (0 : ℝ) < dg := by exact_mod_cast dg_pos
  -- first `m`, then the cutoffs, then `r`, then `c`
  obtain ⟨m, hmη⟩ := exists_nat_ge (5 * dg / η)
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hmη
  have hm : 1 ≤ m := by exact_mod_cast hm0
  obtain ⟨a, -, ha, hanti, hcut⟩ := Amp.exists_cutoffs hη hd hm0
  obtain ⟨r, hrη⟩ := exists_nat_ge (6 * C1 m (a m) / η + 1)
  have hr1 : (1 : ℝ) ≤ r := le_trans (by
    have : (0 : ℝ) ≤ 6 * C1 m (a m) / η := by positivity
    linarith) hrη
  have hCw : (1 : ℝ) ≤ Cw r (a m) := by
    have : 1 ≤ Cw r (a m) := by
      rw [Cw, Finset.sum_range_succ']; simp
    exact_mod_cast this
  set K₀ := ∑ s ∈ Finset.Icc 1 m, 2 * (dg : ℝ) * Base.Mn a s * (Cerr + 14)
  have hK₀ : 0 ≤ K₀ := Finset.sum_nonneg fun s _ => by positivity
  have hC310 : 0 ≤ C310 T m (a m) := by rw [C310, Ct.C310]; positivity
  refine ⟨Cw r (a m), r, η / Cw r (a m), a m, K₀ + C310 T m (a m) + Cerr + 2, by positivity, ha m,
    by positivity, fun p _ κ w Wout B C hw1 => ?_⟩
  have hκ1 := B.κ_ge
  have hκ2 := B.κ_le
  have hw := B.w_pos
  have hW : 0 ≤ Wout := (Finset.sum_nonneg fun i _ => B.V_nonneg i).trans B.vert
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne p)
  set c := η / Cw r (a m)
  let St : Set B.Leaf := {ℓ | ℓ ∈ B.Short m a ∧ B.slen ℓ ≤ r}
  let R : Set B.Leaf := {ℓ | ℓ ∈ St ∧ c * w ≤ B.μ.real {ℓ' | B.walk ℓ' = B.walk ℓ}}
  have hSt := B.encard_walks_le (m := m) (r := r) ha hanti
  have hStc : ∀ {ℓ ℓ'}, B.walk ℓ = B.walk ℓ' → ℓ ∈ St → ℓ' ∈ St := fun h hs =>
    ⟨B.short_congr h hs.1, (B.walk_eq h).1 ▸ hs.2⟩
  refine ⟨R, ⟨?_, ?_, fun ℓ (hℓ : ℓ ∈ R) => hℓ.2, fun ℓ (hℓ : ℓ ∈ R) n hn => B.allowed_short hanti
      hℓ.1.1 hn,
    fun ℓ (hℓ : ℓ ∈ R) => hℓ.1.2, fun ℓ (hℓ : ℓ ∈ R) => ?_⟩, ?_⟩
  · exact (encard_le_encard (image_mono fun ℓ (hℓ : ℓ ∈ R) => hℓ.1)).trans hSt
  · intro ℓ hℓ ℓ' h; exact ⟨hStc h.symm hℓ.1, by rw [h]; exact hℓ.2⟩
  · have hs := B.slen_pos ℓ
    obtain ⟨α, hα, -⟩ := B.allowed_short hanti hℓ.1.1 (Nat.sub_lt hs one_pos)
    obtain ⟨Y, hY, -⟩ := B.proj_tgt _ α hα
    obtain ⟨i, rfl⟩ := B.ends ℓ Y hY
    exact ⟨i, hY⟩
  · -- the leaves with many segments
    have h1 : B.μ.real {ℓ | ℓ ∈ B.Short m a ∧ r < B.slen ℓ} ≤ η * (p * w) := by
      have h2 := B.mass_many_le (m := m) (r := r) ha hanti
      have h3 := ENNReal.toReal_le_of_le_ofReal (by positivity) h2
      rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast] at h3
      change (r : ℝ) ^ 2 * B.μ.real _ ≤ _ at h3
      have h4 : κ * (C1 m (a m) * p * (2 * w + 3)) ≤ (r : ℝ) ^ 2 * (η * (p * w)) := by
        have h5 : 6 * (C1 m (a m) : ℝ) ≤ r * η := by
          have := (div_le_iff₀ hη).1 (le_trans (by linarith : 6 * (C1 m (a m) : ℝ) / η ≤ _) hrη)
          exact this
        have h6 : κ * (2 * w + 3) ≤ 6 * w := by nlinarith
        have h7 : (r : ℝ) ≤ r ^ 2 := by nlinarith
        calc _ = (κ * (2 * w + 3)) * (C1 m (a m) * p) := by ring
          _ ≤ (6 * w) * (C1 m (a m) * p) := by gcongr
          _ = (6 * C1 m (a m)) * (p * w) := by ring
          _ ≤ (r * η) * (p * w) := by gcongr
          _ ≤ (r ^ 2 * η) * (p * w) := by gcongr
          _ = _ := by ring
      exact le_of_mul_le_mul_left (h3.trans h4) (by positivity)
    -- the walks of small mass
    have h2 : B.μ.real (St \ R) ≤ η * (p * w) := by
      obtain ⟨hfin, hcard⟩ := Set.encard_le_coe_iff_finite_ncard_le.1 hSt
      have hsub : St \ R ⊆ ⋃ σ ∈ hfin.toFinset.filter fun σ => B.μ.real {ℓ | B.walk ℓ = σ} ≤ c * w,
          {ℓ | B.walk ℓ = σ} := by
        rintro ℓ ⟨h3, h4⟩
        refine mem_iUnion₂.2 ⟨B.walk ℓ, Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 ⟨ℓ, h3, rfl⟩,
            ?_⟩, rfl⟩
        by_contra h5; exact h4 ⟨h3, (not_le.1 h5).le⟩
      refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _
          _).trans ?_)
      refine (Finset.sum_le_card_nsmul _ _ (c * w) fun σ hσ => (Finset.mem_filter.1 hσ).2).trans ?_
      have h3 : ((hfin.toFinset.filter fun σ => B.μ.real {ℓ | B.walk ℓ = σ} ≤ c * w).card : ℝ) ≤
          Cw r (a m) * p := by
        have := (Finset.card_filter_le hfin.toFinset fun σ => B.μ.real {ℓ | B.walk ℓ = σ}
            ≤ c * w).trans
          ((Set.ncard_eq_toFinset_card _ hfin).symm.le.trans hcard)
        exact_mod_cast this
      rw [nsmul_eq_mul]
      calc _ ≤ (Cw r (a m) * p) * (c * w) := by gcongr
        _ = _ := by simp only [c]; field_simp
    have h3 := B.mass_rejected_le' hm hCerr ha hanti hcut
    have h4 := C.mass_long_le hm ha hanti
    have h5 : 4 * κ * dg * (p * w) / m ≤ η * (p * w) := by
      rw [div_le_iff₀ hm0]
      have h6 : 5 * (dg : ℝ) ≤ m * η := (div_le_iff₀ hη).1 hmη
      have h7 : 4 * κ * dg ≤ η * m := by nlinarith
      calc _ ≤ (η * m) * (p * w) := by gcongr
        _ = _ := by ring
    have h6 : B.μ.real univ ≤ B.μ.real (B.Rejected m a) + B.μ.real (B.Long m a) +
        B.μ.real {ℓ | ℓ ∈ B.Short m a ∧ r < B.slen ℓ} + B.μ.real (St \ R) + B.μ.real R := by
      have hcov : (univ : Set B.Leaf) ⊆ (((B.Rejected m a ∪ B.Long m a) ∪
          {ℓ | ℓ ∈ B.Short m a ∧ r < B.slen ℓ}) ∪ (St \ R)) ∪ R := by
        intro ℓ _
        by_cases e1 : ℓ ∈ B.Rejected m a
        · exact Or.inl (Or.inl (Or.inl (Or.inl e1)))
        by_cases e2 : ℓ ∈ B.Reaches m
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨e1, e2⟩)))
        rcases Nat.lt_or_ge r (B.slen ℓ) with e3 | e3
        · exact Or.inl (Or.inl (Or.inr ⟨⟨e1, e2⟩, e3⟩))
        by_cases e4 : ℓ ∈ R
        · exact Or.inr e4
        · exact Or.inl (Or.inr ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩)
      refine (measureReal_mono hcov (measure_ne_top _ _)).trans ?_
      refine (measureReal_union_le _ _).trans (add_le_add ?_ le_rfl)
      refine (measureReal_union_le _ _).trans (add_le_add ?_ le_rfl)
      refine (measureReal_union_le _ _).trans (add_le_add ?_ le_rfl)
      exact measureReal_union_le _ _
    have h7 := B.mass_ge
    have h8 := B.horiz_ge
    rw [Ct.Arcs.horiz] at h8
    have h9 : C310 T m (a m) * p ≤ C310 T m (a m) * (p + Wout) := by gcongr; linarith
    have h10 : Cerr * p / 2 + Wout / 2 + 1 ≤ (Cerr + 2) * (p + Wout) := by
      nlinarith [mul_nonneg hCerr hW, mul_nonneg hCerr (by linarith : (0 : ℝ) ≤ p)]
    have h11 : (K₀ + C310 T m (a m) + Cerr + 2) * (p + Wout) = K₀ * (p + Wout) +
        C310 T m (a m) * (p + Wout) + (Cerr + 2) * (p + Wout) := by ring
    rw [h11]; linarith

/-- **Theorem 3.1 from Proposition 3.11 and Section 4.** `𝓕` is the class of data that come from
maps. The
hypothesis `hupper` is the conclusion of Sections 4.1 to 4.4 for retained leaves: they have mass
at most
`3 κ p w / 16` for large `w` (`NEW`, not proved here; its combinatorial core is
`Amp.Blocks.exists_flags` and `Amp.prune_stable`).
It is asked only for `𝓕`: for all abstract data it should fail, as `exists_model` has data of mass
`p w / 2`. -/
theorem amplification_of_upper (T : ℕ → ℕ → ℕ → ℕ) {Cerr : ℝ} (hCerr : 0 ≤ Cerr)
    (𝓕 : ∀ (p : ℕ) [NeZero p] (κ w Wout : ℝ), Base p κ w Wout Cerr → Prop)
    (hcover : ∀ (p : ℕ) [NeZero p] (κ w Wout : ℝ) (B : Base p κ w Wout Cerr), 𝓕 p κ w Wout B →
      Nonempty (Cover B T))
    (hupper : ∀ (C' r : ℕ) (c am : ℝ), 0 < c → 0 < am → ∃ w₁ : ℝ, ∀ (p : ℕ) [NeZero p]
        (κ w Wout : ℝ)
      (B : Base p κ w Wout Cerr), 𝓕 p κ w Wout B → w₁ ≤ w → ∀ R, Retained B C' r c am R →
        B.μ.real R ≤ 3 * κ * (p * w) / 16) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (p : ℕ) [NeZero p] (κ w Wout : ℝ) (B : Base p κ w Wout Cerr),
      𝓕 p κ w Wout B → c₀ * (p * w) - p ≤ Wout := by
  obtain ⟨C', r, c, am, K, hc, ham, hK, h⟩ := prop_3_11 T hCerr (η := 1 / 200) (by norm_num)
  obtain ⟨w₁, hw₁⟩ := hupper C' r c am hc ham
  set w₂ := max w₁ 1
  have hw₂ : 0 < w₂ := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨min (1 / w₂) (1 / (50 * K)), by positivity, fun p _ κ w Wout B hB => ?_⟩
  have hκ1 := B.κ_ge
  have hκ2 := B.κ_le
  have hw := B.w_pos
  have hW : 0 ≤ Wout := (Finset.sum_nonneg fun i _ => B.V_nonneg i).trans B.vert
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hpw : 0 ≤ p * w := by positivity
  rcases le_or_gt w₂ w with hle | hlt
  · obtain ⟨C⟩ := hcover p κ w Wout B hB
    obtain ⟨R, hR, h1⟩ := h p κ w Wout B C ((le_max_right _ _).trans hle)
    have h2 := hw₁ p κ w Wout B hB ((le_max_left _ _).trans hle) R hR
    have h3 : 1 / 50 ≤ 1 / (4 * κ) - 1 / 50 - 3 * κ / 16 := by
      have : 3 * κ / 16 + 1 / 25 ≤ 1 / (4 * κ) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      linarith
    have h4 : p * w / 50 ≤ K * (p + Wout) := by
      have h5 := mul_le_mul_of_nonneg_right h3 hpw
      have h6 : (1 / (4 * κ) - 1 / 50 - 3 * κ / 16) * (p * w) =
          p * w / (4 * κ) - 4 * (1 / 200) * (p * w) - 3 * κ * (p * w) / 16 := by ring
      rw [h6] at h5; linarith
    have h5 : 1 / (50 * K) * (p * w) ≤ p + Wout := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
    have := mul_le_mul_of_nonneg_right (min_le_right (1 / w₂) (1 / (50 * K))) hpw
    linarith
  · have h1 := mul_le_mul_of_nonneg_right (min_le_left (1 / w₂) (1 / (50 * K))) hpw
    have h2 : 1 / w₂ * (p * w) ≤ p := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hw₂, one_mul]; gcongr
    linarith

/-! ## The hypotheses are satisfiable

A model for every `p` and every `w > 0`: arcs `K_i → K_{i+1}` of weight `w/2`, all disks primary,
and walks of
one segment. It checks consistency only. No walk in it reaches two new disks, so `topo` and
`crossing` are not
tested beyond `m = 1`. -/

namespace Model
variable (p : ℕ) [NeZero p] (w : ℝ)

/-- Sheets of the model. -/
abbrev Sh := ZMod 256

/-- Local monodromy: translation by 1. -/
abbrev lp : ℕ → Equiv.Perm Sh := fun _ => Equiv.addRight 1

instance instWalkZModMeasurableSpace : MeasurableSpace (ZMod p) := ⊤
instance : DiscreteMeasurableSpace (ZMod p) := ⟨fun _ => trivial⟩

/-- Leaves. -/
abbrev Lf := ZMod p × ℝ

/-- Mass of the leaves. -/
def mu : Measure (Lf p) := (Measure.count : Measure (ZMod p)).prod (volume.restrict (Icc 0 (w / 2)))

instance : IsFiniteMeasure (mu p w) := by unfold mu; infer_instance

omit [NeZero p] in
lemma mu_fst (S : Set (ZMod p)) : mu p w (S ×ˢ univ) = S.encard * ENNReal.ofReal (w / 2) := by
  rw [mu, Measure.prod_prod, Measure.count_apply (MeasurableSet.of_discrete)]
  simp

omit [NeZero p] in
lemma mu_singleton (ℓ : Lf p) : mu p w {ℓ} = 0 := by
  have : ({ℓ} : Set (Lf p)) = {ℓ.1} ×ˢ {ℓ.2} := by ext x; simp [Prod.ext_iff]
  rw [this, mu, Measure.prod_prod]; simp

/-- Area of `U_N`. -/
def area : Measure (Lf p × ℝ) := (mu p w).prod (volume.restrict (Ioo 0 1))

omit [NeZero p] in
lemma area_strip (i : ZMod p) : area p w {z | z.1.1 = i} = ENNReal.ofReal (w / 2) := by
  have : {z : Lf p × ℝ | z.1.1 = i} = ({i} ×ˢ univ) ×ˢ univ := by ext z; simp
  rw [this, area, Measure.prod_prod, mu_fst]; simp

lemma closure_smul_mem {S : Set ℕ} (hS : S.Nonempty) (x y : Sh) :
    ∃ h ∈ Subgroup.closure (lp '' S), h x = y :=
  by
  obtain ⟨k, hk⟩ := hS
  refine
    ⟨(Equiv.addRight 1) ^ (y - x).val,
      Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_image_of_mem lp hk)) _, ?_⟩
  have : ∀ n : ℕ, ((Equiv.addRight (1 : Sh)) ^ n) x = x + n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih]; simp [add_assoc]
  rw [this, ZMod.natCast_zmod_val]; ring

lemma nonempty_times (i : ZMod p) : {k | k < 8 * p ∧ ((k : ℕ) + 1 : ZMod p) = i}.Nonempty := by
  refine ⟨(i - 1).val, ?_, ?_⟩
  · have := ZMod.val_lt (i - 1); have := NeZero.pos p; omega
  · rw [ZMod.natCast_zmod_val]; ring

lemma orbit_univ (i : ZMod p) (x : Sh) : MulAction.orbit
    (Subgroup.closure (lp '' {k | k < 8 * p ∧ ((k : ℕ) + 1 : ZMod p) = i})) x = univ :=
  eq_univ_of_forall fun y => by
    obtain ⟨h, hh, hy⟩ := closure_smul_mem (nonempty_times p i) x y
    exact ⟨⟨h, hh⟩, hy⟩

/-- Components: all primary. -/
def tw : Tower p where
  C := fun _ => ZMod p
  f := fun _ j => j + 1
  prim := fun _ j => j
  prim_inj := fun _ _ _ h => h
  f_prim := fun _ _ => rfl

lemma tw_deg (j : ZMod p) : (tw p).deg (8 * p) j = 2 ^ 8 := (tw p).deg_primary (NeZero.pos p) j

/-- Oriented arcs. -/
abbrev Ac := ZMod p × Bool

/-- Initial end of an arc. -/
def src : Ac p → ZMod p := fun α => if α.2 then α.1 else α.1 + 1

lemma filter_src (i : ZMod p) :
    (Finset.univ.filter fun α : Ac p => src p α = i) = {(i, true), (i - 1, false)} :=
  by
  ext ⟨j, b⟩
  rw [Finset.mem_filter]
  cases b <;> simp [src, eq_sub_iff_add_eq]

omit [NeZero p] in
lemma sum_half_le (hw : 0 < w) {Y : ZMod p} {F : Finset (Ac p)} (hF : ∀ α ∈ F, src p α = Y)
    (hY : (Y, true) ∉ F) : ∑ _α ∈ F, w / 2 ≤ w / 2 :=
  by
  have h1 : F ⊆ {(Y - 1, false)} := by
    rintro ⟨j, b⟩ hα
    have h := hF _ hα
    cases b with
    | true => simp only [src, ite_true] at h; subst h; exact absurd hα hY
    | false =>
      have h : j + 1 = Y := h
      rw [Finset.mem_singleton, ← h, add_sub_cancel_right]
  have h2 : (#F : ℝ) ≤ 1 := by
    exact_mod_cast (Finset.card_le_card h1).trans (Finset.card_singleton _).le
  rw [Finset.sum_const, nsmul_eq_mul]; nlinarith

lemma strip_area_le (hw : 0 < w) (Y : ZMod p) {S : ℝ} (hS : S ≤ w / 2) (n : ℕ) :
    w / 2 ≤ ((tw p).deg (8 * p) Y : ℝ) * (w - S + 2 * n + 2) := by
  rw [tw_deg]; push_cast
  have : (0 : ℝ) ≤ 2 * n := by positivity
  nlinarith

lemma sum_src (i : ZMod p) : ∑ α : Ac p with src p α = i, w / 2 = w := by
  rw [filter_src, Finset.sum_pair (by simp)]; ring

/-- The arcs of the model. -/
def arcs (hw : 0 < w) : Arcs p 1 w 0 0 where
  Arc := Ac p
  rev := fun α => (α.1, !α.2)
  asrc := src p
  atgt := fun α => src p (α.1, !α.2)
  X := fun _ => w / 2
  V := fun _ => 0
  lw := fun _ => w
  rev_rev := fun α => by simp
  asrc_rev := fun α => rfl
  X_rev := fun _ => rfl
  X_nonneg := fun _ => by positivity
  V_nonneg := fun _ => le_rfl
  card_arc := by simp [ZMod.card]; omega
  w_pos := hw
  κ_ge := le_rfl
  κ_le := by norm_num
  inc_le := fun i => by rw [sum_src]; simp
  lw_le := fun _ => by simp
  lw_ge := fun _ => by linarith
  err := by simp only [sum_src]; simp
  vert := by simp

/-- The leaves are vertical segments. -/
def fl : Flow (mu p w) (area p w) (ENNReal.ofReal 1) where
  pos := id
  speed := fun _ => 1
  pos_meas := measurable_id
  speed_meas := measurable_const
  area_le := fun S hS => by simp [area]

omit [NeZero p] in
lemma strip_metric (i : ZMod p) : ∃ ρ : Lf p × ℝ → ℝ≥0∞, Measurable ρ ∧
    ∫⁻ y, ρ y ^ 2 ∂(area p w) = ENNReal.ofReal (w / 2) ∧
    ∀ ℓ : Lf p, ℓ.1 = i → ∀ y, ρ (ℓ, y) = 1 := by
  have hm : MeasurableSet {z : Lf p × ℝ | z.1.1 = i} :=
    (measurable_fst.comp measurable_fst) (MeasurableSet.of_discrete (s := {i}))
  refine ⟨{z : Lf p × ℝ | z.1.1 = i}.indicator 1, measurable_one.indicator hm, ?_, fun ℓ h y => ?_⟩
  · rw [← area_strip p w i, ← lintegral_indicator_one hm]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ {z : Lf p × ℝ | z.1.1 = i} <;> simp [hz]
  · rw [indicator_of_mem (by exact h)]; rfl

open scoped Classical in
/-- The model, downstairs. -/
def base (hw : 0 < w) : Base p 1 w 0 0
    where
  toArcs := arcs p w hw
  tower := tw p
  Sheet := Sh
  loop := lp
  trans := fun x y =>
    closure_smul_mem (S := {k | k < 8 * p})
      ⟨0, (by have := NeZero.pos p; omega : 0 < 8 * p)⟩ x y
  Disk := ZMod p
  ov := id
  dk := fun i _ => i
  over_dk := fun _ _ => rfl
  dk_surj := fun _ => ⟨0, rfl⟩
  dk_eq := fun i x y => by rw [orbit_univ]; simp
  comp := id
  comp_deg := fun i x => by
    rw [orbit_univ, Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card];
    exact (tw_deg p i).symm
  prim := id
  over_prim := fun _ => rfl
  comp_prim := fun _ => rfl
  Seg := ZMod p
  sSrc := id
  sTgt := fun i => some (i + 1)
  proj := fun i => some (i, true)
  proj_src := by rintro s α h; obtain rfl := Option.some.inj h; simp [arcs, src]
  proj_tgt := by
    rintro s α h; obtain rfl := Option.some.inj h
    exact ⟨_, rfl, by simp [arcs, src]⟩
  lift_card := fun Y α =>
    by
    have h : {s : ZMod p | id s = Y ∧ some ((s, true) : Ac p) = some α} ⊆ { Y } :=
      fun s hs => hs.1
    refine (encard_le_encard h).trans ?_
    rw [encard_singleton]
    exact_mod_cast (tw_deg p Y).symm ▸ (by norm_num : 1 ≤ 2 ^ 8)
  Leaf := Lf p
  μ := mu p w
  noatom := mu_singleton p w
  mass_ge :=
    by
    have h : (mu p w).real univ = p * (w / 2) :=
      by
      have := mu_fst p w univ
      rw [univ_prod_univ] at this
      rw [Measure.real, this, Set.encard_univ, ENat.card_eq_coe_fintype_card, ZMod.card,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      simp
    rw [h]
    have h2 : ∑ _α : Ac p, w / 2 = p * w :=
      by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card,
        Fintype.card_bool, nsmul_eq_mul]
      push_cast; ring
    change (∑ _α : Ac p, w / 2) / 2 - 1 ≤ _
    rw [h2]; linarith
  start := Prod.fst
  slen := fun _ => 1
  slen_pos := fun _ => one_pos
  seg := fun ℓ _ => ℓ.1
  seg_start := fun _ => rfl
  chain := fun _ n h => by omega
  trim := fun _ n h h' => by omega
  ends := fun _ Y _ => ⟨Y, rfl⟩
  piece := fun _ _ => Ioo 0 1
  piece_meas := fun _ _ => measurableSet_Ioo
  piece_sub := fun _ _ => subset_rfl
  piece_disj := fun _ n n' h h' hne => absurd (by omega) hne
  UN := Lf p × ℝ
  AN := area p w
  flow := fl p w
  end_metric := fun Y F hF =>
    by
    by_cases hY : ((Y, true) : Ac p) ∈ F
    · refine
        ⟨0, measurable_const, by simp, fun ℓ n _ h h' =>
          absurd (congrArg some ?_) (h' _ hY)⟩
      exact Prod.ext h rfl
    · obtain ⟨ρ, h1, h2, h3⟩ := strip_metric p w Y
      refine ⟨ρ, h1, ?_, fun ℓ n _ h _ => ?_⟩
      · rw [h2]
        exact ENNReal.ofReal_le_ofReal (strip_area_le p w hw Y (sum_half_le p w hw hF hY) _)
      · simp [Flow.len, fl, h3 ℓ h]
  test_metric := fun s α _ =>
    by
    obtain ⟨ρ, h1, h2, h3⟩ := strip_metric p w s
    refine ⟨ρ, h1, ?_, fun ℓ n _ h => ?_⟩
    · rw [h2]; refine ENNReal.ofReal_le_ofReal ?_
      change _ ≤ w / 2 + 3; linarith
    · simp [Flow.len, fl, h3 ℓ h]

end Model

namespace Model
variable (p : ℕ) [NeZero p] (w : ℝ)

/-- A copy of the sheets with the discrete σ-algebra. -/
def Sh' := Sh
instance : MeasurableSpace Sh' := ⊤
instance : DiscreteMeasurableSpace Sh' := ⟨fun _ => trivial⟩
instance : Fintype Sh' := inferInstanceAs (Fintype (ZMod 256))

/-- Lifts of leaves. -/
abbrev Up' := Lf p × Fin 1

/-- Mass upstairs. -/
def mu' : Measure (Up' p) := (mu p w).prod Measure.count

instance : IsFiniteMeasure (mu' p w) := by unfold mu'; infer_instance

omit [NeZero p] in
lemma mu'_singleton (ℓ : Up' p) : mu' p w {ℓ} = 0 := by
  have : ({ℓ} : Set (Up' p)) = {ℓ.1} ×ˢ {ℓ.2} := by ext x; simp [Prod.ext_iff]
  rw [this, mu', Measure.prod_prod, mu_singleton, zero_mul]

/-- The leaves upstairs, on the sheet 0. -/
def ufl : Flow (mu' p w) ((area p w).prod (Measure.count : Measure Sh')) (ENNReal.ofReal 1)
    where
  pos := fun z => ((z.1.1, z.2), (0 : ZMod 256))
  speed := fun _ => 1
  pos_meas :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk measurable_const
  speed_meas := measurable_const
  area_le := fun S hS =>
    by
    have hpos :
      Measurable fun z : Up' p × ℝ => (((z.1.1, z.2), (0 : ZMod 256)) : (Lf p × ℝ) × Sh') :=
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk measurable_const
    have hs : Measurable fun z : Lf p × ℝ => ((z, (0 : ZMod 256)) : (Lf p × ℝ) × Sh') :=
      measurable_id.prodMk measurable_const
    set S₀ : Set (Lf p × ℝ) := (fun z => ((z, (0 : ZMod 256)) : (Lf p × ℝ) × Sh')) ⁻¹' S
    have hS₀ : MeasurableSet S₀ := hs hS
    have h1 :
      ((mu' p w).prod (volume.restrict (Ioo (0 : ℝ) 1)))
          ((fun z : Up' p × ℝ => (((z.1.1, z.2), (0 : ZMod 256)) : (Lf p × ℝ) × Sh')) ⁻¹'
            S) =
        area p w S₀ :=
      by
      rw [Measure.prod_apply (hpos hS), area, Measure.prod_apply hS₀, mu',
        lintegral_prod _ (measurable_measure_prodMk_left (hpos hS)).aemeasurable]
      refine lintegral_congr fun ℓ => ?_
      rw [lintegral_count]; simp; rfl
    have h2 : area p w S₀ ≤ ((area p w).prod (Measure.count : Measure Sh')) S := by
      calc
        area p w S₀ =
            ((area p w).prod (Measure.count : Measure Sh'))
              (S₀ ×ˢ ({(0 : ZMod 256)} : Set Sh')) :=
          by
            rw [Measure.prod_prod]
            exact ((congrArg _ (Measure.count_singleton (α := Sh') _)).trans (mul_one _)).symm
        _ ≤ _ := measure_mono (by rintro ⟨z, x⟩ ⟨h, rfl⟩; exact h)
    simp only [one_pow, lintegral_one, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, ENNReal.ofReal_one, one_mul]
    exact h1.le.trans h2

variable (hw : 0 < w)

lemma long_one {m : ℕ} {a : ℕ → ℝ} {ℓ : Lf p} (h : ℓ ∈ (base p w hw).Long m a) : m ≤ 1 := by
  obtain ⟨n, hn, hc⟩ := h.2
  change n ≤ 1 at hn
  have h1 := card_met_succ_le ((base p w hw).dvis ℓ) 0
  have h2 := card_met_zero ((base p w hw).dvis ℓ)
  have h3 := Finset.card_le_card (met_mono ((base p w hw).dvis ℓ) hn)
  change #(met _ (0 + 1)) ≤ _ at h1
  simp only [zero_add] at h1
  omega

omit [NeZero p] in
lemma meas_fst {P : ZMod p → Prop} : MeasurableSet {ℓ : Up' p | P ℓ.1.1} :=
  (measurable_fst.comp measurable_fst : Measurable fun ℓ : Up' p => ℓ.1.1)
    (MeasurableSet.of_discrete (s := {i | P i}))

lemma long_iff {m : ℕ} {a : ℕ → ℝ} (ℓ ℓ' : Lf p) (h : ℓ.1 = ℓ'.1) :
    ℓ ∈ (base p w hw).Long m a ↔ ℓ' ∈ (base p w hw).Long m a := by
  have : (base p w hw).seg ℓ = (base p w hw).seg ℓ' := by funext n; exact h
  let Q : (ℕ → (base p w hw).Seg) → Prop := fun s =>
    (¬ ∃ n < 1, #(met (vis (base p w hw).sSrc (base p w hw).sTgt s) n) ≤ m ∧
      ¬ (base p w hw).Allowed (a #(met (vis (base p w hw).sSrc (base p w hw).sTgt s) n)) (s n)) ∧
    ∃ n ≤ 1, m + 1 ≤ #(met (vis (base p w hw).sSrc (base p w hw).sTgt s) n)
  change Q ((base p w hw).seg ℓ) ↔ Q ((base p w hw).seg ℓ')
  rw [this]

variable {p w hw} in
/-- An element of the monodromy group as a permutation. -/
def toP (g : (base p w hw).Mon) : Equiv.Perm Sh := g.val

/-- Walks upstairs. -/
abbrev uv (ℓ : Up' p) : ℕ → Option (ZMod p) := vis id (fun i => some (i + 1)) (fun _ => ℓ.1.1)

lemma translation_eq {S : Set ℕ} {g : Equiv.Perm Sh} (hg : g ∈ Subgroup.closure (lp '' S)) :
    ∀ x : Sh, g x = x + g 0 := by
  induction hg using Subgroup.closure_induction with
  | mem g hg => obtain ⟨k, -, rfl⟩ := hg; intro x; simp
  | one => intro x; simp
  | mul g h _ _ h1 h2 =>
    intro x; rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h2 x, h1, h1 (h 0)]; ring
  | inv g _ h1 =>
    intro x
    rw [Equiv.Perm.inv_eq_iff_eq, h1, ← sub_eq_iff_eq_add.2 (h1 (g⁻¹ 0))]
    simp

lemma mon_eq (g : (base p w hw).Mon) (x : Sh) : toP g x = x + toP g 0 := translation_eq g.property x

lemma mon_trans (x y : Sh) : ∃ g : (base p w hw).Mon, (toP g) x = y := by
  obtain ⟨h, hh, hy⟩ := closure_smul_mem (S := {k | k < 8 * p})
    ⟨0, (by have := NeZero.pos p; omega : 0 < 8 * p)⟩ x y
  exact ⟨⟨h, hh⟩, hy⟩

lemma card_mon : Nat.card (base p w hw).Mon = Nat.card Sh :=
  by
  refine
    Nat.card_eq_of_bijective (fun g => (toP g) 0)
      ⟨fun g g' h => ?_, fun y => mon_trans p w hw 0 y⟩
  refine Subtype.ext (Equiv.ext fun (x : Sh) => ?_)
  change toP g x = toP g' x
  rw [mon_eq p w hw g, mon_eq p w hw g']; exact congrArg _ h

open scoped Classical in
/-- The model, upstairs. -/
def cover : Cover (base p w hw) (fun _ _ _ => 1)
    where
  x₀ := (0 : ZMod 256)
  e := 1
  e_eq := by rw [one_mul, card_mon]; rfl
  Isl := ZMod p
  isl := fun i _ => i
  isl_eq := fun i g g' => by
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    obtain ⟨h, hh, hy⟩ := closure_smul_mem (nonempty_times p i) ((toP g) 0) ((toP g') 0)
    refine ⟨h, hh, Equiv.ext fun (x : Sh) => ?_⟩
    have h1 := translation_eq hh
    change toP g' x = h (toP g x)
    rw [mon_eq p w hw g', mon_eq p w hw g x, ← hy, h1 (toP g 0), h1 (x + toP g 0)]; ring
  isl_surj := fun I => ⟨I, 1, rfl⟩
  actIsl := { smul := fun _ i => i, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  smul_isl := fun _ _ _ => rfl
  down := id
  down_isl := fun _ _ => rfl
  USeg := ZMod p
  actUSeg :=
    { smul := fun _ i => i, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  rev := id
  smul_rev := fun _ _ => rfl
  uSrc := id
  uTgt := fun i => some (i + 1)
  sdown := id
  uSrc_down := fun _ => rfl
  uTgt_down := fun _ => rfl
  lift_card_up := fun I α =>
    by
    have h : {s : ZMod p | id s = I ∧ (base p w hw).proj (id s) = some α} ⊆ { I } :=
      fun s hs => hs.1
    refine (encard_le_encard h).trans ?_
    rw [encard_singleton]; exact_mod_cast Nat.card_pos
  useg := fun ℓ _ => ℓ.1.1
  useg_down := fun _ _ _ => rfl
  uchain := fun _ n h => by change n + 1 < 1 at h; omega
  borelLeaf := inferInstanceAs (StandardBorelSpace (ZMod p × ℝ))
  Sg := (Lf p × ℝ) × Sh'
  csSg := inferInstance
  actSg :=
    { smul := fun g z => (z.1, (toP g) z.2)
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  smul_meas := fun g =>
    measurable_fst.prodMk
      ((measurable_from_top (f := fun x : Sh' => ((toP g) x : Sh'))).comp measurable_snd)
  AS := (area p w).prod Measure.count
  Us := Lf p × ℝ
  AU := area p w
  G := Prod.fst
  G_meas := measurable_fst
  G_smul := fun _ _ => rfl
  G_trans := by
    rintro ⟨z, x⟩ ⟨z', x'⟩ h
    obtain ⟨g, hg⟩ := mon_trans p w hw x x'
    exact ⟨g, Prod.ext h hg⟩
  area_eq := fun S hS => by
    rw [Measure.prod_apply hS]
    refine lintegral_congr fun y => ?_
    rw [Measure.count_apply (MeasurableSet.of_discrete)]
    congr 1
    rw [←
      (show Function.Injective (Prod.mk y : Sh' → (Lf p × ℝ) × Sh') from fun a b h =>
          (Prod.ext_iff.1 h).2).encard_image]
    congr 1
    ext ⟨z, x⟩; constructor
    · rintro ⟨x', hx, h⟩; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h; exact ⟨hx, rfl⟩
    · rintro ⟨h, h'⟩; obtain rfl : z = y := h'; exact ⟨x, h, rfl⟩
  uflow := ufl p w
  udom := fun _ => Ioo 0 1
  piece_udom := fun _ _ _ => subset_rfl
  uinj := by
    rintro ⟨⟨ℓ, a⟩, y⟩ - ⟨⟨ℓ', a'⟩, y'⟩ - h
    have h1 := (Prod.ext_iff.1 h).1
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h1
    exact Prod.ext (Prod.ext h2 (Subsingleton.elim _ _)) h3
  utest := fun α =>
    by
    obtain ⟨ρ, h1, h2, h3⟩ := strip_metric p w (Prod.fst α)
    refine ⟨ρ, h1, ?_, fun ℓ n _ h => ?_⟩
    · rw [h2]; refine ENNReal.ofReal_le_ofReal ?_
      change _ ≤ w / 2 + 3; linarith
    · have h4 : ℓ.1.1 = Prod.fst α := congrArg Prod.fst (Option.some.inj h)
      have h5 : ∀ y, (ρ ∘ Prod.fst) ((ufl p w).pos (ℓ, y)) * (ufl p w).speed (ℓ, y) = 1 :=
        fun y => by change ρ (ℓ.1, y) * 1 = 1; rw [h3 _ h4, mul_one]
      change
        1 ≤
          ∫⁻ y in Ioo (0 : ℝ) 1,
            (ρ ∘ Prod.fst) ((ufl p w).pos (ℓ, y)) * (ufl p w).speed (ℓ, y)
      simp only [h5]; simp
  grad := fun _ _ => 0
  grad_meas := fun _ _ => measurable_const
  grad_energy := fun _ _ => by simp
  coarea := fun L L' _ _ γ =>
    by
    refine le_of_eq_of_le (b := 0) ?_ bot_le
    have hdiag : ((mu' p w).prod (mu' p w)) (diagonal (Up' p)) = 0 :=
      by
      rw [Measure.prod_apply measurableSet_diagonal]
      have : ∀ x : Up' p, mu' p w (Prod.mk x ⁻¹' diagonal (Up' p)) = 0 := fun x =>
        by
        have : Prod.mk x ⁻¹' diagonal (Up' p) = { x } := by ext y; simp [eq_comm]
        rw [this, mu'_singleton]
      simp [this]
    refine measure_mono_null ?_ hdiag
    rintro ⟨⟨ℓ, a⟩, ⟨ℓ', a'⟩⟩ ⟨-, -, y, -, y', -, h⟩
    have h1 := (Prod.ext_iff.1 (Prod.ext_iff.1 h).1).1
    exact Prod.ext h1 (Subsingleton.elim _ _)
  Cls := Unit
  pcls := fun _ _ => ()
  lcls := fun _ _ => ()
  coord := fun ℓ => ℓ.1.2
  coord_meas := measurable_snd.comp measurable_fst
  coord_inj := fun m a ℓ ℓ' _ _ _ h _ h' =>
    Prod.ext (Prod.ext (Option.some.inj h) h') (Subsingleton.elim _ _)
  meas_label := fun m a I₀ h c c' =>
    by
    have :
      ∀ ℓ : Up' p,
        ℓ.1 ∈ (base p w hw).Long m a ↔ (ℓ.1.1, (0 : ℝ)) ∈ (base p w hw).Long m a :=
      fun ℓ => long_iff p w hw _ _ rfl
    refine
      (congrArg MeasurableSet (Set.ext fun ℓ => and_congr_left fun _ => (this ℓ).symm)).mp
        (meas_fst p (P := fun i =>
          ((i, (0 : ℝ)) : Lf p) ∈ (base p w hw).Long m a ∧
            vis id (fun i => some (i + 1)) (fun _ => i) 0 = I₀ ∧
              ∀ j : Fin m,
                vis id (fun i => some (i + 1)) (fun _ => i)
                      (hit (vis id (fun i => some (i + 1)) (fun _ => i)) (j + 1)) =
                    h j ∧
                  () = c j ∧ () = c' j))
  meas_term := fun m a k _ _ =>
    by
    have :
      ∀ ℓ : Up' p,
        ℓ.1 ∈ (base p w hw).Long m a ↔ (ℓ.1.1, (0 : ℝ)) ∈ (base p w hw).Long m a :=
      fun ℓ => long_iff p w hw _ _ rfl
    have h2 :=
      (measurable_fst (α := Up' p) (β := ℝ)
            (meas_fst p (P := fun i =>
              ((i, (0 : ℝ)) : Lf p) ∈ (base p w hw).Long m a))).inter
        (measurable_snd (α := Up' p) (β := ℝ) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1)))
    refine (congrArg MeasurableSet (Set.ext fun z => ?_)).mp h2
    exact and_congr_left fun _ => (this z.1).symm
  topo := fun m a I₀ h P V E D _ _ j _ _ =>
    ⟨Finset.card_le_one.2 fun _ _ _ _ => rfl, Finset.card_le_one.2 fun _ _ _ _ => rfl⟩
  crossing := by
    intro m a k γ f g₁ g₂ f' g₁' g₂' hk hkm hl _ hs hs' _ _ _ _ _ hpt
    obtain ⟨y, -, y', -, h⟩ := hpt
    have h1 : f.1 = f'.1 := (Prod.ext_iff.1 (Prod.ext_iff.1 h).1).1
    have h2 : f.1.1 = f'.1.1 := congrArg Prod.fst h1
    have hm : m ≤ 1 := long_one p w hw (hl f (by simp))
    obtain rfl : k = 1 := by omega
    obtain rfl : m = 1 := by omega
    have e1 : g₁.1.1 = f.1.1 := Option.some.inj (hs g₁ (by simp) f rfl).1
    have e2 : g₁'.1.1 = f'.1.1 := Option.some.inj (hs' g₁' (by simp) f' rfl).1
    have e3 : uv p g₁' = uv p g₁ := by unfold uv; rw [e1, e2, h2]
    have hr : ∃ n, 1 + 1 ≤ #(met (uv p g₁) n) := by
      obtain ⟨n, -, hn⟩ := (hl g₁ (by simp)).2; exact ⟨n, hn⟩
    refine ⟨Or.inl h2, fun _ => Or.inl ⟨g₁', by simp, Or.inr ?_⟩⟩
    have e4 : (fun n => (uv p g₁' n).map fun i => i) = uv p g₁ := by
      funext n; rw [e3]
      exact Option.map_id'
    change
      ∃ n₀ ≤ hit (fun n => (uv p g₁' n).map fun i => i) 1,
        (fun n => (uv p g₁' n).map fun i => i) n₀ = _ ∧ _
    rw [e4]
    refine ⟨0, Nat.zero_le _, rfl, fun j hj hj' => ?_⟩
    obtain rfl : j = 1 := by omega
    exact ⟨_, hit_pos le_rfl hr, (congrArg (fun v => hit v 1) e4).symm.le, congrFun e4 _⟩

end Model

end MLC.Walks
