/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.Data.List.GetD
public import LeanPool.MandelbrotLocalConnectivity.AlignModel
public import LeanPool.MandelbrotLocalConnectivity.SurfaceTrimD

/-!
# The time-`t` runs of the trimmed lifts ([Jas26a, Sections 3.3 and 4.1])

Definitions only, for the fields `tlen`, `tseg`, `tpiece` of `AmpFinal.Align` for actual maps.

Setting: `Z : SegData R hn E t₀ η τ` (`MLC/SurfaceTrim.lean`; `τ` is the thinness of the disks,
there called `t`), `n` the time of the frame
(`n = 8p`), `V = F^[n] ⁻¹' U` the surface `U_N`, the holes `A = Tn F K n`. The time is `m ≤ n`; it
enters only through the set `Ct m` of the disks
of time `m`, those that meet `A_m = Tn F K m`.

* `run Z ℓ i j`: the prolonged path of the segments `i, …, j` of the leaf `ℓ`, an open path on
  `(0,1)`:
  on `(0,1/3]` the vertical path of the annular cover `Z.Q` of the initial disk `src ℓ i`, from
  its hole up to the point of height `τ` at which the
  `i`-th segment starts (`Z.lift ℓ i (Z.c ℓ i)`); on `[1/3,2/3]` the leaf over `[c ℓ i, d ℓ j]`,
  affinely, passages included; on `[2/3,1)` the
  vertical path of the annular cover of the final disk `tgt ℓ j` down to its hole, from a point of
  height `τ` over the end of the `j`-th segment.
* `runs Z C ℓ`: the runs for a set `C` of cut disks, as pairs `(i, j)`: `i` runs over the indices
  with `src ℓ i ∈ C`, and `j ≥ i` is the first index
  with `j + 1 = N ℓ` or `src ℓ (j + 1) ∈ C`.
* `nruns Z m ℓ`: the runs at time `m` whose prolonged path is not trivial (`AlignM.OTriv`) in `V`
  with the holes `A_m`.
* `tlen`, `tpiece`, `tseg`: their number, their heights `Ioo (c ℓ i) (d ℓ j)`, and the class in `ℂ
  \ P^{-m}(D)` of the prolonged path through `k`
  (for the marking, `k = kk n m` of `AlignM.Mk`), via `AlignM.Rd`.
-/

@[expose] public section

open Set Filter Topology Complex Metric unitInterval

noncomputable section
namespace MLC.AlignActual
open MLC.Surf

variable {F : ℂ → ℂ} {x₀ : ℂ} {p : ℕ} [NeZero p] {K : ZMod p → Set ℂ} {n : ℕ}
  {R : Frame F x₀ K n} {U : Set ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} {lw : ZMod p → ℝ}
  {Cerr : ℝ} {D : Canon U K lw Cerr} {hn : (n : ZMod p) = 0} {E : D.Quads h P} {t₀ η τ : ℝ}

/-- the components of `A = Tn F K n` in the disks of `C` -/
def Hole (R : Frame F x₀ K n) (C : Set R.Disk) : Set ℂ := Tn F K n ∩ ⋃ Y ∈ C, Y.val.2

/-- the disks of time `m`: those that meet `A_m = F^{-m}(𝒦)` -/
def Ct (R : Frame F x₀ K n) (m : ℕ) : Set R.Disk := {Y | (Y.val.2 ∩ Tn F K m).Nonempty}

variable (Z : SegData R hn E t₀ η τ)

/-- the final disk of the `j`-th segment (the initial one if the lift escapes there) -/
def fin (ℓ : Fin D.m × ℝ) (j : ℕ) : R.Disk := (Z.tgt ℓ j).getD (Z.src ℓ j)

open scoped Classical in
/--
a point of height `τ` of the annular cover of the final disk over the end of the `j`-th segment
-/
def zend (ℓ : Fin D.m × ℝ) (j : ℕ) : ℂ :=
  if hz :
      ∃ z ∈ Funnel.S (h (fin Z ℓ j).val.1),
        z.im = τ ∧ Z.Q (fin Z ℓ j) z = lp D.qh (ℓ, Z.d ℓ j) then
    hz.choose
  else 0

/-- **The prolonged path of the segments `i, …, j`** of `ℓ`, an open path on `(0,1)` -/
def run (ℓ : Fin D.m × ℝ) (i j : ℕ) (u : ℝ) : ℂ :=
  if u ≤ 1 / 3 then
    Z.Q (Z.src ℓ i) (((Z.lift ℓ i (Z.c ℓ i)).re : ℂ) + ((3 * u * τ : ℝ) : ℂ) * Complex.I)
  else
    if u ≤ 2 / 3 then lp D.qh (ℓ, Z.c ℓ i + (3 * u - 1) * (Z.d ℓ j - Z.c ℓ i))
    else Z.Q (fin Z ℓ j) (((zend Z ℓ j).re : ℂ) + ((3 * (1 - u) * τ : ℝ) : ℂ) * Complex.I)

open scoped Classical in
/-- the first index `j ≥ i` with `j + 1 = N ℓ` or `src ℓ (j + 1) ∈ C` -/
def rend (C : Set R.Disk) (ℓ : Fin D.m × ℝ) (i : ℕ) : ℕ :=
  if hj : ∃ j, i ≤ j ∧ (j + 1 = Z.N ℓ ∨ Z.src ℓ (j + 1) ∈ C) then Nat.find hj else i

open scoped Classical in
/-- **The runs for the cut disks `C`**, in increasing order -/
def runs (C : Set R.Disk) (ℓ : Fin D.m × ℝ) : List (ℕ × ℕ) :=
  ((List.range (Z.N ℓ)).filter fun i => Z.src ℓ i ∈ C).map fun i => (i, rend Z C ℓ i)

open scoped Classical in
/-- **The non-trivial runs at time `m`**: not `OTriv` in `V = F^[n] ⁻¹' U` with the holes `A_m` -/
def nruns (m : ℕ) (ℓ : Fin D.m × ℝ) : List (ℕ × ℕ) :=
  (runs Z (Ct R m) ℓ).filter fun r => ¬ AlignM.OTriv (F^[n] ⁻¹' U) (Tn F K m) (run Z ℓ r.1 r.2)

/-- the `j`-th non-trivial run at time `m` -/
def nrun (m : ℕ) (ℓ : Fin D.m × ℝ) (j : ℕ) : ℕ × ℕ := (nruns Z m ℓ).getD j (0, 0)

/-- **`tlen`**: the number of non-trivial time-`m` segments -/
def tlen (m : ℕ) (ℓ : Fin D.m × ℝ) : ℕ := (nruns Z m ℓ).length

/-- **`tpiece`**: the heights of the `j`-th non-trivial time-`m` segment -/
def tpiece (m : ℕ) (ℓ : Fin D.m × ℝ) (j : ℕ) : Set ℝ :=
  if j < tlen Z m ℓ then Ioo (Z.c ℓ (nrun Z m ℓ j).1) (Z.d ℓ (nrun Z m ℓ j).2) else ∅

open scoped Classical in
/-- a representative in the model of the class of `γ` read through `k`, if there is one -/
def rep (k : ℂ → ℂ) (A : Set ℂ) (γ : ℝ → ℂ) : C(I, ℂ) :=
  if hx : ∃ x, AlignM.Rd k A γ x then hx.choose else ContinuousMap.const _ 0

/--
**`tseg`**: the class in `ℂ \ P^{-m}(D)` of the `j`-th non-trivial time-`m` segment, read through
`kk m` (`= kk n m` of the marking), on
the sphere -/
def tseg (a : ℂ) (kk : ℕ → ℂ → ℂ) (m : ℕ) (ℓ : Fin D.m × ℝ) (j : ℕ) : C(I, AlignM.Sph) :=
  AlignM.inc.comp (rep (kk m) (AlignM.DT a p m) (run Z ℓ (nrun Z m ℓ j).1 (nrun Z m ℓ j).2))

/-! ### The runs are in order -/

lemma rend_spec (C : Set R.Disk) (ℓ : Fin D.m × ℝ) {i : ℕ} (hi : i < Z.N ℓ) :
    i ≤ rend Z C ℓ i ∧
      rend Z C ℓ i < Z.N ℓ ∧
        ∀ j, i ≤ j → j + 1 < Z.N ℓ → Z.src ℓ (j + 1) ∈ C → rend Z C ℓ i ≤ j :=
  by
  classical
  have hex : ∃ j, i ≤ j ∧ (j + 1 = Z.N ℓ ∨ Z.src ℓ (j + 1) ∈ C) :=
    ⟨Z.N ℓ - 1, by omega, Or.inl (by omega)⟩
  have e : rend Z C ℓ i = Nat.find hex := by
    rw [rend, dite_eq_left_of_eq_true (eq_true hex)]
  have hs := Nat.find_spec hex
  have hm : Nat.find hex ≤ Z.N ℓ - 1 := Nat.find_min' hex ⟨by omega, Or.inl (by omega)⟩
  refine ⟨e ▸ hs.1, by rw [e]; omega, fun j hj hjN hjC => ?_⟩
  rw [e]; exact Nat.find_min' hex ⟨hj, Or.inr hjC⟩

lemma mem_runs {C : Set R.Disk} {ℓ : Fin D.m × ℝ} {r : ℕ × ℕ} (hr : r ∈ runs Z C ℓ) :
    r.1 < Z.N ℓ ∧ Z.src ℓ r.1 ∈ C ∧ r.2 = rend Z C ℓ r.1 := by
  classical
  simp only [runs, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at hr
  obtain ⟨i, ⟨h1, h2⟩, rfl⟩ := hr
  exact ⟨h1, h2, rfl⟩

lemma runs_le {C : Set R.Disk} {ℓ : Fin D.m × ℝ} {r : ℕ × ℕ} (hr : r ∈ runs Z C ℓ) :
    r.1 ≤ r.2 ∧ r.2 < Z.N ℓ :=
  by
  obtain ⟨h1, -, h3⟩ := mem_runs Z hr
  obtain ⟨a1, a2, -⟩ := rend_spec Z C ℓ h1
  rw [h3]; exact ⟨a1, a2⟩

lemma runs_pairwise (C : Set R.Disk) (ℓ : Fin D.m × ℝ) :
    (runs Z C ℓ).Pairwise fun r r' => r.2 < r'.1 :=
  by
  classical
  unfold runs
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ ((List.pairwise_lt_range (n := Z.N ℓ)).filter _)
  intro i i' hi hi' hii'
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hi hi'
  have :=
    (rend_spec Z C ℓ hi.1).2.2 (i' - 1) (by omega) (by omega)
      (by rw [show i' - 1 + 1 = i' by omega]; exact hi'.2)
  change rend Z C ℓ i < i'
  omega

open scoped Classical in
lemma nruns_sub (m : ℕ) (ℓ : Fin D.m × ℝ) : (nruns Z m ℓ).Sublist (runs Z (Ct R m) ℓ) :=
  List.filter_sublist

lemma nrun_mem {m : ℕ} {ℓ : Fin D.m × ℝ} {j : ℕ} (hj : j < tlen Z m ℓ) : nrun Z m ℓ j ∈ nruns Z m
    ℓ := by
  unfold nrun; rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj

lemma nrun_runs {m : ℕ} {ℓ : Fin D.m × ℝ} {j : ℕ} (hj : j < tlen Z m ℓ) :
    nrun Z m ℓ j ∈ runs Z (Ct R m) ℓ :=
  (nruns_sub Z m ℓ).subset (nrun_mem Z hj)

lemma nrun_not_triv {m : ℕ} {ℓ : Fin D.m × ℝ} {j : ℕ} (hj : j < tlen Z m ℓ) :
    ¬ AlignM.OTriv (F^[n] ⁻¹' U) (Tn F K m) (run Z ℓ (nrun Z m ℓ j).1 (nrun Z m ℓ j).2) := by
  classical
  have := nrun_mem Z hj
  simp only [nruns, List.mem_filter, decide_eq_true_eq] at this
  exact this.2

lemma nrun_lt {m : ℕ} {ℓ : Fin D.m × ℝ} {j j' : ℕ} (hj : j < tlen Z m ℓ)
    (hj' : j' < tlen Z m ℓ) (h : j < j') : (nrun Z m ℓ j).2 < (nrun Z m ℓ j').1 :=
  by
  have hp := ((runs_pairwise Z (Ct R m) ℓ).sublist (nruns_sub Z m ℓ))
  unfold nrun; rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hj']
  exact List.pairwise_iff_getElem.1 hp j j' hj hj' h

/-- the segments are in order -/
lemma d_le_c {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Z.L) {i j : ℕ} (hij : i < j) (hj : j < Z.N ℓ) :
    Z.d ℓ i ≤ Z.c ℓ j := by
  induction j, hij using Nat.le_induction with
  | base => exact Z.d_le_c ℓ hℓ i hj
  | succ j hij ih =>
    have h1 := ih (by omega)
    linarith [Z.c_lt_d ℓ hℓ j (by omega), Z.d_le_c ℓ hℓ j hj]

lemma tpiece_sub' {m : ℕ} {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Z.L) (j : ℕ) : tpiece Z m ℓ j ⊆ Ioo 0 1 := by
  unfold tpiece
  split_ifs with hj
  · obtain ⟨h1, h2⟩ := runs_le Z (nrun_runs Z hj)
    have h0 := (mem_runs Z (nrun_runs Z hj)).1
    have a1 := Z.le_c ℓ hℓ _ h0
    have a2 := Z.d_le ℓ hℓ _ h2
    have a3 := Z.trim ℓ hℓ
    intro y hy
    exact ⟨by linarith [a3.a_pos, hy.1], by linarith [a3.b_lt, hy.2]⟩
  · exact empty_subset _

lemma tpiece_disj' {m : ℕ} {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Z.L) {j j' : ℕ} (hj : j < tlen Z m ℓ)
    (hj' : j' < tlen Z m ℓ) (hne : j ≠ j') : Disjoint (tpiece Z m ℓ j) (tpiece Z m ℓ j') :=
  by
  have key :
    ∀ j j',
      j < tlen Z m ℓ →
        j' < tlen Z m ℓ → j < j' → Disjoint (tpiece Z m ℓ j) (tpiece Z m ℓ j') :=
    by
    intro j j' hj hj' h
    unfold tpiece; simp only [hj, hj', ↓reduceIte]
    have e := nrun_lt Z hj hj' h
    have h2 := (runs_le Z (nrun_runs Z hj')).2
    have h3 := (runs_le Z (nrun_runs Z hj')).1
    have := d_le_c Z hℓ e (by omega)
    exact disjoint_left.2 fun y hy hy' => by linarith [hy.2, hy'.1]
  rcases lt_or_gt_of_ne hne with h | h
  · exact key j j' hj hj' h
  · exact (key j' j hj' hj h).symm

end MLC.AlignActual
