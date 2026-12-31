/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SurfaceTrimC
public import LeanPool.MandelbrotLocalConnectivity.SurfaceTrimA

/-! ## 8. Gaps of a compact set of heights -/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory ENNReal
open scoped Real

noncomputable section
namespace MLC.Surf
open Funnel (S isOpen_S S_mono)

/-- `(c, d)` is a gap of `E`. -/
def Gap (E : Set ℝ) (c d : ℝ) : Prop := c ∈ E ∧ d ∈ E ∧ c < d ∧ ∀ y ∈ Ioo c d, y ∉ E

/--
A locally constant function on a compact set of reals that has equal values at the two ends of
every gap is constant. This replaces the finiteness of the crossings.
-/
theorem const_of_gaps {α : Type*} {E : Set ℝ} (hE : IsCompact E) {δ : ℝ → α}
    (hδ : ∀ y ∈ E, ∀ᶠ z in 𝓝[E] y, δ z = δ y) {u v : ℝ} (hu : u ∈ E) (hv : v ∈ E)
    (huv : u ≤ v) (hg : ∀ c d, u ≤ c → d ≤ v → Gap E c d → δ c = δ d) : δ u = δ v :=
  by
  classical
  let G : Set ℝ := {y ∈ E ∩ Icc u v | ∀ z ∈ E ∩ Icc u y, δ z = δ u}
  have huG : u ∈ G := ⟨⟨hu, le_rfl, huv⟩, fun z hz => by rw [le_antisymm hz.2.2 hz.2.1]⟩
  have hbd : BddAbove G := ⟨v, fun y hy => hy.1.2.2⟩
  set s := sSup G
  have hus : u ≤ s := le_csSup hbd huG
  have hsv : s ≤ v := csSup_le ⟨u, huG⟩ fun y hy => hy.1.2.2
  have hsE : s ∈ E :=
    (closure_minimal (fun y (hy : y ∈ G) => hy.1.1) hE.isClosed)
      (csSup_mem_closure ⟨u, huG⟩ hbd)
  have hlt : ∀ z ∈ E, u ≤ z → z < s → δ z = δ u := fun z hz h1 h2 =>
    by
    obtain ⟨y, hy, h3⟩ := exists_lt_of_lt_csSup ⟨u, huG⟩ h2
    exact hy.2 z ⟨hz, h1, h3.le⟩
  obtain ⟨ε, hε, h1⟩ := Metric.mem_nhdsWithin_iff.1 (hδ s hsE)
  have hs : δ s = δ u :=
    by
    obtain ⟨y, hy, h3⟩ := exists_lt_of_lt_csSup ⟨u, huG⟩ (show s - ε < s by linarith)
    have h4 : δ y = δ s :=
      h1
        ⟨by
          rw [mem_ball, Real.dist_eq, abs_sub_lt_iff]
          constructor <;> linarith [le_csSup hbd hy], hy.1.1⟩
    rw [← h4]; exact hy.2 y ⟨hy.1.1, hy.1.2.1, le_rfl⟩
  have hsG : s ∈ G :=
    ⟨⟨hsE, hus, hsv⟩, fun z hz =>
      by
      rcases hz.2.2.lt_or_eq with h | rfl
      · exact hlt z hz.1 hz.2.1 h
      · exact hs⟩
  rcases hsv.lt_or_eq with h2 | h2
  swap
  · rw [← h2]; exact hs.symm
  exfalso
    -- the next point of `E`
  have hE' : IsCompact (E ∩ Icc (s + ε / 2) (v)) := hE.inter_right isClosed_Icc
  by_cases h3 : ∃ z ∈ E, s < z ∧ z < s + ε ∧ z ≤ v
  · obtain ⟨z, hz, h4, h5, h6⟩ := h3
    have : z ∈ G :=
      ⟨⟨hz, by linarith, h6⟩, fun y hy =>
        by
        rcases lt_or_ge y s with h7 | h7
        · exact hlt y hy.1 hy.2.1 h7
        · rw [← hs];
          exact
            h1
              ⟨by
                rw [mem_ball, Real.dist_eq, abs_sub_lt_iff]
                constructor <;> linarith [hy.2.2], hy.1⟩⟩
    linarith [le_csSup hbd this]
  · push Not at h3
    have hne : (E ∩ Icc (s + ε / 2) v).Nonempty :=
      ⟨v, hv, by
        by_contra h7; push Not at h7
        linarith [h3 v hv h2 (by linarith)], le_rfl⟩
    obtain ⟨d, hd, hmin⟩ := hE'.exists_isLeast hne
    have hgap : Gap E s d :=
      ⟨hsE, hd.1, by linarith [hd.2.1], fun y hy hyE =>
        by
        rcases lt_or_ge y (s + ε / 2) with h7 | h7
        · linarith [h3 y hyE hy.1 (by linarith), hy.2, hd.2.2]
        · linarith [hmin ⟨hyE, h7, hy.2.le.trans hd.2.2⟩, hy.2]⟩
    have h8 := hg s d hus hd.2.2 hgap
    have : d ∈ G :=
      ⟨⟨hd.1, by linarith [hd.2.1], hd.2.2⟩, fun y hy =>
        by
        rcases hy.2.2.lt_or_eq with h7 | rfl
        · rcases lt_trichotomy y s with h9 | rfl | h9
          · exact hlt y hy.1 hy.2.1 h9
          · exact hs
          · exact absurd hy.1 (hgap.2.2.2 y ⟨h9, h7⟩)
        · rw [← h8, hs]⟩
    linarith [le_csSup hbd this, hd.2.1]

/-- Finitely many disjoint intervals of length at least `r` fit in `[a, b]`. -/
lemma finite_long {a b r : ℝ} (hr : 0 < r) {C : Set ℝ} (hC : C ⊆ Icc a b)
    (h : ∀ c ∈ C, ∀ c' ∈ C, c < c' → c + r ≤ c') : C.Finite :=
  by
  have h1 : InjOn (fun c => ⌊(c - a) / r⌋₊) C :=
    by
    intro c hc c' hc' h2
    by_contra hne
    wlog hlt : c < c' generalizing c c'
    · exact this hc' hc h2.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
    have h3 := h c hc c' hc' hlt
    have h4 : (c - a) / r + 1 ≤ (c' - a) / r := by
      rw [div_add_one hr.ne', div_le_div_iff_of_pos_right hr]; linarith
    have h5 := Nat.floor_mono h4
    rw [Nat.floor_add_one (div_nonneg (by linarith [(hC hc).1]) hr.le)] at h5
    simp only at h2; omega
  refine Finite.of_finite_image ((finite_Iic ⌊(b - a) / r⌋₊).subset ?_) h1
  rintro _ ⟨c, hc, rfl⟩
  exact Nat.floor_mono (by gcongr; exact (hC hc).2)

/-! ## 9. The scales -/

section Fine
variable {F : ℂ → ℂ} {x₀ : ℂ} {p : ℕ} {K : ZMod p → Set ℂ} {n : ℕ}

/--
The scales of the construction: `t₀` for the fixed collars, `η` for the errors, `t` for the thin
disks.
-/
structure Fine (R : Frame F x₀ K n) (hn : (n : ZMod p) = 0) (U : Set ℂ) (h : ZMod p → ℝ)
    (P : ZMod p → ℂ → ℂ) (t₀ η t : ℝ) : Prop where
  thin : ThinAt R U h P t₀
  pos : 0 < t
  le_η : 2 * t ≤ η
  η_le : 4 * η ≤ t₀
  /-- preimages of the disks in the annular covers are low or high -/
  sep : ∀ i j, ∀ z ∈ S (h i), P i z ∈ Vt K P (2 * t) j → z.im < η ∨ h i - η < z.im
  /-- the primary disks are close to the `K i` -/
  prim : ∀ j, ∀ z ∈ (R.prim hn j).val.2, F^[n] z ∈ Vt K P (2 * t) j → z ∈ Vt K P η j

namespace Strips
variable {R : Frame F x₀ K n} {U : Set ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} (T : Strips R U h P)
include T

lemma exists_fine [NeZero p] (hn : (n : ZMod p) = 0) {t₀ : ℝ} (H : ThinAt R U h P t₀) {η : ℝ}
    (hη : 0 < η) (hη' : 4 * η ≤ t₀) : ∃ t, Fine R hn U h P t₀ η t := by
  classical
  obtain ⟨t₁, ht₁, h1⟩ := T.sep hη
  have hg : Continuous F^[n] := R.dbl.cont.iterate n
  have h2 : ∀ j, ∃ ε > 0, ε ≤ t₀ ∧ ∀ z ∈ (R.prim hn j).val.2, F^[n] z ∈ Vt K P ε j → z ∈ Vt K P η j
      := by
    intro j
    have hO : IsOpen (Vt K P η j) := (T.cov j).collar.nhd η hη (by linarith [H.lt j])
    set Y := (R.prim hn j).val.2
    have hYo : IsOpen Y := ((R.nbds.cell j).isOpen.preimage hg).connectedComponentIn
    -- points of the disk over the closed disk of height `t₀ / 2` form a compact set
    set C := Vc K P (t₀ / 2) j
    have hC : IsCompact C := T.compact_Vc H (by linarith [H.pos]) (by linarith [H.pos]) j
    have hCW : C ⊆ R.W j := (Vc_sub_Vt (by linarith [H.pos]) j).trans ((H.sub j).trans
        inter_subset_left)
    have hcl : IsClosed (Y ∩ F^[n] ⁻¹' C) := by
      refine isClosed_of_closure_subset fun y hy => ?_
      have h3 : y ∈ F^[n] ⁻¹' C := (hC.isClosed.preimage hg).closure_subset (closure_mono
          inter_subset_right hy)
      refine ⟨?_, h3⟩
      have h4 : IsOpen (connectedComponentIn (F^[n] ⁻¹' R.W j) y) := ((R.nbds.cell
          j).isOpen.preimage hg).connectedComponentIn
      obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hy _ h4 (mem_connectedComponentIn (hCW h3))
      have h5 : Y = connectedComponentIn (F^[n] ⁻¹' R.W j) w := connectedComponentIn_eq hw'.1
      rw [h5, ← connectedComponentIn_eq hw]; exact mem_connectedComponentIn (hCW h3)
    have hcp : IsCompact ((Y ∩ F^[n] ⁻¹' C) \ Vt K P η j) :=
      (((R.dbl.proper_iter n).isCompact_preimage hC).of_isClosed_subset hcl
          inter_subset_right).diff hO
    have hYK : ∀ z ∈ Y, F^[n] z ∈ K j → z ∈ K j := fun z hz h3 => by
      have h4 : (R.comp (R.prim hn j)).val = K j := by rw [R.comp_prim]; rfl
      rw [← h4, R.comp_val]; exact ⟨hz, mem_iUnion.2 ⟨j, h3⟩⟩
    obtain ⟨ε, hε, h3⟩ := (T.cov j).collar.low (F^[n] '' ((Y ∩ F^[n] ⁻¹' C) \ Vt K P η j))ᶜ
        (hcp.image hg).isClosed.isOpen_compl (by
      rintro _ hy ⟨z, hz, rfl⟩
      exact hz.2 (.inl (hYK z hz.1.1 hy)))
    refine ⟨min ε (t₀ / 2), by have := H.pos; positivity, (min_le_right _ _).trans (by linarith
        [H.pos]), fun z hz h4 => ?_⟩
    rcases h4 with h4 | ⟨w, hw, h4⟩
    · exact .inl (hYK z hz h4)
    · by_contra hcon
      refine h3 w ⟨hw.1, ?_⟩ (hw.2.trans_le (min_le_left _ _)) ⟨z, ⟨⟨hz, ?_⟩, hcon⟩, h4.symm⟩
      · have := hw.2.trans_le (min_le_right _ _); linarith [H.lt j, H.pos]
      · rw [mem_preimage, ← h4]; exact .inr ⟨w, ⟨hw.1, (hw.2.trans_le (min_le_right _ _)).le⟩, rfl⟩
  choose ε hε _ h3 using h2
  obtain ⟨t₂, ht₂, h4⟩ := exists_min hε
  refine ⟨min (min t₁ t₂) η / 2, H, by positivity, ?_, hη', fun i j z hz h5 => h1 i j z hz
      (Vt_mono ?_ j h5), fun j z hz h5 => h3 j z hz (Vt_mono ?_ j h5)⟩
  · linarith [min_le_right (min t₁ t₂) η]
  · linarith [min_le_left (min t₁ t₂) η, min_le_left t₁ t₂]
  · linarith [min_le_left (min t₁ t₂) η, min_le_right t₁ t₂, h4 j]

omit T in
/-- the part of a disk of the frame over a compact subset of `B_i` is closed -/
lemma closed_part (Y : R.Disk) {C : Set ℂ} (hC : IsCompact C) (hCW : C ⊆ R.W Y.val.1) :
    IsClosed (Y.val.2 ∩ F^[n] ⁻¹' C) :=
  by
  have hg : Continuous F^[n] := R.dbl.cont.iterate n
  refine isClosed_of_closure_subset fun y hy => ?_
  have h3 : y ∈ F^[n] ⁻¹' C :=
    (hC.isClosed.preimage hg).closure_subset (closure_mono inter_subset_right hy)
  refine ⟨?_, h3⟩
  have h4 : IsOpen (connectedComponentIn (F^[n] ⁻¹' R.W Y.val.1) y) :=
    ((R.nbds.cell _).isOpen.preimage hg).connectedComponentIn
  obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 hy _ h4 (mem_connectedComponentIn (hCW h3))
  obtain ⟨u, hu, h1⟩ := Y.property
  have h5 : Y.val.2 = connectedComponentIn (F^[n] ⁻¹' R.W Y.val.1) w := by
    have h6 := hw'.1; rw [← h1] at h6 ⊢; exact connectedComponentIn_eq h6
  rw [h5, ← connectedComponentIn_eq hw]; exact mem_connectedComponentIn (hCW h3)

end Strips

/-! ## 10. The trimmed lifts -/

section Leaf
variable [NeZero p] {R : Frame F x₀ K n} {U : Set ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}
  {lw : ZMod p → ℝ} {Cerr : ℝ} {D : Canon U K lw Cerr}

/--
the leaf `ℓ` lifted to the universal covering of `U \ 𝒦`, from the ideal interval over its initial
end
-/
def Canon.Quads.zt (E : D.Quads h P) (ℓ : Fin D.m × ℝ) (y : ℝ) : ℂ :=
  E.Φ (ℓ.1, true) (ℓ.2 + y * I)

/--
`[a, b]` is the domain of the trimmed lift of `ℓ`. The lift of `ℓ` by `ι` runs over the heights
below the first exit from `U_N`. `a` is the last height at which it is in the
primary disk at its start *and* the leaf, lifted to the universal covering of `U \ 𝒦`, is still
near the ideal interval from which it starts; `b` is the first height after `a` at which it is
in a primary disk, or leaves `U_N`.

This differs from [Jas26a, 3.2], where `a` and `b` are the last and first visits before and after
a marked point. With the definition by the universal covering no leaf has to be discarded.
-/
structure Trim (R : Frame F x₀ K n) (hn : (n : ZMod p) = 0) (E : D.Quads h P) (t₀ η t : ℝ)
    (ℓ : Fin D.m × ℝ) (a b : ℝ) : Prop where
  a_pos : 0 < a
  lt : a < b
  b_lt : b < 1
  dom : ∀ y ∈ Ioo 0 b, F^[n] (lp D.qh (ℓ, y)) ∈ U
  start :
    lp D.qh (ℓ, a) ∈ (R.prim hn (D.hs ℓ.1)).val.2 ∧
      F^[n] (lp D.qh (ℓ, a)) ∈ Vc K P t (D.hs ℓ.1)
  start_low : (E.zt ℓ a).im < η
  avoid :
    ∀ y ∈ Ioo a b,
      ∀ j, lp D.qh (ℓ, y) ∈ (R.prim hn j).val.2 → F^[n] (lp D.qh (ℓ, y)) ∉ Vc K P t j
  stop :
    F^[n] (lp D.qh (ℓ, b)) ∉ U ∨
      ∃ j,
        lp D.qh (ℓ, b) ∈ (R.prim hn j).val.2 ∧
          F^[n] (lp D.qh (ℓ, b)) ∈ Vc K P t j ∧ (j = D.hs ℓ.1 → t₀ ≤ (E.zt ℓ b).im)

lemma leaf_mem {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Lv D.XH) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    ((ℓ.2 : ℂ) + y * I) ∈ Bx (D.XH ℓ.1) :=
  ⟨by
    have h1 : 0 < ℓ.2 ∧ ℓ.2 < D.XH ℓ.1 := hℓ
    simpa using h1, by simpa using hy⟩

variable (E : D.Quads h P) {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Lv D.XH)
include hℓ

omit E in
lemma leaf_U {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : lp D.qh (ℓ, y) ∈ U \ ⋃ i, K i :=
  D.rh.maps _ (leaf_mem hℓ hy)

omit E in
lemma leaf_diff {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y => lp D.qh (ℓ, y)) (deriv (D.qh ℓ.1) (ℓ.2 + y * I) * I) y :=
  leaf_deriv ((D.rh.hol _).differentiableAt ((isOpen_Bx _).mem_nhds (leaf_mem hℓ hy)))

lemma zt_mem {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : E.zt ℓ y ∈ S (h (D.hs ℓ.1)) :=
  (E.bij (ℓ.1, true)).mapsTo (Bx_sub_Qd _ (leaf_mem hℓ hy))

lemma P_zt {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) : P (D.hs ℓ.1) (E.zt ℓ y) = lp D.qh (ℓ, y) :=
  E.base _ _ (leaf_mem hℓ hy)

lemma zt_cont : ContinuousOn (E.zt ℓ) (Ioo 0 1) :=
  (E.hol (ℓ.1, true)).continuousOn.comp (by fun_prop) fun _ hy => Bx_sub_Qd _ (leaf_mem hℓ hy)

lemma zt_one : Tendsto (fun y => (E.zt ℓ y).im) (𝓝[<] 1) (𝓝 (h (D.hs ℓ.1))) :=
  (E.leaf_end (ℓ.1, true) ℓ.2
      ⟨by linarith [(hℓ : ℓ.2 ∈ Ioo _ _).1], by linarith [(hℓ : ℓ.2 ∈ Ioo _ _).2]⟩).1

lemma zt_zero : Tendsto (fun y => (E.zt ℓ y).im) (𝓝[>] 0) (𝓝 0) :=
  E.leaf_start (ℓ.1, true) ℓ.2
    ⟨by linarith [(hℓ : ℓ.2 ∈ Ioo _ _).1], by linarith [(hℓ : ℓ.2 ∈ Ioo _ _).2]⟩

omit hℓ in
/-- the primary disks, over the closed thin disks -/
def PR (R : Frame F x₀ K n) (hn : (n : ZMod p) = 0) (P : ZMod p → ℂ → ℂ) (t : ℝ)
    (j : ZMod p) : Set ℂ :=
  (R.prim hn j).val.2 ∩ F^[n] ⁻¹' Vc K P t j

omit hℓ in
/-- the low visits of the leaf `ℓ` to its initial primary disk, before it leaves `U_N` -/
def lowV (R : Frame F x₀ K n) (hn : (n : ZMod p) = 0) (E : D.Quads h P) (t₀ t : ℝ)
    (ℓ : Fin D.m × ℝ) : Set ℝ :=
  {y |
    y ∈ Ioo (0 : ℝ) 1 ∧
      (∀ s ∈ Ioc 0 y, lp D.qh (ℓ, s) ∈ F^[n] ⁻¹' U) ∧
        lp D.qh (ℓ, y) ∈ PR R hn P t (D.hs ℓ.1) ∧ (E.zt ℓ y).im < t₀}

omit hℓ in
/-- first height of the trimmed lift: the last low visit -/
def aT (R : Frame F x₀ K n) (hn : (n : ZMod p) = 0) (E : D.Quads h P) (t₀ t : ℝ)
    (ℓ : Fin D.m × ℝ) : ℝ :=
  sSup (lowV R hn E t₀ t ℓ)

omit hℓ in
/-- the later visits to primary disks, or exits -/
def evV (R : Frame F x₀ K n) (hn : (n : ZMod p) = 0) (E : D.Quads h P) (t₀ t : ℝ)
    (ℓ : Fin D.m × ℝ) : Set ℝ :=
  {y |
    y ∈ Ioo (aT R hn E t₀ t ℓ) 1 ∧
      (lp D.qh (ℓ, y) ∉ F^[n] ⁻¹' U ∨ lp D.qh (ℓ, y) ∈ ⋃ j, PR R hn P t j)}

omit hℓ in
/-- last height of the trimmed lift: the first event after `aT` -/
def bT (R : Frame F x₀ K n) (hn : (n : ZMod p) = 0) (E : D.Quads h P) (t₀ t : ℝ)
    (ℓ : Fin D.m × ℝ) : ℝ :=
  sInf (evV R hn E t₀ t ℓ)

theorem exists_trim (T : Strips R U h P) (hn : (n : ZMod p) = 0) {t₀ η t : ℝ} (H : Fine R hn U h P
    t₀ η t) :
    (lowV R hn E t₀ t ℓ).Nonempty ∧ BddAbove (lowV R hn E t₀ t ℓ) ∧ (evV R hn E t₀ t ℓ).Nonempty ∧
        BddBelow (evV R hn E t₀ t ℓ) ∧
      Trim R hn E t₀ η t ℓ (aT R hn E t₀ t ℓ) (bT R hn E t₀ t ℓ) := by
  classical
  have hg : Continuous F^[n] := R.dbl.cont.iterate n
  have ht := H.pos
  have h1 := H.le_η
  have h2 := H.η_le
  set i := D.hs ℓ.1 with hi
  set lam : ℝ → ℂ := fun y => lp D.qh (ℓ, y) with hlam
  have hlc : ∀ y ∈ Ioo (0 : ℝ) 1, ContinuousAt lam y := fun y hy => (leaf_diff hℓ hy).continuousAt
  have hzc : ∀ y ∈ Ioo (0 : ℝ) 1, ContinuousAt (E.zt ℓ) y := fun y hy => (zt_cont E
      hℓ).continuousAt (isOpen_Ioo.mem_nhds hy)
  let PR : ZMod p → Set ℂ := PR R hn P t
  have hVcW : ∀ j, Vc K P t j ⊆ R.W j ∩ U := fun j => (Strips.Vc_sub_Vt (by linarith)
      j).trans (H.thin.sub j)
  have hPRc : ∀ j, IsClosed (PR j) := fun j => Strips.closed_part (R.prim hn j) (T.compact_Vc
      H.thin ht (by linarith) j) ((hVcW j).trans inter_subset_left)
  have hUNo : IsOpen (F^[n] ⁻¹' U) := T.hU.preimage hg
  have hPRU : ∀ j, PR j ⊆ F^[n] ⁻¹' U := fun j z hz => (hVcW j hz.2).2
  have hPRη : ∀ j, PR j ⊆ Vt K P η j := fun j z hz => H.prim j z hz.1 (Strips.Vc_sub_Vt (by
      linarith) j hz.2)
  have hnear : ∀ j, ∃ O, IsOpen O ∧ K j ⊆ O ∧ O ⊆ PR j := fun j =>
    ⟨(R.prim hn j).val.2 ∩ F^[n] ⁻¹' Vt K P t j, (((R.nbds.cell j).isOpen.preimage
        hg).connectedComponentIn).inter
      (((T.cov j).collar.nhd t ht (by linarith [H.thin.lt j])).preimage hg), fun z hz =>
          ⟨R.prim_sub hn j hz, .inl (by
        have := R.cyc.maps_iter hz n; rwa [hn, add_zero] at this)⟩, fun z hz => ⟨hz.1,
            Strips.Vt_sub_Vc j hz.2⟩⟩
  have hclos : ∀ {y : ℝ} {A : Set ℝ} {C : Set ℂ}, y ∈ Ioo (0 : ℝ) 1 → y ∈ closure A → IsClosed C →
      (∀ s ∈ A, lam s ∈ C) → lam y ∈ C := fun hy hyA hC hA =>
    closure_minimal (image_subset_iff.2 hA) hC (mem_closure_image (hlc _ hy) hyA)
  -- the last low visit
  let A : Set ℝ := lowV R hn E t₀ t ℓ
  have hAne : A.Nonempty := by
    obtain ⟨O, hO, hKO, hOP⟩ := hnear i
    have e1 := D.h_start ℓ.1 ℓ.2 hℓ O hO hKO
    obtain ⟨r, hr, hr1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 e1
    have e2 : ∀ᶠ y in 𝓝[>] (0 : ℝ), (E.zt ℓ y).im < t₀ := (zt_zero E hℓ).eventually_lt_const
        H.thin.pos
    obtain ⟨y, ⟨hy, hy1⟩, hy2⟩ := ((show ∀ᶠ y in 𝓝[>] (0 : ℝ), y ∈ Ioo 0 (min r 1)
        from Ioo_mem_nhdsGT (lt_min hr one_pos)).and e2).exists
    rw [lt_min_iff] at hy1
    exact ⟨y, ⟨hy, hy1.2⟩, fun s hs => hPRU i (hOP (hr1 ⟨hs.1, hs.2.trans_lt hy1.1⟩)),
        hOP (hr1 ⟨hy, hy1.1⟩), hy2⟩
  obtain ⟨r, hr, hAr⟩ : ∃ r < 1, ∀ y ∈ A, y ≤ r := by
    have e1 : ∀ᶠ y in 𝓝[<] (1 : ℝ), t₀ < (E.zt ℓ y).im := (zt_one E hℓ).eventually_const_lt (by
        linarith [H.thin.lt i, H.thin.pos])
    obtain ⟨r, hr, hr1⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 e1
    exact ⟨r, hr, fun y hy => le_of_not_gt fun h3 => lt_asymm hy.2.2.2 (hr1 ⟨h3, hy.1.2⟩)⟩
  have hAb : BddAbove A := ⟨r, hAr⟩
  set a := sSup A
  have ha0 : 0 < a := by obtain ⟨y, hy⟩ := hAne; exact hy.1.1.trans_le (le_csSup hAb hy)
  have ha1 : a < 1 := (csSup_le hAne hAr).trans_lt hr
  have haI : a ∈ Ioo (0 : ℝ) 1 := ⟨ha0, ha1⟩
  have hacl : a ∈ closure A := csSup_mem_closure hAne hAb
  have haP : lam a ∈ PR i := hclos haI hacl (hPRc i) fun s hs => hs.2.2.1
  have haz : (E.zt ℓ a).im < η := by
    have e1 : (E.zt ℓ a).im ≤ t₀ := closure_minimal (s := (fun y => (E.zt ℓ y).im) '' A) (t :=
        Iic t₀) (by rintro _ ⟨y, hy, rfl⟩; exact hy.2.2.2.le) isClosed_Iic
      (mem_closure_image (continuous_im.continuousAt.comp (hzc a haI)) hacl)
    have e2 : P i (E.zt ℓ a) ∈ Vt K P η i := by rw [P_zt E hℓ haI]; exact hPRη i haP
    exact ((T.cov i).collar.mem_D (z := E.zt ℓ a) ⟨(zt_mem E hℓ haI).1, e1.trans_lt (H.thin.lt i)⟩
        (by linarith [H.thin.lt i])).1 e2
  have haU : ∀ s ∈ Ioc 0 a, lam s ∈ F^[n] ⁻¹' U := fun s hs => by
    rcases hs.2.lt_or_eq with h3 | rfl
    · obtain ⟨y, hy, h4⟩ := exists_lt_of_lt_csSup hAne h3; exact hy.2.1 s ⟨hs.1, h4.le⟩
    · exact hPRU i haP
  -- the first event after it
  let B : Set ℝ := evV R hn E t₀ t ℓ
  have hBne : B.Nonempty := by
    obtain ⟨O, hO, hKO, hOP⟩ := hnear (D.ht ℓ.1)
    have e1 := D.h_end ℓ.1 ℓ.2 hℓ O hO hKO
    obtain ⟨y, hy, hy1⟩ := ((show ∀ᶠ y in 𝓝[<] (1 : ℝ), y ∈ Ioo a 1 from Ioo_mem_nhdsLT ha1).and
        e1).exists
    exact ⟨y, hy, .inr (mem_iUnion.2 ⟨_, hOP hy1⟩)⟩
  have hBb : BddBelow B := ⟨a, fun y hy => hy.1.1.le⟩
  set b := sInf B
  have hb1 : b < 1 := by obtain ⟨y, hy⟩ := hBne; exact (csInf_le hBb hy).trans_lt hy.1.2
  have hUc : IsClosed (⋃ j, PR j) := isClosed_iUnion_of_finite hPRc
  have hab : a < b := by
    have hoth : IsClosed (⋃ j : {j // j ≠ i}, PR j) := isClosed_iUnion_of_finite fun j => hPRc _
    have hna : lam a ∉ ⋃ j : {j // j ≠ i}, PR j := fun h3 => by
      obtain ⟨⟨j, hj⟩, h3⟩ := mem_iUnion.1 h3
      exact disjoint_left.1 (R.nbds.disj j i hj) (hVcW j h3.2).1 (hVcW i haP.2).1
    have hz' : ContinuousAt (fun y => (E.zt ℓ y).im) a := continuous_im.continuousAt.comp (hzc a
        haI)
    have e1 : ∀ᶠ y in 𝓝 a, lam y ∈ F^[n] ⁻¹' U ∧ lam y ∉ (⋃ j : {j // j ≠ i}, PR j)
        ∧ (E.zt ℓ y).im < t₀ ∧ y < 1 :=
      ((hlc a haI).eventually_mem (hUNo.mem_nhds (hPRU i haP))).and (((hlc a haI).eventually_mem
          (hoth.isOpen_compl.mem_nhds hna)).and
        ((hz'.eventually_lt_const (show (E.zt ℓ a).im < t₀ by linarith)).and (eventually_lt_nhds
            ha1)))
    obtain ⟨ε, hε, e2⟩ := Metric.eventually_nhds_iff.1 e1
    have e3 : ∀ y, a < y → y < a + ε → y ∉ B := by
      intro y h3 h4 h5
      have hd : ∀ s, a ≤ s → s ≤ y → dist s a < ε := fun s h6 h7 => by
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
      obtain ⟨g1, g2, g3, g4⟩ := e2 (hd y h3.le le_rfl)
      rcases h5.2 with h6 | h6
      · exact h6 g1
      · obtain ⟨j, h6⟩ := mem_iUnion.1 h6
        by_cases hj : j = i
        · rw [hj] at h6
          have : y ∈ A := ⟨⟨by linarith, g4⟩, fun s hs => by
            rcases le_or_gt s a with h7 | h7
            · exact haU s ⟨hs.1, h7⟩
            · exact (e2 (hd s h7.le hs.2)).1, h6, g3⟩
          linarith [le_csSup hAb this]
        · exact g2 (mem_iUnion.2 ⟨⟨j, hj⟩, h6⟩)
    have : a + ε ≤ b := le_csInf hBne fun y hy => le_of_not_gt fun h3 => e3 y hy.1.1 h3 hy
    linarith
  have hbI : b ∈ Ioo (0 : ℝ) 1 := ⟨ha0.trans hab, hb1⟩
  have hbB : lam b ∈ (F^[n] ⁻¹' U)ᶜ ∪ ⋃ j, PR j :=
    hclos hbI (csInf_mem_closure hBne hBb) (hUNo.isClosed_compl.union hUc) fun s hs => hs.2
  have hnB : ∀ y ∈ Ioo a b, y ∉ B := fun y hy h3 => absurd (csInf_le hBb h3) (not_le.2 hy.2)
  have hdom : ∀ y ∈ Ioo 0 b, lam y ∈ F^[n] ⁻¹' U := fun y hy => by
    rcases le_or_gt y a with h3 | h3
    · exact haU y ⟨hy.1, h3⟩
    · by_contra h4; exact hnB y ⟨h3, hy.2⟩ ⟨⟨h3, hy.2.trans hb1⟩, .inl h4⟩
  refine ⟨hAne, hAb, hBne, hBb, ha0, hab, hb1, hdom, haP, haz, fun y hy j h3 h4 => hnB y hy
      ⟨⟨hy.1, hy.2.trans hb1⟩, .inr (mem_iUnion.2 ⟨j, h3, h4⟩)⟩, ?_⟩
  by_cases h3 : lam b ∈ F^[n] ⁻¹' U
  · obtain ⟨j, h4⟩ := mem_iUnion.1 (hbB.resolve_left (not_not.2 h3))
    refine .inr ⟨j, h4.1, h4.2, fun hj => le_of_not_gt fun h5 => ?_⟩
    rw [hj] at h4
    have : b ∈ A := ⟨hbI, fun s hs => by
      rcases hs.2.lt_or_eq with h6 | rfl
      · exact hdom s ⟨hs.1, h6⟩
      · exact h3, h4, h5⟩
    linarith [le_csSup hAb this]
  · exact .inl h3

end Leaf

/-! ## 11. The segments, as actual subpaths -/

section Data
variable [NeZero p] {R : Frame F x₀ K n} {U : Set ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}
  {lw : ZMod p → ℝ} {Cerr : ℝ} {D : Canon U K lw Cerr}

/--
`Y` contains the point `z`, which lies over the closed thin disk: `z` is in the closed thin disk
inside `Y`.
-/
def InDisk (R : Frame F x₀ K n) (P : ZMod p → ℂ → ℂ) (t : ℝ) (Y : R.Disk) (z : ℂ) : Prop :=
  z ∈ Y.val.2 ∧ F^[n] z ∈ Vc K P t Y.val.1

/--
`φ` lifts the curve `γ` over `J` to the annular cover at the disk `Y`, with the covering `Q`.
-/
structure LiftOn (h : ZMod p → ℝ) {R : Frame F x₀ K n} (Q : R.Disk → ℂ → ℂ) (Y : R.Disk)
    (γ : ℝ → ℂ) (J : Set ℝ) (φ : ℝ → ℂ) : Prop where
  cont : ContinuousOn φ J
  mem : ∀ y ∈ J, φ y ∈ S (h Y.val.1)
  eq : ∀ y ∈ J, Q Y (φ y) = γ y

/--
The annular covers of `U_N \ g⁻¹(𝒦)` at the disks `Y` ([Jas26a, 3.1, end]), for `Strips.exists_Q`.
-/
structure Covers (R : Frame F x₀ K n) (h : ZMod p → ℝ) (P : ZMod p → ℂ → ℂ) (t₀ : ℝ) where
  /-- the covering at `Y`, from the strip `S (h i)`, `i = Y.1.1` -/
  Q : R.Disk → ℂ → ℂ
  /-- its period -/
  k : R.Disk → ℕ
  cont : ∀ Y, ContinuousOn (Q Y) (S (h Y.val.1))
  g_Q : ∀ Y, ∀ z ∈ S (h Y.val.1), F^[n] (Q Y z) = P Y.val.1 z
  low : ∀ Y t, 0 < t → t ≤ t₀ → Q Y '' S t = (Y.val.2 ∩ F^[n] ⁻¹' Vt K P t Y.val.1) \ Tn F K n
  k_pos : ∀ Y, 0 < k Y
  k_le : ∀ Y, k Y ≤ R.tow.deg n (R.comp Y)
  period : ∀ Y (m : ℤ), ∀ z ∈ S (h Y.val.1), Q Y (z + k Y * m) = Q Y z
  /-- the period is minimal -/
  k_min : ∀ Y, ∀ z ∈ S t₀, ∀ w ∈ S t₀, Q Y z = Q Y w → ∃ m : ℤ, w = z + k Y * m

/-- **The geometric data of the trimmed lifts and their segments** ([Jas26a, 3.2, 3.3]), for the
thin disks `{z ∈ Y | g z ∈ Vc K P t i}`, `Y : R.Disk`, which are bounded by analytic curves.
The lift of the leaf `ℓ` by `ι` is the curve `y ↦ lp D.qh (ℓ, y)` itself, as `ι` is the inclusion.

The trimmed lift runs over `[a ℓ, b ℓ]`. Its non-trivial segments are the `N ℓ` intervals `(c ℓ i,
d ℓ i)`. Between two of them, over `[d ℓ i, c ℓ (i + 1)]`, the path passes through ONE disk
`src ℓ (i + 1)`, possibly with trivial segments, which leave the disk and return to it (`pass`,
`triv`). So there are finitely many passages without any transversality.
Classes: `lift ℓ i` lifts the segment to the annular cover at `src ℓ i`; its class is the
component of the preimage of the thin disks in which the lift ends, up to the deck group. -/
structure SegData (R : Frame F x₀ K n) (hn : (n : ZMod p) = 0) (E : D.Quads h P) (t₀ η t : ℝ)
    extends Covers R h P t₀ where
  /-- the leaves that are kept -/
  L : Set (Fin D.m × ℝ)
  meas_L : MeasurableSet L
  L_sub : L ⊆ Lv D.XH
  mass : (lm D.XH).real Lᶜ ≤ 1
  /-- first height of the trimmed lift -/
  a : Fin D.m × ℝ → ℝ
  /-- last height of the trimmed lift -/
  b : Fin D.m × ℝ → ℝ
  meas_a : Measurable a
  meas_b : Measurable b
  trim : ∀ ℓ ∈ L, Trim R hn E t₀ η t ℓ (a ℓ) (b ℓ)
  /-- a lift that does not escape ends near the end of `ℓ`, in the universal covering of `U \ 𝒦`
  too: the trimmed lift with all disks filled that are not primary represents the arc of `ℓ` -/
  true_end : ∀ ℓ ∈ L, F^[n] (lp D.qh (ℓ, b ℓ)) ∈ U → InDisk R P t (R.prim hn (D.ht ℓ.1))
      (lp D.qh (ℓ, b ℓ)) ∧ (E.M' (ℓ.1, true) (E.zt ℓ (b ℓ))).im < η
  /-- the lifts avoid the critical fibres of `g`; this discards finitely many leaves -/
  off : ∀ ℓ ∈ L, ∀ y ∈ Icc (a ℓ) (b ℓ), F^[n] (lp D.qh (ℓ, y)) ∉ CV F x₀ n
  /-- number of non-trivial segments -/
  N : Fin D.m × ℝ → ℕ
  N_pos : ∀ ℓ ∈ L, 0 < N ℓ
  /-- start of the `i`-th non-trivial segment -/
  c : Fin D.m × ℝ → ℕ → ℝ
  /-- end of the `i`-th non-trivial segment -/
  d : Fin D.m × ℝ → ℕ → ℝ
  c_zero : ∀ ℓ ∈ L, c ℓ 0 = a ℓ
  le_c : ∀ ℓ ∈ L, ∀ i < N ℓ, a ℓ ≤ c ℓ i
  c_lt_d : ∀ ℓ ∈ L, ∀ i < N ℓ, c ℓ i < d ℓ i
  d_le : ∀ ℓ ∈ L, ∀ i < N ℓ, d ℓ i ≤ b ℓ
  d_le_c : ∀ ℓ ∈ L, ∀ i, i + 1 < N ℓ → d ℓ i ≤ c ℓ (i + 1)
  /-- the disk where the `i`-th segment starts -/
  src : Fin D.m × ℝ → ℕ → R.Disk
  /-- the disk where it ends, `none` if the lift escapes -/
  tgt : Fin D.m × ℝ → ℕ → Option R.Disk
  src_mem : ∀ ℓ ∈ L, ∀ i < N ℓ, InDisk R P t (src ℓ i) (lp D.qh (ℓ, c ℓ i))
  tgt_mem : ∀ ℓ ∈ L, ∀ i < N ℓ, ∀ Y, tgt ℓ i = some Y → InDisk R P t Y (lp D.qh (ℓ, d ℓ i))
  tgt_none : ∀ ℓ ∈ L, ∀ i < N ℓ, tgt ℓ i = none → i + 1 = N ℓ ∧ d ℓ i = b ℓ ∧ F^[n] (lp D.qh (ℓ,
      b ℓ)) ∉ U
  /-- a lift that escapes does so by its last non-trivial segment -/
  tgt_esc : ∀ ℓ ∈ L, ∀ i, i + 1 = N ℓ → F^[n] (lp D.qh (ℓ, b ℓ)) ∉ U → tgt ℓ i = none
  tgt_src : ∀ ℓ ∈ L, ∀ i, i + 1 < N ℓ → tgt ℓ i = some (src ℓ (i + 1))
  /-- segments run outside the closed thin disks -/
  free : ∀ ℓ ∈ L, ∀ i < N ℓ, ∀ y ∈ Ioo (c ℓ i) (d ℓ i), ∀ Y, ¬ InDisk R P t Y (lp D.qh (ℓ, y))
  /-- between two segments the path meets one disk only -/
  pass : ∀ ℓ ∈ L, ∀ i, i + 1 < N ℓ → ∀ y ∈ Icc (d ℓ i) (c ℓ (i + 1)), ∀ Y, InDisk R P t Y (lp D.qh
      (ℓ, y)) → Y = src ℓ (i + 1)
  /-- the same after the last segment -/
  pass_last : ∀ ℓ ∈ L, ∀ i, i + 1 = N ℓ → ∀ y ∈ Icc (d ℓ i) (b ℓ), ∀ Y, InDisk R P t Y (lp D.qh
      (ℓ, y)) → tgt ℓ i = some Y
  /-- an excursion between two segments, or after the last, is trivial: it lifts to a path from
  the low part of the annular cover to the low part -/
  triv : ∀ ℓ ∈ L, ∀ i < N ℓ, ∀ u v Y, d ℓ i ≤ u → u < v → v ≤ (if i + 1 < N ℓ then c ℓ (i + 1)
      else b ℓ) → InDisk R P t Y (lp D.qh (ℓ, u)) → InDisk R P t Y (lp D.qh (ℓ, v)) →
    (∀ y ∈ Ioo u v, ∀ Y', ¬ InDisk R P t Y' (lp D.qh (ℓ, y))) → ∃ ψ, LiftOn h Q Y (fun y => lp
        D.qh (ℓ, y)) (Icc u v) ψ ∧ (ψ u).im = t ∧ (ψ v).im = t
  /-- an open interval of heights around the segment -/
  J : Fin D.m × ℝ → ℕ → Set ℝ
  J_open : ∀ ℓ i, IsOpen (J ℓ i)
  J_sub : ∀ ℓ ∈ L, ∀ i < N ℓ, Ico (c ℓ i) (d ℓ i) ⊆ J ℓ i ∧ J ℓ i ⊆ Ioo 0 1
  J_end : ∀ ℓ ∈ L, ∀ i < N ℓ, (tgt ℓ i).isSome → d ℓ i ∈ J ℓ i
  /-- the lift of the segment to the annular cover at `src ℓ i` -/
  lift : Fin D.m × ℝ → ℕ → ℝ → ℂ
  lift_on : ∀ ℓ ∈ L, ∀ i < N ℓ, LiftOn h Q (src ℓ i) (fun y => lp D.qh (ℓ, y)) (J ℓ i) (lift ℓ i)
  /-- it starts on the lower circle -/
  lift_start : ∀ ℓ ∈ L, ∀ i < N ℓ, (lift ℓ i (c ℓ i)).im = t
  /-- the segment is not trivial: its lift does not end near the lower circle -/
  lift_end : ∀ ℓ ∈ L, ∀ i < N ℓ, (tgt ℓ i).isSome → h (src ℓ i).val.1 - η < (lift ℓ i (d ℓ i)).im

namespace SegData
variable {hn : (n : ZMod p) = 0} {E : D.Quads h P} {t₀ η t : ℝ} (Z : SegData R hn E t₀ η t)

/-- the preimage of the thin disks (of height `2 t`) in the strip -/
def Pre (h : ZMod p → ℝ) (K : ZMod p → Set ℂ) (P : ZMod p → ℂ → ℂ) (t : ℝ) (i : ZMod p) :
    Set ℂ :=
  {z ∈ S (h i) | ∃ j, P i z ∈ Vt K P (2 * t) j}

/--
**The oriented class of the `i`-th segment**: its initial disk `Y`, and the orbit, under the
translations by multiples of the period, of the component of the preimage of the thin disks
in which the lift ends (an ideal interval of the universal covering, see [Jas26a, proof of Lemma
3.2]); `none` for an escaping segment.
-/
def cls (ℓ : Fin D.m × ℝ) (i : ℕ) : R.Disk × Option (Set ℂ) :=
  (Z.src ℓ i,
    (Z.tgt ℓ i).map fun _ =>
      {z |
        ∃ m : ℤ,
          z + Z.k (Z.src ℓ i) * m ∈
            connectedComponentIn (Pre h K P t (Z.src ℓ i).val.1) (Z.lift ℓ i (Z.d ℓ i))})

end SegData
end Data
end Fine

end MLC.Surf
