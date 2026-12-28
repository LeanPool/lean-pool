/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.PtE
public import LeanPool.MandelbrotLocalConnectivity.BuA
public import LeanPool.MandelbrotLocalConnectivity.StrB

/-! # Uniform constants (package B11), I: the topology of a piece, the map between two pieces

* `Pie.relcl`, `Wt`, `Wt_open`, `Wt_closure`, `Wt_conn`: the piece without the ends `|w| ≤ t` of
  the collars;
* `trunc`: a homeomorphism of the plane that maps curves to curves maps the truncated pieces to
  each other;
* `gl`: the map between the pieces, holomorphic in the ends. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real

noncomputable section
namespace MLC.Rd
open MLC.PBw MLC.Gehr

/-- the ring of a collar -/
def Cr (r : ℝ) : Set ℂ := {w | 1 / r < ‖w‖ ∧ ‖w‖ < r}
/-- the end `|w| ≤ t` of the ring -/
def En (r t : ℝ) : Set ℂ := {w | 1 / r < ‖w‖ ∧ ‖w‖ ≤ t}

lemma en_cr {r t : ℝ} (h : t < r) : En r t ⊆ Cr r := fun _ hw => ⟨hw.1, hw.2.trans_lt h⟩

lemma cr_open (r : ℝ) : IsOpen (Cr r) :=
  (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)

lemma shell_cpt (s t : ℝ) : IsCompact {w : ℂ | s ≤ ‖w‖ ∧ ‖w‖ ≤ t} :=
  by
  refine
    (isCompact_closedBall (0 : ℂ) t).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      fun w hw => ?_
  rw [mem_closedBall_zero_iff]; exact hw.2

variable {k : ℕ} {r R : ℝ} {O O' : Set ℂ} {φ ψ : Fin (k + 1) → ℂ → ℂ}

/-- the piece without the ends -/
def Wt (r : ℝ) (O : Set ℂ) (φ : Fin (k + 1) → ℂ → ℂ) (t : ℝ) : Set ℂ := O \ ⋃ i, φ i '' En r t

section
variable (h : Pie r R O φ)
include h

lemma _root_.MLC.PBw.Pie.eq {i j : Fin (k + 1)} {w w' : ℂ} (hw : w ∈ Cr r) (hw' : w' ∈ Cr r)
    (e : φ i w = φ j w') : i = j ∧ w = w' :=
  by
  by_cases hij : i = j
  · subst hij; exact ⟨rfl, h.inj i hw hw' e⟩
  · exact
      absurd (mem_image_of_mem _ hw')
        (e ▸ disjoint_left.1 (h.disj i j hij) (mem_image_of_mem _ hw))

lemma _root_.MLC.PBw.Pie.mem {i : Fin (k + 1)} {w : ℂ} (hw : w ∈ Cr r) : φ i w ∈ O :=
  h.sub i (mem_image_of_mem _ hw)

lemma _root_.MLC.PBw.Pie.img_open (i : Fin (k + 1)) {V : Set ℂ} (hV : IsOpen V)
    (hs : V ⊆ Cr r) : IsOpen (φ i '' V) :=
  Pt.inj_open ((h.holo i).mono hs) ((h.inj i).mono hs) hV

/-- the ends are relatively closed -/
lemma _root_.MLC.PBw.Pie.relcl (i : Fin (k + 1)) {t : ℝ} (ht : t < r) {x : ℂ} (hx : x ∈ O)
    (hc : x ∈ closure (φ i '' En r t)) : x ∈ φ i '' En r t :=
  by
  obtain ⟨η, hη, hK⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (h.opn.1.mem_nhds hx)
  obtain ⟨s, hs, h1⟩ := h.ends _ hK (isCompact_closedBall x η)
  have h2 : φ i '' En r t ∩ ball x η ⊆ φ i '' {w | s ≤ ‖w‖ ∧ ‖w‖ ≤ t} :=
    by
    rintro _ ⟨⟨w, hw, rfl⟩, hb⟩
    exact ⟨w, ⟨not_lt.1 fun h3 => h1 i w hw.1 h3 (ball_subset_closedBall hb), hw.2⟩, rfl⟩
  have h3 : IsClosed (φ i '' {w | s ≤ ‖w‖ ∧ ‖w‖ ≤ t}) :=
    ((shell_cpt s t).image_of_continuousOn
        ((h.holo i).continuousOn.mono fun w hw =>
          ⟨lt_of_lt_of_le hs hw.1, hw.2.trans_lt ht⟩)).isClosed
  have h4 : x ∈ closure (φ i '' En r t ∩ ball x η) :=
    by
    rw [mem_closure_iff_nhds] at hc ⊢
    intro U hU
    obtain ⟨y, y1, y2⟩ := hc (U ∩ ball x η) (inter_mem hU (ball_mem_nhds x hη))
    exact ⟨y, y1.1, y2, y1.2⟩
  obtain ⟨w, hw, e⟩ := closure_minimal h2 h3 h4
  exact ⟨w, ⟨lt_of_lt_of_le hs hw.1, hw.2⟩, e⟩

lemma Wt_open {t : ℝ} (ht : t < r) : IsOpen (Wt r O φ t) :=
  by
  have : Wt r O φ t = O ∩ (⋃ i, closure (φ i '' En r t))ᶜ :=
    by
    ext x
    simp only [Wt, Set.mem_sdiff, mem_iUnion, not_exists, mem_inter_iff, mem_compl_iff]
    exact
      ⟨fun ⟨h1, h2⟩ => ⟨h1, fun i h3 => h2 i (h.relcl i ht h1 h3)⟩, fun ⟨h1, h2⟩ =>
        ⟨h1, fun i h3 => h2 i (subset_closure h3)⟩⟩
  rw [this]
  exact h.opn.1.inter (isClosed_iUnion_of_finite fun i => isClosed_closure).isOpen_compl

/-- points of the collars in the truncated piece -/
lemma mem_Wt {t : ℝ} (ht : t < r) {i : Fin (k + 1)} {w : ℂ} (hw : w ∈ Cr r) :
    φ i w ∈ Wt r O φ t ↔ t < ‖w‖ := by
  constructor
  · intro h1
    by_contra h2
    exact h1.2 (mem_iUnion.2 ⟨i, w, ⟨hw.1, not_lt.1 h2⟩, rfl⟩)
  · intro h1
    refine ⟨h.mem hw, fun h2 => ?_⟩
    obtain ⟨j, w', hw', e⟩ := mem_iUnion.1 h2
    obtain ⟨-, rfl⟩ := h.eq (en_cr ht hw') hw e
    exact absurd hw'.2 (not_le.2 h1)

omit h in
lemma core_sub {t : ℝ} (ht : t < 1) :
    (O \ ⋃ i, φ i '' {w | 1 / r < ‖w‖ ∧ ‖w‖ < 1}) ⊆ Wt r O φ t := fun _ hx =>
  ⟨hx.1, fun h2 => by
    obtain ⟨j, w, hw, e⟩ := mem_iUnion.1 h2
    exact hx.2 (mem_iUnion.2 ⟨j, w, ⟨hw.1, hw.2.trans_lt ht⟩, e⟩)⟩

lemma Wt_closure (hr : 1 < r) {t : ℝ} (ht0 : 1 / r < t) (ht : t ≤ 1) :
    closure (Wt r O φ t) ⊆ Wt r O φ t ∪ ⋃ i, φ i '' sphere 0 t :=
  by
  have hcl :
    IsClosed
      ((O \ ⋃ i, φ i '' {w | 1 / r < ‖w‖ ∧ ‖w‖ < 1}) ∪
        ⋃ i, φ i '' {w | t ≤ ‖w‖ ∧ ‖w‖ ≤ 1}) :=
    h.cpt.isClosed.union
      (isClosed_iUnion_of_finite fun i =>
        ((shell_cpt t 1).image_of_continuousOn
            ((h.holo i).continuousOn.mono fun w hw =>
              ⟨ht0.trans_le hw.1, hw.2.trans_lt hr⟩)).isClosed)
  have hsub :
    Wt r O φ t ⊆
      (O \ ⋃ i, φ i '' {w | 1 / r < ‖w‖ ∧ ‖w‖ < 1}) ∪ ⋃ i, φ i '' {w | t ≤ ‖w‖ ∧ ‖w‖ ≤ 1} :=
    fun x hx => by
    by_cases h1 : x ∈ ⋃ i, φ i '' {w | 1 / r < ‖w‖ ∧ ‖w‖ < 1}
    · obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 h1
      exact
        Or.inr
          (mem_iUnion.2
            ⟨i, w, ⟨((mem_Wt h (by linarith) ⟨hw.1, hw.2.trans hr⟩).1 hx).le, hw.2.le⟩,
              rfl⟩)
    · exact Or.inl ⟨hx.1, h1⟩
  intro x hx
  by_cases h0 : x ∈ ⋃ i, φ i '' En r t
  · obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 h0
    refine Or.inr (mem_iUnion.2 ⟨i, w, ?_, rfl⟩)
    rw [mem_sphere_zero_iff_norm]
    refine le_antisymm hw.2 ?_
    rcases closure_minimal hsub hcl hx with h1 | h1
    · by_contra h2
      exact h1.2 (mem_iUnion.2 ⟨i, w, ⟨hw.1, (not_le.1 h2).trans_le ht⟩, rfl⟩)
    · obtain ⟨j, w', hw', e⟩ := mem_iUnion.1 h1
      obtain ⟨-, rfl⟩ :=
        h.eq ⟨ht0.trans_le hw'.1, hw'.2.trans_lt hr⟩ (en_cr (by linarith) hw) e
      exact hw'.1
  · refine Or.inl ⟨?_, h0⟩
    rcases closure_minimal hsub hcl hx with h1 | h1
    · exact h1.1
    · obtain ⟨j, w', hw', rfl⟩ := mem_iUnion.1 h1
      exact h.mem ⟨ht0.trans_le hw'.1, hw'.2.trans_lt hr⟩

lemma Wt_conn (hr : 1 < r) {t : ℝ} (ht0 : 1 / r < t) (ht : t < 1) :
    IsPreconnected (Wt r O φ t) := by
  classical
  have r0 : 0 < r := by linarith
  have t0 : 0 < t := (one_div_pos.2 r0).trans ht0
  refine
    isPreconnected_of_forall_constant fun f hf =>
      ?_
        -- `f` is constant on each collar
  have hs : ∀ i, φ i '' {w | t < ‖w‖ ∧ ‖w‖ < 1} ⊆ Wt r O φ t := by
    rintro i _ ⟨w, hw, rfl⟩; exact (mem_Wt h (by linarith) ⟨ht0.trans hw.1, hw.2.trans hr⟩).2 hw.1
  have hc : ∀ i, ∃ b, ∀ w, t < ‖w‖ → ‖w‖ < 1 → f (φ i w) = b := fun i =>
    by
    have h1 : IsPreconnected (φ i '' {w | t < ‖w‖ ∧ ‖w‖ < 1}) :=
      (ring_connected t0 ht).isPreconnected.image _
        ((h.holo i).continuousOn.mono fun w hw => ⟨ht0.trans hw.1, hw.2.trans hr⟩)
    obtain ⟨w₀, hw₀⟩ := (ring_connected t0 ht).nonempty
    exact
      ⟨f (φ i w₀), fun w h2 h3 =>
        (h1.image _ (hf.mono (hs i))).subsingleton
          (Set.mem_image_of_mem _ (mem_image_of_mem _ ⟨h2, h3⟩))
          (Set.mem_image_of_mem _ (mem_image_of_mem _ hw₀))⟩
  choose b hb using hc
  let T : Fin (k + 1) → Set ℂ := fun i => φ i '' {w | 1 / r < ‖w‖ ∧ ‖w‖ < 1}
  have hTo : ∀ i, IsOpen (T i) := fun i =>
    h.img_open i
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const))
      fun w hw => ⟨hw.1, hw.2.trans hr⟩
  let g : ℂ → Bool := fun x => if hx : ∃ i, x ∈ T i then b hx.choose else f x
  have g1 : ∀ i, ∀ x ∈ T i, g x = b i := fun i x hx =>
    by
    have hx' : ∃ i, x ∈ T i := ⟨i, hx⟩
    have h1 : hx'.choose = i :=
      by
      obtain ⟨w, hw, e⟩ := hx'.choose_spec
      obtain ⟨w', hw', e'⟩ := hx
      exact (h.eq ⟨hw.1, hw.2.trans hr⟩ ⟨hw'.1, hw'.2.trans hr⟩ (e.trans e'.symm)).1
    simp only [g, hx', dite_true, h1]
  have g2 : ∀ x ∈ Wt r O φ t, g x = f x := fun x hx =>
    by
    by_cases h1 : ∃ i, x ∈ T i
    · obtain ⟨i, hi⟩ := h1
      rw [g1 i x hi]
      obtain ⟨w, hw, rfl⟩ := hi
      exact (hb i w ((mem_Wt h (by linarith) ⟨hw.1, hw.2.trans hr⟩).1 hx) hw.2).symm
    · simp only [g, h1, dite_false]
  have gc : ContinuousOn g O := fun x hx =>
    by
    refine ContinuousAt.continuousWithinAt ?_
    by_cases h1 : ∃ i, x ∈ T i
    · obtain ⟨i, hi⟩ := h1
      exact
        (continuousAt_const (y := b i)).congr
          (by filter_upwards [(hTo i).mem_nhds hi] with y hy using (g1 i y hy).symm)
    · have hW : x ∈ Wt r O φ t := core_sub ht ⟨hx, fun h2 => h1 (mem_iUnion.1 h2)⟩
      have hn := (Wt_open h (by linarith : t < r)).mem_nhds hW
      exact
        (hf.continuousAt hn).congr (by filter_upwards [hn] with y hy using (g2 y hy).symm)
  intro x hx y hy
  rw [← g2 x hx, ← g2 y hy]
  exact
    (h.opn.2.1.isPreconnected.image _ gc).subsingleton (Set.mem_image_of_mem _ hx.1)
      (Set.mem_image_of_mem _ hy.1)

end

/-! ## 2. The map between two pieces -/

/-- a homeomorphism of the plane that maps the collars to the collars near the curve `|w| = 1` -/
structure Hm (ρ : ℝ) (φ ψ : Fin (k + 1) → ℂ → ℂ) (D : ℂ ≃ₜ ℂ) : Prop where
  eq : ∀ i w, 1 / ρ ≤ ‖w‖ → ‖w‖ ≤ ρ → D (φ i w) = ψ i w
  up : ∀ a b, dist (D a) (D b) ≤ 2 * dist a b
  lo : ∀ a b, dist a b ≤ 2 * dist (D a) (D b)

lemma Hm.symm {ρ : ℝ} {D : ℂ ≃ₜ ℂ} (h : Hm ρ φ ψ D) : Hm ρ ψ φ D.symm where
  eq i w h1 h2 := by rw [← h.eq i w h1 h2, D.symm_apply_apply]
  up a b := by simpa using h.lo (D.symm a) (D.symm b)
  lo a b := by simpa using h.up (D.symm a) (D.symm b)

open Classical in
/-- `ψ i ∘ (φ i)⁻¹` in the ends, `D` elsewhere -/
def gl (r : ℝ) (φ ψ : Fin (k + 1) → ℂ → ℂ) (D : ℂ ≃ₜ ℂ) (z : ℂ) : ℂ :=
  if hx : ∃ q : Fin (k + 1) × ℂ, (1 / r < ‖q.2‖ ∧ ‖q.2‖ < 1) ∧ φ q.1 q.2 = z then
    ψ hx.choose.1 hx.choose.2
  else D z

section
variable {ρ : ℝ} {D : ℂ ≃ₜ ℂ} (h : Pie r R O φ) (h' : Pie r R O' ψ) (hρ : 1 < ρ)
  (hρr : ρ < r) (hD : Hm ρ φ ψ D)
include h hρ hρr

omit h in
lemma rad_facts : 0 < r ∧ 0 < 1 / r ∧ 1 / r < 1 / ρ ∧ 1 / ρ < 1 ∧ 1 < r := by
  have h1 : 0 < ρ := by linarith
  have h2 : 0 < r := by linarith
  exact ⟨h2, one_div_pos.2 h2, one_div_lt_one_div_of_lt h1 hρr, (div_lt_one h1).2 hρ, by linarith⟩

lemma gl_end {i : Fin (k + 1)} {w : ℂ} (h1 : 1 / r < ‖w‖) (h2 : ‖w‖ < 1) :
    gl r φ ψ D (φ i w) = ψ i w :=
  by
  have hr := (rad_facts hρ hρr).2.2.2.2
  have hx : ∃ q : Fin (k + 1) × ℂ, (1 / r < ‖q.2‖ ∧ ‖q.2‖ < 1) ∧ φ q.1 q.2 = φ i w :=
    ⟨(i, w), ⟨h1, h2⟩, rfl⟩
  obtain ⟨e1, e2⟩ := hx.choose_spec
  obtain ⟨e3, e4⟩ := h.eq ⟨e1.1, e1.2.trans hr⟩ ⟨h1, h2.trans hr⟩ e2
  rw [gl, dite_eq_left hx, e3, e4]

omit h hρ hρr in
lemma gl_core {z : ℂ} (hz : ∀ i w, 1 / r < ‖w‖ → ‖w‖ < 1 → φ i w ≠ z) : gl r φ ψ D z = D z :=
  dite_eq_right fun ⟨q, h1, h2⟩ => hz q.1 q.2 h1.1 h1.2 h2

include hD in
/-- on the collars for `|w| ≤ ρ` -/
lemma gl_col {i : Fin (k + 1)} {w : ℂ} (h1 : 1 / r < ‖w‖) (h2 : ‖w‖ ≤ ρ) :
    gl r φ ψ D (φ i w) = ψ i w :=
  by
  have f := rad_facts hρ hρr
  by_cases h3 : ‖w‖ < 1
  · exact gl_end h hρ hρr h1 h3
  · rw [gl_core fun j w' h4 h5 e => ?_, hD.eq i w (by linarith [not_lt.1 h3]) h2]
    obtain ⟨-, rfl⟩ := h.eq ⟨h4, h5.trans f.2.2.2.2⟩ ⟨h1, h2.trans_lt hρr⟩ e
    exact h3 h5

include hD in
/-- on the truncated piece it is the homeomorphism -/
lemma gl_Wt {z : ℂ} (hz : z ∈ Wt r O φ (1 / ρ)) : gl r φ ψ D z = D z :=
  by
  have f := rad_facts hρ hρr
  by_cases h1 : ∃ i w, (1 / r < ‖w‖ ∧ ‖w‖ < 1) ∧ φ i w = z
  · obtain ⟨i, w, h2, rfl⟩ := h1
    rw [gl_end h hρ hρr h2.1 h2.2,
      hD.eq i w ((mem_Wt h (by linarith) ⟨h2.1, h2.2.trans f.2.2.2.2⟩).1 hz).le
        (by linarith)]
  · exact gl_core fun i w h2 h3 h4 => h1 ⟨i, w, ⟨h2, h3⟩, h4⟩

include h' hD in
/-- **the truncated pieces are mapped to each other** -/
lemma trunc : D '' Wt r O φ (1 / ρ) ⊆ Wt r O' ψ (1 / ρ) :=
  by
  have f := rad_facts hρ hρr
  have n1 : ‖(1 : ℂ)‖ = 1 := norm_one
  have m1 : (1 : ℂ) ∈ Cr r := ⟨by rw [n1]; linarith, by rw [n1]; linarith⟩
  refine
    ((Wt_conn h f.2.2.2.2 f.2.2.1 f.2.2.2.1).image D
          D.continuous.continuousOn).subset_of_closure_inter_subset
      (Wt_open h' (by linarith))
      ⟨ψ 0 1,
        ⟨φ 0 1, (mem_Wt h (by linarith) m1).2 (by rw [n1]; linarith),
          hD.eq 0 1 (by rw [n1]; linarith) (by rw [n1]; linarith)⟩,
        (mem_Wt h' (by linarith) m1).2 (by rw [n1]; linarith)⟩
      ?_
  rintro _ ⟨h1, z, hz, rfl⟩
  refine (Wt_closure h' f.2.2.2.2 f.2.2.1 f.2.2.2.1.le h1).resolve_right fun h2 => ?_
  obtain ⟨i, w, hw, e⟩ := mem_iUnion.1 h2
  rw [mem_sphere_zero_iff_norm] at hw
  rw [← hD.eq i w (by rw [hw]) (by rw [hw]; linarith)] at e
  have :=
    (mem_Wt h (t := 1 / ρ) (by linarith) (i := i) (w := w)
          ⟨by rw [hw]; linarith, by rw [hw]; linarith⟩).1
      (by rw [D.injective e]; exact hz)
  rw [hw] at this; exact lt_irrefl _ this

include h' hD in
lemma gl_maps {z : ℂ} (hz : z ∈ O) : gl r φ ψ D z ∈ O' := by
  have f := rad_facts hρ hρr
  by_cases h1 : ∃ i, z ∈ φ i '' En r (1 / ρ)
  · obtain ⟨i, w, hw, rfl⟩ := h1
    rw [gl_end h hρ hρr hw.1 (hw.2.trans_lt f.2.2.2.1)]
    exact h'.mem (en_cr (by linarith) hw)
  · have hW : z ∈ Wt r O φ (1 / ρ) := ⟨hz, fun h2 => h1 (mem_iUnion.1 h2)⟩
    rw [gl_Wt h hρ hρr hD hW]
    exact (trunc h h' hρ hρr hD (mem_image_of_mem _ hW)).1

include h' hD in
/-- the inverse is of the same kind -/
lemma gl_gl {z : ℂ} (hz : z ∈ O) : gl r ψ φ D.symm (gl r φ ψ D z) = z :=
  by
  have f := rad_facts hρ hρr
  by_cases h1 : ∃ i, z ∈ φ i '' En r (1 / ρ)
  · obtain ⟨i, w, hw, rfl⟩ := h1
    have h2 := hw.2.trans_lt f.2.2.2.1
    rw [gl_end h hρ hρr hw.1 h2, gl_end h' hρ hρr hw.1 h2]
  · have hW : z ∈ Wt r O φ (1 / ρ) := ⟨hz, fun h2 => h1 (mem_iUnion.1 h2)⟩
    rw [gl_Wt h hρ hρr hD hW,
      gl_Wt h' hρ hρr hD.symm (trunc h h' hρ hρr hD (mem_image_of_mem _ hW)),
      D.symm_apply_apply]

include h' hD in
lemma gl_hol (i : Fin (k + 1)) :
    DifferentiableOn ℂ (gl r φ ψ D) (φ i '' {w | 1 / r < ‖w‖ ∧ ‖w‖ < ρ}) :=
  by
  have hs : {w : ℂ | 1 / r < ‖w‖ ∧ ‖w‖ < ρ} ⊆ Cr r := fun w hw => ⟨hw.1, hw.2.trans hρr⟩
  have ho : IsOpen {w : ℂ | 1 / r < ‖w‖ ∧ ‖w‖ < ρ} :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)
  have hi := (h.inj i).mono hs
  have h1 := Pt.inv_holo ((h.holo i).mono hs) hi ho
  refine (((h'.holo i).mono hs).comp h1 fun z hz => Function.invFunOn_mem hz).congr ?_
  rintro _ ⟨w, hw, rfl⟩
  rw [gl_col h hρ hρr hD hw.1 hw.2.le, Function.comp_apply, hi.leftInvOn_invFunOn hw]

include h' hD in
/-- **the map between the pieces is quasiconformal with constant 4** -/
theorem gl_mqc : MQc O (gl r φ ψ D) 4 :=
  by
  have f := rad_facts hρ hρr
  have hW := Wt_open h (t := 1 / ρ) (by linarith)
  have cov :
    ∀ z ∈ O,
      z ∈ Wt r O φ (1 / ρ) ∨ ∃ i, z ∈ φ i '' {w | 1 / r < ‖w‖ ∧ ‖w‖ < ρ} :=
    fun z hz => by
    by_cases h1 : ∃ i, z ∈ φ i '' En r (1 / ρ)
    · obtain ⟨i, w, hw, rfl⟩ := h1
      exact Or.inr ⟨i, w, ⟨hw.1, by linarith [hw.2]⟩, rfl⟩
    · exact Or.inl ⟨hz, fun h2 => h1 (mem_iUnion.1 h2)⟩
  have oi : ∀ i, IsOpen (φ i '' {w | 1 / r < ‖w‖ ∧ ‖w‖ < ρ}) := fun i =>
    h.img_open i
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const))
      fun w hw => ⟨hw.1, hw.2.trans hρr⟩
  have inj : InjOn (gl r φ ψ D) O := fun a ha b hb e => by
    rw [← gl_gl h h' hρ hρr hD ha, e, gl_gl h h' hρ hρr hD hb]
  refine
    ⟨h.opn.1, fun z hz => ContinuousAt.continuousWithinAt ?_, inj, fun z hz =>
      ?_⟩
  · rcases cov z hz with h1 | ⟨i, h1⟩
    · exact
        D.continuous.continuousAt.congr
          (by
            filter_upwards [hW.mem_nhds h1] with y hy using
              (gl_Wt h hρ hρr hD hy).symm)
    · exact
        (gl_hol h h' hρ hρr hD i).continuousOn.continuousAt ((oi i).mem_nhds h1)
  · rcases cov z hz with h1 | ⟨i, h1⟩
    · obtain ⟨η, hη, hb⟩ := Metric.isOpen_iff.1 hW z h1
      filter_upwards [Ioo_mem_nhdsGT hη] with s hs a b ha hb'
      rw [gl_Wt h hρ hρr hD h1,
        gl_Wt h hρ hρr hD (hb (by rw [mem_ball, ha]; exact hs.2)),
        gl_Wt h hρ hρr hD (hb (by rw [mem_ball, hb']; exact hs.2))]
      have := hD.up a z; have := hD.lo b z
      rw [ha] at *; rw [hb'] at *; linarith
    · have hO : φ i '' {w | 1 / r < ‖w‖ ∧ ‖w‖ < ρ} ⊆ O := by
        rintro _ ⟨w, hw, rfl⟩; exact h.mem ⟨hw.1, hw.2.trans hρr⟩
      filter_upwards [(MLC.Str.of_hol (oi i) (gl_hol h h' hρ hρr hD i)
              (inj.mono hO)).met
          z h1] with
        s hs a b ha hb
      refine (hs a b ha hb).trans ?_
      gcongr; norm_num

end

end MLC.Rd
