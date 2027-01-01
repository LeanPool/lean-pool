/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CsK
public import LeanPool.MandelbrotLocalConnectivity.SurfaceTrimJ

/-!
# Measurability of the segments of the escaping lifts and of their classes

After section 22 of `MLC/SurfaceTrimJ.lean` ([Jas26a, A.6]), for `EscData`. The lift of the leaf
`ℓ` exists over `(0, s ℓ)` only, so the conditions at the heights `r < u` contain `u < s ℓ`; the
end `s ℓ` takes the place of
the end `b ℓ` of a trimmed lift. The last segment ends at `s ℓ`, so there is no passage after it.
**`EscData.meas_c`, `meas_N`, `meas_d`, `meas_cls`**: every condition on the starts, the number,
the ends and the classes of the segments is measurable. (`EscData` has no fields for this: it
follows from the others.)
-/

@[expose] public section

open Set Filter Topology Complex Metric Function MeasureTheory ENNReal
open scoped Real

noncomputable section
namespace MLC.Ct
open MLC.Surf MLC.Tw
open Funnel (S isOpen_S S_mono)
open MLC.Surf.SegData (Pre)

variable {F : ℕ → ℂ → ℂ} {x₀ : ℕ → ℂ} {p : ℕ} {K : ℕ → ZMod p → Set ℂ} {n : ℕ}
variable [NeZero p] {R : FrameS F x₀ K n} {U : Set ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}
  {lw : ZMod p → ℝ} {Ce : ℝ} {D : Canon U (K 0) lw Ce}
variable {φ : ℂ → ℂ} {V : Set ℂ} {Γ : Lifts D φ V (K n)}

/--
the image under `g = F 0 ∘ ⋯ ∘ F (n-1)` of the point of the lift of `ℓ` at the height `y` -/
abbrev glS (F : ℕ → ℂ → ℂ) (n : ℕ) (Γ : Lifts D φ V (K n)) (ℓ : Fin D.m × ℝ) (y : ℝ) : ℂ :=
  ft F 0 n (Γ.γ (ℓ, y))

/--
the lift goes higher than `u`; over `[r, u]` it is over the thin disks of height `2 t`, and meets
the closed ones of height `t`
-/
def NearS (F : ℕ → ℂ → ℂ) (n : ℕ) (P : ZMod p → ℂ → ℂ) (Γ : Lifts D φ V (K n)) (t r u : ℝ) :
    Set (Fin D.m × ℝ) :=
  {ℓ |
    (ℓ ∈ Lv D.XH ∧ u < Γ.s ℓ) ∧
      (∃ y ∈ Icc r u, glS F n Γ ℓ y ∈ ⋃ j, Vc (K 0) P t j) ∧
        ∀ y ∈ Icc r u, glS F n Γ ℓ y ∈ ⋃ j, Vt (K 0) P (2 * t) j}

/-- the lift to an annular cover that starts low over `u` is in `Ω` over `v` -/
def LiftL (Q : R.Disk → ℂ → ℂ) (h : ZMod p → ℝ) (Γ : Lifts D φ V (K n)) (t u v : ℝ)
    (Y : R.Disk) (Ω : Set ℂ) : Set (Fin D.m × ℝ) :=
  {ℓ |
    (ℓ ∈ Lv D.XH ∧ v < Γ.s ℓ) ∧
      ∃ φ, LiftOnS h Q Y (fun y => Γ.γ (ℓ, y)) (Icc u v) φ ∧ φ u ∈ S (2 * t) ∧ φ v ∈ Ω}

section
variable (T : StripsS R U h P) {t₀ η t : ℝ} (H : FineS R U h P t₀ η t)
include T H

omit [NeZero p] in
lemma open_Vt : IsOpen (⋃ j, Vt (K 0) P (2 * t) j) :=
  isOpen_iUnion fun j =>
    (T.cov j).collar.nhd _ (by linarith [H.pos])
      (by linarith [H.le_η, H.η_le, H.pos, H.thin.lt j])

lemma closed_preVc : IsClosed (ft F 0 n ⁻¹' ⋃ j, Vc (K 0) P t j) :=
  (closed_Vc T H).preimage (ft_cont' R.dbl 0 n)

lemma meas_NearS {r u : ℝ} (hr : 0 < r) (hu : 0 < u) :
    MeasurableSet (NearS F n P Γ t r u) :=
  by
  have h1 :
    NearS F n P Γ t r u =
      {ℓ |
          ℓ ∈ {ℓ | ℓ ∈ Lv D.XH ∧ u < Γ.s ℓ} ∧
            ∃ y ∈ Icc r u, Γ.γ (ℓ, y) ∈ ft F 0 n ⁻¹' ⋃ j, Vc (K 0) P t j} \
        {ℓ |
          ℓ ∈ {ℓ | ℓ ∈ Lv D.XH ∧ u < Γ.s ℓ} ∧
            ∃ y ∈ Icc r u, Γ.γ (ℓ, y) ∈ ft F 0 n ⁻¹' (⋃ j, Vt (K 0) P (2 * t) j)ᶜ} :=
    by
    ext ℓ; constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, fun ⟨_, y, hy, h4⟩ => h4 (h3 y hy)⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩;
      exact ⟨h1, h2, fun y hy => by_contra fun h4 => h3 ⟨h1, y, hy, h4⟩⟩
  rw [h1]
  exact
    (Γ.meas_hit (closed_preVc T H) hr hu).diff
      (Γ.meas_hit ((open_Vt T H).isClosed_compl.preimage (ft_cont' R.dbl 0 n)) hr hu)

omit H in
/-- **The lifts depend continuously on the leaf**, so the condition on their end is open. -/
lemma meas_LiftL (C : CoversS R h P t₀) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (Y : R.Disk)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) : MeasurableSet (LiftL C.Q h Γ t u v Y Ω) :=
  by
  refine meas_sections fun a => IsOpen.measurableSet (isOpen_iff_mem_nhds.2 ?_)
  rintro x₁ ⟨⟨hℓ, hv⟩, φ, hφ, h1, h2⟩
  have huI : u ∈ Icc u v := ⟨le_rfl, huv⟩
  have hvI : v ∈ Icc u v := ⟨huv, le_rfl⟩
  let γ : ℝ × ℝ → ℂ := fun q => Γ.γ ((a, q.1), q.2)
  have hj : Continuous fun q : ℝ × ℝ => (((a, q.1), q.2) : (Fin D.m × ℝ) × ℝ) := by fun_prop
  have hBo : IsOpen {q : ℝ × ℝ | (((a, q.1), q.2) : (Fin D.m × ℝ) × ℝ) ∈ Γ.Dom} :=
    Γ.isOpen_Dom.preimage hj
  have hγ : ContinuousOn γ {q : ℝ × ℝ | (((a, q.1), q.2) : (Fin D.m × ℝ) × ℝ) ∈ Γ.Dom} :=
    Γ.cont_γ.comp hj.continuousOn fun _ hq => hq
  have hg : Continuous (ft F 0 n) := ft_cont' R.dbl 0 n
  have hNo :
    IsOpen
      ({q : ℝ × ℝ | (((a, q.1), q.2) : (Fin D.m × ℝ) × ℝ) ∈ Γ.Dom} ∩
        γ ⁻¹' (ft F 0 n ⁻¹' (U \ ⋃ j, K 0 j))) :=
    hγ.isOpen_inter_preimage hBo (T.isOpen_base.preimage hg)
  have hcp : IsCompact (({ x₁ } : Set ℝ) ×ˢ Icc u v) :=
    isCompact_singleton.prod isCompact_Icc
  obtain ⟨ε, hε, hεN⟩ :=
    hcp.exists_thickening_subset_open hNo
      (by
        rintro ⟨x, y⟩ ⟨hx, hy⟩
        obtain rfl : x = x₁ := hx
        refine ⟨⟨hℓ, hu.trans_le hy.1, hy.2.trans_lt hv⟩, ?_⟩
        change ft F 0 n (Γ.γ ((a, x), y)) ∈ U \ ⋃ j, K 0 j
        rw [← hφ.eq y hy, C.g_Q Y _ (hφ.mem y hy)]; exact T.maps _ (hφ.mem y hy))
  set J := thickening ε (({ x₁ } : Set ℝ) ×ˢ Icc u v)
  have hJc : Convex ℝ J := ((convex_singleton x₁).prod (convex_Icc u v)).thickening ε
  have hJo : IsOpen J := isOpen_thickening
  have hsub : ({ x₁ } : Set ℝ) ×ˢ Icc u v ⊆ J := self_subset_thickening hε _
  have h3 : ((x₁, u) : ℝ × ℝ) ∈ J := hsub ⟨rfl, huI⟩
  obtain ⟨Φ, e1, e2, e3, e4⟩ :=
    T.lift_P Y.val.1 hJc hJo (hg.comp_continuousOn (hγ.mono fun q hq => (hεN hq).1))
      (fun q hq => (hεN hq).2) h3 (hφ.mem u huI)
      (by rw [← C.g_Q Y _ (hφ.mem u huI), hφ.eq u huI]; rfl)
  have e5 : EqOn (fun y => Φ (x₁, y)) φ (Icc u v) :=
    T.P_unique Y.val.1 isPreconnected_Icc (e1.comp (by fun_prop) fun y hy => hsub ⟨rfl, hy⟩)
      hφ.cont (fun y hy => e2 _ (hsub ⟨rfl, hy⟩)) hφ.mem
      (fun y hy => by
        have hyJ : ((x₁, y) : ℝ × ℝ) ∈ J := hsub ⟨rfl, hy⟩
        rw [e3 _ hyJ, ← C.g_Q Y _ (hφ.mem y hy), hφ.eq y hy]; rfl)
      huI e4
  have e6 : EqOn (C.Q Y ∘ Φ) γ J :=
    lift_unique (StripsS.cov' R) hJc.isPreconnected ((C.cont Y).comp e1 e2)
      (hγ.mono fun q hq => (hεN hq).1) (fun q hq => (C.g_Q Y _ (e2 q hq)).trans (e3 q hq))
      (fun q hq => by rw [comp_apply, C.g_Q Y _ (e2 q hq), e3 q hq]; exact (hεN hq).2.2) h3
      (by rw [comp_apply, e4]; exact hφ.eq u huI)
  have hat : ∀ y ∈ Icc u v, ContinuousAt (fun x : ℝ => Φ (x, y)) x₁ := fun y hy =>
    ContinuousAt.comp (f := fun x : ℝ => (x, y))
      (e1.continuousAt (hJo.mem_nhds (hsub ⟨rfl, hy⟩))) (by fun_prop)
  have hSo : IsOpen (S (2 * t)) := isOpen_S _
  have e7 : Φ (x₁, v) = φ v := e5 hvI
  filter_upwards [(hat u huI).eventually_mem
      (hSo.mem_nhds (show Φ (x₁, u) ∈ _ by rw [e4]; exact h1)),
    (hat v hvI).eventually_mem (hΩ.mem_nhds (show Φ (x₁, v) ∈ Ω by rw [e7]; exact h2)),
    Metric.ball_mem_nhds x₁ hε] with x f1 f2 f3
  have hxJ : ∀ y ∈ Icc u v, ((x, y) : ℝ × ℝ) ∈ J := fun y hy =>
    mem_thickening_iff.2
      ⟨(x₁, y), ⟨rfl, hy⟩, by
        change max (dist x x₁) (dist y y) < ε
        rw [dist_self]; exact max_lt f3 hε⟩
  have hxB := (hεN (hxJ v hvI)).1
  refine
    ⟨⟨hxB.1, hxB.2.2⟩, fun y => Φ (x, y),
      ⟨e1.comp (by fun_prop) hxJ, fun y hy => e2 _ (hxJ y hy), fun y hy => e6 (hxJ y hy)⟩,
      f1, f2⟩

omit [NeZero p] T H in
/-- a lift that stays over the thin disks stays in one component -/
lemma stay {Q : R.Disk → ℂ → ℂ} (hQ : ∀ Y, ∀ z ∈ S (h Y.val.1), ft F 0 n (Q Y z) = P Y.val.1 z)
    {Y : R.Disk} {γ : ℝ → ℂ} {J : Set ℝ} {φ : ℝ → ℂ} (hφ : LiftOnS h Q Y γ J φ) {r s : ℝ}
    (hJ : Icc r s ⊆ J) (h1 : ∀ y ∈ Icc r s, ft F 0 n (γ y) ∈ ⋃ j, Vt (K 0) P (2 * t) j)
    {y y' : ℝ} (hy : y ∈ Icc r s) (hy' : y' ∈ Icc r s) :
    φ y ∈ Pre h (K 0) P t Y.val.1 ∧ φ y' ∈ Cmp h (K 0) P t Y.val.1 (φ y) :=
  by
  have h2 : ∀ y ∈ Icc r s, φ y ∈ Pre h (K 0) P t Y.val.1 := fun y hy => ⟨hφ.mem y (hJ hy), by
    have := h1 y hy;
      rw [← hφ.eq y (hJ hy), hQ Y _ (hφ.mem y (hJ hy))] at this; exact mem_iUnion.1 this⟩
  exact
    ⟨h2 y hy,
      (isPreconnected_Icc.image φ (hφ.cont.mono hJ)).subset_connectedComponentIn
        ⟨y, hy, rfl⟩ (by rintro _ ⟨w, hw, rfl⟩; exact h2 w hw) ⟨y', hy', rfl⟩⟩

omit [NeZero p] in
/--
two lifts of a curve to annular covers that are both low somewhere differ by a deck transformation
-/
lemma lifts_eq (C : CoversS R h P t₀) {γ : ℝ → ℂ} {Y Y' : R.Disk} {u v : ℝ} (huv : u ≤ v)
    {φ ψ : ℝ → ℂ} (hφ : LiftOnS h C.Q Y γ (Icc u v) φ) (hψ : LiftOnS h C.Q Y' γ (Icc u v) ψ)
    (h1 : φ u ∈ S (2 * t)) (h2 : ψ u ∈ S (2 * t)) :
    Y' = Y ∧ ∃ m : ℤ, ∀ y ∈ Icc u v, ψ y = φ y + C.k Y * m :=
  by
  have huI : u ∈ Icc u v := ⟨le_rfl, huv⟩
  have h2t : 2 * t ≤ t₀ := by linarith [H.le_η, H.η_le, H.pos]
  have hin : ∀ (Y : R.Disk) (z : ℂ), z ∈ S (2 * t) → C.Q Y z ∈ Y.val.2 := fun Y z hz =>
    by
    have h3 : C.Q Y z ∈ C.Q Y '' S (2 * t) := ⟨z, hz, rfl⟩
    rw [C.low Y (2 * t) (by linarith [H.pos]) h2t] at h3; exact h3.1.1
  have h3 := hin Y _ h1
  have h4 := hin Y' _ h2
  rw [hφ.eq u huI] at h3
  rw [hψ.eq u huI] at h4
  obtain rfl := disk_unique h4 h3
  obtain ⟨m, hm⟩ :=
    C.k_min Y' _ (S_mono h2t h1) _ (S_mono h2t h2) ((hφ.eq u huI).trans (hψ.eq u huI).symm)
  refine ⟨rfl, m, fun y hy => ?_⟩
  have hadd : ∀ z ∈ S (h Y'.val.1), z + C.k Y' * m ∈ S (h Y'.val.1) := fun z hz => by
    have := add_S hz (C.k Y' * m); push_cast at this; exact this
  refine
    T.P_unique Y'.val.1 isPreconnected_Icc hψ.cont (hφ.cont.add continuousOn_const) hψ.mem
      (fun y hy => hadd _ (hφ.mem y hy)) (fun y hy => ?_) huI hm hy
  have h5 := T.P_int Y'.val.1 (hφ.mem y hy) (C.k Y' * m)
  push_cast at h5
  change P Y'.val.1 (ψ y) = P Y'.val.1 (φ y + C.k Y' * m)
  rw [h5, ← C.g_Q Y' _ (hψ.mem y hy), ← C.g_Q Y' _ (hφ.mem y hy), hψ.eq y hy, hφ.eq y hy]

end

omit [NeZero p] in
lemma countable_disk : Countable R.Disk :=
  by
  have h1 : (univ : Set R.Disk).Countable :=
    by
    refine
      Set.PairwiseDisjoint.countable_of_isOpen (s := fun Y : R.Disk => Y.val.2)
        (fun Y _ Y' _ hne => disjoint_left.2 fun z h1 h2 => hne (disk_unique h1 h2))
        (fun Y _ => disk_open Y) fun Y _ => ?_
    obtain ⟨z, hz, h2⟩ := Y.property; exact ⟨z, h2 ▸ mem_connectedComponentIn hz⟩
  exact countable_univ_iff.1 h1

namespace EscData
variable {hn : (n : ZMod p) = 0} {t₀ η t : ℝ} (Z : EscData R hn h P Γ t₀ η t)
variable (T : StripsS R U h P) (H : FineS R U h P t₀ η t)
include T H

section Leaf
variable {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Z.L)
include hℓ

omit T H in
lemma c_mono {i j : ℕ} (hij : i < j) (hj : j < Z.N ℓ) : Z.d ℓ i ≤ Z.c ℓ j ∧ Z.c ℓ i < Z.c ℓ j :=
  ⟨Z.d_le_c' hℓ hij hj, (Z.c_lt_d ℓ hℓ i (hij.trans hj)).trans_le (Z.d_le_c' hℓ hij hj)⟩

omit T hℓ in
lemma on_iff (y : ℝ) :
    (∃ Y, InDiskS R P t Y (Γ.γ (ℓ, y))) ↔ glS F n Γ ℓ y ∈ ⋃ j, Vc (K 0) P t j :=
  inDisk_iff H

/--
A height after `a ℓ` that is not in a passage lies in a segment or in a trivial excursion.
-/
lemma idx {y : ℝ} (hay : Z.a ℓ < y) (hyb : y < Γ.s ℓ)
    (hy : glS F n Γ ℓ y ∉ ⋃ j, Vc (K 0) P t j) :
    (∃ j < Z.N ℓ, y ∈ Ioo (Z.c ℓ j) (Z.d ℓ j)) ∨
      ∃ u v Y ψ,
        u < y ∧
          y < v ∧
            v < Γ.s ℓ ∧
              (∀ s ∈ Ioo u v, glS F n Γ ℓ s ∉ ⋃ j, Vc (K 0) P t j) ∧
                glS F n Γ ℓ u ∈ ⋃ j, Vc (K 0) P t j ∧
                  glS F n Γ ℓ v ∈ ⋃ j, Vc (K 0) P t j ∧
                    LiftOnS h Z.Q Y (fun y => Γ.γ (ℓ, y)) (Icc u v) ψ ∧
                      (ψ u).im = t ∧ (ψ v).im = t :=
  by
  have hN := Z.N_pos ℓ hℓ
  have hex : ∃ j, j < Z.N ℓ ∧ Z.c ℓ j ≤ y := ⟨0, hN, by rw [Z.c_zero ℓ hℓ]; exact hay.le⟩
  let j := Nat.findGreatest (fun j => j < Z.N ℓ ∧ Z.c ℓ j ≤ y) (Z.N ℓ)
  obtain ⟨hj, hjy⟩ : j < Z.N ℓ ∧ Z.c ℓ j ≤ y :=
    by
    obtain ⟨j₀, h1, h2⟩ := hex
    exact Nat.findGreatest_spec (P := fun j => j < Z.N ℓ ∧ Z.c ℓ j ≤ y) h1.le ⟨h1, h2⟩
  have hjmax : ∀ i, j < i → i < Z.N ℓ → y < Z.c ℓ i := fun i h1 h2 =>
    by
    by_contra h3
    exact Nat.findGreatest_is_greatest h1 h2.le ⟨h2, not_lt.1 h3⟩
  have hcE : ∀ i < Z.N ℓ, glS F n Γ ℓ (Z.c ℓ i) ∈ ⋃ j, Vc (K 0) P t j := fun i hi =>
    (on_iff (Γ := Γ) H _).1 ⟨_, Z.src_mem ℓ hℓ i hi⟩
  have hcy : Z.c ℓ j < y := lt_of_le_of_ne hjy fun h1 => hy (h1 ▸ hcE j hj)
  rcases lt_or_ge y (Z.d ℓ j) with h1 | h1
  · exact .inl ⟨j, hj, hcy, h1⟩
  right
    -- there is a next segment, since the last one ends at `s ℓ`
  have h4 : j + 1 < Z.N ℓ := by
    by_contra h2; rw [Z.d_last ℓ hℓ j (by omega)] at h1; exact absurd hyb (not_lt.2 h1)
  have hdE := Z.tgt_mem ℓ hℓ j h4
  have heE :
    y < Z.c ℓ (j + 1) ∧
      Z.c ℓ (j + 1) < Γ.s ℓ ∧ glS F n Γ ℓ (Z.c ℓ (j + 1)) ∈ ⋃ j, Vc (K 0) P t j :=
    ⟨hjmax _ (by omega) h4, (Z.c_mem hℓ h4).2, hcE _ h4⟩
  have hgc : ContinuousOn (glS F n Γ ℓ) (Icc (Z.a ℓ) (Z.c ℓ (j + 1))) :=
    (ft_cont' R.dbl 0 n).comp_continuousOn
      ((Γ.cont_leaf (Z.L_Lv hℓ)).mono fun s hs =>
        ⟨(Z.a_mem ℓ hℓ).1.trans_le hs.1, hs.2.trans_lt heE.2.1⟩)
  have had : Z.a ℓ ≤ Z.d ℓ j := (Z.le_c hℓ j hj).trans (Z.c_lt_d ℓ hℓ j hj).le
  have hEc :
    IsCompact (Icc (Z.a ℓ) (Z.c ℓ (j + 1)) ∩ glS F n Γ ℓ ⁻¹' ⋃ j, Vc (K 0) P t j) :=
    isCompact_Icc.of_isClosed_subset
      (hgc.preimage_isClosed_of_isClosed isClosed_Icc (closed_Vc T H)) inter_subset_left
  obtain ⟨u, hu, hu'⟩ :=
    (hEc.inter_right (isClosed_Icc (a := Z.d ℓ j) (b := y))).exists_isGreatest
      ⟨Z.d ℓ j, ⟨⟨had, h1.trans heE.1.le⟩, (on_iff H _).1 ⟨_, hdE⟩⟩, le_rfl, h1⟩
  obtain ⟨v, hv, hv'⟩ :=
    (hEc.inter_right (isClosed_Icc (a := y) (b := Z.c ℓ (j + 1)))).exists_isLeast
      ⟨Z.c ℓ (j + 1), ⟨⟨by linarith [heE.1], le_rfl⟩, heE.2.2⟩, heE.1.le, le_rfl⟩
  have huy : u < y := lt_of_le_of_ne hu.2.2 fun h2 => hy (h2 ▸ hu.1.2)
  have hyv : y < v := lt_of_le_of_ne hv.2.1 fun h2 => hy (h2 ▸ hv.1.2)
  have hfree : ∀ s ∈ Ioo u v, glS F n Γ ℓ s ∉ ⋃ j, Vc (K 0) P t j := fun s hs hsE =>
    by
    have hsI : s ∈ Icc (Z.a ℓ) (Z.c ℓ (j + 1)) :=
      ⟨hu.1.1.1.trans hs.1.le, hs.2.le.trans hv.1.1.2⟩
    rcases le_total s y with h2 | h2
    · exact absurd (hu' ⟨⟨hsI, hsE⟩, hu.2.1.trans hs.1.le, h2⟩) (not_le.2 hs.1)
    · exact absurd (hv' ⟨⟨hsI, hsE⟩, h2, hs.2.le.trans hv.2.2⟩) (not_le.2 hs.2)
  obtain ⟨Yu, hYu⟩ := (on_iff H _).2 hu.1.2
  obtain ⟨Yv, hYv⟩ := (on_iff H _).2 hv.1.2
  have h2 := Z.pass ℓ hℓ j h4 u ⟨hu.2.1, by linarith [heE.1]⟩ Yu hYu
  have h3 := Z.pass ℓ hℓ j h4 v ⟨by linarith [hu.2.1], hv.2.2⟩ Yv hYv
  subst h2; subst h3
  obtain ⟨ψ, e1, e2, e3⟩ :=
    Z.triv ℓ hℓ j h4 u v hu.2.1 (huy.trans hyv) hv.2.2 hYu hYv fun s hs Y' hY' =>
      hfree s hs ((on_iff H _).1 ⟨Y', hY'⟩)
  exact ⟨u, v, _, ψ, huy, hyv, hv.2.2.trans_lt heE.2.1, hfree, hu.1.2, hv.1.2, e1, e2, e3⟩

variable {i : ℕ} (hi : i < Z.N ℓ)
include hi

omit T in
lemma freeE {y : ℝ} (hy : y ∈ Ioo (Z.c ℓ i) (Z.d ℓ i)) :
    glS F n Γ ℓ y ∉ ⋃ j, Vc (K 0) P t j := fun h1 => by
      obtain ⟨Y, hY⟩ := (on_iff H _).2 h1
      exact Z.free ℓ hℓ i hi y hy Y hY

/-- near its start the lift of a segment is low -/
lemma lift_low {r u : ℝ} (hu : u ∈ Ioo (Z.c ℓ i) (Z.d ℓ i)) (h1 : ℓ ∈ NearS F n P Γ t r u) :
    r ≤ Z.c ℓ i ∧ Z.lift ℓ i u ∈ S (2 * t) :=
  by
  obtain ⟨-, ⟨y, hy, hyE⟩, h2⟩ := h1
  have h3 : y ≤ Z.c ℓ i :=
    le_of_not_gt fun h3 => Z.freeE H hℓ hi ⟨h3, hy.2.trans_lt hu.2⟩ hyE
  have h4 : r ≤ Z.c ℓ i := hy.1.trans h3
  refine ⟨h4, ?_⟩
  have hs := Z.lift_on ℓ hℓ i hi
  have hJ : Icc (Z.c ℓ i) u ⊆ Z.J ℓ i := fun s hs =>
    (Z.J_sub ℓ hℓ i hi).1 ⟨hs.1, hs.2.trans_lt hu.2⟩
  have h5 :=
    (stay Z.g_Q hs hJ (fun s hs => h2 s ⟨h4.trans hs.1, hs.2⟩) ⟨le_rfl, hu.1.le⟩
        ⟨hu.1.le, le_rfl⟩).2
  rwa [Cmp_low T H ⟨by
    rw [Z.lift_start ℓ hℓ i hi]
    exact H.pos, by
    rw [Z.lift_start ℓ hℓ i hi]
    linarith [H.pos]⟩] at h5

omit T hi in
/-- near its end it is in the component of the end, and the segment is not the last one -/
lemma lift_top (hi : i < Z.N ℓ) {v s : ℝ} (hv : v ∈ Ioo (Z.c ℓ i) (Z.d ℓ i))
    (h1 : ℓ ∈ NearS F n P Γ t v s) :
    i + 1 < Z.N ℓ ∧ Z.lift ℓ i v ∈ Cmp h (K 0) P t (Z.src ℓ i).val.1 (Z.lift ℓ i (Z.d ℓ i)) :=
  by
  obtain ⟨h0, ⟨y, hy, hyE⟩, h2⟩ := h1
  have h3 : Z.d ℓ i ≤ y :=
    le_of_not_gt fun h3 => Z.freeE H hℓ hi ⟨hv.1.trans_le hy.1, h3⟩ hyE
  have h4 : Z.d ℓ i ≤ s := h3.trans hy.2
  have h5 : i + 1 < Z.N ℓ := by
    by_contra h6; rw [Z.d_last ℓ hℓ i (by omega)] at h4; exact absurd h0.2 (not_lt.2 h4)
  refine ⟨h5, ?_⟩
  have hJ : Icc v (Z.d ℓ i) ⊆ Z.J ℓ i := fun s hs =>
    by
    rcases hs.2.lt_or_eq with h | h
    · exact (Z.J_sub ℓ hℓ i hi).1 ⟨hv.1.le.trans hs.1, h⟩
    · rw [h]; exact Z.J_end ℓ hℓ i h5
  exact
    (stay Z.g_Q (Z.lift_on ℓ hℓ i hi) hJ (fun s' hs' => h2 s' ⟨hs'.1, hs'.2.trans h4⟩)
        ⟨hv.2.le, le_rfl⟩ ⟨le_rfl, hv.2.le⟩).2

omit hi in
/-- around a point of a passage the lift stays over the thin disks -/
lemma near_pt {y : ℝ} (hy : y ∈ Ioo 0 (Γ.s ℓ)) (h1 : glS F n Γ ℓ y ∈ ⋃ j, Vc (K 0) P t j) :
    ∃ ε > 0,
      ∀ r s : ℝ,
        y - ε < r → r ≤ y → y ≤ s → s < y + ε → s < Γ.s ℓ → ℓ ∈ NearS F n P Γ t r s :=
  by
  have h2 : glS F n Γ ℓ y ∈ ⋃ j, Vt (K 0) P (2 * t) j := by
    obtain ⟨j, hj⟩ := mem_iUnion.1 h1;
    exact mem_iUnion.2 ⟨j, Strips.Vc_sub_Vt (by linarith [H.pos]) j hj⟩
  have hc : ContinuousAt (glS F n Γ ℓ) y :=
    (ft_cont' R.dbl 0 n).continuousAt.comp
      ((Γ.cont_leaf (Z.L_Lv hℓ)).continuousAt (Ioo_mem_nhds hy.1 hy.2))
  obtain ⟨ε, hε, h3⟩ :=
    Metric.eventually_nhds_iff.1 (hc.eventually_mem ((open_Vt T H).mem_nhds h2))
  exact
    ⟨ε, hε, fun r s e1 e2 e3 e4 e5 =>
      ⟨⟨Z.L_Lv hℓ, e5⟩, ⟨y, ⟨e2, e3⟩, h1⟩, fun w hw =>
        h3 (by rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith [hw.1, hw.2])⟩⟩

/-- rational heights near the start -/
lemma start_rat {q : ℝ} (hq : q < Z.c ℓ i) {w : ℝ} (hw : Z.c ℓ i < w) :
    ∃ r u : ℚ,
      q < r ∧
        (0 : ℝ) < r ∧
          (r : ℝ) < Z.c ℓ i ∧
            Z.c ℓ i < u ∧
              (u : ℝ) < Z.d ℓ i ∧ (u : ℝ) < w ∧ (u : ℝ) < Γ.s ℓ ∧ ℓ ∈ NearS F n P Γ t r u :=
  by
  have hc := Z.c_mem hℓ hi
  obtain ⟨ε, hε, h1⟩ := Z.near_pt T H hℓ hc ((on_iff H _).1 ⟨_, Z.src_mem ℓ hℓ i hi⟩)
  obtain ⟨r, h2, h3⟩ :=
    exists_rat_btwn
      (show max (max q 0) (Z.c ℓ i - ε) < Z.c ℓ i from
        max_lt (max_lt hq hc.1) (by linarith))
  obtain ⟨u, h4, h5⟩ :=
    exists_rat_btwn
      (show Z.c ℓ i < min (min (Z.d ℓ i) w) (min (Γ.s ℓ) (Z.c ℓ i + ε)) from
        lt_min (lt_min (Z.c_lt_d ℓ hℓ i hi) hw) (lt_min hc.2 (by linarith)))
  rw [max_lt_iff, max_lt_iff] at h2
  rw [lt_min_iff, lt_min_iff, lt_min_iff] at h5
  exact
    ⟨r, u, h2.1.1, h2.1.2, h3, h4, h5.1.1, h5.1.2, h5.2.1,
      h1 r u h2.2 h3.le h4.le h5.2.2 h5.2.1⟩

omit hi in
/-- rational heights near the end -/
lemma end_rat (hi : i < Z.N ℓ) (h0 : i + 1 < Z.N ℓ) {q : ℝ} (hq : q < Z.d ℓ i) {O : Set ℂ}
    (hO : IsOpen O) (hd : Z.lift ℓ i (Z.d ℓ i) ∈ O) :
    ∃ v s : ℚ,
      q < v ∧
        Z.c ℓ i < v ∧
          (v : ℝ) < Z.d ℓ i ∧
            (v : ℝ) < s ∧ (s : ℝ) < Γ.s ℓ ∧ Z.lift ℓ i v ∈ O ∧ ℓ ∈ NearS F n P Γ t v s :=
  by
  have hdI := (Z.J_sub ℓ hℓ i hi).2 (Z.J_end ℓ hℓ i h0)
  obtain ⟨ε, hε, h1⟩ := Z.near_pt T H hℓ hdI ((on_iff H _).1 ⟨_, Z.tgt_mem ℓ hℓ i h0⟩)
  have h2 : ContinuousAt (Z.lift ℓ i) (Z.d ℓ i) :=
    (Z.lift_on ℓ hℓ i hi).cont.continuousAt ((Z.J_open ℓ i).mem_nhds (Z.J_end ℓ hℓ i h0))
  obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff.1 (h2.eventually_mem (hO.mem_nhds hd))
  obtain ⟨v, h4, h5⟩ :=
    exists_rat_btwn
      (show max (max q (Z.c ℓ i)) (max (Z.d ℓ i - ε) (Z.d ℓ i - δ)) < Z.d ℓ i from
        max_lt (max_lt hq (Z.c_lt_d ℓ hℓ i hi)) (max_lt (by linarith) (by linarith)))
  obtain ⟨s, h6, h7⟩ :=
    exists_rat_btwn
      (show Z.d ℓ i < min (Γ.s ℓ) (Z.d ℓ i + ε) from lt_min hdI.2 (by linarith))
  rw [max_lt_iff, max_lt_iff, max_lt_iff] at h4
  rw [lt_min_iff] at h7
  exact
    ⟨v, s, h4.1.1, h4.1.2, h5, h5.trans h6, h7.1,
      h3 (by rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith [h4.2.2]),
      h1 v s h4.2.1 h5.le h6.le h7.2 h7.1⟩

end Leaf

/-! ## The heights -/

/-- the leaves with a segment that starts in `[r, u)` and is long, or escapes -/
def NTs (r u : ℝ) : Set (Fin D.m × ℝ) :=
  Z.L ∩ {ℓ | Z.a ℓ < u} ∩ NearS F n P Γ t r u ∩
    ({ℓ | ∀ y ∈ Ico u (Γ.s ℓ), glS F n Γ ℓ y ∉ ⋃ j, Vc (K 0) P t j} ∪
      ⋃ q : { q : ℚ × ℚ // u < q.1 ∧ (q.1 : ℝ) < q.2 },
        {ℓ | ∀ y ∈ Icc u q.val.1, glS F n Γ ℓ y ∉ ⋃ j, Vc (K 0) P t j} ∩
            NearS F n P Γ t q.val.1 q.val.2 ∩
          ⋃ Y : R.Disk, LiftL Z.Q h Γ t u q.val.1 Y {z | h Y.val.1 - η < z.im})

/-- the leaves with no visit to the thin disks after `u` -/
lemma meas_free {u : ℝ} (hu : 0 < u) :
    MeasurableSet
      {ℓ | ℓ ∈ Z.L ∧ ∀ y ∈ Ico u (Γ.s ℓ), glS F n Γ ℓ y ∉ ⋃ j, Vc (K 0) P t j} :=
  by
  have h1 :
    {ℓ | ℓ ∈ Z.L ∧ ∀ y ∈ Ico u (Γ.s ℓ), glS F n Γ ℓ y ∉ ⋃ j, Vc (K 0) P t j} =
      Z.L \
        ⋃ s : { s : ℚ // (0 : ℝ) < s },
          {ℓ |
            ℓ ∈ {ℓ | ℓ ∈ Lv D.XH ∧ (s.val : ℝ) < Γ.s ℓ} ∧
              ∃ y ∈ Icc u s.val, Γ.γ (ℓ, y) ∈ ft F 0 n ⁻¹' ⋃ j, Vc (K 0) P t j} :=
    by
    ext ℓ; constructor
    · rintro ⟨h2, h3⟩
      refine ⟨h2, fun h4 => ?_⟩
      obtain ⟨s, h4, y, hy, h5⟩ := mem_iUnion.1 h4
      exact h3 y ⟨hy.1, hy.2.trans_lt h4.2⟩ h5
    · rintro ⟨h2, h3⟩
      refine ⟨h2, fun y hy h4 => h3 ?_⟩
      obtain ⟨s, h6, h7⟩ := exists_rat_btwn hy.2
      exact
        mem_iUnion.2
          ⟨⟨s, (hu.trans_le hy.1).trans h6⟩, ⟨Z.L_Lv h2, h7⟩, y, ⟨hy.1, h6.le⟩, h4⟩
  rw [h1]
  exact Z.meas_L.diff (.iUnion fun s => Γ.meas_hit (closed_preVc T H) hu s.property)

lemma meas_NTs {r u : ℝ} (hr : 0 < r) (hru : r < u) : MeasurableSet (Z.NTs r u) :=
  by
  have hu0 := hr.trans hru
  have h1 :
    Z.NTs r u =
      Z.L ∩ {ℓ | Z.a ℓ < u} ∩ NearS F n P Γ t r u ∩
        ({ℓ | ℓ ∈ Z.L ∧ ∀ y ∈ Ico u (Γ.s ℓ), glS F n Γ ℓ y ∉ ⋃ j, Vc (K 0) P t j} ∪
          ⋃ q : { q : ℚ × ℚ // u < q.1 ∧ (q.1 : ℝ) < q.2 },
            ({ℓ | ℓ ∈ Lv D.XH ∧ (q.val.1 : ℝ) < Γ.s ℓ} \
                  {ℓ |
                    ℓ ∈ {ℓ | ℓ ∈ Lv D.XH ∧ (q.val.1 : ℝ) < Γ.s ℓ} ∧
                      ∃ y ∈ Icc u q.val.1, Γ.γ (ℓ, y) ∈ ft F 0 n ⁻¹' ⋃ j, Vc (K 0) P t j}) ∩
                NearS F n P Γ t q.val.1 q.val.2 ∩
              ⋃ Y : R.Disk, LiftL Z.Q h Γ t u q.val.1 Y {z | h Y.val.1 - η < z.im}) :=
    by
    ext ℓ; constructor
    · rintro ⟨h2, h3⟩
      refine ⟨h2, h3.imp (fun h4 => ⟨h2.1.1, h4⟩) fun h4 => ?_⟩
      obtain ⟨q, ⟨h6, h7⟩, h8⟩ := mem_iUnion.1 h4
      exact
        mem_iUnion.2
          ⟨q, ⟨⟨⟨Z.L_Lv h2.1.1, q.property.2.trans h7.1.2⟩, fun ⟨_, y, hy, h9⟩ => h6 y hy h9⟩, h7⟩,
            h8⟩
    · rintro ⟨h2, h3⟩
      refine ⟨h2, h3.imp (fun h4 => h4.2) fun h4 => ?_⟩
      obtain ⟨q, ⟨h6, h7⟩, h8⟩ := mem_iUnion.1 h4
      exact mem_iUnion.2 ⟨q, ⟨fun y hy h9 => h6.2 ⟨h6.1, y, hy, h9⟩, h7⟩, h8⟩
  have := countable_disk (R := R)
  rw [h1]
  refine
    ((Z.meas_L.inter (measurableSet_lt Z.meas_a measurable_const)).inter
          (meas_NearS T H hr hu0)).inter
      ((Z.meas_free T H hu0).union
        (.iUnion fun q =>
          (((Γ.meas_lt (hu0.trans q.property.1)).diff
                    (Γ.meas_hit (closed_preVc T H) hu0 (hu0.trans q.property.1))).inter
                (meas_NearS T H (hu0.trans q.property.1)
                    ((hu0.trans q.property.1).trans q.property.2))).inter
            (.iUnion fun Y =>
              meas_LiftL T Z.toCoversS hu0 q.property.1.le Y
                (isOpen_lt continuous_const continuous_im))))

/-- `NTs` finds the segments -/
lemma NTs_spec {r u : ℝ} {ℓ : Fin D.m × ℝ} (h1 : ℓ ∈ Z.NTs r u) :
    ∃ j < Z.N ℓ, r ≤ Z.c ℓ j ∧ Z.c ℓ j < u :=
  by
  obtain ⟨⟨⟨hℓ, hau⟩, hnear⟩, h2⟩ := h1
  have hub := hnear.1.2
  have hℓ' : ℓ ∈ Z.L := hℓ
  have hsuff :
    (∃ j < Z.N ℓ, u ∈ Ioo (Z.c ℓ j) (Z.d ℓ j)) → ∃ j < Z.N ℓ, r ≤ Z.c ℓ j ∧ Z.c ℓ j < u :=
    fun ⟨j, hj, h3⟩ => ⟨j, hj, (Z.lift_low T H hℓ' hj h3 hnear).1, h3.1⟩
  rcases h2 with h2 | h2
  · rcases Z.idx T H hℓ' hau hub (h2 u ⟨le_rfl, hub⟩) with h3 |
      ⟨u', v', Y, ψ, e1, e2, e3, e4, e5, e6, -⟩
    · exact hsuff h3
    · exact absurd e6 (h2 v' ⟨e2.le, e3⟩)
  · obtain ⟨⟨⟨v, s⟩, hq1, hq2⟩, ⟨hfr, hnear'⟩, h3⟩ := mem_iUnion.1 h2
    simp only at hq1 hq2 hfr hnear' h3
    obtain ⟨Y, -, φ, hφ, hφu, hφv⟩ := mem_iUnion.1 h3
    rcases Z.idx T H hℓ' hau hub (hfr u ⟨le_rfl, hq1.le⟩) with h4 |
      ⟨u', v', Y', ψ, e1, e2, e3, e4, e5, e6, e7, e8, e9⟩
    · exact hsuff h4
    exfalso
      -- the lift would be low at both ends
    have hv' : (v : ℝ) < v' := lt_of_not_ge fun h5 => hfr v' ⟨e2.le, h5⟩ e6
    obtain ⟨-, ⟨y, hy, hyE⟩, h5⟩ := hnear
    obtain ⟨-, ⟨y', hy', hyE'⟩, h6⟩ := hnear'
    have h7 : r ≤ u' := hy.1.trans (le_of_not_gt fun h8 => e4 y ⟨h8, hy.2.trans_lt e2⟩ hyE)
    have h8 : v' ≤ s :=
      (le_of_not_gt fun h8 => e4 y' ⟨(e1.trans hq1).trans_le hy'.1, h8⟩ hyE').trans hy'.2
    have low : ∀ z : ℂ, z.im = t → z ∈ S (2 * t) := fun z hz =>
      ⟨by rw [hz]; exact H.pos, by rw [hz]; linarith [H.pos]⟩
    have h9 :=
      (stay Z.g_Q e7 (Icc_subset_Icc le_rfl (e2.le))
          (fun s' hs' => h5 s' ⟨h7.trans hs'.1, hs'.2⟩) ⟨le_rfl, e1.le⟩ ⟨e1.le, le_rfl⟩).2
    rw [Cmp_low T H (low _ e8)] at h9
    have h10 :=
      (stay Z.g_Q e7 (Icc_subset_Icc (e1.le.trans hq1.le) le_rfl)
          (fun s' hs' => h6 s' ⟨hs'.1, hs'.2.trans h8⟩) ⟨hv'.le, le_rfl⟩ ⟨le_rfl, hv'.le⟩).2
    rw [Cmp_low T H (low _ e9)] at h10
    have hsub : Icc u (v : ℝ) ⊆ Icc u' v' := Icc_subset_Icc e1.le hv'.le
    obtain ⟨rfl, m, h11⟩ :=
      lifts_eq T H Z.toCoversS hq1.le hφ
        ⟨e7.cont.mono hsub, fun y hy => e7.mem y (hsub hy), fun y hy => e7.eq y (hsub hy)⟩
        hφu h9
    have h12 := h11 v ⟨hq1.le, le_rfl⟩
    have h13 : (ψ v).im = (φ v).im := by rw [h12]; simp
    have h14 : h Y'.val.1 - η < (φ v).im := hφv
    linarith [h10.2, H.le_η, H.η_le, H.pos, H.thin.lt Y'.val.1]

/-- and it finds all of them -/
lemma NTs_exists {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Z.L) {i : ℕ} (hi : i < Z.N ℓ) {q w : ℝ}
    (hq : q < Z.c ℓ i) (hw : Z.c ℓ i < w) :
    ∃ r u : ℚ, q < r ∧ (0 : ℝ) < r ∧ (r : ℝ) < u ∧ (u : ℝ) < w ∧ ℓ ∈ Z.NTs r u :=
  by
  obtain ⟨r, u, h1, h2, h3, h4, h5, h6, h7, h8⟩ := Z.start_rat T H hℓ hi hq hw
  have hau : Z.a ℓ < u := (Z.le_c hℓ i hi).trans_lt h4
  refine ⟨r, u, h1, h2, h3.trans h4, h6, ⟨⟨hℓ, hau⟩, h8⟩, ?_⟩
  by_cases h9 : i + 1 < Z.N ℓ
  · right
    obtain ⟨v, s, e1, e2, e3, e4, e5, e6, e7⟩ :=
      Z.end_rat T H hℓ hi h9 h5 (isOpen_lt continuous_const continuous_im)
        (show Z.lift ℓ i (Z.d ℓ i) ∈ {z : ℂ | h (Z.src ℓ i).val.1 - η < z.im} from
          Z.lift_end ℓ hℓ i h9)
    have hJ : Icc (u : ℝ) v ⊆ Z.J ℓ i := fun y hy =>
      (Z.J_sub ℓ hℓ i hi).1 ⟨h4.le.trans hy.1, hy.2.trans_lt e3⟩
    have hL := Z.lift_on ℓ hℓ i hi
    exact
      mem_iUnion.2
        ⟨⟨(v, s), e1, e4⟩,
          ⟨fun y hy => Z.freeE H hℓ hi ⟨h4.trans_le hy.1, hy.2.trans_lt e3⟩, e7⟩,
          mem_iUnion.2
            ⟨Z.src ℓ i, ⟨Z.L_Lv hℓ, (e4.trans e5)⟩, Z.lift ℓ i,
              ⟨hL.cont.mono hJ, fun y hy => hL.mem y (hJ hy), fun y hy => hL.eq y (hJ hy)⟩,
              (Z.lift_low T H hℓ hi ⟨h4, h5⟩ h8).2, e6⟩⟩
  · left
    intro y hy h12
    rw [← Z.d_last ℓ hℓ i (by omega)] at hy
    exact Z.freeE H hℓ hi ⟨h4.trans_le hy.1, hy.2⟩ h12

/-- **The starts of the segments are measurable.** -/
theorem meas_c (i : ℕ) (w : ℝ) : MeasurableSet {ℓ | ℓ ∈ Z.L ∧ i < Z.N ℓ ∧ Z.c ℓ i < w} := by
  induction i generalizing w with
  |
    zero =>
    have : {ℓ | ℓ ∈ Z.L ∧ 0 < Z.N ℓ ∧ Z.c ℓ 0 < w} = Z.L ∩ {ℓ | Z.a ℓ < w} :=
      by
      ext ℓ; constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by rwa [Z.c_zero ℓ h1] at h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨h1, Z.N_pos ℓ h1, by rw [Z.c_zero ℓ h1]; exact h3⟩
    rw [this]; exact Z.meas_L.inter (measurableSet_lt Z.meas_a measurable_const)
  | succ i
    ih =>
    have :
      {ℓ | ℓ ∈ Z.L ∧ i + 1 < Z.N ℓ ∧ Z.c ℓ (i + 1) < w} =
        ⋃ q : { q : ℚ × ℚ // (0 : ℝ) < q.1 ∧ (q.1 : ℝ) < q.2 ∧ (q.2 : ℝ) < w },
          {ℓ | ℓ ∈ Z.L ∧ i < Z.N ℓ ∧ Z.c ℓ i < q.val.1} ∩ Z.NTs q.val.1 q.val.2 :=
      by
      ext ℓ; constructor
      · rintro ⟨h1, h2, h3⟩
        obtain ⟨r, u, e1, e2, e3, e4, e6⟩ :=
          Z.NTs_exists T H h1 h2 (Z.c_mono h1 (Nat.lt_succ_self i) h2).2 h3
        exact mem_iUnion.2 ⟨⟨(r, u), e2, e3, e4⟩, ⟨h1, by omega, e1⟩, e6⟩
      · intro h1
        obtain ⟨⟨⟨r, u⟩, e2, e3, e4⟩, ⟨h1, h2, h3⟩, h4⟩ := mem_iUnion.1 h1
        obtain ⟨j, hj, h5, h6⟩ := Z.NTs_spec T H h4
        simp only at h3 h5 h6 e4
        have h7 : i < j := by
          by_contra h7
          rcases (not_lt.1 h7).lt_or_eq with h8 | h8
          · linarith [(Z.c_mono h1 h8 h2).2]
          · subst h8; linarith
        refine ⟨h1, by omega, ?_⟩
        rcases (show i + 1 ≤ j from h7).lt_or_eq with h8 | h8
        · linarith [(Z.c_mono h1 h8 hj).2]
        · rw [h8]; linarith
    rw [this]; exact .iUnion fun q => (ih _).inter (Z.meas_NTs T H q.property.1 q.property.2.1)

/-- **So is their number.** -/
theorem meas_N (i : ℕ) : MeasurableSet {ℓ | ℓ ∈ Z.L ∧ i < Z.N ℓ} :=
  by
  have : {ℓ | ℓ ∈ Z.L ∧ i < Z.N ℓ} = {ℓ | ℓ ∈ Z.L ∧ i < Z.N ℓ ∧ Z.c ℓ i < 1} := by
    ext ℓ; exact
      ⟨fun h1 => ⟨h1.1, h1.2, (Z.c_mem h1.1 h1.2).2.trans_le (Γ.s_mem ℓ (Z.L_Lv h1.1)).2⟩,
        fun h1 => ⟨h1.1, h1.2.1⟩⟩
  rw [this]; exact Z.meas_c T H i 1

/-- **And their ends.** -/
theorem meas_d (i : ℕ) (w : ℝ) : MeasurableSet {ℓ | ℓ ∈ Z.L ∧ i < Z.N ℓ ∧ w < Z.d ℓ i} :=
  by
  have :
    {ℓ | ℓ ∈ Z.L ∧ i < Z.N ℓ ∧ w < Z.d ℓ i} =
      ⋃ v : { v : ℚ // w < v ∧ (0 : ℝ) < v },
        (({ℓ | ℓ ∈ Z.L ∧ i < Z.N ℓ ∧ Z.c ℓ i < v.val} ∩
            {ℓ | ℓ ∈ Lv D.XH ∧ (v.val : ℝ) < Γ.s ℓ}) \
          ⋃ u : { u : ℚ // (0 : ℝ) < u },
            {ℓ | ℓ ∈ Z.L ∧ i < Z.N ℓ ∧ Z.c ℓ i < u.val} ∩
              {ℓ |
                ℓ ∈ {ℓ | ℓ ∈ Lv D.XH ∧ (v.val : ℝ) < Γ.s ℓ} ∧
                  ∃ y ∈ Icc (u.val : ℝ) v.val,
                    Γ.γ (ℓ, y) ∈ ft F 0 n ⁻¹' ⋃ j, Vc (K 0) P t j}) :=
    by
    ext ℓ
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨v, h4, h5⟩ :=
        exists_rat_btwn (show max w (Z.c ℓ i) < Z.d ℓ i from max_lt h3 (Z.c_lt_d ℓ h1 i h2))
      rw [max_lt_iff] at h4
      refine
        mem_iUnion.2
          ⟨⟨v, h4.1, (Z.c_mem h1 h2).1.trans h4.2⟩,
            ⟨⟨h1, h2, h4.2⟩, Z.L_Lv h1, h5.trans_le (Z.d_le h1 h2)⟩, fun h6 => ?_⟩
      obtain ⟨u, ⟨-, -, h7⟩, -, y, hy, h8⟩ := mem_iUnion.1 h6
      exact Z.freeE H h1 h2 ⟨h7.trans_le hy.1, hy.2.trans_lt h5⟩ h8
    · intro h0
      obtain ⟨⟨v, h4, h5⟩, ⟨⟨h1, h2, h3⟩, h6⟩, h7⟩ := mem_iUnion.1 h0
      refine ⟨h1, h2, h4.trans_le (le_of_not_gt fun h8 => ?_)⟩
      have h6' : (v : ℝ) < Γ.s ℓ :=
        h6.2
          -- then `d` is in a passage
      have h9 : i + 1 < Z.N ℓ := by
        by_contra h10
        linarith [Z.d_last ℓ h1 i (by omega)]
      obtain ⟨u, h10, h11⟩ := exists_rat_btwn (Z.c_lt_d ℓ h1 i h2)
      exact
        h7
          (mem_iUnion.2
            ⟨⟨u, (Z.c_mem h1 h2).1.trans h10⟩, ⟨h1, h2, h10⟩, h6, _, ⟨h11.le, h8.le⟩,
              (on_iff H _).1 ⟨_, Z.tgt_mem ℓ h1 i h9⟩⟩)
  rw [this]
  exact
    .iUnion fun v =>
      ((Z.meas_c T H i _).inter (Γ.meas_lt v.property.2)).diff
        (.iUnion fun u =>
          (Z.meas_c T H i _).inter (Γ.meas_hit (closed_preVc T H) u.property v.property.2))

/-! ## The classes -/

omit [NeZero p] in
lemma isOpen_Pre (i : ZMod p) : IsOpen (Pre h (K 0) P t i) := by
  have h1 : Pre h (K 0) P t i = S (h i) ∩ P i ⁻¹' ⋃ j, Vt (K 0) P (2 * t) j := by ext z; simp [Pre]
  rw [h1]; exact (T.cov i).holo.continuousOn.isOpen_inter_preimage (isOpen_S _) (open_Vt T H)

omit [NeZero p] in
lemma isOpen_orb (k : ℕ) (i : ZMod p) (z : ℂ) : IsOpen (orb k (Cmp h (K 0) P t i z)) :=
  by
  have h1 :
    orb k (Cmp h (K 0) P t i z) =
      ⋃ m : ℤ, (fun w : ℂ => w + k * m) ⁻¹' Cmp h (K 0) P t i z :=
    by ext w; simp [orb]
  rw [h1];
  exact
    isOpen_iUnion fun m => ((isOpen_Pre T H i).connectedComponentIn).preimage (by fun_prop)

omit [NeZero p] H in
/-- orbits of components are equal or disjoint -/
lemma orb_eq {k : ℕ} {i : ZMod p} {z w : ℂ} (hw : w ∈ orb k (Cmp h (K 0) P t i z)) :
    w ∈ Pre h (K 0) P t i ∧ orb k (Cmp h (K 0) P t i w) = orb k (Cmp h (K 0) P t i z) :=
  by
  obtain ⟨m, h1⟩ := hw
  have h2 := connectedComponentIn_eq h1
  have h3 : w + k * m ∈ Pre h (K 0) P t i := connectedComponentIn_subset _ _ h1
  have hw' : w ∈ Pre h (K 0) P t i := by have := Pre_add T h3 (-(k * m)); push_cast at this; simpa
      using this
  refine ⟨hw', ?_⟩
  change
    orb k (connectedComponentIn (Pre h (K 0) P t i) w) =
      orb k (connectedComponentIn (Pre h (K 0) P t i) z)
  rw [h2]
  ext v; constructor
  · rintro ⟨l, hl⟩
    refine ⟨l + m, ?_⟩
    have h4 := Cmp_add_sub T hw' (k * m) hl
    have e1 : w + ((k * m : ℤ) : ℂ) = w + k * m := by push_cast; rfl
    have e2 : v + k * l + ((k * m : ℤ) : ℂ) = v + k * ((l + m : ℤ) : ℂ) := by
      push_cast
      ring
    rwa [e1, e2] at h4
  · rintro ⟨l, hl⟩
    refine ⟨l - m, ?_⟩
    have h4 := Cmp_add_sub T h3 (-(k * m)) hl
    have e1 : w + k * m + ((-(k * m) : ℤ) : ℂ) = w := by push_cast; ring
    have e2 : v + k * l + ((-(k * m) : ℤ) : ℂ) = v + k * ((l - m : ℤ) : ℂ) := by push_cast; ring
    rwa [e1, e2] at h4

lemma src_low {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Z.L) {i : ℕ} (hi : i < Z.N ℓ) {r u : ℝ}
    (hu : u ∈ Ioo (Z.c ℓ i) (Z.d ℓ i)) (h1 : ℓ ∈ NearS F n P Γ t r u) :
    Γ.γ (ℓ, u) ∈ (Z.src ℓ i).val.2 :=
  by
  have h2 := (Z.lift_low T H hℓ hi hu h1).2
  have h3 : Z.Q (Z.src ℓ i) (Z.lift ℓ i u) ∈ Z.Q (Z.src ℓ i) '' S (2 * t) := ⟨_, h2, rfl⟩
  rw [Z.low _ (2 * t) (by linarith [H.pos]) (by linarith [H.le_η, H.η_le, H.pos]),
    (Z.lift_on ℓ hℓ i hi).eq u ((Z.J_sub ℓ hℓ i hi).1 ⟨hu.1.le, hu.2⟩)] at h3
  exact h3.1.1

lemma meas_src (i : ℕ) (Y : R.Disk) :
    MeasurableSet {ℓ | ℓ ∈ Z.L ∧ i < Z.N ℓ ∧ Z.src ℓ i = Y} :=
  by
  have hY : IsOpen Y.val.2 := disk_open Y
  have :
    {ℓ | ℓ ∈ Z.L ∧ i < Z.N ℓ ∧ Z.src ℓ i = Y} =
      ⋃ q : { q : ℚ × ℚ // (0 : ℝ) < q.1 ∧ (0 : ℝ) < q.2 },
        (({ℓ | ℓ ∈ Z.L ∧ i < Z.N ℓ ∧ Z.c ℓ i < q.val.2} ∩
              {ℓ | ℓ ∈ Z.L ∧ i < Z.N ℓ ∧ (q.val.2 : ℝ) < Z.d ℓ i} ∩
            NearS F n P Γ t q.val.1 q.val.2) \
          {ℓ |
            ℓ ∈ {ℓ | ℓ ∈ Lv D.XH ∧ (q.val.2 : ℝ) < Γ.s ℓ} ∧
              ∃ y ∈ Icc (q.val.2 : ℝ) q.val.2, Γ.γ (ℓ, y) ∈ Y.val.2ᶜ}) :=
    by
    ext ℓ
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨r, u, -, e2, e3, e4, e5, -, e7, e8⟩ :=
        Z.start_rat T H h1 h2 (sub_one_lt _) (lt_add_one _)
      refine
        mem_iUnion.2
          ⟨⟨(r, u), e2, (Z.c_mem h1 h2).1.trans e4⟩, ⟨⟨⟨h1, h2, e4⟩, h1, h2, e5⟩, e8⟩,
            fun ⟨_, y, hy, h4⟩ => h4 ?_⟩
      obtain rfl : y = u := le_antisymm hy.2 hy.1
      rw [← h3]; exact Z.src_low T H h1 h2 ⟨e4, e5⟩ e8
    · intro h0
      obtain ⟨⟨⟨r, u⟩, e1, e2⟩, ⟨⟨⟨h1, h2, h3⟩, -, -, h4⟩, h5⟩, h6⟩ := mem_iUnion.1 h0
      exact
        ⟨h1, h2,
          disk_unique (Z.src_low T H h1 h2 ⟨h3, h4⟩ h5)
            (by_contra fun h7 => h6 ⟨⟨Z.L_Lv h1, h5.1.2⟩, u, ⟨le_rfl, le_rfl⟩, h7⟩)⟩
  rw [this]
  exact
    .iUnion fun q =>
      (((Z.meas_c T H i _).inter (Z.meas_d T H i _)).inter
            (meas_NearS T H q.property.1 q.property.2)).diff
        (Γ.meas_hit hY.isClosed_compl q.property.2 q.property.2)

/-- the leaves with a given class, found by the lift between two rational heights -/
lemma cls_mp {i : ℕ} {Y : R.Disk} {z : ℂ} {ℓ : Fin D.m × ℝ} (h1 : ℓ ∈ Z.L) (h2 : i < Z.N ℓ)
    (h3 : Z.cls ℓ i = (Y, some (orb (Z.k Y) (Cmp h (K 0) P t Y.val.1 z)))) :
    ∃ r u v s : ℚ,
      (0 : ℝ) < r ∧
        (0 : ℝ) < u ∧
          (u : ℝ) < v ∧
            (v : ℝ) < s ∧
              Z.c ℓ i < u ∧
                (v : ℝ) < Z.d ℓ i ∧
                  ℓ ∈ NearS F n P Γ t r u ∧
                    ℓ ∈ NearS F n P Γ t v s ∧
                      ℓ ∈ LiftL Z.Q h Γ t u v Y (orb (Z.k Y) (Cmp h (K 0) P t Y.val.1 z)) :=
  by
  have hY : Z.src ℓ i = Y := congrArg Prod.fst h3
  have h4 := congrArg Prod.snd h3
  subst hY
  simp only [cls] at h4
  split_ifs at h4 with h5
  have h6 :
    Z.lift ℓ i (Z.d ℓ i) ∈ orb (Z.k (Z.src ℓ i)) (Cmp h (K 0) P t (Z.src ℓ i).val.1 z) := by
    rw [← Option.some.inj h4];
    exact ⟨0, by simpa using mem_connectedComponentIn (Z.end_Pre H h1 h5)⟩
  obtain ⟨r, u, -, e2, e3, e4, e5, -, e7, e8⟩ :=
    Z.start_rat T H h1 h2 (sub_one_lt _) (lt_add_one _)
  obtain ⟨v, s, f1, f2, f3, f4, f5, f6, f7⟩ :=
    Z.end_rat T H h1 h2 h5 e5 (isOpen_orb T H _ _ _) h6
  have hJ : Icc (u : ℝ) v ⊆ Z.J ℓ i := fun y hy =>
    (Z.J_sub ℓ h1 i h2).1 ⟨e4.le.trans hy.1, hy.2.trans_lt f3⟩
  have hL := Z.lift_on ℓ h1 i h2
  exact
    ⟨r, u, v, s, e2, (Z.c_mem h1 h2).1.trans e4, f1, f4, e4, f3, e8, f7,
      ⟨Z.L_Lv h1, f4.trans f5⟩, Z.lift ℓ i,
      ⟨hL.cont.mono hJ, fun y hy => hL.mem y (hJ hy), fun y hy => hL.eq y (hJ hy)⟩,
      (Z.lift_low T H h1 h2 ⟨e4, e5⟩ e8).2, f6⟩

lemma cls_mpr {i : ℕ} {Y : R.Disk} {z : ℂ} {ℓ : Fin D.m × ℝ} (h1 : ℓ ∈ Z.L) (h2 : i < Z.N ℓ)
    {r u v s : ℝ} (e3 : u < v) (h3 : Z.c ℓ i < u) (h4 : v < Z.d ℓ i) (h5 : ℓ ∈ NearS F n P Γ t r u)
    (h6 : ℓ ∈ NearS F n P Γ t v s) (h0 : ℓ ∈ LiftL Z.Q h Γ t u v Y (orb (Z.k Y) (Cmp h (K 0)
        P t Y.val.1 z))) : Z.cls ℓ i = (Y, some (orb (Z.k Y) (Cmp h (K 0) P t Y.val.1 z))) := by
  obtain ⟨-, φ, hφ, h7, h8⟩ := h0
  have h9 := (Z.lift_low T H h1 h2 ⟨h3, e3.trans h4⟩ h5).2
  obtain ⟨h10, h11⟩ := Z.lift_top H h1 h2 ⟨h3.trans e3, h4⟩ h6
  have hJ : Icc u v ⊆ Z.J ℓ i := fun y hy => (Z.J_sub ℓ h1 i h2).1 ⟨h3.le.trans hy.1,
      hy.2.trans_lt h4⟩
  have hL := Z.lift_on ℓ h1 i h2
  obtain ⟨h12, m, h13⟩ := lifts_eq T H Z.toCoversS e3.le hφ ⟨hL.cont.mono hJ, fun y hy => hL.mem y
      (hJ hy), fun y hy => hL.eq y (hJ hy)⟩ h7 h9
  have h14 := h13 v ⟨e3.le, le_rfl⟩
  subst h12
  -- both orbits contain the point over `v`
  have h15 : Z.lift ℓ i v ∈ orb (Z.k (Z.src ℓ i)) (Cmp h (K 0) P t (Z.src ℓ i).val.1 z) := by
    obtain ⟨l, hl⟩ := h8
    refine ⟨l - m, ?_⟩
    have : Z.lift ℓ i v + Z.k (Z.src ℓ i) * ((l - m : ℤ) : ℂ) = φ v + Z.k (Z.src ℓ i) * l :=
        by rw [h14]; push_cast; ring
    rw [this]; exact hl
  have h16 : Z.lift ℓ i v ∈ orb (Z.k (Z.src ℓ i)) (Cmp h (K 0) P t (Z.src ℓ i).val.1 (Z.lift ℓ i
      (Z.d ℓ i))) := ⟨0, by simpa using h11⟩
  have h17 := (orb_eq T h15).2.symm.trans (orb_eq T h16).2
  rw [cls, ite_eq_left h10, h17]

lemma meas_cls_some (i : ℕ) (Y : R.Disk) (z : ℂ) :
    MeasurableSet
      {ℓ |
        ℓ ∈ Z.L ∧
          i < Z.N ℓ ∧ Z.cls ℓ i = (Y, some (orb (Z.k Y) (Cmp h (K 0) P t Y.val.1 z)))} :=
  by
  have :
    {ℓ |
        ℓ ∈ Z.L ∧
          i < Z.N ℓ ∧ Z.cls ℓ i = (Y, some (orb (Z.k Y) (Cmp h (K 0) P t Y.val.1 z)))} =
      ⋃ q :
        { q : (ℚ × ℚ) × (ℚ × ℚ) //
          (0 : ℝ) < q.1.1 ∧ (0 : ℝ) < q.1.2 ∧ (q.1.2 : ℝ) < q.2.1 ∧ (q.2.1 : ℝ) < q.2.2 },
        {ℓ | ℓ ∈ Z.L ∧ i < Z.N ℓ ∧ Z.c ℓ i < q.val.1.2} ∩
                {ℓ | ℓ ∈ Z.L ∧ i < Z.N ℓ ∧ (q.val.2.1 : ℝ) < Z.d ℓ i} ∩
              NearS F n P Γ t q.val.1.1 q.val.1.2 ∩
            NearS F n P Γ t q.val.2.1 q.val.2.2 ∩
          LiftL Z.Q h Γ t q.val.1.2 q.val.2.1 Y (orb (Z.k Y) (Cmp h (K 0) P t Y.val.1 z)) :=
    by
    ext ℓ
    constructor
    · rintro ⟨h1, h2, h3⟩
      obtain ⟨r, u, v, s, e1, e2, e3, e4, e6, e7, e8, e9, e10⟩ := Z.cls_mp T H h1 h2 h3
      exact
        mem_iUnion.2
          ⟨⟨((r, u), (v, s)), e1, e2, e3, e4⟩, ⟨⟨⟨⟨h1, h2, e6⟩, h1, h2, e7⟩, e8⟩, e9⟩, e10⟩
    · intro h0
      obtain
        ⟨⟨⟨⟨r, u⟩, ⟨v, s⟩⟩, e1, e2, e3, e4⟩, ⟨⟨⟨⟨h1, h2, h3⟩, -, -, h4⟩, h5⟩, h6⟩, h7⟩ :=
        mem_iUnion.1 h0
      exact ⟨h1, h2, Z.cls_mpr T H h1 h2 e3 h3 h4 h5 h6 h7⟩
  rw [this]
  exact
    .iUnion fun q =>
      ((((Z.meas_c T H i _).inter (Z.meas_d T H i _)).inter
                (meas_NearS T H q.property.1 q.property.2.1)).inter
            (meas_NearS T H (q.property.2.1.trans q.property.2.2.1)
              ((q.property.2.1.trans q.property.2.2.1).trans q.property.2.2.2))).inter
        (meas_LiftL T Z.toCoversS q.property.2.1 q.property.2.2.1.le Y (isOpen_orb T H _ _ _))

omit [NeZero p] in
/-- there are countably many components -/
lemma countable_comps (i : ZMod p) :
    {C : Set ℂ | ∃ z ∈ Pre h (K 0) P t i, C = Cmp h (K 0) P t i z}.Countable :=
  by
  refine Set.PairwiseDisjoint.countable_of_isOpen (s := id) ?_ ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ hne
    refine disjoint_left.2 fun v h1 h2 => hne ?_
    exact (connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm
  · rintro _ ⟨z, hz, rfl⟩; exact (isOpen_Pre T H i).connectedComponentIn
  · rintro _ ⟨z, hz, rfl⟩; exact ⟨z, mem_connectedComponentIn hz⟩

/--
**Every condition on the class of the `i`-th segment is measurable.** The classes that occur form
a countable set.
-/
theorem meas_cls (i : ℕ) (A : Set (R.Disk × Option (Set ℂ))) :
    MeasurableSet {ℓ | ℓ ∈ Z.L ∧ i < Z.N ℓ ∧ Z.cls ℓ i ∈ A} :=
  by
  classical
  have := countable_disk (R := R)
  have hc := fun Y : R.Disk => (countable_comps T H Y.val.1).to_subtype
  let G :
    (Y : R.Disk) →
      {C : Set ℂ | ∃ z ∈ Pre h (K 0) P t Y.val.1, C = Cmp h (K 0) P t Y.val.1 z} →
        Set (Fin D.m × ℝ) :=
    fun Y C => {ℓ | ℓ ∈ Z.L ∧ i < Z.N ℓ ∧ Z.cls ℓ i = (Y, some (orb (Z.k Y) C.val))}
  have hG : ∀ Y C, MeasurableSet (G Y C) := by
    rintro Y ⟨_, z, hz, rfl⟩; exact Z.meas_cls_some T H i Y z
  have hval :
    ∀ ℓ ∈ Z.L,
      i < Z.N ℓ →
        (∃ C :
            {C : Set ℂ |
              ∃ z ∈ Pre h (K 0) P t (Z.src ℓ i).val.1, C = Cmp h (K 0) P t (Z.src ℓ i).val.1 z},
            Z.cls ℓ i = (Z.src ℓ i, some (orb (Z.k (Z.src ℓ i)) C.val))) ∨
          Z.cls ℓ i = (Z.src ℓ i, none) :=
    by
    intro ℓ h1 h2
    by_cases h4 : i + 1 < Z.N ℓ
    · exact .inl ⟨⟨_, _, Z.end_Pre H h1 h4, rfl⟩, by rw [cls, ite_eq_left h4]⟩
    · right; rw [cls, ite_eq_right h4]
  have key :
    {ℓ | ℓ ∈ Z.L ∧ i < Z.N ℓ ∧ Z.cls ℓ i ∈ A} =
      ⋃ Y : R.Disk,
        ((⋃ C :
            { C : {C : Set ℂ | ∃ z ∈ Pre h (K 0) P t Y.val.1, C = Cmp h (K 0) P t Y.val.1 z} //
              (Y, some (orb (Z.k Y) C.val)) ∈ A },
            G Y C.val) ∪
          if (Y, none) ∈ A then {ℓ | ℓ ∈ Z.L ∧ i < Z.N ℓ ∧ Z.src ℓ i = Y} \ ⋃ C, G Y C
          else ∅) :=
    by
    ext ℓ; constructor
    · rintro ⟨h1, h2, h3⟩
      refine mem_iUnion.2 ⟨Z.src ℓ i, ?_⟩
      rcases hval ℓ h1 h2 with ⟨C, h4⟩ | h4
      · exact .inl (mem_iUnion.2 ⟨⟨C, h4 ▸ h3⟩, h1, h2, h4⟩)
      · right
        rw [ite_eq_left (h4 ▸ h3)]
        refine ⟨⟨h1, h2, rfl⟩, fun h5 => ?_⟩
        obtain ⟨C, -, -, h6⟩ := mem_iUnion.1 h5
        rw [h4] at h6; exact absurd (congrArg Prod.snd h6) (by simp)
    · intro h0
      obtain ⟨Y, h0 | h0⟩ := mem_iUnion.1 h0
      · obtain ⟨⟨C, hC⟩, h1, h2, h3⟩ := mem_iUnion.1 h0
        exact ⟨h1, h2, h3 ▸ hC⟩
      · split_ifs at h0 with h5
        · obtain ⟨⟨h1, h2, rfl⟩, h3⟩ := h0
          refine ⟨h1, h2, ?_⟩
          rcases hval ℓ h1 h2 with ⟨C, h4⟩ | h4
          · exact
              absurd (show ℓ ∈ ⋃ C, G (Z.src ℓ i) C from mem_iUnion.2 ⟨C, h1, h2, h4⟩) h3
          · rw [h4]; exact h5
        · exact absurd h0 (notMem_empty _)
  rw [key]
  refine .iUnion fun Y => .union (.iUnion fun C => hG _ _) ?_
  split_ifs
  · exact (Z.meas_src T H i Y).diff (.iUnion fun C => hG _ _)
  · exact .empty

end EscData
end MLC.Ct
