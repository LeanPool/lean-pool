/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.AlignCutD
public import LeanPool.MandelbrotLocalConnectivity.AlignCutE
public import LeanPool.MandelbrotLocalConnectivity.AlignActualB

/-!
# The fields `cut` and `whole` of `AmpFinal.Align` for actual maps

[Jas26a, paragraph after Lemma 2.6, Section 3.3, first half of the proof of Lemma 4.1].

`cut_run`: for all times `s ≤ t`, the class of a non-trivial time-`s` segment is, up to homotopy
in `ℂ \ P^{-s}(D)`, the concatenation of the classes of the non-trivial time-`t` segments in it,
through the
closed Jordan domains `P^{-t}(D) \ P^{-s}(D)`. `cutH` (`t = s + 1`) and `wholePos` (`s = 0`) are
the two fields. `wholePos` takes the case `t = 0` (`Act.Whole0`) as a hypothesis.

Hypotheses: `Pseudo.DiskChart`, `AlignM.Malnormal` (both ACCEPTED, see their docstrings).

Difference from the paper: the paper fills the disks and changes the homeomorphism inside them.
Here the time-`s` segment is pushed off the holes of time `t`, inside the thin smoothed disks; the
pushed path has the
same class at the times `s` and `t` (`AlignM.Mk.fill_all`), and at time `t` it is read piece by
piece (`AlignCut.Two.core`).
-/

@[expose] public section

open Set Filter Topology Complex Metric unitInterval

noncomputable section
namespace MLC.AlignCut
open MLC.Surf MLC.AmpFinal MLC.AlignActual

variable {hS : Annul.Schoenflies} {hBJ : AlignM.BasinJordan} {Cerr : ℝ}
  {Full : CanonPred Cerr} (X : Act hS hBJ Cerr Full)

/-- the class of a run at time `t` -/
def rp (t : ℕ) (ℓ : X.B.Leaf) (r : ℕ × ℕ) : C(I, ℂ) :=
  rep (X.kk (8 * X.p) t) (AlignM.DT X.a X.p t) (run X.Z ℓ.val r.1 r.2)

open scoped Classical in
/-- the non-trivial runs at time `t` whose first segment is one of `i, …, J` -/
def np (t : ℕ) (ℓ : X.B.Leaf) (i J : ℕ) : List (ℕ × ℕ) :=
  (pl X.Z (Ct X.R t) ℓ.val i J).filter fun r =>
    ¬AlignM.OTriv (X.F^[8 * X.p] ⁻¹' X.U) (Tn X.F (KK X.K X.p) t) (run X.Z ℓ.val r.1 r.2)

lemma rp_rd (hDC : Pseudo.DiskChart) {t : ℕ} (ht : t ≤ 8 * X.p) {ℓ : X.B.Leaf}
    (hℓ : Hor X.B ℓ) {r : ℕ × ℕ} (hr : r ∈ runs X.Z (Ct X.R t) ℓ.val) :
    AlignM.Rd (X.kk (8 * X.p) t) (AlignM.DT X.a X.p t) (run X.Z ℓ.val r.1 r.2) (rp X t ℓ r) :=
  by
  obtain ⟨h1, h2⟩ := X.Z.run_path X.T X.H hDC ℓ.property (X.hor_some hℓ) ht hr
  exact Act.rep_spec (AlignM.Rd.exists_ (X.hmk.idn (8 * X.p) le_rfl t ht) (X.lands t) h1 h2)

/-- **A time-`s` segment is the concatenation of the time-`t` segments in it**, for `s ≤ t`. -/
theorem cut_run (hDC : Pseudo.DiskChart) (hM : AlignM.Malnormal) {s t : ℕ} (hs : s ≤ t)
    (ht : t ≤ 8 * X.p) {ℓ : X.B.Leaf} (hℓ : Hor X.B ℓ) {j : ℕ} (hj : j < X.tl s ℓ) :
    ∃ b, Conc (X.M.Dl t \ X.M.Dl s) ((np X t ℓ (nrun X.Z s ℓ.val j).1 (nrun X.Z s ℓ.val j).2).map
        fun
        r => AlignM.inc.comp (rp X t ℓ r)) b ∧ Hom (X.M.Fl s) b (X.ts s ℓ j) := by
  classical
  set r := nrun X.Z s ℓ.val j with hr
  have hsn := hs.trans ht
  have hr1 := nrun_runs X.Z hj
  have hr2 := nrun_not_triv X.Z hj
  rw [← hr] at hr1 hr2
  have hst : Ct X.R s ⊆ Ct X.R t := fun Y ⟨y, h1, h2⟩ => ⟨y, h1, tn_mono X.R hs h2⟩
  obtain ⟨b1, b2, b3⟩ := X.Z.mem_runs.1 hr1
  obtain ⟨a1, a2, a3, a4⟩ := X.Z.rend_spec (Ct X.R s) b1
  rw [← b3] at a1 a2 a3 a4
  have hlast : ∃ Y ∈ Ct X.R s, X.Z.tgt ℓ.val (X.Z.N ℓ.val - 1) = some Y := by
    obtain ⟨Y, hY⟩ := Option.isSome_iff_exists.1 (X.hor_some hℓ)
    obtain ⟨i, rfl⟩ := X.Z.tgt_last ℓ.property hY
    exact ⟨_, prim_Ct X.R X.hn s i, hY⟩
  obtain ⟨Y₂, c1, c2⟩ := X.Z.run_end ℓ.property hlast hr1
  have Φ := fam X.T X.H hDC hs ht
  have hold := fun h => (new_iff (P := fun i => X.P i.val) hsn (X.Z.src ℓ.val r.1) (r :=
      2 * X.τ)).1 h b2
  have C := chain X.T X.H X.Z ℓ.property hDC hs ht a2 c2 c1 (a3.imp_right fun h => hst h)
      _ r.1 rfl a1 (hst b2) a4
  -- a run that is not cut is not trivial at time `t`
  have hone : ∀ γ, (pl X.Z (Ct X.R t) ℓ.val r.1 r.2).map (fun r => run X.Z ℓ.val r.1 r.2) = [γ]
      → ¬ AlignM.OTriv (X.F^[8 * X.p] ⁻¹' X.U) (Tn X.F (KK X.K X.p) t) γ := fun γ hγ htr => by
    obtain ⟨d1, d2, d3, d4⟩ := X.Z.rend_spec (Ct X.R t) b1
    have hjJ : rend X.Z (Ct X.R t) ℓ.val r.1 ≤ r.2 := by
      by_contra h1
      rcases a3 with h2 | h2
      · omega
      · exact d4 r.2 a1 (by omega) (hst h2)
    rw [pl_cons X.Z (Ct X.R t) d1 hjJ (hst b2) d4, List.map_cons, List.cons.injEq] at hγ
    obtain ⟨rfl, h2⟩ := hγ
    have h3 : rend X.Z (Ct X.R t) ℓ.val r.1 = r.2 := by
      by_contra h3
      have h4 : rend X.Z (Ct X.R t) ℓ.val r.1 + 1 ∈ (List.Ico (rend X.Z (Ct X.R t) ℓ.val r.1 + 1)
          (r.2 + 1)).filter fun i => X.Z.src ℓ.val i ∈ Ct X.R t :=
        List.mem_filter.2 ⟨List.Ico.mem.2 ⟨le_rfl, by omega⟩, by simpa using d3.resolve_left (by
            omega)⟩
      rw [List.map_eq_nil_iff, List.map_eq_nil_iff] at h2
      rw [h2] at h4; exact absurd h4 (by simp)
    simp only [h3] at htr d4
    have hp := run_e X.T X.H X.Z ℓ.property ht a1 a2 c2 d4
    refine hr2 (Φ.triv_old (i := X.Z.src ℓ.val r.1) (j := Y₂) hold ?_ htr)
    unfold Pth; rwa [Od_inter ht (hst b2), Od_inter ht (hst c1)]
  have hpl : ∀ r' ∈ np X t ℓ r.1 r.2, r' ∈ runs X.Z (Ct X.R t) ℓ.val := fun r' hr' => pl_sub X.Z _
      a2 _ (List.mem_filter.1 hr').1
  have hxs : List.Forall₂ (AlignM.Rd (X.kk (8 * X.p) t) (AlignM.DT X.a X.p t)) (nt (X.F^[8 * X.p]
      ⁻¹' X.U) (Tn X.F (KK X.K X.p) t) ((pl X.Z (Ct X.R t) ℓ.val r.1 r.2).map fun r => run X.Z ℓ.val
      r.1 r.2))
      ((np X t ℓ r.1 r.2).map (rp X t ℓ)) := by
    unfold nt
    rw [List.filter_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact List.forall₂_same.2 fun r' hr' => rp_rd X hDC ht hℓ (hpl r' hr')
  obtain ⟨b, e1, e2⟩ := mk_core X.hmk X.sides hS hBJ X.Mo hM X.two_le le_rfl hs ht Φ (thin X.T X.H
      hDC X.Z.toCovers ht) C hold hone hxs (rp_rd X hDC hsn hℓ hr1)
  refine ⟨AlignM.inc.comp b, ?_, AlignM.hom_inc hS hBJ X.φ X.Mo e2⟩
  have := e1.map AlignM.inc (J' := X.M.Dl t \ X.M.Dl s) fun z (hz : z ∈ AlignM.DT X.a X.p t \
      AlignM.DT X.a X.p s) => ⟨(AlignM.coe_Dl hS hBJ X.a X.p X.φ X.Mo t z).2 hz.1,
      fun h => hz.2 ((AlignM.coe_Dl hS hBJ X.a X.p X.φ X.Mo s z).1 h)⟩
  rwa [List.map_map] at this

/-- **The field `cut`** for actual maps ([Jas26a, first half of the proof of Lemma 4.1]). -/
theorem cutH (hDC : Pseudo.DiskChart) (hM : AlignM.Malnormal) : X.CutH :=
  fun t ht ℓ hℓ n hn =>
  by
  obtain ⟨b, h1, h2⟩ := cut_run X hDC hM (Nat.le_succ t) (Nat.succ_le_of_lt ht) hℓ hn
  refine ⟨_, b, fun a ha => ?_, h1, h2⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha
  obtain ⟨h3, h4⟩ := List.mem_filter.1 hr
  have hr' : r ∈ nruns X.Z (t + 1) ℓ.val :=
    List.mem_filter.2 ⟨pl_sub X.Z _ (runs_le X.Z (nrun_runs X.Z hn)).2 r h3, h4⟩
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem hr'
  refine ⟨i, hi, ?_⟩
  have e' : nrun X.Z (t + 1) ℓ.val i = r := by
    classical
    unfold nrun
    rw [List.getD_eq_getElem _ _ hi, e]
  change
    _ =
      AlignM.inc.comp
        (rep _ _ (run X.Z ℓ.val (nrun X.Z (t + 1) ℓ.val i).1 (nrun X.Z (t + 1) ℓ.val i).2))
  rw [e']; rfl

/-- the disks between the segments are not primary -/
lemma src_zero {ℓ : X.B.Leaf} {i : ℕ} (h0 : 0 < i) (hi : i < X.Z.N ℓ.val) :
    X.Z.src ℓ.val i ∉ Ct X.R 0 := by
  rintro ⟨y, h1, h2⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 (h2 : y ∈ ⋃ i, KK X.K X.p i)
  have e : X.Z.src ℓ.val i = X.R.prim X.hn j := disk_unique h1 (X.R.prim_sub X.hn j hj)
  obtain ⟨h3, h4⟩ := X.Z.src_mem ℓ.val ℓ.property i hi
  rw [e] at h3 h4
  have h5 : i - 1 + 1 = i := Nat.sub_add_cancel h0
  have h6 := X.Z.d_le_c ℓ.val ℓ.property (i - 1) (by omega)
  rw [h5] at h6
  exact
    (X.Z.trim ℓ.val ℓ.property).avoid _
      ⟨((X.Z.le_c ℓ.val ℓ.property (i - 1) (by omega)).trans_lt
              (X.Z.c_lt_d ℓ.val ℓ.property (i - 1) (by omega))).trans_le
          h6,
        (X.Z.c_lt_d ℓ.val ℓ.property i hi).trans_le (X.Z.d_le ℓ.val ℓ.property i hi)⟩
      j h3 h4

lemma map_range_getD {α β : Type*} (l : List α) (d : α) (g : α → β) :
    (List.range l.length).map (fun i => g (l.getD i d)) = l.map g :=
  by
  refine List.ext_getElem (by simp) fun i hi hi' => ?_
  have h : i < l.length := by simpa using hi'
  simp [h]

/-- **The field `whole`** for `t > 0`, from the case `t = 0` ([Jas26a, end of Section 3.3]).
-/
theorem wholePos (hDC : Pseudo.DiskChart) (hM : AlignM.Malnormal) (h0 : X.Whole0) :
    X.WholePos := fun t _ ht ℓ hℓ =>
  by
  obtain ⟨h1, h2⟩ := h0 ℓ hℓ
  have hj : 0 < X.tl 0 ℓ := by
    classical
    omega
  obtain ⟨b, h3, h4⟩ := cut_run X hDC hM (Nat.zero_le t) ht hℓ hj
  refine
    ⟨b, ?_, h4.trans h2⟩
      -- the only time-`0` run is the whole lift
  obtain ⟨b1, b2, b3⟩ := X.Z.mem_runs.1 (nrun_runs X.Z hj)
  obtain ⟨a1, a2, a3, a4⟩ := X.Z.rend_spec (Ct X.R 0) b1
  rw [← b3] at a1 a2 a3 a4
  have e1 : (nrun X.Z 0 ℓ.val 0).1 = 0 := by
    by_contra h5; exact src_zero X (Nat.pos_of_ne_zero h5) b1 b2
  have e2 : (nrun X.Z 0 ℓ.val 0).2 = X.Z.N ℓ.val - 1 := by
    rcases a3 with h5 | h5
    · omega
    · by_contra h6; exact src_zero X (Nat.succ_pos _) (by omega) h5
  rw [e1, e2] at h3
  have e3 : np X t ℓ 0 (X.Z.N ℓ.val - 1) = nruns X.Z t ℓ.val := by
    unfold np
    rw [pl_all X.Z _ _ (X.Z.N_pos ℓ.val ℓ.property)]
    rfl
  rw [e3] at h3
  have e5 :
    (List.range (X.tl t ℓ)).map (X.ts t ℓ) =
      (nruns X.Z t ℓ.val).map fun r => AlignM.inc.comp (rp X t ℓ r) :=
    map_range_getD (nruns X.Z t ℓ.val) (0, 0) fun r => AlignM.inc.comp (rp X t ℓ r)
  rw [e5]; exact h3

end MLC.AlignCut
