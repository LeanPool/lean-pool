/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.AlignActualB

/-!
# `whole` at time `0` ([Jas26a, Section 3.2])

At time `0` the only holes are the `K i`, and the only disks of time `0` are the primary ones. By
`Trim.avoid` the trimmed lift meets them only at
its ends, so there is exactly one time-`0` run, `(0, N ℓ - 1)` (`runs_zero`). `Act.whole0_of`
derives `Act.Whole0` from `Act.LeafHom`: the prolonged
run is homotopic in `U \ 𝒦`, as a proper path, to the middle leaf of the canonical rectangle of
`ℓ`. Then its class is the mark of the arc of `ℓ`,
through the marking (`AlignM.Mk.near`, `Mk.base`, `ArcMarks.read`), and it is not trivial since
the arc is essential.
-/

@[expose] public section

open Set Filter Topology Complex Metric unitInterval

noncomputable section
namespace MLC.AlignActual
open MLC.Surf MLC.AmpFinal

variable {F : ℂ → ℂ} {x₀ : ℂ} {p : ℕ} [NeZero p] {K : ZMod p → Set ℂ} {n : ℕ}
  {R : Frame F x₀ K n} {U : Set ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ} {lw : ZMod p → ℝ}
  {Cerr : ℝ} {D : Canon U K lw Cerr} {hn : (n : ZMod p) = 0} {E : D.Quads h P} {t₀ η τ : ℝ}
variable (Z : SegData R hn E t₀ η τ) (T : Strips R U h P) (H : Fine R hn U h P t₀ η τ)

omit [NeZero p] in
/-- the disks of time `0` are the primary disks -/
lemma Ct_zero {Y : R.Disk} (hY : Y ∈ Ct R 0) : ∃ j, Y = R.prim hn j := by
  obtain ⟨z, hz1, hz2⟩ := hY
  have hz : z ∈ ⋃ i, K i := hz2
  obtain ⟨j, hj⟩ := mem_iUnion.1 hz
  exact ⟨j, disk_unique hz1 (R.prim_sub hn j hj)⟩

/-- **the only run at time `0`** -/
lemma runs_zero {ℓ : Fin D.m × ℝ} (hℓ : ℓ ∈ Z.L) : runs Z (Ct R 0) ℓ = [(0, Z.N ℓ - 1)] :=
  by
  classical
  have hN := Z.N_pos ℓ hℓ
  have hf : (List.range (Z.N ℓ)).filter (fun i => decide (Z.src ℓ i ∈ Ct R 0)) = [0] :=
    by
    have e : List.range (Z.N ℓ) = 0 :: (List.range (Z.N ℓ - 1)).map (· + 1) := by
      rw [show Z.N ℓ = Z.N ℓ - 1 + 1 by omega, List.range_succ_eq_map]; simp
    rw [e, List.filter_cons, List.filter_map]
    have h0 : Z.src ℓ 0 ∈ Ct R 0 := by rw [Z.src_zero hℓ]; exact prim_Ct R hn 0 _
    have h1 :
      (List.range (Z.N ℓ - 1)).filter ((fun i => decide (Z.src ℓ i ∈ Ct R 0)) ∘ (· + 1)) =
        [] :=
      by
      rw [List.filter_eq_nil_iff]
      intro i hi
      simp only [List.mem_range] at hi
      simp only [Function.comp_apply, decide_eq_true_eq]
      intro h2
      obtain ⟨j, hj⟩ := Ct_zero h2
      exact Z.src_ne hℓ (by omega) (by omega) j hj
    simp [h0, h1]
  unfold runs; rw [hf]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, true_and,
    and_true]
  obtain ⟨a1, a2, a3⟩ := rend_spec Z (Ct R 0) ℓ hN
  refine le_antisymm (by omega) ?_
  by_contra h4
  push Not at h4
  have h5 :=
    Z.src_ne hℓ (i := rend Z (Ct R 0) ℓ 0 + 1) (by omega)
      (by omega)
        -- the end of the first run is followed by a disk of time `0`, or is the last segment
  have hex : ∃ j, 0 ≤ j ∧ (j + 1 = Z.N ℓ ∨ Z.src ℓ (j + 1) ∈ Ct R 0) :=
    ⟨Z.N ℓ - 1, by omega, Or.inl (by omega)⟩
  have e : rend Z (Ct R 0) ℓ 0 = Nat.find hex := by
    rw [rend, dite_eq_left_of_eq_true (eq_true hex)]
  have hs := Nat.find_spec hex
  rw [← e] at hs
  rcases hs.2 with h6 | h6
  · omega
  · obtain ⟨j, hj⟩ := Ct_zero h6
    exact h5 j hj

namespace Act
variable {hS : Annul.Schoenflies} {hBJ : AlignM.BasinJordan} {Cerr : ℝ}
  {Full : CanonPred Cerr} (X : Act hS hBJ Cerr Full)

/--
**The prolonged time-`0` run is homotopic to the middle leaf of its rectangle**, as proper paths
of `U \ 𝒦` ([Jas26a, Section 3.2]).
-/
def LeafHom : Prop :=
  ∀ ℓ : X.B.Leaf,
    Hor X.B ℓ →
      AlignM.OHomV X.U (⋃ i, KK X.K X.p i) (run X.Z ℓ.val 0 (X.Z.N ℓ.val - 1))
        (AlignM.leaf X.D ℓ.val.1)

lemma V_sub : X.F^[8 * X.p] ⁻¹' X.U ⊆ X.U := iter_sub (subset_closure.trans X.pp.sub) _

/-- **`Whole0` from `LeafHom`** -/
theorem whole0_of (hDC : Pseudo.DiskChart) (hL : X.LeafHom) : X.Whole0 :=
  by
  classical
  intro ℓ hℓ
  have hr := runs_zero X.Z ℓ.property
  have hr0 : ((0 : ℕ), X.Z.N ℓ.val - 1) ∈ runs X.Z (Ct X.R 0) ℓ.val :=
    by rw [hr]; exact List.mem_singleton_self _
  obtain ⟨h1, h2⟩ := X.Z.run_path X.T X.H hDC ℓ.property (X.hor_some hℓ) (Nat.zero_le _) hr0
  have eT : Tn X.F (KK X.K X.p) 0 = ⋃ i, KK X.K X.p i := rfl
  set γ :=
    run X.Z ℓ.val 0
      (X.Z.N ℓ.val - 1)
        -- the run is not trivial
  have hnt : ¬AlignM.OTriv (X.F^[8 * X.p] ⁻¹' X.U) (Tn X.F (KK X.K X.p) 0) γ := fun ht =>
    (X.ess ℓ.val.1).2 fun O hO hK =>
      by
      obtain ⟨δ, hδ, hδO⟩ := ht O hO hK
      exact ⟨δ, (hL ℓ hℓ).symm.trans (hδ.mono X.V_sub), hδO⟩
  have hnr : nruns X.Z 0 ℓ.val = [((0 : ℕ), X.Z.N ℓ.val - 1)] := by
    unfold nruns
    rw [hr]
    simp only [decide_not, List.filter_eq_self, List.mem_cons, List.not_mem_nil, or_false,
      Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, forall_eq]
    exact hnt
  have htl : X.tl 0 ℓ = 1 := by
    unfold Act.tl tlen
    rw [hnr]
    rfl
  refine ⟨htl, ?_⟩
  have hnr0 : nrun X.Z 0 ℓ.val 0 = ((0 : ℕ), X.Z.N ℓ.val - 1) := by
    unfold nrun
    rw [hnr]
    rfl
  -- the class through the marking at time `0`
  have Y := X.hmk.idn (8 * X.p) le_rfl 0 (Nat.zero_le _)
  have hx := rep_spec (AlignM.Rd.exists_ Y (X.lands 0) h1 h2)
  have e1 := X.hmk.near (8 * X.p) le_rfl γ h1 h2
  have e2 := X.hmk.base.dn_ohom (hL ℓ hℓ)
  have e3 := (X.hx.read ℓ.val.1).hom
  have e4 :
    AlignM.OHom (AlignM.DT X.a X.p 0)
      (AlignM.op (rep (X.kk (8 * X.p) 0) (AlignM.DT X.a X.p 0) γ))
      (AlignM.op (X.x ℓ.val.1)) :=
    hx.hom.symm.trans (e1.trans (e2.trans e3))
  have e5 := (X.lands 0).uniq _ _ hx.proper (X.hx.read ℓ.val.1).proper e4
  have e6 := AlignM.hom_inc hS hBJ X.φ X.Mo e5
  have e7 : X.ts 0 ℓ 0 = AlignM.inc.comp (rep (X.kk (8 * X.p) 0) (AlignM.DT X.a X.p 0) γ) :=
    by unfold Act.ts tseg; rw [hnr0]
  have e8 : X.mark (X.arc ℓ) = AlignM.inc.comp (X.x ℓ.val.1) := by
    simp [Act.mark, Act.arc, AlignM.mk]; rfl
  rw [e7, e8]; exact e6

end Act

end MLC.AlignActual
