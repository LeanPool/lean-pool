/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SurfacePairC

/-! # Homotopic segments in the model give homotopic runs ([Jas26a, Sections 3.3, 4])

The field `test` of `AmpFinal.Align` speaks of segments `tseg` in the model, up to reversal.
`homU_run` translates this to the runs in `U_N \ A_m`; with `SegData.run_pair`,
`SegData.test_lift` and `SegData.test_lift_rev`
this gives `test_pair`. -/

public section

open Set Filter Topology Complex Metric Function unitInterval

noncomputable section
namespace MLC.AlignM
open MLC.AmpFinal

variable (hS : Annul.Schoenflies) (hBJ : BasinJordan) {a : ℂ} {p : ℕ} [NeZero p]
  (φ : Set ℂ → ℂ → ℂ) (Mo : Height.Model a p)

/-- **A homotopy of proper paths on the sphere between paths of the plane stays in the plane**:
their ends cannot move to the hole at `∞`. -/
theorem hom_out {t : ℕ} {x y : C(I, ℂ)} (e : Hom ((sys hS hBJ a p φ Mo).Fl t) (inc.comp x)
    (inc.comp y)) : Hom (DT a p t) x y := by
  obtain ⟨H, h0, h1, h2⟩ := hom_iff.1 e
  set M := sys hS hBJ a p φ Mo with hM
  have hD : IsClosed (M.Dl t) := (isClosed_iUnion_of_finite M.D_closed).preimage
      (M.f.continuous.iterate t)
  have hinf : ∀ z ∈ M.Fl t, z ≠ (OnePoint.infty : Sph) → z ∈ M.Dl t := fun z hz hne =>
      hz.resolve_right hne
  have hDn : (OnePoint.infty : Sph) ∉ M.Dl t := fun h => Set.disjoint_left.1 (M.Dl_Out t) h rfl
  -- the ends
  have hends : ∀ u : I, (u = 0 ∨ u = 1) → ∀ s, H (s, u) ≠ OnePoint.infty := fun u hu => by
    have hF : ∀ s, H (s, u) ∈ M.Fl t := fun s => by
      rcases hu with rfl | rfl
      · exact (h2 s).1
      · exact (h2 s).2.1
    have hc : Continuous fun s => H (s, u) := by fun_prop
    have hcl : IsClopen {s : I | H (s, u) ≠ OnePoint.infty} := by
      refine ⟨?_, isOpen_compl_singleton.preimage hc⟩
      have : {s : I | H (s, u) ≠ OnePoint.infty} = (fun s => H (s, u)) ⁻¹' M.Dl t :=
          ext fun s => ⟨fun h => hinf _ (hF s) h, fun h h' => hDn (h' ▸ h)⟩
      rw [this]; exact hD.preimage hc
    have h3 := hcl.eq_univ ⟨0, by change H (0, u) ≠ _; rw [h0]; exact OnePoint.coe_ne_infty _⟩
    exact fun s => (h3 ▸ mem_univ s : s ∈ {s : I | H (s, u) ≠ OnePoint.infty})
  have hne : ∀ q, H q ≠ OnePoint.infty := fun ⟨s, u⟩ h => by
    by_cases hu0 : u = 0
    · exact hends u (.inl hu0) s h
    by_cases hu1 : u = 1
    · exact hends u (.inr hu1) s h
    · exact (h2 s).2.2 u hu0 hu1 (by change H (s, u) ∈ _; rw [h]; exact infty_Fl hS hBJ a p φ Mo t)
  choose g hg using fun q => OnePoint.ne_infty_iff_exists.1 (hne q)
  have hgc : Continuous g := by
    rw [OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff]
    exact H.continuous.congr fun q => (hg q).symm
  have hF : ∀ s u, H (s, u) ∈ M.Fl t ↔ g (s, u) ∈ DT a p t :=
      fun s u => by rw [← hg]; exact coe_Fl hS hBJ a p φ Mo t _
  refine hom_iff.2 ⟨⟨g, hgc⟩, fun u => OnePoint.coe_injective ((hg _).trans (h0 u)),
      fun u => OnePoint.coe_injective ((hg _).trans (h1 u)), fun s => ⟨?_, ?_, fun u hu hu' h =>
      ?_⟩⟩
  · exact (hF s 0).1 (h2 s).1
  · exact (hF s 1).1 (h2 s).2.1
  · exact (h2 s).2.2 u hu hu' ((hF s u).2 h)

end MLC.AlignM

namespace MLC.Surf
open Funnel (S isOpen_S S_mono)
open AlignM (OHomV OTriv OPath)
open AlignActual (Ct run runs nruns nrun tlen tseg rep)

variable {F : ℂ → ℂ} {x₀ : ℂ} {p : ℕ} {K : ZMod p → Set ℂ} {n : ℕ}
variable [NeZero p] {R : Frame F x₀ K n} {U : Set ℂ} {h : ZMod p → ℝ} {P : ZMod p → ℂ → ℂ}
  {lw : ZMod p → ℝ} {Cerr : ℝ} {D : Canon U K lw Cerr}
variable {hn : (n : ZMod p) = 0} {E : D.Quads h P} {t₀ η t : ℝ}

namespace SegData
variable (Z : SegData R hn E t₀ η t) (T : Strips R U h P) (H : Fine R hn U h P t₀ η t)
  {ℓ ℓ' : Fin D.m × ℝ}
include T H

/--
**Segments that are homotopic in the model, up to reversal, come from runs that are homotopic in
`U_N \ A_m`, up to reversal.** `X`, `Ln`: as in `same_tseg`.
-/
theorem homU_run (hDC : Pseudo.DiskChart) (hS : Annul.Schoenflies)
    (hBJ : AlignM.BasinJordan) {a : ℂ} (φ : Set ℂ → ℂ → ℂ) (Mo : Height.Model a p)
    (hℓ : ℓ ∈ Z.L) (hℓ' : ℓ' ∈ Z.L) (hor : (Z.tgt ℓ (Z.N ℓ - 1)).isSome)
    (hor' : (Z.tgt ℓ' (Z.N ℓ' - 1)).isSome) {m : ℕ} (hm : m ≤ n) {hh : ℂ → ℂ}
    {kk : ℕ → ℂ → ℂ} (X : AlignM.Ident hh (kk m) (AlignM.DT a p m) (Tn F K m) (F^[n] ⁻¹' U))
    (Ln : AlignM.Lands (AlignM.DT a p m)) {j j' : ℕ} (hj : j < tlen Z m ℓ)
    (hj' : j' < tlen Z m ℓ')
    (e :
      AmpFinal.HomU ((AlignM.sys hS hBJ a p φ Mo).Fl m) (tseg Z a kk m ℓ' j')
        (tseg Z a kk m ℓ j)) :
    OHomV (F^[n] ⁻¹' U) (Tn F K m) (run Z ℓ (nrun Z m ℓ j).1 (nrun Z m ℓ j).2)
        (run Z ℓ' (nrun Z m ℓ' j').1 (nrun Z m ℓ' j').2) ∨
      OHomV (F^[n] ⁻¹' U) (Tn F K m) (run Z ℓ (nrun Z m ℓ j).1 (nrun Z m ℓ j).2)
        (AlignM.flip (run Z ℓ' (nrun Z m ℓ' j').1 (nrun Z m ℓ' j').2)) :=
  by
  classical
  obtain ⟨a1, a2⟩ := Z.run_path T H hDC hℓ hor hm (AlignActual.nrun_runs Z hj)
  obtain ⟨b1, b2⟩ := Z.run_path T H hDC hℓ' hor' hm (AlignActual.nrun_runs Z hj')
  have rs :
    ∀ {γ : ℝ → ℂ},
      OPath (Tn F K m) γ →
        (∀ u ∈ Ioo (0 : ℝ) 1, γ u ∈ F^[n] ⁻¹' U) →
          AlignM.Rd (kk m) (AlignM.DT a p m) γ (rep (kk m) (AlignM.DT a p m) γ) :=
    fun {γ} h6 h7 =>
    by
    have h8 : ∃ x, AlignM.Rd (kk m) (AlignM.DT a p m) γ x := AlignM.Rd.exists_ X Ln h6 h7
    have h9 : rep (kk m) (AlignM.DT a p m) γ = h8.choose := by
      unfold rep
      exact dite_eq_left h8
    rw [h9]; exact h8.choose_spec
  have c1 := rs a1 a2
  have c2 := rs b1 b2
  rcases e with e | e
  · exact .inl (AlignM.Rd.back X b1 b2 a1 a2 c2 c1 (AlignM.hom_out hS hBJ φ Mo e)).symm
  · have h1 :=
      AlignM.Rd.back X b1 b2 a1.flip (fun u hu => a2 _ (AlignM.io hu)) c2 c1.rev
        (AlignM.hom_out hS hBJ φ Mo e)
    have h2 := h1.flip.symm
    rw [AlignM.flip_flip] at h2
    exact .inr h2

omit T H in
/-- the last disk of a run of a leaf that does not escape is a disk of time `m` -/
lemma run_tgt (hℓ : ℓ ∈ Z.L) (hor : (Z.tgt ℓ (Z.N ℓ - 1)).isSome) {m : ℕ} {q : ℕ × ℕ}
    (hq : q ∈ runs Z (Ct R m) ℓ) : ∃ Y ∈ Ct R m, Z.tgt ℓ q.2 = some Y :=
  by
  refine Z.run_end hℓ ?_ hq
  obtain ⟨Y, hY⟩ := Option.isSome_iff_exists.1 hor
  obtain ⟨j, rfl⟩ := Z.tgt_last hℓ hY
  exact ⟨_, prim_Ct R hn m j, hY⟩

/--
**[Jas26a, Section 2.3 for the segments of Section 3.3]: the pair of ideal intervals of a time-`m`
segment.** Let `Y`, `Y'` be the first and the last disk of the `j`-th non-trivial time-`m` segment
of `ℓ`, with annular covers
`G : S r → U_N \ A_m` and `G' : S r' → U_N \ A_m`. There is `Θ`, that is, a pair `(I, J)` with `I
≠ J`, such that for every time-`m` segment of a kept leaf `ℓ'` that is homotopic to it in the
model, up to reversal, `ℓ'` lifts
over the heights of this segment to a path `w` in `S r`, which joins the part of relative height
`≤ t / h i` at `I` to the part of relative height `≤ t / h i'` at `J`, or conversely.
-/
theorem test_pair (hDC : Pseudo.DiskChart) (hS : Annul.Schoenflies)
    (hBJ : AlignM.BasinJordan) {a : ℂ} (φ : Set ℂ → ℂ → ℂ) (Mo : Height.Model a p)
    (hℓ : ℓ ∈ Z.L) (hor : (Z.tgt ℓ (Z.N ℓ - 1)).isSome) {m : ℕ} (hm : m ≤ n) {hh : ℂ → ℂ}
    {kk : ℕ → ℂ → ℂ} (X : AlignM.Ident hh (kk m) (AlignM.DT a p m) (Tn F K m) (F^[n] ⁻¹' U))
    (Ln : AlignM.Lands (AlignM.DT a p m)) {j : ℕ} (hj : j < tlen Z m ℓ) {Y Y' : R.Disk}
    (h1 : Z.src ℓ (nrun Z m ℓ j).1 = Y) (h2 : Z.tgt ℓ (nrun Z m ℓ j).2 = some Y')
    {G G' : ℂ → ℂ} {r r' : ℝ} (C : TCov R U m Y G r) (C' : TCov R U m Y' G' r') :
    ∃ Θ,
      Chg G r G' r' Θ ∧
        (∃ ψ, Joins G r Θ (run Z ℓ (nrun Z m ℓ j).1 (nrun Z m ℓ j).2) ψ ∧ HighE r ψ) ∧
          ∀ ℓ' ∈ Z.L,
            (Z.tgt ℓ' (Z.N ℓ' - 1)).isSome →
              ∀ j' < tlen Z m ℓ',
                AmpFinal.HomU ((AlignM.sys hS hBJ a p φ Mo).Fl m) (tseg Z a kk m ℓ' j')
                    (tseg Z a kk m ℓ j) →
                  ∃ w : ℝ → ℂ,
                    ContinuousOn w
                        (Icc (Z.c ℓ' (nrun Z m ℓ' j').1) (Z.d ℓ' (nrun Z m ℓ' j').2)) ∧
                      (∀ y ∈ Icc (Z.c ℓ' (nrun Z m ℓ' j').1) (Z.d ℓ' (nrun Z m ℓ' j').2),
                          w y ∈ S r ∧ G (w y) = lp D.qh (ℓ', y)) ∧
                        (((w (Z.c ℓ' (nrun Z m ℓ' j').1)).im / r ≤ t / h Y.val.1 ∧
                            (Θ (w (Z.d ℓ' (nrun Z m ℓ' j').2))).im / r' ≤ t / h Y'.val.1) ∨
                          ((Θ (w (Z.c ℓ' (nrun Z m ℓ' j').1))).im / r' ≤ t / h Y'.val.1 ∧
                            (w (Z.d ℓ' (nrun Z m ℓ' j').2)).im / r ≤ t / h Y.val.1)) :=
  by
  have hq := AlignActual.nrun_runs Z hj
  have hY : Y ∈ Ct R m := h1 ▸ (Z.mem_runs.1 hq).2.1
  obtain ⟨Y₁, k1, k2⟩ := Z.run_tgt hℓ hor hq
  obtain rfl : Y₁ = Y' := Option.some.inj (k2.symm.trans h2)
  obtain ⟨Θ, ψ, t1, t2⟩ := Z.run_pair T H C C' hDC hm hℓ hor hq h1 h2 k1
  obtain ⟨X₁, x1⟩ := exists_lowMap T H Z.toCovers hm hY C
  obtain ⟨X₂, x2⟩ := exists_lowMap T H Z.toCovers hm k1 C'
  refine
    ⟨Θ, t1,
      ⟨ψ, t2,
        Z.run_ne C (Z.run_path T H hDC hℓ hor hm hq).1 (AlignActual.nrun_not_triv Z hj) t2⟩,
      fun ℓ' hℓ' hor' j' hj' e => ?_⟩
  have hq' := AlignActual.nrun_runs Z hj'
  obtain ⟨e1, e2⟩ := AlignActual.runs_le Z hq'
  obtain ⟨Y₂, -, g2⟩ := Z.run_tgt hℓ' hor' hq'
  rcases Z.homU_run T H hDC hS hBJ φ Mo hℓ hℓ' hor hor' hm X Ln hj hj' e with e | e
  · obtain ⟨-, -, w, w1, w2, w3, w4⟩ := Z.test_lift T H C C' t1 t2 hℓ' e1 e2 g2 e
    exact
      ⟨w, w1, w2,
        .inl
          ⟨Circ.bound T Z.toCovers C x1 H (w3 _ x1),
            Circ.bound T Z.toCovers C' x2 H (w4 _ x2)⟩⟩
  · obtain ⟨-, -, w, w1, w2, w3, w4⟩ := Z.test_lift_rev T H C C' t1 t2 hℓ' e1 e2 g2 e
    exact
      ⟨w, w1, w2,
        .inr
          ⟨Circ.bound T Z.toCovers C' x2 H (w3 _ x2),
            Circ.bound T Z.toCovers C x1 H (w4 _ x1)⟩⟩

end SegData
end MLC.Surf
