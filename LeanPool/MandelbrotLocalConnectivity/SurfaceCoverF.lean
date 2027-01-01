/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SurfaceCoverE

/-! ## 13. Bundles are intervals in the order of the starting points -/

public section

open Set Filter Topology Function MeasureTheory
open scoped Finset

noncomputable section
namespace MLC.SCov
open Walks (vis met hit Trace mem_met met_mono card_met_zero card_met_succ_le hit_le hit_pos
  card_hit hit_new hit_lt_hit)

variable {X : Type} [TopologicalSpace X] [T2Space X] {Isl : Type} {A : Arch X Isl} {Λ : Type}

namespace Sys
variable {Z : Sys A Λ} {B : Rim A} [SecondCountableTopology X]

/-- **A path between two paths of a bundle belongs to it** ([KL09b, Lemma 2.1(iii)]). -/
theorem PRel.convex (hF : RectFact) (hX : Uz.PlaneCov X) {j : ℕ} (hj : 1 ≤ j) {g g' f : Λ}
    (h : Z.PRel B j g g') (hf : Z.Hits f j) (hb : Z.bef f j = Z.bef g j)
    (h0 : Z.v f (Z.M f j) = Z.v g (Z.M g j)) (hs : Z.Same B g f)
    (h1 : Z.coord B g < Z.coord B f) (h2 : Z.coord B f < Z.coord B g') :
    Z.PRel B j g f ∧ Z.en f j ∈ Z.rof B j g g' :=
  by
  obtain ⟨Φ, P⟩ := h.rct hF hX hj (h1.trans h2)
  obtain ⟨k1, k2, k3⟩ := between hj h hf h0 hs h1 h2 P
  refine ⟨?_, k3⟩
  obtain ⟨k4, k5, k6, R, I, κ, κ', H⟩ := h
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ := Hom.ends H
  refine ⟨k4, hf, hb.symm, R, I, κ, κ', Hom.symm ?_⟩
  have e1' := e1; have e2' := e2
  rw [pre_zero] at e1 e3; rw [pre_one] at e2 e4
  obtain ⟨u, hu, eu⟩ := e1; obtain ⟨v, hv, ev⟩ := e3; obtain ⟨u', hu', eu'⟩ := e2;
  obtain ⟨v', hv', ev'⟩ := e4
  have w := hf.wk hj
  refine
    P.hom (cut_cont w.c0_lt.le w.cont) (fun y => ?_) (by rw [cut_zero]; exact k2)
      (by rw [cut_one]; exact k3) ?_ ?_ e1' e2'
  · obtain ⟨y', hy', e⟩ := cut_range (γ := Z.γ f) w.c0_lt.le ⟨y, rfl⟩
    rw [← e]; exact Rct.hf_range (k1 y' hy')
  · rw [Z.bas_eq B hu hv eu.symm ev.symm];
    exact
      image_mono fun x hx => ⟨(lt_min hu.1 hv.1).trans hx.1, hx.2.trans (max_lt hu.2 hv.2)⟩
  · rw [Z.rof_eq B hu' hv' eu'.symm ev'.symm];
    exact
      image_mono fun x hx =>
        ⟨(lt_min hu'.1 hv'.1).trans hx.1, hx.2.trans (max_lt hu'.2 hv'.2)⟩

theorem LRel.convex (hF : RectFact) (hX : Uz.PlaneCov X) {j : ℕ} (hj : 1 ≤ j) {g g' f : Λ}
    (h : Z.LRel B j g g') (hf : Z.Hits f j) (hgg : g ≠ g') (hgf : g ≠ f) (hgf' : g' ≠ f)
    (h0 : Z.v f (Z.M f j) = Z.v g (Z.M g j)) (hen : Z.en f j ∈ Z.rof B j g g') :
    Z.LRel B j g f :=
  by
  obtain ⟨R, I, bas', a, b, Φ, P, k2, k3, k4, k5, k6, k7, κ, κ', k8, k9, k10, k11⟩ :=
    h.rct hF hX hj hgg
  have hin := term_in hj h.1 h.2.1 hf hgf hgf' P k5 hen (hf.term_S hj)
  have w := hf.wk hj
  obtain ⟨hlt, hsub⟩ := hf.last hj
  have hM : Z.M f j - 1 < Z.M f j := by have := w.pos; omega
  have h3 : Z.term f j 0 ∈ bas' :=
    by
    obtain ⟨J, h4, h5⟩ := w.mem_c _ hM
    have h5' : Z.term f j 0 ∈ A.isle J := by simpa [term] using h5
    rcases P.hf_cases (hin ⟨0, rfl⟩) with h | h | h
    · exact h
    · obtain rfl := A.disj _ _ _ h5' (k3 h)
      exact absurd (h4.trans (k7.symm.trans h0.symm)) (hit_ne hj hf.ex hM)
    · exact absurd (A.op_isle P h h5') (by simp)
  have h6 : Hom (A.S ∅) (B.ring R κ).o (B.ring I κ').o (Z.term f j) a :=
    P.hom (cut_cont hlt.le (w.cont.mono hsub)) (fun y => Rct.hf_range (hin ⟨y, rfl⟩)) h3
      (by rw [cut_one]; exact hen) k8 k9 k10 k11
  rcases k5 with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact LRel.symm ⟨hf, h.1, R, I, κ, κ', h6⟩
  · exact h.trans (LRel.symm ⟨hf, h.2.1, R, I, κ, κ', h6⟩)

omit [T2Space X] [SecondCountableTopology X] in
theorem eq_of_coord {j : ℕ} (hj : 1 ≤ j) {g f : Λ} (hg : Z.Hits g j) (hf : Z.Hits f j)
    (hs : Z.Same B g f) (h : Z.coord B g = Z.coord B f) : g = f :=
  by
  classical
  by_contra hne
  obtain ⟨I, κ, s, h1, s', h2, e1, e2⟩ := hs
  rw [Z.coord_eq B h1 e1, Z.coord_eq B h2 e2] at h
  subst h
  exact
    ne_pt hne hj hj hg hf ⟨le_rfl, (hg.wk hj).c0_lt.le⟩ ⟨le_rfl, (hf.wk hj).c0_lt.le⟩
      (e1.trans e2.symm)

omit [T2Space X] [SecondCountableTopology X] in
theorem coord_inj {ℓ ℓ' : Λ} (h1 : Z.Hits ℓ 1) (h2 : Z.Hits ℓ' 1)
    (hp : Z.pcls B 1 ℓ = Z.pcls B 1 ℓ') (h : Z.coord B ℓ = Z.coord B ℓ') : ℓ = ℓ' :=
  by
  rcases (Z.pcls_eq B).1 hp with h3 | h3
  · exact h3
  · exact eq_of_coord le_rfl h1 h2 h3.same h

omit [T2Space X] [SecondCountableTopology X] in
lemma Hits.st_ring {ℓ : Λ} {j : ℕ} (hj : 1 ≤ j) (h : Z.Hits ℓ j)
    (h0 : ∀ I, Z.st ℓ ∉ A.intr I) :
    ∃ I, ∃ κ : B.Cir I, ∃ s ∈ Ico (0 : ℝ) 1, Z.st ℓ = (B.ring I κ).c s :=
  by
  have w := h.wk hj
  obtain ⟨J, -, h2⟩ := w.mem_c 0 w.pos
  obtain ⟨κ, s, hs, e⟩ :=
    B.cover J _ h2 (A.mem_S.2 ⟨w.mem_W _ ⟨le_rfl, w.c0_lt.le⟩, fun I _ => h0 I⟩)
  exact ⟨J, κ, s, hs, e⟩

/--
**The paths with given classes form a measurable set** ([Jas26a, A.6]): on each starting circle
they form an interval in the order of the starting points.
-/
theorem meas_cls [MeasurableSpace Λ] (hF : RectFact)
    (hX : Uz.PlaneCov X) (hc : Measurable (Z.coord B))
    (hr : ∀ I, ∀ κ : B.Cir I, MeasurableSet {ℓ | Z.st ℓ ∈ range (B.ring I κ).c})
    (h0 : ∀ ℓ I, Z.Hits ℓ 1 → Z.st ℓ ∉ A.intr I) {m : ℕ} (hm : 1 ≤ m) {M : Set Λ}
    (hM : MeasurableSet M) (hH : ∀ ℓ ∈ M, Z.Hits ℓ m)
    (hv : ∀ ℓ ∈ M, ∀ ℓ' ∈ M, ∀ j, 1 ≤ j → j ≤ m → Z.v ℓ (Z.M ℓ j) = Z.v ℓ' (Z.M ℓ' j))
    (c c' : Fin m → Set Λ) :
    MeasurableSet
      {ℓ | ℓ ∈ M ∧ ∀ j : Fin m, Z.pcls B (j + 1) ℓ = c j ∧ Z.lcls B (j + 1) ℓ = c' j} :=
  by
  classical
  set S := {ℓ | ℓ ∈ M ∧ ∀ j : Fin m, Z.pcls B (j + 1) ℓ = c j ∧ Z.lcls B (j + 1) ℓ = c' j}
  rcases S.eq_empty_or_nonempty with h | ⟨ℓ₀, h₀⟩
  · rw [h]; exact .empty
  have hrel :
    ∀ g ∈ S, ∀ g' ∈ S, g ≠ g' → ∀ j, 1 ≤ j → j ≤ m → Z.PRel B j g g' ∧ Z.LRel B j g g' :=
    by
    intro g hg g' hg' hne j hj hjm
    have e := hg.2 ⟨j - 1, by omega⟩; have e' := hg'.2 ⟨j - 1, by omega⟩
    simp only [Nat.sub_add_cancel hj] at e e'
    exact
      ⟨((Z.pcls_eq B).1 (e.1.trans e'.1.symm)).resolve_left hne,
        ((Z.lcls_eq B).1 (e.2.trans e'.2.symm)).resolve_left hne⟩
  obtain ⟨I, κ, s, hs, e⟩ :=
    ((hH ℓ₀ h₀.1).mono hm).st_ring (B := B) le_rfl fun I => h0 ℓ₀ I ((hH ℓ₀ h₀.1).mono hm)
  have hring : ∀ g ∈ S, Z.st g ∈ range (B.ring I κ).c := fun g hg =>
    by
    by_cases hne : g = ℓ₀
    · rw [hne, e]; exact ⟨s, rfl⟩
    · obtain ⟨I', κ', s₁, hs₁, s₂, hs₂, e1, e2⟩ := (hrel g hg ℓ₀ h₀ hne 1 le_rfl hm).1.same
      obtain rfl : I = I' := A.disj _ _ _ (B.sub I κ s) (by rw [← e, e2]; exact B.sub _ _ _)
      obtain rfl := B.uniq _ κ κ' _ _ (e.symm.trans e2)
      exact ⟨s₁, e1.symm⟩
  have hsame :
    ∀ g f,
      Z.Hits g 1 →
        Z.Hits f 1 →
          Z.st g ∈ range (B.ring I κ).c → Z.st f ∈ range (B.ring I κ).c → Z.Same B g f :=
    by
    intro g f hg hf h1 h2
    have red :
      ∀ ℓ,
        Z.Hits ℓ 1 →
          Z.st ℓ ∈ range (B.ring I κ).c → ∃ s ∈ Ico (0 : ℝ) 1, Z.st ℓ = (B.ring I κ).c s :=
      fun ℓ hℓ h =>
      by
      obtain ⟨I', κ', s', hs', e'⟩ := hℓ.st_ring (B := B) le_rfl fun I => h0 ℓ I hℓ
      obtain ⟨r, hr⟩ := h
      obtain rfl : I = I' := A.disj _ _ _ (B.sub I κ r) (by rw [hr, e']; exact B.sub _ _ _)
      obtain rfl := B.uniq _ κ κ' _ _ (hr.trans e')
      exact ⟨s', hs', e'⟩
    obtain ⟨s₁, h3, h4⟩ := red g hg h1; obtain ⟨s₂, h5, h6⟩ := red f hf h2
    exact ⟨I, κ, s₁, h3, s₂, h5, h4, h6⟩
  have hbef : ∀ g ∈ M, ∀ g' ∈ M, ∀ j ≤ m, Z.bef g j = Z.bef g' j := fun g hg g' hg' j hj =>
    by
    ext J; constructor <;> rintro ⟨i, h1, h2, h3⟩
    · exact ⟨i, h1, h2, (hv g hg g' hg' i h1 (by omega)) ▸ h3⟩
    · exact ⟨i, h1, h2, (hv g hg g' hg' i h1 (by omega)) ▸ h3⟩
  have hconv :
    ∀ g ∈ S,
      ∀ g' ∈ S,
        ∀ f ∈ M,
          Z.st f ∈ range (B.ring I κ).c →
            Z.coord B f ∈ Icc (Z.coord B g) (Z.coord B g') → f ∈ S :=
    by
    intro g hg g' hg' f hf hfr ⟨h1, h2⟩
    have k1 := (hH g hg.1).mono hm; have k2 := (hH g' hg'.1).mono hm;
    have k3 := (hH f hf).mono hm
    have k4 := hsame g f k1 k3 (hring g hg) hfr
    rcases h1.eq_or_lt with h1 | h1
    · exact eq_of_coord le_rfl k1 k3 k4 h1 ▸ hg
    rcases h2.eq_or_lt with h2 | h2
    · exact eq_of_coord le_rfl k3 k2 (hsame f g' k3 k2 hfr (hring g' hg')) h2 ▸ hg'
    have n1 : g ≠ g' := by rintro rfl; exact lt_irrefl _ (h1.trans h2)
    have n2 : g ≠ f := by rintro rfl; exact lt_irrefl _ h1
    have n3 : g' ≠ f := by rintro rfl; exact lt_irrefl _ h2
    refine ⟨hf, fun j => ?_⟩
    obtain ⟨r1, r2⟩ := hrel g hg g' hg' n1 (j + 1) (by omega) j.isLt
    have k5 := (hH f hf).mono (j := j + 1) j.isLt
    obtain ⟨r3, r4⟩ :=
      r1.convex hF hX (by omega) k5 (hbef f hf g hg.1 _ j.isLt)
        (hv f hf g hg.1 _ (by omega) j.isLt) k4 h1 h2
    have r5 := r2.convex hF hX (by omega) k5 n1 n2 n3 (hv f hf g hg.1 _ (by omega) j.isLt) r4
    exact
      ⟨((Z.pcls_eq B).2 (.inr r3)).symm.trans (hg.2 j).1,
        ((Z.lcls_eq B).2 (.inr r5)).symm.trans (hg.2 j).2⟩
  have hO : {x | ∃ g ∈ S, ∃ g' ∈ S, x ∈ Icc (Z.coord B g) (Z.coord B g')}.OrdConnected :=
    by
    refine ⟨?_⟩
    rintro x ⟨g, hg, -, -, hx, -⟩ y ⟨-, -, g', hg', -, hy⟩ z hz
    exact ⟨g, hg, g', hg', hx.trans hz.1, hz.2.trans hy⟩
  have he :
    S =
      M ∩ {ℓ | Z.st ℓ ∈ range (B.ring I κ).c} ∩
        Z.coord B ⁻¹' {x | ∃ g ∈ S, ∃ g' ∈ S, x ∈ Icc (Z.coord B g) (Z.coord B g')} :=
    by
    ext f; constructor
    · exact fun hf => ⟨⟨hf.1, hring f hf⟩, f, hf, f, hf, le_rfl, le_rfl⟩
    · rintro ⟨⟨h1, h2⟩, g, hg, g', hg', h3⟩; exact hconv g hg g' hg' f h1 h2 h3
  rw [he]
  exact (hM.inter (hr I κ)).inter (hc hO.measurableSet)

end Sys
end MLC.SCov
