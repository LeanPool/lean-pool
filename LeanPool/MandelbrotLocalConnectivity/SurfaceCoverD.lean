/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.SurfaceCoverC

/-! ## 9. First hits -/

@[expose] public section

open Set Filter Topology Function
open scoped Finset

noncomputable section
namespace MLC.SCov
open Walks (vis met hit Trace mem_met met_mono card_met_zero card_met_succ_le hit_le hit_pos
  card_hit hit_new hit_lt_hit)

section Comb
variable {V V' : Type} {v : ℕ → Option V}

/-- every vertex up to the `j`-th hit is the start or a hit -/
lemma hits_cases {j n : ℕ} {R J : V} (hR : v 0 = some R) (h : ∃ n, j + 1 ≤ #(met v n))
    (hn : n ≤ hit v j) (hJ : v n = some J) :
    J = R ∨ ∃ i, 1 ≤ i ∧ i ≤ j ∧ v (hit v i) = some J :=
  by
  classical
  have hex : ∃ n, v n = some J := ⟨n, hJ⟩
  have h1 := Nat.find_spec hex
  have h2 : Nat.find hex ≤ n := Nat.find_min' hex hJ
  have h3 : ∀ m < Nat.find hex, v m ≠ some J := fun m hm => Nat.find_min hex hm
  set n' := Nat.find hex
  rcases Nat.eq_zero_or_pos n' with h0 | h0
  · left; rw [h0, hR] at h1; exact (Option.some.inj h1).symm
  right
  by_cases hJR : J = R
  · exact absurd (hJR ▸ hR) (h3 0 h0)
  have h4 : J ∉ met v (n' - 1) := fun h => by
    obtain ⟨m, hm, h5⟩ := mem_met.1 h
    exact h3 m (by omega) h5
  have h5 : met v (n' - 1) ⊂ met v n' := by
    refine
      (Finset.ssubset_iff_of_subset (met_mono v (by omega))).2
        ⟨J, mem_met.2 ⟨n', le_rfl, h1⟩, h4⟩
  have h6 := Finset.card_lt_card h5
  have h7 : 1 ≤ #(met v (n' - 1)) := Walks.one_le_card_met hR _
  have h8 : #(met v n') ≤ j + 1 := by rw [← card_hit h]; exact Finset.card_le_card (met_mono v
      (h2.trans hn))
  refine ⟨#(met v n') - 1, by omega, by omega, ?_⟩
  suffices hit v (#(met v n') - 1) = n' by rw [this]; exact h1
  refine le_antisymm (hit_le (by omega)) ?_
  by_contra hlt
  have h9 := Walks.le_card_hit (v := v) (k := #(met v n') - 1) ⟨n', by omega⟩
  have h10 :=
    Finset.card_le_card (met_mono v (show hit v (#(met v n') - 1) ≤ n' - 1 by omega))
  omega

/-- the hits are new -/
lemma hit_ne {j n : ℕ} (hj : 1 ≤ j) (h : ∃ n, j + 1 ≤ #(met v n)) (hn : n < hit v j) :
    v n ≠ v (hit v j) := fun he =>
  by
  obtain ⟨x, h1, h2⟩ := hit_new hj h
  exact h2 (mem_met.2 ⟨n, by omega, he.trans h1⟩)

open scoped Classical in
lemma met_map {σ : V → V'} (n : ℕ) : met (fun n => (v n).map σ) n = (met v n).image σ := by
  ext y; simp only [mem_met, Finset.mem_image, Option.map_eq_some_iff]
  constructor
  · rintro ⟨k, hk, x, h1, h2⟩; exact ⟨x, ⟨k, hk, h1⟩, h2⟩
  · rintro ⟨x, ⟨k, hk, h1⟩, h2⟩; exact ⟨k, hk, x, h1, h2⟩

lemma hit_map {σ : V → V'} (hσ : Injective σ) (k : ℕ) :
    hit (fun n => (v n).map σ) k = hit v k := by
  classical
  unfold hit; congr 1; ext n;
  rw [mem_ofPred_eq, mem_ofPred_eq, met_map, Finset.card_image_of_injective _ hσ]

lemma trace_congr {R : Option V} {I I' : ℕ → Option V} {k : ℕ}
    (h : ∀ j, 1 ≤ j → j ≤ k → I j = I' j) (H : Trace v R I k) : Trace v R I' k :=
  by
  rcases H with H | ⟨n₀, h1, h2, H⟩
  · exact .inl fun n hn => by
      obtain ⟨j, h1, h2, h3⟩ := H n hn
      exact ⟨j, h1, h2, h3.trans (h j h1 h2)⟩
  · exact
      .inr
        ⟨n₀, h1, h2, fun j hj hjk => by
          obtain ⟨n, h3, h4, h5⟩ := H j hj hjk
          exact ⟨n, h3, h4, h5.trans (h j hj hjk)⟩⟩

end Comb

variable {X : Type} [TopologicalSpace X] [T2Space X] {Isl : Type} {A : Arch X Isl} {Λ : Type}

/-! ## 10. Rectangles between two paths of one class -/

omit [T2Space X] in
lemma Rim.c_S (B : Rim A) {I : Isl} (κ : B.Cir I) (s : ℝ) : (B.ring I κ).c s ∈ A.S ∅ :=
  (B.side I κ ∅ (by simp) s 0 (by norm_num)).2 le_rfl

omit [T2Space X] in
lemma Rim.o_S (B : Rim A) {I : Isl} {κ : B.Cir I} {x : X} (h : x ∈ (B.ring I κ).o) :
    x ∈ A.S ∅ ∧ x ∈ A.isle I := by obtain ⟨s, -, rfl⟩ := h; exact ⟨B.c_S κ s, B.sub I κ s⟩

namespace Sys
variable (Z : Sys A Λ) (B : Rim A)

variable {Z} in
omit [T2Space X] in
lemma Hits.mono {ℓ : Λ} {j k : ℕ} (h : Z.Hits ℓ k) (hj : j ≤ k) : Z.Hits ℓ j :=
  h.imp fun _ h => ⟨h.1, by omega⟩

variable {Z} in
omit [T2Space X] in
lemma Hits.ex {ℓ : Λ} {j : ℕ} (h : Z.Hits ℓ j) : ∃ n, j + 1 ≤ #(met (Z.v ℓ) n) :=
  h.imp fun _ h => h.2

variable {Z} in
omit [T2Space X] in
lemma Hits.wk {ℓ : Λ} {j : ℕ} (h : Z.Hits ℓ j) (hj : 1 ≤ j) :
    Wk A (Z.v ℓ) (Z.M ℓ j) (Z.γ ℓ) (Z.c ℓ) (Z.d ℓ) :=
  Z.wk ℓ j hj h

/-- starting point -/
def st (ℓ : Λ) : X := Z.γ ℓ (Z.c ℓ 0)
/-- the point of the `j`-th hit -/
def en (ℓ : Λ) (j : ℕ) : X := Z.γ ℓ (Z.d ℓ (Z.M ℓ j - 1))

omit [T2Space X] in
lemma pre_zero (ℓ : Λ) (j : ℕ) : Z.pre ℓ j 0 = Z.st ℓ := cut_zero
omit [T2Space X] in
lemma pre_one (ℓ : Λ) (j : ℕ) : Z.pre ℓ j 1 = Z.en ℓ j := cut_one
omit [T2Space X] in
lemma term_one (ℓ : Λ) (j : ℕ) : Z.term ℓ j 1 = Z.en ℓ j := cut_one

/-- the open arc of the start circle between the starting points -/
def bas (g g' : Λ) : Set X :=
  {x |
    ∃ I,
      ∃ κ : B.Cir I,
        ∃ u ∈ Ioo (0 : ℝ) 1,
          ∃ v ∈ Ioo (0 : ℝ) 1,
            Z.st g = (B.ring I κ).c u ∧
              Z.st g' = (B.ring I κ).c v ∧ x ∈ (B.ring I κ).c '' uIoo u v}
/-- the open arc between the `j`-th hits -/
def rof (j : ℕ) (g g' : Λ) : Set X :=
  {x |
    ∃ I,
      ∃ κ : B.Cir I,
        ∃ u ∈ Ioo (0 : ℝ) 1,
          ∃ v ∈ Ioo (0 : ℝ) 1,
            Z.en g j = (B.ring I κ).c u ∧
              Z.en g' j = (B.ring I κ).c v ∧ x ∈ (B.ring I κ).c '' uIoo u v}

omit [T2Space X] in
lemma arc_eq {I I' : Isl} {κ : B.Cir I} {κ' : B.Cir I'} {x y : X} {u v u' v' : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) (hu' : u' ∈ Ioo (0 : ℝ) 1)
    (hv' : v' ∈ Ioo (0 : ℝ) 1) (h1 : x = (B.ring I κ).c u) (h2 : y = (B.ring I κ).c v)
    (h3 : x = (B.ring I' κ').c u') (h4 : y = (B.ring I' κ').c v') :
    (B.ring I κ).c '' uIoo u v = (B.ring I' κ').c '' uIoo u' v' :=
  by
  obtain ⟨rfl, h5⟩ :=
    ring_eq B (κ := κ) (κ' := κ') (x := x) ⟨u, hu, h1.symm⟩ ⟨u', hu', h3.symm⟩
  subst h5
  rw [(B.ring I κ).c_injOn hu hu' (h1.symm.trans h3),
    (B.ring I κ).c_injOn hv hv' (h2.symm.trans h4)]

omit [T2Space X] in
lemma bas_eq {I : Isl} {κ : B.Cir I} {g g' : Λ} {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hv : v ∈ Ioo (0 : ℝ) 1) (h1 : Z.st g = (B.ring I κ).c u)
    (h2 : Z.st g' = (B.ring I κ).c v) : Z.bas B g g' = (B.ring I κ).c '' uIoo u v :=
  by
  ext x; constructor
  · rintro ⟨I', κ', u', hu', v', hv', h3, h4, h5⟩; rwa [arc_eq B hu hv hu' hv' h1 h2 h3 h4]
  · exact fun h => ⟨I, κ, u, hu, v, hv, h1, h2, h⟩

omit [T2Space X] in
lemma rof_eq {I : Isl} {κ : B.Cir I} {g g' : Λ} {j : ℕ} {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hv : v ∈ Ioo (0 : ℝ) 1) (h1 : Z.en g j = (B.ring I κ).c u)
    (h2 : Z.en g' j = (B.ring I κ).c v) : Z.rof B j g g' = (B.ring I κ).c '' uIoo u v :=
  by
  ext x; constructor
  · rintro ⟨I', κ', u', hu', v', hv', h3, h4, h5⟩; rwa [arc_eq B hu hv hu' hv' h1 h2 h3 h4]
  · exact fun h => ⟨I, κ, u, hu, v, hv, h1, h2, h⟩

omit [T2Space X] in
lemma rof_comm (j : ℕ) (g g' : Λ) : Z.rof B j g g' = Z.rof B j g' g := by
  ext x; constructor <;> rintro ⟨I', κ', u', hu', v', hv', h3, h4, h5⟩ <;>
    exact ⟨I', κ', v', hv', u', hu', h4, h3, by rwa [uIoo_comm]⟩

variable {Z B}

omit [T2Space X] in
/-- points of two paths are distinct -/
lemma ne_pt {ℓ ℓ' : Λ} (h : ℓ ≠ ℓ') {j j' : ℕ} (hj : 1 ≤ j) (hj' : 1 ≤ j') (h1 : Z.Hits ℓ j)
    (h2 : Z.Hits ℓ' j') {y y' : ℝ} (hy : y ∈ Icc (Z.c ℓ 0) (Z.d ℓ (Z.M ℓ j - 1)))
    (hy' : y' ∈ Icc (Z.c ℓ' 0) (Z.d ℓ' (Z.M ℓ' j' - 1))) : Z.γ ℓ y ≠ Z.γ ℓ' y' := fun he =>
  h
    (congrArg Prod.fst
      (Z.inj (x₁ := (ℓ, y)) (x₂ := (ℓ', y')) (Z.sub ℓ j hj h1 hy) (Z.sub ℓ' j' hj' h2 hy')
        he))

omit [T2Space X] in
lemma Hits.injOn {ℓ : Λ} {j : ℕ} (hj : 1 ≤ j) (h : Z.Hits ℓ j) :
    InjOn (Z.γ ℓ) (Icc (Z.c ℓ 0) (Z.d ℓ (Z.M ℓ j - 1))) := fun y hy y' hy' he =>
  congrArg Prod.snd
    (Z.inj (x₁ := (ℓ, y)) (x₂ := (ℓ, y')) (Z.sub ℓ j hj h hy) (Z.sub ℓ j hj h hy') he)

omit [T2Space X] in
/-- the prefix is an arc in the surface where the earlier islands are filled -/
lemma Hits.arc_pre {ℓ : Λ} {j : ℕ} (h : Z.Hits ℓ j) (hj : 1 ≤ j) {R I : Isl} {κ : B.Cir R}
    {κ' : B.Cir I} (h0 : Z.st ℓ ∈ (B.ring R κ).o) (h1 : Z.en ℓ j ∈ (B.ring I κ').o) :
    Arc (A.S (Z.bef ℓ j)) (B.ring R κ) (B.ring I κ') (Z.pre ℓ j) ∧
      Z.v ℓ 0 = some R ∧ Z.v ℓ (Z.M ℓ j) = some I ∧ R ≠ I :=
  by
  have w := h.wk hj
  have hlt := w.c0_lt
  have hv0 : Z.v ℓ 0 = some R :=
    by
    obtain ⟨J, h2, h3⟩ := w.mem_c 0 w.pos
    rw [h2, A.disj _ _ _ h3 (B.o_S h0).2]
  have hvM : Z.v ℓ (Z.M ℓ j) = some I :=
    by
    obtain ⟨J, h2, h3⟩ := w.at_d w.pos le_rfl
    rw [h2, A.disj _ _ _ h3 (B.o_S h1).2]
  have hnew : ∀ n < Z.M ℓ j, Z.v ℓ n ≠ some I := fun n hn => hvM ▸ hit_ne hj h.ex hn
  have hRI : R ≠ I := fun e => hnew 0 w.pos (e ▸ hv0)
  refine ⟨⟨cut_cont hlt.le w.cont, cut_inj hlt (h.injOn hj), ?_, ?_⟩, hv0, hvM, hRI⟩
  · intro s
    obtain ⟨y, hy, e⟩ := cut_range (γ := Z.γ ℓ) hlt.le ⟨s, rfl⟩
    show Z.pre ℓ j s ∈ _
    rw [show Z.pre ℓ j s = Z.γ ℓ y from e.symm]
    have hoS : ∀ x ∈ A.S ∅, x ∈ A.S (Z.bef ℓ j) := A.S_mono (empty_subset _)
    refine A.mem_S.2 ⟨w.mem_W y hy, fun J hJ hJ' => ?_⟩
    have h2 := A.sub J hJ'
    obtain ⟨n, h3, h4, -, h6, -⟩ := w.visit hy h2
    rcases hits_cases hv0 h.ex h3 h4 with rfl | ⟨i, h7, h8, h9⟩
    · rcases hy.1.eq_or_lt with h5 | h5
      · rw [← h5] at hJ'; exact (A.mem_S.1 (B.o_S h0).1).2 _ (by simp) hJ'
      rcases hy.2.eq_or_lt with h5' | h5'
      · rw [h5'] at h2; exact hRI (A.disj _ _ _ h2 (B.o_S h1).2)
      · exact w.noret y ⟨h5, h5'⟩ _ h2 hv0
    · rcases h8.lt_or_eq with h10 | rfl
      · exact hJ ⟨i, h7, h10, h9⟩
      · have h11 : J = I := Option.some.inj (h9.symm.trans hvM)
        subst h11
        rcases hy.2.eq_or_lt with h5' | h5'
        · rw [h5'] at hJ'; exact (A.mem_S.1 (B.o_S h1).1).2 _ (by simp) hJ'
        · exact w.not_last hnew ⟨hy.1, h5'⟩ h2
  · intro s hs
    have h2 := cut_mem' hlt hs
    constructor
    · rintro ⟨r, hr⟩; exact w.noret _ h2 R (show Z.pre ℓ j s ∈ _ from hr ▸ B.sub R κ r) hv0
    · rintro ⟨r, hr⟩;
      exact w.not_last hnew ⟨h2.1.le, h2.2⟩ (show Z.pre ℓ j s ∈ _ from hr ▸ B.sub I κ' r)

omit [T2Space X] in
lemma Hits.last {ℓ : Λ} {j : ℕ} (h : Z.Hits ℓ j) (hj : 1 ≤ j) :
    Z.c ℓ (Z.M ℓ j - 1) < Z.d ℓ (Z.M ℓ j - 1) ∧
      Icc (Z.c ℓ (Z.M ℓ j - 1)) (Z.d ℓ (Z.M ℓ j - 1)) ⊆
        Icc (Z.c ℓ 0) (Z.d ℓ (Z.M ℓ j - 1)) :=
  by
  have w := h.wk hj
  have h1 : Z.M ℓ j - 1 < Z.M ℓ j := by have := w.pos; omega
  exact ⟨w.lt _ h1, w.sub_last h1⟩

omit [T2Space X] in
/-- the terminal segment is an arc in `Σ°` -/
lemma Hits.arc_term {ℓ : Λ} {j : ℕ} (h : Z.Hits ℓ j) (hj : 1 ≤ j) {R I : Isl} {κ : B.Cir R}
    {κ' : B.Cir I} (h0 : Z.term ℓ j 0 ∈ (B.ring R κ).o) (h1 : Z.en ℓ j ∈ (B.ring I κ').o) :
    Arc (A.S ∅) (B.ring R κ) (B.ring I κ') (Z.term ℓ j) ∧ R ≠ I :=
  by
  have w := h.wk hj
  obtain ⟨hlt, hsub⟩ := h.last hj
  have h1' : Z.M ℓ j - 1 < Z.M ℓ j := by have := w.pos; omega
  have hvM : Z.v ℓ (Z.M ℓ j) = some I :=
    by
    obtain ⟨J, h2, h3⟩ := w.at_d w.pos le_rfl
    rw [h2, A.disj _ _ _ h3 (B.o_S h1).2]
  have hvR : Z.v ℓ (Z.M ℓ j - 1) = some R :=
    by
    obtain ⟨J, h2, h3⟩ := w.mem_c _ h1'
    rw [h2, A.disj _ _ _ h3 (by simpa [term] using (B.o_S h0).2)]
  refine
    ⟨⟨cut_cont hlt.le (w.cont.mono hsub), cut_inj hlt ((h.injOn hj).mono hsub), ?_, ?_⟩,
      fun e => hit_ne hj h.ex h1' ?_⟩
  · intro s
    rcases unit_cases s with rfl | rfl | hs
    · exact (B.o_S h0).1
    · rw [Z.term_one]; exact (B.o_S h1).1
    · have h2 := cut_mem' hlt hs
      exact A.free_S (w.mem_W _ (hsub (Ioo_subset_Icc_self h2))) (w.free_last h2)
  · intro s hs
    have h2 := cut_mem' hlt hs
    constructor
    · rintro ⟨r, hr⟩; exact w.free_last h2 R (show Z.term ℓ j s ∈ _ from hr ▸ B.sub R κ r)
    · rintro ⟨r, hr⟩; exact w.free_last h2 I (show Z.term ℓ j s ∈ _ from hr ▸ B.sub I κ' r)
  · rw [show hit (Z.v ℓ) j = Z.M ℓ j from rfl, hvM, hvR, e]

omit [T2Space X] in
lemma range_disj {g g' : Λ} (hne : g ≠ g') {j j' : ℕ} (hj : 1 ≤ j) (hj' : 1 ≤ j')
    (h : Z.Hits g j) (h' : Z.Hits g' j') {p q p' q' : ℝ} (hpq : p ≤ q) (hpq' : p' ≤ q')
    (hs : Icc p q ⊆ Icc (Z.c g 0) (Z.d g (Z.M g j - 1)))
    (hs' : Icc p' q' ⊆ Icc (Z.c g' 0) (Z.d g' (Z.M g' j' - 1))) :
    Disjoint (range (cut (Z.γ g) p q)) (range (cut (Z.γ g') p' q')) :=
  by
  refine disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨y, hy, rfl⟩ := cut_range hpq hx
  obtain ⟨y', hy', e⟩ := cut_range hpq' hx'
  exact ne_pt hne hj hj' h h' (hs hy) (hs' hy') e.symm

variable [SecondCountableTopology X]

/-- **The big rectangle `P_j`** between two paths of one class. -/
theorem PRel.rct (hF : RectFact) (hX : Uz.PlaneCov X) {j : ℕ} (hj : 1 ≤ j) {g g' : Λ}
    (h : Z.PRel B j g g') (hlt : Z.coord B g < Z.coord B g') :
    ∃ Φ, Rct (A.S (Z.bef g j)) (Z.bas B g g') (Z.rof B j g g') (Z.pre g j) (Z.pre g' j) Φ :=
  by
  obtain ⟨h1, h2, h3, R, I, κ, κ', H⟩ := h
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ := Hom.ends H
  rw [pre_zero] at e1 e3; rw [pre_one] at e2 e4
  obtain ⟨a1, -, -, hRI⟩ := h1.arc_pre hj e1 e2
  obtain ⟨a2, -⟩ := h2.arc_pre hj e3 e4
  obtain ⟨u, hu, eu⟩ := e1; obtain ⟨v, hv, ev⟩ := e3; obtain ⟨u', hu', eu'⟩ := e2;
  obtain ⟨v', hv', ev'⟩ := e4
  have hu0 := Z.coord_eq B (ℓ := g) (Ioo_subset_Ico_self hu) eu.symm
  have hv0 := Z.coord_eq B (ℓ := g') (Ioo_subset_Ico_self hv) ev.symm
  rw [hu0, hv0] at hlt
  have hne : g ≠ g' := by rintro rfl; rw [hu0] at hv0; exact hlt.ne hv0
  have hRT : R ∉ Z.bef g j ∧ I ∉ Z.bef g j :=
    by
    have hv0 : Z.v g 0 = some R := (h1.arc_pre hj ⟨u, hu, eu⟩ ⟨u', hu', eu'⟩).2.1
    have hvM : Z.v g (Z.M g j) = some I := (h1.arc_pre hj ⟨u, hu, eu⟩ ⟨u', hu', eu'⟩).2.2.1
    constructor
    · rintro ⟨i, h4, h5, h6⟩
      exact hit_ne h4 (h1.mono h5.le).ex (hit_pos h4 (h1.mono h5.le).ex) (hv0.trans h6.symm)
    · rintro ⟨i, h4, h5, h6⟩
      exact hit_ne hj h1.ex (hit_lt_hit h5 h1.ex) (h6.trans hvM.symm)
  obtain ⟨Φ, P⟩ :=
    hF X hX _ (B.surf (Z.bef g j)) (B.ring R κ) (B.ring I κ') (B.side _ _ _ hRT.1)
      (B.side _ _ _ hRT.2)
      (disjoint_left.2 fun x ⟨s, hs⟩ ⟨s', hs'⟩ =>
        hRI (A.disj _ _ x (hs ▸ B.sub _ _ _) (hs' ▸ B.sub _ _ _)))
      _ _ a1 (h3 ▸ a2)
      (range_disj hne hj hj h1 h2 (h1.wk hj).c0_lt.le (h2.wk hj).c0_lt.le subset_rfl
        subset_rfl)
      H u hu v hv u' hu' v' hv' ((Z.pre_zero g j).trans eu.symm)
      ((Z.pre_zero g' j).trans ev.symm) ((Z.pre_one g j).trans eu'.symm)
      ((Z.pre_one g' j).trans ev'.symm) hlt
  refine ⟨Φ, ?_⟩
  rwa [Z.bas_eq B hu hv eu.symm ev.symm, Z.rof_eq B hu' hv' eu'.symm ev'.symm,
    uIoo_of_lt hlt]

/-- **The little rectangle `Q_j`**, up to the order of its sides. -/
theorem LRel.rct (hF : RectFact) (hX : Uz.PlaneCov X) {j : ℕ} (hj : 1 ≤ j) {g g' : Λ}
    (h : Z.LRel B j g g') (hne : g ≠ g') :
    ∃ R I bas' a b Φ,
      Rct (A.S ∅) bas' (Z.rof B j g g') a b Φ ∧
        bas' ⊆ A.isle R ∧
          Z.rof B j g g' ⊆ A.isle I ∧
            R ≠ I ∧
              ((a = Z.term g j ∧ b = Z.term g' j) ∨ (a = Z.term g' j ∧ b = Z.term g j)) ∧
                (a 0 ∈ A.isle R ∧ a 1 ∈ A.isle I) ∧
                  Z.v g (Z.M g j) = some I ∧
                    ∃ κ : B.Cir R,
                      ∃ κ' : B.Cir I,
                        bas' ⊆ (B.ring R κ).o ∧
                          Z.rof B j g g' ⊆ (B.ring I κ').o ∧
                            a 0 ∈ (B.ring R κ).o ∧ a 1 ∈ (B.ring I κ').o :=
  by
  wlog hw :
    ∀ I,
      ∀ κ : B.Cir I,
        ∀ u ∈ Ioo (0 : ℝ) 1,
          ∀ v ∈ Ioo (0 : ℝ) 1,
            Z.term g j 0 = (B.ring I κ).c u →
              Z.term g' j 0 = (B.ring I κ).c v → u < v generalizing
    g g'
  · push Not at hw
    obtain ⟨I, κ, u, hu, v, hv, h1, h2, h3⟩ := hw
    obtain ⟨R', I', bas', a, b, Φ, k1, k2, k3, k4, k5, k6, k7, k8⟩ :=
      this h.symm hne.symm fun I' κ' u' hu' v' hv' h1' h2' =>
        by
        obtain ⟨rfl, h4⟩ :=
          ring_eq B (κ := κ) (κ' := κ') ⟨u, hu, h1.symm⟩ ⟨v', hv', h2'.symm⟩
        subst h4
        rw [(B.ring I κ).c_injOn hu' hv (h1'.symm.trans h2),
          (B.ring I κ).c_injOn hv' hu (h2'.symm.trans h1)]
        refine lt_of_le_of_ne h3 fun e => ?_
        have h5 := h.1.last hj; have h6 := h.2.1.last hj
        refine
          ne_pt hne hj hj h.1 h.2.1 (h5.2 ⟨le_rfl, h5.1.le⟩) (h6.2 ⟨le_rfl, h6.1.le⟩) ?_
        have h1 : Z.γ g (Z.c g (Z.M g j - 1)) = (B.ring I κ).c u := by simpa [term] using h1
        have h2 : Z.γ g' (Z.c g' (Z.M g' j - 1)) = (B.ring I κ).c v := by
          simpa [term] using h2
        rw [h1, h2, e]
    rw [rof_comm] at k1 k3 k8
    refine ⟨R', I', bas', a, b, Φ, k1, k2, k3, k4, k5.symm, k6, ?_, k8⟩
    obtain ⟨h1, h2, R, I, κ, κ', H⟩ := h
    obtain ⟨⟨e1, e2⟩, e3, e4⟩ := Hom.ends H
    rw [term_one] at e2 e4
    have hv : ∀ {ℓ}, Z.Hits ℓ j → Z.en ℓ j ∈ (B.ring I κ').o → Z.v ℓ (Z.M ℓ j) = some I :=
      fun {ℓ} h hh =>
      by
      obtain ⟨J, h2, h3⟩ := (h.wk hj).at_d (h.wk hj).pos le_rfl
      rw [h2, A.disj _ _ _ h3 (B.o_S hh).2]
    rw [hv h1 e2, ← hv h2 e4, k7]
  obtain ⟨h1, h2, R, I, κ, κ', H⟩ := h
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ := Hom.ends H
  rw [term_one] at e2 e4
  obtain ⟨a1, hRI⟩ := h1.arc_term hj e1 e2
  obtain ⟨a2, -⟩ := h2.arc_term hj e3 e4
  have k8 := (B.o_S e1).2; have k9 := (B.o_S e2).2
  have k10 := e1; have k11 := e2
  obtain ⟨u, hu, eu⟩ := e1; obtain ⟨v, hv, ev⟩ := e3; obtain ⟨u', hu', eu'⟩ := e2;
  obtain ⟨v', hv', ev'⟩ := e4
  obtain ⟨Φ, P⟩ :=
    hF X hX _ (B.surf ∅) (B.ring R κ) (B.ring I κ') (B.side _ _ _ (by simp))
      (B.side _ _ _ (by simp))
      (disjoint_left.2 fun x ⟨s, hs⟩ ⟨s', hs'⟩ =>
        hRI (A.disj _ _ x (hs ▸ B.sub _ _ _) (hs' ▸ B.sub _ _ _)))
      _ _ a1 a2
      (range_disj hne hj hj h1 h2 (h1.last hj).1.le (h2.last hj).1.le (h1.last hj).2
        (h2.last hj).2)
      H u hu v hv u' hu' v' hv' eu.symm ev.symm ((Z.term_one g j).trans eu'.symm)
      ((Z.term_one g' j).trans ev'.symm) (hw R κ u hu v hv eu.symm ev.symm)
  rw [← Z.rof_eq B hu' hv' eu'.symm ev'.symm] at P
  refine
    ⟨R, I, _, _, _, Φ, P, ?_, ?_, hRI, .inl ⟨rfl, rfl⟩, ⟨k8, by rw [term_one]; exact k9⟩,
      ?_, κ, κ', ?_, ?_, k10, by rw [term_one]; exact k11⟩
  · rintro _ ⟨s, -, rfl⟩; exact B.sub _ _ _
  · rw [Z.rof_eq B hu' hv' eu'.symm ev'.symm]; rintro _ ⟨s, -, rfl⟩; exact B.sub _ _ _
  · obtain ⟨J, h3, h4⟩ := (h1.wk hj).at_d (h1.wk hj).pos le_rfl
    rw [h3, A.disj _ _ _ h4 k9]
  · exact image_mono (Ioo_subset_Ioo hu.1.le hv.2.le)
  · rw [Z.rof_eq B hu' hv' eu'.symm ev'.symm];
    exact
      image_mono fun x hx =>
        ⟨(lt_min hu'.1 hv'.1).trans hx.1, hx.2.trans (max_lt hu'.2 hv'.2)⟩

end Sys
end MLC.SCov
