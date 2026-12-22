/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Forks.Cor4_3
public import LeanPool.PlanarHalvingLines.Segments.Base
public import LeanPool.PlanarHalvingLines.Segments.Lemma4_4
public import LeanPool.PlanarHalvingLines.Segments.Path
public import LeanPool.PlanarHalvingLines.Segments.Descendants
public import LeanPool.PlanarHalvingLines.Segments.Selection
public import LeanPool.PlanarHalvingLines.Segments.SegProps
public import LeanPool.PlanarHalvingLines.Boundary

/-! # Constructing the flag tree from slope addresses -/

@[expose] public section

namespace Halving.SlopeTree

open Finset Real
open Halving.Forks Halving.Segments

section Tree

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] (C : FlagConfig Φ)

open scoped Classical in
/-- The numerical tree used in the slope tree estimate. -/
noncomputable def tree : FlagTree Φ where
  μ := fun _ => 1 / (Fintype.card Φ : ℝ)
  μ_pos := fun _ => by have := C.card_pos'; positivity
  μ_sum := by
    have := C.card_pos'
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  key := fun i f => cidx C.θ i (C.S f)
  key_succ := fun i f => cidx_succ _ _ _
  key_zero := fun f f' => by
    rw [cidx_zero (C.rootS f).1 (C.rootS f).2, cidx_zero (C.rootS f').1 (C.rootS f').2]


open scoped Classical in
/-- The xn given by `(C.S f - C.θ) / 2`. -/
noncomputable def xn (f : Φ) : ℝ := (C.S f - C.θ) / 2

open scoped Classical in
theorem tree_key (i : ℕ) (f : Φ) : (tree C).key i f = cidx C.θ i (C.S f) := rfl

open scoped Classical in
theorem tree_key_floor (i : ℕ) (f : Φ) :
    (tree C).key i f = ⌊xn C f * 2 ^ i⌋ := by
  rw [tree_key]
  unfold cidx cw xn
  congr 1
  field_simp

open scoped Classical in
theorem mem_node_iff {n : ℕ} {f g : Φ} :
    g ∈ C.realTree.node n f ↔ cidx C.θ n (C.S g) = cidx C.θ n (C.S f) := by
  simp [FlagConfig.realTree, cellTree_node]

open scoped Classical in
theorem mem_cellP_iff {β : Type*} (P : Φ → β) {i : ℕ} {f g : Φ} :
    g ∈ (tree C).cellP P i f ↔ P g = P f ∧ g ∈ C.realTree.node i f := by
  rw [FlagTree.mem_cellP, mem_node_iff]; rfl

open scoped Classical in
theorem cellP_triv (i : ℕ) (f : Φ) :
    (tree C).cellP FlagTree.triv i f = C.realTree.node i f := by
  ext g; rw [mem_cellP_iff]; simp [FlagTree.triv]

open scoped Classical in
theorem mass_eq (s : Finset Φ) : (tree C).mass s = s.card / Fintype.card Φ := by
  simp only [FlagTree.mass, tree, Finset.sum_const, nsmul_eq_mul]; ring

open scoped Classical in
theorem cmP_eq {Np : ℕ} (P : Φ → Fin Np) (i : ℕ) (f : Φ) :
    (tree C).cmP P i f = ((univ.filter fun g => P g = P f ∧ g ∈ C.realTree.node i f).card : ℝ) /
      Fintype.card Φ := by
  unfold FlagTree.cmP
  rw [mass_eq]
  have e : (tree C).cellP P i f = univ.filter fun g => P g = P f ∧ g ∈ C.realTree.node i f := by
    ext g; rw [mem_cellP_iff]; simp
  rw [e]

open scoped Classical in
theorem cmP_triv_eq (i : ℕ) (f : Φ) :
    (tree C).cmP FlagTree.triv i f = (C.realTree.node i f).card / Fintype.card Φ := by
  unfold FlagTree.cmP
  rw [cellP_triv, mass_eq]

open scoped Classical in
theorem E_eq (g : Φ → ℝ) : (tree C).E g = (∑ f, g f) / Fintype.card Φ := by
  simp only [FlagTree.E, tree]
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun f _ => by ring

open scoped Classical in
theorem J_eq (i : ℕ) (f : Φ) : (tree C).J i f = C.realTree.inc i f / Real.log 2 := by
  have hN := C.card_pos'
  have h0 : (0 : ℝ) < (C.realTree.node i f).card := by
    exact_mod_cast C.realTree.node_card_pos i f
  have h1 : (0 : ℝ) < (C.realTree.node (i + 1) f).card := by
    exact_mod_cast C.realTree.node_card_pos (i + 1) f
  change -Real.logb 2 ((tree C).cmP FlagTree.triv (i + 1) f / (tree C).cmP FlagTree.triv i f) = _
  rw [cmP_triv_eq, cmP_triv_eq, div_div_div_cancel_right₀ hN.ne']
  unfold NodeTree.inc Real.logb
  rw [Real.log_div h1.ne' h0.ne', Real.log_div h0.ne' h1.ne']
  ring

open scoped Classical in
theorem card_sib (n : ℕ) (f : Φ) :
    ((C.realTree.sib n f).card : ℝ) =
      (C.realTree.node n f).card - (C.realTree.node (n + 1) f).card := by
  have h := Finset.card_sdiff_add_card_eq_card (C.realTree.node_succ_sub n f)
  unfold NodeTree.sib
  have : ((C.realTree.node n f \ C.realTree.node (n + 1) f).card : ℝ) +
      (C.realTree.node (n + 1) f).card = (C.realTree.node n f).card := by exact_mod_cast h
  linarith

open scoped Classical in
theorem left_eq (i : ℕ) (f : Φ) : (tree C).left i f =
    (if (tree C).IsLeft i f then ((C.realTree.node (i + 1) f).card : ℝ)
      else (C.realTree.sib i f).card) / (C.realTree.node i f).card := by
  have hN := C.card_pos'
  change (tree C).mass ((tree C).leftSet FlagTree.triv i f) / (tree C).cmP FlagTree.triv i f = _
  rw [cmP_triv_eq]
  split_ifs with hL
  · rw [← (tree C).cellP_succ_eq_left FlagTree.triv hL, cellP_triv, mass_eq,
      div_div_div_cancel_right₀ hN.ne']
  · have hr := (tree C).mass_right FlagTree.triv i f
    rw [← (tree C).cellP_succ_eq_right FlagTree.triv hL, cellP_triv, mass_eq] at hr
    unfold FlagTree.cmP at hr
    rw [cellP_triv, mass_eq] at hr
    have e : (tree C).mass ((tree C).leftSet FlagTree.triv i f) =
        ((C.realTree.node i f).card : ℝ) / Fintype.card Φ -
          ((C.realTree.node (i + 1) f).card : ℝ) / Fintype.card Φ := by linarith
    rw [e, card_sib, ← sub_div, div_div_div_cancel_right₀ hN.ne']

open scoped Classical in
theorem sb_eq (i : ℕ) (f : Φ) : (tree C).sb i f =
    min ((C.realTree.node (i + 1) f).card : ℝ) ((C.realTree.sib i f).card) /
      (C.realTree.node i f).card := by
  have h0 : (0 : ℝ) < (C.realTree.node i f).card := by
    exact_mod_cast C.realTree.node_card_pos i f
  have hs := card_sib C i f
  unfold FlagTree.sb
  rw [left_eq]
  have e : ∀ a : ℝ, 1 - a / (C.realTree.node i f).card =
      (((C.realTree.node i f).card : ℝ) - a) / (C.realTree.node i f).card := fun a => by
    field_simp
  rw [e, min_div_div_right h0.le]
  split_ifs
  · rw [hs]
  · rw [hs, min_comm]; congr 2; ring

open scoped Classical in
theorem sb_lt_iff (l : ℝ) (i : ℕ) (f : Φ) : (tree C).sb i f < l ↔ C.realTree.rare l i f := by
  have h0 : (0 : ℝ) < (C.realTree.node i f).card := by
    exact_mod_cast C.realTree.node_card_pos i f
  rw [sb_eq, div_lt_iff₀ h0]
  rfl

variable {τ : ℝ} (hτ : 1 ≤ τ * Fintype.card Φ)

open scoped Classical in
theorem lt_stopD_iff (n : ℕ) (f : Φ) :
    n < C.stopD hτ f ↔ τ * Fintype.card Φ < (C.realTree.node n f).card := by
  constructor
  · exact C.stopD_min hτ f
  · intro h
    by_contra hn
    push Not at hn
    have hsub := C.realTree.node_mono hn f
    have h1 := C.stopD_spec hτ f
    unfold FlagConfig.term at h1
    have : ((C.realTree.node n f).card : ℝ) ≤ (C.realTree.node (C.stopD hτ f) f).card := by
      exact_mod_cast Finset.card_le_card hsub
    linarith

open scoped Classical in
theorem isStop : (tree C).IsStop (C.stopD hτ) := by
  intro i f f' h
  have hmem : f' ∈ C.realTree.node i f := (mem_node_iff C).2 h
  rw [lt_stopD_iff, lt_stopD_iff, C.realTree.node_eq i f f' hmem]

open scoped Classical in
theorem lt_cmP_of_lt_stopD {i : ℕ} {f : Φ} (h : i < C.stopD hτ f) :
    τ < (tree C).cmP FlagTree.triv i f := by
  rw [cmP_triv_eq, lt_div_iff₀ C.card_pos']
  exact (lt_stopD_iff C hτ i f).1 h

open scoped Classical in
theorem sum_stopD_eq (f : Φ) (g : ℕ → ℝ) : ∑ i ∈ range (C.stopD hτ f), g i =
    ∑ n ∈ range C.D, if τ * Fintype.card Φ < (C.realTree.node n f).card then g n else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext n
  simp only [Finset.mem_range, Finset.mem_filter, ← lt_stopD_iff C hτ]
  have := C.stopD_le_D hτ f
  omega

open scoped Classical in
theorem E_rare (l : ℝ) :
    (tree C).E (fun f => ∑ i ∈ range (C.stopD hτ f),
        if (tree C).sb i f < l then (tree C).J i f else 0) =
      C.RR l τ / (Fintype.card Φ * Real.log 2) := by
  have hper : ∀ f, (∑ i ∈ range (C.stopD hτ f),
      if (tree C).sb i f < l then (tree C).J i f else 0) =
      (∑ n ∈ range C.D, if τ * Fintype.card Φ < (C.realTree.node n f).card ∧
        C.realTree.rare l n f then C.realTree.inc n f else 0) / Real.log 2 := by
    intro f
    rw [sum_stopD_eq C hτ f, Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h1 : τ * Fintype.card Φ < (C.realTree.node n f).card
    · by_cases h2 : C.realTree.rare l n f
      · have h2' : (tree C).sb n f < l := (sb_lt_iff C l n f).2 h2
        rw [ite_eq_left h1, ite_eq_left h2', ite_eq_left ⟨h1, h2⟩, J_eq]
      · have h2' : ¬ (tree C).sb n f < l := fun h => h2 ((sb_lt_iff C l n f).1 h)
        rw [ite_eq_left h1, ite_eq_right h2', ite_eq_right (fun h => h2 h.2), zero_div]
    · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.1), zero_div]
  rw [E_eq]
  simp_rw [hper]
  unfold FlagConfig.RR
  rw [← Finset.sum_div, div_div, mul_comm (Real.log 2)]

open scoped Classical in
theorem E_J_eq : (tree C).E (fun f => ∑ i ∈ range (C.stopD hτ f), (tree C).J i f) =
    C.SE hτ / (Fintype.card Φ * Real.log 2) := by
  have hN := C.card_pos'
  have hper : ∀ f, ∑ i ∈ range (C.stopD hτ f), (tree C).J i f =
      Real.log (Fintype.card Φ / (C.term hτ f).card) / Real.log 2 := by
    intro f
    change ∑ i ∈ range (C.stopD hτ f), (tree C).infoP FlagTree.triv i f = _
    rw [(tree C).sum_infoP FlagTree.triv, cmP_triv_eq, cmP_triv_eq, C.realTree.node_zero,
      Finset.card_univ]
    unfold FlagConfig.term
    have ht : (0 : ℝ) < (C.realTree.node (C.stopD hτ f) f).card := by
      exact_mod_cast C.realTree.node_card_pos _ _
    rw [div_self hN.ne', Real.logb_one]
    unfold Real.logb
    rw [Real.log_div ht.ne' hN.ne', Real.log_div hN.ne' ht.ne']
    ring
  rw [E_eq]
  simp_rw [hper]
  unfold FlagConfig.SE
  rw [← Finset.sum_div, div_div, mul_comm (Real.log 2)]

open scoped Classical in
theorem E_infoP_eq {Np : ℕ} (pt : Φ → Fin Np) :
    (tree C).E (fun f => ∑ i ∈ range (C.stopD hτ f), (tree C).infoP pt i f) =
      C.SEP hτ pt / (Fintype.card Φ * Real.log 2) := by
  have hN := C.card_pos'
  have hper : ∀ f, ∑ i ∈ range (C.stopD hτ f), (tree C).infoP pt i f =
      Real.log (((Finset.univ.filter (fun g => pt g = pt f)).card : ℝ) /
        (Finset.univ.filter (fun g => pt g = pt f ∧ C.term hτ g = C.term hτ f)).card) /
        Real.log 2 := by
    intro f
    rw [(tree C).sum_infoP pt, cmP_eq, cmP_eq]
    have e0 : (univ.filter fun g => pt g = pt f ∧ g ∈ C.realTree.node 0 f) =
        univ.filter fun g => pt g = pt f := by
      ext g; simp [C.realTree.node_zero]
    have e1 : (univ.filter fun g => pt g = pt f ∧ g ∈ C.realTree.node (C.stopD hτ f) f) =
        univ.filter fun g => pt g = pt f ∧ C.term hτ g = C.term hτ f := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, C.term_eq_iff hτ]
      rfl
    rw [e0, e1]
    have ha : (0 : ℝ) < (univ.filter fun g => pt g = pt f).card := by
      exact_mod_cast Finset.card_pos.2 ⟨f, by simp⟩
    have hb : (0 : ℝ) < (univ.filter fun g => pt g = pt f ∧ C.term hτ g = C.term hτ f).card := by
      exact_mod_cast Finset.card_pos.2 ⟨f, by simp⟩
    unfold Real.logb
    rw [Real.log_div ha.ne' hN.ne', Real.log_div hb.ne' hN.ne', Real.log_div ha.ne' hb.ne']
    ring
  rw [E_eq]
  simp_rw [hper]
  unfold FlagConfig.SEP
  rw [← Finset.sum_div, div_div, mul_comm (Real.log 2)]

end Tree

section Near

variable {Φ : Type} [Fintype Φ]

open scoped Classical in
/-- The zpt given by `fun _ => S f / 2`. -/
noncomputable def zpt (S : Φ → ℝ) (f : Φ) : Fin 1 → ℝ := fun _ => S f / 2

open scoped Classical in
/--
The filtered set `((univ.filter fun g => pt g = pt f ∧ zpt S g ∈ A).card : ℝ) / (univ.filter
fun g => pt g = pt f).card` used by `SlopeTree`.
-/
noncomputable def condLaw {Np : ℕ} (S : Φ → ℝ) (pt : Φ → Fin Np) (f : Φ)
    (A : Set (Fin 1 → ℝ)) : ℝ :=
  ((univ.filter fun g => pt g = pt f ∧ zpt S g ∈ A).card : ℝ) /
    (univ.filter fun g => pt g = pt f).card

variable {Np : ℕ} (S : Φ → ℝ) (pt : Φ → Fin Np)

open scoped Classical in
theorem fiber_pos (f : Φ) : (0 : ℝ) < (univ.filter fun g => pt g = pt f).card := by
  exact_mod_cast Finset.card_pos.2 ⟨f, by simp⟩

open scoped Classical in
theorem condLaw_mono (f : Φ) : Monotone (condLaw S pt f) := by
  intro A B hAB
  unfold condLaw
  apply div_le_div_of_nonneg_right _ (fiber_pos pt f).le
  apply Nat.cast_le.2
  apply Finset.card_le_card
  intro g hg
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
  exact ⟨hg.1, hAB hg.2⟩

open scoped Classical in
theorem condLaw_univ (f : Φ) : condLaw S pt f Set.univ = 1 := by
  unfold condLaw
  simp only [Set.mem_univ, and_true]
  exact div_self (fiber_pos pt f).ne'

open scoped Classical in
theorem condLaw_ge (f : Φ) {A : Set (Fin 1 → ℝ)} (hA : zpt S f ∈ A) :
    1 / ((univ.filter fun g => pt g = pt f).card : ℝ) ≤ condLaw S pt f A := by
  unfold condLaw
  have h1 : (1 : ℝ) ≤ (univ.filter fun g => pt g = pt f ∧ zpt S g ∈ A).card := by
    exact_mod_cast Finset.card_pos.2 ⟨f, by simp [hA]⟩
  exact div_le_div_of_nonneg_right h1 (fiber_pos pt f).le

open scoped Classical in
theorem condLaw_atom (f : Φ) {Mf : ℝ}
    (hM : ((univ.filter fun g => pt g = pt f).card : ℝ) ≤ Mf) :
    1 / Mf ≤ condLaw S pt f {zpt S f} :=
  (one_div_le_one_div_of_le (fiber_pos pt f) hM).trans (condLaw_ge S pt f (Set.mem_singleton _))

open scoped Classical in
theorem cidx_eq_floor (θ x : ℝ) (j : ℕ) : cidx θ j x = ⌊(x / 2 - θ / 2) * 2 ^ j⌋ := by
  unfold cidx cw
  congr 1
  field_simp

variable [DecidableEq Φ]

open scoped Classical in
theorem zpt_mem_cell (C : FlagConfig Φ) (j : ℕ) (f g : Φ) :
    zpt C.S g ∈ Boundary.cell (fun _ => C.θ / 2) j (zpt C.S f) ↔ g ∈ C.realTree.node j f := by
  rw [mem_node_iff, cidx_eq_floor, cidx_eq_floor]
  unfold Boundary.cell Boundary.cellIdx zpt
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun h => h 0, fun h _ => h⟩

open scoped Classical in
theorem condLaw_cell (C : FlagConfig Φ) (j : ℕ) (f : Φ) :
    condLaw C.S pt f (Boundary.cell (fun _ => C.θ / 2) j (zpt C.S f)) =
      (tree C).cmP pt j f / (tree C).cmP pt 0 f := by
  rw [cmP_eq, cmP_eq]
  unfold condLaw
  have hN := C.card_pos'
  have e1 : (univ.filter fun g => pt g = pt f ∧
      zpt C.S g ∈ Boundary.cell (fun _ => C.θ / 2) j (zpt C.S f)) =
      univ.filter fun g => pt g = pt f ∧ g ∈ C.realTree.node j f := by
    ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, zpt_mem_cell]
  have e0 : (univ.filter fun g => pt g = pt f ∧ g ∈ C.realTree.node 0 f) =
      univ.filter fun g => pt g = pt f := by
    ext g; simp [C.realTree.node_zero]
  rw [e1, e0, div_div_div_cancel_right₀ hN.ne']

open scoped Classical in
theorem countedFull_eq (C : FlagConfig Φ) (κ : ℝ) (j : ℕ) (f : Φ) :
    Boundary.countedFull (condLaw C.S pt f) κ (fun _ => C.θ / 2) (zpt C.S f) j =
      if Boundary.NearBdry κ (fun _ => C.θ / 2) j (zpt C.S f) then (tree C).infoP pt j f
      else 0 := by
  unfold Boundary.countedFull
  rw [condLaw_cell, condLaw_cell]
  have h0 := (tree C).cmP_pos pt 0 f
  have hj := (tree C).cmP_pos pt j f
  have hj1 := (tree C).cmP_pos pt (j + 1) f
  rw [div_div_div_cancel_right₀ h0.ne']
  by_cases h : Boundary.NearBdry κ (fun _ => C.θ / 2) j (zpt C.S f)
  · rw [ite_eq_left h, ite_eq_left h]
    unfold FlagTree.infoP FlagTree.pP
    rw [Real.logb_div hj.ne' hj1.ne', Real.logb_div hj1.ne' hj.ne']
    ring
  · rw [ite_eq_right h, ite_eq_right h]

open scoped Classical in
theorem near_aux (w s κ : ℝ) (j : ℕ)
    (h : |(s - w) * 2 ^ j - (⌊(s - w) * 2 ^ j⌋ + 1 / 2)| < κ) :
    s - (w + ⌊(s - w) * 2 ^ (j + 1)⌋ / 2 ^ (j + 1)) ≤ κ / 2 ^ j ∨
      w + ⌊(s - w) * 2 ^ (j + 1)⌋ / 2 ^ (j + 1) + 1 / 2 ^ (j + 1) - s ≤ κ / 2 ^ j := by
  have hP : (0 : ℝ) < 2 ^ j := by positivity
  set t : ℝ := (s - w) * 2 ^ j with ht
  have hfl : ⌊(s - w) * 2 ^ (j + 1)⌋ = ⌊2 * t⌋ := by congr 1; rw [ht, pow_succ]; ring
  have hk := floor_two_mul_div t
  have hcases : ⌊2 * t⌋ = 2 * ⌊t⌋ ∨ ⌊2 * t⌋ = 2 * ⌊t⌋ + 1 := by omega
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have hs : s = w + t / 2 ^ j := by rw [ht, mul_div_cancel_right₀ _ hP.ne']; ring
  rw [hfl]
  rcases hcases with hc | hc
  · right
    rw [hc]; push_cast
    have e : w + 2 * (⌊t⌋ : ℝ) / 2 ^ (j + 1) + 1 / 2 ^ (j + 1) - s =
        ((⌊t⌋ : ℝ) + 1 / 2 - t) / 2 ^ j := by
      rw [hs, pow_succ]; field_simp; ring
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) hP.le
  · left
    rw [hc]; push_cast
    have e : s - (w + (2 * (⌊t⌋ : ℝ) + 1) / 2 ^ (j + 1)) =
        (t - ((⌊t⌋ : ℝ) + 1 / 2)) / 2 ^ j := by
      rw [hs, pow_succ]; field_simp; ring
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) hP.le

open scoped Classical in
theorem nearBdry_of_near (C : FlagConfig Φ) {κ : ℝ} {j : ℕ} {f : Φ}
    (h : (tree C).Near (xn C) κ j f) :
    Boundary.NearBdry κ (fun _ => C.θ / 2) j (zpt C.S f) := by
  right
  refine ⟨0, ?_⟩
  unfold FlagTree.Near at h
  rw [tree_key_floor] at h
  unfold xn at h
  have e : (C.S f - C.θ) / 2 = C.S f / 2 - C.θ / 2 := by ring
  rw [e] at h
  unfold Boundary.lo Boundary.cellIdx zpt
  exact near_aux (C.θ / 2) (C.S f / 2) κ j h

open scoped Classical in
theorem near_le_counted (C : FlagConfig Φ) (κ : ℝ) (j : ℕ) (f : Φ) :
    (if (tree C).Near (xn C) κ j f then (tree C).infoP pt j f else 0) ≤
      Boundary.countedFull (condLaw C.S pt f) κ (fun _ => C.θ / 2) (zpt C.S f) j := by
  rw [countedFull_eq]
  by_cases h : (tree C).Near (xn C) κ j f
  · rw [ite_eq_left h, ite_eq_left (nearBdry_of_near C h)]
  · rw [ite_eq_right h]
    split_ifs
    · exact (tree C).infoP_nonneg pt j f
    · exact le_rfl

open scoped Classical in
theorem cell_succ_subset {k : ℕ} (ω z : Fin k → ℝ) (j : ℕ) :
    Boundary.cell ω (j + 1) z ⊆ Boundary.cell ω j z := by
  intro y hy c
  have h := hy c
  unfold Boundary.cellIdx at h ⊢
  have e : ∀ x : ℝ, (x - ω c) * 2 ^ (j + 1) = 2 * ((x - ω c) * 2 ^ j) := fun x => by ring
  rw [e, e] at h
  rw [← floor_two_mul_div, ← floor_two_mul_div ((z c - ω c) * 2 ^ j), h]

open scoped Classical in
theorem countedFull_nonneg {k : ℕ} {σ : Set (Fin k → ℝ) → ℝ} (hσ : Monotone σ) {z : Fin k → ℝ}
    (hz : 0 < σ {z}) (κ : ℝ) (ω : Fin k → ℝ) (j : ℕ) :
    0 ≤ Boundary.countedFull σ κ ω z j := by
  unfold Boundary.countedFull
  split_ifs
  · have h1 : 0 < σ (Boundary.cell ω (j + 1) z) :=
      hz.trans_le (hσ (Set.singleton_subset_iff.2 (Boundary.mem_cell_self ω z (j + 1))))
    have h2 : σ (Boundary.cell ω (j + 1) z) ≤ σ (Boundary.cell ω j z) :=
      hσ (cell_succ_subset ω z j)
    apply Real.logb_nonneg one_lt_two
    rw [le_div_iff₀ h1]; linarith
  · exact le_rfl

open scoped Classical in
theorem cellIdx_shift (w : ℝ) (n : ℤ) (i : ℕ) (y : Fin 1 → ℝ) (c : Fin 1) :
    Boundary.cellIdx (fun _ => w + n / 2) (i + 1) y c =
      Boundary.cellIdx (fun _ => w) (i + 1) y c - n * 2 ^ i := by
  unfold Boundary.cellIdx
  rw [← Int.floor_sub_intCast]
  congr 1
  push_cast
  rw [pow_succ]; ring

open scoped Classical in
theorem cell_shift (w : ℝ) (n : ℤ) (i : ℕ) (y : Fin 1 → ℝ) :
    Boundary.cell (fun _ => w + n / 2) (i + 1) y = Boundary.cell (fun _ => w) (i + 1) y := by
  ext x
  simp only [Boundary.cell, Set.mem_ofPred_eq, cellIdx_shift]
  constructor
  · intro h c; have := h c; omega
  · intro h c; have := h c; omega

open scoped Classical in
theorem lo_shift (w : ℝ) (n : ℤ) (i : ℕ) (y : Fin 1 → ℝ) (c : Fin 1) :
    Boundary.lo (fun _ => w + n / 2) (i + 1) y c = Boundary.lo (fun _ => w) (i + 1) y c := by
  unfold Boundary.lo
  rw [cellIdx_shift]
  push_cast
  rw [pow_succ]; field_simp; ring

open scoped Classical in
theorem countedFull_shift (σ : Set (Fin 1 → ℝ) → ℝ) (κ w : ℝ) (n : ℤ) (i : ℕ) (z : Fin 1 → ℝ) :
    Boundary.countedFull σ κ (fun _ => w + n / 2) z (i + 1) =
      Boundary.countedFull σ κ (fun _ => w) z (i + 1) := by
  have hN : Boundary.NearBdry κ (fun _ => w + n / 2) (i + 1) z ↔
      Boundary.NearBdry κ (fun _ => w) (i + 1) z := by
    unfold Boundary.NearBdry Boundary.NearCellBdry
    simp only [lo_shift]
  unfold Boundary.countedFull
  rw [cell_shift, cell_shift]
  by_cases h : Boundary.NearBdry κ (fun _ => w) (i + 1) z
  · rw [ite_eq_left (hN.2 h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hN.1 h')), ite_eq_right h]

open scoped Classical in
theorem E_infoP_le_one (C : FlagConfig Φ) (i : ℕ) :
    (tree C).E (fun f => (tree C).infoP pt i f) ≤ 1 := by
  have h := (tree C).sum_le_sum_of_cellP pt i (fun _ => 1) (fun f => (tree C).infoP pt i f)
    (fun _ => 1) (fun _ _ _ => rfl) (fun _ => zero_le_one) ?_
  · simp only [mul_one] at h
    unfold FlagTree.E
    calc _ ≤ ∑ ω, (tree C).μ ω := h
      _ = 1 := (tree C).μ_sum
  · intro ω₀ _
    rw [(tree C).sum_cellP_infoP pt i ω₀]
    simp only [mul_one]
    have e : ∑ ω ∈ (tree C).cellP pt i ω₀, (tree C).μ ω = (tree C).cmP pt i ω₀ := rfl
    rw [e]
    have hb : binEntropy ((tree C).leftP pt i ω₀) / Real.log 2 ≤ 1 := by
      rw [div_le_one (Real.log_pos one_lt_two)]; exact Real.binEntropy_le_log_two
    have := (tree C).cmP_pos pt i ω₀
    nlinarith

open scoped Classical in
theorem near_sum_le (C : FlagConfig Φ) {τ : ℝ} (hτ : 1 ≤ τ * Fintype.card Φ) (κ : ℝ) (n : ℤ)
    (f : Φ) :
    (∑ i ∈ range (C.stopD hτ f), if (tree C).Near (xn C) κ i f then
        (tree C).infoP pt i f else 0) ≤
      (tree C).infoP pt 0 f + ∑ j ∈ range C.D,
        Boundary.countedFull (condLaw C.S pt f) κ (fun _ => C.θ / 2 + n / 2) (zpt C.S f) j := by
  set g : ℕ → ℝ := fun i => if (tree C).Near (xn C) κ i f then
    (tree C).infoP pt i f else 0 with hg
  set h : ℕ → ℝ := fun j =>
    Boundary.countedFull (condLaw C.S pt f) κ (fun _ => C.θ / 2 + n / 2) (zpt C.S f) j with hh
  have hz : 0 < condLaw C.S pt f {zpt C.S f} :=
    lt_of_lt_of_le (by have := fiber_pos pt f; positivity)
      (condLaw_atom C.S pt f (Mf := ((univ.filter fun g => pt g = pt f).card : ℝ)) le_rfl)
  have hnn : ∀ j, 0 ≤ h j := fun j => countedFull_nonneg (condLaw_mono C.S pt f) hz κ _ j
  have hle : ∀ i, g (i + 1) ≤ h (i + 1) := by
    intro i
    simp only [hg, hh]
    rw [countedFull_shift]
    exact near_le_counted pt C κ (i + 1) f
  have hg0 : g 0 ≤ (tree C).infoP pt 0 f := by
    simp only [hg]
    split_ifs
    · exact le_rfl
    · exact (tree C).infoP_nonneg pt 0 f
  have hD := C.stopD_le_D hτ f
  have hsumD : 0 ≤ ∑ j ∈ range C.D, h j := Finset.sum_nonneg fun j _ => hnn j
  rcases Nat.eq_zero_or_eq_succ_pred (C.stopD hτ f) with h0 | hs
  · rw [h0, Finset.sum_range_zero]
    have := (tree C).infoP_nonneg pt 0 f
    linarith
  · set s := (C.stopD hτ f).pred with hsdef
    rw [hs, Finset.sum_range_succ']
    have h1 : ∑ i ∈ range s, g (i + 1) ≤ ∑ i ∈ range s, h (i + 1) :=
      Finset.sum_le_sum fun i _ => hle i
    have h2 : ∑ i ∈ range s, h (i + 1) + h 0 ≤ ∑ j ∈ range C.D, h j := by
      rw [← Finset.sum_range_succ']
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        rw [Finset.mem_range] at hj ⊢
        omega
      · intro j _ _; exact hnn j
    have := hnn 0
    linarith

end Near

open scoped Classical in
/-- The dsh given by `fun c => ω₀ c + (a c : ℝ) / 2 ^ J`. -/
noncomputable def dsh {k : ℕ} (ω₀ : Fin k → ℝ) (J : ℕ) (a : Fin k → Fin (2 ^ J)) : Fin k → ℝ :=
  fun c => ω₀ c + (a c : ℝ) / 2 ^ J

open scoped Classical in
/-- The uniform condition on eq3 2 disc hyp used in the slope tree argument. -/
def Eq32DiscHyp : Prop :=
  ∀ {k : ℕ} (σ : Set (Fin k → ℝ) → ℝ), Monotone σ → σ Set.univ ≤ 1 →
    ∀ {κ D₀ : ℝ}, 0 < κ → κ ≤ 1 → ∀ (ω₀ z : Fin k → ℝ), (2 : ℝ) ^ (-D₀) ≤ σ {z} →
    ∀ {J J' : ℕ}, J' ≤ J → (∀ c, ∀ n : ℤ, z c ≠ ω₀ c + n / 2 ^ J) →
    (∑ a : Fin k → Fin (2 ^ J), ∑ j ∈ range J',
        Boundary.countedFull σ κ (dsh ω₀ J a) z j) / (2 ^ J) ^ k ≤
      36 * k * κ * (1 + Real.logb 2 (1 / κ)) * D₀ + 8 * k * D₀ * 2 ^ J' / 2 ^ J

end Halving.SlopeTree
