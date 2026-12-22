/-
Copyright (c) 2026 Qiyuan (Alex) Gu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiyuan (Alex) Gu
-/
module

public import LeanPool.PlanarHalvingLines.Forks.Cor4_3

/-! # Activity and representative values at nodes -/

@[expose] public section

namespace Halving.Forks

open Finset Real

/--
The activity data data used by `Forks`, carrying `act`, `act_nonneg`, `act_le_one`,
`act_mono`, `act_itv`.
-/
structure ActData {Φ : Type} [Fintype Φ] [DecidableEq Φ] (C : FlagConfig Φ) (p : ℝ) (CA : ℝ → ℝ)
    (b : ℝ) where
  /-- The activity component of `ActData`, of type `ℝ → ℝ → ℝ`. -/
  act : ℝ → ℝ → ℝ
  act_nonneg : ∀ x y, 0 ≤ act x y
  act_le_one : ∀ x y, act x y ≤ 1
  act_mono : ∀ x y x' y', x' ≤ x → y ≤ y' → act x y ≤ act x' y'
  act_itv : ∀ t, 2 * b ≤ act (C.u t) (C.v t)
  h4 : ∀ q, p < q → ∀ (κ : Type) (s : Finset κ) (J : κ → ℝ × ℝ) (x y : ℝ),
    (∀ i ∈ s, x ≤ (J i).1 ∧ (J i).1 ≤ (J i).2 ∧ (J i).2 ≤ y) →
    (∀ i ∈ s, ∀ j ∈ s, i ≠ j → (J i).2 ≤ (J j).1 ∨ (J j).2 ≤ (J i).1) →
    ∑ i ∈ s, act (J i).1 (J i).2 ^ q ≤ CA q * act x y ^ q

/-- The with representative data in the activity data construction. -/
def ActData.withRep {Φ : Type} [Fintype Φ] [DecidableEq Φ] {C : FlagConfig Φ} {p : ℝ}
    {CA : ℝ → ℝ} {b : ℝ} (G : ActData C p CA b) (ω : Fin C.m → Φ) (hω : ∀ t, C.itv (ω t) = t) :
    ActData (C.withRep ω hω) p CA b where
  act := G.act
  act_nonneg := G.act_nonneg
  act_le_one := G.act_le_one
  act_mono := G.act_mono
  act_itv := G.act_itv
  h4 := G.h4

namespace FlagConfig

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] (C : FlagConfig Φ)

theorem uv (t : Fin C.m) : C.u t ≤ C.v t := le_trans (C.hr t).1 (C.hr t).2

theorem u_mono {t t' : Fin C.m} (h : t ≤ t') : C.u t ≤ C.u t' := by
  rcases h.lt_or_eq with h | h
  · exact le_trans (C.uv t) (C.disj t t' h)
  · rw [h]

theorem v_mono {t t' : Fin C.m} (h : t ≤ t') : C.v t ≤ C.v t' := by
  rcases h.lt_or_eq with h | h
  · exact le_trans (C.disj t t' h) (C.uv t')
  · rw [h]

theorem r_mono {t t' : Fin C.m} (h : t ≤ t') : C.r t ≤ C.r t' := by
  rcases h.lt_or_eq with h | h
  · exact le_trans (C.hr t).2 (le_trans (C.disj t t' h) (C.hr t').1)
  · rw [h]

theorem rep_contig {n : ℕ} {t1 t2 t3 : Fin C.m} (h12 : t1 ≤ t2) (h23 : t2 ≤ t3)
    (h1 : t1 ∈ C.repTree.node n t3) : t2 ∈ C.repTree.node n t3 := by
  change t1 ∈ Finset.univ.filter (fun j => cidx C.θ n (C.r j) = cidx C.θ n (C.r t3)) at h1
  change t2 ∈ Finset.univ.filter (fun j => cidx C.θ n (C.r j) = cidx C.θ n (C.r t3))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 ⊢
  have m1 := @mem_cell C.θ n (C.r t1)
  have m3 := @mem_cell C.θ n (C.r t3)
  rw [h1] at m1
  rw [cidx_eq_iff]
  exact ⟨le_trans m1.1 (C.r_mono h12), lt_of_le_of_lt (C.r_mono h23) m3.2⟩

theorem contig_order {V W : Finset (Fin C.m)}
    (hVc : ∀ a b c, a ≤ b → b ≤ c → a ∈ V → c ∈ V → b ∈ V)
    (hWc : ∀ a b c, a ≤ b → b ≤ c → a ∈ W → c ∈ W → b ∈ W)
    (hd : Disjoint V W) (hV : V.Nonempty) (hW : W.Nonempty) :
    V.max' hV < W.min' hW ∨ W.max' hW < V.min' hV := by
  have hVW : ∀ x ∈ V, x ∉ W := fun x hx hx' => Finset.disjoint_left.mp hd hx hx'
  rcases lt_or_gt_of_ne (show V.min' hV ≠ W.min' hW from fun h =>
      hVW _ (V.min'_mem hV) (by rw [h]; exact W.min'_mem hW)) with h | h
  · left
    by_contra hc
    push Not at hc
    exact hVW _ (hVc _ _ _ h.le hc (V.min'_mem hV) (V.max'_mem hV)) (W.min'_mem hW)
  · right
    by_contra hc
    push Not at hc
    exact hVW _ (V.min'_mem hV) (hWc _ _ _ h.le hc (W.min'_mem hW) (W.max'_mem hW))

theorem rep_node_contig (n : ℕ) (t : Fin C.m) :
    ∀ a b c, a ≤ b → b ≤ c → a ∈ C.repTree.node n t → c ∈ C.repTree.node n t →
      b ∈ C.repTree.node n t := by
  intro a b c hab hbc ha hc
  have e := C.repTree.node_eq _ _ _ hc
  rw [← e] at ha ⊢
  exact C.rep_contig hab hbc ha

end FlagConfig

namespace FlagConfig

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] (C : FlagConfig Φ)
variable {p b : ℝ} {CA : ℝ → ℝ} (G : ActData C p CA b)

/-- The sval given by `if h : V.Nonempty then G.act (C.u (V.min' h)) (C.v (V.max' h)) else 0`. -/
noncomputable def sval (V : Finset (Fin C.m)) : ℝ :=
  if h : V.Nonempty then G.act (C.u (V.min' h)) (C.v (V.max' h)) else 0

include G in
theorem sval_eq {V : Finset (Fin C.m)} (h : V.Nonempty) :
    C.sval G V = G.act (C.u (V.min' h)) (C.v (V.max' h)) := by
  unfold sval; rw [dite_eq_left h]

theorem node_nonempty (n : ℕ) (t : Fin C.m) : (C.repTree.node n t).Nonempty :=
  ⟨t, C.repTree.mem_node n t⟩

theorem sval_ge (n : ℕ) (t : Fin C.m) : 2 * b ≤ C.sval G (C.repTree.node n t) := by
  have hV := C.node_nonempty n t
  rw [C.sval_eq G hV]
  set V := C.repTree.node n t
  refine le_trans (G.act_itv (V.min' hV)) (G.act_mono _ _ _ _ le_rfl ?_)
  exact C.v_mono (V.min'_le _ (V.max'_mem hV))

theorem sval_mono (n : ℕ) (t : Fin C.m) :
    C.sval G (C.repTree.node (n + 1) t) ≤ C.sval G (C.repTree.node n t) := by
  have hV := C.node_nonempty n t
  have hW := C.node_nonempty (n + 1) t
  rw [C.sval_eq G hV, C.sval_eq G hW]
  have hsub := C.repTree.node_succ_sub n t
  apply G.act_mono
  · exact C.u_mono (Finset.min'_subset hW hsub)
  · exact C.v_mono (Finset.max'_subset hW hsub)

theorem sval_root : C.sval G Finset.univ ≤ 1 := by
  unfold sval; split_ifs
  · exact G.act_le_one _ _
  · norm_num

theorem hypA_of_act (hb : 0 < b) {q : ℝ} (hq : p < q) (hq0 : 0 < q) :
    C.repTree.HypA (C.sval G) q (CA q) := by
  classical
  intro n i F t ht hF hdisj
  set V := C.repTree.node n i with hVdef
  have hV := C.node_nonempty n i
  have hsV : 0 < C.sval G V := lt_of_lt_of_le (by linarith) (C.sval_ge G n i)
  have hmem : ∀ W ∈ F, W.Nonempty ∧ (∃ n' j, W = C.repTree.node n' j) ∧ W ⊆ V := by
    intro W hW
    obtain ⟨⟨n', j, rfl⟩, hsub, _⟩ := hF W hW
    exact ⟨C.node_nonempty n' j, ⟨n', j, rfl⟩, hsub⟩
  let J : F → ℝ × ℝ := fun W =>
    (C.u (W.val.min' (hmem W W.property).1), C.v (W.val.max' (hmem W W.property).1))
  have h4 := G.h4 q hq F F.attach J (C.u (V.min' hV)) (C.v (V.max' hV))
    (by
      rintro ⟨W, hW⟩ _
      obtain ⟨hWn, _, hWV⟩ := hmem W hW
      refine ⟨C.u_mono (Finset.min'_subset hWn hWV), ?_, C.v_mono (Finset.max'_subset hWn hWV)⟩
      exact le_trans (C.uv _) (C.v_mono (W.min'_le _ (W.max'_mem hWn))))
    (by
      rintro ⟨W, hW⟩ _ ⟨W', hW'⟩ _ hne
      have hne' : W ≠ W' := fun h => hne (Subtype.ext h)
      obtain ⟨hWn, ⟨n1, j1, rfl⟩, _⟩ := hmem W hW
      obtain ⟨hWn', ⟨n2, j2, rfl⟩, _⟩ := hmem W' hW'
      have hd := hdisj hW hW' hne'
      rcases C.contig_order (C.rep_node_contig n1 j1) (C.rep_node_contig n2 j2) hd hWn hWn' with
          h | h
      · left; exact C.disj _ _ h
      · right; exact C.disj _ _ h)
  have hterm : ∀ W : F, (t * C.sval G V) ^ q ≤ G.act (J W).1 (J W).2 ^ q := by
    intro W
    have h1 := (hF W W.property).2.2
    rw [C.sval_eq G (hmem W W.property).1] at h1
    exact Real.rpow_le_rpow (by positivity) h1 hq0.le
  have hsum : (F.card : ℝ) * (t * C.sval G V) ^ q ≤ CA q * C.sval G V ^ q := by
    rw [← Finset.card_attach, ← nsmul_eq_mul, ← Finset.sum_const]
    refine le_trans (Finset.sum_le_sum fun W _ => hterm W) ?_
    rw [C.sval_eq G hV]
    exact h4
  rw [Real.mul_rpow ht.le hsV.le] at hsum
  have hpos : 0 < C.sval G V ^ q := Real.rpow_pos_of_pos hsV q
  have htq : 0 < t ^ q := Real.rpow_pos_of_pos ht q
  rw [Real.rpow_neg ht.le, ← div_eq_mul_inv, le_div_iff₀ htq]
  nlinarith

end FlagConfig

theorem cidx_div (θ : ℝ) (n d : ℕ) (x : ℝ) : cidx θ (n + d) x / 2 ^ d = cidx θ n x := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', ← Int.ediv_ediv_of_nonneg (by norm_num : (0 : ℤ) ≤ 2), ← add_assoc,
      cidx_succ, ih]

namespace FlagConfig

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] (C : FlagConfig Φ)
variable {p b : ℝ} {CA : ℝ → ℝ} (G : ActData C p CA b)

/-- The lemma4 2data data in the flag config construction. -/
noncomputable def lemma42Data (hb : 0 < b) (hp : 0 < p) {CB : ℝ → ℝ}
    (hB : ∀ (ω : Fin C.m → Φ) (hω : ∀ t, C.itv (ω t) = t) (ξ : ℝ), 0 < ξ →
      (C.withRep ω hω).repTree.HypB (C.sval G) ξ (CB ξ)) :
    Lemma42Data C p CA CB where
  b := b
  hb := hb
  s := C.sval G
  s2b := fun ω hω => (C.withRep ω hω).sval_ge (G.withRep ω hω)
  smono := fun ω hω => (C.withRep ω hω).sval_mono (G.withRep ω hω)
  sroot := C.sval_root G
  hA := fun ω hω q hq => (C.withRep ω hω).hypA_of_act (G.withRep ω hω) hb hq (by linarith)
  hB := hB

end FlagConfig

end Halving.Forks
