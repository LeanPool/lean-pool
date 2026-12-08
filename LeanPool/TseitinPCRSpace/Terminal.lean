/-
Copyright (c) 2026 Yuki Obuchi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuki Obuchi
-/
module

-- Upstream code is MIT-licensed. The entry module includes the license text.
-- Modified for Lean Pool.

public import LeanPool.TseitinPCRSpace.LemmaB
public import LeanPool.TseitinPCRSpace.Reduction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push

/-!
# Terminal separation: `4 s ≥ ρ_W(G)`

Paper: Lemma 4.2 (rank form), Theorem 5.1 and Theorem A.

* `lemmaB_rank_core`: lemma B in rank-only form. No expansion, no `|B| ≤ K r(B)`, no
  `|D| ≤ N/2`, not even `D ≠ V` or connectivity: the house over `enc(D, Y)` with a
  well-formed `φ'` lies in `S`, `r(Y) ≤ 4 s` (linear rank) and `|φ'| ≤ 2 s`.
* `lemmaB_rank`: the same with `G` connected and `D ≠ V`, stated with the cographic rank
  `cycleRank` and with the nonemptiness of the new house.
* `rhoW`: `ρ_W(G) = min { r(Y) : every component of G − Y meets W in at most ⌈|W|/2⌉ }`.
* `terminal_semantic`: layer 1 (semantic refutations), `ρ_W(G) ≤ 4 s` for `|W| ≥ 2`.
* `terminal_pcr`: layer 2 (PCR refutations over any field) through `toSemantic`.
* `terminal_all_vertices`: `W = V`.
-/

@[expose] public section

namespace TseitinPCRSpace

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem linRank_union_le (A B : Finset (Edge G)) :
    linRank G (A ∪ B) ≤ linRank G A + linRank G B := by
  have h := (linRankFn G).submod A B
  simp only [linRankFn_r] at h
  omega

theorem linRank_le_card (A : Finset (Edge G)) : linRank G A ≤ A.card :=
  (linRankFn G).le_card A

/-! ## Lemma B, rank-only form -/

/-- Lemma B, rank-only form (paper: Lemma 4.2). -/
theorem lemmaB_rank_core (χ : V → ZMod 2) (D : Finset V)
    (φ : Finset (PairClause G)) (hφ : WellFormed G φ)
    (M0 : Finset (Monomial G)) (S : Set (Assignment G)) (hS : IsCellUnion G M0 S)
    (hsub : house G χ D φ ⊆ S) :
    ∃ (Y : Finset (Edge G)) (φ' : Finset (PairClause G)), WellFormed G φ' ∧
      house G χ (enclosed G D Y) φ' ⊆ S ∧
      linRank G Y ≤ 4 * M0.card ∧ φ'.card ≤ 2 * M0.card := by
  obtain ⟨X, P, φ', narrow, wide, hwf, hcont, hsum, hrank, hP, hclauses, _⟩ :=
    exists_compressed_house G χ D φ hφ M0 S hS hsub
  have hUnion := linRank_union_le G X P
  have hRankP := linRank_le_card G P
  exact ⟨X ∪ P, φ', hwf, hcont, by omega, by omega⟩

/-- Lemma B, rank-only form, for connected `G` and `D ≠ V`, with the cographic rank and the
nonemptiness of the new house (paper: Lemma 4.2 and Lemma 3.4). -/
theorem lemmaB_rank (hconn : G.Connected) (χ : V → ZMod 2) (D : Finset V)
    (hD : D ≠ Finset.univ) (φ : Finset (PairClause G)) (hφ : WellFormed G φ)
    (M0 : Finset (Monomial G)) (S : Set (Assignment G)) (hS : IsCellUnion G M0 S)
    (hsub : house G χ D φ ⊆ S) :
    ∃ (Y : Finset (Edge G)) (φ' : Finset (PairClause G)),
      cycleRank G (Y : Set (Edge G)) ≤ 4 * (M0.card : ℤ) ∧ φ'.card ≤ 2 * M0.card ∧
      WellFormed G φ' ∧ enclosed G D Y ⊆ D ∧
      (house G χ (enclosed G D Y) φ').Nonempty ∧ house G χ (enclosed G D Y) φ' ⊆ S := by
  obtain ⟨Y, φ', hwf, hcont, hrk, hcard⟩ := lemmaB_rank_core G χ D φ hφ M0 S hS hsub
  have hencne : enclosed G D Y ≠ Finset.univ := by
    intro henc
    apply hD
    exact Finset.eq_univ_of_forall fun v =>
      enclosed_subset G D Y (henc ▸ Finset.mem_univ v)
  have h1 := linRank_eq_cycleRank G hconn Y
  have h2 : (linRank G Y : ℤ) ≤ 4 * (M0.card : ℤ) := by exact_mod_cast hrk
  refine ⟨Y, φ', by omega, hcard, hwf, enclosed_subset G D Y,
    house_nonempty G hconn χ _ hencne φ' hwf, hcont⟩

/-! ## The terminal separation rank `ρ_W(G)` -/

/-- `Y` is a balanced cut for the terminals `W`: every component of `G − Y` contains at most
`⌈|W|/2⌉` terminals (a set `A ⊆ W` of terminals reachable from one vertex has
`|A| ≤ ⌈|W|/2⌉`). -/
def IsBalancedCut (W : Finset V) (Y : Finset (Edge G)) : Prop :=
  ∀ (v : V) (A : Finset V), A ⊆ W →
    (∀ w ∈ A, (G.deleteEdges (Subtype.val '' (Y : Set (Edge G)))).Reachable v w) →
    A.card ≤ (W.card + 1) / 2

omit [DecidableEq V] in
theorem reachable_deleteEdges_univ_eq {v w : V}
    (h : (G.deleteEdges (Subtype.val '' ((Finset.univ : Finset (Edge G)) : Set (Edge G)))).Reachable
      v w) : v = w := by
  obtain ⟨p⟩ := h
  cases p with
  | nil => rfl
  | cons hadj _ =>
    exfalso
    rw [SimpleGraph.deleteEdges_adj] at hadj
    exact hadj.2 ⟨⟨_, (SimpleGraph.mem_edgeSet G).mpr hadj.1⟩, by simp, rfl⟩

omit [DecidableEq V] in
/-- Deleting all edges gives a balanced cut (so the minimum below is over a nonempty
family, for every `W`). -/
theorem univ_isBalancedCut (W : Finset V) : IsBalancedCut G W Finset.univ := by
  classical
  intro v A hAW hA
  have h1 : A.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    exact (reachable_deleteEdges_univ_eq G (hA a ha)).symm.trans
      (reachable_deleteEdges_univ_eq G (hA b hb))
  have h2 := Finset.card_le_card hAW
  omega

omit [DecidableEq V] [DecidableRel G.Adj] [Fintype V] in
/-- Sanity check of the definition: for connected `G` and `|W| ≥ 2`, deleting no edge is not
a balanced cut. -/
theorem not_isBalancedCut_empty (hconn : G.Connected) (W : Finset V) (hW : 2 ≤ W.card) :
    ¬ IsBalancedCut G W ∅ := by
  intro hb
  obtain ⟨v, -⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
  have h := hb v W (Finset.Subset.refl _) (fun w _ => by
    simp only [Finset.coe_empty, Set.image_empty, SimpleGraph.deleteEdges_empty]
    exact hconn.preconnected v w)
  omega

open Classical in
/-- `ρ_W(G) = min { r(Y) : Y is a balanced cut for W }` with the cographic rank. -/
noncomputable def rhoW (W : Finset V) : ℤ :=
  ((Finset.univ.filter (IsBalancedCut G W)).image
    (fun Y : Finset (Edge G) => cycleRank G (Y : Set (Edge G)))).min'
    ((Finset.filter_nonempty_iff.mpr
      ⟨Finset.univ, Finset.mem_univ _, univ_isBalancedCut G W⟩).image _)

omit [DecidableEq V] in
theorem rhoW_le (W : Finset V) (Y : Finset (Edge G)) (hY : IsBalancedCut G W Y) :
    rhoW G W ≤ cycleRank G (Y : Set (Edge G)) := by
  classical
  unfold rhoW
  apply Finset.min'_le
  exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hY⟩)

omit [DecidableEq V] in
theorem exists_rhoW_eq (W : Finset V) :
    ∃ Y : Finset (Edge G), IsBalancedCut G W Y ∧ cycleRank G (Y : Set (Edge G)) = rhoW G W := by
  classical
  unfold rhoW
  have hm := Finset.min'_mem ((Finset.univ.filter (IsBalancedCut G W)).image
    (fun Y : Finset (Edge G) => cycleRank G (Y : Set (Edge G))))
    ((Finset.filter_nonempty_iff.mpr
      ⟨Finset.univ, Finset.mem_univ _, univ_isBalancedCut G W⟩).image _)
  obtain ⟨Y, hY, hYeq⟩ := Finset.mem_image.mp hm
  exact ⟨Y, (Finset.mem_filter.mp hY).2, hYeq⟩

/-! ## Terminal separation, layer 1 -/

/-- The dynamics with the invariant `|D_t ∩ W| ≤ ⌊|W|/2⌋ − 1`, under the assumption that
no balanced cut has rank at most `4 s`. -/
theorem terminal_invariant (hconn : G.Connected) (χ : V → ZMod 2) (W : Finset V)
    (hW : 2 ≤ W.card) (s : ℕ) (R : SemanticRefutation G χ s)
    (hno : ∀ Y : Finset (Edge G), IsBalancedCut G W Y →
      4 * (s : ℤ) < cycleRank G (Y : Set (Edge G))) :
    ∀ t ≤ R.len, ∃ (D : Finset V) (φ : Finset (PairClause G)), WellFormed G φ ∧
      house G χ D φ ⊆ R.S t ∧ (D ∩ W).card + 1 ≤ W.card / 2 := by
  classical
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨∅, ∅, ⟨fun c hc => absurd hc (Finset.notMem_empty c), ?_⟩, ?_, ?_⟩
    · unfold RankFn.Indep suppUnion
      rw [Finset.biUnion_empty, (linRankFn G).empty, Finset.card_empty]
    · rw [R.start]
      exact Set.subset_univ _
    · rw [Finset.empty_inter, Finset.card_empty]
      omega
  | succ t ih =>
    intro ht
    obtain ⟨D, φ, hφ, hsub, hDW⟩ := ih (by omega)
    rcases R.step t (by omega) with hstep | ⟨u, hu⟩
    · exact ⟨D, φ, hφ, hsub.trans hstep, hDW⟩
    · have hsub1 : house G χ (insert u D) φ ⊆ R.S (t + 1) := by
        intro x hx
        apply hu
        exact ⟨hsub ⟨fun v hv => hx.1 v (Finset.mem_insert_of_mem hv), hx.2⟩,
          hx.1 u (Finset.mem_insert_self _ _)⟩
      obtain ⟨Y, φ', hφ', hsub', hrk, -⟩ := lemmaB_rank_core G χ (insert u D) φ hφ
        (R.dict (t + 1)) (R.S (t + 1)) (R.cellUnion (t + 1) ht) hsub1
      refine ⟨enclosed G (insert u D) Y, φ', hφ', hsub', ?_⟩
      have hcard := R.dict_card (t + 1) ht
      have hrkZ : cycleRank G (Y : Set (Edge G)) ≤ 4 * (s : ℤ) := by
        have h1 : linRank G Y ≤ 4 * s := hrk.trans (by omega)
        have h2 := linRank_eq_cycleRank G hconn Y
        have h3 : (linRank G Y : ℤ) ≤ 4 * (s : ℤ) := by exact_mod_cast h1
        omega
      have hnb : ¬ IsBalancedCut G W Y := fun hb => absurd (hno Y hb) (not_lt.mpr hrkZ)
      unfold IsBalancedCut at hnb
      push Not at hnb
      obtain ⟨v, A, hAW, hAreach, hAcard⟩ := hnb
      have hDtmp : (insert u D ∩ W).card ≤ W.card / 2 := by
        have hs : insert u D ∩ W ⊆ insert u (D ∩ W) := by
          intro x hx
          obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
          rcases Finset.mem_insert.mp hx1 with rfl | hxD
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hxD, hx2⟩)
        have := (Finset.card_le_card hs).trans (Finset.card_insert_le _ _)
        omega
      obtain ⟨x, hvx, hxD⟩ : ∃ x, (G.deleteEdges (Subtype.val '' (Y : Set (Edge G)))).Reachable
          v x ∧ x ∉ insert u D := by
        by_contra hall
        push Not at hall
        have hA : A ⊆ insert u D ∩ W := fun w hw =>
          Finset.mem_inter.mpr ⟨hall w (hAreach w hw), hAW hw⟩
        have := Finset.card_le_card hA
        omega
      have hdisj : enclosed G (insert u D) Y ∩ W ∩ A = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
        obtain ⟨hy1, hyA⟩ := Finset.mem_inter.mp hy
        obtain ⟨hyenc, -⟩ := Finset.mem_inter.mp hy1
        unfold enclosed at hyenc
        rw [Finset.mem_filter] at hyenc
        exact hxD (hyenc.2 x ((hAreach y hyA).symm.trans hvx))
      have hunion : enclosed G (insert u D) Y ∩ W ∪ A ⊆ W := by
        intro y hy
        rcases Finset.mem_union.mp hy with hy | hy
        · exact (Finset.mem_inter.mp hy).2
        · exact hAW hy
      have hc := Finset.card_union_add_card_inter (enclosed G (insert u D) Y ∩ W) A
      rw [hdisj, Finset.card_empty] at hc
      have hcu := Finset.card_le_card hunion
      omega

/-- Terminal separation, existential form: a balanced cut of rank at most `4 s` exists. -/
theorem terminal_semantic_exists (hconn : G.Connected) (χ : V → ZMod 2) (W : Finset V)
    (hW : 2 ≤ W.card) (s : ℕ) (R : SemanticRefutation G χ s) :
    ∃ Y : Finset (Edge G), IsBalancedCut G W Y ∧
      cycleRank G (Y : Set (Edge G)) ≤ 4 * (s : ℤ) := by
  by_contra hno
  push Not at hno
  obtain ⟨D, φ, hφ, hsub, hDW⟩ := terminal_invariant G hconn χ W hW s R hno R.len le_rfl
  have hDne : D ≠ Finset.univ := by
    intro hDu
    rw [hDu, Finset.univ_inter] at hDW
    omega
  obtain ⟨x, hx⟩ := house_nonempty G hconn χ D hDne φ hφ
  have := hsub hx
  rw [R.finish] at this
  exact this

/-- Terminal separation theorem, layer 1 (paper: Theorem 5.1): `ρ_W(G) ≤ 4 s` for connected `G`
and `|W| ≥ 2` (the odd charge is not used: it only makes a refutation possible). -/
theorem terminal_semantic (hconn : G.Connected) (χ : V → ZMod 2) (W : Finset V)
    (hW : 2 ≤ W.card) (s : ℕ) (R : SemanticRefutation G χ s) :
    rhoW G W ≤ 4 * (s : ℤ) := by
  obtain ⟨Y, hY, hle⟩ := terminal_semantic_exists G hconn χ W hW s R
  exact (rhoW_le G W Y hY).trans hle

/-! ## Layer 2 and the case `W = V` -/

/-- Terminal separation theorem, layer 2: PCR refutations of `Ts(G, χ)` over any field. -/
theorem terminal_pcr (F : Type*) [Field F] [DecidableEq F] (hconn : G.Connected)
    (χ : V → ZMod 2) (W : Finset V) (hW : 2 ≤ W.card) (s : ℕ)
    (R : PCRRefutation G F (tseitinAxioms G F χ) s) :
    rhoW G W ≤ 4 * (s : ℤ) :=
  terminal_semantic G hconn χ W hW s (toSemantic G F χ s R)

/-- `W = V`: some edge set of cographic rank at most `4 s` splits `G` into components of at
most `⌈N/2⌉` vertices each. -/
theorem terminal_all_vertices (F : Type*) [Field F] [DecidableEq F] (hconn : G.Connected)
    (hN : 2 ≤ Fintype.card V) (χ : V → ZMod 2) (s : ℕ)
    (R : PCRRefutation G F (tseitinAxioms G F χ) s) :
    rhoW G Finset.univ ≤ 4 * (s : ℤ) ∧
      ∃ Y : Finset (Edge G), IsBalancedCut G Finset.univ Y ∧
        cycleRank G (Y : Set (Edge G)) ≤ 4 * (s : ℤ) := by
  have hW : 2 ≤ (Finset.univ : Finset V).card := by rwa [Finset.card_univ]
  exact ⟨terminal_pcr G F hconn χ Finset.univ hW s R,
    terminal_semantic_exists G hconn χ Finset.univ hW s (toSemantic G F χ s R)⟩

end TseitinPCRSpace
