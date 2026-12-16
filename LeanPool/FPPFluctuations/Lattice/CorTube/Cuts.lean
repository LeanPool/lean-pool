/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorChart.Defs
import LeanPool.FPPFluctuations.Lattice.CorCoarse.Geometry
import LeanPool.FPPFluctuations.CurvatureVariance.Infra.FPP.MeanSkeleton
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic

/-! Cutting at first chart distance. The finite family retains regional paths and their disjoint
edges, so it can be used as a witness for BK. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

theorem corTube_walkIn_of_support_subset {B : Set (Vertex 1)} {u v : Vertex 1}
    (γ : (latticeGraph 1).Walk u v) (hγ : ∀ x ∈ γ.support, x ∈ B) :
    corWalkIn (corInternalEdges B) γ := by
  intro d hd x hx
  rcases Sym2.mem_iff.mp hx with rfl | rfl
  · exact hγ _ (γ.dart_fst_mem_support_of_mem_darts hd)
  · exact hγ _ (γ.dart_snd_mem_support_of_mem_darts hd)

private theorem corTube_all_take_support_le {k : ℤ} (hk : |k| ≤ 1) {m : ℕ}
    {u v : Vertex 1} (γ : (latticeGraph 1).Walk u v) {j : ℕ}
    (hj : j ≤ γ.length) (hbefore : ∀ i < j, corRadius k (γ.getVert i - u) < m) :
    ∀ x ∈ (γ.take j).support, x ∈ corBox k u m := by
  have hend : corRadius k (γ.getVert j - u) ≤ m := by
    rcases j with _ | j
    · simp [corRadius, corColumn]
    · have hstep := corRadius_eq_one_of_adj hk (γ.adj_getVert_succ (by omega : j < γ.length))
      have htri := corCoarse_radius_sub_le_add k u (γ.getVert j) (γ.getVert (j + 1))
      have hprev := hbefore j (by omega)
      omega
  intro x hx
  obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp hx
  have hlen : i ≤ j := by
    rw [Walk.length_support, Walk.take_length, min_eq_left hj] at hi
    omega
  have heq := (γ.take j).getVert_eq_support_getElem
    (show i ≤ (γ.take j).length by rwa [Walk.take_length, min_eq_left hj])
  rw [Walk.take_getVert, min_eq_right hlen, hix] at heq
  rw [← heq]
  change corRadius k (γ.getVert i - u) ≤ m
  rcases lt_or_eq_of_le hlen with hlt | he
  · exact (hbefore _ hlt).le
  · simpa only [he] using hend

private theorem corTube_exists_segments_aux (k : ℤ) (hk : |k| ≤ 1) (m : ℕ) (hm : 0 < m)
    (ω : Config 1) (N : ℕ) :
    ∀ {u v : Vertex 1} (γ : (latticeGraph 1).Walk u v), γ.length = N → γ.IsPath →
      ∃ (q : ℕ) (x : ℕ → Vertex 1)
        (p : (i : Fin q) → (latticeGraph 1).Walk (x i.val) (x (i.val + 1))),
        0 < q ∧ (q - 1) * m ≤ γ.length ∧ x 0 = u ∧ x q = v ∧
        (∀ i, (p i).IsPath ∧ ∀ w ∈ (p i).support, w ∈ corBox k (x i.val) m) ∧
        (∀ i, (p i).edges ⊆ γ.edges) ∧
        Pairwise (fun i j => List.Disjoint (p i).edges (p j).edges) ∧
        ∑ i, (walkCost ω (p i) : ℝ) = walkCost ω γ := by
  classical
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro u v γ hN hγ
    by_cases hhit : ∃ j, j ≤ γ.length ∧ m ≤ corRadius k (γ.getVert j - u)
    · let j := Nat.find hhit
      obtain ⟨hj, hjm⟩ : j ≤ γ.length ∧ m ≤ corRadius k (γ.getVert j - u) :=
        Nat.find_spec hhit
      have hbefore (i : ℕ) (hi : i < j) : corRadius k (γ.getVert i - u) < m := by
        exact lt_of_not_ge fun h => Nat.find_min hhit hi ⟨hi.le.trans hj, h⟩
      have hj₀ : 0 < j := by
        by_contra! h
        have hj' : j = 0 := by omega
        simp [hj', corRadius, corColumn] at hjm
        omega
      have hlen : m ≤ j := hjm.trans (by
        simpa [Walk.take_length, min_eq_left hj] using
          corCoarse_radius_sub_le_length hk (γ.take j))
      have hdrop : (γ.drop j).length < N := by rw [Walk.drop_length]; omega
      have ha := hγ.take j
      have hb := hγ.drop j
      obtain ⟨q, x, p, hq, hqm, hx₀, hxq, hp, hsub, hdis, hsum⟩ :=
        ih _ hdrop (γ.drop j) rfl hb
      let x' (i : ℕ) := if i = 0 then u else x (i - 1)
      have hx'₀ : x' 0 = u := by simp [x']
      have hx'_succ (i : ℕ) : x' (i + 1) = x i := by simp [x']
      let p' : (i : Fin (q + 1)) → (latticeGraph 1).Walk (x' i.val) (x' (i.val + 1)) :=
        fun i => Fin.cases ((γ.take j).copy hx'₀.symm ((hx'_succ 0).trans hx₀).symm)
          (fun i => (p i).copy (hx'_succ _).symm (hx'_succ _).symm) i
      have hp'₀ : p' 0 = (γ.take j).copy hx'₀.symm ((hx'_succ 0).trans hx₀).symm :=
        Fin.cases_zero
      have hp'_succ (i : Fin q) : p' i.succ =
          (p i).copy (hx'_succ i.val).symm (hx'_succ (i.val + 1)).symm :=
        Fin.cases_succ i
      have hbd : List.Disjoint (γ.take j).edges (γ.drop j).edges := by
        have hh := hγ.isTrail.edges_nodup
        rw [← γ.append_take_drop_eq j, Walk.edges_append] at hh
        exact fun e he hf => (List.nodup_append.mp hh).2.2 e he e hf rfl
      refine ⟨q + 1, x', p', by omega, ?_, hx'₀, hx'_succ q |>.trans hxq,
        ?_, ?_, ?_, ?_⟩
      · rw [Walk.drop_length] at hqm
        simp only [Nat.add_sub_cancel]
        have he : q = (q - 1) + 1 := by omega
        calc q * m = (q - 1) * m + m := by conv_lhs => rw [he]; rw [Nat.add_mul, one_mul]
          _ ≤ γ.length := by omega
      · intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · simpa [hp'₀, hx'₀] using (And.intro ha (corTube_all_take_support_le hk γ hj hbefore))
        · simpa [hp'_succ, hx'_succ] using hp i
      · intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · simpa [hp'₀, Walk.edges_take] using List.take_subset j γ.edges
        · have hd' : (γ.drop j).edges ⊆ γ.edges := by
            rw [Walk.edges_drop]
            exact List.drop_subset j γ.edges
          simpa [hp'_succ] using List.Subset.trans (hsub i) hd'
      · intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · intro l
          refine Fin.cases (fun h => (h rfl).elim) (fun l _ => ?_) l
          have hd' : List.Disjoint (γ.take j).edges (p l).edges :=
            fun _ he hf => hbd he (hsub l hf)
          simpa [hp'₀, hp'_succ] using hd'
        · intro l
          refine Fin.cases (fun _ => ?_) (fun l h => ?_) l
          · have hd' : List.Disjoint (p i).edges (γ.take j).edges :=
              fun _ he hf => hbd hf (hsub i he)
            simpa [hp'₀, hp'_succ] using hd'
          · simpa [hp'_succ] using hdis (fun h' => h (congrArg Fin.succ h'))
      · rw [Fin.sum_univ_succ]
        have htake := congrArg (fun r : ℝ≥0 => (r : ℝ)) (walkCost_take_add_drop ω γ j)
        simp only [NNReal.coe_add] at htake
        simpa [hp'₀, hp'_succ, hsum, Infra.Geodesics.walkCost_copy] using htake
    · have hbox : ∀ x ∈ γ.support, x ∈ corBox k u m := by
        intro x hx
        obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp hx
        have hle : i ≤ γ.length := by
          rw [Walk.length_support] at hi
          omega
        have heq : γ.getVert i = x := (γ.getVert_eq_support_getElem hle).trans hix
        rw [← heq]
        exact (lt_of_not_ge fun h => hhit ⟨i, hle, h⟩).le
      let x (i : ℕ) : Vertex 1 := if i = 0 then u else v
      have hx₀ : x 0 = u := by simp [x]
      have hx₁ : x 1 = v := by simp [x]
      let p (i : Fin 1) : (latticeGraph 1).Walk (x i.val) (x (i.val + 1)) :=
        γ.copy (by rw [Fin.fin_one_eq_zero i]; exact hx₀.symm)
          (by rw [Fin.fin_one_eq_zero i]; exact hx₁.symm)
      refine ⟨1, x, p, one_pos, by simp, hx₀, hx₁, ?_, ?_, ?_, ?_⟩
      · intro i
        rw [Fin.fin_one_eq_zero i]
        simpa [p, hx₀] using (And.intro hγ hbox)
      · intro i
        simp [p]
      · intro i j hij
        exact (hij (Subsingleton.elim _ _)).elim
      · simp [p, Infra.Geodesics.walkCost_copy]

/-- Every self-avoiding walk has a decomposition into disjoint regional segments whose first
(q-1) pieces each use at least (m) steps. -/
theorem corTube_exists_segments {k : ℤ} (hk : |k| ≤ 1) {m : ℕ} (hm : 0 < m) (ω : Config 1)
    {u v : Vertex 1} (γ : (latticeGraph 1).Walk u v) (hγ : γ.IsPath) :
    ∃ (q : ℕ) (x : ℕ → Vertex 1)
      (p : (i : Fin q) → (latticeGraph 1).Walk (x i.val) (x (i.val + 1))),
      0 < q ∧ (q - 1) * m ≤ γ.length ∧ x 0 = u ∧ x q = v ∧
      (∀ i, (p i).IsPath ∧ ∀ w ∈ (p i).support, w ∈ corBox k (x i.val) m) ∧
      Pairwise (fun i j => List.Disjoint (p i).edges (p j).edges) ∧
      ∑ i, (walkCost ω (p i) : ℝ) = walkCost ω γ := by
  obtain ⟨q, x, p, hq, hlen, h₀, h₁, hp, _, hdis, hc⟩ :=
    corTube_exists_segments_aux k hk m hm ω γ.length γ rfl hγ
  exact ⟨q, x, p, hq, hlen, h₀, h₁, hp, hdis, hc⟩

end FPPLattice
