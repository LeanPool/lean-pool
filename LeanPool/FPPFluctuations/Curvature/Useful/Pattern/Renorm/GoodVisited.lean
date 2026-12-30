/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Useful.Pattern.Base.Basic
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import LeanPool.FPPFluctuations.Lattice.Classical.Bump
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Percolation.Lattice
import Mathlib.Probability.Independence.InfinitePi

/-!
A finite-range Peierls estimate for the good boxes visited by a walk. We use a
fixed-length simple path in the rounded trace, so the estimate is uniform over
the original walks and does not require a bound on their lengths.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance CurvatureVariance.Infra.FPP FPPLattice SimpleGraph

private theorem renorm_vertex_ext {x y : Vertex 1} (h₁ : x.1 = y.1) (h₂ : x.2 0 = y.2 0) :
    x = y := Prod.ext h₁ (funext fun j => by simpa only [Subsingleton.elim j 0] using h₂)

private theorem renorm_l1Dist (x y : Vertex 1) :
    l1Dist x y = (x.1 - y.1).natAbs + (x.2 0 - y.2 0).natAbs := by
  simp only [l1Dist, Fin.sum_univ_one]

private theorem renorm_l1Dist_eq_one_adj {x y : Vertex 1} (h : l1Dist x y = 1) :
    (latticeGraph 1).Adj x y := by
  rw [renorm_l1Dist] at h
  apply latticeGraph_adj_iff_sub.mpr
  have h' : (y.1 - x.1 = 1 ∧ y.2 0 - x.2 0 = 0) ∨
      (y.1 - x.1 = -1 ∧ y.2 0 - x.2 0 = 0) ∨
      (y.1 - x.1 = 0 ∧ y.2 0 - x.2 0 = 1) ∨
      (y.1 - x.1 = 0 ∧ y.2 0 - x.2 0 = -1) := by omega
  rcases h' with h' | h' | h' | h'
  · exact Or.inl (renorm_vertex_ext h'.1 h'.2)
  · exact Or.inr (Or.inl (renorm_vertex_ext h'.1 h'.2))
  · exact Or.inr (Or.inr ⟨0, Or.inl (renorm_vertex_ext h'.1 (by simpa using h'.2))⟩)
  · exact Or.inr (Or.inr ⟨0, Or.inr (renorm_vertex_ext h'.1 (by simpa using h'.2))⟩)

private def renormRoundCoord (N x : ℤ) : ℤ := (x + N / 2) / N

private def renormRound (N : ℕ) (x : Vertex 1) : Vertex 1 :=
  (renormRoundCoord N x.1, fun j => renormRoundCoord N (x.2 j))

private theorem renorm_round_zero (N : ℕ) (hN : 0 < N) : renormRound N 0 = 0 := by
  have h : renormRoundCoord N 0 = 0 := by
    unfold renormRoundCoord
    rw [zero_add, Int.ediv_eq_zero_of_lt]
    · omega
    · omega
  exact renorm_vertex_ext h h

private theorem renorm_roundCoord_error (N : ℕ) (hN : 0 < N) (x : ℤ) :
    (x - (N : ℤ) * renormRoundCoord N x).natAbs ≤ N / 2 := by
  let y := x + (N : ℤ) / 2
  have hd := Int.mul_ediv_add_emod y (N : ℤ)
  have hlo := Int.emod_nonneg y (show (N : ℤ) ≠ 0 by omega)
  have hhi := Int.emod_lt_of_pos y (show (0 : ℤ) < N by omega)
  change (x - (N : ℤ) * (y / N)).natAbs ≤ N / 2
  have hy : y = x + (N : ℤ) / 2 := rfl
  omega

private theorem renorm_round_mem_patBox (N r : ℕ) (hN : 0 < N) (hr : 1 ≤ r)
    (x : Vertex 1) : x ∈ patBox N r (renormRound N x) := by
  change l1Dist x (N • renormRound N x) ≤ r * N
  rw [renorm_l1Dist]
  change (x.1 - N • renormRoundCoord N x.1).natAbs +
    (x.2 0 - N • renormRoundCoord N (x.2 0)).natAbs ≤ r * N
  simp only [nsmul_eq_mul]
  have h₁ := renorm_roundCoord_error N hN x.1
  have h₂ := renorm_roundCoord_error N hN (x.2 0)
  have h₃ := Nat.mul_le_mul_right N hr
  rw [one_mul] at h₃
  omega

private theorem renorm_roundCoord_step {N : ℕ} (hN : 0 < N) {x y : ℤ}
    (h : (x - y).natAbs ≤ 1) :
    (renormRoundCoord N x - renormRoundCoord N y).natAbs ≤ 1 := by
  have hpos : (0 : ℤ) < N := by exact_mod_cast hN
  have step (a b : ℤ) (hab : a ≤ b + 1) :
      renormRoundCoord N a ≤ renormRoundCoord N b + 1 := by
    unfold renormRoundCoord
    have hh : a + (N : ℤ) / 2 ≤ b + (N : ℤ) / 2 + 1 * (N : ℤ) := by omega
    have hm := Int.ediv_le_ediv hpos hh
    rwa [Int.add_mul_ediv_right _ _ hpos.ne'] at hm
  have h₁ := step x y (by omega)
  have h₂ := step y x (by omega)
  omega

private theorem renorm_round_adj_or_eq {N : ℕ} (hN : 0 < N) {x y : Vertex 1}
    (h : (latticeGraph 1).Adj x y) :
    renormRound N x = renormRound N y ∨
      (latticeGraph 1).Adj (renormRound N x) (renormRound N y) := by
  have h₀ := l1Dist_of_adj h
  rw [renorm_l1Dist] at h₀
  have h₁ := renorm_roundCoord_step (N := N) hN (x := x.1) (y := y.1) (by omega)
  have h₂ := renorm_roundCoord_step (N := N) hN (x := x.2 0) (y := y.2 0) (by omega)
  have hdist : l1Dist (renormRound N x) (renormRound N y) ≤ 1 := by
    rw [renorm_l1Dist]
    change (renormRoundCoord N x.1 - renormRoundCoord N y.1).natAbs +
      (renormRoundCoord N (x.2 0) - renormRoundCoord N (y.2 0)).natAbs ≤ 1
    have heq : x.1 = y.1 ∨ x.2 0 = y.2 0 := by omega
    rcases heq with heq | heq
    · simpa only [heq, sub_self, Int.natAbs_zero, zero_add] using h₂
    · simpa only [heq, sub_self, Int.natAbs_zero, add_zero] using h₁
  by_cases he : l1Dist (renormRound N x) (renormRound N y) = 1
  · exact Or.inr (renorm_l1Dist_eq_one_adj he)
  · left
    rw [renorm_l1Dist] at he hdist
    exact renorm_vertex_ext (by omega) (by omega)

private theorem renorm_exists_round_walk {N : ℕ} (hN : 0 < N) {x y : Vertex 1}
    (p : (latticeGraph 1).Walk x y) :
    ∃ q : (latticeGraph 1).Walk (renormRound N x) (renormRound N y),
      ∀ s ∈ q.support, ∃ u ∈ p.support, s = renormRound N u := by
  induction p with
  | nil =>
    exact ⟨.nil, fun s hs => ⟨_, .head _, List.mem_singleton.mp hs⟩⟩
  | @cons x y z h p ih =>
    obtain ⟨q, hq⟩ := ih
    rcases renorm_round_adj_or_eq hN h with he | ha
    · refine ⟨q.copy he.symm rfl, fun s hs => ?_⟩
      obtain ⟨u, hu, rfl⟩ := hq s (by simpa only [Walk.support_copy] using hs)
      exact ⟨u, .tail _ hu, rfl⟩
    · refine ⟨q.cons ha, fun s hs => ?_⟩
      rcases List.mem_cons.mp hs with rfl | hs
      · exact ⟨x, .head _, rfl⟩
      · obtain ⟨u, hu, rfl⟩ := hq s hs
        exact ⟨u, .tail _ hu, rfl⟩

private theorem renorm_l1Dist_nsmul (N : ℕ) (x y : Vertex 1) :
    l1Dist (N • x) (N • y) = N * l1Dist x y := by
  rw [renorm_l1Dist, renorm_l1Dist]
  change (N • x.1 - N • y.1).natAbs +
    (N • x.2 0 - N • y.2 0).natAbs = _
  simp only [nsmul_eq_mul, ← mul_sub, Int.natAbs_mul, Int.natAbs_natCast, mul_add]

private theorem renorm_dist_le_round_dist_mul {N : ℕ} (hN : 0 < N) (z : Vertex 1) :
    l1Dist 0 z ≤ N * (l1Dist 0 (renormRound N z) + 1) := by
  have h := l1Dist_triangle 0 (N • renormRound N z) z
  have hr := renorm_round_mem_patBox N 1 hN le_rfl z
  change l1Dist z (N • renormRound N z) ≤ 1 * N at hr
  rw [← nsmul_zero N, renorm_l1Dist_nsmul] at h
  rw [nsmul_zero, l1Dist_comm (N • renormRound N z) z] at h
  rw [Nat.mul_add, Nat.mul_one]
  omega


private theorem renorm_finite_dist_ball (R : ℕ) :
    {s : Vertex 1 | l1Dist 0 s ≤ R}.Finite := by
  let coord (s : Vertex 1) : ℤ × ℤ := (s.1, s.2 0)
  have hj : Function.Injective coord :=
    fun _ _ h => renorm_vertex_ext
      (congrArg (fun q : ℤ × ℤ => q.1) h) (congrArg (fun q : ℤ × ℤ => q.2) h)
  let I := Icc (-(R : ℤ)) (R : ℤ)
  have hI : I.Finite := finite_Icc _ _
  refine ((hI.prod hI).preimage hj.injOn).subset ?_
  intro s hs
  change l1Dist 0 s ≤ R at hs
  rw [renorm_l1Dist] at hs
  change (0 - s.1).natAbs + (0 - s.2 0).natAbs ≤ R at hs
  change (-(R : ℤ) ≤ s.1 ∧ s.1 ≤ R) ∧ (-(R : ℤ) ≤ s.2 0 ∧ s.2 0 ≤ R)
  omega

private theorem renorm_finite_visiting_centers {N : ℕ} (hN : 0 < N) (r : ℕ)
    {z : Vertex 1} (p : (latticeGraph 1).Walk 0 z) :
    {s | ∃ x ∈ p.support, x ∈ patBox N r s}.Finite := by
  refine (renorm_finite_dist_ball (r * N + p.length)).subset ?_
  rintro s ⟨x, hx, hs⟩
  have hd := l1Dist_triangle 0 x (N • s)
  change l1Dist x (N • s) ≤ r * N at hs
  have hx' : l1Dist 0 x ≤ p.length :=
    (l1Dist_le_length (p.takeUntil x hx)).trans (p.length_takeUntil_le_length hx)
  have hscale : l1Dist 0 (N • s) = N * l1Dist 0 s := by
    simpa only [nsmul_zero] using renorm_l1Dist_nsmul N 0 s
  rw [hscale] at hd
  change l1Dist 0 s ≤ r * N + p.length
  have hm := Nat.mul_le_mul_right (l1Dist 0 s) (show 1 ≤ N from hN)
  omega

private noncomputable def renormTraces (x : Vertex 1) : ℕ → Finset (Finset (Vertex 1))
  | 0 => {{x}}
  | n + 1 => ((latticeGraph 1).neighborFinset x).biUnion fun y =>
      (renormTraces y n).image (insert x)

private theorem renorm_mem_traces {x y : Vertex 1} (p : (latticeGraph 1).Walk x y) :
    p.support.toFinset ∈ renormTraces x p.length := by
  classical
  induction p with
  | nil => simp [renormTraces]
  | cons h p ih =>
    rw [Walk.length_cons, renormTraces, Finset.mem_biUnion]
    refine ⟨_, (SimpleGraph.mem_neighborFinset _ _ _).mpr h, Finset.mem_image.mpr ⟨_, ih, ?_⟩⟩
    simp

private theorem renorm_card_traces_le (x : Vertex 1) (n : ℕ) :
    (renormTraces x n).card ≤ 4 ^ n := by
  classical
  induction n generalizing x with
  | zero => simp [renormTraces]
  | succ n ih =>
    rw [renormTraces]
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ y ∈ (latticeGraph 1).neighborFinset x, 4 ^ n :=
        Finset.sum_le_sum fun y _ => Finset.card_image_le.trans (ih y)
      _ = 4 ^ (n + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree,
          CurvatureVariance.Infra.Percolation.degree_latticeGraph, pow_succ, mul_comm (4 ^ n)]
        norm_num

private theorem renorm_exists_trace {N r k : ℕ} (hN : 0 < N) (hr : 1 ≤ r)
    (hk : 0 < k) {z : Vertex 1} (hkz : k ≤ l1Dist 0 (renormRound N z))
    (p : (latticeGraph 1).Walk 0 z) :
    ∃ S ∈ renormTraces 0 (k - 1), S.card = k ∧
      ∀ s ∈ S, ∃ x ∈ p.support, x ∈ patBox N r s := by
  classical
  obtain ⟨q, hq⟩ := renorm_exists_round_walk hN p
  let q₀ := q.copy (renorm_round_zero N hN) rfl
  have hq₀ : ∀ s ∈ q₀.support, ∃ x ∈ p.support, s = renormRound N x := by
    simpa only [q₀, Walk.support_copy] using hq
  let a := q₀.bypass
  let b := a.take (k - 1)
  have hlen : b.length = k - 1 := by
    have ha : k ≤ a.length := hkz.trans (l1Dist_le_length a)
    exact (Walk.take_length a _).trans (min_eq_left (by omega))
  have hs : b.support ⊆ q₀.support := by
    intro s hs
    rw [Walk.support_take] at hs
    exact q₀.support_bypass_subset_support (List.mem_of_mem_take hs)
  refine ⟨b.support.toFinset, by simpa only [hlen] using renorm_mem_traces b, ?_, ?_⟩
  · have hn := q₀.bypass_isPath.support_nodup
    rw [Walk.support_take]
    rw [List.toFinset_card_of_nodup (hn.take), List.length_take,
      Walk.length_support]
    have ha : k ≤ q₀.bypass.length := hkz.trans (l1Dist_le_length a)
    omega
  · intro s hs'
    obtain ⟨u, hu, rfl⟩ := hq₀ s (hs (List.mem_toFinset.mp hs'))
    exact ⟨u, hu, renorm_round_mem_patBox N r hN hr u⟩

private def renormResidue (w : ℕ) (hw : 0 < w) (a : ℤ) : Fin w :=
  ⟨(a % (w : ℤ)).toNat, by
    have := Int.emod_lt_of_pos a (show (0 : ℤ) < w by omega)
    omega⟩

private def renormColor (ρ : ℕ) (s : Vertex 1) : Fin (2 * ρ + 1) × Fin (2 * ρ + 1) :=
  (renormResidue _ (by omega) s.1, renormResidue _ (by omega) (s.2 0))

private theorem renorm_eq_of_residue_eq {w : ℕ} {hw : 0 < w} {a b : ℤ}
    (h : renormResidue w hw a = renormResidue w hw b) (hd : (a - b).natAbs < w) : a = b := by
  have ha := Int.emod_nonneg a (show (w : ℤ) ≠ 0 by omega)
  have hb := Int.emod_nonneg b (show (w : ℤ) ≠ 0 by omega)
  have he : (a % (w : ℤ)).toNat = (b % (w : ℤ)).toNat := congrArg Fin.val h
  have he' : a % (w : ℤ) = b % (w : ℤ) := by omega
  apply sub_eq_zero.mp
  have hdiv : (w : ℤ) ∣ a - b :=
    Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp he')
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv
  simpa only [Int.natAbs_natCast] using hd

private theorem renorm_edges_disjoint_of_color_eq {N ρ : ℕ} (hN : 0 < N)
    {s t : Vertex 1} (hne : s ≠ t) (hcol : renormColor ρ s = renormColor ρ t) :
    Disjoint (edgesIn (patBox N ρ s)) (edgesIn (patBox N ρ t)) := by
  refine Set.disjoint_left.mpr fun e hs ht => ?_
  have hex : ∃ a : Vertex 1, a ∈ (e : Sym2 (Vertex 1)) :=
    Sym2.ind (motive := fun q : Sym2 (Vertex 1) => ∃ a, a ∈ q)
      (fun a b => ⟨a, Sym2.mem_mk_left a b⟩) e
  obtain ⟨a, ha⟩ := hex
  have h₁ : l1Dist a (N • s) ≤ ρ * N := hs a ha
  have h₂ : l1Dist a (N • t) ≤ ρ * N := ht a ha
  have hd := l1Dist_triangle (N • s) a (N • t)
  rw [renorm_l1Dist_nsmul, l1Dist_comm (N • s) a] at hd
  have hbound : l1Dist s t ≤ 2 * ρ := by
    apply Nat.le_of_mul_le_mul_left _ hN
    rw [← Nat.mul_assoc, Nat.mul_comm N 2, Nat.mul_assoc, Nat.mul_comm N ρ,
      two_mul]
    omega
  rw [renorm_l1Dist] at hbound
  have hfst : renormResidue (2 * ρ + 1) (by omega) s.1 =
      renormResidue (2 * ρ + 1) (by omega) t.1 := congrArg Prod.fst hcol
  have hsnd : renormResidue (2 * ρ + 1) (by omega) (s.2 0) =
      renormResidue (2 * ρ + 1) (by omega) (t.2 0) := congrArg Prod.snd hcol
  exact hne (renorm_vertex_ext (renorm_eq_of_residue_eq hfst (by omega))
    (renorm_eq_of_residue_eq hsnd (by omega)))

private theorem renorm_exists_color_subset {N ρ m : ℕ} (hN : 0 < N)
    (S : Finset (Vertex 1)) (hS : (2 * ρ + 1) ^ 2 * m ≤ S.card) :
    ∃ T ⊆ S, T.card = m ∧
      (T : Set (Vertex 1)).Pairwise (fun s t =>
        Disjoint (edgesIn (patBox N ρ s)) (edgesIn (patBox N ρ t))) := by
  classical
  have hfiber : ∃ c : Fin (2 * ρ + 1) × Fin (2 * ρ + 1),
      m ≤ (S.filter fun s => renormColor ρ s = c).card := by
    by_contra! h
    have hpos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) (h (0, 0))
    have hc := Finset.card_le_mul_card_image_of_maps_to
      (s := S) (t := Finset.univ) (f := renormColor ρ)
      (fun _ _ => Finset.mem_univ _) (m - 1) (fun c _ => by have := h c; omega)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← pow_two] at hc
    have hlt : (m - 1) * (2 * ρ + 1) ^ 2 < m * (2 * ρ + 1) ^ 2 :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    rw [mul_comm _ m] at hS
    omega
  obtain ⟨c, hc⟩ := hfiber
  obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq hc
  refine ⟨T, hT.trans (Finset.filter_subset _ _), hcard, fun s hs t ht hne => ?_⟩
  exact renorm_edges_disjoint_of_color_eq hN hne
    ((Finset.mem_filter.mp (hT hs)).2.trans (Finset.mem_filter.mp (hT ht)).2.symm)

private theorem renorm_iIndepFun_restrict {G : Measure ℝ≥0} [IsProbabilityMeasure G]
    {P : Measure (Config 1)} (hP : IsIIDWeights P G)
    {ι : Type} (R : ι → Set (Edge 1)) (hR : Pairwise fun i j => Disjoint (R i) (R j)) :
    iIndepFun (fun i (ω : Config 1) (e : R i) => ω e) P := by
  let edge : (i : ι) × R i → Edge 1 := fun k => k.2
  have hinj : Function.Injective edge := by
    rintro ⟨i, e⟩ ⟨j, f⟩ heq
    have hval : e.val = f.val := heq
    by_cases hij : i = j
    · subst j
      exact congrArg (Sigma.mk i) (Subtype.ext hval)
    · exact False.elim (Set.disjoint_left.mp (hR hij) e.property (hval.symm ▸ f.property))
  have hflat : Measurable (fun ω : Config 1 => fun k => ω (edge k)) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  rw [IsIIDWeights.eq_infinitePi hP]
  have hmeas (i : ι) : Measurable (fun (ω : Config 1) (e : R i) => ω e) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map hmeas]
  change (Measure.infinitePi fun _ : Edge 1 => G).map
    ((MeasurableEquiv.piCurry (fun (i : ι) (_ : R i) => ℝ≥0)) ∘ (fun ω k => ω (edge k))) =
    Measure.infinitePi (fun i => (Measure.infinitePi fun _ : Edge 1 => G).map
      (fun (ω : Config 1) (e : R i) => ω e))
  rw [← Measure.map_map (MeasurableEquiv.measurable _) hflat,
    Measure.map_infinitePi_infinitePi_of_inj hinj,
    Measure.infinitePi_map_piCurry (fun (i : ι) (_ : R i) => G)]
  congr 1
  funext i
  exact (Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : Edge 1 => G) (f := fun e : R i => e.val) Subtype.val_injective).symm

private noncomputable def renormExtend (R : Set (Edge 1)) (u : R → ℝ≥0) : Config 1 := by
  classical
  exact fun e => if h : e ∈ R then u ⟨e, h⟩ else 0

private theorem renorm_measurable_extend (R : Set (Edge 1)) : Measurable (renormExtend R) := by
  classical
  refine measurable_pi_iff.mpr fun e => ?_
  by_cases he : e ∈ R
  · simpa only [renormExtend, dite_eq_left he] using measurable_pi_apply (⟨e, he⟩ : R)
  · simpa only [renormExtend, dite_eq_right he] using (measurable_const (a := (0 : ℝ≥0)))

private theorem renorm_measure_all_bad_le {G : Measure ℝ≥0} [IsProbabilityMeasure G]
    {P : Measure (Config 1)} (hP : IsIIDWeights P G)
    (R : Vertex 1 → Set (Edge 1)) (bad : Vertex 1 → Set (Config 1))
    (hm : ∀ s, MeasurableSet (bad s))
    (hloc : ∀ s ω ω', (∀ e ∈ R s, ω e = ω' e) → (ω ∈ bad s ↔ ω' ∈ bad s))
    {ε : ℝ≥0∞} (hε : ∀ s, P (bad s) ≤ ε)
    (T : Finset (Vertex 1)) (hT : (T : Set (Vertex 1)).Pairwise fun s t => Disjoint (R s) (R t)) :
    P (⋂ s ∈ T, bad s) ≤ ε ^ T.card := by
  classical
  let A (i : ↥T) := renormExtend (R i) ⁻¹' bad i
  have hmA (i : ↥T) : MeasurableSet (A i) := renorm_measurable_extend _ (hm i)
  have hpre (i : ↥T) : (fun (ω : Config 1) (e : R i) => ω e) ⁻¹' A i = bad i := by
    ext ω
    symm
    exact hloc i ω (renormExtend (R i) (fun e => ω e)) fun e he => by
      simp only [renormExtend, dite_eq_left he]
  have hind := renorm_iIndepFun_restrict hP (fun i : ↥T => R i)
    (fun i j hij => hT i.property j.property (fun h => hij (Subtype.ext h)))
  have heq := hind.measure_inter_preimage_eq_mul Finset.univ (fun i _ => hmA i)
  simp only [hpre, Finset.mem_univ, Set.iInter_true] at heq
  have hinter : (⋂ s ∈ T, bad s) = ⋂ i : ↥T, bad i := by
    ext ω
    simp only [Set.mem_iInter, Subtype.forall]
  rw [hinter, heq]
  calc
    _ ≤ ∏ _i : ↥T, ε := Finset.prod_le_prod fun i _ => hε i
    _ = _ := by simp

private noncomputable def renormWitnesses (N ρ m k : ℕ) : Finset (Finset (Vertex 1)) := by
  classical
  exact ((renormTraces 0 (k - 1)).filter fun S => S.card = k).biUnion fun S =>
    S.powerset.filter fun T => T.card = m ∧
      (T : Set (Vertex 1)).Pairwise (fun s t =>
        Disjoint (edgesIn (patBox N ρ s)) (edgesIn (patBox N ρ t)))

private theorem renorm_card_witnesses_le (N ρ m k : ℕ) :
    (renormWitnesses N ρ m k).card ≤ 8 ^ k := by
  classical
  let L := (renormTraces 0 (k - 1)).filter fun S => S.card = k
  calc
    _ ≤ ∑ S ∈ L, 2 ^ k := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun S hS => ?_)
      rw [← (Finset.mem_filter.mp hS).2, ← Finset.card_powerset]
      exact Finset.card_filter_le _ _
    _ ≤ 4 ^ k * 2 ^ k := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hL : L.card ≤ 4 ^ k :=
        (Finset.card_filter_le _ _).trans ((renorm_card_traces_le 0 _).trans
          (pow_le_pow_right (by norm_num) (Nat.sub_le _ _)))
      exact Nat.mul_le_mul_right _ hL
    _ = _ := by rw [← mul_pow]; rfl

private noncomputable def renormException (N ρ m k : ℕ) (good : Vertex 1 → Set (Config 1)) :
    Set (Config 1) :=
  ⋃ T ∈ renormWitnesses N ρ m k, ⋂ s ∈ T, (good s)ᶜ

private theorem renorm_measurable_exception (N ρ m k : ℕ) {good : Vertex 1 → Set (Config 1)}
    (hm : ∀ s, MeasurableSet (good s)) : MeasurableSet (renormException N ρ m k good) :=
  (renormWitnesses N ρ m k).measurableSet_biUnion fun T _ =>
    T.measurableSet_biInter fun s _ => (hm s).compl

private theorem renorm_exception_measure_le {N ρ m k : ℕ} {G : Measure ℝ≥0}
    [IsProbabilityMeasure G] {P : Measure (Config 1)}
    (hP : IsIIDWeights P G) {good : Vertex 1 → Set (Config 1)}
    (hm : ∀ s, MeasurableSet (good s))
    (hloc : ∀ s ω ω', (∀ e ∈ edgesIn (patBox N ρ s), ω e = ω' e) →
      (ω ∈ good s ↔ ω' ∈ good s))
    {ε : ℝ≥0∞} (hε : ∀ s, P (good s)ᶜ ≤ ε) :
    P (renormException N ρ m k good) ≤ 8 ^ k * ε ^ m := by
  classical
  let L := renormWitnesses N ρ m k
  have hL : (L.card : ℝ≥0∞) ≤ 8 ^ k := by
    exact_mod_cast renorm_card_witnesses_le N ρ m k
  calc
    _ ≤ ∑ T ∈ L, P (⋂ s ∈ T, (good s)ᶜ) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _T ∈ L, ε ^ m := by
      refine Finset.sum_le_sum fun T hT => ?_
      simp only [L, renormWitnesses, Finset.mem_biUnion] at hT
      obtain ⟨S, _, hTS⟩ := hT
      obtain ⟨hcard, hdisj⟩ := (Finset.mem_filter.mp hTS).2
      rw [← hcard]
      exact renorm_measure_all_bad_le hP (fun s => edgesIn (patBox N ρ s))
        (fun s => (good s)ᶜ) (fun s => (hm s).compl)
        (fun s ω ω' he => not_congr (hloc s ω ω' he)) hε T hdisj
    _ = (L.card : ℝ≥0∞) * ε ^ m := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_left hL _

private theorem renorm_good_count_ge {N r ρ m k : ℕ} (hN : 0 < N) (hr : 1 ≤ r)
    (hk : 0 < k) (hmk : k = 2 * ((2 * ρ + 1) ^ 2 * m))
    {z : Vertex 1} (hkz : k ≤ l1Dist 0 (renormRound N z)) (p : (latticeGraph 1).Walk 0 z)
    (good : Vertex 1 → Set (Config 1)) {ω : Config 1}
    (hω : ω ∉ renormException N ρ m k good) :
    k ≤ 2 * {s : Vertex 1 | ω ∈ good s ∧ ∃ x ∈ p.support, x ∈ patBox N r s}.ncard := by
  classical
  obtain ⟨S, htrace, hS, hvis⟩ := renorm_exists_trace hN hr hk hkz p
  let A := S.filter fun s => ω ∈ good s
  let B := S.filter fun s => ω ∉ good s
  have hsum : A.card + B.card = k := by
    rw [← hS]
    exact Finset.card_filter_add_card_filter_not (s := S) (fun s => ω ∈ good s)
  have hAB : k ≤ 2 * A.card := by
    by_contra! h
    obtain ⟨T, hTB, hcard, hdisj⟩ := renorm_exists_color_subset (N := N) (ρ := ρ) (m := m)
      hN B (by omega)
    have hT : T ∈ renormWitnesses N ρ m k := by
      refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_filter.mpr ⟨htrace, hS⟩, ?_⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (hTB.trans (Finset.filter_subset _ _)), hcard, hdisj⟩
    apply hω
    exact Set.mem_iUnion₂.mpr ⟨T, hT, Set.mem_iInter₂.mpr fun s hs =>
      (Finset.mem_filter.mp (hTB hs)).2⟩
  have hfin := (renorm_finite_visiting_centers hN r p).subset
    (t := {s : Vertex 1 | ω ∈ good s ∧ ∃ x ∈ p.support, x ∈ patBox N r s}) (fun _ hs => hs.2)
  have hsub : (A : Set (Vertex 1)) ⊆
      {s | ω ∈ good s ∧ ∃ x ∈ p.support, x ∈ patBox N r s} := by
    intro s hs
    obtain ⟨hsS, hgood⟩ := Finset.mem_filter.mp hs
    exact ⟨hgood, hvis s hsS⟩
  have hcard := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset] at hcard
  omega

private theorem renorm_probability_power_bound {D m k : ℕ} (hk : 0 < k) (hmk : k = 2 * D * m) :
    (8 : ℝ≥0∞) ^ k * ENNReal.ofReal ((1 / 16 : ℝ) ^ (2 * D)) ^ m ≤
      ENNReal.ofReal (1 / 2 : ℝ) := by
  have hpow : ((1 / 16 : ℝ) ^ (2 * D)) ^ m = (1 / 16 : ℝ) ^ k := by
    rw [← pow_mul, ← hmk]
  rw [← ENNReal.ofReal_pow (by positivity), hpow, ENNReal.ofReal_pow (by positivity),
    ← mul_pow]
  have hbase : (8 : ℝ≥0∞) * ENNReal.ofReal (1 / 16 : ℝ) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [← ENNReal.ofReal_ofNat (n := 8), ← ENNReal.ofReal_mul (by positivity)]
    norm_num
  rw [hbase]
  have hle : ENNReal.ofReal (1 / 2 : ℝ) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  simpa only [pow_one] using (pow_le_pow_right_of_le_one hle hk)

private theorem renorm_ofReal_half_le_compl {P : Measure (Config 1)} [IsProbabilityMeasure P]
    {E : Set (Config 1)} (hm : MeasurableSet E) (h : P E ≤ ENNReal.ofReal (1 / 2 : ℝ)) :
    ENNReal.ofReal (1 / 2 : ℝ) ≤ P Eᶜ := by
  rw [prob_compl_eq_one_sub hm]
  have hh : (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 2 : ℝ) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
    norm_num
  exact hh ▸ tsub_le_tsub_left h _

/-- Good boxes are visited linearly often in mean, by the finite-range counting argument
of J1:989–1029 and the expectation step of J1:596. -/
theorem exists_lintegral_ncard_good_visited_ge (G : Measure ℝ≥0) [IsProbabilityMeasure G]
    (_hW : AssumptionW 1 G) (r₁ ρ : ℕ) (hr₁ : 1 ≤ r₁) :
    ∃ ε₀ c C : ℝ, 0 < ε₀ ∧ 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P], IsIIDWeights P G →
      ∀ good : Vertex 1 → Set (Config 1), (∀ s, MeasurableSet (good s)) →
      (∀ s ω ω', (∀ e ∈ edgesIn (patBox N ρ s), ω e = ω' e) → (ω ∈ good s ↔ ω' ∈ good s)) →
      (∀ s, P (good s)ᶜ ≤ ENNReal.ofReal ε₀) →
      ∀ z : Vertex 1, ∀ γ : Config 1 → (latticeGraph 1).Walk 0 z,
        (∀ p, MeasurableSet {ω | γ ω = p}) →
        (∀ᵐ ω ∂P, walkCost ω (γ ω) = passageTime ω 0 z) →
        ENNReal.ofReal (c * (l1Dist 0 z : ℝ) / N - C) ≤
          ∫⁻ ω, (({s : Vertex 1 | ω ∈ good s ∧ ∃ x ∈ (γ ω).support, x ∈ patBox N r₁ s}.ncard : ℕ) :
            ℝ≥0∞) ∂P := by
  classical
  let D := (2 * ρ + 1) ^ 2
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨(1 / 16 : ℝ) ^ (2 * D), 1 / 4, (2 * (D : ℝ) + 1) / 4,
    by positivity, by norm_num, by positivity, ?_⟩
  intro N hN P _ hP good hm hloc hε z γ _hγ _hgeo
  let d := l1Dist 0 (renormRound N z)
  let m := d / (2 * D)
  let k := 2 * D * m
  have hdm : d % (2 * D) + k = d := Nat.mod_add_div d (2 * D)
  have hrem := Nat.mod_lt d (show 0 < 2 * D by positivity)
  have hkz : k ≤ d := by omega
  have hd : d ≤ k + 2 * D := by omega
  have hNd : (l1Dist 0 z : ℝ) / N ≤ (d : ℝ) + 1 := by
    have hn : (0 : ℝ) < N := by exact_mod_cast hN
    rw [div_le_iff₀ hn, mul_comm]
    exact_mod_cast renorm_dist_le_round_dist_mul hN z
  have hkreal : (1 / 4 : ℝ) * (l1Dist 0 z : ℝ) / N - (2 * (D : ℝ) + 1) / 4 ≤
      (k : ℝ) / 4 := by
    have hd' : (d : ℝ) ≤ (k : ℝ) + 2 * (D : ℝ) := by exact_mod_cast hd
    rw [mul_div_assoc]
    linarith only [hNd, hd']
  refine (ENNReal.ofReal_le_ofReal hkreal).trans ?_
  by_cases hk : k = 0
  · simp [hk]
  let E := renormException N ρ m k good
  have hmE : MeasurableSet E := renorm_measurable_exception _ _ _ _ hm
  have hE := (renorm_exception_measure_le (N := N) (ρ := ρ) (m := m) (k := k)
    hP hm hloc hε).trans (renorm_probability_power_bound (Nat.pos_of_ne_zero hk) (rfl : k = _))
  have hEc := renorm_ofReal_half_le_compl hmE hE
  have hprod : ENNReal.ofReal ((k : ℝ) / 4) =
      ENNReal.ofReal ((k : ℝ) / 2) * ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [hprod]
  refine (mul_le_mul_right hEc _).trans ?_
  rw [← lintegral_indicator_const hmE.compl]
  refine lintegral_mono fun ω => ?_
  by_cases hω : ω ∈ Eᶜ
  · rw [Set.indicator_of_mem hω]
    have h := renorm_good_count_ge hN hr₁ (Nat.pos_of_ne_zero hk)
      (by dsimp [k, D]; rw [mul_assoc]) hkz (γ ω) good hω
    rw [← ENNReal.ofReal_natCast]
    apply ENNReal.ofReal_le_ofReal
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by
      rw [mul_comm]
      exact_mod_cast h)
  · rw [Set.indicator_of_notMem hω]
    exact zero_le

end FPPCurvature
