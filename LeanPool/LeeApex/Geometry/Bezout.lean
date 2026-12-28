/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import LeanPool.LeeApex.Geometry.BezoutMass

/-! Replacing one equation by a bounded - degree member of its pencil. -/

@[expose] public section

namespace Thresholds.Bezout
open MvPolynomial
variable {K σ ι : Type*} [Field K]

/-- Two distinct bad scalars would put both polynomials in the ideal. -/
private theorem bad_scalars {p : Ideal (MvPolynomial σ K)} {g h : MvPolynomial σ K}
    (hm : g ∉ p ∨ h ∉ p) :
    {t : K | g + C t * h ∈ p}.Subsingleton := by
  intro t ht u hu
  by_contra hne
  have hh : h ∈ p := by
    have hs := p.sub_mem ht hu
    rw [add_sub_add_left_eq_sub, ← sub_mul, ← map_sub] at hs
    have he := p.mul_mem_left (C (t - u)⁻¹) hs
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), map_one, one_mul] at he
  have hg : g ∈ p := by
    simpa only [add_sub_cancel_right] using p.sub_mem ht (p.mul_mem_left (C t) hh)
  exact hm.elim (· hg) (· hh)

private theorem sup_span_add {A : Ideal (MvPolynomial σ K)} (g : MvPolynomial σ K)
    {z : MvPolynomial σ K} (hz : z ∈ A) :
    A ⊔ Ideal.span {g + z} = A ⊔ Ideal.span {g} := by
  apply le_antisymm <;> apply sup_le le_sup_left <;> rw [Ideal.span_singleton_le_iff_mem]
  · exact Ideal.add_mem _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self g))
      (Ideal.mem_sup_left hz)
  · simpa only [add_sub_cancel_right] using
      (A ⊔ Ideal.span {g + z}).sub_mem
        (Ideal.mem_sup_right (Ideal.mem_span_singleton_self (g + z))) (Ideal.mem_sup_left hz)

/-- Keep the remaining equations fixed while moving the extra generator off a
finite family of ideals, each containing I but missing the final ideal. -/
private theorem adjust [Infinite K] {I : Ideal (MvPolynomial σ K)}
    {f : ι → MvPolynomial σ K} {F : Finset ι} {d : ℕ}
    {P : Set (Ideal (MvPolynomial σ K))} (hfin : P.Finite)
    {T : Ideal (MvPolynomial σ K)} (hP : ∀ p ∈ P, I ≤ p ∧ ¬ T ≤ p)
    (hd : ∀ j ∈ F, (f j).totalDegree ≤ d)
    {a : MvPolynomial σ K} (ha : a.totalDegree ≤ d) (hea : target I f F ⊔ Ideal.span {a} = T) :
    ∃ g : MvPolynomial σ K, g.totalDegree ≤ d ∧ (∀ p ∈ P, g ∉ p) ∧
      target I f F ⊔ Ideal.span {g} = T := by
  induction P, hfin using Set.Finite.induction_on with
  | empty => exact ⟨a, ha, by simp, hea⟩
  | @insert p P _ hfin ih =>
    obtain ⟨g, hg, hm, he⟩ := ih (fun q hq => hP q (Set.mem_insert_of_mem _ hq))
    by_cases hgp : g ∈ p
    · obtain ⟨hIp, hTp⟩ := hP p (Set.mem_insert _ _)
      have hmiss : ¬ f '' (F : Set ι) ⊆ p := by
        intro h
        apply hTp
        rw [← he]
        exact sup_le (sup_le hIp (Ideal.span_le.mpr h)) (p.span_singleton_le_iff_mem.mpr hgp)
      obtain ⟨_, ⟨j, hj, rfl⟩, hjp⟩ := Set.not_subset.mp hmiss
      let bad (q : Ideal (MvPolynomial σ K)) := {t : K | g + C t * f j ∈ q}
      have hb : (⋃ q ∈ insert p P, bad q).Finite := by
        apply (hfin.insert p).biUnion
        intro q hq
        apply Set.Subsingleton.finite
        apply bad_scalars
        rcases Set.mem_insert_iff.mp hq with rfl | h
        · exact Or.inr hjp
        · exact Or.inl (hm q h)
      obtain ⟨t, ht⟩ := hb.exists_notMem
      refine ⟨g + C t * f j, (totalDegree_add _ _).trans (max_le hg ?_), ?_, ?_⟩
      · rw [C_mul']
        exact (totalDegree_smul_le _ _).trans (hd j hj)
      · exact fun q hq h => ht (Set.mem_iUnion₂.mpr ⟨q, hq, h⟩)
      · have hj' : f j ∈ target I f F :=
          Ideal.mem_sup_right (Ideal.subset_span (Set.mem_image_of_mem f hj))
        exact (sup_span_add g ((target I f F).mul_mem_left (C t) hj')).trans he
    · refine ⟨g, hg, ?_, he⟩
      intro q hq
      rcases Set.mem_insert_iff.mp hq with rfl | h
      · exact hgp
      · exact hm q h

/-- Replace the equation at i by a polynomial of degree at most d avoiding
all relevant minimal primes. The remaining equations give the same target ideal. -/
theorem pencil [Infinite K] [Finite σ] [DecidableEq ι]
    {I : Ideal (MvPolynomial σ K)} {S : Finset (Ideal (MvPolynomial σ K))}
    {f : ι → MvPolynomial σ K} {F : Finset ι} {i : ι} {d : ℕ}
    (hS : (S : Set _) ⊆ (target I f F).minimalPrimes)
    (hno : ∀ s ∈ S, s ∉ I.minimalPrimes)
    (hi : i ∈ F) (hd : ∀ j ∈ F, (f j).totalDegree ≤ d) :
    ∃ g : MvPolynomial σ K, g.totalDegree ≤ d ∧ (∀ p ∈ relevant I S, g ∉ p) ∧
      target (I ⊔ Ideal.span {g}) f (F.erase i) = target I f F := by
  let _ := Fintype.ofFinite σ
  have hfin : (relevant I S).Finite :=
    (Ideal.finite_minimalPrimes_of_isNoetherianRing _ I).subset (fun _ hp => hp.1)
  have hP (p) (hp : p ∈ relevant I S) : I ≤ p ∧ ¬ target I f F ≤ p := by
    obtain ⟨hp, s, hs, hps⟩ := hp
    refine ⟨hp.1.2, fun h => hno s hs ?_⟩
    have hsp : s ≤ p := (hS hs).2 ⟨hp.1.1, h⟩ hps
    exact (le_antisymm hps hsp) ▸ hp
  have hbase : target I f (F.erase i) ⊔ Ideal.span {f i} = target I f F := by
    conv_rhs => rw [← Finset.insert_erase hi]
    unfold target
    rw [Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert, sup_right_comm, sup_assoc]
  obtain ⟨g, hg, hm, he⟩ := adjust hfin hP
    (fun j hj => hd j (Finset.erase_subset i F hj)) (hd i hi) hbase
  refine ⟨g, hg, hm, ?_⟩
  unfold target at he ⊢
  rw [sup_right_comm]
  exact he

end Thresholds.Bezout

/-! Affine Bézout inequalities for all components, in any characteristic. -/

noncomputable section
namespace Thresholds.Bezout
open MvPolynomial Finset

variable {K σ ι : Type*} [Field K] [Finite σ] {I : Ideal (MvPolynomial σ K)}
    {f : ι → MvPolynomial σ K} {d : ι → ℕ} {F : Finset ι} {a : ℕ}

omit [Finite σ] in
theorem generated_cut (hg : generated I a) (g : MvPolynomial σ K) :
    generated (I ⊔ Ideal.span {g}) (a + 1) := by
  classical
  obtain ⟨G, hG, rfl⟩ := hg
  refine ⟨insert g G, (card_insert_le _ _).trans (Nat.add_le_add_right hG 1), ?_⟩
  rw [Finset.coe_insert, Ideal.span_insert, sup_comm]

private theorem one_le_product (hd : ∀ i ∈ F, 1 ≤ d i) :
    1 ≤ ∏ i ∈ F, (d i : ℝ) :=
  by
    have h : 1 ≤ ∏ i ∈ F, d i := Finset.one_le_prod hd
    exact_mod_cast h

variable [IsAlgClosed K]

/-- The shift records degrees of separators. It is independent of x. -/
theorem mass_bound [Fintype σ] (hg : generated I a) (hd : ∀ i ∈ F, 1 ≤ d i)
    (hf : ∀ i ∈ F, (f i).totalDegree ≤ d i)
    {S : Finset (Ideal (MvPolynomial σ K))} (hS : (S : Set _) ⊆ (target I f F).minimalPrimes) :
    ∃ m : ℕ, ∀ x : ℝ, 0 < x → x < 1 →
      x ^ m * S.card * (1 - x) ^ a ≤ (∏ i ∈ F, (d i : ℝ)) * mass (core I S) x := by
  classical
  generalize he : S.card + F.card = n
  induction n using Nat.strong_induction_on generalizing I S F a with
  | ind n ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · refine ⟨0, fun x hx h1 => ?_⟩
      simp only [card_empty, Nat.cast_zero, mul_zero, zero_mul]
      exact mul_nonneg (by positivity) (mass_nonneg _ hx h1)
    by_cases ht : ∃ s ∈ S, s ∈ I.minimalPrimes
    · obtain ⟨s, hs, hmin⟩ := ht
      have hrest : (↑(S.erase s) : Set _) ⊆ (target I f F).minimalPrimes :=
        fun _ ht => hS (erase_subset s S ht)
      have hcard := card_erase_add_one hs
      obtain ⟨m, hm⟩ := ih ((S.erase s).card + F.card) (by omega) hg hd hf hrest rfl
      obtain ⟨e, hsplit⟩ := mass_erase hS hs hmin
      refine ⟨e + m, fun x hx h1 => ?_⟩
      have hpart : x ^ m * (1 - x) ^ a ≤ (∏ i ∈ F, (d i : ℝ)) * mass s x :=
        mul_le_mul ((pow_le_one₀ hx.le h1.le).trans (one_le_product hd))
          (mass_min hg hmin hx h1) (pow_nonneg (sub_nonneg.mpr h1.le) _) (by positivity)
      have hsz : (S.card : ℝ) = (S.erase s).card + (1 : ℝ) := by exact_mod_cast hcard.symm
      calc
        _ = x ^ e * (x ^ m * (S.erase s).card * (1 - x) ^ a + x ^ m * (1 - x) ^ a) := by
          rw [hsz, pow_add]
          ring
        _ ≤ x ^ e * ((∏ i ∈ F, (d i : ℝ)) * mass (core I (S.erase s)) x +
              (∏ i ∈ F, (d i : ℝ)) * mass s x) :=
          mul_le_mul_of_nonneg_left (add_le_add (hm x hx h1) hpart) (by positivity)
        _ ≤ _ := by
          rw [← mul_add, mul_left_comm]
          exact mul_le_mul_of_nonneg_left (hsplit x hx h1) (by positivity)
    · push Not at ht
      have hneF : F.Nonempty := by
        obtain ⟨s, hs⟩ := hne
        by_contra! h
        apply ht s hs
        simpa [target, h] using hS hs
      obtain ⟨i, hi, hmax⟩ := exists_max_image F d hneF
      obtain ⟨g, hdeg, hav, heq⟩ := pencil hS ht hi (fun j hj => (hf j hj).trans (hmax j hj))
      have h' : (S : Set _) ⊆ (target (I ⊔ Ideal.span {g}) f (F.erase i)).minimalPrimes := by
        rwa [heq]
      have her := card_erase_add_one hi
      obtain ⟨m, hm⟩ := ih (S.card + (F.erase i).card) (by omega) (generated_cut hg g)
        (F := F.erase i) (fun j hj => hd j (erase_subset i F hj))
        (fun j hj => hf j (erase_subset i F hj))
        h' rfl
      refine ⟨m, fun x hx h1 => ?_⟩
      apply le_of_mul_le_mul_right _ (sub_pos.mpr h1)
      calc
        _ = x ^ m * S.card * (1 - x) ^ (a + 1) := by rw [mul_assoc, pow_succ]
        _ ≤ _ := hm x hx h1
        _ ≤ (∏ j ∈ F.erase i, (d j : ℝ)) * (d i * (1 - x) * mass (core I S) x) :=
          mul_le_mul_of_nonneg_left (mass_cut hdeg hav hx h1) (by positivity)
        _ = _ := by
          rw [← prod_erase_mul F (fun j => (d j : ℝ)) hi]
          ring

open Filter Topology

private theorem remove_shift {m : ℕ} {a b : ℝ}
    (h : ∀ x : ℝ, 0 < x → x < 1 → x ^ m * a ≤ b) : a ≤ b := by
  have hc : Tendsto (fun x : ℝ => x ^ m * a) (𝓝[<] 1) (𝓝 (1 ^ m * a)) :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).pow m).mul_const a
  rw [one_pow, one_mul] at hc
  apply le_of_tendsto hc
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with x hx hx'
  exact h x hx' hx

/-- Distinct components of all dimensions count once each, even for
overdetermined systems or equations that vanish identically. -/
theorem affine_bezout (F : Finset ι) (f : ι → MvPolynomial σ K) (d : ι → ℕ)
    (hd : ∀ i ∈ F, 1 ≤ d i) (hf : ∀ i ∈ F, (f i).totalDegree ≤ d i) :
    (Ideal.span (f '' (F : Set ι))).minimalPrimes.ncard ≤ ∏ i ∈ F, d i := by
  classical
  let _ := Fintype.ofFinite σ
  let J := Ideal.span (f '' (F : Set ι))
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing _ J
  have hg : generated (⊥ : Ideal (MvPolynomial σ K)) 0 := ⟨∅, by simp, by simp⟩
  have hS : (hfin.toFinset : Set _) ⊆ (target ⊥ f F).minimalPrimes := by
    simp [target, J]
  obtain ⟨m, hm⟩ := mass_bound hg hd hf hS
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have h : (hfin.toFinset.card : ℝ) ≤ ∏ i ∈ F, (d i : ℝ) := by
    apply remove_shift (m := m)
    intro x hx h1
    simpa only [pow_zero, mul_one] using (hm x hx h1).trans
      (mul_le_of_le_one_right (by positivity) (mass_le (core ⊥ hfin.toFinset) hx h1))
  exact_mod_cast h

theorem bezout_components [Fintype ι] (f : ι → MvPolynomial σ K) (d : ι → ℕ)
    (hd : ∀ i, 1 ≤ d i) (hf : ∀ i, (f i).totalDegree ≤ d i) :
    (Ideal.span (Set.range f)).minimalPrimes.ncard ≤ ∏ i, d i := by
  simpa using affine_bezout univ f d (fun i _ => hd i) (fun i _ => hf i)

theorem bezout_points [Fintype ι] (f : ι → MvPolynomial σ K) (d : ι → ℕ)
    (hd : ∀ i, 1 ≤ d i) (hf : ∀ i, (f i).totalDegree ≤ d i)
    (hfin : (zeroLocus K (Ideal.span (Set.range f))).Finite) :
    (zeroLocus K (Ideal.span (Set.range f))).ncard ≤ ∏ i, d i :=
  (zeros_le_minimal _ hfin).trans (bezout_components f d hd hf)

end Thresholds.Bezout
end
