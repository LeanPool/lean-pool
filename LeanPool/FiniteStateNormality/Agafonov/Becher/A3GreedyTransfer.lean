/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3Good
public import LeanPool.FiniteStateNormality.Agafonov.Becher.A3Emission

/-!
# Transfer from greedy cylinders to the constructed streams

Álvarez, Becher and Carton, Finite-state independence and normal
sequences, JCSS 103 (2019), Definition 20 and Algorithm 5.22.

A positive count at every stage supplies a witness of that stage's
finite tests. To transfer an earlier test, use a sufficiently late
stage that both selected input prefixes cover the earlier horizon.
The exact emission cylinder description then gives the required
finite-prefix dependence, without a productivity assumption.
-/

@[expose] public section



namespace Agafonov.Becher.A3

/-- A fold whose individual updates are identities leaves its
accumulator unchanged. This applies to each loop of the cylinder count. -/
private theorem transfer_fold_eq {α : Type} (step : ℕ → α → ℕ)
    (zs : List α) (h : ∀ z ∈ zs, ∀ n : ℕ, step n z = n) (n : ℕ) :
    zs.foldl step n = n := by
  induction zs generalizing n with
  | nil => rfl
  | cons z zs ih =>
      calc
        (z::zs).foldl step n = zs.foldl step (step n z) := rfl
        _ = zs.foldl step n := congrArg (zs.foldl step) (h z List.mem_cons_self n)
        _ = n := ih (fun v hv => h v (List.mem_cons_of_mem _ hv)) n

/-- Algorithm 5.22: a nonzero executable cylinder count supplies
a pair satisfying the prefix constraints and all the stage's tests. -/
private theorem transfer_count_witness (a : ℕ) (ha : 0 < a)
    (j : ℕ) (p : PrefixPair a) (hc : cylinderCount a ha j p ≠ 0) :
    ∃ x y : ℕ → Fin a,
      prefixList x p.1.length = p.1 ∧
      prefixList y p.2.length = p.2 ∧
      allRationalGood a ha (j+1) x y = true := by
  classical
  by_contra hn
  let H := horizon a (j+1)
  let test (i k : ℕ) : Bool :=
    (prefixList (digit a ha i) p.1.length == p.1) &&
      (prefixList (digit a ha k) p.2.length == p.2) &&
      allRationalGood a ha (j+1) (digit a ha i) (digit a ha k)
  have ht (i k : ℕ) : test i k = false := by
    cases he : test i k with
    | false => rfl
    | true =>
        exfalso
        apply hn
        change ((prefixList (digit a ha i) p.1.length == p.1) &&
          (prefixList (digit a ha k) p.2.length == p.2) &&
          allRationalGood a ha (j+1) (digit a ha i) (digit a ha k)) = true at he
        simp only [Bool.and_eq_true_iff, beq_iff_eq] at he
        exact ⟨digit a ha i,digit a ha k,he.1.1,he.1.2,he.2⟩
  apply hc
  change (List.range (a^H)).foldl (fun count i =>
    (List.range (a^H)).foldl (fun acc k =>
      if test i k then acc+1 else acc) count) 0 = 0
  apply transfer_fold_eq
  intro i _ n
  apply transfer_fold_eq
  intro k _ acc
  simp [ht i k]

/-- A positive chosen mass has a witness in the corresponding
executable cylinder, for every successor stage. -/
private theorem transfer_mass_witness (a : ℕ) (ha : 0 < a)
    (k : ℕ) (h : 0 < chosenMass a ha (k + 1)) :
    ∃ x y : ℕ → Fin a,
      prefixList x (prefixes a ha (k+1)).1.length = (prefixes a ha (k+1)).1 ∧
      prefixList y (prefixes a ha (k+1)).2.length = (prefixes a ha (k+1)).2 ∧
      allRationalGood a ha (k+1) x y = true := by
  apply transfer_count_witness a ha k (prefixes a ha (k+1))
  intro hz
  change 0 < (cylinderCount a ha k (prefixes a ha (k+1)) : ℝ) /
    (a : ℝ)^(2 * horizon a (k+1)) at h
  simp [hz] at h

/-- Agreement on a longer prefix implies agreement at every
shorter cutoff, including the empty prefix. -/
private theorem transfer_prefix_restrict {α : Type} (x y : ℕ → α)
    {n m : ℕ} (hn : n ≤ m) (he : prefixList x m = prefixList y m) :
    prefixList x n = prefixList y n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [prefix_add x n d,prefix_add y n d] at he
  exact List.append_inj_left he (by simp)

/-- The finite emission of a complete schedule depends on at most
the first n letters of each input. Its actual consumed prefix
lengths add to n, by the exact emission-cylinder description. -/
private theorem transfer_emission_congr {a : ℕ} {Q : Type}
    (M : CompleteDriver a a Q) (x y x' y' : ℕ → Fin a) (n : ℕ)
    (hx : prefixList x n = prefixList x' n)
    (hy : prefixList y n = prefixList y' n) :
    M.emissionPrefix x y n = M.emissionPrefix x' y' n := by
  let u := M.emissionPrefix x y n
  have hu : u.length = n := CompleteDriver.emissionPrefix_length M x y n
  have he : M.emissionPrefix x y u.length = u := by rw [hu]
  have h := (emissionSplit_spec M x y u).mp he
  change prefixList x (emissionSplit M u).1.length = (emissionSplit M u).1 ∧
    prefixList y (emissionSplit M u).2.length = (emissionSplit M u).2 at h
  have hlen := emissionSplit_length M u
  rw [hu] at hlen
  have hleft : (emissionSplit M u).1.length ≤ n := by omega
  have hright : (emissionSplit M u).2.length ≤ n := by omega
  have hx' := transfer_prefix_restrict x x' hleft hx
  have hy' := transfer_prefix_restrict y y' hright hy
  have he' : M.emissionPrefix x' y' u.length = u := by
    apply (emissionSplit_spec M x' y' u).mpr
    change prefixList x' (emissionSplit M u).1.length = (emissionSplit M u).1 ∧
      prefixList y' (emissionSplit M u).2.length = (emissionSplit M u).2
    exact ⟨hx'.symm.trans h.1,hy'.symm.trans h.2⟩
  rw [hu] at he'
  exact he'.symm

/-- Definition 15: the rational test transfers between any two
pairs agreeing through its specified finite horizon. -/
private theorem transfer_rational_good (a : ℕ) (ha : 0 < a) (hab : 2 ≤ a)
    (s : ℕ) (x y x' y' : ℕ → Fin a)
    (hx : prefixList x (a ^ s) = prefixList x' (a ^ s))
    (hy : prefixList y (a ^ s) = prefixList y' (a ^ s))
    (hg : rationalGood a ha s x y = true) :
    rationalGood a ha s x' y' = true := by
  have h := (rationalGoodSpecStatement_holds a ha hab s x y).mp hg
  apply (rationalGoodSpecStatement_holds a ha hab s x' y').mpr
  change ∀ i, i < a^s → ∀ u : List (Fin a), 0 < u.length → u.length ≤ s/4 →
    (x',y') ∈ goodEvent (enumerateDriver a i).2 (((a : ℝ)^(s/4))⁻¹) u (a^s)
  change ∀ i, i < a^s → ∀ u : List (Fin a), 0 < u.length → u.length ≤ s/4 →
    (x,y) ∈ goodEvent (enumerateDriver a i).2 (((a : ℝ)^(s/4))⁻¹) u (a^s) at h
  intro i hi u hu hlu
  have he := h i hi u hu hlu
  change |(containedCount u ((enumerateDriver a i).2.emissionPrefix x y (a^s)) : ℝ) -
    ((a^s : ℕ) : ℝ)/(a : ℝ)^u.length| <
      (((a : ℝ)^(s/4))⁻¹)*((a^s : ℕ) : ℝ) at he
  change |(containedCount u ((enumerateDriver a i).2.emissionPrefix x' y' (a^s)) : ℝ) -
    ((a^s : ℕ) : ℝ)/(a : ℝ)^u.length| <
      (((a : ℝ)^(s/4))⁻¹)*((a^s : ℕ) : ℝ)
  rw [← transfer_emission_congr (enumerateDriver a i).2 x y x' y' (a^s) hx hy]
  exact he

/-- Algorithm 5.22: positive chosen cylinders at every stage and
consistent constructed prefixes imply all rational good tests for
the two specified infinite streams. In particular the witnesses
need not be a consistent sequence of entire infinite pairs. -/
theorem GreedyCylinderTransferStatement_holds : GreedyCylinderTransferStatement := by
  intro a ha hab hmass hprefix j
  let H := horizon a j
  let k := 2*H+j
  obtain ⟨x,y,hx,hy,hgood⟩ := transfer_mass_witness a ha k (hmass (k+1))
  have hpre := hprefix (k+1)
  have hlen := prefixes_lengths a ha (k+1)
  have hleft : H ≤ (prefixes a ha (k+1)).1.length := by
    rw [hlen.1]
    change H ≤ (2*H+j+1+1)/2
    omega
  have hright : H ≤ (prefixes a ha (k+1)).2.length := by
    rw [hlen.2]
    change H ≤ (2*H+j+1)/2
    omega
  have hagreeL := hx.trans hpre.1.symm
  have hagreeR := hy.trans hpre.2.symm
  unfold allRationalGood at hgood ⊢
  apply List.all_eq_true.mpr
  intro i hi
  have hil : i < j := List.mem_range.mp hi
  have hik : i < k+1 := by
    change i < 2*H+j+1
    omega
  have htest := List.all_eq_true.mp hgood i (List.mem_range.mpr hik)
  have hH : a^(96+i+1) ≤ H := by
    change a^(96+i+1) ≤ a^(96+j)
    exact Nat.pow_le_pow_of_le (by omega : 1 < a) (by omega)
  exact transfer_rational_good a ha hab (96+i+1) x y
    (constructedLeft a ha) (constructedRight a ha)
    (transfer_prefix_restrict x (constructedLeft a ha) (hH.trans hleft) hagreeL)
    (transfer_prefix_restrict y (constructedRight a ha) (hH.trans hright) hagreeR)
    htest

end Agafonov.Becher.A3
