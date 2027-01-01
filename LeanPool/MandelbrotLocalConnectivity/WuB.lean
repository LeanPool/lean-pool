/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.WuA

/-!
# Waves, VII: separation in the form of Case 1

`Separ` and `Island` with the hypotheses of `Case1` (`notes-review/WaveBd-blueprint.md`, section
5): the levels go to `l + 3`, and the rays come from the sides `X j ε`.

* `nst_le`: a nest without its last levels;
* `gs_mono`: the sectors before the places `j` increase;
* **`no_pass`**: a connected set that misses the obstacle and the first rays of its two sides does
  not join a point before the place `j` to a point that is not before the place `j + 1`;
* **`isl_disj`**: the islands through the thin obstacles at `j` and `j'`, `j + 1 < j'`, are
  disjoint.
-/

public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Wv
open MLC.HC MLC.Lit MLC.LitRen MLC.Fib MLC.FinOrb MLC.Rg
open MLC.StarRot hiding St
open MLC.Prim (fill)
open MLC.Btt (Rb)

variable {c : ℂ} {l : ℕ} {n : ℕ → ℕ} {t t' : ℕ → ℝ} {y y' : ℕ → ℂ} {K : ℕ → Set ℂ} {x : ℕ → ℂ}

/-- a nest without its last levels -/
lemma nst_le {N M : ℕ} (S : Nst c M n t t' y y' K) (h1 : 1 ≤ N) (h : N ≤ M) :
    Nst c N n t t' y y' K :=
  ⟨h1, S.zero, fun k hk => S.lt k (hk.trans_le h), fun k hk => S.dvd k (hk.trans_le h),
    fun k h2 hk => S.lv k h2 (hk.trans h), fun k h2 hk => S.sat k h2 (hk.trans h),
    fun k hk => S.per k (hk.trans_le h)⟩

/-- the sectors before the places increase -/
lemma gs_mono (S : Nst c (l + 2) n t t' y y' K) (hl : 1 ≤ l) (C : Chn c l n t t' y K x)
    {i : ℕ} (hi : i < n l) {j j' : ℕ} (h : j ≤ j') :
    Gs c l n t t' x i j ⊆ Gs c l n t t' x i j' :=
  monotone_nat_of_le_succ (f := fun j => Gs c l n t t' x i j)
    (fun j => (cx_of S hl C).gi_mono hi j) h

/--
**No connected set passes an obstacle without meeting it or the first ray of one of its two
sides.** `X false`, `X true` as in `Case1`
-/
theorem no_pass (S : Nst c (l + 3) n t t' y y' K) (hl : 1 ≤ l) (C : Chn c l n t t' y K x)
    {k i j : ℕ} (hk : k = l + 1 ∨ k = l + 2) (hi : i < n l) {X : Bool → ℝ × ℝ} {T : Set ℂ}
    (hX :
      ∀ ε : Bool,
        (if ε then
          2 ^ i * hh (t' l) (n l * (j + 1)) (t k) ≤ (X ε).1 ∧
            (X ε).2 ≤ 2 ^ i * hh (t' l) (n l * (j + 1)) (t' k)
        else
          2 ^ i * hh (t l) (n l * (j + 1)) (t k) ≤ (X ε).1 ∧
            (X ε).2 ≤ 2 ^ i * hh (t l) (n l * (j + 1)) (t' k)))
    (hs : ∀ ε, Side c ((f c)^[i] '' Ob c l n t t' K x k j) T (X ε).1 (X ε).2) :
    ∃ z ∈ (f c)^[i] '' Ob c l n t t' K x k j,
      ∃ z' ∈ (f c)^[i] '' Ob c l n t t' K x k j,
        Ld (Rb c) (X false).1 z ∧
          Ld (Rb c) (X true).1 z' ∧
            ∀ D,
              IsPreconnected D →
                Disjoint D
                    ((f c)^[i] '' Ob c l n t t' K x k j ∪
                      (ry (Rb c) z (X false).1 ∪ ry (Rb c) z' (X true).1)) →
                  ∀ j₁ ≤ j,
                    ∀ j₂ ≥ j + 1,
                      (D ∩ closure (Gs c l n t t' x i j₁)).Nonempty →
                        D ⊆ Gs c l n t t' x i j₂ :=
  by
  have S' := nst_le S (N := l + 2) (by omega) (by omega)
  have q : (0 : ℝ) < 2 ^ i := by positivity
  obtain ⟨u1, -, z, hz, -, -, la, -, -⟩ := hs false
  obtain ⟨u2, -, z', hz', -, -, lb, -, -⟩ := hs true
  have x1 := hX false; have x2 := hX true
  simp only [Bool.false_eq_true, ite_false, ite_true] at x1 x2
  obtain ⟨a, ea⟩ : ∃ a, 2 ^ i * a = (X false).1 := ⟨(X false).1 / 2 ^ i, by field_simp⟩
  obtain ⟨b, eb⟩ : ∃ b, 2 ^ i * b = (X true).1 := ⟨(X true).1 / 2 ^ i, by field_simp⟩
  have a1 : a ∈ Icc (hh (t l) (n l * (j + 1)) (t k)) (hh (t l) (n l * (j + 1)) (t' k)) :=
    ⟨le_of_mul_le_mul_left (by rw [ea]; exact x1.1) q,
      le_of_mul_le_mul_left (by rw [ea]; exact u1.le.trans x1.2) q⟩
  have b1 : b ∈ Icc (hh (t' l) (n l * (j + 1)) (t k)) (hh (t' l) (n l * (j + 1)) (t' k)) :=
    ⟨le_of_mul_le_mul_left (by rw [eb]; exact x2.1) q,
      le_of_mul_le_mul_left (by rw [eb]; exact u2.le.trans x2.2) q⟩
  refine ⟨z, hz, z', hz', la, lb, fun D hD hd j₁ h1 j₂ h2 hne => ?_⟩
  rw [← ea] at la hd; rw [← eb] at lb hd
  have h3 := separ S' hl C k hk i hi j _ rfl a a1 b b1 z hz z' hz' la lb D hD hd
  exact
    (h3
          (hne.mono
            (inter_subset_inter_right _ (closure_mono (gs_mono S' hl C hi h1))))).trans
      (gs_mono S' hl C hi h2)

/--
**Two islands through thin obstacles that are not neighbours are disjoint**, at the time `s · n l`
-/
theorem isl_disj (S : Nst c (l + 3) n t t' y y' K) (hl : 1 ≤ l) (C : Chn c l n t t' y K x)
    {i j j' s : ℕ} (hi : i < n l) (hj : j + 1 < j') (hs : j' < s) {z z' : ℂ}
    (hz : z ∈ (f c)^[i] '' Ob c l n t t' K x (l + 2) j)
    (hz' : z' ∈ (f c)^[i] '' Ob c l n t t' K x (l + 2) j') :
    Disjoint (connectedComponentIn ((f c)^[s * n l] ⁻¹' PBw.Lit c (n (l + 2))) z)
      (connectedComponentIn ((f c)^[s * n l] ⁻¹' PBw.Lit c (n (l + 2))) z') :=
  by
  have S' := nst_le S (N := l + 2) (by omega) (by omega)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h⟩ := obst S' hl C i hi (l + 1) (Or.inl rfl) j _ rfl
  exact
    (h j' hj).mono (island S' hl C i hi j _ (Nat.mul_le_mul_right _ (by omega)) z hz)
      (island S' hl C i hi j' _ (Nat.mul_le_mul_right _ (by omega)) z' hz')

end MLC.Wv
