/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.Toolkit.Hypercube.MajorityIsStablest.Elementary
public import LeanPool.SumOfSquares.Toolkit.Hypercube.MajorityIsStablest.Grid
public import LeanPool.SumOfSquares.Toolkit.Hypercube.MajorityIsStablest.FourthMoment

/-!
# Majority is Stablest: the main regime

For `0 < ρ < 1` and `0 < κ < min(ρ/4, arccos ρ/(2π))`, Majority is Stablest in the degree, width,
and size of the headline, from any system containing the box and the mean equalities
(`SoS.MIS.derives_regime_main`).

**Proof.** Steps 1–5 of `SoS.Derives.majority_is_stablest`, in degree `2N + 2 ≤ d₀`
(`SoS.MIS.two_mul_degN_add_two_le`) with the cutoff `cutoff ρ κ ≤ d₁` and the coefficient
`coeffC ρ κ ≤ c` of the proof (`SoS.MIS.cutoff_le`, `SoS.MIS.coeffC_le`), which are then raised
to `d₁` and `c` (`SoS.MIS.derives_lowInf_sq_mono`). The sizes of the steps, `n` one-bit proofs
(`SoS.MIS.oneBitSize`), two fourth-moment bounds (`SoS.MIS.fourthMomentSize`), and the grid term
`(8N + 1) (3/L)^{2N}`, are bounded by the size of the headline.
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset SoS.Gaussian.Borell

namespace MIS

/-! ### Tensor Bernstein polynomials -/

section Tensor

/-- The degree and `‖·‖₁` of a tensor Bernstein polynomial of grid values in `[0, B]`, in two
variables. -/
private theorem tensor_X_bounds {N : ℕ} {c : ℕ → ℕ → ℝ} {a L B : ℝ} (ha : 0 ≤ a) (hL : 0 < L)
    (hc : ∀ k ≤ N, ∀ l ≤ N, 0 ≤ c k l ∧ c k l ≤ B) :
    (tensor N N c a L (X 0) (X 1) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 * N ∧
      coeffNorm1 (tensor N N c a L (X 0) (X 1) : MvPolynomial (Fin 2) ℝ) ≤
        B * ((2 + 2 * a + L) / L) ^ (2 * N) := by
  set A : System (Fin 2) :=
    System.ineqs (Set.range (fun i ↦ X i - C a) ∪ Set.range fun i ↦ C (a + L) - X i)
  have hd : ∀ i : Fin 2, (X i - C a : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := fun i ↦
    (totalDegree_sub_le_of_le (totalDegree_X i).le (totalDegree_C a).le).trans (by simp)
  have hd' : ∀ i : Fin 2, (C (a + L) - X i : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 := fun i ↦
    (totalDegree_sub_le_of_le (totalDegree_C _).le (totalDegree_X i).le).trans (by simp)
  have h₁ : ∀ i, Derives A 1 1 (1 + a) (X i - C a) := fun i ↦
    (Derives.of_mem (Or.inl ⟨i, rfl⟩) (hd i)).mono_size
      ((coeffNorm1_sub_le_of_le (coeffNorm1_X i).le (coeffNorm1_C a).le).trans_eq
        (by rw [abs_of_nonneg ha]))
  have h₂ : ∀ i, Derives A 1 1 (a + L + 1) (C (a + L) - X i) := fun i ↦
    (Derives.of_mem (Or.inr ⟨i, rfl⟩) (hd' i)).mono_size
      ((coeffNorm1_sub_le_of_le (coeffNorm1_C _).le (coeffNorm1_X i).le).trans_eq
        (by rw [abs_of_nonneg (by linarith)]))
  have h := Derives.tensor_of_nonneg hL (h₁ 0) (h₂ 0) (h₁ 1) (h₂ 1) hc
  refine ⟨h.totalDegree_le.trans (by omega), h.coeffNorm1_le.trans_eq ?_⟩
  rw [mul_assoc, ← pow_add, ← two_mul]
  ring_nf

end Tensor

/-! ### Smoothed truth tables -/

section Smooth

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : Type*} {a L r : ℝ}

private theorem rename_smoothCoeff_empty (e : (ι → Bool) → σ) :
    rename e (smoothCoeff a L r (∅ : Finset ι)) = C a + C L * rename e (Cube.coeff ∅) := by
  simp [smoothCoeff]

private theorem rename_smoothCoeff_of_ne (e : (ι → Bool) → σ) {S : Finset ι} (hS : S ≠ ∅) :
    rename e (smoothCoeff a L r S) = C (L * r ^ S.card) * rename e (Cube.coeff S) := by
  simp [smoothCoeff, hS]

private theorem condExp_rename_sub_C (e : (ι → Bool) → σ) (D : Finset ι) (x : ι → Bool) :
    condExp (fun S ↦ rename e (smoothCoeff a L r S)) D x - C a =
      rename e (condExp (smoothCoeff a L r) D x - C a) := by
  rw [condExp_rename, map_sub, rename_C]

private theorem C_sub_condExp_rename (e : (ι → Bool) → σ) (D : Finset ι) (x : ι → Bool) :
    C (a + L) - condExp (fun S ↦ rename e (smoothCoeff a L r S)) D x =
      rename e (C (a + L) - condExp (smoothCoeff a L r) D x) := by
  rw [condExp_rename, map_sub, rename_C]

/-- The box `[a, a + L]` for the conditional expectations of a renamed smoothed truth table, in
degree `1` with sizes `1` and `2`. -/
private theorem derives_condExp_rename (e : (ι → Bool) → σ) (ha : 0 ≤ a) (hL : 0 < L)
    (haL : 2 * a + L ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (D : Finset ι) (x : ι → Bool) :
    Derives (boxSystem σ) 1 1 1 (condExp (fun S ↦ rename e (smoothCoeff a L r S)) D x - C a) ∧
      Derives (boxSystem σ) 1 1 2
        (C (a + L) - condExp (fun S ↦ rename e (smoothCoeff a L r S)) D x) := by
  have hd := totalDegree_condExp_smoothCoeff_le (a := a) (L := L) (r := r) D x
  have hn := coeffNorm1_condExp_smoothCoeff_le ha hL.le hr0 hr1 D x
  rw [condExp_rename_sub_C, C_sub_condExp_rename]
  constructor
  · refine (derives_rename_boxSystem (derives_condExp_smoothCoeff_sub hL hr0 hr1 D x) e).mono ?_ ?_
    · exact (totalDegree_sub_le_of_le hd (totalDegree_C a).le).trans (by simp)
    · exact (coeffNorm1_sub_le_of_le hn (coeffNorm1_C a).le).trans
        (by rw [abs_of_nonneg ha]; linarith)
  · refine (derives_rename_boxSystem (derives_sub_condExp_smoothCoeff hL hr0 hr1 D x) e).mono ?_ ?_
    · exact (totalDegree_sub_le_of_le (totalDegree_C _).le hd).trans (by simp)
    · exact (coeffNorm1_sub_le_of_le (coeffNorm1_C _).le hn).trans
        (by rw [abs_of_nonneg (by linarith)]; linarith)

end Smooth

/-! ### The means -/

section Means

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : System ((ι → Bool) ⊕ (ι → Bool))}
  {μ ν : ℝ}

/-- The mean equality times `C L`. -/
private theorem derivesEq_mean {σ : Type*} {A : System σ} {f : MvPolynomial σ ℝ} {m L : ℝ}
    (hf : f - C m ∈ A.eq) (hfd : f.totalDegree ≤ 1) (k : ℕ) :
    DerivesEq A (k + 1) (1 * coeffNorm1 (C L * (f - C m))) (C L * (f - C m)) := by
  refine (DerivesEq.ideal hf (C L) ?_).mono_size ?_
  · rw [totalDegree_C, zero_add]
    exact (totalDegree_sub_le_of_le hfd (totalDegree_C m).le).trans (by simp)
  · rw [coeffNorm1_C_mul, coeffNorm1_C, one_mul]

/-- **The means.** Substituting `F̂(∅) = a + L f̂(∅)` and `G_hat(∅) = a + L ĝ(∅)` into a tensor
Bernstein polynomial of grid values in `[0, B]` gives its value at `(a + L μ, a + L ν)`. -/
private theorem derivesEq_tensor_means
    (hμA : rename Sum.inl (Cube.coeff (∅ : Finset ι)) - C μ ∈ A.eq)
    (hνA : rename Sum.inr (Cube.coeff (∅ : Finset ι)) - C ν ∈ A.eq) {N : ℕ} {c : ℕ → ℕ → ℝ}
    {a L B : ℝ} (ha : 0 ≤ a) (hL : 0 < L) (haL : 2 * a + L ≤ 1)
    (hc : ∀ k ≤ N, ∀ l ≤ N, 0 ≤ c k l ∧ c k l ≤ B) (hμ : μ ∈ Set.Icc (0 : ℝ) 1)
    (hν : ν ∈ Set.Icc (0 : ℝ) 1) :
    DerivesEq A (2 * N + 1) (4 * N * B * (3 / L) ^ (2 * N))
      (tensor N N c a L (C a + C L * rename Sum.inl (Cube.coeff ∅))
          (C a + C L * rename Sum.inr (Cube.coeff ∅)) -
        C (tensor N N c a L (a + L * μ) (a + L * ν))) := by
  set f0 : MvPolynomial ((ι → Bool) ⊕ (ι → Bool)) ℝ := rename Sum.inl (Cube.coeff ∅)
  set g0 : MvPolynomial ((ι → Bool) ⊕ (ι → Bool)) ℝ := rename Sum.inr (Cube.coeff ∅)
  set p : Fin 2 → ℝ := ![a + L * μ, a + L * ν]
  set φ : Fin 2 → MvPolynomial ((ι → Bool) ⊕ (ι → Bool)) ℝ := ![C a + C L * f0, C a + C L * g0]
  set T : MvPolynomial (Fin 2) ℝ := tensor N N c a L (X 0) (X 1)
  have hp : ∀ i, |p i| ≤ 1 := by
    intro i
    fin_cases i <;> simp only [p, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> rw [abs_le] <;> constructor <;>
      nlinarith [hμ.1, hμ.2, hν.1, hν.2]
  obtain ⟨hTd, hTn⟩ := tensor_X_bounds ha hL hc
  have hB : 0 ≤ B := (hc 0 (Nat.zero_le _) 0 (Nat.zero_le _)).1.trans
    (hc 0 (Nat.zero_le _) 0 (Nat.zero_le _)).2
  have hZ : 2 * (T.totalDegree : ℝ) * coeffNorm1 T ≤ 4 * N * B * (3 / L) ^ (2 * N) := by
    have h1 : (T.totalDegree : ℝ) ≤ 2 * N := by exact_mod_cast hTd
    have h2 : ((2 + 2 * a + L) / L) ^ (2 * N) ≤ (3 / L) ^ (2 * N) :=
      pow_le_pow_left₀ (by positivity) (by gcongr; linarith) _
    have h3 := hTn.trans (mul_le_mul_of_nonneg_left h2 hB)
    calc 2 * (T.totalDegree : ℝ) * coeffNorm1 T ≤ 2 * (2 * N) * (B * (3 / L) ^ (2 * N)) := by
          gcongr
      _ = _ := by ring
  have hφd : ∀ j, (φ j).totalDegree ≤ 1 := by
    intro j
    fin_cases j <;> exact (totalDegree_add_le_of_le (totalDegree_C a).le ((totalDegree_C_mul_le _
      _).trans (Cube.totalDegree_rename_coeff_le _ ∅))).trans (by simp)
  have hφn' : ∀ e : (ι → Bool) → (ι → Bool) ⊕ (ι → Bool),
      coeffNorm1 (C a + C L * rename e (Cube.coeff ∅)) ≤ 1 := by
    intro e
    have h1 : coeffNorm1 (C L * rename e (Cube.coeff (∅ : Finset ι))) ≤ L * 1 := by
      rw [coeffNorm1_C_mul, abs_of_pos hL]
      exact mul_le_mul_of_nonneg_left (Cube.coeffNorm1_rename_coeff_le _ ∅) hL.le
    refine (coeffNorm1_add_le_of_le (coeffNorm1_C a).le h1).trans ?_
    rw [abs_of_nonneg ha]
    linarith
  have hφn : ∀ j, coeffNorm1 (φ j) ≤ 1 := by
    intro j
    fin_cases j
    · exact hφn' Sum.inl
    · exact hφn' Sum.inr
  have hEq : ∀ b ∈ (System.eqs (Set.range fun i ↦ X i - C (p i))).eq,
      DerivesEq A ((aeval φ b).totalDegree + 1) (1 * coeffNorm1 (aeval φ b))
        (aeval φ b) := by
    rintro _ ⟨i, rfl⟩
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · have e0 : aeval φ (X 0 - C (p 0)) = C L * (f0 - C μ) := by
        simp [φ, p]
        ring
      change DerivesEq _ ((aeval φ (X 0 - C (p 0))).totalDegree + 1) _ _
      rw [e0]
      exact derivesEq_mean hμA (Cube.totalDegree_rename_coeff_le _ ∅) _
    · have e1 : aeval φ (X 1 - C (p 1)) = C L * (g0 - C ν) := by
        simp [φ, p]
        ring
      change DerivesEq _ ((aeval φ (X 1 - C (p 1))).totalDegree + 1) _ _
      rw [e1]
      exact derivesEq_mean hνA (Cube.totalDegree_rename_coeff_le _ ∅) _
  have h1 := ((DerivesEq.sub_C_eval p hp T).mono hTd hZ).apply φ hφd le_rfl hφn zero_le_one hEq
  refine (h1.mono (by omega) (by simp)).congr ?_
  have hev : eval p T = tensor N N c a L (a + L * μ) (a + L * ν) := by
    rw [← aeval_eq_eval, map_tensor, aeval_X, aeval_X]
    rfl
  rw [map_sub, aeval_C, algebraMap_eq, hev, map_tensor, aeval_X, aeval_X]
  rfl

end Means

/-! ### The steps of the main regime -/

section Steps

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The one-bit inequality for the tensor Bernstein polynomial of `J_t` on `[a, 1 - a]²`. -/
private theorem derives_one_bit_kernel {t a q : ℝ} {N : ℕ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hN : 4 ≤ N) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hqt : q * Real.exp (2 * ((1 - 2 * a) / N) / (a * (1 - t))) ≤
      (1 - 1 / (N : ℝ)) * Real.exp (-(2 * ((1 - 2 * a) / N) / (a * (1 - t)))) * t) :
    Derives (endpointBox a (a + (1 - 2 * a))) (2 * N + 2) 8
      (oneBitSize N (1 - 2 * a) ((bound40 t a + 4 * bound31 t a + 3 * bound22 t a) / 24))
      (oneBitTarget N (kernelGrid t a N) a (1 - 2 * a) q
        ((bound40 t a + 4 * bound31 t a + 3 * bound22 t a) / 24)) := by
  have hM : (bound4 t a 4 + 4 * bound4 t a 3 + 3 * bound4 t a 2) / 24 =
      (bound40 t a + 4 * bound31 t a + 3 * bound22 t a) / 24 := by
    simp [bound4]
  rw [← hM]
  have hN2 : 2 ≤ N := by omega
  exact Derives.one_bit hN ha.1.le (by linarith [ha.2]) (by linarith [ha.2]) hq0 hq1
    (fun k hk l hl ↦ kernelGrid_mem ht ha (by omega) hk hl)
    (fun k hk l hl ↦ (hess_kernelGrid ht ha hN2 hq0 hqt hk hl).1)
    (fun k hk l hl ↦ (hess_kernelGrid ht ha hN2 hq0 hqt hk hl).2.1)
    (fun k hk l hl ↦ (hess_kernelGrid ht ha hN2 hq0 hqt hk hl).2.2)
    (fun j hj k l hk hl ↦ abs_fdx_fdy_kernelGrid_le ht ha (by omega) hj hk hl)
    (by simp [bound4]) (by simp [bound4])

/-- The one-bit inequality, tensorized over the coordinates, for the smoothed truth tables. -/
private theorem derives_tensorize_kernel {t a q r Cst : ℝ} {N : ℕ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hN : 4 ≤ N) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hqt : q * Real.exp (2 * ((1 - 2 * a) / N) / (a * (1 - t))) ≤
      (1 - 1 / (N : ℝ)) * Real.exp (-(2 * ((1 - 2 * a) / N) / (a * (1 - t)))) * t)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hCst : (bound40 t a + 4 * bound31 t a + 3 * bound22 t a) / 24 = Cst) :
    Derives (boxSystem ((ι → Bool) ⊕ (ι → Bool))) (2 * N + 2) 8
      (Fintype.card ι * oneBitSize N (1 - 2 * a) Cst)
      (tensor N N (kernelGrid t a N) a (1 - 2 * a)
          (C a + C (1 - 2 * a) * rename Sum.inl (Cube.coeff ∅))
          (C a + C (1 - 2 * a) * rename Sum.inr (Cube.coeff ∅)) +
        C (Cst / 2 ^ Fintype.card ι) *
          ∑ i, ∑ x : ι → Bool,
            (martDiff (fun S ↦ rename Sum.inl (smoothCoeff a (1 - 2 * a) r S)) i x ^ 4 +
              martDiff (fun S ↦ rename Sum.inr (smoothCoeff a (1 - 2 * a) r S)) i x ^ 4) -
        ∑ x : ι → Bool, ∑ y : ι → Bool, C (Cube.corrWeight q x y) *
          tensor N N (kernelGrid t a N) a (1 - 2 * a)
            (condExp (fun S ↦ rename Sum.inl (smoothCoeff a (1 - 2 * a) r S)) univ x)
            (condExp (fun S ↦ rename Sum.inr (smoothCoeff a (1 - 2 * a) r S)) univ y)) := by
  subst hCst
  rw [← rename_smoothCoeff_empty (r := r), ← rename_smoothCoeff_empty (r := r)]
  have hL : 0 < 1 - 2 * a := by linarith [ha.2]
  have hFd : ∀ (e : (ι → Bool) → (ι → Bool) ⊕ (ι → Bool)) D x,
      (condExp (fun S ↦ rename e (smoothCoeff a (1 - 2 * a) r S)) D x).totalDegree ≤ 1 :=
    fun e D x ↦ by
      rw [condExp_rename]
      exact (totalDegree_rename_le _ _).trans (totalDegree_condExp_smoothCoeff_le D x)
  have hFn : ∀ (e : (ι → Bool) → (ι → Bool) ⊕ (ι → Bool)) D x,
      coeffNorm1 (condExp (fun S ↦ rename e (smoothCoeff a (1 - 2 * a) r S)) D x) ≤ 1 :=
    fun e D x ↦ by
      rw [condExp_rename]
      exact (coeffNorm1_rename_le _ _).trans ((coeffNorm1_condExp_smoothCoeff_le ha.1.le hL.le
        hr0 hr1 D x).trans (by linarith [ha.1]))
  have hFa : ∀ {e : (ι → Bool) → (ι → Bool) ⊕ (ι → Bool)}, Function.Injective e → ∀ D x,
      Derives (boxSystem _)
        (condExp (fun S ↦ rename e (smoothCoeff a (1 - 2 * a) r S)) D x - C a).totalDegree 1
        (coeffNorm1 (condExp (fun S ↦ rename e (smoothCoeff a (1 - 2 * a) r S)) D x - C a))
        (condExp (fun S ↦ rename e (smoothCoeff a (1 - 2 * a) r S)) D x - C a) :=
    fun he D x ↦ by
      rw [condExp_rename_sub_C]
      exact derives_rename_boxSystem_self (derives_condExp_smoothCoeff_sub hL hr0 hr1 D x) he
  have hFb : ∀ {e : (ι → Bool) → (ι → Bool) ⊕ (ι → Bool)}, Function.Injective e → ∀ D x,
      Derives (boxSystem _) (C (a + (1 - 2 * a)) -
          condExp (fun S ↦ rename e (smoothCoeff a (1 - 2 * a) r S)) D x).totalDegree 1
        (coeffNorm1 (C (a + (1 - 2 * a)) -
          condExp (fun S ↦ rename e (smoothCoeff a (1 - 2 * a) r S)) D x))
        (C (a + (1 - 2 * a)) - condExp (fun S ↦ rename e (smoothCoeff a (1 - 2 * a) r S)) D x) :=
    fun he D x ↦ by
      rw [C_sub_condExp_rename]
      exact derives_rename_boxSystem_self (derives_sub_condExp_smoothCoeff hL hr0 hr1 D x) he
  exact Derives.tensorize (F := fun S ↦ rename Sum.inl (smoothCoeff a (1 - 2 * a) r S))
    (G := fun S ↦ rename Sum.inr (smoothCoeff a (1 - 2 * a) r S)) hq0 hq1
    (derives_one_bit_kernel ht ha hN hq0 hq1 hqt) (hFd _) (hFn _)
    (hFa Sum.inl_injective) (hFb Sum.inl_injective) (hFd _) (hFn _) (hFa Sum.inr_injective)
    (hFb Sum.inr_injective)

/-- `E P(F(x), G(y)) ≥ E[F(x) G(y)]` for the tensor Bernstein polynomial `P` of the grid values
of `J_t`. -/
private theorem derives_tensor_sub_mul {t a q r : ℝ} {N : ℕ} (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hN : 1 ≤ N) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) :
    Derives (boxSystem ((ι → Bool) ⊕ (ι → Bool))) (2 * N) 4 ((3 / (1 - 2 * a)) ^ (2 * N))
      (∑ x : ι → Bool, ∑ y : ι → Bool, C (Cube.corrWeight q x y) *
          tensor N N (kernelGrid t a N) a (1 - 2 * a)
            (condExp (fun S ↦ rename Sum.inl (smoothCoeff a (1 - 2 * a) r S)) univ x)
            (condExp (fun S ↦ rename Sum.inr (smoothCoeff a (1 - 2 * a) r S)) univ y) -
        ∑ x : ι → Bool, ∑ y : ι → Bool, C (Cube.corrWeight q x y) *
          (condExp (fun S ↦ rename Sum.inl (smoothCoeff a (1 - 2 * a) r S)) univ x *
            condExp (fun S ↦ rename Sum.inr (smoothCoeff a (1 - 2 * a) r S)) univ y)) := by
  set L := 1 - 2 * a with hLdef
  have hL : 0 < L := by linarith [ha.2]
  have hc : ∀ k ≤ N, ∀ l ≤ N,
      0 ≤ (kernelGrid t a N - fun k l ↦ grid a L N k * grid a L N l) k l ∧
        (kernelGrid t a N - fun k l ↦ grid a L N k * grid a L N l) k l ≤ 1 / 4 := by
    intro k _ l _
    simp only [Pi.sub_apply, kernelGrid]
    exact ⟨sub_nonneg.2 (kernel_ge_product ht.1 _ _),
      by linarith [kernel_le_mul_add ht (grid a L N k) (grid a L N l)]⟩
  have hxy : ∀ x y : ι → Bool, Derives (boxSystem ((ι → Bool) ⊕ (ι → Bool))) (2 * N) 4
      ((3 / L) ^ (2 * N))
      (tensor N N (kernelGrid t a N) a L
          (condExp (fun S ↦ rename Sum.inl (smoothCoeff a L r S)) univ x)
          (condExp (fun S ↦ rename Sum.inr (smoothCoeff a L r S)) univ y) -
        condExp (fun S ↦ rename Sum.inl (smoothCoeff a L r S)) univ x *
          condExp (fun S ↦ rename Sum.inr (smoothCoeff a L r S)) univ y) := by
    intro x y
    obtain ⟨hx1, hx2⟩ := derives_condExp_rename Sum.inl ha.1.le hL (by linarith) hr0 hr1 univ x
    obtain ⟨hy1, hy2⟩ := derives_condExp_rename Sum.inr ha.1.le hL (by linarith) hr0 hr1 univ y
    have h := Derives.tensor_of_nonneg hL hx1 hx2 hy1 hy2 hc
    rw [← tensor_sub, tensor_grid_mul_grid hN hL.ne'] at h
    refine h.mono (by omega) ?_
    have h3 : ((1 + 2 : ℝ) / L) ^ N * ((1 + 2) / L) ^ N = (3 / L) ^ (2 * N) := by
      rw [← pow_add, ← two_mul]
      norm_num
    rw [mul_assoc, h3]
    linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 3 / L) (2 * N)]
  have h := Derives.sum univ fun x _ ↦ Derives.sum univ fun y _ ↦
    (hxy x y).C_mul (Cube.corrWeight_nonneg (abs_le.2 ⟨by linarith, hq1⟩) x y)
  simp_rw [← sum_mul, Cube.sum_sum_corrWeight, one_mul] at h
  refine h.congr ?_
  simp_rw [mul_sub, sum_sub_distrib]

/-- The fourth moments of the martingale differences of a renamed smoothed truth table. -/
private theorem derives_fourth_rename {σ : Type*} (e : (ι → Bool) → σ) {d : ℕ} (hd : 1 ≤ d)
    {a L r : ℝ} (hL : 0 < L) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    Derives (boxSystem σ) 4 2 (fourthMomentSize (Fintype.card ι) d L r)
      (C (16 / 3 * L ^ 4 * r ^ 4 * max 1 (3 * r ^ 2) ^ (2 * (d - 1))) *
          ∑ i, rename e (Cube.lowInf d i) ^ 2 + C (L ^ 4 * r ^ (2 * (d + 2)) / 6) -
        C ((2 ^ Fintype.card ι : ℝ)⁻¹) * ∑ i, ∑ x : ι → Bool,
          martDiff (fun S ↦ rename e (smoothCoeff a L r S)) i x ^ 4) := by
  refine (derives_rename_boxSystem
    (Derives.sum_martDiff_pow_four_le (ι := ι) hd (a := a) hL hr0 hr1) e).congr ?_
  simp only [map_sub, map_add, map_mul, map_sum, map_pow, rename_C, martDiff_rename]

/-- `E[F(x) G(y)]` at correlation `q` for the smoothed truth tables, with `q r² = ρ`. -/
private theorem sum_corrWeight_condExp {a L q r ρ : ℝ} (hqr : q * r ^ 2 = ρ) :
    ∑ x : ι → Bool, ∑ y : ι → Bool, C (Cube.corrWeight q x y) *
        (condExp (fun S ↦ rename Sum.inl (smoothCoeff a L r S)) univ x *
          condExp (fun S ↦ rename Sum.inr (smoothCoeff a L r S)) univ y) =
      C (a ^ 2) + C (a * L) * (rename Sum.inl (Cube.coeff ∅) + rename Sum.inr (Cube.coeff ∅)) +
        C (L ^ 2) * ∑ x : ι → Bool, ∑ y : ι → Bool,
          C (Cube.corrWeight ρ x y) * (X (Sum.inl x) * X (Sum.inr y)) := by
  have hF : ∀ (e : (ι → Bool) → (ι → Bool) ⊕ (ι → Bool)) x,
      condExp (fun S ↦ rename e (smoothCoeff a L r S)) univ x =
        ∑ S, C (Cube.chi S x) * rename e (smoothCoeff a L r S) := by
    intro e x
    rw [condExp, powerset_univ]
  simp_rw [hF]
  have h := Cube.sum_corrWeight_mul_fourier (R := MvPolynomial ((ι → Bool) ⊕ (ι → Bool)) ℝ) q
    (fun S ↦ rename Sum.inl (smoothCoeff a L r S)) (fun S ↦ rename Sum.inr (smoothCoeff a L r S))
  simp only [algebraMap_eq] at h
  rw [h, sum_corrWeight_mul_X_eq, ← add_sum_erase _ _ (mem_univ ∅), card_empty, pow_zero, C_1,
    one_mul, rename_smoothCoeff_empty, rename_smoothCoeff_empty]
  have hT : ∀ T ∈ univ.erase (∅ : Finset ι),
      C (q ^ T.card) * (rename Sum.inl (smoothCoeff a L r T) * rename Sum.inr (smoothCoeff a L r T))
        = C (L ^ 2) * (C (ρ ^ T.card) *
          (rename Sum.inl (Cube.coeff T) * rename Sum.inr (Cube.coeff T))) := by
    intro T hT
    rw [rename_smoothCoeff_of_ne _ (ne_of_mem_erase hT),
      rename_smoothCoeff_of_ne _ (ne_of_mem_erase hT), ← hqr]
    apply MvPolynomial.funext
    intro v
    simp only [map_mul, map_pow, eval_C]
    ring
  rw [sum_congr rfl hT, ← mul_sum]
  apply MvPolynomial.funext
  intro v
  simp only [map_add, map_mul, map_pow, eval_C]
  ring

end Steps

/-! ### Real bounds of the main regime -/

section Real

open Real

variable {ρ κ μ ν : ℝ}

private theorem mem_box_of_mem {a μ : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) :
    a + (1 - 2 * a) * μ ∈ Set.Icc a (a + (1 - 2 * a)) :=
  ⟨by nlinarith [ha.2, hμ.1], by nlinarith [ha.2, hμ.2]⟩

/-- The real inequality of the main regime: the value of the Bernstein polynomial at the shifted
means, the fourth-moment tail, and the cost of the box are at most `J_ρ(μ, ν) + κ`. -/
private theorem main_real_le (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hκ0 : 0 < κ) (hκρ : κ < ρ / 4)
    (hκθ : κ < arccos ρ / (2 * π)) (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (hν : ν ∈ Set.Ioo (0 : ℝ) 1) :
    tensor (degN ρ κ) (degN ρ κ) (kernelGrid (corrR ρ κ) (boxA κ) (degN ρ κ)) (boxA κ)
        (1 - 2 * boxA κ) (boxA κ + (1 - 2 * boxA κ) * μ) (boxA κ + (1 - 2 * boxA κ) * ν) +
      2 * (constC ρ κ * ((1 - 2 * boxA κ) ^ 4 * noiseR ρ κ ^ (2 * (cutoff ρ κ + 2)) / 6)) -
      boxA κ ^ 2 - boxA κ * (1 - 2 * boxA κ) * (μ + ν) +
      (1 - (1 - 2 * boxA κ) ^ 2) * min μ ν ≤ kernel ρ μ ν + κ := by
  obtain ⟨ha, haκ, hρq, hqR, hR1, -, -, -, harc⟩ := params hρ hκ0 hκρ hκθ
  have ha2 : boxA κ ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨ha.1, by linarith [ha.2]⟩
  have hR : corrR ρ κ ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hρ.1], hR1⟩
  have hα := mem_box_of_mem ha2 hμ
  have hβ := mem_box_of_mem ha2 hν
  have h1 : tensor (degN ρ κ) (degN ρ κ) (kernelGrid (corrR ρ κ) (boxA κ) (degN ρ κ)) (boxA κ)
      (1 - 2 * boxA κ) (boxA κ + (1 - 2 * boxA κ) * μ) (boxA κ + (1 - 2 * boxA κ) * ν) ≤
        kernel (corrR ρ κ) (boxA κ + (1 - 2 * boxA κ) * μ) (boxA κ + (1 - 2 * boxA κ) * ν) :=
    tensor_le_kernel hR ha2 (le_trans (by norm_num) (le_max_left 4 _))
      ⟨hα.1, by linarith [hα.2]⟩ ⟨hβ.1, by linarith [hβ.2]⟩
  have h2 := kernel_mean_shift hR ha.1.le ha2.2 hμ hν
  have h3 := kernel_sub_kernel_le hρ.1.le (by linarith) hR1 μ ν
  rw [harc] at h3
  have h4 := tail_le hρ hκ0 hκρ hκθ
  have hm := mul_le_mul_of_nonneg_left (add_le_add (min_le_left μ ν) (min_le_right μ ν))
    (mul_nonneg ha.1.le (by linarith [ha.2] : (0 : ℝ) ≤ 1 - 2 * boxA κ))
  nlinarith

/-- The constant left over in the main regime is at most `3`. -/
private theorem main_delta_le (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hκ0 : 0 < κ) (hκρ : κ < ρ / 4)
    (hκθ : κ < arccos ρ / (2 * π)) (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (hν : ν ∈ Set.Ioo (0 : ℝ) 1) :
    kernel ρ μ ν + κ - (tensor (degN ρ κ) (degN ρ κ) (kernelGrid (corrR ρ κ) (boxA κ) (degN ρ κ))
        (boxA κ) (1 - 2 * boxA κ) (boxA κ + (1 - 2 * boxA κ) * μ)
        (boxA κ + (1 - 2 * boxA κ) * ν) +
      2 * (constC ρ κ * ((1 - 2 * boxA κ) ^ 4 * noiseR ρ κ ^ (2 * (cutoff ρ κ + 2)) / 6)) -
      boxA κ ^ 2 - boxA κ * (1 - 2 * boxA κ) * (μ + ν) +
      (1 - (1 - 2 * boxA κ) ^ 2) * min μ ν) ≤ 3 := by
  obtain ⟨ha, -, hρq, hqR, hR1, hr0, -, -, -⟩ := params hρ hκ0 hκρ hκθ
  have ha2 : boxA κ ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨ha.1, by linarith [ha.2]⟩
  have hR : corrR ρ κ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hρ.1, hqR], hR1⟩
  have hL : 0 < 1 - 2 * boxA κ := by linarith [ha.2]
  have hN : 1 ≤ degN ρ κ := le_trans (by norm_num) (le_max_left 4 _)
  have hP := tensor_nonneg (N := degN ρ κ) (M := degN ρ κ) hL (fun k hk l hl ↦
    (kernelGrid_mem (N := degN ρ κ) hR ha2 hN hk hl).1)
    (mem_box_of_mem ha2 hμ) (mem_box_of_mem ha2 hν)
  have hJ := kernel_le_mul_add (t := ρ) ⟨hρ.1.le, hρ.2⟩ μ ν
  have hC := (constC_pos hρ hκ0 hκρ hκθ).le
  have h1 : 0 ≤ constC ρ κ * ((1 - 2 * boxA κ) ^ 4 * noiseR ρ κ ^ (2 * (cutoff ρ κ + 2)) / 6) :=
    mul_nonneg hC (div_nonneg (mul_nonneg (by positivity) (pow_nonneg hr0.le _)) (by norm_num))
  have h2 : 0 ≤ (1 - (1 - 2 * boxA κ) ^ 2) * min μ ν :=
    mul_nonneg (by nlinarith [ha.1, ha.2]) (le_min hμ.1.le hν.1.le)
  have h3 : boxA κ * (1 - 2 * boxA κ) * (μ + ν) ≤ 1 / 2 := by
    have := mul_le_mul (mul_le_mul ha.2.le (by linarith [ha.1] : 1 - 2 * boxA κ ≤ 1) hL.le
      (by norm_num)) (by linarith [hμ.2, hν.2] : μ + ν ≤ 2) (by linarith [hμ.1, hν.1])
      (by norm_num)
    linarith
  nlinarith [mul_le_mul hμ.2.le hν.2.le hν.1.le zero_le_one, ha.1, ha.2]

/-- `C ≤ (3/2) c/ρ²`, from the closed form of the influence coefficient. -/
private theorem constC_le_influenceCoeff (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hκ0 : 0 < κ)
    (hκρ : κ < ρ / 4) (hκθ : κ < arccos ρ / (2 * π)) :
    constC ρ κ ≤ 3 / 2 * influenceCoeff ρ κ / ρ ^ 2 := by
  obtain ⟨ha, -, hρq, hqR, hR1, hr0, -, hqr, -⟩ := params hρ hκ0 hκρ hκθ
  have hc := coeffC_le hρ hκ0 hκρ hκθ
  have hC := (constC_pos hρ hκ0 hκρ hκθ).le
  have hL : (1 / 16 : ℝ) ≤ (1 - 2 * boxA κ) ^ 4 := by
    have : (1 / 2 : ℝ) ≤ 1 - 2 * boxA κ := by linarith [ha.2]
    calc (1 / 16 : ℝ) = (1 / 2) ^ 4 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) this 4
  have hr : ρ ^ 2 ≤ noiseR ρ κ ^ 4 := by
    have h1 : ρ ≤ noiseR ρ κ ^ 2 := by nlinarith [sq_nonneg (noiseR ρ κ)]
    calc ρ ^ 2 ≤ (noiseR ρ κ ^ 2) ^ 2 := pow_le_pow_left₀ hρ.1.le h1 2
      _ = _ := by ring
  have hH : (1 : ℝ) ≤ max 1 (3 * noiseR ρ κ ^ 2) ^ (2 * (cutoff ρ κ - 1)) :=
    one_le_pow₀ (le_max_left _ _)
  have h : 2 / 3 * constC ρ κ * ρ ^ 2 ≤ coeffC ρ κ := by
    unfold coeffC
    have := mul_le_mul (mul_le_mul hL hr (by positivity) (by positivity)) hH (by positivity)
      (by positivity)
    nlinarith
  rw [le_div_iff₀ (pow_pos hρ.1 2)]
  linarith

/-- `9^d ≤ c` for the cutoff `d` of the main regime. -/
private theorem nine_pow_cutoff_le (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hκ0 : 0 < κ) (hκρ : κ < ρ / 4)
    (hκθ : κ < arccos ρ / (2 * π)) : (9 : ℝ) ^ cutoff ρ κ ≤ influenceCoeff ρ κ := by
  have h1 : (9 : ℝ) ^ cutoff ρ κ ≤ 9 ^ lowDegree ρ κ :=
    pow_le_pow_right₀ (by norm_num) (cutoff_le hρ hκ0 hκρ hκθ)
  have hs0 : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 (by nlinarith [hρ.1, hρ.2])
  have hs1 : √(1 - ρ ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith)
  have hy0 : 0 < (κ * √(1 - ρ ^ 2)) ^ 3 := by positivity
  have hy1 : (κ * √(1 - ρ ^ 2)) ^ 3 ≤ 1 :=
    pow_le_one₀ (by positivity) (by nlinarith [hρ.2])
  refine h1.trans ?_
  rw [influenceCoeff, le_div_iff₀ hy0]
  have : (0 : ℝ) ≤ 9 ^ lowDegree ρ κ := by positivity
  nlinarith

end Real

/-! ### Sizes -/

section Size

/-- The size of the one-bit proof, for `L ≥ 1/2`. -/
private theorem oneBitSize_le {N : ℕ} {L Cst : ℝ} (hL : 1 / 2 ≤ L) (hCst : 0 ≤ Cst) :
    oneBitSize N L Cst ≤ (64 * N ^ 2 + 4 * Cst) * 32 ^ (2 * N) := by
  have hL0 : 0 < L := by linarith
  have hi0 : 0 ≤ L⁻¹ := inv_nonneg.2 hL0.le
  have hi : L⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hL0 (by norm_num)]
    linarith
  have hi2 : (L ^ 2)⁻¹ ≤ 4 := by
    rw [← inv_pow]
    nlinarith
  unfold oneBitSize
  simp only [div_eq_mul_inv]
  refine mul_le_mul ?_ (pow_le_pow_left₀ (by linarith) (by linarith) _)
    (pow_nonneg (by linarith) _) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hi2 (sq_nonneg (N : ℝ))]

/-- The size of the fourth-moment bound, for `0 ≤ L ≤ 1` and `0 ≤ r ≤ 1`. -/
private theorem fourthMomentSize_le {n d : ℕ} {L r : ℝ} (hL0 : 0 ≤ L) (hL1 : L ≤ 1) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) : fourthMomentSize n d L r ≤ 1024 * (n + 1) * 16 ^ n * 9 ^ d := by
  unfold fourthMomentSize
  have h1 : (1 + L) ^ 4 ≤ 16 := by
    calc (1 + L) ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
      _ = 16 := by norm_num
  have h2 : max 1 (3 * r ^ 2) ^ (2 * d) ≤ 9 ^ d := by
    rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    have : max 1 (3 * r ^ 2) ≤ 3 := max_le (by norm_num) (by nlinarith)
    nlinarith [le_max_left 1 (3 * r ^ 2)]
  have h3 : (0 : ℝ) ≤ 64 * (n + 1) * 16 ^ n := by positivity
  calc 64 * (n + 1) * 16 ^ n * (1 + L) ^ 4 * max 1 (3 * r ^ 2) ^ (2 * d)
      ≤ 64 * (n + 1) * 16 ^ n * 16 * 9 ^ d := by gcongr
    _ = _ := by ring

private theorem cast_sq_le_four_pow (N : ℕ) : (N : ℝ) ^ 2 ≤ 4 ^ N := by
  have h : (N : ℝ) ≤ 2 ^ N := by exact_mod_cast Nat.lt_two_pow_self.le
  calc (N : ℝ) ^ 2 ≤ (2 ^ N) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
    _ = 4 ^ N := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

private theorem oneBit_term_le {n N D : ℕ} {L Cst c ρ : ℝ} (hL : 1 / 2 ≤ L) (hCst0 : 0 ≤ Cst)
    (hCst : Cst ≤ 3 / 2 * c / ρ ^ 2) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hc : 0 ≤ c) (hND : 2 * N ≤ D) :
    n * oneBitSize N L Cst ≤ 64 * n * 64 ^ D * (1 + c) / ρ ^ 2 := by
  have h32 : (32 : ℝ) ^ (2 * N) * 4 ^ N = 64 ^ (2 * N) := by
    rw [pow_mul, pow_mul, ← mul_pow]
    norm_num
  have h64 : (64 : ℝ) ^ (2 * N) ≤ 64 ^ D := pow_le_pow_right₀ (by norm_num) hND
  have h32' : (32 : ℝ) ^ (2 * N) ≤ 64 ^ (2 * N) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hN := mul_le_mul_of_nonneg_left (cast_sq_le_four_pow N)
    (by positivity : (0 : ℝ) ≤ 32 ^ (2 * N))
  have hy : 1 ≤ (ρ ^ 2)⁻¹ := one_le_inv₀ (by positivity) |>.2 (pow_le_one₀ hρ0.le hρ1)
  have hP : (0 : ℝ) ≤ 64 ^ D := by positivity
  have h2 : oneBitSize N L Cst ≤ 64 * 64 ^ D * (1 + c) / ρ ^ 2 := by
    refine (oneBitSize_le hL hCst0).trans ?_
    rw [div_eq_mul_inv] at hCst ⊢
    have h4 : 4 * Cst * 32 ^ (2 * N) ≤ 4 * (3 / 2 * c * (ρ ^ 2)⁻¹) * 64 ^ D := by
      gcongr
      exact h32'.trans h64
    nlinarith [mul_le_mul_of_nonneg_left hy hP, mul_nonneg hc hP, mul_nonneg (mul_nonneg hc hP)
      (by linarith : (0 : ℝ) ≤ (ρ ^ 2)⁻¹)]
  calc (n : ℝ) * oneBitSize N L Cst ≤ n * (64 * 64 ^ D * (1 + c) / ρ ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n)
    _ = _ := by ring

private theorem fourth_term_le {n d : ℕ} {L r Cst c ρ : ℝ} (hL0 : 0 ≤ L) (hL1 : L ≤ 1) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (hCst : Cst ≤ 3 / 2 * c / ρ ^ 2) (h9 : (9 : ℝ) ^ d ≤ c) :
    2 * (Cst * fourthMomentSize n d L r) ≤ 3072 * (n + 1) * 16 ^ n * c ^ 2 / ρ ^ 2 := by
  have h1 := (fourthMomentSize_le (n := n) (d := d) hL0 hL1 hr0 hr1).trans
    (mul_le_mul_of_nonneg_left h9 (by positivity))
  have hF : 0 ≤ fourthMomentSize n d L r := by unfold fourthMomentSize; positivity
  have hc : 0 ≤ c := (by positivity : (0 : ℝ) ≤ 9 ^ d).trans h9
  have h2 := mul_le_mul hCst h1 hF (div_nonneg (mul_nonneg (by norm_num) hc) (by positivity))
  calc 2 * (Cst * fourthMomentSize n d L r)
      ≤ 2 * (3 / 2 * c / ρ ^ 2 * (1024 * (n + 1) * 16 ^ n * c)) := by linarith
    _ = _ := by ring

private theorem grid_term_le {N D : ℕ} {L : ℝ} (hL : 1 / 2 ≤ L) (hN : 1 ≤ N) (hND : 2 * N ≤ D) :
    (8 * N + 1) * (3 / L) ^ (2 * N) ≤ 9 * 64 ^ D := by
  have hL0 : 0 < L := by linarith
  have h1 : (3 / L) ^ (2 * N) ≤ 36 ^ N := by
    rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ N
    have : 3 / L ≤ 6 := by rw [div_le_iff₀ hL0]; linarith
    nlinarith [div_pos (by norm_num : (0 : ℝ) < 3) hL0]
  have h2 : (8 * N + 1 : ℝ) ≤ 9 * 2 ^ N := by
    have : (N : ℝ) ≤ 2 ^ N := by exact_mod_cast Nat.lt_two_pow_self.le
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h3 : (2 : ℝ) ^ N * 36 ^ N ≤ 64 ^ D := by
    rw [← mul_pow]
    calc ((2 : ℝ) * 36) ^ N ≤ 4096 ^ N := pow_le_pow_left₀ (by norm_num) (by norm_num) N
      _ = 64 ^ (2 * N) := by rw [pow_mul]; norm_num
      _ ≤ 64 ^ D := pow_le_pow_right₀ (by norm_num) hND
  calc (8 * N + 1 : ℝ) * (3 / L) ^ (2 * N) ≤ 9 * 2 ^ N * 36 ^ N := by gcongr
    _ ≤ 9 * 64 ^ D := by rw [mul_assoc]; gcongr

/-- The sizes of the main regime are dominated by the size of the headline. -/
private theorem main_size_le {n N D d : ℕ} {L r Cst c ρ : ℝ} (hL : 1 / 2 ≤ L) (hL1 : L ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hCst0 : 0 ≤ Cst) (hCst : Cst ≤ 3 / 2 * c / ρ ^ 2)
    (h9 : (9 : ℝ) ^ d ≤ c) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hN : 1 ≤ N) (hND : 2 * N ≤ D) :
    n * oneBitSize N L Cst + 2 * (Cst * fourthMomentSize n d L r) +
        (8 * N + 1) * (3 / L) ^ (2 * N) + 11 + 2 * (c * n * 4 ^ n) ≤
      2 ^ 12 * (n + 1) * 16 ^ n * 64 ^ D * ((1 + c) / ρ) ^ 2 := by
  have hc : 0 ≤ c := (by positivity : (0 : ℝ) ≤ 9 ^ d).trans h9
  have h1 := oneBit_term_le (n := n) hL hCst0 hCst hρ0 hρ1 hc hND
  have h2 := fourth_term_le (n := n) (by linarith) hL1 hr0 hr1 hCst h9
  have h3 := grid_term_le hL hN hND
  set y := (ρ ^ 2)⁻¹ with hy
  have hy1 : 1 ≤ y := one_le_inv₀ (by positivity) |>.2 (pow_le_one₀ hρ0.le hρ1)
  set K := (n + 1) * 16 ^ n * 64 ^ D * y with hK
  have hP : (1 : ℝ) ≤ 64 ^ D := one_le_pow₀ (by norm_num)
  have hQ : (1 : ℝ) ≤ 16 ^ n := one_le_pow₀ (by norm_num)
  have h4 : (4 : ℝ) ^ n ≤ 16 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hK1 : (n : ℝ) * 64 ^ D * y ≤ K := by
    rw [hK]
    have := mul_le_mul_of_nonneg_left hQ (by positivity : (0 : ℝ) ≤ (n + 1) * (64 ^ D * y))
    nlinarith
  have hK2 : (n + 1 : ℝ) * 16 ^ n * y ≤ K := by
    rw [hK]
    have := mul_le_mul_of_nonneg_left hP (by positivity : (0 : ℝ) ≤ (n + 1) * 16 ^ n * y)
    nlinarith
  have hK3 : (64 : ℝ) ^ D ≤ K := by
    rw [hK]
    have h1y : (1 : ℝ) ≤ (n + 1) * 16 ^ n * y :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hQ) hy1
    have := mul_le_mul_of_nonneg_left h1y (by positivity : (0 : ℝ) ≤ 64 ^ D)
    linarith
  have hK4 : (n : ℝ) * 4 ^ n ≤ K := by
    have h1y : (1 : ℝ) ≤ 64 ^ D * y := one_le_mul_of_one_le_of_one_le hP hy1
    have := mul_le_mul h4 h1y (by norm_num) (by positivity)
    have h5 := mul_le_mul_of_nonneg_left this hn
    have h6 := mul_le_mul_of_nonneg_right (by linarith : (n : ℝ) ≤ n + 1)
      (by positivity : (0 : ℝ) ≤ 16 ^ n * (64 ^ D * y))
    rw [hK]
    nlinarith
  have hR : 2 ^ 12 * (n + 1) * 16 ^ n * 64 ^ D * ((1 + c) / ρ) ^ 2 = 4096 * K * (1 + c) ^ 2 := by
    rw [hK, hy, div_pow]
    ring
  rw [hR]
  have e1 : 64 * n * 64 ^ D * (1 + c) / ρ ^ 2 = 64 * (n * 64 ^ D * y) * (1 + c) := by
    rw [hy]; ring
  have e2 : 3072 * (n + 1) * 16 ^ n * c ^ 2 / ρ ^ 2 = 3072 * ((n + 1) * 16 ^ n * y) * c ^ 2 := by
    rw [hy]; ring
  rw [e1] at h1
  rw [e2] at h2
  have hK0 : 0 ≤ K := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hK1 (by linarith : (0 : ℝ) ≤ 1 + c),
    mul_le_mul_of_nonneg_right hK2 (sq_nonneg c), mul_le_mul_of_nonneg_left hK4 hc,
    mul_nonneg hK0 hc, mul_nonneg hK0 (sq_nonneg c)]

end Size

/-! ### The main regime -/

section Main

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : System ((ι → Bool) ⊕ (ι → Bool))}
  {ρ κ μ ν : ℝ}

/-- A multiple `b (f - m)` of a mean equality, `|b| ≤ 1/2`, in any degree `k ≥ 1`. -/
private theorem derives_C_mul_mean {σ : Type*} {A : System σ} {f : MvPolynomial σ ℝ} {m b : ℝ}
    (hf : f - C m ∈ A.eq) (hfd : f.totalDegree ≤ 1) (hfn : coeffNorm1 f ≤ 1) (hm : |m| ≤ 1)
    (hb : |b| ≤ 1 / 2) {k : ℕ} (hk : 1 ≤ k) (q : ℕ) : Derives A k q 1 (C b * (f - C m)) := by
  have hd := (totalDegree_sub_le_of_le hfd (totalDegree_C m).le).trans (by simp : max 1 0 ≤ 1)
  refine ((DerivesEq.ideal hf (C b) (k := k) (by rw [totalDegree_C]; omega)).derives
    (q := q)).mono_size ?_
  rw [coeffNorm1_C]
  have h1 := coeffNorm1_sub_le_of_le hfn (coeffNorm1_C m).le
  have h2 := coeffNorm1_nonneg (f - C m)
  nlinarith [abs_nonneg b]

/-- The polynomial identity that assembles the main regime. -/
private theorem main_identity {σ : Type*} {PF MF MG TP FG IF IG S f0 g0 : MvPolynomial σ ℝ}
    {Cst A₁ t₁ M L a m μ ν P δ J c : ℝ}
    (hFG : FG = C (a ^ 2) + C (a * L) * (f0 + g0) + C (L ^ 2) * S) (hc : Cst * A₁ = c / 2)
    (hδ : δ = J - (P + 2 * (Cst * t₁) - a ^ 2 - a * L * (μ + ν) + (1 - L ^ 2) * m)) :
    PF + C (Cst / M) * (MF + MG) - TP + (TP - FG) + C Cst * (C A₁ * IF + C t₁ - C M⁻¹ * MF) +
        C Cst * (C A₁ * IG + C t₁ - C M⁻¹ * MG) + C (1 - L ^ 2) * (C m - S) + -(PF - C P) +
        C (a * L) * (f0 - C μ) + C (a * L) * (g0 - C ν) + C δ * 1 =
      C J + C (c / 2) * (IF + IG) - S := by
  apply MvPolynomial.funext
  intro v
  have e := congrArg (eval v) hFG
  simp only [map_add, map_sub, map_mul, map_neg, map_one, map_pow, eval_C] at e ⊢
  linear_combination (-1 : ℝ) * e + (eval v IF + eval v IG) * hc + hδ

/-- The size of the proof in the main regime. -/
private noncomputable def mainSize (n : ℕ) (ρ κ : ℝ) : ℝ :=
  n * oneBitSize (degN ρ κ) (1 - 2 * boxA κ) (constC ρ κ) +
    2 * (constC ρ κ * fourthMomentSize n (cutoff ρ κ) (1 - 2 * boxA κ) (noiseR ρ κ)) +
    (8 * degN ρ κ + 1) * (3 / (1 - 2 * boxA κ)) ^ (2 * degN ρ κ) + 11

/-- **The main regime** `0 < κ < min(ρ/4, arccos ρ/(2π))`, with the cutoff `cutoff ρ κ` and the
coefficient `coeffC ρ κ` of the proof. -/
private theorem derives_main (hA : boxSystem _ ⊆ A)
    (hμA : rename Sum.inl (Cube.coeff (∅ : Finset ι)) - C μ ∈ A.eq)
    (hνA : rename Sum.inr (Cube.coeff (∅ : Finset ι)) - C ν ∈ A.eq) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hκ0 : 0 < κ) (hκρ : κ < ρ / 4) (hκθ : κ < Real.arccos ρ / (2 * Real.pi))
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (hν : ν ∈ Set.Ioo (0 : ℝ) 1) :
    Derives A (2 * degN ρ κ + 2) 8 (mainSize (Fintype.card ι) ρ κ)
      (C (kernel ρ μ ν + κ) + C (coeffC ρ κ / 2) *
          (∑ i, rename Sum.inl (Cube.lowInf (cutoff ρ κ) i) ^ 2 +
            ∑ i, rename Sum.inr (Cube.lowInf (cutoff ρ κ) i) ^ 2) -
        ∑ x : ι → Bool, ∑ y : ι → Bool,
          C (Cube.corrWeight ρ x y) * (X (Sum.inl x) * X (Sum.inr y))) := by
  obtain ⟨ha, -, hρq, hqR, hR1, hr0, hr1, hqr, -⟩ := params hρ hκ0 hκρ hκθ
  have ha2 : boxA κ ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨ha.1, by linarith [ha.2]⟩
  have hR : corrR ρ κ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hρ.1], hR1⟩
  have hN : 4 ≤ degN ρ κ := le_max_left _ _
  have hd : 1 ≤ cutoff ρ κ := le_max_left _ _
  have hq0 : 0 ≤ corrQ ρ κ := by linarith [hρ.1]
  have hC := constC_pos hρ hκ0 hκρ hκθ
  have hL : 0 < 1 - 2 * boxA κ := by linarith [ha.2]
  have hμ1 : |μ| ≤ 1 := abs_le.2 ⟨by linarith [hμ.1], hμ.2.le⟩
  have hν1 : |ν| ≤ 1 := abs_le.2 ⟨by linarith [hν.1], hν.2.le⟩
  set δ := kernel ρ μ ν + κ - (tensor (degN ρ κ) (degN ρ κ)
      (kernelGrid (corrR ρ κ) (boxA κ) (degN ρ κ)) (boxA κ) (1 - 2 * boxA κ)
      (boxA κ + (1 - 2 * boxA κ) * μ) (boxA κ + (1 - 2 * boxA κ) * ν) +
    2 * (constC ρ κ * ((1 - 2 * boxA κ) ^ 4 * noiseR ρ κ ^ (2 * (cutoff ρ κ + 2)) / 6)) -
    boxA κ ^ 2 - boxA κ * (1 - 2 * boxA κ) * (μ + ν) +
    (1 - (1 - 2 * boxA κ) ^ 2) * min μ ν) with hδ
  have hδ0 : 0 ≤ δ := sub_nonneg.2 (main_real_le hρ hκ0 hκρ hκθ hμ hν)
  have hδ3 : δ ≤ 3 := main_delta_le hρ hκ0 hκρ hκθ hμ hν
  have hT := (derives_tensorize_kernel (ι := ι) hR ha2 hN hq0 (by linarith)
    (hess_condition hρ hκ0 hκρ hκθ) hr0.le hr1.le (Cst := constC ρ κ) rfl).of_subset hA
  simp only [sum_add_distrib] at hT
  have hPr := ((((derives_tensor_sub_mul (ι := ι) (t := corrR ρ κ) ⟨hR.1.le, hR.2⟩ ha2
    (N := degN ρ κ) (by omega) hq0 (by linarith) hr0.le hr1.le).of_subset hA).mono_degree
      (k' := 2 * degN ρ κ + 2) (by omega)).mono_width (by norm_num : 4 ≤ 8))
  have h4 : ∀ e : (ι → Bool) → (ι → Bool) ⊕ (ι → Bool), Derives A
      (2 * degN ρ κ + 2) 8 _ _ := fun e ↦ (((((derives_fourth_rename e hd
        (a := boxA κ) hL hr0 hr1.le).of_subset hA).C_mul hC.le).mono_degree
          (by omega)).mono_width (by norm_num : 2 ≤ 8))
  have hMin := ((((derives_min_sub hA hμA hνA hρ.1.le hρ.2.le hμ1 hν1).C_mul
    (c := 1 - (1 - 2 * boxA κ) ^ 2) (by nlinarith [ha.1, ha.2])).mono_degree
      (k' := 2 * degN ρ κ + 2) (by omega)).mono_width (by norm_num : 2 ≤ 8)).mono_size
        (Z' := 4) (by nlinarith [ha.1, ha.2])
  have hMeans := ((derivesEq_tensor_means hμA hνA (B := 2)
    (c := kernelGrid (corrR ρ κ) (boxA κ) (degN ρ κ)) ha.1.le hL (by linarith)
    (fun k hk l hl ↦ kernelGrid_mem hR ha2 (by omega) hk hl)
    (Set.Ioo_subset_Icc_self hμ) (Set.Ioo_subset_Icc_self hν)).neg.derives (q := 8)).mono_degree
      (Nat.le_succ _)
  have hab : |boxA κ * (1 - 2 * boxA κ)| ≤ 1 / 2 := by
    rw [abs_of_pos (mul_pos ha.1 hL)]
    nlinarith [ha.1, ha.2]
  have hEf := derives_C_mul_mean hμA
    (Cube.totalDegree_rename_coeff_le _ ∅) (Cube.coeffNorm1_rename_coeff_le _ ∅) hμ1 hab
    (k := 2 * degN ρ κ + 2) (by omega) 8
  have hEg := derives_C_mul_mean hνA
    (Cube.totalDegree_rename_coeff_le _ ∅) (Cube.coeffNorm1_rename_coeff_le _ ∅) hν1 hab
    (k := 2 * degN ρ κ + 2) (by omega) 8
  have hK := (((Derives.one A).C_mul hδ0).mono_degree
    (Nat.zero_le (2 * degN ρ κ + 2))).mono_width (Nat.zero_le 8)
  have h := (((((((hT.add hPr).add (h4 Sum.inl)).add (h4 Sum.inr)).add hMin).add hMeans).add
    hEf).add hEg).add hK
  refine (h.mono_size ?_).congr (main_identity (sum_corrWeight_condExp hqr) ?_ hδ)
  · unfold mainSize
    nlinarith
  · unfold coeffC
    ring

/-- Majority is Stablest in the main regime `κ < min(ρ/4, arccos ρ/(2π))`, in the degree, width,
and size of the headline. -/
theorem derives_regime_main (hA : boxSystem _ ⊆ A)
    (hμA : rename Sum.inl (Cube.coeff (∅ : Finset ι)) - C μ ∈ A.eq)
    (hνA : rename Sum.inr (Cube.coeff (∅ : Finset ι)) - C ν ∈ A.eq) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hκ : κ ∈ Set.Ioc (0 : ℝ) 1) (hκρ : κ < ρ / 4) (hκθ : κ < Real.arccos ρ / (2 * Real.pi))
    (hμ : μ ∈ Set.Ioo (0 : ℝ) 1) (hν : ν ∈ Set.Ioo (0 : ℝ) 1) :
    Derives A (degree ρ κ) 8 (size (Fintype.card ι) ρ κ)
      (C (kernel ρ μ ν + κ) + C (influenceCoeff ρ κ / 2) *
          (∑ i, rename Sum.inl (Cube.lowInf (lowDegree ρ κ) i) ^ 2 +
            ∑ i, rename Sum.inr (Cube.lowInf (lowDegree ρ κ) i) ^ 2) -
        ∑ x : ι → Bool, ∑ y : ι → Bool,
          C (Cube.corrWeight ρ x y) * (X (Sum.inl x) * X (Sum.inr y))) := by
  obtain ⟨ha, -, -, -, -, hr0, hr1, -, -⟩ := params hρ hκ.1 hκρ hκθ
  have hD := two_mul_degN_add_two_le hρ hκ.1 hκρ hκθ
  have hD4 := four_le_degree hρ hκ
  have hC := constC_pos hρ hκ.1 hκρ hκθ
  have hcc : 0 ≤ coeffC ρ κ := by
    unfold coeffC
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC.le) (by positivity))
      (by positivity)) (by positivity)
  have hm := derives_main hA hμA hνA hρ hκ.1 hκρ hκθ hμ hν
  have hmono := derives_lowInf_sq_mono A hcc (coeffC_le hρ hκ.1 hκρ hκθ)
    (cutoff_le hρ hκ.1 hκρ hκθ)
  have h := (hm.mono_degree hD).add ((hmono.mono_degree hD4).mono_width (Nat.zero_le 8))
  refine (h.mono_size ?_).congr (by ring)
  unfold mainSize
  exact main_size_le (by linarith [ha.2]) (by linarith [ha.1]) hr0.le hr1.le hC.le
    (constC_le_influenceCoeff hρ hκ.1 hκρ hκθ) (nine_pow_cutoff_le hρ hκ.1 hκρ hκθ) hρ.1 hρ.2.le
    (le_trans (by norm_num) (le_max_left 4 _)) (by omega)

end Main

end MIS

end SoS
