/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.Formula.Biorthogonal
public import LeanPool.KPZDirectedLandscape.Identification.RBM.Formula.GKernel
public import LeanPool.KPZDirectedLandscape.Identification.RBM.Formula.ExpWalk
public import LeanPool.KPZDirectedLandscape.TASEP.Config.Coordinates
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.FiniteLastPassage.LastPassage
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

/-!
# Objects of NQR Theorems 2.1 and 5.1 (packet PK4b)

Nica–Quastel–Remenik, arXiv:2002.02922v3, (1.1), §2 and §5.1, and NQR (1.2) for the
low-density limit of TASEP. The designs are those of the PK4 memo
(`identification/ledger/NQR-FORMULA-ROUTE.md`, §3); the kernels are also given on `ℕ × ℝ`
(`…At`), so that NQR §3's rescaling, whose rows depend on `ε`, can be applied to them.

Conventions.
* Rows of the Brownian environment are `W : ℤ → C(ℝ, ℝ)`; NQR's `G[(0, ℓ) → (t, n)]` is DOV's
  `lastPassage` over the rows `ℓ, ℓ + 1, …, n` (in this order).
* Initial data `X0 : ℕ → ℝ` are read from index `1`; particle indices are `≥ 1`.
* `∂^{−m}(x, y) = (x − y)^{m−1}/(m−1)! 1_{x > y}` is `rbmInvDeriv` (PK4).
* The Hermite polynomials of NQR are the probabilists' ones, Mathlib's `Polynomial.hermite`.
* The kernel of NQR (5.1) uses `Ψ^{n_i}_{n_i − k}` for `k = 1, …, n_j`; for `k > n_i` the mode is
  negative and equals `∂^{−(k − n_i)} e^{t∂²/2} δ_{X₀(k)}` (the limit of TASEP's
  `e^{−t∇⁻} Q^{−k} δ`, NQR (5.2)); this is `rbmPsiInt`.
-/

@[expose] public section

open MeasureTheory Polynomial Real
open scoped BigOperators

namespace KPZIdentification.RBM.TasepLimit

open KPZIdentification.RBM.Formula

/-- NQR's `G[(0, ℓ) → (t, n)]`: Brownian last passage over the rows `ℓ, …, n` of `W`. -/
noncomputable def rbmLastPassage (W : ℤ → C(ℝ, ℝ)) {t : ℝ} (ht : 0 ≤ t) (ℓ n : ℕ) : ℝ :=
  PathLaws.DL.lastPassage (k := n - ℓ) (fun j : Fin (n - ℓ + 1) => W ((ℓ : ℤ) + j))
    ⟨(0, t), ht⟩

/-- NQR (1.1): `X_t(n) = min_{1 ≤ ℓ ≤ n} (X₀(ℓ) − G[(0, ℓ) → (t, n)])` (for `n ≥ 1`). -/
noncomputable def rbmPosition (W : ℤ → C(ℝ, ℝ)) (X0 : ℕ → ℝ) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    ℝ :=
  ⨅ i : Fin n, (X0 (i + 1) - rbmLastPassage W ht (i + 1) n)

/-- `L²({n₁, …, n_m} × ℝ)` cut by `bar(χ)_a`: counting ⊗ Lebesgue measure on `{(i, z) | z ≤ a_i}`.
-/
noncomputable def rbmGapMeasure {m : ℕ} (a : Fin m → ℝ) : Measure (Fin m × ℝ) :=
  (Measure.count.prod volume).restrict {z | z.2 ≤ a z.1}

instance rbmGapMeasure_sigmaFinite {m : ℕ} (a : Fin m → ℝ) : SigmaFinite (rbmGapMeasure a) := by
  unfold rbmGapMeasure
  infer_instance

/-- NQR Thm 2.1: `ψ_n(t, x) = t^{−n/2} (2πt)^{−1/2} e^{−x²/2t} H_n(x/√t)`. -/
noncomputable def rbmHermitePsi (t : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (Real.sqrt t)⁻¹ ^ n * rbmHeat t x * aeval (x / Real.sqrt t) (hermite n)

/-- NQR Thm 2.1: `bar(ψ)_n(t, x) = t^{n/2}/n! · H_n(x/√t)`. -/
noncomputable def rbmHermitePsiBar (t : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt t ^ n / (n.factorial : ℝ) * aeval (x / Real.sqrt t) (hermite n)

/-- The Volterra part `−∂^{−(n_j − n_i)}(z_i, z_j) 1_{n_i < n_j}` of both RBM kernels. -/
noncomputable def rbmVolterra (p q : ℕ × ℝ) : ℝ :=
  -(if p.1 < q.1 then rbmInvDeriv (q.1 - p.1) p.2 q.2 else 0)

/-- The hitting expectation `E_{B₀ = η}[e^{η − B_τ} bar(ψ)_{n − τ − 1}(t, B_τ − z) 1_{τ < n}]` of
NQR (2.2), `B` the walk with `Exp[1]` steps to the left and `τ = min{k : B_k ≥ X₀(k+1)}`. -/
noncomputable def rbmHitExpect (X0 : ℕ → ℝ) (t : ℝ) (n : ℕ) (η z : ℝ) : ℝ :=
  ∫ ω, (if rbmHitTime X0 η ω < n then
      Real.exp (η - rbmWalk η ω (rbmHitTime X0 η ω)) *
        rbmHermitePsiBar t (n - rbmHitTime X0 η ω - 1) (rbmWalk η ω (rbmHitTime X0 η ω) - z)
    else 0) ∂rbmExpSteps n

/-- NQR (2.2), `K^RBM_t(n_i, z_i; n_j, z_j)` in hitting form, on `ℕ × ℝ`. -/
noncomputable def rbmHitKernelAt (X0 : ℕ → ℝ) (t : ℝ) (p q : ℕ × ℝ) : ℝ :=
  rbmVolterra p q + ∫ η, rbmHermitePsi t p.1 (η - p.2) * rbmHitExpect X0 t q.1 η q.2

/-- NQR (2.2), `K^RBM_t` in hitting form, on `{n₁, …, n_m} × ℝ`. -/
noncomputable def rbmHitKernel (X0 : ℕ → ℝ) (t : ℝ) {m : ℕ} (n : Fin m → ℕ)
    (u v : Fin m × ℝ) : ℝ :=
  rbmHitKernelAt X0 t (n u.1, u.2) (n v.1, v.2)

/-- NQR Thm 5.1: `Ψ^n_k = ∂^k e^{t∂²/2} δ_{X₀(n−k)}` for all integers `k < n`; for `k < 0` this is
`∂^{−|k|} e^{t∂²/2} δ_{X₀(n+|k|)}`. -/
noncomputable def rbmPsiInt (X0 : ℕ → ℝ) (t : ℝ) (n : ℕ) (k : ℤ) (x : ℝ) : ℝ :=
  if 0 ≤ k then rbmPsi X0 t n k.toNat x
  else ∫ y, rbmInvDeriv (-k).toNat x y * rbmHeat t (y - X0 (n + (-k).toNat))

/-- NQR Thm 5.1, `K^RBM_t` in biorthogonal form, on `ℕ × ℝ`:
`−∂^{−(n_j−n_i)} 1_{n_i<n_j} + ∑_{k=1}^{n_j} Ψ^{n_i}_{n_i−k} ⊗ Φ^{n_j}_{n_j−k}`. -/
noncomputable def rbmBiorthogonalKernelAt (X0 : ℕ → ℝ) (t : ℝ) (p q : ℕ × ℝ) : ℝ :=
  rbmVolterra p q +
    ∑ k ∈ Finset.Icc 1 q.1,
      rbmPsiInt X0 t p.1 ((p.1 : ℤ) - k) p.2 * (rbmPhi X0 t q.1 (q.1 - k)).eval q.2

/-- NQR Thm 5.1, `K^RBM_t` in biorthogonal form, on `{n₁, …, n_m} × ℝ`. -/
noncomputable def rbmBiorthogonalKernel (X0 : ℕ → ℝ) (t : ℝ) {m : ℕ} (n : Fin m → ℕ)
    (u v : Fin m × ℝ) : ℝ :=
  rbmBiorthogonalKernelAt X0 t (n u.1, u.2) (n v.1, v.2)

/-- The TASEP initial configuration `y_κ(ℓ) = ⌊√κ X₀(ℓ + 1)⌋ − ℓ` (labels `ℓ = 0, …, N−1`); it is
strictly decreasing for nonincreasing data. -/
noncomputable def tasepLowDensityConfig (X0 : ℕ → ℝ) (hX0 : ∀ i j, 1 ≤ i → i ≤ j → X0 j ≤ X0 i)
    (N κ : ℕ) : KPZDirectedLandscape.TASEP.Config N :=
  ⟨fun i => ⌊Real.sqrt κ * X0 (i + 1)⌋ - (i : ℤ), by
    intro i j hij
    have h1 : X0 (j + 1) ≤ X0 (i + 1) := hX0 _ _ (by omega) (by have := Fin.lt_def.mp hij; omega)
    have h2 : ⌊Real.sqrt κ * X0 (j + 1)⌋ ≤ ⌊Real.sqrt κ * X0 (i + 1)⌋ :=
      Int.floor_mono (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _))
    have h3 : (i : ℤ) < j := by exact_mod_cast hij
    simp only
    omega⟩

end KPZIdentification.RBM.TasepLimit

end
