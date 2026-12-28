/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.DiskGeom
public import LeanPool.MandelbrotLocalConnectivity.DiskCalc

/-! # The center of a satellite component, [Jas26b, Sections 6.1-6.5]

`Center C` lists what Sections 5 and 6.1-6.3 of the paper give about the based disks at the center
`c_H`; `C` is an absolute
constant. From it we prove Lemma 6.3, (6.3), Lemmas 6.4, 6.7 and 6.8. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate

namespace MLC.Center
open MLC.Pick

/--
the Cayley formula: the point of the disk with half-plane coordinate `z` at the end `η`, where the
origin is `i y`
-/
noncomputable def cay (η : ℂ) (y : ℝ) (z : ℂ) : ℂ :=
  η * ((z - Complex.I * y) / (z + Complex.I * y))

/-- The based disks at the vertices, at the center. `I i m` is the inverse lift of order `m` from
the based disk at the vertex
of the basin `D_i` to that at the vertex of `D_{i-m}`; `η i` is the end of the lifted arm of
`D_i`, `y i` the cusp height of the
origin there. `n = k n₋`. -/
structure Data (C : ℝ) where
  /-- The number of arms at a vertex. -/
  k : ℕ
  /-- The period of the parent cycle. -/
  nm : ℕ
  /-- The rotation numerator for the satellite cycle. -/
  ν : ℤ
  /-- `ν ν' = 1` mod `k`, `h = ν' n₋` -/
  ν' : ℤ
  /-- The primitive root approximating the derivative of the lifted return. -/
  ζ : ℂ
  /-- The inverse-iterate maps between based disks at the vertices. -/
  I : ℤ → ℕ → ℂ → ℂ
  /-- The endpoints of the lifted arms on the unit circle. -/
  η : ℤ → ℂ
  /-- The cusp height of the origin in the coordinate of each arm. -/
  y : ℤ → ℝ
  /-- The local degree of the lifted inverse iterate at each cusp. -/
  e : ℤ → ℕ → ℝ
  /-- The lifted argument enumerating the arms at a vertex in cyclic order. -/
  t : ℤ → ℤ → ℝ
  /-- The initial points in the lifted arms. -/
  x : ℤ → ℂ
  /-- The length bounds on successive pieces of each lifted arm. -/
  ℓ : ℤ → ℕ → ℝ
  two_le : 2 ≤ k
  nm_pos : 0 < nm
  /-- `ζ = ξBar` -/
  prim : IsPrimitiveRoot ζ k
  inv : (k : ℤ) ∣ ν * ν' - 1
  I_per : ∀ i, I (i + nm) = I i
  η_per : ∀ i, η (i + (k * nm : ℕ)) = η i
  y_per : ∀ i, y (i + (k * nm : ℕ)) = y i
  diff : ∀ i m, DifferentiableOn ℂ (I i m) (ball 0 1)
  maps : ∀ i m, ∀ z : ℂ, ‖z‖ < 1 → ‖I i m z‖ < 1
  zero : ∀ i m, I i m 0 = 0
  /-- lifts compose, by uniqueness -/
  I_zero : ∀ i, ∀ z : ℂ, ‖z‖ < 1 → I i 0 z = z
  comp : ∀ (i : ℤ) (a b : ℕ), ∀ z : ℂ, ‖z‖ < 1 → I (i - a) b (I i a z) = I i (a + b) z
  /-- (6.1), from [Jas26b, Lemma 5.3(c)], NEW -/
  der : ∀ i, ‖deriv (I i nm) 0 - ζ‖ ≤ C / k ^ 2
  der_k : ∀ i, 1 / (C * k) ≤ 1 - ‖deriv (I i nm) 0‖ ^ k
  norm_η : ∀ i, ‖η i‖ = 1
  y_pos : ∀ i, 0 < y i
  /-- `I i m (s η_i) → η_{i-m}` with the angular derivative `e y_{i-m} / y_i`, `e ∈ {1, 2}` the
  local degree: expansion at the
  cusps, proof of Lemma 6.3 -/
  radial : ∀ i m, m ≤ k * nm → Radial (I i m) (η i) (η (i - m)) (e i m * y (i - m) / y i)
  one_le_e : ∀ i m, 1 ≤ e i m
  /-- degrees multiply, and the return has degree two -/
  e_mul : ∀ i m, m ≤ k * nm → e i m * e (i - m) (k * nm - m) = 2
  e_n : ∀ i, e i (k * nm) = 2
  /-- the ends at one vertex are `η (i + r h)`, in the positive cyclic order (Lemma 6.2) -/
  t_eq : ∀ i r : ℤ, η (i + r * (ν' * nm)) = exp (t i r * Complex.I)
  t_mono : ∀ i, StrictMono (t i)
  t_per : ∀ i r, t i (r + k) = t i r + 2 * π
  /-- disjoint horoballs, Lemma 6.1(c), NEW -/
  horo : ∀ i r : ℤ, 0 < r → r < k → y i * y (i + r * (ν' * nm)) ≤ C * ‖η i - η (i + r * (ν' *
      nm))‖ ^ 2
  norm_x : ∀ i, ‖x i‖ < 1
  /-- the parts of the lifted arm, whose lengths are at most `ℓ i j`; `I` takes each part to the
  next -/
  step : ∀ i j, Pick.E ((I i (k * nm))^[j] (x i)) ≤ Pick.E ((I i (k * nm))^[j + 1] (x i))
      * Real.exp (ℓ i j)
  ℓ_nonneg : ∀ i j, 0 ≤ ℓ i j
  /-- (6.7), the area of `ℂ \\ W`, NEW -/
  area : ∀ J : ℕ, ∑ i ∈ Finset.range (k * nm), ∑ j ∈ Finset.range J, ℓ i j ^ 2 ≤ C * (k * nm : ℕ)
  /-- `I` in the half-plane coordinate at the end `η i`: `z ↦ z/2 + h₁ (e(z/2))` (proof of Lemma
  6.9(a)) -/
  h₁ : ℤ → ℂ → ℂ
  h₁_diff : ∀ i, DifferentiableOn ℂ (h₁ i) (ball 0 1)
  h₁_im : ∀ i, ∀ z : ℂ, ‖z‖ < 1 → 0 ≤ (h₁ i z).im
  I_cay : ∀ i, ∀ z : ℂ, 0 < z.im → I i (k * nm) (cay (η i) (y i) z) =
    cay (η i) (y i) (z / 2 + h₁ i (exp (π * Complex.I * z)))
  /-- the point of the lifted arm over internal modulus `e^{-2πs}` is `z(s) = i s + τ (e^{-2πs})`;
  `τ` is the logarithm of
  `ι_i(b) / b` divided by `2πi`, and has nonnegative imaginary part by the Schwarz lemma -/
  τ : ℤ → ℂ → ℂ
  τ_diff : ∀ i, DifferentiableOn ℂ (τ i) (ball 0 1)
  τ_im : ∀ i, ∀ z : ℂ, ‖z‖ < 1 → 0 ≤ (τ i z).im
  /-- `I` maps `z(s)` to `z(s/2)` -/
  τ_step : ∀ i, ∀ s : ℝ, 0 < s → τ i (exp (-(π * s : ℝ))) = τ i (exp (-(2 * π * s : ℝ))) / 2 +
    h₁ i (exp (π * Complex.I * (Complex.I * s + τ i (exp (-(2 * π * s : ℝ))))))
  /-- the Cayley formula for the point over internal modulus `1/2` -/
  x_eq : ∀ i, x i * (Complex.I * (Real.log 2 / (2 * π) : ℝ) + τ i (1 / 2) + Complex.I * y i) =
    η i * (Complex.I * (Real.log 2 / (2 * π) : ℝ) + τ i (1 / 2) - Complex.I * y i)

namespace Data
variable {C : ℝ} (D : Data C)

/-- the period -/
abbrev n : ℕ := D.k * D.nm

/-- the shift to the next arm at the same vertex -/
abbrev h : ℤ := D.ν' * D.nm

lemma k_pos : (0 : ℝ) < D.k := by have := D.two_le; exact_mod_cast (by omega : 0 < D.k)

lemma n_pos : 0 < D.n := Nat.mul_pos (by have := D.two_le; omega) D.nm_pos

lemma per_congr {α : Type*} {F : ℤ → α} {n : ℕ} (h : ∀ i, F (i + n) = F i) {i j : ℤ}
    (hij : (n : ℤ) ∣ j - i) : F j = F i :=
  by
  obtain ⟨m, hm⟩ := hij
  have key : ∀ (m i : ℤ), F (i + m * n) = F i :=
    by
    intro m
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih => intro i; rw [← ih i, ← h (i + m * n)]; ring_nf
    | pred m ih => intro i; rw [← ih i, ← h (i + (-(m : ℤ) - 1) * n)]; ring_nf
  rw [show j = i + m * n by rw [mul_comm]; omega, key]

lemma I_congr {i j : ℤ} (h : (D.nm : ℤ) ∣ j - i) : D.I j = D.I i := per_congr D.I_per h

lemma I_h (i r : ℤ) : D.I (i + r * (D.ν' * D.nm)) = D.I i := D.I_congr ⟨r * D.ν', by ring⟩

/-- the angular derivative -/
noncomputable def β (i : ℤ) (m : ℕ) : ℝ := D.e i m * D.y (i - m) / D.y i

lemma one_le_β (i : ℤ) {m : ℕ} (hm : m ≤ D.k * D.nm) : 1 ≤ D.β i m :=
  one_le_der (D.diff i m) (D.maps i m) (D.zero i m) (D.norm_η i) (D.radial i m hm)

lemma β_mul (i : ℤ) {m : ℕ} (hm : m ≤ D.k * D.nm) : D.β i m * D.β (i - m) (D.k * D.nm - m) = 2 := by
  have h1 : D.y (i - m - (D.k * D.nm - m : ℕ)) = D.y i := by
    refine per_congr D.y_per ⟨-1, ?_⟩
    rw [Nat.cast_sub hm]; ring
  have h2 := D.e_mul i m hm
  have h3 := (D.y_pos i).ne'
  have h4 := (D.y_pos (i - m)).ne'
  rw [β, β, h1]
  field_simp
  linear_combination h2

/-- **Lemma 6.3**: angular derivatives lie in `[1, 2]` -/
lemma β_le (i : ℤ) {m : ℕ} (hm : m ≤ D.k * D.nm) : D.β i m ≤ 2 := by
  have h1 := D.one_le_β (i - m) (m := D.k * D.nm - m) (Nat.sub_le _ _)
  have h2 := D.β_mul i hm
  have h3 := D.one_le_β i hm
  nlinarith

/-- **Lemma 6.3**, (6.2) with `β = 2` -/
lemma julia (i : ℤ) {m : ℕ} (hm : m ≤ D.k * D.nm) {u : ℂ} (hu : ‖u‖ < 1) :
    ‖D.η (i - m) - D.I i m u‖ ^ 2 * (1 - ‖u‖ ^ 2) ≤
      2 * ‖D.η i - u‖ ^ 2 * (1 - ‖D.I i m u‖ ^ 2) :=
  by
  refine
    (Pick.julia (D.diff i m) (D.maps i m) (D.norm_η i) (D.norm_η _) (D.radial i m hm)
          hu).trans
      ?_
  have := (pos (D.maps i m u hu)).le
  gcongr; exact D.β_le i hm

/-- **Lemma 6.3**: the heights differ at most by the factor two -/
lemma y_le (i j : ℤ) : D.y j ≤ 2 * D.y i := by
  have h0 : (0 : ℤ) < (D.k * D.nm : ℕ) := by exact_mod_cast D.n_pos
  set m := ((i - j) % (D.k * D.nm : ℕ)).toNat with hm
  have hm' : (m : ℤ) = (i - j) % (D.k * D.nm : ℕ) := Int.toNat_of_nonneg (Int.emod_nonneg _ h0.ne')
  have hm1 : m ≤ D.k * D.nm := by have := Int.emod_lt_of_pos (i - j) h0; omega
  have h1 : D.y j = D.y (i - m) := by
    refine per_congr D.y_per ⟨-((i - j) / (D.k * D.nm : ℕ)), ?_⟩
    have := Int.emod_add_mul_ediv (i - j) (D.k * D.nm : ℕ)
    rw [hm']; linear_combination this
  have h2 := D.β_le i hm1
  rw [β, div_le_iff₀ (D.y_pos i)] at h2
  rw [h1]
  exact (le_mul_of_one_le_left (D.y_pos _).le (D.one_le_e i m)).trans h2

/-- chords between consecutive ends are comparable -/
lemma chord_le (i r s : ℤ) :
    ‖D.η (i + s * D.h) - D.η (i + (s + 1) * D.h)‖ ≤
      2 * ‖D.η (i + r * D.h) - D.η (i + (r + 1) * D.h)‖ :=
  by
  have hk : (0 : ℤ) < D.k := by have := D.two_le; exact_mod_cast (by omega : 0 < D.k)
  set m := (((r - s) * D.ν') % D.k).toNat with hm
  have hm' : (m : ℤ) = ((r - s) * D.ν') % D.k :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hk.ne')
  have hm1 : m ≤ D.k := by have := Int.emod_lt_of_pos ((r - s) * D.ν') hk; omega
  have hm2 : m * D.nm ≤ D.k * D.nm := Nat.mul_le_mul_right _ hm1
  have hdiv := Int.emod_add_mul_ediv ((r - s) * D.ν') D.k
  have key : ∀ a : ℤ, D.η (i + (r + a) * D.h - (m * D.nm : ℕ)) = D.η (i + (s + a) * D.h) :=
    fun a => by
    refine per_congr D.η_per ⟨(r - s) * D.ν' / D.k, ?_⟩
    push_cast; rw [hm', h]; linear_combination -(D.nm : ℤ) * hdiv
  have r1 := D.radial (i + r * D.h) (m * D.nm) hm2
  have r2 := D.radial (i + (r + 1) * D.h) (m * D.nm) hm2
  rw [D.I_h] at r1 r2
  have k0 := key 0
  have k1 := key 1
  rw [add_zero, add_zero] at k0
  have h1 :=
    two_ends (D.diff i (m * D.nm)) (D.maps i _) (D.norm_η _) (D.norm_η _) (D.norm_η _)
      (D.norm_η _) r1 r2
  rw [k0, k1] at h1
  have b1 := D.β_le (i + r * D.h) hm2
  have b2 := D.β_le (i + (r + 1) * D.h) hm2
  have b3 := D.one_le_β (i + r * D.h) hm2
  have b4 := D.one_le_β (i + (r + 1) * D.h) hm2
  refine le_of_sq_le_sq (h1.trans ?_) (by positivity)
  rw [mul_pow]
  have : D.β (i + r * D.h) (m * D.nm) * D.β (i + (r + 1) * D.h) (m * D.nm) ≤ 2 ^ 2 := by
    nlinarith
  exact mul_le_mul_of_nonneg_right this (sq_nonneg _)

lemma exp_chord (a b : ℝ) :
    ‖exp (a * Complex.I) - exp (b * Complex.I)‖ =
      ‖exp (Complex.I * ((b - a : ℝ) : ℂ)) - 1‖ :=
  by
  have :
    exp (a * Complex.I) - exp (b * Complex.I) =
      -(exp (a * Complex.I) * (exp (Complex.I * ((b - a : ℝ) : ℂ)) - 1)) :=
    by rw [mul_sub, ← exp_add, mul_one, neg_sub]; congr 2; push_cast; ring
  rw [this, norm_neg, norm_mul, norm_exp_ofReal_mul_I, one_mul]

lemma chord_le_arc (a b : ℝ) : ‖exp (a * Complex.I) - exp (b * Complex.I)‖ ≤ |b - a| := by
  rw [exp_chord]; exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- the derivative of the powers of `I₋` -/
lemma deriv_pow (i : ℤ) (m : ℕ) :
    HasDerivAt (D.I i (m * D.nm)) (deriv (D.I i D.nm) 0 ^ m) 0 :=
  by
  have hd : ∀ i m, HasDerivAt (D.I i m) (deriv (D.I i m) 0) 0 := fun i m =>
    ((D.diff i m).differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
  induction m with
  |
    zero =>
    have h1 : D.I i (0 * D.nm) =ᶠ[𝓝 0] id :=
      by
      filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
      rw [zero_mul, D.I_zero i z (by simpa using hz), id]
    simpa using (hasDerivAt_id (0 : ℂ)).congr_of_eventuallyEq h1
  | succ m
    ih =>
    have h1 :
      HasDerivAt (D.I (i - (m * D.nm : ℕ)) D.nm) (deriv (D.I i D.nm) 0)
        (D.I i (m * D.nm) 0) :=
      by
        rw [D.zero, D.I_congr (i := i) (j := i - (m * D.nm : ℕ)) ⟨-m, by push_cast; ring⟩]
        exact hd _ _
    refine ((h1.comp 0 ih).congr_deriv (by rw [pow_succ'])).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
    rw [Function.comp_apply, D.comp _ _ _ z (by simpa using hz), Nat.succ_mul]

lemma lam_le (i : ℤ) (m : ℕ) : ‖deriv (D.I i m) 0‖ ≤ 1 := by
  have := norm_deriv_le_div_of_mapsTo_ball (R₁ := 1) (R₂ := 1) (D.diff i m) (fun z hz => by
    rw [D.zero, mem_closedBall_zero_iff]; exact (D.maps i m z (by simpa using hz)).le) one_pos
  simpa using this

/-- the ends at a vertex are close to each point of the arc that contains no gap -/
lemma ends_near (i r s : ℤ) :
    ‖D.η (i + s * D.h) - D.η (i + (r + 1) * D.h)‖ ≤ 2 * π - (D.t i (r + 1) - D.t i r) :=
  by
  have hk : (0 : ℤ) < D.k := by have := D.two_le; exact_mod_cast (by omega : 0 < D.k)
  set a := (s - (r + 1)) % D.k with ha
  have ha0 := Int.emod_nonneg (s - (r + 1)) hk.ne'
  have ha1 := Int.emod_lt_of_pos (s - (r + 1)) hk
  have hdiv := Int.emod_add_mul_ediv (s - (r + 1)) D.k
  have h1 : D.η (i + s * D.h) = D.η (i + (r + 1 + a) * D.h) :=
    per_congr D.η_per ⟨(s - (r + 1)) / D.k * D.ν', by
      push_cast
      rw [h, ha]
      linear_combination -(D.ν' * D.nm) * hdiv⟩
  rw [h1, D.t_eq, D.t_eq]
  refine (chord_le_arc _ _).trans ?_
  have h2 : D.t i (r + 1) ≤ D.t i (r + 1 + a) := (D.t_mono i).monotone (by omega)
  have h3 : D.t i (r + 1 + a) ≤ D.t i (r + D.k) := (D.t_mono i).monotone (by omega)
  rw [D.t_per] at h3
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith

/-- the ends of the lifts of order `m n₋` are ends at the same vertex -/
lemma end_shift (i r : ℤ) (m : ℕ) :
    D.η (i + r * D.h - (m * D.nm : ℕ)) = D.η (i + (r - m * D.ν) * D.h) :=
  by
  obtain ⟨q, hq⟩ := D.inv
  exact
    per_congr D.η_per ⟨m * q, by push_cast; rw [h]; linear_combination (m * D.nm : ℤ) * hq⟩

/-- not all ends are close to one point, if `k` is large -/
lemma far (hC : 1 ≤ C) (hk : 16 * (C + 7) + 80 ≤ D.k) (i r : ℤ)
    (hgap : 2 * π - (D.t i (r + 1) - D.t i r) ≤ 20 / D.k) : False :=
  by
  have hk0 := D.k_pos
  have hpi := Real.pi_lt_d2
  set v := D.η (i + (r + 1) * D.h) with hv
  have hv1 : ‖v‖ = 1 := D.norm_η _
  obtain ⟨m₁, hm₁⟩ :=
    MLC.Disk.Data.exists_root D.two_le D.prim (u := 1) (w := -1) (by simp) (by simp)
  set m := m₁ % D.k with hm
  have hkp : 0 < D.k := by have := D.two_le; omega
  have hmk : m < D.k := Nat.mod_lt _ hkp
  have hζm : D.ζ ^ m₁ = D.ζ ^ m := by
    conv_lhs =>
      rw [← Nat.mod_add_div m₁ D.k, pow_add, pow_mul, D.prim.pow_eq_one, one_pow, mul_one]
  rw [hζm, mul_one] at hm₁
  have hmn : m * D.nm ≤ D.k * D.nm := Nat.mul_le_mul_right _ hmk.le
  set J := D.I i (m * D.nm) with hJ
  set lam := deriv (D.I i D.nm) 0 with hlam
  have hlam1 : ‖lam‖ ≤ 1 := D.lam_le i _
  have hζ1 : ‖D.ζ‖ = 1 := D.prim.norm'_eq_one (by omega)
  have hpow : ∀ j : ℕ, ‖lam ^ j - D.ζ ^ j‖ ≤ j * (C / D.k ^ 2) :=
    by
    intro j
    induction j with
    | zero => simp
    | succ j
      ih =>
      have e1 :
        lam ^ (j + 1) - D.ζ ^ (j + 1) = lam ^ j * (lam - D.ζ) + (lam ^ j - D.ζ ^ j) * D.ζ :=
        by ring
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, hζ1, mul_one, norm_pow]
      have h1 : ‖lam‖ ^ j * ‖lam - D.ζ‖ ≤ 1 * (C / D.k ^ 2) :=
        by
        gcongr
        · exact pow_le_one₀ (norm_nonneg _) hlam1
        · exact D.der i
      push_cast; linarith
  have h1 : ‖lam ^ m + 1‖ ≤ (C + 7) / D.k :=
    by
    have e1 : lam ^ m + 1 = (lam ^ m - D.ζ ^ m) - (-1 - D.ζ ^ m) := by ring
    rw [e1]
    refine (norm_sub_le _ _).trans ?_
    have h2 := hpow m
    have h3 : (m : ℝ) * (C / D.k ^ 2) ≤ C / D.k :=
      by
      have : (m : ℝ) ≤ D.k := by exact_mod_cast hmk.le
      calc
        (m : ℝ) * (C / D.k ^ 2) ≤ D.k * (C / D.k ^ 2) := by gcongr
        _ = C / D.k := by field_simp
    have h4 : 2 * π / D.k ≤ 7 / D.k := by gcongr; linarith
    rw [add_div]; linarith
  set ε := (C + 7) / D.k with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 16 := by rw [hε, div_le_iff₀ hk0]; linarith
      -- the quotient `J u / u`
  set g := dslope J 0 with hg
  have hJ0 : J 0 = 0 := D.zero _ _
  have hgd : DifferentiableOn ℂ g (ball 0 1) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds _ one_pos)).2 (D.diff _ _)
  have hg1 : ∀ z : ℂ, ‖z‖ < 1 → ‖g z‖ ≤ 1 := fun z hz =>
    by
    have :=
      norm_dslope_le_div_of_mapsTo_ball (R₁ := 1) (R₂ := 1) (D.diff i (m * D.nm))
        (fun z hz => by
          rw [D.zero, mem_closedBall_zero_iff]
          exact (D.maps _ _ z (by simpa using hz)).le)
        (z := z) (by simpa using hz)
    simpa using this
  have hg0 : g 0 = lam ^ m := by rw [hg, dslope_same]; exact (D.deriv_pow i m).deriv
  have hgu : ∀ u, J u = u * g u := fun u => by
    have := sub_smul_dslope J 0 u
    rw [hJ0, sub_zero, sub_zero, smul_eq_mul] at this; exact this.symm
  set u := v / 2 with hu
  have hun : ‖u‖ = 1 / 2 := by rw [hu, norm_div, hv1]; norm_num
  have h2 := pick' hgd hg1 (u := u) (v := 0) (by rw [hun]; norm_num) (by simp)
  rw [sub_zero, norm_zero, hun, hg0] at h2
  have h3 : 1 - ‖lam ^ m‖ ^ 2 ≤ 2 * ε :=
    by
    have h4 : 1 - ε ≤ ‖lam ^ m‖ :=
      by
      have := norm_sub_norm_le (1 : ℂ) (-lam ^ m)
      rw [norm_one, norm_neg, sub_neg_eq_add, add_comm (1 : ℂ)] at this; linarith
    nlinarith [norm_nonneg (lam ^ m)]
  have h5 : ‖g u - lam ^ m‖ ≤ 1 / 4 :=
    by
    have h6 : ‖g u - lam ^ m‖ ^ 2 ≤ 1 / 16 :=
      by
      have h7 : (1 - ‖g u‖ ^ 2) * (1 - ‖lam ^ m‖ ^ 2) ≤ 1 * (2 * ε) :=
        by
        have h8 : 0 ≤ 1 - ‖lam ^ m‖ ^ 2 := by
          have := hg1 0 (by simp)
          rw [hg0] at this
          nlinarith [norm_nonneg (lam ^ m)]
        have h9 : 0 ≤ 1 - ‖g u‖ ^ 2 := by
          have := hg1 u (by rw [hun]; norm_num)
          nlinarith [norm_nonneg (g u)]
        gcongr; nlinarith [norm_nonneg (g u)]
      nlinarith
    exact le_of_sq_le_sq (by linarith) (by norm_num)
  have h6 : ‖J u + u‖ ≤ 5 / 32 :=
    by
    have e1 : J u + u = u * ((g u - lam ^ m) + (lam ^ m + 1)) := by rw [hgu]; ring
    rw [e1, norm_mul, hun]
    linarith [norm_add_le (g u - lam ^ m) (lam ^ m + 1)]
  have h7 := D.julia (i + (r + 1) * D.h) hmn (u := u) (by rw [hun]; norm_num)
  rw [D.I_h, D.end_shift] at h7
  set w := D.η (i + (r + 1 - m * D.ν) * D.h) with hw
  have h8 : ‖w - v‖ ≤ 1 / 4 :=
    by
    refine ((D.ends_near i r _).trans hgap).trans ?_
    rw [div_le_iff₀ hk0]; linarith
  have h9 : ‖v - u‖ = 1 / 2 := by rw [hu, sub_half, ← hu, hun]
  have h10 : (1 : ℝ) ≤ ‖w - J u‖ :=
    by
    have e1 : v + u = (J u + u) + (w - J u) - (w - v) := by ring
    have e2 : ‖v + u‖ = 3 / 2 := by
      rw [show v + u = (3 / 2 : ℂ) * v by rw [hu]; ring, norm_mul, hv1]; norm_num
    have := norm_sub_le ((J u + u) + (w - J u)) (w - v)
    rw [← e1, e2] at this
    linarith [norm_add_le (J u + u) (w - J u)]
  rw [← hv, h9, hun] at h7
  have h11 : 1 - ‖D.I i (m * D.nm) u‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg (D.I i (m * D.nm) u)]
  nlinarith

/-- **(6.3)**, the arcs between consecutive ends -/
theorem gap (hC : 1 ≤ C) :
    ∃ C₃ : ℝ, 1 ≤ C₃ ∧ ∀ (D : Data C) (i r : ℤ), D.t i (r + 1) - D.t i r ≤ C₃ / D.k :=
  by
  have hpi := Real.pi_lt_d2
  have hpi3 := Real.pi_gt_three
  set k₀ := 16 * (C + 7) + 80 with hk₀
  refine ⟨7 * k₀, by linarith, fun D i r => ?_⟩
  have hk0 := D.k_pos
  have hk2 := D.two_le
  set a := D.t i (r + 1) - D.t i r with ha
  have ha0 : 0 < a := sub_pos.2 (D.t_mono i (by omega))
  have ha1 : a ≤ 2 * π :=
    by
    have h1 : D.t i (r + 1) ≤ D.t i (r + D.k) := (D.t_mono i).monotone (by omega)
    rw [D.t_per] at h1;
    linarith
  -- small `k`
  rcases lt_or_ge (D.k : ℝ) k₀ with hsmall | hlarge
  · refine ha1.trans ?_
    rw [le_div_iff₀ hk0];
    nlinarith
  -- a small gap
  obtain ⟨s, hs⟩ : ∃ s : ℤ, D.t i (s + 1) - D.t i s ≤ 2 * π / D.k :=
    by
    by_contra! hc
    have h1 : ∑ j ∈ Finset.range D.k, (D.t i ((j + 1 : ℕ) : ℤ) - D.t i (j : ℕ)) = 2 * π :=
      by
      rw [Finset.sum_range_sub (fun j : ℕ => D.t i j)]
      have := D.t_per i 0; rw [zero_add] at this; rw [this]; simp
    have h2 :
      ∑ _j ∈ Finset.range D.k, 2 * π / D.k <
        ∑ j ∈ Finset.range D.k, (D.t i ((j + 1 : ℕ) : ℤ) - D.t i (j : ℕ)) :=
      Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.2 (by omega)⟩ fun j _ => by
        push_cast; exact hc j
    rw [h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_div_cancel₀ _ hk0.ne'] at h2
    exact lt_irrefl _ h2
  have hch : ‖D.η (i + r * D.h) - D.η (i + (r + 1) * D.h)‖ ≤ 4 * π / D.k :=
    by
    refine (D.chord_le i s r).trans ?_
    rw [D.t_eq, D.t_eq]
    have h1 := chord_le_arc (D.t i s) (D.t i (s + 1))
    rw [abs_of_nonneg (sub_nonneg.2 ((D.t_mono i).monotone (by omega)))] at h1
    calc
      _ ≤ 2 * (2 * π / D.k) := by linarith
      _ = _ := by ring
  rw [D.t_eq, D.t_eq, exp_chord, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    abs_mul, abs_two] at hch
  have h20 : ∀ b : ℝ, 0 ≤ b → b ≤ π → 2 * |Real.sin (b / 2)| ≤ 4 * π / D.k → b ≤ 20 / D.k :=
    by
    intro b hb0 hb1 hb2
    have h1 := Real.mul_le_sin (x := b / 2) (by linarith) (by linarith)
    have h2 : 2 / π * (b / 2) ≤ 2 * π / D.k :=
      by
      have := le_abs_self (Real.sin (b / 2))
      have e : 4 * π / D.k = 2 * (2 * π / D.k) := by ring
      linarith
    have h3 : b = π * (2 / π * (b / 2)) := by field_simp
    rw [h3]
    calc
      π * (2 / π * (b / 2)) ≤ π * (2 * π / D.k) := by gcongr
      _ = 2 * π ^ 2 / D.k := by ring
      _ ≤ 20 / D.k := by gcongr; nlinarith
  rcases le_or_gt a π with h | h
  · refine (h20 a ha0.le h hch).trans ?_
    gcongr; linarith
  · exfalso
    refine D.far hC hlarge i r (h20 _ (by linarith) (by linarith) ?_)
    have : Real.sin ((2 * π - a) / 2) = Real.sin (a / 2) := by
      rw [show (2 * π - a) / 2 = π - a / 2 by ring, Real.sin_pi_sub]
    rw [this]; exact hch

/-- every point of the circle is close to an end -/
lemma exists_arc (i : ℤ) (θ : ℝ) (h0 : D.t i 0 ≤ θ) (h1 : θ < D.t i 0 + 2 * π) :
    ∃ r : ℕ, r < D.k ∧ D.t i r ≤ θ ∧ θ < D.t i (r + 1) := by
  classical
  have hk2 := D.two_le
  have hex : ∃ r : ℕ, θ < D.t i (r + 1) := ⟨D.k - 1, by
    have := D.t_per i 0
    rw [zero_add] at this
    rw [show ((D.k - 1 : ℕ) : ℤ) + 1 = D.k by omega, this]; exact h1⟩
  refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
  · refine (Nat.find_le (n := D.k - 1) ?_).trans_lt (by omega)
    have := D.t_per i 0
    rw [zero_add] at this
    rw [show ((D.k - 1 : ℕ) : ℤ) + 1 = D.k by omega, this]; exact h1
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h]; exact_mod_cast h0
    · have := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
      rw [show ((Nat.find hex - 1 : ℕ) : ℤ) + 1 = Nat.find hex by omega] at this
      exact not_lt.1 this

lemma exists_end {C₃ : ℝ} (hgap : ∀ i r : ℤ, D.t i (r + 1) - D.t i r ≤ C₃ / D.k) (i : ℤ)
    {w : ℂ} (hw : ‖w‖ = 1) : ∃ r : ℤ, ‖w - D.η (i + r * D.h)‖ ≤ C₃ / D.k :=
  by
  have hpi := Real.pi_pos
  set θ := toIcoMod (by positivity : 0 < 2 * π) (D.t i 0) (arg w) with hθ
  have h1 := toIcoMod_mem_Ico (by positivity : 0 < 2 * π) (D.t i 0) (arg w)
  have hexp : w = exp (θ * Complex.I) :=
    by
    have h2 := norm_mul_exp_arg_mul_I w
    rw [hw, ofReal_one, one_mul] at h2
    have h3 :
      (arg w : ℝ) = θ + toIcoDiv (by positivity : 0 < 2 * π) (D.t i 0) (arg w) • (2 * π) :=
      (toIcoMod_add_toIcoDiv_zsmul _ _ _).symm
    rw [← h2, h3, zsmul_eq_mul]
    push_cast
    rw [add_mul, exp_add,
      show
        ((toIcoDiv (by positivity : 0 < 2 * π) (D.t i 0) (arg w) : ℤ) : ℂ) * (2 * π) *
            Complex.I =
          (toIcoDiv (by positivity : 0 < 2 * π) (D.t i 0) (arg w) : ℤ) * (2 * π * Complex.I)
        by ring,
      exp_int_mul_two_pi_mul_I, mul_one]
  obtain ⟨r, -, h4, h5⟩ := D.exists_arc i θ h1.1 h1.2
  refine ⟨r, ?_⟩
  rw [hexp, D.t_eq]
  refine (chord_le_arc _ _).trans ?_
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  linarith [hgap i r]

/-- **[Jas26b, Lemma 6.4]** -/
theorem lemma_6_4 (hC : 1 ≤ C) :
    ∃ C₅ : ℝ,
      1 ≤ C₅ ∧
        ∀ (D : Data C) (i : ℤ) (u : ℂ),
          ‖u‖ ≤ 1 - 1 / D.k → ‖D.I i (D.k * D.nm) u - u‖ ≤ C₅ / D.k :=
  by
  obtain ⟨C₃, hC₃, hgap⟩ := gap hC
  set c := C₃ + 1 with hc
  refine ⟨4 * c ^ 2 + c, by nlinarith, fun D i u hu => ?_⟩
  have hk0 := D.k_pos
  have hk2 : (2 : ℝ) ≤ D.k := by exact_mod_cast D.two_le
  set r := 1 - 1 / (D.k : ℝ) with hr
  have h1k : 1 / (D.k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hk2
  have h1k0 : 0 < 1 / (D.k : ℝ) := by positivity
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by
    linarith
      -- on the circle
  have hcirc : ∀ v : ℂ, ‖v‖ = r → ‖D.I i (D.k * D.nm) v - v‖ ≤ (4 * c ^ 2 + c) / D.k :=
    by
    intro v hv
    have hv0 : (‖v‖ : ℂ) ≠ 0 := by rw [hv]; exact_mod_cast hr0.ne'
    obtain ⟨s, hs⟩ :=
      D.exists_end (hgap D) i (w := v / ‖v‖)
        (by rw [norm_div, norm_real, norm_norm, div_self]; rw [hv]; exact hr0.ne')
    set e := D.η (i + s * D.h) with he
    have h1 : ‖e - v‖ ≤ c / D.k :=
      by
      have h2 : ‖v / ‖v‖ - v‖ = 1 / D.k :=
        by
        have : v / ‖v‖ - v = (v / ‖v‖) * ((1 - ‖v‖ : ℝ) : ℂ) := by push_cast; field_simp
        rw [this, norm_mul, norm_div, norm_real, norm_norm,
          div_self (by rw [hv]; exact hr0.ne'), one_mul, norm_real, hv,
          Real.norm_of_nonneg (by linarith)];
        ring
      have h3 : e - v = -(v / ‖v‖ - e) + (v / ‖v‖ - v) := by ring
      rw [h3]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, h2, hc, add_div]; linarith
    have hvlt : ‖v‖ < 1 := by rw [hv]; exact hr1
    have h2 := D.julia (i + s * D.h) le_rfl hvlt
    rw [D.I_h,
      per_congr D.η_per (i := i + s * D.h) (j := i + s * D.h - (D.k * D.nm : ℕ))
        ⟨-1, by ring⟩,
      ← he] at h2
    set X := ‖e - D.I i (D.k * D.nm) v‖ with hX
    have hX0 : 0 ≤ X := norm_nonneg _
    have h3 : 1 - ‖D.I i (D.k * D.nm) v‖ ^ 2 ≤ 2 * X :=
      by
      have h4 : 1 - ‖D.I i (D.k * D.nm) v‖ ≤ X := by
        have := norm_sub_norm_le e (D.I i (D.k * D.nm) v); rwa [he, D.norm_η] at this
      have h5 := D.maps i (D.k * D.nm) v hvlt
      nlinarith [norm_nonneg (D.I i (D.k * D.nm) v)]
    have h4 : 1 / (D.k : ℝ) ≤ 1 - ‖v‖ ^ 2 := by rw [hv]; nlinarith
    have h5 : X ^ 2 * (1 / D.k) ≤ 2 * (c / D.k) ^ 2 * (2 * X) := by
      calc
        X ^ 2 * (1 / D.k) ≤ X ^ 2 * (1 - ‖v‖ ^ 2) := by gcongr
        _ ≤ 2 * ‖e - v‖ ^ 2 * (1 - ‖D.I i (D.k * D.nm) v‖ ^ 2) := h2
        _ ≤ _ := by
          have := (pos (D.maps i (D.k * D.nm) v hvlt)).le
          gcongr
    have h6 : X ≤ 4 * c ^ 2 / D.k :=
      by
      rcases hX0.eq_or_lt with h | h
      · rw [← h]; positivity
      · have h7 : X * (X / D.k) ≤ X * (4 * c ^ 2 / D.k / D.k) := by
          calc
            X * (X / D.k) = X ^ 2 * (1 / D.k) := by ring
            _ ≤ _ := h5
            _ = _ := by ring
        have h8 := le_of_mul_le_mul_left h7 h
        exact (div_le_div_iff_of_pos_right hk0).1 h8
    have h7 : D.I i (D.k * D.nm) v - v = (e - v) - (e - D.I i (D.k * D.nm) v) := by ring
    rw [h7, add_div]
    exact (norm_sub_le _ _).trans (by linarith)
  refine
    norm_le_of_forall_mem_frontier_norm_le (f := fun w => D.I i (D.k * D.nm) w - w) (U :=
      ball (0 : ℂ) r) isBounded_ball ?_ ?_ (by rw [closure_ball _ hr0.ne']; simpa using hu)
  · refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ hr0.ne']
    exact ((D.diff i _).mono (closedBall_subset_ball hr1)).sub differentiableOn_id
  · intro w hw
    rw [frontier_ball _ hr0.ne', mem_sphere_zero_iff_norm] at hw
    exact hcirc w hw

/-! ### The points over internal modulus `1/2` -/

lemma s₀_bounds : 1 / 10 ≤ Real.log 2 / (2 * π) ∧ Real.log 2 / (2 * π) ≤ 1 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  have h3 := Real.pi_lt_d2
  have h4 := Real.pi_gt_three
  constructor
  · rw [le_div_iff₀ (by positivity)]; linarith
  · rw [div_le_one (by positivity)]; linarith

/-- the half-plane coordinate of `x i` -/
noncomputable def Z (i : ℤ) : ℂ := Complex.I * (Real.log 2 / (2 * π) : ℝ) + D.τ i (1 / 2)

lemma Z_im (i : ℤ) : 1 / 10 ≤ (D.Z i).im := by
  have h1 := D.τ_im i (1 / 2) (by norm_num)
  have h2 := s₀_bounds.1
  simp only [Z, add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im]; linarith

lemma Zy_im (i : ℤ) : 1 / 10 ≤ ‖D.Z i + Complex.I * D.y i‖ := by
  refine le_trans ?_ ((le_abs_self _).trans (abs_im_le_norm _))
  simp only [add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im]; linarith [D.Z_im i, D.y_pos i]

lemma dist_x (i : ℤ) : ‖D.η i - D.x i‖ * ‖D.Z i + Complex.I * D.y i‖ = 2 * D.y i :=
  by
  have h := D.x_eq i
  rw [← norm_mul]
  have : (D.η i - D.x i) * (D.Z i + Complex.I * D.y i) = D.η i * (2 * Complex.I * D.y i) :=
    by rw [Z]; linear_combination -h
  rw [this, norm_mul, D.norm_η, norm_mul, norm_mul, norm_I, norm_real,
    Real.norm_of_nonneg (D.y_pos i).le, Complex.norm_two];
  ring

lemma deficit_x (i : ℤ) :
    (1 - ‖D.x i‖ ^ 2) * ‖D.Z i + Complex.I * D.y i‖ ^ 2 = 4 * D.y i * (D.Z i).im :=
  by
  have h :
    ‖D.x i‖ ^ 2 * ‖D.Z i + Complex.I * D.y i‖ ^ 2 = ‖D.Z i - Complex.I * D.y i‖ ^ 2 :=
    by
    rw [← mul_pow, ← norm_mul]
    have : D.x i * (D.Z i + Complex.I * D.y i) = D.η i * (D.Z i - Complex.I * D.y i) :=
      D.x_eq i
    rw [this, norm_mul, D.norm_η, one_mul]
  rw [sub_mul, h, one_mul]
  simp only [Complex.sq_norm, normSq_apply, add_re, add_im, sub_re, sub_im, mul_re, mul_im,
    I_re, I_im, ofReal_re, ofReal_im];
  ring

/--
the cusp height of the origin, from the height at internal modulus `1/2` (proof of Lemma 6.1(d))
-/
lemma height (i : ℤ) : 1 / (20 * Pick.E (D.x i)) ≤ D.y i :=
  by
  have h1 := D.dist_x i
  have h2 := D.Zy_im i
  have h3 : 1 - ‖D.x i‖ ≤ ‖D.η i - D.x i‖ := by
    have := norm_sub_norm_le (D.η i) (D.x i); rwa [D.norm_η] at this
  have h4 := D.norm_x i
  have h5 : ‖D.η i - D.x i‖ ≤ 20 * D.y i := by nlinarith [norm_nonneg (D.η i - D.x i)]
  have h6 : 1 ≤ Pick.E (D.x i) * (1 - ‖D.x i‖) := by
    rw [Pick.E, div_mul_cancel₀ _ (by linarith)]; linarith [norm_nonneg (D.x i)]
  have h7 := Pick.E_pos h4
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- Harnack for functions with nonnegative imaginary part -/
lemma harnack_im {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hi : ∀ z : ℂ, ‖z‖ < 1 → 0 ≤ (f z).im) {δ : ℝ} (hδ : 0 < δ) {u v : ℂ} (hu : ‖u‖ < 1)
    (hv : ‖v‖ < 1) : ‖f u‖ ≤ (‖f v‖ + δ) * (2 / (1 - ‖φ v u‖)) + δ :=
  by
  have h :=
    (Pick.harnack (h := fun z => -Complex.I * f z + δ) ((hf.const_mul _).add_const _)
        (fun z hz => by
          have := hi z hz
          simp only [add_re, mul_re, neg_re, neg_im, I_re, I_im, ofReal_re]; linarith)
        hu hv).2
  have h1 : ‖f u‖ ≤ ‖-Complex.I * f u + δ‖ + δ :=
    by
    have e : -Complex.I * f u = (-Complex.I * f u + δ) - δ := by ring
    calc
      ‖f u‖ = ‖-Complex.I * f u‖ := by rw [norm_mul, norm_neg, norm_I, one_mul]
      _ ≤ _ := by rw [e]; refine (norm_sub_le _ _).trans ?_; rw [norm_real, Real.norm_of_nonneg
          hδ.le]; simp
  have h2 : ‖-Complex.I * f v + δ‖ ≤ ‖f v‖ + δ :=
    by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_neg, norm_I, one_mul, norm_real, Real.norm_of_nonneg hδ.le]
  have h3 := φ_lt hv hu
  have h4 : 0 ≤ 2 / (1 - ‖φ v u‖) := div_nonneg two_pos.le (by linarith)
  linarith [mul_le_mul_of_nonneg_right h2 h4]

/-- `I` fixes the origin, which is `i y` in the half-plane coordinate -/
lemma h₁_fix (i : ℤ) : D.h₁ i (exp (-(π * D.y i : ℝ))) = Complex.I * D.y i / 2 := by
  have hy := D.y_pos i
  have h1 := D.I_cay i (Complex.I * D.y i) (by simpa using hy)
  have hη : D.η i ≠ 0 := norm_ne_zero_iff.1 (by rw [D.norm_η]; norm_num)
  have h2 : cay (D.η i) (D.y i) (Complex.I * D.y i) = 0 := by simp [cay]
  rw [h2, D.zero, cay] at h1
  have e : exp (π * Complex.I * (Complex.I * D.y i)) = exp (-(π * D.y i : ℝ)) := by
    congr 1; push_cast; linear_combination (π * D.y i : ℂ) * I_sq
  rw [e] at h1
  have h3 : ‖exp (-(π * D.y i : ℝ))‖ < 1 := by
    rw [norm_exp]; simpa using mul_pos Real.pi_pos hy
  have h4 := D.h₁_im i _ h3
  rcases mul_eq_zero.1 h1.symm with h | h
  · exact absurd h hη
  · rcases div_eq_zero_iff.1 h with h | h
    · linear_combination h
    · exfalso
      have := congrArg im h
      simp only [add_im, mul_im, I_re, I_im, ofReal_re, ofReal_im, zero_im] at this
      have e2 : (Complex.I * (D.y i : ℂ) / 2).im = D.y i / 2 := by simp
      rw [e2] at this; linarith

lemma exp_neg_lt {a : ℝ} (ha : 0 < a) : ‖exp (-(a : ℝ) : ℂ)‖ < 1 := by
  rw [norm_exp]; simpa using ha

/-- `τ (0) = 2 h₁ (0)` -/
lemma τ_zero (i : ℤ) : D.τ i 0 = 2 * D.h₁ i 0 :=
  by
  have hpi := Real.pi_pos
  have hτ : ContinuousAt (D.τ i) 0 :=
    ((D.τ_diff i).differentiableAt (ball_mem_nhds _ one_pos)).continuousAt
  have hh : ContinuousAt (D.h₁ i) 0 :=
    ((D.h₁_diff i).differentiableAt (ball_mem_nhds _ one_pos)).continuousAt
  have h0 : ∀ a : ℝ, 0 < a → Tendsto (fun s : ℝ => exp (-(a * s : ℝ))) atTop (𝓝 0) :=
    fun a ha => by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have : Tendsto (fun s : ℝ => Real.exp (-(a * s))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)
    refine this.congr fun s => ?_
    rw [norm_exp]; simp
  have h1 := hτ.tendsto.comp (h0 π hpi)
  have h2 := hτ.tendsto.comp (h0 (2 * π) (by positivity))
  have h3 :
    Tendsto
      (fun s : ℝ => exp (π * Complex.I * (Complex.I * s + D.τ i (exp (-(2 * π * s : ℝ))))))
      atTop (𝓝 0) :=
    by
    have h4 :
      Tendsto
        (fun s : ℝ =>
          exp (-(π * s : ℝ)) * exp (π * Complex.I * D.τ i (exp (-(2 * π * s : ℝ)))))
        atTop (𝓝 (0 * exp (π * Complex.I * D.τ i 0))) :=
      (h0 π hpi).mul ((continuous_exp.tendsto _).comp (h2.const_mul _))
    rw [zero_mul] at h4
    refine h4.congr fun s => ?_
    rw [← exp_add]; congr 1; push_cast; linear_combination -(π * s : ℂ) * I_sq
  have h5 := (h2.div_const 2).add (hh.tendsto.comp h3)
  have h6 :=
    tendsto_nhds_unique
      (h1.congr'
        (by filter_upwards [eventually_gt_atTop 0] with s hs using D.τ_step i s hs))
      h5
  linear_combination 2 * h6

/-- the coordinate of `x i` is bounded -/
lemma Z_bound (i : ℤ) {Y : ℝ} (hY : D.y i ≤ Y) : ‖D.Z i‖ ≤ 110 * (1 + Y) :=
  by
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_four
  have hy := D.y_pos i
  set v : ℂ := exp (-(π * D.y i : ℝ)) with hv
  have hvn : ‖v‖ = Real.exp (-(π * D.y i)) := by rw [hv, norm_exp]; simp
  have hv1 : ‖v‖ < 1 := exp_neg_lt (by positivity)
  have h1 := harnack_im (D.h₁_diff i) (D.h₁_im i) hy (u := 0) (v := v) (by simp) hv1
  have h2 : ‖φ v 0‖ = ‖v‖ := by simp [φ]
  have h3 : ‖D.h₁ i v‖ = D.y i / 2 := by
    rw [hv, D.h₁_fix, norm_div, norm_mul, norm_I, norm_real, Real.norm_of_nonneg hy.le,
      Complex.norm_two, one_mul]
  have h4 : D.y i / (1 + 4 * Y) ≤ 1 - ‖v‖ :=
    by
    have h5 : ‖v‖ ≤ 1 / (1 + π * D.y i) :=
      by
      rw [hvn, Real.exp_neg, ← one_div]
      exact
        one_div_le_one_div_of_le (by positivity)
          (by linarith [Real.add_one_le_exp (π * D.y i)])
    have h6 : D.y i / (1 + 4 * Y) ≤ 1 - 1 / (1 + π * D.y i) :=
      by
      rw [show 1 - 1 / (1 + π * D.y i) = π * D.y i / (1 + π * D.y i) by field_simp; ring]
      refine div_le_div₀ (by positivity) (by nlinarith) (by positivity) (by nlinarith)
    linarith
  rw [h2, h3] at h1
  have h5 : 2 / (1 - ‖v‖) ≤ 2 * (1 + 4 * Y) / D.y i :=
    by
    have h6 : 0 < D.y i / (1 + 4 * Y) :=
      by
      have : 0 < Y := hy.trans_le hY
      positivity
    calc
      2 / (1 - ‖v‖) ≤ 2 / (D.y i / (1 + 4 * Y)) :=
        div_le_div_of_nonneg_left two_pos.le h6 h4
      _ = _ := by field_simp
  have h6 : ‖D.h₁ i 0‖ ≤ 3 * (1 + 4 * Y) + Y :=
    by
    refine h1.trans ?_
    have :
      (D.y i / 2 + D.y i) * (2 / (1 - ‖v‖)) ≤
        (D.y i / 2 + D.y i) * (2 * (1 + 4 * Y) / D.y i) :=
      mul_le_mul_of_nonneg_left h5 (by positivity)
    have e : (D.y i / 2 + D.y i) * (2 * (1 + 4 * Y) / D.y i) = 3 * (1 + 4 * Y) := by
      field_simp; ring
    linarith
  have h7 : ‖D.τ i 0‖ ≤ 6 * (1 + 4 * Y) + 2 * Y := by
    rw [D.τ_zero, norm_mul, Complex.norm_two]; linarith
  have h8 :=
    harnack_im (D.τ_diff i) (D.τ_im i) one_pos (u := 1 / 2) (v := 0) (by norm_num) (by simp)
  have h9 : ‖φ 0 (1 / 2)‖ = 1 / 2 := by simp [φ]
  rw [h9] at h8
  have h10 : ‖D.Z i‖ ≤ 1 + ‖D.τ i (1 / 2)‖ :=
    by
    refine (norm_add_le _ _).trans ?_
    have := s₀_bounds
    rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg (by linarith [this.1])];
    linarith [this.2]
  have h11 : (2 : ℝ) / (1 - 1 / 2) = 4 := by norm_num
  rw [h11] at h8
  have : 0 < Y := hy.trans_le hY
  linarith

end Data

end MLC.Center
