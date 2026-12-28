/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.CenterModel
public import LeanPool.MandelbrotLocalConnectivity.Center

/-! # The configuration at the center of a satellite component, and its models: [Jas26b, Section 6]

`Config C` lists the facts about the center `c` of a satellite component that Section 6 of the
paper starts from: the critical
cycle `w i`, the vertices `v i`, the inverse internal coordinates `B i` of the basins, and the
multiplier of the vertices. All indices
are integers, modulo `n = k n₋` or `n₋`. -/

@[expose] public section

open Set Filter Topology Metric Complex
open scoped Real ComplexConjugate UpperHalfPlane

namespace MLC.FinOrb

/-- `Q` is a based universal covering of `Y` by the disk -/
structure DiskCov (Y : Set ℂ) (Q : ℂ → ℂ) (v : ℂ) : Prop where
  diff : DifferentiableOn ℂ Q (ball 0 1)
  zero : Q 0 = v
  cov : IsCoveringMapOn ((ball (0 : ℂ) 1).domRestrict Q) Y
  maps : ∀ z : ℂ, ‖z‖ < 1 → Q z ∈ Y

/--
the lift of the arm `B (0, 1)` that starts at the origin (over the vertex, `t → 1`) and ends at `η`
-/
def ArmLift (Q B : ℂ → ℂ) (η : ℂ) : Prop :=
  ∃ γ : ℝ → ℂ,
    ContinuousOn γ (Ioo 0 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, ‖γ t‖ < 1 ∧ Q (γ t) = B t) ∧
        Tendsto γ (𝓝[<] 1) (𝓝 0) ∧ Tendsto γ (𝓝[>] 0) (𝓝 η)

/-- The critical cycle, landing arms and multiplier data at a satellite center. -/
structure Config (C : ℝ) where
  /-- The quadratic parameter at the center. -/
  c : ℂ
  /-- The number of arms landing at one vertex. -/
  k : ℕ
  /-- The exact period of the vertex cycle. -/
  nm : ℕ
  /-- The rotation numerator for the arms. -/
  ν : ℤ
  /-- The inverse of the rotation numerator modulo the arm count. -/
  ν' : ℤ
  /-- The primitive root of unity used to compare the inverse multiplier. -/
  ζ : ℂ
  /-- The multiplier of the vertex cycle. -/
  μ : ℂ
  /-- The critical orbit indexed periodically by the integers. -/
  w : ℤ → ℂ
  /-- The vertex orbit at which the arms land. -/
  v : ℤ → ℂ
  /-- The Böttcher parametrizations of the basins and their arms. -/
  B : ℤ → ℂ → ℂ
  two_le : 2 ≤ k
  nm_pos : 0 < nm
  prim : IsPrimitiveRoot ζ k
  inv : (k : ℤ) ∣ ν * ν' - 1
  w_per : ∀ i, w (i + (k * nm : ℕ)) = w i
  v_per : ∀ i, v (i + nm) = v i
  B_per : ∀ i, B (i + (k * nm : ℕ)) = B i
  w_ne : ∀ i j, ¬((k * nm : ℕ) : ℤ) ∣ j - i → w j ≠ w i
  w_zero : w 0 = 0
  w_step : ∀ i, f c (w i) = w (i + 1)
  v_step : ∀ i, f c (v i) = v (i + 1)
  /-- the vertices form a cycle of exact period `n₋` -/
  v_inj : ∀ i j, v j = v i → (nm : ℤ) ∣ j - i
  /-- the vertices do not lie on the critical orbit -/
  v_ne : ∀ i j, v i ≠ w j
  B_diff : ∀ i, DifferentiableOn ℂ (B i) (ball 0 1)
  B_inj : ∀ i, InjOn (B i) (ball 0 1)
  B_zero : ∀ i, B i 0 = w i
  B_ne : ∀ i j, ∀ z : ℂ, ‖z‖ < 1 → z ≠ 0 → B i z ≠ w j
  /-- different basins are disjoint -/
  B_disj : ∀ i j, ¬((k * nm : ℕ) : ℤ) ∣ j - i → Disjoint (B i '' ball 0 1) (B j '' ball 0 1)
  /--
  [Jas26b, Lemma 5.1(b)] at the center, where the return is `b ↦ b²` (Boettcher coordinates)
  -/
  B_step :
    ∀ i,
      ∀ t : ℂ,
        ‖t‖ < 1 → f c (B i t) = B (i + 1) (if ((k * nm : ℕ) : ℤ) ∣ i then t ^ 2 else t)
  /-- the arm lands at the vertex, Lemma 5.2(a) -/
  B_lim : ∀ i, Tendsto (fun t : ℝ => B i t) (𝓝[<] 1) (𝓝 (v i))
  mult : ∀ i, HasDerivAt (f c)^[nm] μ (v i)
  μ_ne : μ ≠ 0
  /-- (6.1), Lemma 5.3(c) -/
  der : ‖μ⁻¹ - ζ‖ ≤ C / k ^ 2
  der_k : 1 / (C * k) ≤ 1 - ‖μ⁻¹‖ ^ k
  /--
  Lemma 6.2: the `k` arms at a vertex are in the positive cyclic order `D_i, D_{i+h}, D_{i+2h},
  …`, `h = ν' n₋` (Lemma 5.2(a)), they are
    disjoint, and lifting to the based disk preserves the cyclic order of disjoint arcs from the
    origin to the circle.
  -/
  order :
    ∀ (i : ℤ) (Q : ℂ → ℂ) (η : ℤ → ℂ),
      DiskCov (range w)ᶜ Q (v i) →
        (∀ r, ‖η r‖ = 1) →
          (∀ r : ℤ, ArmLift Q (B (i + r * (ν' * nm))) (η r)) →
            ∃ t : ℤ → ℝ,
              StrictMono t ∧
                (∀ r, t (r + k) = t r + 2 * Real.pi) ∧ ∀ r, η r = exp (t r * Complex.I)

lemma periodize {α : Type*} {n : ℕ} {P : ℤ → α → Prop} (h : ∀ i, ∃ x, P i x)
    (hP : ∀ i x, P (i + n) x → P i x) (hP' : ∀ i x, P i x → P (i + n) x) :
    ∃ F : ℤ → α, (∀ i, F (i + n) = F i) ∧ ∀ i, P i (F i) :=
  by
  choose G hG using h
  refine ⟨fun i => G (i % n), fun i => by simp, fun i => ?_⟩
  have key : ∀ (m : ℤ) (i : ℤ) (x : α), P i x → P (i + m * n) x :=
    by
    intro m
    induction m using Int.induction_on with
    | zero => intro i x hx; simpa using hx
    | succ m ih => intro i x hx; have := hP' _ _ (ih i x hx); convert this using 1; ring
    | pred m ih =>
      intro i x hx
      refine hP _ _ ?_
      have := ih i x hx; convert this using 1; ring
  have h1 := key (i / n) (i % n) _ (hG (i % n))
  rwa [mul_comm, Int.emod_add_mul_ediv] at h1

namespace Config
variable {C : ℝ} (K : Config C)

/-- The period of the critical cycle, the product of the two cycle factors. -/
abbrev n : ℕ := K.k * K.nm

lemma n_pos : 0 < K.n := Nat.mul_pos (by have := K.two_le; omega) K.nm_pos

lemma two_le_n : 2 ≤ K.n := by
  have h1 := K.two_le; have h2 := K.nm_pos
  change 2 ≤ K.k * K.nm; nlinarith

/-- the critical cycle -/
noncomputable def S : Finset ℂ := (Finset.range K.n).image fun j : ℕ => K.w j

lemma per {α : Type*} {F : ℤ → α} {n : ℕ} (h : ∀ i, F (i + n) = F i) {i j : ℤ}
    (hij : (n : ℤ) ∣ j - i) : F j = F i :=
  Center.Data.per_congr h hij

lemma mem_S (i : ℤ) : K.w i ∈ K.S := by
  have hn : (0 : ℤ) < K.n := by exact_mod_cast K.n_pos
  refine Finset.mem_image.2 ⟨(i % K.n).toNat, ?_, ?_⟩
  · rw [Finset.mem_range]; have := Int.emod_lt_of_pos i hn; have := Int.emod_nonneg i hn.ne'; omega
  · refine per K.w_per ?_
    rw [Int.toNat_of_nonneg (Int.emod_nonneg i hn.ne'), Int.emod_def]; exact ⟨-(i / K.n), by ring⟩

lemma S_eq : (K.S : Set ℂ) = range K.w := by
  ext z; constructor
  · intro h; obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h; exact ⟨j, rfl⟩
  · rintro ⟨i, rfl⟩; exact K.mem_S i

lemma card_S : K.S.card = K.n := by
  rw [S, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj h
  by_contra hne
  have hi' := Finset.mem_range.1 (Finset.mem_coe.1 hi)
  have hj' := Finset.mem_range.1 (Finset.mem_coe.1 hj)
  refine K.w_ne j i (fun h1 => hne ?_) h
  have h1' : ((K.n : ℕ) : ℤ) ∣ (i : ℤ) - j := h1
  have h2 := Int.eq_zero_of_abs_lt_dvd h1' (by rw [abs_lt]; constructor <;> omega)
  omega

/-- the plane without the critical cycle -/
noncomputable def Y : Set ℂ := (K.S : Set ℂ)ᶜ

lemma mem_Y {z : ℂ} (h : ∀ j, z ≠ K.w j) : z ∈ K.Y := fun h1 => by
  rw [S_eq] at h1; obtain ⟨j, hj⟩ := h1; exact h j hj.symm

lemma w_nmem (i : ℤ) : K.w i ∉ K.Y := fun h => h (K.mem_S i)

lemma Y_open : IsOpen K.Y := K.S.finite_toSet.isClosed.isOpen_compl

lemma c_nmem : K.c ∉ K.Y := by
  have h1 := K.w_step 0
  rw [K.w_zero] at h1
  have h2 : f K.c 0 = K.c := by simp [f]
  rw [← h2, h1]; exact K.w_nmem _

lemma f_Y (z : ℂ) (h : f K.c z ∈ K.Y) : z ∈ K.Y := K.mem_Y fun j hj => by
  rw [hj, K.w_step] at h; exact K.w_nmem _ h

/-- the half-plane models of all arms, periodic in the index -/
structure Models where
  /-- The cusp covering maps of the punctured plane. -/
  p : ℤ → ℍ → ℂ
  /-- The lifts of the internal coordinates of the arms into the covering half-planes. -/
  L : ℤ → ℍ → ℍ
  /-- The holomorphic corrections to the identity in the half-plane lifts. -/
  τ : ℤ → ℂ → ℂ
  /-- The positive heights of the feet of the lifted arms. -/
  y : ℤ → ℝ
  p_per : ∀ i, p (i + K.n) = p i
  L_per : ∀ i, L (i + K.n) = L i
  y_per : ∀ i, y (i + K.n) = y i
  cusp : ∀ i, Cusp K.Y (K.w i) (p i)
  hol : ∀ i, Hol (up (L i))
  lift : ∀ i, ∀ z : ℍ, p i (L i z) = K.B i (ee z)
  diff : ∀ i, DifferentiableOn ℂ (τ i) (ball 0 1)
  form : ∀ i, ∀ z : ℍ, (L i z : ℂ) = z + τ i (ee z)
  im : ∀ i, ∀ t : ℂ, ‖t‖ < 1 → 0 ≤ (τ i t).im
  y_pos : ∀ i, 0 < y i
  foot : ∀ i, p i (ii (y i)) = K.v i
  lim : ∀ i, Tendsto (fun s : ℝ => L i (ii s)) (𝓝[>] 0) (𝓝 (ii (y i)))

lemma v_per_n (i : ℤ) : K.v (i + K.n) = K.v i := per K.v_per ⟨K.k, by simp [n]; ring⟩

theorem exists_models (hU : CuspUniformization) : Nonempty (Models K) :=
  by
  have h1 :
    ∀ i,
      ∃ A : (ℍ → ℂ) × (ℍ → ℍ) × (ℂ → ℂ) × ℝ,
        Cusp K.Y (K.w i) A.1 ∧
          Hol (up A.2.1) ∧
            (∀ z : ℍ, A.1 (A.2.1 z) = K.B i (ee z)) ∧
              DifferentiableOn ℂ A.2.2.1 (ball 0 1) ∧
                (∀ z : ℍ, (A.2.1 z : ℂ) = z + A.2.2.1 (ee z)) ∧
                  (∀ t : ℂ, ‖t‖ < 1 → 0 ≤ (A.2.2.1 t).im) ∧
                    0 < A.2.2.2 ∧
                      A.1 (ii A.2.2.2) = K.v i ∧
                        Tendsto (fun s : ℝ => A.2.1 (ii s)) (𝓝[>] 0) (𝓝 (ii A.2.2.2)) :=
    fun i => by
    have hn := K.two_le_n
    obtain ⟨A⟩ :=
      exists_arm hU K.Y_open (isConnected_compl_finset K.S) (K.w_nmem i)
        (eventually_compl_finset K.S _)
        ⟨K.w (i + 1),
          K.w_ne _ _
            (fun h => by
              have := Int.le_of_dvd (by omega) h; simp only [add_sub_cancel_left] at this
              have h2 : (2 : ℤ) ≤ ((K.k * K.nm : ℕ) : ℤ) := by exact_mod_cast hn
              omega),
          K.w_nmem _⟩
        (K.B_diff i) (K.B_inj i) (K.B_zero i)
        (fun t ht h0 => K.mem_Y fun j => K.B_ne i j t ht h0) (K.mem_Y fun j => K.v_ne i j)
        (K.B_lim i)
    exact
      ⟨⟨A.p, A.L, A.τ, A.y⟩, A.cusp, A.hol, A.lift, A.diff, A.form, A.im, A.y_pos, A.foot,
        A.lim⟩
  obtain ⟨F, hF, h2⟩ :=
    periodize (n := K.n) h1 (fun i A h => by rwa [K.w_per, K.B_per, K.v_per_n] at h)
      fun i A h => by rwa [K.w_per, K.B_per, K.v_per_n]
  exact
    ⟨⟨fun i => (F i).1, fun i => (F i).2.1, fun i => (F i).2.2.1, fun i => (F i).2.2.2,
        fun i => by simp only [hF], fun i => by simp only [hF], fun i => by simp only [hF],
        fun i => (h2 i).1, fun i => (h2 i).2.1, fun i => (h2 i).2.2.1, fun i =>
        (h2 i).2.2.2.1, fun i => (h2 i).2.2.2.2.1, fun i => (h2 i).2.2.2.2.2.1, fun i =>
        (h2 i).2.2.2.2.2.2.1, fun i => (h2 i).2.2.2.2.2.2.2.1, fun i =>
        (h2 i).2.2.2.2.2.2.2.2⟩⟩

/-! ### Degrees -/

/-- the number of passages through the critical point -/
def cnt (i : ℤ) (m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m, if ((K.k * K.nm : ℕ) : ℤ) ∣ i - m + j then 1 else 0

lemma B_iter (m : ℕ) :
    ∀ (i : ℤ) (t : ℂ), ‖t‖ < 1 → (f K.c)^[m] (K.B (i - m) t) = K.B i (t ^ 2 ^ K.cnt i m) :=
  by
  induction m with
  | zero => intro i t _; simp [cnt]
  | succ m ih =>
    intro i t ht
    have e1 : i - ((m + 1 : ℕ) : ℤ) + 1 = i - m := by push_cast; ring
    have h1 :
      K.cnt i (m + 1) =
        K.cnt i m + if ((K.k * K.nm : ℕ) : ℤ) ∣ i - ((m + 1 : ℕ) : ℤ) then 1 else 0 :=
      by
      rw [cnt, Finset.sum_range_succ', cnt]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [show i - ((m + 1 : ℕ) : ℤ) + ((j + 1 : ℕ) : ℤ) = i - m + j by push_cast; ring]
      · simp
    rw [Function.iterate_succ_apply, K.B_step _ t ht, e1, h1]
    split_ifs with h
    · rw [ih i _ (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) ht two_ne_zero), ←
        pow_mul, pow_succ, mul_comm 2]
    · rw [ih i t ht, add_zero]

lemma cnt_n (i : ℤ) : K.cnt i (K.k * K.nm) = 1 := by
  have hn : (0 : ℤ) < ((K.k * K.nm : ℕ) : ℤ) := by exact_mod_cast K.n_pos
  set N := K.k * K.nm with hN
  have h1 := Int.emod_nonneg (-i) hn.ne'
  have h2 := Int.emod_lt_of_pos (-i) hn
  have h3 : (N : ℤ) ∣ -i - (-i) % N := Int.dvd_self_sub_emod
  rw [cnt, Finset.sum_eq_single ((-i) % N).toNat]
  · rw [ite_eq_left]
    rw [Int.toNat_of_nonneg h1]
    obtain ⟨m, hm⟩ := h3
    exact ⟨-m - 1, by linear_combination -hm⟩
  · intro j hj hne
    rw [ite_eq_right]
    intro h
    apply hne
    have hj' := Finset.mem_range.1 hj
    have h4 : (N : ℤ) ∣ j - (-i) % N := by
      have := dvd_add (dvd_add h h3) (dvd_refl (N : ℤ)); convert this using 1; ring
    have h5 := Int.eq_zero_of_abs_lt_dvd h4 (by rw [abs_lt]; constructor <;> omega)
    omega
  · intro h; exfalso; apply h; rw [Finset.mem_range]; omega

lemma cnt_add (i : ℤ) {m : ℕ} (hm : m ≤ K.k * K.nm) :
    K.cnt i m + K.cnt (i - m) (K.k * K.nm - m) = 1 :=
  by
  rw [← K.cnt_n i, add_comm]
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hm
  have e : K.k * K.nm - m = r := by omega
  rw [e, cnt, cnt, cnt]
  have e2 : (Finset.range (K.k * K.nm)) = Finset.range (r + m) := by rw [hr]
  rw [e2, Finset.sum_range_add]
  have e3 : ((K.k * K.nm : ℕ) : ℤ) = r + m := by exact_mod_cast hr
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [show i - m - r + j = i - ((K.k * K.nm : ℕ) : ℤ) + j by rw [e3]; ring]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [show i - m + j = i - ((K.k * K.nm : ℕ) : ℤ) + ((r + j : ℕ) : ℤ) by rw [e3]; push_cast; ring]

end Config

end MLC.FinOrb
