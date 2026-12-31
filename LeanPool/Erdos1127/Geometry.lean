/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chucheng Xiang
-/
module

public import LeanPool.Erdos1127.Geometry.Locus

/-!
# Object-Level Equivalence `Erdos1127Statement ↔ ContinuumHypothesis`

Clean-room formalization of Erdős Problem #1127 in Lean 4:

- `DistinctPairwiseDistances`, `Erdos1127Dim`, `Erdos1127Statement`, `ContinuumHypothesis`,
  and equivalence between coloring, disjoint partition, and covering formulations.
- **Necessity:** [Davies (1972), Theorem 2](https://doi.org/10.1017/S0305004100046983)
  proved that a countable distinct-distance partition of the line implies CH by adapting
  Erdős and Kakutani's method. Restriction to a coordinate line gives necessity in every
  positive dimension.
- **Sufficiency:** the formal proof uses a ball-guided transfinite construction of length
  `ω₁` for [Kunen's (1987) all-dimensional result](https://doi.org/10.1017/S0305004100067426).
  Earlier positive results follow from the rationally independent partition of the nonzero reals by
  [Erdős and Kakutani (1943)](https://www.renyi.hu/~p_erdos/1943-05.pdf) and from Davies's
  distinct-distance partition of the plane (Theorem 1).
- Top-level equivalences: `erdos1127Dim_iff_CH`, `erdos1127_dim1_iff_CH`,
  `erdos1127_dim2_iff_CH`, and `erdos1127_iff_CH`.
-/

@[expose] public section

open scoped BigOperators Cardinal

namespace Erdos1127

/-! ### 1. Exact Problem Statement and Equivalences -/

lemma euclidean_dist_eq_iff_sqDist_eq {n : ℕ} (x y u v : EuclideanSpace ℝ (Fin n)) :
    dist x y = dist u v ↔ sqDist x.ofLp y.ofLp = sqDist u.ofLp v.ofLp := by
  rw [euclidean_dist_eq_sqrt_sqDist, euclidean_dist_eq_sqrt_sqDist]
  exact Real.sqrt_inj (sqDist_nonneg _ _) (sqDist_nonneg _ _)

/-- A subset `S ⊆ ℝⁿ` has all pairwise Euclidean distances distinct. -/
def DistinctPairwiseDistances {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ u ∈ S, ∀ v ∈ S,
    x ≠ y → u ≠ v → dist x y = dist u v → (x = u ∧ y = v) ∨ (x = v ∧ y = u)

/-- Erdős #1127 in dimension `n`: `ℝⁿ` admits a countable coloring whose color classes each have
all pairwise Euclidean distances distinct. -/
def Erdos1127Dim (n : ℕ) : Prop :=
  ∃ c : EuclideanSpace ℝ (Fin n) → ℕ, ∀ k : ℕ, DistinctPairwiseDistances {x | c x = k}

/-- Full statement of Erdős Problem #1127: for every dimension `n ≥ 1`, `ℝⁿ` can be
partitioned into countably many sets each having all pairwise distances distinct. -/
def Erdos1127Statement : Prop :=
  ∀ n : ℕ, 1 ≤ n → Erdos1127Dim n

/-- The Continuum Hypothesis: `𝔠 = ℵ₁`. -/
def ContinuumHypothesis : Prop :=
  Cardinal.continuum = Cardinal.aleph (1 : Ordinal.{0})

/-- Equivalence between the coloring form and an explicit pairwise-disjoint countable partition. -/
theorem erdos1127Dim_iff_partition (n : ℕ) :
    Erdos1127Dim n ↔
      ∃ P : ℕ → Set (EuclideanSpace ℝ (Fin n)),
        Pairwise (Function.onFun Disjoint P) ∧
        (⋃ k, P k) = Set.univ ∧
        ∀ k, DistinctPairwiseDistances (P k) := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun k => {x | c x = k}, ?_, ?_, hc⟩
    · intro i j hij
      change Disjoint {x | c x = i} {x | c x = j}
      rw [Set.disjoint_left]
      intro x hxi hxj
      exact hij (hxi.symm.trans hxj)
    · ext x; simp
  · rintro ⟨P, _, hU, hD⟩
    have hcov : ∀ x : EuclideanSpace ℝ (Fin n), ∃ k, x ∈ P k := fun x =>
      Set.mem_iUnion.mp (by rw [hU]; trivial)
    refine ⟨fun x => Classical.choose (hcov x), fun k x hx y hy u hu v hv hxy huv hdist => ?_⟩
    exact hD k x (hx ▸ Classical.choose_spec (hcov x)) y (hy ▸ Classical.choose_spec (hcov y))
      u (hu ▸ Classical.choose_spec (hcov u)) v (hv ▸ Classical.choose_spec (hcov v)) hxy huv hdist

/-- Equivalence between the coloring form and a countable covering (not necessarily disjoint). -/
theorem erdos1127Dim_iff_cover (n : ℕ) :
    Erdos1127Dim n ↔
      ∃ f : ℕ → Set (EuclideanSpace ℝ (Fin n)),
        (⋃ k, f k) = Set.univ ∧
        ∀ k, DistinctPairwiseDistances (f k) := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun k => {x | c x = k}, by ext x; simp, hc⟩
  · rintro ⟨f, hU, hD⟩
    have hcov : ∀ x : EuclideanSpace ℝ (Fin n), ∃ k, x ∈ f k := fun x =>
      Set.mem_iUnion.mp (by rw [hU]; trivial)
    refine ⟨fun x => Classical.choose (hcov x), fun k x hx y hy u hu v hv hxy huv hdist => ?_⟩
    exact hD k x (hx ▸ Classical.choose_spec (hcov x)) y (hy ▸ Classical.choose_spec (hcov y))
      u (hu ▸ Classical.choose_spec (hcov u)) v (hv ▸ Classical.choose_spec (hcov v)) hxy huv hdist

/-- Dimension `0` holds vacuously (singleton space). -/
theorem erdos1127Dim_zero : Erdos1127Dim 0 := by
  refine ⟨fun _ => 0, fun _ x _ y _ _ _ _ _ hxy => ?_⟩
  exact (hxy (by ext i; exact Fin.elim0 i)).elim

/-- Quantifying over `n ≥ 1` is equivalent to quantifying over all `n : ℕ`. -/
theorem erdos1127Statement_iff_all : Erdos1127Statement ↔ ∀ n : ℕ, Erdos1127Dim n := by
  constructor
  · intro h n
    cases n with
    | zero => exact erdos1127Dim_zero
    | succ m => exact h (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
  · intro h n _; exact h n

/-- Monotonicity: a distinct-distance coloring of `ℝⁿ` restricts to `ℝᵐ` for `m ≤ n`. -/
theorem erdos1127Dim_mono {m n : ℕ} (hmn : m ≤ n) (h : Erdos1127Dim n) : Erdos1127Dim m := by
  rcases h with ⟨c, hc⟩
  let emb : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) := fun x =>
    WithLp.toLp 2 (fun i : Fin n => if hi : i.val < m then x.ofLp ⟨i.val, hi⟩ else 0)
  have hemb_inj : Function.Injective emb := by
    intro x y hxy
    ext i
    have h1 := congrFun (congrArg WithLp.ofLp hxy) ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩
    simpa [emb, i.isLt] using h1
  have hemb_sq : ∀ x y : EuclideanSpace ℝ (Fin m),
      sqDist (emb x).ofLp (emb y).ofLp = sqDist x.ofLp y.ofLp := by
    intro x y
    unfold sqDist
    have hsplit :
        ∑ i : Fin n, ((emb x).ofLp i - (emb y).ofLp i) ^ 2 =
        ∑ i : Fin n,
          if hi : i.val < m then (x.ofLp ⟨i.val, hi⟩ - y.ofLp ⟨i.val, hi⟩) ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i.val < m <;> simp [emb, hi]
    rw [hsplit]
    have hfilt : (∑ i : Fin n,
        if hi : i.val < m then (x.ofLp ⟨i.val, hi⟩ - y.ofLp ⟨i.val, hi⟩) ^ 2 else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < m),
          (if hi : i.val < m then (x.ofLp ⟨i.val, hi⟩ - y.ofLp ⟨i.val, hi⟩) ^ 2 else 0) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
      have hnot : ¬ (i.val < m) := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [hnot]
    rw [hfilt]
    symm
    refine Finset.sum_nbij (fun i : Fin m => (⟨i.val, lt_of_lt_of_le i.isLt hmn⟩ : Fin n))
      ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
    · intro i _ j _ hij; exact Fin.ext (by simpa using congrArg Fin.val hij)
    · intro j hj
      have hj' : j.val < m := (Finset.mem_filter.mp hj).2
      exact ⟨⟨j.val, hj'⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro i _
      dsimp only
      simp [i.isLt]
  refine ⟨fun x => c (emb x), fun k x hx y hy u hu v hv hxy huv hdist => ?_⟩
  have hdist' : dist (emb x) (emb y) = dist (emb u) (emb v) := by
    rw [euclidean_dist_eq_iff_sqDist_eq, hemb_sq, hemb_sq]
    exact (euclidean_dist_eq_iff_sqDist_eq x y u v).mp hdist
  have hres := hc k (emb x) hx (emb y) hy (emb u) hu (emb v) hv
    (fun h => hxy (hemb_inj h)) (fun h => huv (hemb_inj h)) hdist'
  rcases hres with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hemb_inj h1, hemb_inj h2⟩
  · exact Or.inr ⟨hemb_inj h1, hemb_inj h2⟩

/-! ### 2. Necessity: `Erdos1127Dim 1 → ContinuumHypothesis` -/

/-- [Davies (1972), Theorem 2](https://doi.org/10.1017/S0305004100046983).
A countable distinct-distance coloring of `ℝ` implies CH. -/
theorem erdos1127Dim_one_imp_CH (h : Erdos1127Dim 1) : ContinuumHypothesis := by
  rcases h with ⟨c, hc⟩
  let toE1 : ℝ → EuclideanSpace ℝ (Fin 1) := fun r => WithLp.toLp 2 (fun _ => r)
  have htoE1_inj : Function.Injective toE1 := fun a b hab =>
    congrFun (congrArg WithLp.ofLp hab) 0
  have htoE1_sq : ∀ a b : ℝ, sqDist (toE1 a).ofLp (toE1 b).ofLp = (a - b) ^ 2 := by
    intro a b; simp [sqDist, toE1]
  let c1 : ℝ → ℕ := fun r => c (toE1 r)
  have hc1 : ∀ a b u v : ℝ, c1 a = c1 b → c1 a = c1 u → c1 a = c1 v →
      a ≠ b → u ≠ v → (a - b) ^ 2 = (u - v) ^ 2 → (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
    intro a b u v hab hau hav hne1 hne2 hsq
    have hd : dist (toE1 a) (toE1 b) = dist (toE1 u) (toE1 v) := by
      rw [euclidean_dist_eq_iff_sqDist_eq, htoE1_sq, htoE1_sq]; exact hsq
    have hres := hc (c1 a) (toE1 a) rfl (toE1 b) hab.symm (toE1 u) hau.symm (toE1 v) hav.symm
      (fun he => hne1 (htoE1_inj he)) (fun he => hne2 (htoE1_inj he)) hd
    rcases hres with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨htoE1_inj h1, htoE1_inj h2⟩
    · exact Or.inr ⟨htoE1_inj h1, htoE1_inj h2⟩
  let W : Type 0 := (Cardinal.aleph (1 : Ordinal.{0})).out
  have hWcard : #W = Cardinal.aleph 1 := Cardinal.mk_out _
  have hWleR : #W ≤ #ℝ := by
    rw [hWcard, Cardinal.mk_real]
    exact Cardinal.aleph_one_le_continuum
  obtain ⟨ι⟩ := (Cardinal.le_def W ℝ).mp hWleR
  have hcoll : ∀ x : ℝ, ∃ α β : W, α ≠ β ∧ c1 (x + ι α) = c1 (x + ι β) := by
    intro x
    by_contra hall
    push Not at hall
    have hinj : Function.Injective (fun α : W => c1 (x + ι α)) := by
      intro α β hEq
      by_contra hne
      exact hall α β hne hEq
    have hle : #W ≤ #ℕ := Cardinal.mk_le_of_injective hinj
    rw [hWcard, Cardinal.mk_nat] at hle
    exact not_lt_of_ge hle Cardinal.aleph0_lt_aleph_one
  let αOf : ℝ → W := fun x => Classical.choose (hcoll x)
  let βOf : ℝ → W := fun x => Classical.choose (Classical.choose_spec (hcoll x))
  have hαβ_ne : ∀ x, αOf x ≠ βOf x := fun x =>
    (Classical.choose_spec (Classical.choose_spec (hcoll x))).1
  have hαβ_col : ∀ x, c1 (x + ι (αOf x)) = c1 (x + ι (βOf x)) := fun x =>
    (Classical.choose_spec (Classical.choose_spec (hcoll x))).2
  let Φ : ℝ → ℕ × W × W := fun x => (c1 (x + ι (αOf x)), αOf x, βOf x)
  have hΦ_inj : Function.Injective Φ := by
    intro x y hxy
    have hk : c1 (x + ι (αOf x)) = c1 (y + ι (αOf y)) := congrArg Prod.fst hxy
    have hα : αOf x = αOf y := congrArg (fun p => p.2.1) hxy
    have hβ : βOf x = βOf y := congrArg (fun p => p.2.2) hxy
    set d₁ := ι (αOf x)
    set d₂ := ι (βOf x)
    have hd_ne : d₁ ≠ d₂ := fun heq => hαβ_ne x (ι.injective heq)
    have hc_xb : c1 (x + d₁) = c1 (x + d₂) := hαβ_col x
    have hc_ya : c1 (x + d₁) = c1 (y + d₁) := by rw [hk, ← hα]
    have hc_yb : c1 (x + d₁) = c1 (y + d₂) := by rw [hk, hαβ_col y, ← hβ]
    have hsq : ((x + d₁) - (x + d₂)) ^ 2 = ((y + d₁) - (y + d₂)) ^ 2 := by ring
    have hres := hc1 (x + d₁) (x + d₂) (y + d₁) (y + d₂) hc_xb hc_ya hc_yb
      (fun he => hd_ne (by linarith)) (fun he => hd_ne (by linarith)) hsq
    rcases hres with ⟨h1, _⟩ | ⟨h1, h2⟩
    · linarith
    · exfalso; exact hd_ne (by linarith)
  have hRle : #ℝ ≤ #(ℕ × W × W) := Cardinal.mk_le_of_injective hΦ_inj
  have hprod : #(ℕ × W × W) = Cardinal.aleph 1 := by
    rw [Cardinal.mk_prod, Cardinal.mk_prod, Cardinal.mk_nat, hWcard]
    simp only [Cardinal.lift_id]
    have hWW : Cardinal.aleph (1 : Ordinal.{0}) * Cardinal.aleph (1 : Ordinal.{0}) =
        Cardinal.aleph (1 : Ordinal.{0}) :=
      Cardinal.mul_eq_self (le_of_lt Cardinal.aleph0_lt_aleph_one)
    rw [hWW]
    exact Cardinal.mul_eq_right (le_of_lt Cardinal.aleph0_lt_aleph_one)
      (le_of_lt Cardinal.aleph0_lt_aleph_one) Cardinal.aleph0_ne_zero
  rw [Cardinal.mk_real, hprod] at hRle
  exact le_antisymm hRle Cardinal.aleph_one_le_continuum

/-- Restriction to a coordinate line reduces necessity in positive dimensions to Davies's
one-dimensional converse. -/
theorem erdos1127Dim_imp_CH {n : ℕ} (hn : 1 ≤ n) (h : Erdos1127Dim n) : ContinuumHypothesis :=
  erdos1127Dim_one_imp_CH (erdos1127Dim_mono hn h)

/-! ### 3. Sufficiency: Ball-Guided Euclidean-Subfield Kunen Proof (`CH → Erdos1127Dim n`) -/

section KunenSufficiency

/-- Distinct pairwise squared distances on a set `S ⊆ (Fin n → ℝ)` for a coloring `c`. -/
def DistinctOn {n : ℕ} (S : Set (Fin n → ℝ)) (c : (Fin n → ℝ) → ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ u ∈ S, ∀ v ∈ S,
    c x = c y → c x = c u → c x = c v →
    x ≠ y → u ≠ v → sqDist x y = sqDist u v →
    (x = u ∧ y = v) ∨ (x = v ∧ y = u)

/-- A coloring `c` has at least three distinct points of color `k` in `S ∩ L.carrier`. -/
def HasThreeInLocus {n : ℕ} {F : EuclidSubfield} (S : Set (Fin n → ℝ))
    (c : (Fin n → ℝ) → ℕ) (k : ℕ) (L : Locus n F) : Prop :=
  ∃ p1 p2 p3 : Fin n → ℝ,
    p1 ∈ S ∧ p2 ∈ S ∧ p3 ∈ S ∧
    p1 ∈ L.carrier ∧ p2 ∈ L.carrier ∧ p3 ∈ L.carrier ∧
    c p1 = k ∧ c p2 = k ∧ c p3 = k ∧
    p1 ≠ p2 ∧ p1 ≠ p3 ∧ p2 ≠ p3

/-- **Miracle Safety Lemma**: if `c` has distinct pairwise distances on `Fⁿ`, `x ∉ Fⁿ`,
and `L = minLocus F x` already contains 3 distinct points of color `k` in `Fⁿ`, then assigning
color `k` to `x` creates zero repeated distances with `Fⁿ`! -/
private lemma safe_single_extension {n : ℕ} {F : EuclidSubfield}
    {c : (Fin n → ℝ) → ℕ} (hDist : DistinctOn {p | VecIn F p} c)
    {x : Fin n → ℝ} (hxF : ¬ VecIn F x)
    {L : Locus n F}
    (hL_hyp : ∀ (a : Fin n → ℝ) (b : ℝ), VecIn F a → b ∈ F → dot a x = b →
      ∀ p ∈ L.carrier, dot a p = b)
    (hL_sph : ∀ (c0 : Fin n → ℝ) (R : ℝ), VecIn F c0 → R ∈ F → sqDist x c0 = R →
      ∀ p ∈ L.carrier, sqDist p c0 = R)
    {k : ℕ} (h3 : HasThreeInLocus {p | VecIn F p} c k L) :
    DistinctOn (insert x {p | VecIn F p}) (Function.update c x k) := by
  classical
  -- Helper: `x` cannot form an apex isosceles triangle or sphere collision with `c⁻¹(k) ∩ Fⁿ`.
  rcases h3 with ⟨p1, p2, p3, hp1F, hp2F, hp3F, hp1L, hp2L, hp3L, hc1, hc2, hc3, h12, h13, h23⟩
  have hno_apex : ∀ y z : Fin n → ℝ, VecIn F y → VecIn F z → c y = k → c z = k →
      y ≠ z → sqDist x y ≠ sqDist x z := by
    intro y z hyF hzF hcy hcz hyz hEq
    have hdiff : ∀ q : Fin n → ℝ,
        sqDist q y - sqDist q z = dot ((2 : ℝ) • (z - y)) q + (dot y y - dot z z) := fun q => by
      unfold sqDist dot
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by simp; ring
    have hlin_x : dot ((2 : ℝ) • (z - y)) x = dot z z - dot y y := by linarith [hdiff x]
    have hlin_p1 := hL_hyp ((2 : ℝ) • (z - y)) (dot z z - dot y y)
      ((hzF.sub hyF).smul (by simpa using F.ratCast_mem 2))
      (F.sub_mem (hzF.dot_mem hzF) (hyF.dot_mem hyF)) hlin_x p1 hp1L
    have hp1_eq : sqDist p1 y = sqDist p1 z := by linarith [hdiff p1]
    have hp1y : p1 ≠ y := fun h => by
      have hz0 : sqDist y z = 0 := by rw [← h, ← hp1_eq, h, sqDist_self]
      exact hyz (sqDist_eq_zero_iff.mp hz0)
    have hp1z : p1 ≠ z := fun h => by
      have hz0 : sqDist z y = 0 := by rw [← h, hp1_eq, h, sqDist_self]
      exact hyz (sqDist_eq_zero_iff.mp hz0).symm
    have hc1y : c p1 = c y := hc1.trans hcy.symm
    have hc1z : c p1 = c z := hc1.trans hcz.symm
    rcases hDist p1 hp1F y hyF p1 hp1F z hzF hc1y rfl hc1z
      hp1y hp1z hp1_eq with ⟨_, hyz'⟩ | ⟨hpy, _⟩
    · exact hyz hyz'
    · exact hp1z hpy
  have hno_sph : ∀ y u v : Fin n → ℝ, VecIn F y → VecIn F u → VecIn F v →
      c y = k → c u = k → c v = k → u ≠ v → sqDist x y ≠ sqDist u v := by
    intro y u v hyF huF hvF hcy hcu hcv huv hEq
    have hall : ∀ p ∈ L.carrier, sqDist p y = sqDist u v :=
      hL_sph y (sqDist u v) hyF (huF.sqDist_mem hvF) hEq
    have hex_p : ∃ p : Fin n → ℝ, VecIn F p ∧ p ∈ L.carrier ∧ c p = k ∧ p ≠ u ∧ p ≠ v := by
      by_cases h1u : p1 = u
      · by_cases h2v : p2 = v
        · exact ⟨p3, hp3F, hp3L, hc3, fun h => h13 (h1u.trans h.symm), fun h => h23
          (h2v.trans h.symm)⟩
        · exact ⟨p2, hp2F, hp2L, hc2, fun h => h12 (h1u.trans h.symm), h2v⟩
      · by_cases h1v : p1 = v
        · by_cases h2u : p2 = u
          · exact ⟨p3, hp3F, hp3L, hc3, fun h => h23 (h2u.trans h.symm), fun h => h13
            (h1v.trans h.symm)⟩
          · exact ⟨p2, hp2F, hp2L, hc2, h2u, fun h => h12 (h1v.trans h.symm)⟩
        · exact ⟨p1, hp1F, hp1L, hc1, h1u, h1v⟩
    rcases hex_p with ⟨p, hpF, hpL, hcp, hpu, hpv⟩
    have hpy_eq : sqDist p y = sqDist u v := hall p hpL
    have hpy_ne : p ≠ y := fun h => by
      have hz0 : sqDist u v = 0 := by rw [← hpy_eq, h, sqDist_self]
      exact huv (sqDist_eq_zero_iff.mp hz0)
    have hcpy : c p = c y := hcp.trans hcy.symm
    have hcpu : c p = c u := hcp.trans hcu.symm
    have hcpv : c p = c v := hcp.trans hcv.symm
    rcases hDist p hpF y hyF u huF v hvF hcpy hcpu hcpv
      hpy_ne huv hpy_eq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hpu h1
    · exact hpv h1
  have hc'_x : Function.update c x k x = k := Function.update_self x k c
  have hc'_F : ∀ p : Fin n → ℝ, VecIn F p → Function.update c x k p = c p := fun p hpF =>
    Function.update_of_ne (fun h : p = x => hxF (h ▸ hpF)) k c
  intro a ha b hb u hu v hv hab hau hav hne1 hne2 hsq
  rcases ha with rfl | haF <;> rcases hb with rfl | hbF <;>
  rcases hu with rfl | huF <;> rcases hv with rfl | hvF
  · exact (hne1 rfl).elim
  · exact (hne1 rfl).elim
  · exact (hne1 rfl).elim
  · exact (hne1 rfl).elim
  · exact (hne2 rfl).elim
  · by_cases hbv : b = v
    · exact Or.inl ⟨rfl, hbv⟩
    · exfalso
      rw [hc'_x, hc'_F b hbF] at hab
      rw [hc'_x, hc'_F v hvF] at hav
      exact hno_apex b v hbF hvF hab.symm hav.symm hbv hsq
  · by_cases hbu : b = u
    · exact Or.inr ⟨rfl, hbu⟩
    · exfalso
      rw [hc'_x, hc'_F b hbF] at hab
      rw [hc'_x, hc'_F u huF] at hau
      rw [sqDist_comm u] at hsq
      exact hno_apex b u hbF huF hab.symm hau.symm hbu hsq
  · exfalso
    rw [hc'_x, hc'_F b hbF] at hab
    rw [hc'_x, hc'_F u huF] at hau
    rw [hc'_x, hc'_F v hvF] at hav
    exact hno_sph b u v hbF huF hvF hab.symm hau.symm hav.symm hne2 hsq
  · exact (hne2 rfl).elim
  · by_cases hav' : a = v
    · exact Or.inr ⟨hav', rfl⟩
    · exfalso
      rw [hc'_F a haF, hc'_x] at hab
      rw [hc'_F a haF, hc'_F v hvF] at hav
      rw [sqDist_comm a] at hsq
      exact hno_apex a v haF hvF hab (hav.symm.trans hab) hav' hsq
  · by_cases hau' : a = u
    · exact Or.inl ⟨hau', rfl⟩
    · exfalso
      rw [hc'_F a haF, hc'_x] at hab
      rw [hc'_F a haF, hc'_F u huF] at hau
      rw [sqDist_comm a, sqDist_comm u] at hsq
      exact hno_apex a u haF huF hab (hau.symm.trans hab) hau' hsq
  · exfalso
    rw [hc'_F a haF, hc'_x] at hab
    rw [hc'_F a haF, hc'_F u huF] at hau
    rw [hc'_F a haF, hc'_F v hvF] at hav
    rw [sqDist_comm a] at hsq
    exact hno_sph a u v haF huF hvF hab (hau.symm.trans hab) (hav.symm.trans hab) hne2 hsq
  · exact (hne2 rfl).elim
  · exfalso
    rw [hc'_F a haF, hc'_x] at hau
    rw [hc'_F a haF, hc'_F b hbF] at hab
    rw [hc'_F a haF, hc'_F v hvF] at hav
    exact hno_sph v a b hvF haF hbF (hav.symm.trans hau) hau (hab.symm.trans hau) hne1 hsq.symm
  · exfalso
    rw [hc'_F a haF, hc'_x] at hav
    rw [hc'_F a haF, hc'_F b hbF] at hab
    rw [hc'_F a haF, hc'_F u huF] at hau
    rw [sqDist_comm u v] at hsq
    exact hno_sph u a b huF haF hbF (hau.symm.trans hav) hav (hab.symm.trans hav) hne1 hsq.symm
  · rw [hc'_F a haF, hc'_F b hbF] at hab
    rw [hc'_F a haF, hc'_F u huF] at hau
    rw [hc'_F a haF, hc'_F v hvF] at hav
    exact hDist a haF b hbF u huF v hvF hab hau hav hne1 hne2 hsq

/-- Helper: extending a valid coloring by a single point with a brand-new unused color preserves
distinct pairwise distances. -/
private lemma extend_fresh_color {n : ℕ} {S : Set (Fin n → ℝ)} {c : (Fin n → ℝ) → ℕ}
    (hDist : DistinctOn S c) {x : Fin n → ℝ} {k : ℕ} (hfresh : ∀ p ∈ S, c p ≠ k) :
    DistinctOn (insert x S) (Function.update c x k) := by
  classical
  intro a ha b hb u hu v hv hab hau hav hne1 hne2 hsq
  by_cases hax : a = x
  · subst hax
    have hcx : Function.update c a k a = k := Function.update_self a k c
    rw [hcx] at hab
    rcases hb with rfl | hbS
    · exact (hne1 rfl).elim
    · exfalso
      have hne_ba : b ≠ a := hne1.symm
      rw [Function.update_of_ne hne_ba] at hab
      exact hfresh b hbS hab.symm
  · have haS : a ∈ S := ha.resolve_left hax
    have hca : Function.update c x k a = c a := Function.update_of_ne hax k c
    have hca_ne : c a ≠ k := hfresh a haS
    have hbx : b ≠ x := fun h => by
      subst h; rw [hca, Function.update_self] at hab; exact hca_ne hab
    have hux : u ≠ x := fun h => by
      subst h; rw [hca, Function.update_self] at hau; exact hca_ne hau
    have hvx : v ≠ x := fun h => by
      subst h; rw [hca, Function.update_self] at hav; exact hca_ne hav
    rw [hca, Function.update_of_ne hbx] at hab
    rw [hca, Function.update_of_ne hux] at hau
    rw [hca, Function.update_of_ne hvx] at hav
    exact hDist a haS b (hb.resolve_left hbx) u (hu.resolve_left hux) v (hv.resolve_left hvx)
      hab hau hav hne1 hne2 hsq

/-- Helper: extending a valid coloring by a non-isosceles triple `(p1, p2, p3)` disjoint from `S`
with a brand-new unused color preserves distinct pairwise distances. -/
private lemma extend_fresh_triple {n : ℕ} {S : Set (Fin n → ℝ)} {c : (Fin n → ℝ) → ℕ}
    (hDist : DistinctOn S c) {p1 p2 p3 : Fin n → ℝ} {k : ℕ}
    (hfresh : ∀ p ∈ S, c p ≠ k)
    (hp1S : p1 ∉ S) (hp2S : p2 ∉ S) (hp3S : p3 ∉ S)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (hd1 : sqDist p1 p2 ≠ sqDist p1 p3) (hd2 : sqDist p1 p2 ≠ sqDist p2 p3)
    (hd3 : sqDist p1 p3 ≠ sqDist p2 p3) :
    DistinctOn (insert p3 (insert p2 (insert p1 S)))
      (Function.update (Function.update (Function.update c p1 k) p2 k) p3 k) := by
  classical
  let c' := Function.update (Function.update (Function.update c p1 k) p2 k) p3 k
  have hc'_1 : c' p1 = k := by
    simp [c', Function.update_of_ne h13, Function.update_of_ne h12]
  have hc'_2 : c' p2 = k := by
    simp [c', Function.update_of_ne h23]
  have hc'_3 : c' p3 = k := by simp [c']
  have hc'_S : ∀ p ∈ S, c' p = c p := fun p hpS => by
    have h1 : p ≠ p1 := fun h => hp1S (h ▸ hpS)
    have h2 : p ≠ p2 := fun h => hp2S (h ▸ hpS)
    have h3 : p ≠ p3 := fun h => hp3S (h ▸ hpS)
    simp [c', Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h1]
  have hmem_k : ∀ a ∈ insert p3 (insert p2 (insert p1 S)), c' a = k → a = p1 ∨ a = p2 ∨ a = p3 := by
    intro a ha hca
    rcases ha with rfl | rfl | rfl | haS
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact (hfresh a haS (hc'_S a haS ▸ hca)).elim
  intro a ha b hb u hu v hv hab hau hav hne1 hne2 hsq
  by_cases hca : c' a = k
  · have hcb : c' b = k := hab.symm.trans hca
    have hcu : c' u = k := hau.symm.trans hca
    have hcv : c' v = k := hav.symm.trans hca
    have hpair : ∀ x y : Fin n → ℝ,
        (x = p1 ∨ x = p2 ∨ x = p3) → (y = p1 ∨ y = p2 ∨ y = p3) → x ≠ y →
        ((x = p1 ∧ y = p2) ∨ (x = p2 ∧ y = p1)) ∧ sqDist x y = sqDist p1 p2 ∨
        ((x = p1 ∧ y = p3) ∨ (x = p3 ∧ y = p1)) ∧ sqDist x y = sqDist p1 p3 ∨
        ((x = p2 ∧ y = p3) ∨ (x = p3 ∧ y = p2)) ∧ sqDist x y = sqDist p2 p3 := by
      intro x y hx hy hxy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact Or.inl ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩
      · exact Or.inr (Or.inl ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩)
      · exact Or.inl ⟨Or.inr ⟨rfl, rfl⟩, sqDist_comm _ _⟩
      · exact (hxy rfl).elim
      · exact Or.inr (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩)
      · exact Or.inr (Or.inl ⟨Or.inr ⟨rfl, rfl⟩, sqDist_comm _ _⟩)
      · exact Or.inr (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, sqDist_comm _ _⟩)
      · exact (hxy rfl).elim
    have h1 := hpair a b (hmem_k a ha hca) (hmem_k b hb hcb) hne1
    have h2 := hpair u v (hmem_k u hu hcu) (hmem_k v hv hcv) hne2
    rcases h1 with ⟨hab', hda⟩ | ⟨hab', hda⟩ | ⟨hab', hda⟩ <;>
    rcases h2 with ⟨huv', hdu⟩ | ⟨huv', hdu⟩ | ⟨huv', hdu⟩
    · rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases huv' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
    · exact (hd1 (hda.symm.trans (hsq.trans hdu))).elim
    · exact (hd2 (hda.symm.trans (hsq.trans hdu))).elim
    · exact (hd1 (hdu.symm.trans (hsq.symm.trans hda))).elim
    · rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases huv' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
    · exact (hd3 (hda.symm.trans (hsq.trans hdu))).elim
    · exact (hd2 (hdu.symm.trans (hsq.symm.trans hda))).elim
    · exact (hd3 (hdu.symm.trans (hsq.symm.trans hda))).elim
    · rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases huv' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
  · have hS_of : ∀ x ∈ insert p3 (insert p2 (insert p1 S)), c' x = c' a → x ∈ S := by
      intro x hx hcx
      rcases hx with rfl | rfl | rfl | hxS
      · exact (hca (hcx.symm.trans hc'_3)).elim
      · exact (hca (hcx.symm.trans hc'_2)).elim
      · exact (hca (hcx.symm.trans hc'_1)).elim
      · exact hxS
    have haS := hS_of a ha rfl
    have hbS := hS_of b hb hab.symm
    have huS := hS_of u hu hau.symm
    have hvS := hS_of v hv hav.symm
    have hab' : c a = c b := (hc'_S a haS).symm.trans (hab.trans (hc'_S b hbS))
    have hau' : c a = c u := (hc'_S a haS).symm.trans (hau.trans (hc'_S u huS))
    have hav' : c a = c v := (hc'_S a haS).symm.trans (hav.trans (hc'_S v hvS))
    exact hDist a haS b hbS u huS v hvS hab' hau' hav' hne1 hne2 hsq

/-- Helper: given a single safe extension `S ∪ {x}` with `x` colored `k` and `D` disjoint from
color `k`, `S ∪ D ∪ {x}` also has distinct pairwise distances. -/
private lemma distinctOn_union_color_disj {n : ℕ} {S D : Set (Fin n → ℝ)}
    {c c' : (Fin n → ℝ) → ℕ} {A : Set (Fin n → ℝ)} {k : ℕ}
    (hSD : DistinctOn (S ∪ D) c)
    (hSA : DistinctOn (S ∪ A) c')
    (hA_col : ∀ a ∈ A, c' a = k)
    (hD_ne : ∀ d ∈ D, c d ≠ k)
    (hagree : ∀ p ∈ S ∪ D, c' p = c p) :
    DistinctOn (S ∪ D ∪ A) c' := by
  intro a ha b hb u hu v hv hab hau hav hne1 hne2 hsq
  by_cases hca : c' a = k
  · have hcb : c' b = k := hab.symm.trans hca
    have hcu : c' u = k := hau.symm.trans hca
    have hcv : c' v = k := hav.symm.trans hca
    have hmem : ∀ x ∈ S ∪ D ∪ A, c' x = k → x ∈ S ∪ A := by
      intro x hx hcx
      rcases hx with (hxS | hxD) | hxA
      · exact Or.inl hxS
      · exact (hD_ne x hxD ((hagree x (Or.inr hxD)).symm.trans hcx)).elim
      · exact Or.inr hxA
    exact hSA a (hmem a ha hca) b (hmem b hb hcb) u (hmem u hu hcu) v (hmem v hv hcv)
      hab hau hav hne1 hne2 hsq
  · have hmem : ∀ x ∈ S ∪ D ∪ A, c' x = c' a → x ∈ S ∪ D := by
      intro x hx hcx
      rcases hx with hxSD | hxA
      · exact hxSD
      · exact (hca (hcx.symm.trans (hA_col x hxA))).elim
    have haSD := hmem a ha rfl
    have hbSD := hmem b hb hab.symm
    have huSD := hmem u hu hau.symm
    have hvSD := hmem v hv hav.symm
    rw [hagree a haSD, hagree b hbSD] at hab
    rw [hagree a haSD, hagree u huSD] at hau
    rw [hagree a haSD, hagree v hvSD] at hav
    exact hSD a haSD b hbSD u huSD v hvSD hab hau hav hne1 hne2 hsq

/-- Minimal `F`-locus `L*` containing an `E`-locus `L'` (`F ≤ E`), preserving `validBall B`
and transferring `F`-hyperplanes/spheres containing `L'` to all of `L*`. -/
private lemma exists_hull_locus {n : ℕ} {F E : EuclidSubfield} (hFE : F ≤ E)
    (hE_cnt : (E : Set ℝ).Countable) (L' : Locus n E) {B : RatBall n} (hB : L'.validBall B) :
    ∃ Lstar : Locus n F, L'.carrier ⊆ Lstar.carrier ∧ Lstar.validBall B ∧
      (∀ (a : Fin n → ℝ) (b : ℝ), VecIn F a → b ∈ F → (∀ q ∈ L'.carrier, dot a q = b) →
        ∀ q ∈ Lstar.carrier, dot a q = b) ∧
      (∀ (c0 : Fin n → ℝ) (R : ℝ), VecIn F c0 → R ∈ F → (∀ q ∈ L'.carrier, sqDist q c0 = R) →
        ∀ q ∈ Lstar.carrier, sqDist q c0 = R) := by
  obtain ⟨p0, ⟨hp0B, hp0L'⟩, hp0_notE, hp0_hyp, hp0_sph⟩ :=
    L'.exists_generic_in_ball le_rfl hE_cnt hB.1
  have hp0_notF : ¬ VecIn F p0 := fun h => hp0_notE (h.mono hFE)
  obtain ⟨Lstar, hp0Ls, hLs_hyp, hLs_sph⟩ := exists_minLocus F hp0_notF
  -- Show `L'.carrier ⊆ Lstar.carrier` using the orthonormal complement of `Lstar.basis`!
  obtain ⟨m, w, hwF, _, hbw_orth, hdecomp⟩ :=
    exists_orthonormal_complement Lstar.basis_mem Lstar.basis_orth
  have hsub : L'.carrier ⊆ Lstar.carrier := by
    have hp0_span : ∃ t : Fin Lstar.dim → ℝ, p0 = Lstar.base + ∑ i, t i • Lstar.basis i := by
      cases hR : Lstar.radSq with
      | none => simpa [Locus.carrier, hR] using hp0Ls
      | some R0 => exact (by simpa [Locus.carrier, hR] using hp0Ls : _ ∧ _).1
    have hw_p0 : ∀ j : Fin m, dot (w j) p0 = dot (w j) Lstar.base := by
      intro j
      rcases hp0_span with ⟨t, rfl⟩
      rw [dot_add_right, dot_sum_right]
      have h0 : ∑ i : Fin Lstar.dim, dot (w j) (t i • Lstar.basis i) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          rw [dot_smul_right, dot_comm, hbw_orth i j, mul_zero]
      linarith
    have hw_all : ∀ q ∈ L'.carrier, ∀ j : Fin m, dot (w j) q = dot (w j) Lstar.base := by
      intro q hq j
      exact hp0_hyp (w j) (dot (w j) Lstar.base) ((hwF j).mono hFE)
        (hFE ((hwF j).dot_mem Lstar.base_mem)) (hw_p0 j) q hq
    have haff : ∀ q ∈ L'.carrier, ∃ t : Fin Lstar.dim → ℝ,
        q = Lstar.base + ∑ i, t i • Lstar.basis i := by
      intro q hq
      have hsub_dec := hdecomp (q - Lstar.base)
      have hzero : ∑ j : Fin m, dot (q - Lstar.base) (w j) • w j = 0 :=
        Finset.sum_eq_zero fun j _ => by
          rw [dot_comm, dot_sub_right, hw_all q hq j, sub_self, zero_smul]
      rw [hzero, add_zero] at hsub_dec
      exact ⟨fun i => dot (q - Lstar.base) (Lstar.basis i), eq_add_of_sub_eq' hsub_dec⟩
    cases hR : Lstar.radSq with
    | none =>
      intro q hq
      simp only [Locus.carrier, hR, Set.mem_ofPred_eq]
      exact haff q hq
    | some R0 =>
      have hp0_sq : sqDist p0 Lstar.base = R0 := (by simpa [Locus.carrier, hR] using hp0Ls : _ ∧
        _).2
      have hR0F : R0 ∈ F := (Lstar.radSq_spec R0 hR).1
      intro q hq
      simp only [Locus.carrier, hR, Set.mem_ofPred_eq]
      exact ⟨haff q hq, hp0_sph Lstar.base R0 (Lstar.base_mem.mono hFE) (hFE hR0F) hp0_sq q hq⟩
  refine ⟨Lstar, hsub, ⟨⟨p0, hp0B, hp0Ls⟩, fun Rstar hRstar => ?_⟩,
    fun a b haF hbF hall => hLs_hyp a b haF hbF (hall p0 hp0L'),
    fun c0 R hc0F hRF hall => hLs_sph c0 R hc0F hRF (hall p0 hp0L')⟩
  -- Since `L' ⊆ Lstar ⊆ S(Lstar.base, √Rstar)`, `L'` cannot be flat and has `R' ≤ Rstar`!
  have hconst : ∀ q ∈ L'.carrier, sqDist q Lstar.base = Rstar := fun q hq => by
    have hq' := hsub hq
    simp only [Locus.carrier, hRstar, Set.mem_ofPred_eq] at hq'
    exact hq'.2
  cases hR' : L'.radSq with
  | none =>
    -- Impossible: flat locus cannot lie on a sphere! (Contradiction via
    -- `L'.axis_disjoint_of_validBall`
    -- on any ball containing `Lstar.base` — or direct 3-point check!)
    let v0 : Fin n → ℝ := L'.basis ⟨0, L'.dim_pos⟩
    have hv0 : dot v0 v0 = 1 := by simpa [v0] using L'.basis_orth ⟨0, L'.dim_pos⟩ ⟨0, L'.dim_pos⟩
    have hmem : ∀ s : ℝ, L'.base + s • v0 ∈ L'.carrier := fun s => by
      simp only [Locus.carrier, hR', Set.mem_ofPred_eq]
      exact ⟨fun i => if i = ⟨0, L'.dim_pos⟩ then s else 0, by congr 1; simp [v0]⟩
    have h0 := hconst (L'.base + (0 : ℝ) • v0) (hmem 0)
    have h1 := hconst (L'.base + (1 : ℝ) • v0) (hmem 1)
    have hm1 := hconst (L'.base + (-1 : ℝ) • v0) (hmem (-1))
    rw [sqDist_eq_dot_sub] at h0 h1 hm1
    have hexp : ∀ s : ℝ, dot (L'.base + s • v0 - Lstar.base) (L'.base + s • v0 - Lstar.base) =
        dot (L'.base - Lstar.base) (L'.base - Lstar.base) +
        2 * s * dot (L'.base - Lstar.base) v0 + s ^ 2 := fun s => by
      have hrew : L'.base + s • v0 - Lstar.base = (L'.base - Lstar.base) + s • v0 := by
        ext i; simp; ring
      rw [hrew, dot_add_left, dot_add_right, dot_add_right, dot_smul_right, dot_smul_left,
        dot_smul_right, dot_smul_left, dot_comm v0 (L'.base - Lstar.base), hv0]
      ring
    rw [hexp 0] at h0; rw [hexp 1] at h1; rw [hexp (-1)] at hm1
    linarith
  | some R' =>
    obtain ⟨_, hR'_pos, _⟩ := L'.radSq_spec R' hR'
    set r' := Real.sqrt R'
    have hr'2 : r' ^ 2 = R' := Real.sq_sqrt (le_of_lt hR'_pos)
    let v0 : Fin n → ℝ := L'.basis ⟨0, L'.dim_pos⟩
    have hv0 : dot v0 v0 = 1 := by simpa [v0] using L'.basis_orth ⟨0, L'.dim_pos⟩ ⟨0, L'.dim_pos⟩
    have hmem_pm : ∀ s : ℝ, s ^ 2 = R' → L'.base + s • v0 ∈ L'.carrier := fun s hs => by
      simp only [Locus.carrier, hR', Set.mem_ofPred_eq]
      refine ⟨⟨fun i => if i = ⟨0, L'.dim_pos⟩ then s else 0, by congr 1; simp [v0]⟩, ?_⟩
      rw [show L'.base + s • v0 =
        L'.base + ∑ i : Fin L'.dim, (if i = ⟨0, L'.dim_pos⟩ then s else 0) • L'.basis i
        by congr 1; simp [v0], L'.sqDist_base_combo]
      simp [hs]
    have hp := hconst (L'.base + r' • v0) (hmem_pm r' hr'2)
    have hm := hconst (L'.base + (-r') • v0) (hmem_pm (-r') (by linarith))
    have hpar : sqDist (L'.base + r' • v0) Lstar.base + sqDist (L'.base + (-r') • v0) Lstar.base =
        2 * sqDist L'.base Lstar.base + 2 * R' := by
      rw [sqDist_eq_dot_sub, sqDist_eq_dot_sub, sqDist_eq_dot_sub]
      have hexp : ∀ s : ℝ, dot (L'.base + s • v0 - Lstar.base) (L'.base + s • v0 - Lstar.base) =
          dot (L'.base - Lstar.base) (L'.base - Lstar.base) +
          2 * s * dot (L'.base - Lstar.base) v0 + s ^ 2 := fun s => by
        have hrew : L'.base + s • v0 - Lstar.base = (L'.base - Lstar.base) + s • v0 := by
          ext i; simp; ring
        rw [hrew, dot_add_left, dot_add_right, dot_add_right, dot_smul_right, dot_smul_left,
          dot_smul_right, dot_smul_left, dot_comm v0 (L'.base - Lstar.base), hv0]
        ring
      rw [hexp r', hexp (-r')]; linarith
    have hle : R' ≤ Rstar := by linarith [sqDist_nonneg L'.base Lstar.base]
    exact lt_of_lt_of_le (hB.2 R' hR') hle

/-- Directed union of Euclidean subfields is a Euclidean subfield. -/
private noncomputable def euclidUnion {ι : Type*} [Nonempty ι] (E : ι → EuclidSubfield)
    (hdir : ∀ i j, ∃ k, E i ≤ E k ∧ E j ≤ E k) : EuclidSubfield where
  carrier :=
    { carrier := ⋃ i : ι, (E i : Set ℝ)
      zero_mem' := Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, (E _).zero_mem⟩
      one_mem' := Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, (E _).one_mem⟩
      add_mem' := fun {a b} ha hb => by
        rcases Set.mem_iUnion.mp ha with ⟨i, hi⟩
        rcases Set.mem_iUnion.mp hb with ⟨j, hj⟩
        rcases hdir i j with ⟨k, hik, hjk⟩
        exact Set.mem_iUnion.mpr ⟨k, (E k).add_mem (hik hi) (hjk hj)⟩
      neg_mem' := fun {a} ha => by
        rcases Set.mem_iUnion.mp ha with ⟨i, hi⟩
        exact Set.mem_iUnion.mpr ⟨i, (E i).neg_mem hi⟩
      mul_mem' := fun {a b} ha hb => by
        rcases Set.mem_iUnion.mp ha with ⟨i, hi⟩
        rcases Set.mem_iUnion.mp hb with ⟨j, hj⟩
        rcases hdir i j with ⟨k, hik, hjk⟩
        exact Set.mem_iUnion.mpr ⟨k, (E k).mul_mem (hik hi) (hjk hj)⟩
      inv_mem' := fun {a} ha => by
        rcases Set.mem_iUnion.mp ha with ⟨i, hi⟩
        exact Set.mem_iUnion.mpr ⟨i, (E i).inv_mem hi⟩ }
  sqrt_mem := fun {a} ha hnn => by
    rcases Set.mem_iUnion.mp ha with ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨i, (E i).sqrt_mem hi hnn⟩

private lemma le_euclidUnion {ι : Type*} [Nonempty ι] (E : ι → EuclidSubfield)
    (hdir : ∀ i j, ∃ k, E i ≤ E k ∧ E j ≤ E k) (i : ι) : E i ≤ euclidUnion E hdir :=
  fun _ hx => Set.mem_iUnion.mpr ⟨i, hx⟩

/-- Any finite subset of `euclidUnion E hdir` lies inside some `E i`. -/
private lemma finset_mem_euclidUnion {ι : Type*} [Nonempty ι] (E : ι → EuclidSubfield)
    (hdir : ∀ i j, ∃ k, E i ≤ E k ∧ E j ≤ E k) (s : Finset ℝ)
    (hs : ∀ x ∈ s, x ∈ euclidUnion E hdir) : ∃ i : ι, ∀ x ∈ s, x ∈ E i := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨Classical.arbitrary ι, fun _ h => by simp at h⟩
  | insert a s ha ih =>
    obtain ⟨i, hi⟩ := ih fun x hx => hs x (Finset.mem_insert_of_mem hx)
    rcases Set.mem_iUnion.mp (hs a (Finset.mem_insert_self a s)) with ⟨j, hj⟩
    rcases hdir i j with ⟨k, hik, hjk⟩
    refine ⟨k, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact hjk hj
    · exact hik (hi x hxs)

/-- Every vector in `(euclidUnion E hdir)ⁿ` lies in `(E i)ⁿ` for some `i`. -/
private lemma vecIn_euclidUnion {n : ℕ} {ι : Type*} [Nonempty ι] (E : ι → EuclidSubfield)
    (hdir : ∀ i j, ∃ k, E i ≤ E k ∧ E j ≤ E k) {x : Fin n → ℝ}
    (hx : VecIn (euclidUnion E hdir) x) : ∃ i : ι, VecIn (E i) x := by
  classical
  obtain ⟨i, hi⟩ := finset_mem_euclidUnion E hdir (Finset.univ.image x)
    (fun r hr => by rcases Finset.mem_image.mp hr with ⟨j, _, rfl⟩; exact hx j)
  exact ⟨i, fun j => hi (x j) (Finset.mem_image_of_mem x (Finset.mem_univ j))⟩

/-- Every locus over `euclidUnion E hdir` descends to some `E i` with the exact same carrier. -/
private lemma locus_descends {n : ℕ} {ι : Type*} [Nonempty ι] (E : ι → EuclidSubfield)
    (hdir : ∀ i j, ∃ k, E i ≤ E k ∧ E j ≤ E k) (L : Locus n (euclidUnion E hdir)) :
    ∃ (i : ι) (L0 : Locus n (E i)),
      L0.carrier = L.carrier ∧ ∀ B : RatBall n, L0.validBall B ↔ L.validBall B := by
  classical
  let sBase : Finset ℝ := Finset.univ.image L.base
  let sBasis : Finset ℝ := Finset.univ.biUnion fun j : Fin L.dim => Finset.univ.image (L.basis j)
  let sRad : Finset ℝ := L.radSq.elim ∅ (fun R0 => {R0})
  let sAll : Finset ℝ := sBase ∪ sBasis ∪ sRad
  have hsAll : ∀ r ∈ sAll, r ∈ euclidUnion E hdir := by
    intro r hr
    rcases Finset.mem_union.mp hr with h1 | h3
    · rcases Finset.mem_union.mp h1 with h1a | h2
      · rcases Finset.mem_image.mp h1a with ⟨k, _, rfl⟩; exact L.base_mem k
      · rcases Finset.mem_biUnion.mp h2 with ⟨j, _, hj⟩
        rcases Finset.mem_image.mp hj with ⟨k, _, rfl⟩; exact L.basis_mem j k
    · cases hR : L.radSq with
      | none => simp [sRad, hR] at h3
      | some R0 =>
        simp only [sRad, hR, Option.elim_some, Finset.mem_singleton] at h3
        subst h3; exact (L.radSq_spec r hR).1
  obtain ⟨i, hi⟩ := finset_mem_euclidUnion E hdir sAll hsAll
  let L0 : Locus n (E i) :=
    { dim := L.dim
      base := L.base
      base_mem := fun k => hi (L.base k)
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _
          (Finset.mem_univ _))))
      basis := L.basis
      basis_mem := fun j k => hi (L.basis j k)
        (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_image_of_mem _
            (Finset.mem_univ _)⟩)))
      basis_orth := L.basis_orth
      radSq := L.radSq
      dim_pos := L.dim_pos
      radSq_spec := fun R0 hR =>
        ⟨hi R0 (Finset.mem_union_right _ (by simp only [sRad, hR, Option.elim_some,
          Finset.mem_singleton])),
         (L.radSq_spec R0 hR).2.1, (L.radSq_spec R0 hR).2.2⟩ }
  have hcar : L0.carrier = L.carrier := by
    cases L with
    | mk dim base base_mem basis basis_mem basis_orth radSq dim_pos radSq_spec =>
      cases radSq <;> rfl
  refine ⟨i, L0, hcar, fun B => ?_⟩
  unfold Locus.validBall
  rw [hcar]

/-- **Safe Generic Step Lemma**: if `S ⊆ Kⁿ` has distinct distances, every `k`-colored point of `S`
lies in `B` (disjoint from the axis of `L'`), and `S ∩ L'` already contains at least one `k`-colored
point `q0`, then adding a point `p ∈ B ∩ L'` generic over `K` with color `k` preserves
  `DistinctOn`! -/
private lemma safe_generic_step {n : ℕ} {E K : EuclidSubfield} {S : Set (Fin n → ℝ)}
    {c : (Fin n → ℝ) → ℕ} {L' : Locus n E} {B : RatBall n} {k : ℕ}
    (hB : L'.validBall B)
    (hS_sub : ∀ y ∈ S, VecIn K y)
    (hDist : DistinctOn S c)
    (hk_ball : ∀ y ∈ S, c y = k → y ∈ B.carrier)
    {q0 : Fin n → ℝ} (hq0S : q0 ∈ S) (hq0L : q0 ∈ L'.carrier) (hq0c : c q0 = k)
    {p : Fin n → ℝ} (hp_notK : ¬ VecIn K p)
    (hp_hyp : ∀ (a : Fin n → ℝ) (b : ℝ), VecIn K a → b ∈ K → dot a p = b →
      ∀ q ∈ L'.carrier, dot a q = b)
    (hp_sph : ∀ (c0 : Fin n → ℝ) (R : ℝ), VecIn K c0 → R ∈ K → sqDist p c0 = R →
      ∀ q ∈ L'.carrier, sqDist q c0 = R) :
    DistinctOn (insert p S) (Function.update c p k) := by
  classical
  have hno_apex : ∀ y z : Fin n → ℝ, y ∈ S → z ∈ S → c y = k → c z = k →
      y ≠ z → sqDist p y ≠ sqDist p z := by
    intro y z hyS hzS hcy hcz hyz hEq
    have hyK := hS_sub y hyS
    have hzK := hS_sub z hzS
    have hdiff : ∀ q : Fin n → ℝ,
        sqDist q y - sqDist q z = dot ((2 : ℝ) • (z - y)) q + (dot y y - dot z z) := fun q => by
      unfold sqDist dot
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by simp; ring
    have hlin_p : dot ((2 : ℝ) • (z - y)) p = dot z z - dot y y := by linarith [hdiff p]
    have hlin_q0 := hp_hyp ((2 : ℝ) • (z - y)) (dot z z - dot y y)
      ((hzK.sub hyK).smul (by simpa using K.ratCast_mem 2))
      (K.sub_mem (hzK.dot_mem hzK) (hyK.dot_mem hyK)) hlin_p q0 hq0L
    have hq0_eq : sqDist q0 y = sqDist q0 z := by linarith [hdiff q0]
    have hq0y : q0 ≠ y := fun h => by
      have hz0 : sqDist y z = 0 := by rw [← h, ← hq0_eq, h, sqDist_self]
      exact hyz (sqDist_eq_zero_iff.mp hz0)
    have hq0z : q0 ≠ z := fun h => by
      have hz0 : sqDist z y = 0 := by rw [← h, hq0_eq, h, sqDist_self]
      exact hyz (sqDist_eq_zero_iff.mp hz0).symm
    have hq0cy : c q0 = c y := hq0c.trans hcy.symm
    have hq0cz : c q0 = c z := hq0c.trans hcz.symm
    rcases hDist q0 hq0S y hyS q0 hq0S z hzS hq0cy rfl hq0cz
      hq0y hq0z hq0_eq with ⟨_, hyz'⟩ | ⟨hqy, _⟩
    · exact hyz hyz'
    · exact hq0z hqy
  have hno_sph : ∀ y u v : Fin n → ℝ, y ∈ S → u ∈ S → v ∈ S →
      c y = k → c u = k → c v = k → u ≠ v → sqDist p y ≠ sqDist u v := by
    intro y u v hyS huS hvS hcy _ _ _ hEq
    have hall : ∀ q ∈ L'.carrier, sqDist q y = sqDist u v :=
      hp_sph y (sqDist u v) (hS_sub y hyS) ((hS_sub u huS).sqDist_mem (hS_sub v hvS)) hEq
    exact L'.axis_disjoint_of_validBall hB hall (hk_ball y hyS hcy)
  have hc'_p : Function.update c p k p = k := Function.update_self p k c
  have hc'_S : ∀ y ∈ S, Function.update c p k y = c y := fun y hyS =>
    Function.update_of_ne (fun h : y = p => hp_notK (h ▸ hS_sub y hyS)) k c
  intro a ha b hb u hu v hv hab hau hav hne1 hne2 hsq
  rcases ha with rfl | haS <;> rcases hb with rfl | hbS <;>
  rcases hu with rfl | huS <;> rcases hv with rfl | hvS
  · exact (hne1 rfl).elim
  · exact (hne1 rfl).elim
  · exact (hne1 rfl).elim
  · exact (hne1 rfl).elim
  · exact (hne2 rfl).elim
  · by_cases hbv : b = v
    · exact Or.inl ⟨rfl, hbv⟩
    · exfalso
      rw [hc'_p, hc'_S b hbS] at hab; rw [hc'_p, hc'_S v hvS] at hav
      exact hno_apex b v hbS hvS hab.symm hav.symm hbv hsq
  · by_cases hbu : b = u
    · exact Or.inr ⟨rfl, hbu⟩
    · exfalso
      rw [hc'_p, hc'_S b hbS] at hab; rw [hc'_p, hc'_S u huS] at hau
      rw [sqDist_comm u] at hsq
      exact hno_apex b u hbS huS hab.symm hau.symm hbu hsq
  · exfalso
    rw [hc'_p, hc'_S b hbS] at hab; rw [hc'_p, hc'_S u huS] at hau; rw [hc'_p, hc'_S v hvS] at hav
    exact hno_sph b u v hbS huS hvS hab.symm hau.symm hav.symm hne2 hsq
  · exact (hne2 rfl).elim
  · by_cases hav' : a = v
    · exact Or.inr ⟨hav', rfl⟩
    · exfalso
      rw [hc'_S a haS, hc'_p] at hab; rw [hc'_S a haS, hc'_S v hvS] at hav
      rw [sqDist_comm a] at hsq
      exact hno_apex a v haS hvS hab (hav.symm.trans hab) hav' hsq
  · by_cases hau' : a = u
    · exact Or.inl ⟨hau', rfl⟩
    · exfalso
      rw [hc'_S a haS, hc'_p] at hab; rw [hc'_S a haS, hc'_S u huS] at hau
      rw [sqDist_comm a, sqDist_comm u] at hsq
      exact hno_apex a u haS huS hab (hau.symm.trans hab) hau' hsq
  · exfalso
    rw [hc'_S a haS, hc'_p] at hab; rw [hc'_S a haS, hc'_S u huS] at hau
    rw [hc'_S a haS, hc'_S v hvS] at hav
    rw [sqDist_comm a] at hsq
    exact hno_sph a u v haS huS hvS hab (hau.symm.trans hab) (hav.symm.trans hab) hne2 hsq
  · exact (hne2 rfl).elim
  · exfalso
    rw [hc'_S a haS, hc'_p] at hau; rw [hc'_S a haS, hc'_S b hbS] at hab
    rw [hc'_S a haS, hc'_S v hvS] at hav
    exact hno_sph v a b hvS haS hbS (hav.symm.trans hau) hau (hab.symm.trans hau) hne1 hsq.symm
  · exfalso
    rw [hc'_S a haS, hc'_p] at hav; rw [hc'_S a haS, hc'_S b hbS] at hab
    rw [hc'_S a haS, hc'_S u huS] at hau
    rw [sqDist_comm u v] at hsq
    exact hno_sph u a b huS haS hbS (hau.symm.trans hav) hav (hab.symm.trans hav) hne1 hsq.symm
  · rw [hc'_S a haS, hc'_S b hbS] at hab; rw [hc'_S a haS, hc'_S u huS] at hau
    rw [hc'_S a haS, hc'_S v hvS] at hav
    exact hDist a haS b hbS u huS v hvS hab hau hav hne1 hne2 hsq

/-- **Safe Triple Extension (Step Type 2)**: given a valid coloring on `Fⁿ` with `k`-colored points
confined to `B` and `HasThreeInLocus Fⁿ c k Lstar`, plus a new locus `L'` over `E ≥ F` with
`L'.validBall B` and `F`-hyperplane/sphere transfer from `L'` to `Lstar`, we extend `E` to a
countable `E' ≥ E` and choose three distinct points `p1, p2, p3 ∈ B ∩ L' ∩ (E')ⁿ` outside `Eⁿ`
such that coloring `{p1, p2, p3}` with color `k` preserves `DistinctOn`! -/
private lemma exists_safe_generic_triple {n : ℕ} {F E : EuclidSubfield} (hFE : F ≤ E)
    (hE_cnt : (E : Set ℝ).Countable) {c : (Fin n → ℝ) → ℕ}
    (hDist : DistinctOn {p | VecIn F p} c)
    {L' : Locus n E} {B : RatBall n} (hB : L'.validBall B)
    {Lstar : Locus n F}
    (htrans_hyp : ∀ (a : Fin n → ℝ) (b : ℝ), VecIn F a → b ∈ F → (∀ q ∈ L'.carrier, dot a q = b) →
      ∀ q ∈ Lstar.carrier, dot a q = b)
    (htrans_sph : ∀ (c0 : Fin n → ℝ) (R : ℝ), VecIn F c0 → R ∈ F → (∀ q ∈ L'.carrier, sqDist q c0
      = R) →
      ∀ q ∈ Lstar.carrier, sqDist q c0 = R)
    {k : ℕ} (hk_ball : ∀ p : Fin n → ℝ, VecIn F p → c p = k → p ∈ B.carrier)
    (h3 : HasThreeInLocus {p | VecIn F p} c k Lstar) :
    ∃ (E' : EuclidSubfield) (p1 p2 p3 : Fin n → ℝ),
      E ≤ E' ∧ (E' : Set ℝ).Countable ∧
      p1 ∈ B.carrier ∧ p2 ∈ B.carrier ∧ p3 ∈ B.carrier ∧
      p1 ∈ L'.carrier ∧ p2 ∈ L'.carrier ∧ p3 ∈ L'.carrier ∧
      VecIn E' p1 ∧ VecIn E' p2 ∧ VecIn E' p3 ∧
      ¬ VecIn E p1 ∧ ¬ VecIn E p2 ∧ ¬ VecIn E p3 ∧
      p1 ≠ p2 ∧ p1 ≠ p3 ∧ p2 ≠ p3 ∧
      DistinctOn ({p | VecIn F p} ∪ {p1, p2, p3})
        (Function.update (Function.update (Function.update c p1 k) p2 k) p3 k) := by
  classical
  obtain ⟨p1, ⟨hp1B, hp1L'⟩, hp1_notE, hp1_hyp, hp1_sph⟩ :=
    L'.exists_generic_in_ball le_rfl hE_cnt hB.1
  let K1 : EuclidSubfield := euclidClosure ((E : Set ℝ) ∪ Set.range p1)
  have hE_K1 : E ≤ K1 := fun x hx => subset_euclidClosure _ (Or.inl hx)
  have hp1_K1 : VecIn K1 p1 := fun i => subset_euclidClosure _ (Or.inr ⟨i, rfl⟩)
  have hK1_cnt : (K1 : Set ℝ).Countable :=
    euclidClosure_countable (hE_cnt.union (Set.countable_range p1))
  obtain ⟨p2, ⟨hp2B, hp2L'⟩, hp2_notK1, hp2_hyp, hp2_sph⟩ :=
    L'.exists_generic_in_ball hE_K1 hK1_cnt hB.1
  let K2 : EuclidSubfield := euclidClosure ((K1 : Set ℝ) ∪ Set.range p2)
  have hK1_K2 : K1 ≤ K2 := fun x hx => subset_euclidClosure _ (Or.inl hx)
  have hp2_K2 : VecIn K2 p2 := fun i => subset_euclidClosure _ (Or.inr ⟨i, rfl⟩)
  have hK2_cnt : (K2 : Set ℝ).Countable :=
    euclidClosure_countable (hK1_cnt.union (Set.countable_range p2))
  obtain ⟨p3, ⟨hp3B, hp3L'⟩, hp3_notK2, hp3_hyp, hp3_sph⟩ :=
    L'.exists_generic_in_ball (hE_K1.trans hK1_K2) hK2_cnt hB.1
  let E' : EuclidSubfield := euclidClosure ((K2 : Set ℝ) ∪ Set.range p3)
  have hK2_E' : K2 ≤ E' := fun x hx => subset_euclidClosure _ (Or.inl hx)
  have hp3_E' : VecIn E' p3 := fun i => subset_euclidClosure _ (Or.inr ⟨i, rfl⟩)
  have hE'_cnt : (E' : Set ℝ).Countable :=
    euclidClosure_countable (hK2_cnt.union (Set.countable_range p3))
  have hp2_notE : ¬ VecIn E p2 := fun h => hp2_notK1 (h.mono hE_K1)
  have hp3_notE : ¬ VecIn E p3 := fun h => hp3_notK2 (h.mono (hE_K1.trans hK1_K2))
  have h12 : p1 ≠ p2 := fun h => hp2_notK1 (h ▸ hp1_K1)
  have h13 : p1 ≠ p3 := fun h => hp3_notK2 (h ▸ hp1_K1.mono hK1_K2)
  have h23 : p2 ≠ p3 := fun h => hp3_notK2 (h ▸ hp2_K2)
  have hD1 : DistinctOn (insert p1 {p | VecIn F p}) (Function.update c p1 k) :=
    safe_single_extension hDist (fun h => hp1_notE (h.mono hFE))
      (fun a b haF hbF hap => htrans_hyp a b haF hbF (hp1_hyp a b (haF.mono hFE) (hFE hbF) hap))
      (fun c0 R hc0F hRF hpc => htrans_sph c0 R hc0F hRF (hp1_sph c0 R (hc0F.mono hFE)
        (hFE hRF) hpc))
      h3
  have hD2 : DistinctOn (insert p2 (insert p1 {p | VecIn F p}))
      (Function.update (Function.update c p1 k) p2 k) :=
    safe_generic_step hB
      (fun y hy => by
        rcases hy with rfl | hyF
        · exact hp1_K1
        · exact hyF.mono (hFE.trans hE_K1))
      hD1
      (fun y hy hcy => by
        rcases hy with rfl | hyF
        · exact hp1B
        · have hne : y ≠ p1 := fun h => hp1_notE (h ▸ hyF.mono hFE)
          rw [Function.update_of_ne hne] at hcy
          exact hk_ball y hyF hcy)
      (Set.mem_insert p1 _) hp1L' (Function.update_self p1 k c)
      hp2_notK1 hp2_hyp hp2_sph
  have hD3 : DistinctOn (insert p3 (insert p2 (insert p1 {p | VecIn F p})))
      (Function.update (Function.update (Function.update c p1 k) p2 k) p3 k) :=
    safe_generic_step hB
      (fun y hy => by
        rcases hy with rfl | rfl | hyF
        · exact hp2_K2
        · exact hp1_K1.mono hK1_K2
        · exact hyF.mono ((hFE.trans hE_K1).trans hK1_K2))
      hD2
      (fun y hy hcy => by
        rcases hy with rfl | rfl | hyF
        · exact hp2B
        · exact hp1B
        · have hne1 : y ≠ p1 := fun h => hp1_notE (h ▸ hyF.mono hFE)
          have hne2 : y ≠ p2 := fun h => hp2_notE (h ▸ hyF.mono hFE)
          rw [Function.update_of_ne hne2, Function.update_of_ne hne1] at hcy
          exact hk_ball y hyF hcy)
      (Set.mem_insert_of_mem p2 (Set.mem_insert p1 _)) hp1L'
      (by rw [Function.update_of_ne h12, Function.update_self])
      hp3_notK2 hp3_hyp hp3_sph
  have hset_eq : ({p | VecIn F p} ∪ {p1, p2, p3}) =
      insert p3 (insert p2 (insert p1 {p | VecIn F p})) := by
    ext q; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  exact ⟨E', p1, p2, p3, (hE_K1.trans hK1_K2).trans hK2_E', hE'_cnt,
    hp1B, hp2B, hp3B, hp1L', hp2L', hp3L',
    (hp1_K1.mono hK1_K2).mono hK2_E', hp2_K2.mono hK2_E', hp3_E',
    hp1_notE, hp2_notE, hp3_notE, h12, h13, h23, hset_eq ▸ hD3⟩

/-! ### 4. Stages and Transfinite Recursion of Length `ω₁` -/

/-- Small-ball richness invariant at a stage `(F, c)`. -/
def SmallBallRich (n : ℕ) (F : EuclidSubfield) (c : (Fin n → ℝ) → ℕ) : Prop :=
  ∀ (L : Locus n F) (B : RatBall n), L.validBall B →
    {k : ℕ | ballEnum n k = B ∧ HasThreeInLocus {p | VecIn F p} c k L}.Infinite

/-- A transfinite stage of the ball-guided Kunen construction in dimension `n`. -/
structure Stage (n : ℕ) where
  /-- The countable Euclidean subfield used at this stage. -/
  F : EuclidSubfield
  hF_cnt : (F : Set ℝ).Countable
  /-- The coloring on vectors with coordinates in the stage subfield. -/
  c : (Fin n → ℝ) → ℕ
  hBall : ∀ x : Fin n → ℝ, VecIn F x → x ∈ (ballEnum n (c x)).carrier
  hDist : DistinctOn {p | VecIn F p} c
  hRich : SmallBallRich n F c

/-- Stage extension order: `S2` extends `S1` if `S1.F ≤ S2.F` and `S2.c` agrees with `S1.c`
on `(S1.F)ⁿ`. -/
def StageExtends {n : ℕ} (S1 S2 : Stage n) : Prop :=
  S1.F ≤ S2.F ∧ ∀ x : Fin n → ℝ, VecIn S1.F x → S2.c x = S1.c x

lemma StageExtends.refl {n : ℕ} (S : Stage n) : StageExtends S S := ⟨le_rfl, fun _ _ => rfl⟩

lemma StageExtends.trans {n : ℕ} {S1 S2 S3 : Stage n}
    (h12 : StageExtends S1 S2) (h23 : StageExtends S2 S3) : StageExtends S1 S3 :=
  ⟨h12.1.trans h23.1, fun x hx => (h23.2 x (hx.mono h12.1)).trans (h12.2 x hx)⟩

/-- Helper: every countable `F` has `Nonempty (Locus n F)` when `1 ≤ n`. -/
private lemma locus_nonempty {n : ℕ} (hn : 1 ≤ n) (F : EuclidSubfield) : Nonempty (Locus n F) :=
  ⟨{ dim := n
     base := 0
     base_mem := VecIn.zero F
     basis := fun i => Pi.single i (1 : ℝ)
     basis_mem := fun i j => by
       by_cases h : j = i
       · subst h; simp [F.one_mem]
       · simp [Pi.single_eq_of_ne h, F.zero_mem]
     basis_orth := fun i j => by
       unfold dot
       by_cases hij : i = j
       · subst hij
         simp only [↓reduceIte]
         rw [Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_eq_of_ne hk])
           (fun h => (h (Finset.mem_univ _)).elim)]
         simp
       · simp only [hij, ↓reduceIte]
         refine Finset.sum_eq_zero fun k _ => ?_
         by_cases hki : k = i
         · subst hki; simp [Pi.single_eq_of_ne hij]
         · simp [Pi.single_eq_of_ne hki]
     radSq := none
     dim_pos := hn
     radSq_spec := fun _ h => by cases h }⟩

/-- Surjection `ℕ → {x : Fin n → ℝ // VecIn F x}` for countable `F`. -/
private noncomputable def enumVec {n : ℕ} (F : EuclidSubfield) (hF : (F : Set ℝ).Countable) :
    ℕ → {x : Fin n → ℝ // VecIn F x} :=
  letI : Countable F := Set.countable_coe_iff.mpr hF
  letI : Countable {x : Fin n → ℝ // VecIn F x} :=
    Function.Injective.countable (f := fun x : {x : Fin n → ℝ // VecIn F x} =>
      fun i : Fin n => (⟨x.val i, x.property i⟩ : F))
      (fun _ _ h => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i)))
  letI : Nonempty {x : Fin n → ℝ // VecIn F x} := ⟨⟨0, VecIn.zero F⟩⟩
  Classical.choose (exists_surjective_nat {x : Fin n → ℝ // VecIn F x})

private lemma enumVec_surj {n : ℕ} (F : EuclidSubfield) (hF : (F : Set ℝ).Countable) :
    Function.Surjective (enumVec (n := n) F hF) := by
  have : Countable F := Set.countable_coe_iff.mpr hF
  have : Countable {x : Fin n → ℝ // VecIn F x} :=
    Function.Injective.countable (f := fun x : {x : Fin n → ℝ // VecIn F x} =>
      fun i : Fin n => (⟨x.val i, x.property i⟩ : F))
      (fun _ _ h => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i)))
  have : Nonempty {x : Fin n → ℝ // VecIn F x} := ⟨⟨0, VecIn.zero F⟩⟩
  exact Classical.choose_spec (exists_surjective_nat {x : Fin n → ℝ // VecIn F x})

/-- Surjection `ℕ → Locus n F × RatBall n × ℕ` for countable `F` and `1 ≤ n`. -/
private noncomputable def enumTask {n : ℕ} (hn : 1 ≤ n) (F : EuclidSubfield)
    (hF : (F : Set ℝ).Countable) : ℕ → Locus n F × RatBall n × ℕ :=
  letI : Countable (Locus n F) := Locus.countable hF
  letI : Countable (RatBall n) := RatBall.countable n
  letI : Nonempty (Locus n F) := locus_nonempty hn F
  letI : Nonempty (RatBall n) := RatBall.nonempty n
  Classical.choose (exists_surjective_nat (Locus n F × RatBall n × ℕ))

private lemma enumTask_surj {n : ℕ} (hn : 1 ≤ n) (F : EuclidSubfield)
    (hF : (F : Set ℝ).Countable) :
    Function.Surjective (enumTask hn F hF) := by
  have : Countable (Locus n F) := Locus.countable hF
  have : Countable (RatBall n) := RatBall.countable n
  have : Nonempty (Locus n F) := locus_nonempty hn F
  have : Nonempty (RatBall n) := RatBall.nonempty n
  exact Classical.choose_spec (exists_surjective_nat (Locus n F × RatBall n × ℕ))

/-- Base stage `α = 0`: `F₀ = euclidClosure ∅`, colored by `ω`-dovetailing over finite `D_m`. -/
private noncomputable def baseStage (n : ℕ) (hn : 1 ≤ n) : Stage n := by
  classical
  let F0 : EuclidSubfield := euclidClosure ∅
  have hF0_cnt : (F0 : Set ℝ).Countable := euclidClosure_countable Set.countable_empty
  let State := {st : Finset (Fin n → ℝ) × ((Fin n → ℝ) → ℕ) //
    (∀ x ∈ st.1, VecIn F0 x) ∧
    (∀ x ∈ st.1, x ∈ (ballEnum n (st.2 x)).carrier) ∧
    DistinctOn (st.1 : Set (Fin n → ℝ)) st.2}
  let s0 : State := ⟨(∅, fun _ => 0), fun _ h => by simp at h, fun _ h => by simp at h,
    fun _ ha => by simp at ha⟩
  have hstep_ex : ∀ (m : ℕ) (st : State), ∃ st' : State,
      st.val.1 ⊆ st'.val.1 ∧
      (∀ y ∈ st.val.1, st'.val.2 y = st.val.2 y) ∧
      (m % 2 = 0 → (enumVec (n := n) F0 hF0_cnt (m / 2)).val ∈ st'.val.1) ∧
      (m % 2 ≠ 0 →
        let task := enumTask hn F0 hF0_cnt (m / 2)
        task.1.validBall task.2.1 →
          ∃ k : ℕ, task.2.2 ≤ k ∧ ballEnum n k = task.2.1 ∧
            HasThreeInLocus (st'.val.1 : Set (Fin n → ℝ)) st'.val.2 k task.1) := by
    intro m st
    by_cases hev : m % 2 = 0
    · let x := (enumVec (n := n) F0 hF0_cnt (m / 2)).val
      let hxF := (enumVec (n := n) F0 hF0_cnt (m / 2)).property
      by_cases hxD : x ∈ st.val.1
      · exact ⟨st, Finset.Subset.refl _, fun _ _ => rfl, fun _ => hxD, fun h => (h hev).elim⟩
      · obtain ⟨B, hxB, _⟩ := exists_ratBall_containing x zero_lt_one
        obtain ⟨k, hkB, hkNot⟩ :=
          ((ballEnum_infinite_preimage n B).sdiff (st.val.1.image st.val.2).finite_toSet).nonempty
        have hkFresh : ∀ p ∈ st.val.1, st.val.2 p ≠ k := fun p hp hEq =>
          hkNot (Finset.mem_image.mpr ⟨p, hp, hEq⟩)
        let st' : State :=
          ⟨(insert x st.val.1, Function.update st.val.2 x k),
           fun y hy => by
             rcases Finset.mem_insert.mp hy with rfl | hyD
             · exact hxF
             · exact st.property.1 y hyD,
           fun y hy => by
             rcases Finset.mem_insert.mp hy with rfl | hyD
             · change x ∈ (ballEnum n (Function.update st.val.2 x k x)).carrier
               rw [Function.update_self, hkB]; exact hxB
             · have hne : y ≠ x := fun h : y = x => hxD (h ▸ hyD)
               change y ∈ (ballEnum n (Function.update st.val.2 x k y)).carrier
               rw [Function.update_of_ne hne]; exact st.property.2.1 y hyD,
           by rw [Finset.coe_insert]; exact extend_fresh_color st.property.2.2 hkFresh⟩
        exact ⟨st', Finset.subset_insert _ _,
          fun y hy => Function.update_of_ne (fun h : y = x => hxD (h ▸ hy)) _ _,
          fun _ => Finset.mem_insert_self _ _, fun h => (h hev).elim⟩
    · let task := enumTask hn F0 hF0_cnt (m / 2)
      let L := task.1; let B := task.2.1; let j := task.2.2
      by_cases hB : L.validBall B
      · have hfin : (({k : ℕ | k < j} : Set ℕ) ∪ (st.val.1.image st.val.2 : Set ℕ)).Finite :=
          (Set.finite_lt_nat j).union (Finset.finite_toSet _)
        obtain ⟨k, hkB, hkNot⟩ := ((ballEnum_infinite_preimage n B).sdiff hfin).nonempty
        simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe, not_or, not_lt] at hkNot
        have hkFresh : ∀ p ∈ st.val.1, st.val.2 p ≠ k := fun p hp hEq =>
          hkNot.2 (Finset.mem_image.mpr ⟨p, hp, hEq⟩)
        obtain ⟨p1, p2, p3, hp1B, hp2B, hp3B, hp1L, hp2L, hp3L, hp1F, hp2F, hp3F,
          hp1D, hp2D, hp3D, h12, h13, h23, hd1, hd2, hd3⟩ :=
          L.exists_non_isosceles_triple_in_F hB.1 st.val.1
        let c' := Function.update (Function.update (Function.update st.val.2 p1 k) p2 k) p3 k
        have hc'1 : c' p1 = k := by simp [c', Function.update_of_ne h13, Function.update_of_ne h12]
        have hc'2 : c' p2 = k := by simp [c', Function.update_of_ne h23]
        have hc'3 : c' p3 = k := by simp [c']
        have hc'D : ∀ y ∈ st.val.1, c' y = st.val.2 y := fun y hy => by
          have h1 : y ≠ p1 := fun h => hp1D (h ▸ hy)
          have h2 : y ≠ p2 := fun h => hp2D (h ▸ hy)
          have h3 : y ≠ p3 := fun h => hp3D (h ▸ hy)
          simp [c', Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h1]
        let D' := insert p3 (insert p2 (insert p1 st.val.1))
        let st' : State :=
          ⟨(D', c'),
           fun y hy => by
             rcases Finset.mem_insert.mp hy with rfl | hy1
             · exact hp3F
             · rcases Finset.mem_insert.mp hy1 with rfl | hy2
               · exact hp2F
               · rcases Finset.mem_insert.mp hy2 with rfl | hyD
                 · exact hp1F
                 · exact st.property.1 y hyD,
           fun y hy => by
             change y ∈ (ballEnum n (c' y)).carrier
             rcases Finset.mem_insert.mp hy with rfl | hy1
             · rwa [hc'3, hkB]
             · rcases Finset.mem_insert.mp hy1 with rfl | hy2
               · rwa [hc'2, hkB]
               · rcases Finset.mem_insert.mp hy2 with rfl | hyD
                 · rwa [hc'1, hkB]
                 · rw [hc'D y hyD]; exact st.property.2.1 y hyD,
           by
             simp only [D', Finset.coe_insert]
             exact extend_fresh_triple st.property.2.2 hkFresh hp1D hp2D hp3D
               h12 h13 h23 hd1 hd2 hd3⟩
        refine ⟨st', fun y hy => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem hy)),
          hc'D, fun h => (hev h).elim, fun _ _ => ⟨k, hkNot.1, hkB, p1, p2, p3,
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
            Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
            Finset.mem_insert_self _ _, hp1L, hp2L, hp3L, hc'1, hc'2, hc'3, h12, h13, h23⟩⟩
      · exact ⟨st, Finset.Subset.refl _, fun _ _ => rfl, fun h => (hev h).elim,
          fun _ h => (hB h).elim⟩
  let seq : ℕ → State := Nat.rec s0 fun m prev => Classical.choose (hstep_ex m prev)
  have hseq_step : ∀ m,
      (seq m).val.1 ⊆ (seq (m + 1)).val.1 ∧
      (∀ y ∈ (seq m).val.1, (seq (m + 1)).val.2 y = (seq m).val.2 y) ∧
      (m % 2 = 0 → (enumVec (n := n) F0 hF0_cnt (m / 2)).val ∈ (seq (m + 1)).val.1) ∧
      (m % 2 ≠ 0 →
        let task := enumTask hn F0 hF0_cnt (m / 2)
        task.1.validBall task.2.1 →
          ∃ k : ℕ, task.2.2 ≤ k ∧ ballEnum n k = task.2.1 ∧
            HasThreeInLocus ((seq (m + 1)).val.1 : Set (Fin n → ℝ)) (seq (m + 1)).val.2 k task.1) :=
    fun m => Classical.choose_spec (hstep_ex m (seq m))
  have hmono : ∀ {a b}, a ≤ b → (seq a).val.1 ⊆ (seq b).val.1 ∧
      ∀ y ∈ (seq a).val.1, (seq b).val.2 y = (seq a).val.2 y := by
    intro a b hab
    induction hab with
    | refl => exact ⟨Finset.Subset.refl _, fun _ _ => rfl⟩
    | step _ ih =>
      exact ⟨ih.1.trans (hseq_step _).1, fun y hy => ((hseq_step _).2.1 y (ih.1 hy)).trans
        (ih.2 y hy)⟩
  have hcov : ∀ x : Fin n → ℝ, VecIn F0 x → ∃ m, x ∈ (seq m).val.1 := by
    intro x hxF
    obtain ⟨idx, hidx⟩ := enumVec_surj F0 hF0_cnt ⟨x, hxF⟩
    refine ⟨2 * idx + 1, ?_⟩
    have h := (hseq_step (2 * idx)).2.2.1 (by omega)
    have hdiv : (2 * idx) / 2 = idx := by omega
    rwa [hdiv, hidx] at h
  let c0 : (Fin n → ℝ) → ℕ := fun x =>
    if hx : VecIn F0 x then (seq (Classical.choose (hcov x hx))).val.2 x else 0
  have hc0_eq : ∀ m x, x ∈ (seq m).val.1 → c0 x = (seq m).val.2 x := by
    intro m x hxm
    have hxF : VecIn F0 x := (seq m).property.1 x hxm
    simp only [c0, hxF, ↓reduceDIte]
    set m0 := Classical.choose (hcov x hxF)
    have hxm0 : x ∈ (seq m0).val.1 := Classical.choose_spec (hcov x hxF)
    rcases le_total m0 m with hle | hle
    · exact ((hmono hle).2 x hxm0).symm
    · exact (hmono hle).2 x hxm
  exact
    { F := F0
      hF_cnt := hF0_cnt
      c := c0
      hBall := fun x hxF => by
        obtain ⟨m, hm⟩ := hcov x hxF
        rw [hc0_eq m x hm]
        exact (seq m).property.2.1 x hm
      hDist := fun a ha b hb u hu v hv hab hau hav hne1 hne2 hsq => by
        obtain ⟨ma, hma⟩ := hcov a ha
        obtain ⟨mb, hmb⟩ := hcov b hb
        obtain ⟨mu, hmu⟩ := hcov u hu
        obtain ⟨mv, hmv⟩ := hcov v hv
        let M := max (max ma mb) (max mu mv)
        have haM : a ∈ (seq M).val.1 := (hmono (le_trans (le_max_left _ _) (le_max_left _ _))).1 hma
        have hbM : b ∈ (seq M).val.1 :=
          (hmono (le_trans (le_max_right _ _) (le_max_left _ _))).1 hmb
        have huM : u ∈ (seq M).val.1 :=
          (hmono (le_trans (le_max_left _ _) (le_max_right _ _))).1 hmu
        have hvM : v ∈ (seq M).val.1 :=
          (hmono (le_trans (le_max_right _ _) (le_max_right _ _))).1 hmv
        rw [hc0_eq M a haM, hc0_eq M b hbM] at hab
        rw [hc0_eq M a haM, hc0_eq M u huM] at hau
        rw [hc0_eq M a haM, hc0_eq M v hvM] at hav
        exact (seq M).property.2.2 a haM b hbM u huM v hvM hab hau hav hne1 hne2 hsq
      hRich := fun L B hB => by
        rw [Set.infinite_iff_exists_gt]
        intro j
        obtain ⟨idx, hidx⟩ := enumTask_surj hn F0 hF0_cnt (L, B, j + 1)
        let m := 2 * idx + 1
        have h := (hseq_step m).2.2.2 (by omega)
        have hdiv : m / 2 = idx := by omega
        have h' : (enumTask hn F0 hF0_cnt idx).1.validBall (enumTask hn F0 hF0_cnt idx).2.1 →
            ∃ k : ℕ, (enumTask hn F0 hF0_cnt idx).2.2 ≤ k ∧
              ballEnum n k = (enumTask hn F0 hF0_cnt idx).2.1 ∧
              HasThreeInLocus ((seq (m + 1)).val.1 : Set (Fin n → ℝ)) (seq (m + 1)).val.2 k
                (enumTask hn F0 hF0_cnt idx).1 := by
          simpa [hdiv] using h
        rw [hidx] at h'
        obtain ⟨k, hjk, hkB, p1, p2, p3, hm1, hm2, hm3, hL1, hL2, hL3, hc1, hc2, hc3, h12, h13,
          h23⟩ := h' hB
        dsimp only at hjk
        exact ⟨k, ⟨hkB, p1, p2, p3, (seq (m + 1)).property.1 p1 hm1,
          (seq (m + 1)).property.1 p2 hm2, (seq (m + 1)).property.1 p3 hm3, hL1, hL2, hL3,
          (hc0_eq (m + 1) p1 hm1).trans hc1, (hc0_eq (m + 1) p2 hm2).trans hc2,
          (hc0_eq (m + 1) p3 hm3).trans hc3, h12, h13, h23⟩, by omega⟩ }

/-- Finite-step dovetailing state inside `exists_succStage`. -/
private structure SuccStepState (n : ℕ) (S : Stage n) where
  E : EuclidSubfield
  D : Finset (Fin n → ℝ)
  g : (Fin n → ℝ) → ℕ
  hFE : S.F ≤ E
  hE_cnt : (E : Set ℝ).Countable
  hD_spec : ∀ x ∈ D, VecIn E x ∧ ¬ VecIn S.F x
  hAgree : ∀ x : Fin n → ℝ, VecIn S.F x → g x = S.c x
  hBall : ∀ x ∈ D, x ∈ (ballEnum n (g x)).carrier
  hDist : DistinctOn ({p | VecIn S.F p} ∪ (D : Set (Fin n → ℝ))) g

/-- History prefix of length `m + 1` in the `ω`-dovetailing of `exists_succStage`. -/
private structure SuccHist (n : ℕ) (S : Stage n) (st0 : SuccStepState n S) (m : ℕ) where
  atStep : Fin (m + 1) → SuccStepState n S
  hzero : atStep 0 = st0
  hmono : ∀ (i j : Fin (m + 1)), i ≤ j →
    (atStep i).E ≤ (atStep j).E ∧
    (atStep i).D ⊆ (atStep j).D ∧
    ∀ y ∈ (atStep i).D, (atStep j).g y = (atStep i).g y

private lemma exists_validBall_containing {n : ℕ} {F : EuclidSubfield} (L : Locus n F)
    {x : Fin n → ℝ} (hxL : x ∈ L.carrier) :
    ∃ B : RatBall n, x ∈ B.carrier ∧ L.validBall B := by
  cases hR : L.radSq with
  | none =>
    obtain ⟨B, hxB, _⟩ := exists_ratBall_containing x zero_lt_one
    exact ⟨B, hxB, ⟨x, hxB, hxL⟩, fun _ h => by simp [hR] at h⟩
  | some R0 =>
    have hR0_pos : 0 < R0 := (L.radSq_spec R0 hR).2.1
    have hε : 0 < Real.sqrt R0 / 2 := div_pos (Real.sqrt_pos.mpr hR0_pos) two_pos
    obtain ⟨B, hxB, hBrad⟩ := exists_ratBall_containing x hε
    refine ⟨B, hxB, ⟨x, hxB, hxL⟩, fun R' hR' => ?_⟩
    rw [hR] at hR'; cases hR'
    have hpos : (0 : ℝ) < (B.rad : ℝ) := by exact_mod_cast B.rad_pos
    have hsq : (2 * (B.rad : ℝ)) ^ 2 < (Real.sqrt R0) ^ 2 :=
      sq_lt_sq' (by linarith [Real.sqrt_pos.mpr hR0_pos]) (by linarith)
    rw [Real.sq_sqrt (le_of_lt hR0_pos)] at hsq
    linarith

/-- Extend a finite dovetailing history by its next point or locus task. -/
private lemma exists_successor_step {n : ℕ} (hn : 1 ≤ n) (S : Stage n)
    (st0 : SuccStepState n S) :
    ∀ (m : ℕ) (H : SuccHist n S st0 m),
    ∃ stNew : SuccStepState n S,
      (H.atStep (Fin.last m)).E ≤ stNew.E ∧
      (H.atStep (Fin.last m)).D ⊆ stNew.D ∧
      (∀ y ∈ (H.atStep (Fin.last m)).D, stNew.g y = (H.atStep (Fin.last m)).g y) ∧
      (m % 2 = 0 →
        let p := Nat.unpair (m / 2)
        let hs : p.1 ≤ m := le_trans (Nat.unpair_left_le (m / 2)) (Nat.div_le_self m 2)
        let stS := H.atStep ⟨p.1, Nat.lt_succ_of_le hs⟩
        let x := (enumVec (n := n) stS.E stS.hE_cnt p.2).val
        VecIn S.F x ∨ x ∈ stNew.D) ∧
      (m % 2 ≠ 0 →
        let p := Nat.unpair (m / 2)
        let hs : p.1 ≤ m := le_trans (Nat.unpair_left_le (m / 2)) (Nat.div_le_self m 2)
        let stS := H.atStep ⟨p.1, Nat.lt_succ_of_le hs⟩
        let task := enumTask hn stS.E stS.hE_cnt p.2
        task.1.validBall task.2.1 →
          ∃ k : ℕ, task.2.2 ≤ k ∧ ballEnum n k = task.2.1 ∧
            HasThreeInLocus (stNew.D : Set (Fin n → ℝ)) stNew.g k task.1) := by
  classical
  intro m H
  let cur := H.atStep (Fin.last m)
  let p := Nat.unpair (m / 2)
  have hs : p.1 ≤ m := le_trans (Nat.unpair_left_le (m / 2)) (Nat.div_le_self m 2)
  let stS := H.atStep ⟨p.1, Nat.lt_succ_of_le hs⟩
  have hEs_cur : stS.E ≤ cur.E :=
    (H.hmono ⟨p.1, Nat.lt_succ_of_le hs⟩ (Fin.last m) (Fin.mk_le_mk.mpr hs)).1
  by_cases hev : m % 2 = 0
  · let x := (enumVec (n := n) stS.E stS.hE_cnt p.2).val
    have hxE : VecIn cur.E x := (enumVec (n := n) stS.E stS.hE_cnt p.2).property.mono hEs_cur
    by_cases hxF : VecIn S.F x
    · exact ⟨cur, le_rfl, Finset.Subset.refl _, fun _ _ => rfl,
        fun _ => Or.inl hxF, fun h => (h hev).elim⟩
    · by_cases hxD : x ∈ cur.D
      · exact ⟨cur, le_rfl, Finset.Subset.refl _, fun _ _ => rfl,
          fun _ => Or.inr hxD, fun h => (h hev).elim⟩
      · obtain ⟨L, hxL, hL_hyp, hL_sph⟩ := exists_minLocus S.F hxF
        obtain ⟨B, hxB, hLB⟩ := exists_validBall_containing L hxL
        obtain ⟨k, ⟨hkB, hk3⟩, hkNot⟩ :=
          ((S.hRich L B hLB).sdiff (cur.D.image cur.g).finite_toSet).nonempty
        have hD_ne : ∀ d ∈ cur.D, cur.g d ≠ k := fun d hd hEq =>
          hkNot (Finset.mem_image.mpr ⟨d, hd, hEq⟩)
        have hSA : DistinctOn ({q | VecIn S.F q} ∪ {x}) (Function.update cur.g x k) := by
          have h1 := safe_single_extension S.hDist hxF hL_hyp hL_sph hk3
          have hset : ({q | VecIn S.F q} ∪ {x}) = insert x {q | VecIn S.F q} := by
            ext q; simp [or_comm]
          rw [hset]
          intro a ha b hb u hu v hv hab hau hav hne1 hne2 hsq
          have hEqFn : ∀ q ∈ insert x {q | VecIn S.F q},
              Function.update cur.g x k q = Function.update S.c x k q := fun q hq => by
            rcases hq with rfl | hqF
            · simp
            · have hne : q ≠ x := fun h : q = x => hxF (h ▸ hqF)
              rw [Function.update_of_ne hne, Function.update_of_ne hne, cur.hAgree q hqF]
          rw [hEqFn a ha, hEqFn b hb] at hab
          rw [hEqFn a ha, hEqFn u hu] at hau
          rw [hEqFn a ha, hEqFn v hv] at hav
          exact h1 a ha b hb u hu v hv hab hau hav hne1 hne2 hsq
        have hDist' : DistinctOn ({q | VecIn S.F q} ∪ ((insert x cur.D : Finset _) : Set (Fin n
          → ℝ)))
            (Function.update cur.g x k) := by
          have hset : ({q | VecIn S.F q} ∪ ((insert x cur.D : Finset _) : Set (Fin n → ℝ))) =
              ({q | VecIn S.F q} ∪ (cur.D : Set (Fin n → ℝ))) ∪ {x} := by
            ext q; simp only [Finset.coe_insert, Set.mem_union, Set.mem_insert_iff,
              Set.mem_singleton_iff]; tauto
          rw [hset]
          exact distinctOn_union_color_disj cur.hDist hSA
            (fun a ha => by rw [Set.mem_singleton_iff.mp ha, Function.update_self])
            hD_ne
            (fun q hq => Function.update_of_ne (fun h : q = x => by
              subst h
              rcases hq with hqF | hqD
              · exact hxF hqF
              · exact hxD hqD) _ _)
        let stNew : SuccStepState n S :=
          { E := cur.E
            D := insert x cur.D
            g := Function.update cur.g x k
            hFE := cur.hFE
            hE_cnt := cur.hE_cnt
            hD_spec := fun y hy => by
              rcases Finset.mem_insert.mp hy with rfl | hyD
              · exact ⟨hxE, hxF⟩
              · exact cur.hD_spec y hyD
            hAgree := fun y hyF => by
              rw [Function.update_of_ne (fun h : y = x => hxF (h ▸ hyF))]
              exact cur.hAgree y hyF
            hBall := fun y hy => by
              rcases Finset.mem_insert.mp hy with rfl | hyD
              · simpa [hkB] using hxB
              · rw [Function.update_of_ne (fun h : y = x => hxD (h ▸ hyD))]
                exact cur.hBall y hyD
            hDist := hDist' }
        exact ⟨stNew, le_rfl, Finset.subset_insert _ _,
          fun y hy => Function.update_of_ne (fun h : y = x => hxD (h ▸ hy)) _ _,
          fun _ => Or.inr (Finset.mem_insert_self _ _), fun h => (h hev).elim⟩
  · let task := enumTask hn stS.E stS.hE_cnt p.2
    let L0 := task.1; let B := task.2.1; let j := task.2.2
    by_cases hB : L0.validBall B
    · let L' : Locus n cur.E := L0.lift hEs_cur
      have hB' : L'.validBall B := (L0.lift_validBall hEs_cur B).mpr hB
      obtain ⟨Lstar, _, hLsB, htrans_hyp, htrans_sph⟩ :=
        exists_hull_locus cur.hFE cur.hE_cnt L' hB'
      have hfin : (({k : ℕ | k < j} : Set ℕ) ∪ (cur.D.image cur.g : Set ℕ)).Finite :=
        (Set.finite_lt_nat j).union (Finset.finite_toSet _)
      obtain ⟨k, ⟨hkB, hk3⟩, hkNot⟩ := ((S.hRich Lstar B hLsB).sdiff hfin).nonempty
      simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe, not_or, not_lt] at hkNot
      have hD_ne : ∀ d ∈ cur.D, cur.g d ≠ k := fun d hd hEq =>
        hkNot.2 (Finset.mem_image.mpr ⟨d, hd, hEq⟩)
      obtain ⟨E', p1, p2, p3, hcur_E', hE'_cnt, hp1B, hp2B, hp3B, hp1L', hp2L', hp3L',
        hp1E', hp2E', hp3E', hp1nE, hp2nE, hp3nE, h12, h13, h23, hDist3⟩ :=
        exists_safe_generic_triple cur.hFE cur.hE_cnt S.hDist hB' htrans_hyp htrans_sph
          (fun y hyF hcy => by have := S.hBall y hyF; rwa [hcy, hkB] at this) hk3
      let c' := Function.update (Function.update (Function.update cur.g p1 k) p2 k) p3 k
      have hc'1 : c' p1 = k := by simp [c', Function.update_of_ne h13, Function.update_of_ne h12]
      have hc'2 : c' p2 = k := by simp [c', Function.update_of_ne h23]
      have hc'3 : c' p3 = k := by simp [c']
      have hnot_cur : ∀ y ∈ cur.D, y ≠ p1 ∧ y ≠ p2 ∧ y ≠ p3 := fun y hy =>
        ⟨fun h : y = p1 => hp1nE (h ▸ (cur.hD_spec y hy).1),
         fun h : y = p2 => hp2nE (h ▸ (cur.hD_spec y hy).1),
         fun h : y = p3 => hp3nE (h ▸ (cur.hD_spec y hy).1)⟩
      have hnot_F : ∀ y : Fin n → ℝ, VecIn S.F y → y ≠ p1 ∧ y ≠ p2 ∧ y ≠ p3 := fun y hyF =>
        ⟨fun h : y = p1 => hp1nE (h ▸ hyF.mono cur.hFE),
         fun h : y = p2 => hp2nE (h ▸ hyF.mono cur.hFE),
         fun h : y = p3 => hp3nE (h ▸ hyF.mono cur.hFE)⟩
      have hc'_agree : ∀ y ∈ ({q | VecIn S.F q} ∪ (cur.D : Set (Fin n → ℝ))),
          c' y = cur.g y := fun y hy => by
        have ⟨h1, h2, h3⟩ : y ≠ p1 ∧ y ≠ p2 ∧ y ≠ p3 := by
          rcases hy with hyF | hyD
          · exact hnot_F y hyF
          · exact hnot_cur y hyD
        simp [c', Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h1]
      have hSA : DistinctOn ({q | VecIn S.F q} ∪ {p1, p2, p3}) c' := by
        intro a ha b hb u hu v hv hab hau hav hne1 hne2 hsq
        have hEqFn : ∀ q ∈ ({q | VecIn S.F q} ∪ {p1, p2, p3}),
            c' q = Function.update (Function.update (Function.update S.c p1 k) p2 k) p3 k q := by
          intro q hq
          rcases hq with hqF | (rfl | rfl | rfl)
          · have ⟨h1, h2, h3⟩ := hnot_F q hqF
            simp [c', Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne
              h1,
              cur.hAgree q hqF]
          · simp [hc'1, Function.update_of_ne h13, Function.update_of_ne h12]
          · simp [hc'2, Function.update_of_ne h23]
          · simp [hc'3]
        rw [hEqFn a ha, hEqFn b hb] at hab
        rw [hEqFn a ha, hEqFn u hu] at hau
        rw [hEqFn a ha, hEqFn v hv] at hav
        exact hDist3 a ha b hb u hu v hv hab hau hav hne1 hne2 hsq
      let D' := insert p3 (insert p2 (insert p1 cur.D))
      have hDist' : DistinctOn ({q | VecIn S.F q} ∪ (D' : Set (Fin n → ℝ))) c' := by
        have hset : ({q | VecIn S.F q} ∪ (D' : Set (Fin n → ℝ))) =
            ({q | VecIn S.F q} ∪ (cur.D : Set (Fin n → ℝ))) ∪ {p1, p2, p3} := by
          ext q; simp only [D', Finset.coe_insert, Set.mem_union, Set.mem_insert_iff,
            Set.mem_singleton_iff]; tauto
        rw [hset]
        exact distinctOn_union_color_disj cur.hDist hSA
          (fun a ha => by
            rcases ha with rfl | rfl | rfl
            · exact hc'1
            · exact hc'2
            · exact hc'3)
          hD_ne hc'_agree
      let stNew : SuccStepState n S :=
        { E := E', D := D', g := c', hFE := cur.hFE.trans hcur_E', hE_cnt := hE'_cnt,
          hD_spec := fun y hy => by
            rcases Finset.mem_insert.mp hy with rfl | hy1
            · exact ⟨hp3E', fun h => hp3nE (h.mono cur.hFE)⟩
            · rcases Finset.mem_insert.mp hy1 with rfl | hy2
              · exact ⟨hp2E', fun h => hp2nE (h.mono cur.hFE)⟩
              · rcases Finset.mem_insert.mp hy2 with rfl | hyD
                · exact ⟨hp1E', fun h => hp1nE (h.mono cur.hFE)⟩
                · exact ⟨(cur.hD_spec y hyD).1.mono hcur_E', (cur.hD_spec y hyD).2⟩,
          hAgree := fun y hyF => (hc'_agree y (Or.inl hyF)).trans (cur.hAgree y hyF),
          hBall := fun y hy => by
            rcases Finset.mem_insert.mp hy with rfl | hy1
            · rwa [hc'3, hkB]
            · rcases Finset.mem_insert.mp hy1 with rfl | hy2
              · rwa [hc'2, hkB]
              · rcases Finset.mem_insert.mp hy2 with rfl | hyD
                · rwa [hc'1, hkB]
                · rw [hc'_agree y (Or.inr hyD)]; exact cur.hBall y hyD,
          hDist := hDist' }
      have hcar_eq : L'.carrier = L0.carrier := L0.lift_carrier hEs_cur
      refine ⟨stNew, hcur_E',
        fun y hy => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          hy)),
        fun y hy => hc'_agree y (Or.inr hy), fun h => (hev h).elim,
        fun _ _ => ⟨k, hkNot.1, hkB, p1, p2, p3,
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
          Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
          Finset.mem_insert_self _ _, hcar_eq ▸ hp1L', hcar_eq ▸ hp2L', hcar_eq ▸ hp3L',
          hc'1, hc'2, hc'3, h12, h13, h23⟩⟩
    · exact ⟨cur, le_rfl, Finset.Subset.refl _, fun _ _ => rfl,
        fun h => (hev h).elim, fun _ h => (hB h).elim⟩

/-- Successor stage `α → α + 1`: given a stage `S` and a target real `r : ℝ`, produces a stage `S'`
extending `S` with `r ∈ S'.F`. -/
private lemma exists_succStage {n : ℕ} (hn : 1 ≤ n) (S : Stage n) (r : ℝ) :
    ∃ S' : Stage n, StageExtends S S' ∧ r ∈ S'.F := by
  classical
  let E0 : EuclidSubfield := euclidClosure (insert r (S.F : Set ℝ))
  have hFE0 : S.F ≤ E0 := fun x hx => subset_euclidClosure _ (Set.mem_insert_of_mem r hx)
  have hrE0 : r ∈ E0 := subset_euclidClosure _ (Set.mem_insert r _)
  have hE0_cnt : (E0 : Set ℝ).Countable := euclidClosure_countable (S.hF_cnt.insert r)
  let st0 : SuccStepState n S :=
    { E := E0, D := ∅, g := S.c, hFE := hFE0, hE_cnt := hE0_cnt,
      hD_spec := fun _ h => by simp at h, hAgree := fun _ _ => rfl,
      hBall := fun _ h => by simp at h, hDist := by simpa using S.hDist }
  let h0 : SuccHist n S st0 0 :=
    { atStep := fun _ => st0, hzero := rfl,
      hmono := fun i j _ => by fin_cases i; fin_cases j; exact ⟨le_rfl, Finset.Subset.refl _,
        fun _ _ => rfl⟩ }
  have hnext := exists_successor_step hn S st0
  let chain : ∀ m, SuccHist n S st0 m := Nat.rec h0 fun m Hm =>
    let stNew := Classical.choose (hnext m Hm)
    have hsp := Classical.choose_spec (hnext m Hm)
    { atStep := Fin.snoc Hm.atStep stNew
      hzero := by
        rw [show (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc from rfl,
          Fin.snoc_castSucc, Hm.hzero]
      hmono := fun i j hij => by
        cases j using Fin.lastCases with
        | last =>
          cases i using Fin.lastCases with
          | last =>
            rw [Fin.snoc_last]
            exact ⟨le_rfl, Finset.Subset.refl _, fun _ _ => rfl⟩
          | cast k =>
            simp only [Fin.snoc_last, Fin.snoc_castSucc]
            have hkm := Hm.hmono k (Fin.last m) (Fin.le_last k)
            exact ⟨hkm.1.trans hsp.1, hkm.2.1.trans hsp.2.1,
              fun y hy => (hsp.2.2.1 y (hkm.2.1 hy)).trans (hkm.2.2 y hy)⟩
        | cast l =>
          cases i using Fin.lastCases with
          | last => exact (not_lt_of_ge hij (Fin.castSucc_lt_last l)).elim
          | cast k =>
            simp only [Fin.snoc_castSucc]
            exact Hm.hmono k l (Fin.castSucc_le_castSucc_iff.mp hij) }
  let seq : ℕ → SuccStepState n S := fun m => (chain m).atStep (Fin.last m)
  have hseq_succ : ∀ m, seq (m + 1) = Classical.choose (hnext m (chain m)) := fun m =>
    Fin.snoc_last (α := fun _ => SuccStepState n S) (Classical.choose (hnext m (chain m)))
      (chain m).atStep
  have hchain_agree : ∀ (m : ℕ) (i : Fin (m + 1)), (chain m).atStep i = seq i.val := by
    intro m
    induction m with
    | zero => intro i; fin_cases i; rfl
    | succ m ih =>
      intro i
      cases i using Fin.lastCases with
      | last => rfl
      | cast k =>
        change Fin.snoc (α := fun _ => SuccStepState n S) (chain m).atStep
          (Classical.choose (hnext m (chain m))) k.castSucc = seq k.val
        rw [Fin.snoc_castSucc]
        exact ih k
  have hmono : ∀ {a b}, a ≤ b →
      (seq a).E ≤ (seq b).E ∧
      (seq a).D ⊆ (seq b).D ∧
      ∀ y ∈ (seq a).D, (seq b).g y = (seq a).g y := by
    intro a b hab
    have h := (chain b).hmono ⟨a, Nat.lt_succ_of_le hab⟩ (Fin.last b) (Fin.mk_le_mk.mpr hab)
    rwa [hchain_agree b ⟨a, Nat.lt_succ_of_le hab⟩] at h
  have hdir : ∀ a b : ℕ, ∃ k : ℕ, (seq a).E ≤ (seq k).E ∧ (seq b).E ≤ (seq k).E :=
    fun a b => ⟨max a b, (hmono (le_max_left a b)).1, (hmono (le_max_right a b)).1⟩
  let F' : EuclidSubfield := euclidUnion (fun m => (seq m).E) hdir
  have hF'_cnt : (F' : Set ℝ).Countable := Set.countable_iUnion fun m => (seq m).hE_cnt
  have hFF' : S.F ≤ F' := (seq 0).hFE.trans (le_euclidUnion _ hdir 0)
  have hrF' : r ∈ F' := le_euclidUnion _ hdir 0 (by
    have h0eq : seq 0 = st0 := (chain 0).hzero
    rw [h0eq]; exact hrE0)
  have hcov : ∀ x : Fin n → ℝ, VecIn F' x → ¬ VecIn S.F x → ∃ m, x ∈ (seq m).D := by
    intro x hxF' hxNotF
    obtain ⟨s, hxs⟩ := vecIn_euclidUnion (fun m => (seq m).E) hdir hxF'
    obtain ⟨idx, hidx⟩ := enumVec_surj (seq s).E (seq s).hE_cnt ⟨x, hxs⟩
    let m := 2 * Nat.pair s idx
    refine ⟨m + 1, ?_⟩
    have hsp := (Classical.choose_spec (hnext m (chain m))).2.2.2.1 (by omega)
    rw [← hseq_succ m] at hsp
    have hdiv : m / 2 = Nat.pair s idx := by omega
    have hunp : Nat.unpair (m / 2) = (s, idx) := by rw [hdiv, Nat.unpair_pair]
    have hhs : (Nat.unpair (m / 2)).1 ≤ m := le_trans (Nat.unpair_left_le (m / 2))
      (Nat.div_le_self m 2)
    have hstS : (chain m).atStep ⟨(Nat.unpair (m / 2)).1, Nat.lt_succ_of_le hhs⟩ = seq s := by
      rw [hchain_agree m]; simp [hunp]
    have hsnd : (Nat.unpair (m / 2)).2 = idx := by rw [hunp]
    have hres : VecIn S.F x ∨ x ∈ (seq (m + 1)).D := by
      dsimp only at hsp
      revert hsp
      generalize hstS' : (chain m).atStep ⟨(Nat.unpair (m / 2)).1, Nat.lt_succ_of_le hhs⟩ = stS'
      rw [hstS] at hstS'
      subst hstS'
      rw [hsnd, hidx]
      exact id
    exact hres.resolve_left hxNotF
  let c' : (Fin n → ℝ) → ℕ := fun x =>
    if hxF : VecIn S.F x then S.c x
    else if hxF' : VecIn F' x then (seq (Classical.choose (hcov x hxF' hxF))).g x
    else 0
  have hc'_F : ∀ x, VecIn S.F x → c' x = S.c x := fun x hxF => by simp [c', hxF]
  have hc'_D : ∀ m x, x ∈ (seq m).D → c' x = (seq m).g x := by
    intro m x hxm
    have hxNotF : ¬ VecIn S.F x := ((seq m).hD_spec x hxm).2
    have hxF' : VecIn F' x := ((seq m).hD_spec x hxm).1.mono (le_euclidUnion _ hdir m)
    simp only [c', hxNotF, hxF', ↓reduceDIte]
    set m0 := Classical.choose (hcov x hxF' hxNotF)
    have hxm0 : x ∈ (seq m0).D := Classical.choose_spec (hcov x hxF' hxNotF)
    rcases le_total m0 m with hle | hle
    · exact ((hmono hle).2.2 x hxm0).symm
    · exact (hmono hle).2.2 x hxm
  refine ⟨⟨F', hF'_cnt, c', ?_, ?_, ?_⟩, ⟨hFF', hc'_F⟩, hrF'⟩
  · intro x hxF'
    by_cases hxF : VecIn S.F x
    · rw [hc'_F x hxF]; exact S.hBall x hxF
    · obtain ⟨m, hm⟩ := hcov x hxF' hxF
      rw [hc'_D m x hm]
      exact (seq m).hBall x hm
  · intro a ha b hb u hu v hv hab hau hav hne1 hne2 hsq
    have hfind : ∀ x, VecIn F' x → ∃ m, x ∈ ({q | VecIn S.F q} ∪ ((seq m).D : Set (Fin n → ℝ))) ∧
        c' x = (seq m).g x := fun x hx => by
      by_cases hxF : VecIn S.F x
      · exact ⟨0, Or.inl hxF, (hc'_F x hxF).trans ((seq 0).hAgree x hxF).symm⟩
      · obtain ⟨m, hm⟩ := hcov x hx hxF
        exact ⟨m, Or.inr hm, hc'_D m x hm⟩
    obtain ⟨ma, hma, _⟩ := hfind a ha
    obtain ⟨mb, hmb, _⟩ := hfind b hb
    obtain ⟨mu, hmu, _⟩ := hfind u hu
    obtain ⟨mv, hmv, _⟩ := hfind v hv
    set M := max (max ma mb) (max mu mv)
    have hlift : ∀ {m x}, m ≤ M → x ∈ ({q | VecIn S.F q} ∪ ((seq m).D : Set (Fin n → ℝ))) →
        x ∈ ({q | VecIn S.F q} ∪ ((seq M).D : Set (Fin n → ℝ))) ∧ c' x = (seq M).g x := by
      intro m x hmM hx
      rcases hx with hxF | hxD
      · exact ⟨Or.inl hxF, (hc'_F x hxF).trans ((seq M).hAgree x hxF).symm⟩
      · have hxM := (hmono hmM).2.1 hxD
        exact ⟨Or.inr hxM, hc'_D M x hxM⟩
    obtain ⟨haM, hcaM⟩ := hlift (le_trans (le_max_left _ _) (le_max_left _ _)) hma
    obtain ⟨hbM, hcbM⟩ := hlift (le_trans (le_max_right _ _) (le_max_left _ _)) hmb
    obtain ⟨huM, hcuM⟩ := hlift (le_trans (le_max_left _ _) (le_max_right _ _)) hmu
    obtain ⟨hvM, hcvM⟩ := hlift (le_trans (le_max_right _ _) (le_max_right _ _)) hmv
    rw [hcaM, hcbM] at hab; rw [hcaM, hcuM] at hau; rw [hcaM, hcvM] at hav
    exact (seq M).hDist a haM b hbM u huM v hvM hab hau hav hne1 hne2 hsq
  · intro L B hB
    rw [Set.infinite_iff_exists_gt]
    intro j
    obtain ⟨s, L0, hL0_car, hL0_val⟩ := locus_descends (fun m => (seq m).E) hdir L
    have hB0 : L0.validBall B := (hL0_val B).mpr hB
    obtain ⟨idx, hidx⟩ := enumTask_surj hn (seq s).E (seq s).hE_cnt (L0, B, j + 1)
    let m := 2 * Nat.pair s idx + 1
    have hsp := (Classical.choose_spec (hnext m (chain m))).2.2.2.2 (by omega)
    rw [← hseq_succ m] at hsp
    have hdiv : m / 2 = Nat.pair s idx := by omega
    have hunp : Nat.unpair (m / 2) = (s, idx) := by rw [hdiv, Nat.unpair_pair]
    have hhs : (Nat.unpair (m / 2)).1 ≤ m := le_trans (Nat.unpair_left_le (m / 2))
      (Nat.div_le_self m 2)
    have hstS : (chain m).atStep ⟨(Nat.unpair (m / 2)).1, Nat.lt_succ_of_le hhs⟩ = seq s := by
      rw [hchain_agree m]; simp [hunp]
    have hres : ∃ k : ℕ, j + 1 ≤ k ∧ ballEnum n k = B ∧
        HasThreeInLocus ((seq (m + 1)).D : Set (Fin n → ℝ)) (seq (m + 1)).g k L0 := by
      have hsnd : (Nat.unpair (m / 2)).2 = idx := by rw [hunp]
      dsimp only at hsp
      revert hsp
      generalize hstS' : (chain m).atStep ⟨(Nat.unpair (m / 2)).1, Nat.lt_succ_of_le hhs⟩ = stS'
      rw [hstS] at hstS'
      subst hstS'
      rw [hsnd, hidx]
      intro hsp
      exact hsp hB0
    obtain ⟨k, hjk, hkB, p1, p2, p3, hm1, hm2, hm3, hL1, hL2, hL3, hc1, hc2, hc3, h12, h13,
      h23⟩ := hres
    refine ⟨k, ⟨hkB, p1, p2, p3,
      ((seq (m + 1)).hD_spec p1 hm1).1.mono (le_euclidUnion _ hdir (m + 1)),
      ((seq (m + 1)).hD_spec p2 hm2).1.mono (le_euclidUnion _ hdir (m + 1)),
      ((seq (m + 1)).hD_spec p3 hm3).1.mono (le_euclidUnion _ hdir (m + 1)),
      hL0_car ▸ hL1, hL0_car ▸ hL2, hL0_car ▸ hL3,
      (hc'_D (m + 1) p1 hm1).trans hc1, (hc'_D (m + 1) p2 hm2).trans hc2,
      (hc'_D (m + 1) p3 hm3).trans hc3, h12, h13, h23⟩, by omega⟩

/-- Limit stage: union of a countable coherent chain of stages indexed by `Iio α` (`0 < α < ω₁`). -/
private lemma exists_limitStage {n : ℕ} {α : Ordinal.{0}}
    (hα_pos : 0 < α) (hα_cnt : α < Ordinal.omega 1)
    (S : ∀ β < α, Stage n)
    (hcoh : ∀ β γ (hβ : β < α) (hγ : γ < α), β ≤ γ → StageExtends (S β hβ) (S γ hγ)) :
    ∃ S_lim : Stage n, ∀ β (hβ : β < α), StageExtends (S β hβ) S_lim := by
  classical
  have : Nonempty (Set.Iio α) := ⟨⟨0, hα_pos⟩⟩
  let stages (i : Set.Iio α) : Stage n := S i.val i.property
  have hdir : ∀ i j : Set.Iio α, ∃ k : Set.Iio α,
      (stages i).F ≤ (stages k).F ∧ (stages j).F ≤ (stages k).F := fun i j =>
    ⟨⟨max i.val j.val, Set.mem_Iio.mpr (max_lt i.property j.property)⟩,
     (hcoh i.val (max i.val j.val) i.property (max_lt i.property j.property) (le_max_left _ _)).1,
     (hcoh j.val (max i.val j.val) j.property (max_lt i.property j.property) (le_max_right _ _)).1⟩
  let F_lim : EuclidSubfield := euclidUnion (fun i => (stages i).F) hdir
  have hIio_cnt : Countable (Set.Iio α) := by
    rw [← Cardinal.mk_le_aleph0_iff, Ordinal.cardinalMk_Iio, ← Cardinal.lift_aleph0.{1, 0}]
    have hlt : α.card < Cardinal.aleph 1 := by
      have h1 := (Ordinal.isInitial_omega 1).card_lt_card.mpr hα_cnt
      rwa [Ordinal.card_omega] at h1
    exact Cardinal.lift_le.mpr (Cardinal.lt_aleph_one_iff.mp hlt)
  have hF_cnt : (F_lim : Set ℝ).Countable := Set.countable_iUnion fun i => (stages i).hF_cnt
  let c_lim : (Fin n → ℝ) → ℕ := fun x =>
    if hx : VecIn F_lim x then
      let i := Classical.choose (vecIn_euclidUnion (fun i => (stages i).F) hdir hx)
      (stages i).c x
    else 0
  have hc_eq : ∀ (i : Set.Iio α) (x : Fin n → ℝ), VecIn (stages i).F x →
      c_lim x = (stages i).c x := by
    intro i x hxi
    have hx_lim : VecIn F_lim x := hxi.mono (le_euclidUnion _ hdir i)
    simp only [c_lim, hx_lim, ↓reduceDIte]
    set j := Classical.choose (vecIn_euclidUnion (fun i => (stages i).F) hdir hx_lim)
    have hxj : VecIn (stages j).F x :=
      Classical.choose_spec (vecIn_euclidUnion (fun i => (stages i).F) hdir hx_lim)
    rcases le_total j.val i.val with hji | hij
    · exact ((hcoh j.val i.val j.property i.property hji).2 x hxj).symm
    · exact (hcoh i.val j.val i.property j.property hij).2 x hxi
  let S_lim : Stage n :=
    { F := F_lim
      hF_cnt := hF_cnt
      c := c_lim
      hBall := fun x hx => by
        obtain ⟨i, hxi⟩ := vecIn_euclidUnion (fun i => (stages i).F) hdir hx
        rw [hc_eq i x hxi]
        exact (stages i).hBall x hxi
      hDist := fun a ha b hb u hu v hv hab hau hav hne1 hne2 hsq => by
        obtain ⟨ia, ha'⟩ := vecIn_euclidUnion (fun i => (stages i).F) hdir ha
        obtain ⟨ib, hb'⟩ := vecIn_euclidUnion (fun i => (stages i).F) hdir hb
        obtain ⟨iu, hu'⟩ := vecIn_euclidUnion (fun i => (stages i).F) hdir hu
        obtain ⟨iv, hv'⟩ := vecIn_euclidUnion (fun i => (stages i).F) hdir hv
        let M : Set.Iio α := ⟨max (max ia.val ib.val) (max iu.val iv.val),
          Set.mem_Iio.mpr
            (max_lt (max_lt ia.property ib.property) (max_lt iu.property iv.property))⟩
        have haM : VecIn (stages M).F a :=
          ha'.mono (hcoh ia.val M.val ia.property M.property
            (le_trans (le_max_left _ _) (le_max_left _ _))).1
        have hbM : VecIn (stages M).F b :=
          hb'.mono (hcoh ib.val M.val ib.property M.property
            (le_trans (le_max_right _ _) (le_max_left _ _))).1
        have huM : VecIn (stages M).F u :=
          hu'.mono (hcoh iu.val M.val iu.property M.property
            (le_trans (le_max_left _ _) (le_max_right _ _))).1
        have hvM : VecIn (stages M).F v :=
          hv'.mono (hcoh iv.val M.val iv.property M.property
            (le_trans (le_max_right _ _) (le_max_right _ _))).1
        rw [hc_eq M a haM, hc_eq M b hbM] at hab
        rw [hc_eq M a haM, hc_eq M u huM] at hau
        rw [hc_eq M a haM, hc_eq M v hvM] at hav
        exact (stages M).hDist a haM b hbM u huM v hvM hab hau hav hne1 hne2 hsq
      hRich := fun L B hB => by
        obtain ⟨i, L0, hL0_car, hL0_val⟩ := locus_descends (fun i => (stages i).F) hdir L
        have hinf := (stages i).hRich L0 B ((hL0_val B).mpr hB)
        refine hinf.mono fun k hk => ?_
        rcases hk with ⟨hkB, p1, p2, p3, hp1, hp2, hp3, hL1, hL2, hL3, hc1, hc2, hc3, h12, h13, h23⟩
        exact ⟨hkB, p1, p2, p3,
          hp1.mono (le_euclidUnion _ hdir i), hp2.mono (le_euclidUnion _ hdir i),
          hp3.mono (le_euclidUnion _ hdir i),
          hL0_car ▸ hL1, hL0_car ▸ hL2, hL0_car ▸ hL3,
          (hc_eq i p1 hp1).trans hc1, (hc_eq i p2 hp2).trans hc2, (hc_eq i p3 hp3).trans hc3,
          h12, h13, h23⟩ }
  exact ⟨S_lim, fun β hβ => ⟨le_euclidUnion _ hdir ⟨β, hβ⟩, fun x hxβ => hc_eq ⟨β, hβ⟩ x hxβ⟩⟩

/-- **Main Sufficiency Theorem (Kunen 1987)**: under `CH`, every `ℝⁿ` (`n ≥ 1`) admits a
countable coloring with all pairwise Euclidean distances distinct in each color class. -/
theorem CH_imp_erdos1127Dim {n : ℕ} (hn : 1 ≤ n) (hCH : ContinuumHypothesis) : Erdos1127Dim n := by
  classical
  have hcard : #(Set.Iio (Ordinal.omega (1 : Ordinal.{0}))) = #(ULift.{1, 0} ℝ) := by
    rw [Ordinal.cardinalMk_Iio, Ordinal.card_omega, Cardinal.mk_uLift, Cardinal.mk_real, hCH]
  obtain ⟨eR0⟩ := Cardinal.eq.mp hcard
  let eR : Set.Iio (Ordinal.omega (1 : Ordinal.{0})) ≃ ℝ := eR0.trans Equiv.ulift
  let enumR : Ordinal.{0} → ℝ := fun α => if h : α < Ordinal.omega 1 then eR ⟨α, h⟩ else 0
  let succFn : Stage n → ℝ → Stage n := fun S r => Classical.choose (exists_succStage hn S r)
  have hsuccFn : ∀ S r, StageExtends S (succFn S r) ∧ r ∈ (succFn S r).F :=
    fun S r => Classical.choose_spec (exists_succStage hn S r)
  let S : Ordinal.{0} → Stage n :=
    WellFounded.fix Ordinal.lt_wf fun α rec =>
      if hα0 : α = 0 then baseStage n hn
      else if hsucc : ∃ β, α = Order.succ β then
        let β := Classical.choose hsucc
        have hβα : β < α := by rw [Classical.choose_spec hsucc]; exact Order.lt_succ β
        succFn (rec β hβα) (enumR β)
      else if hcnt : α < Ordinal.omega 1 then
        if hcoh : ∀ β γ (hβ : β < α) (hγ : γ < α), β ≤ γ → StageExtends (rec β hβ) (rec γ hγ) then
          Classical.choose (exists_limitStage (pos_iff_ne_zero.mpr hα0) hcnt rec hcoh)
        else baseStage n hn
      else baseStage n hn
  have hS_succ : ∀ β : Ordinal.{0}, S (Order.succ β) = succFn (S β) (enumR β) := by
    intro β
    dsimp only [S]
    rw [WellFounded.fix_eq]
    have hne0 : Order.succ β ≠ 0 := ne_of_gt (lt_of_le_of_lt bot_le (Order.lt_succ β))
    have hex : ∃ γ, Order.succ β = Order.succ γ := ⟨β, rfl⟩
    simp only [hne0, hex, ↓reduceDIte]
    have hch : Classical.choose hex = β := Order.succ_injective (Classical.choose_spec hex).symm
    congr 1
    · rw [hch]
    · rw [hch]
  have hcoh_all : ∀ α : Ordinal.{0}, α < Ordinal.omega 1 →
      ∀ β : Ordinal.{0}, β ≤ α → StageExtends (S β) (S α) := by
    intro α
    induction α using Ordinal.lt_wf.induction with
    | ind α ih =>
      intro hα_cnt β hβα
      rcases eq_or_lt_of_le hβα with rfl | hβ_lt
      · exact StageExtends.refl _
      · by_cases hα0 : α = 0
        · subst hα0; exact (not_lt_bot hβ_lt).elim
        · by_cases hsucc : ∃ γ, α = Order.succ γ
          · rcases hsucc with ⟨γ, rfl⟩
            have hγ_lt : γ < Order.succ γ := Order.lt_succ γ
            have hβ_le_γ : β ≤ γ := Order.le_of_lt_succ hβ_lt
            have h1 := ih γ hγ_lt (lt_trans hγ_lt hα_cnt) β hβ_le_γ
            rw [hS_succ γ]
            exact h1.trans (hsuccFn (S γ) (enumR γ)).1
          · have hcoh_lt : ∀ γ δ (hγ : γ < α) (hδ : δ < α), γ ≤ δ → StageExtends (S γ) (S δ) :=
              fun γ δ _ hδ hγδ => ih δ hδ (lt_trans hδ hα_cnt) γ hγδ
            have hS_lim : S α = Classical.choose
                (exists_limitStage (pos_iff_ne_zero.mpr hα0) hα_cnt (fun γ _ => S γ) hcoh_lt) := by
              conv_lhs => dsimp only [S]; rw [WellFounded.fix_eq]
              simp only [hα0, hsucc, hα_cnt, ↓reduceDIte]
              split_ifs with h
              · rfl
              · exact (h hcoh_lt).elim
            rw [hS_lim]
            exact Classical.choose_spec
              (exists_limitStage (pos_iff_ne_zero.mpr hα0) hα_cnt (fun γ _ => S γ) hcoh_lt) β hβ_lt
  have hR_cov : ∀ r : ℝ, ∃ α < Ordinal.omega 1, r ∈ (S α).F := by
    intro r
    let i := eR.symm r
    have hi_succ : Order.succ i.val < Ordinal.omega 1 :=
      (Cardinal.isSuccLimit_omega 1).succ_lt i.property
    refine ⟨Order.succ i.val, hi_succ, ?_⟩
    rw [hS_succ i.val]
    have heq : enumR i.val = r := by
      have hi2 : i.val < Ordinal.omega 1 := i.property
      simp only [enumR, hi2, ↓reduceDIte]
      exact eR.apply_symm_apply r
    rw [← heq]
    exact (hsuccFn (S i.val) (enumR i.val)).2
  have hVec_cov : ∀ x : Fin n → ℝ, ∃ α < Ordinal.omega 1, VecIn (S α).F x := by
    intro x
    let αOf : Fin n → Ordinal.{0} := fun i => Classical.choose (hR_cov (x i))
    have hαOf_lt : ∀ i, αOf i < Ordinal.omega 1 := fun i => (Classical.choose_spec (hR_cov (x i))).1
    have hαOf_mem : ∀ i, x i ∈ (S (αOf i)).F := fun i => (Classical.choose_spec (hR_cov (x i))).2
    have hsup : ∃ α < Ordinal.omega 1, ∀ i : Fin n, αOf i ≤ α := by
      refine ⟨Finset.univ.sup αOf, ?_, fun i => Finset.le_sup (Finset.mem_univ i)⟩
      have hω1_pos : (0 : Ordinal.{0}) < Ordinal.omega 1 := (Cardinal.isSuccLimit_omega 1).bot_lt
      rw [Finset.sup_lt_iff hω1_pos]
      intro i _; exact hαOf_lt i
    rcases hsup with ⟨α, hα_lt, hα_ge⟩
    exact ⟨α, hα_lt, fun i => (hcoh_all α hα_lt (αOf i) (hα_ge i)).1 (hαOf_mem i)⟩
  -- Define global coloring `cGlobal : EuclideanSpace ℝ (Fin n) → ℕ`:
  let cVec : (Fin n → ℝ) → ℕ := fun x => (S (Classical.choose (hVec_cov x))).c x
  have hcVec_eq : ∀ {α : Ordinal.{0}} (hα : α < Ordinal.omega 1) (x : Fin n → ℝ),
      VecIn (S α).F x → cVec x = (S α).c x := by
    intro α hα x hx
    set β := Classical.choose (hVec_cov x)
    have hβ_lt : β < Ordinal.omega 1 := (Classical.choose_spec (hVec_cov x)).1
    have hxβ : VecIn (S β).F x := (Classical.choose_spec (hVec_cov x)).2
    rcases le_total β α with hβα | hαβ
    · exact ((hcoh_all α hα β hβα).2 x hxβ).symm
    · exact (hcoh_all β hβ_lt α hαβ).2 x hx
  refine ⟨fun x => cVec x.ofLp, fun k x hx y hy u hu v hv hxy huv hdist => ?_⟩
  have hsq : sqDist x.ofLp y.ofLp = sqDist u.ofLp v.ofLp :=
    (euclidean_dist_eq_iff_sqDist_eq x y u v).mp hdist
  obtain ⟨αx, hαx, hx'⟩ := hVec_cov x.ofLp
  obtain ⟨αy, hαy, hy'⟩ := hVec_cov y.ofLp
  obtain ⟨αu, hαu, hu'⟩ := hVec_cov u.ofLp
  obtain ⟨αv, hαv, hv'⟩ := hVec_cov v.ofLp
  set M := max (max αx αy) (max αu αv)
  have hM_lt : M < Ordinal.omega 1 := max_lt (max_lt hαx hαy) (max_lt hαu hαv)
  have hxM : VecIn (S M).F x.ofLp :=
    hx'.mono (hcoh_all M hM_lt αx (le_trans (le_max_left _ _) (le_max_left _ _))).1
  have hyM : VecIn (S M).F y.ofLp :=
    hy'.mono (hcoh_all M hM_lt αy (le_trans (le_max_right _ _) (le_max_left _ _))).1
  have huM : VecIn (S M).F u.ofLp :=
    hu'.mono (hcoh_all M hM_lt αu (le_trans (le_max_left _ _) (le_max_right _ _))).1
  have hvM : VecIn (S M).F v.ofLp :=
    hv'.mono (hcoh_all M hM_lt αv (le_trans (le_max_right _ _) (le_max_right _ _))).1
  have hcx : (S M).c x.ofLp = k := (hcVec_eq hM_lt x.ofLp hxM).symm.trans hx
  have hcy : (S M).c y.ofLp = k := (hcVec_eq hM_lt y.ofLp hyM).symm.trans hy
  have hcu : (S M).c u.ofLp = k := (hcVec_eq hM_lt u.ofLp huM).symm.trans hu
  have hcv : (S M).c v.ofLp = k := (hcVec_eq hM_lt v.ofLp hvM).symm.trans hv
  have hres := (S M).hDist x.ofLp hxM y.ofLp hyM u.ofLp huM v.ofLp hvM
    (hcx.trans hcy.symm) (hcx.trans hcu.symm) (hcx.trans hcv.symm)
    (fun h => hxy (WithLp.ofLp_injective 2 h))
    (fun h => huv (WithLp.ofLp_injective 2 h)) hsq
  rcases hres with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨WithLp.ofLp_injective 2 h1, WithLp.ofLp_injective 2 h2⟩
  · exact Or.inr ⟨WithLp.ofLp_injective 2 h1, WithLp.ofLp_injective 2 h2⟩

/-- For each positive dimension, Kunen's all-dimensional construction and Davies's
one-dimensional converse give equivalence with CH. -/
theorem erdos1127Dim_iff_CH {n : ℕ} (hn : 1 ≤ n) : Erdos1127Dim n ↔ ContinuumHypothesis :=
  ⟨erdos1127Dim_imp_CH hn, CH_imp_erdos1127Dim hn⟩

/-- The distinct-distance coloring equivalence with CH on the line. The forward implication
is Davies's Theorem 2. Under CH, Erdős and Kakutani's rationally independent partition of the
nonzero reals gives a distinct-distance partition after adding zero as a singleton. The
sufficiency proof here specializes the all-dimensional construction. -/
theorem erdos1127_dim1_iff_CH : Erdos1127Dim 1 ↔ ContinuumHypothesis :=
  erdos1127Dim_iff_CH le_rfl

/-- The planar equivalence with CH. Davies proved sufficiency in Theorem 1 and necessity
already on the line in Theorem 2. -/
theorem erdos1127_dim2_iff_CH : Erdos1127Dim 2 ↔ ContinuumHypothesis :=
  erdos1127Dim_iff_CH (by omega)

/-- The distinct-distance coloring statement for all positive dimensions is equivalent to CH.
Kunen (1987) proved sufficiency in all dimensions. Davies (1972, Theorem 2) proved necessity
already on the line. -/
theorem erdos1127_iff_CH : Erdos1127Statement ↔ ContinuumHypothesis :=
  ⟨fun h => erdos1127Dim_one_imp_CH (h 1 le_rfl), fun hCH _ hn => CH_imp_erdos1127Dim hn hCH⟩

end KunenSufficiency

end Erdos1127
