/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P82.Def
public import LeanPool.Dart.Proofs.RingProperties.P88.Def

/-!
# Bass's example, extended by one limit row

Fix a field `k` (here `ℚ`) and let `ι = ℕ ∪ {ω}` be the ordinal `ω + 1` (`WithTop ℕ`).  Let
`V = ι →₀ k` and let `J ⊆ End k V` be the set of "strictly lower triangular matrices with finitely
many nonzero columns": endomorphisms `f` such that `f (δ q)` is supported on indices `> q`, and
`f (δ q) = 0` for all `q` beyond some natural number.  `J` is spanned by the matrix units
`e p q = (δ q ↦ δ p)` with `q < p`, and `R = k · 1 ⊕ J` is a local ring with `J(R) = J`.

Taking `ι = ℕ` gives Bass's classical example of a one-sided perfect ring (Lam, *A First Course in
Noncommutative Rings*, Example (23.22), pp. 345–346).  The extra "limit" index `ω` is what makes
this ring interesting here: the elements `αₙ = e ω n` satisfy `αₙ = αₙ₊₁ * e (n+1) n`, so

  `α₀ R ⊊ α₁ R ⊊ α₂ R ⊊ ⋯`

is a strictly ascending chain of principal **right** ideals, while `J` is still left T-nilpotent
(index-order products `f₀ f₁ ⋯ fₙ` vanish, because the column index strictly drops at each step and
the first factor only has columns below some natural number).  So `R` is **left perfect** yet fails
ACC on principal right ideals — so the side codes in DART `LOG_000162` are load-bearing.  See
`DartLean/Slop/RingTheorems/T162.lean`.
-/

@[expose] public section



namespace DartLean

namespace BassOmega

/-- The index set `ω + 1 = ℕ ∪ {ω}`; `⊤` plays the role of the limit index `ω`. -/
abbrev Ix : Type := WithTop ℕ

/-- The underlying vector space: finitely supported functions on `ω + 1`. -/
abbrev V : Type := Ix →₀ ℚ

/-- The basis vector at index `q`. -/
noncomputable def δ (q : Ix) : V := Finsupp.single q 1

@[simp] theorem δ_apply (q p : Ix) : δ q p = if q = p then 1 else 0 := by
  simp [δ, Finsupp.single_apply, eq_comm]

theorem δ_ne_zero (q : Ix) : δ q ≠ 0 := by
  intro h
  have : δ q q = 0 := by rw [h]; rfl
  simp at this

/-- Every endomorphism is determined by its values on the `δ q`, and acts by finite sums. -/
theorem apply_eq_sum (f : Module.End ℚ V) (v : V) :
    f v = v.sum (fun p c => c • f (δ p)) := by
  conv_lhs => rw [show v = v.sum (fun p c => c • δ p) by
    simp [δ, Finsupp.smul_single, Finsupp.sum_single]]
  rw [Finsupp.sum, Finsupp.sum, map_sum]
  simp

theorem End_ext {f g : Module.End ℚ V} (h : ∀ q, f (δ q) = g (δ q)) : f = g := by
  refine LinearMap.ext fun v => ?_
  rw [apply_eq_sum f v, apply_eq_sum g v]
  exact Finsupp.sum_congr fun p _ => by rw [h p]

/-- An index in the support of a finite sum `∑ c r • F r` lies in the support of some `F r`. -/
theorem exists_mem_support_of_mem_sum {w : V} {p : Ix} (F : Ix → V)
    (hp : p ∈ (w.sum fun r c => c • F r).support) : ∃ r ∈ w.support, p ∈ (F r).support := by
  by_contra hcon
  push Not at hcon
  refine (Finsupp.mem_support_iff.mp hp) ?_
  rw [Finsupp.sum_apply]
  refine Finset.sum_eq_zero fun r hr => ?_
  have hz : (F r) p = 0 := by
    by_contra h
    exact (hcon r hr) (Finsupp.mem_support_iff.mpr h)
  simp [smul_apply, hz]

/-- `AtLeast n v` says every index in the support of `v` is `≥ n`. -/
def AtLeast (n : ℕ) (v : V) : Prop := ∀ p ∈ v.support, (n : Ix) ≤ p

theorem atLeast_zero (v : V) : AtLeast 0 v := fun p _ => by
  simp

/-- **Strictly lower triangular with bounded column support.** -/
structure Lower (f : Module.End ℚ V) : Prop where
  /-- `f (δ q)` is supported strictly above `q`. -/
  tri : ∀ q, ∀ p ∈ (f (δ q)).support, q < p
  /-- All columns beyond some natural number are killed. -/
  bdd : ∃ m : ℕ, ∀ q : Ix, (m : Ix) < q → f (δ q) = 0

theorem Lower.zero : Lower 0 := ⟨by simp, ⟨0, by simp⟩⟩

theorem Lower.add {f g : Module.End ℚ V} (hf : Lower f) (hg : Lower g) : Lower (f + g) := by
  obtain ⟨mf, hmf⟩ := hf.bdd
  obtain ⟨mg, hmg⟩ := hg.bdd
  refine ⟨fun q p hp => ?_, ⟨max mf mg, fun q hq => ?_⟩⟩
  · have hp' : p ∈ (f (δ q)).support ∪ (g (δ q)).support := by
      have hadd : ((f + g) (δ q)) = f (δ q) + g (δ q) := rfl
      rw [hadd] at hp
      exact Finsupp.support_add hp
    rcases Finset.mem_union.mp hp' with h | h
    · exact hf.tri q p h
    · exact hg.tri q p h
  · have h1 : f (δ q) = 0 := hmf q (lt_of_le_of_lt (by exact_mod_cast le_max_left mf mg) hq)
    have h2 : g (δ q) = 0 := hmg q (lt_of_le_of_lt (by exact_mod_cast le_max_right mf mg) hq)
    change f (δ q) + g (δ q) = 0
    rw [h1, h2, add_zero]

theorem Lower.neg {f : Module.End ℚ V} (hf : Lower f) : Lower (-f) := by
  obtain ⟨m, hm⟩ := hf.bdd
  refine ⟨fun q p hp => hf.tri q p ?_, ⟨m, fun q hq => ?_⟩⟩
  · have hneg : ((-f) (δ q)) = -(f (δ q)) := rfl
    rw [hneg, Finsupp.support_neg] at hp
    exact hp
  · change -(f (δ q)) = 0
    rw [hm q hq, neg_zero]

theorem Lower.smul (c : ℚ) {f : Module.End ℚ V} (hf : Lower f) : Lower (c • f) := by
  obtain ⟨m, hm⟩ := hf.bdd
  refine ⟨fun q p hp => hf.tri q p ?_, ⟨m, fun q hq => ?_⟩⟩
  · have hs : ((c • f) (δ q)) = c • (f (δ q)) := rfl
    rw [hs] at hp
    exact Finsupp.support_smul hp
  · change c • (f (δ q)) = 0
    rw [hm q hq, smul_zero]

/-- The order fact behind "a lower triangular map raises levels": `n ≤ r < p` in `ω + 1`
forces `n + 1 ≤ p`. -/
theorem succ_le_of_le_of_lt {n : ℕ} {r p : Ix} (h1 : (n : Ix) ≤ r) (h2 : r < p) :
    ((n + 1 : ℕ) : Ix) ≤ p := by
  induction r using WithTop.recTopCoe with
  | top => exact absurd h2 (not_lt_of_ge le_top)
  | coe j =>
    induction p using WithTop.recTopCoe with
    | top => exact le_top
    | coe i =>
      have hnj : n ≤ j := WithTop.coe_le_coe.mp h1
      have hji : j < i := WithTop.coe_lt_coe.mp h2
      exact WithTop.coe_le_coe.mpr (Nat.succ_le_of_lt (lt_of_le_of_lt hnj hji))

/-- A lower-triangular map raises the level of every vector by at least one. -/
theorem Lower.atLeast_apply {f : Module.End ℚ V} (hf : Lower f) {n : ℕ} {v : V}
    (hv : AtLeast n v) : AtLeast (n + 1) (f v) := by
  intro p hp
  rw [apply_eq_sum f v] at hp
  obtain ⟨r, hr, hpr⟩ := exists_mem_support_of_mem_sum (fun r => f (δ r)) hp
  exact succ_le_of_le_of_lt (hv r hr) (hf.tri r p hpr)

/-- Beyond its column bound, a lower-triangular map kills everything. -/
theorem Lower.apply_eq_zero {f : Module.End ℚ V} {m : ℕ}
    (hm : ∀ q : Ix, (m : Ix) < q → f (δ q) = 0) {v : V} (hv : AtLeast (m + 1) v) : f v = 0 := by
  rw [apply_eq_sum f v]
  refine Finset.sum_eq_zero fun r hr => ?_
  have hlt : (m : Ix) < r := by
    refine lt_of_lt_of_le ?_ (hv r hr)
    exact_mod_cast Nat.lt_succ_self m
  simp [hm r hlt]

theorem Lower.mul {f g : Module.End ℚ V} (hf : Lower f) (hg : Lower g) : Lower (f * g) := by
  obtain ⟨mg, hmg⟩ := hg.bdd
  refine ⟨fun q p hp => ?_, ⟨mg, fun q hq => ?_⟩⟩
  · rw [mul_apply_eq_comp, apply_eq_sum f (g (δ q))] at hp
    obtain ⟨r, hr, hpr⟩ := exists_mem_support_of_mem_sum (fun r => f (δ r)) hp
    exact lt_trans (hg.tri q r hr) (hf.tri r p hpr)
  · rw [mul_apply_eq_comp, hmg q hq, map_zero]


/-! ### Matrix units -/

/-- The matrix unit `e p q : δ q ↦ δ p`, zero on the other basis vectors. -/
noncomputable def mUnit (p q : Ix) : Module.End ℚ V :=
  Finsupp.lsingle p ∘ₗ FunLike.evalLinearMap ℚ (Ix →₀ ℚ) q

theorem mUnit_apply (p q : Ix) (v : V) : mUnit p q v = Finsupp.single p (v q) := rfl

@[simp] theorem mUnit_δ (p q r : Ix) : mUnit p q (δ r) = if q = r then δ p else 0 := by
  rw [mUnit_apply, δ_apply]
  by_cases h : q = r
  · subst h
    simp [δ]
  · rw [ite_eq_right (fun hh => h hh.symm), ite_eq_right h, Finsupp.single_zero]

@[simp] theorem δ_support (q : Ix) : (δ q).support = {q} := by simp [δ]

theorem lower_mUnit {p : Ix} {q : ℕ} (h : (q : Ix) < p) : Lower (mUnit p q) := by
  constructor
  · intro r s hs
    rw [mUnit_δ] at hs
    by_cases hqr : (q : Ix) = r
    · rw [ite_eq_left hqr] at hs
      have hsp : s = p := by
        rw [δ_support] at hs
        exact Finset.mem_singleton.mp hs
      rw [← hqr, hsp]
      exact h
    · rw [ite_eq_right hqr] at hs
      simp at hs
  · refine ⟨q, fun r hr => ?_⟩
    rw [mUnit_δ, ite_eq_right (fun hc => absurd hr (by rw [hc]; exact lt_irrefl r))]

/-- `e ω (n+1) * e (n+1) n = e ω n`. -/
theorem mUnit_mul_mUnit (p q r : Ix) : mUnit p q * mUnit q r = mUnit p r := by
  refine End_ext fun s => ?_
  rw [mul_apply_eq_comp, mUnit_δ, mUnit_δ]
  split
  · rw [mUnit_δ, ite_eq_left rfl]
  · rw [map_zero]

/-! ### The ring `R = ℚ · 1 ⊕ J` -/

theorem lower_mul_left {r : Module.End ℚ V} {c : ℚ} (hr : Lower (r - c • 1))
    {x : Module.End ℚ V} (hx : Lower x) : Lower (r * x) := by
  have : r * x = (r - c • 1) * x + c • x := by
    rw [sub_mul, smul_mul_assoc, one_mul]
    abel
  rw [this]
  exact (hr.mul hx).add (hx.smul c)

theorem lower_mul_right {r : Module.End ℚ V} {c : ℚ} (hr : Lower (r - c • 1))
    {x : Module.End ℚ V} (hx : Lower x) : Lower (x * r) := by
  have : x * r = x * (r - c • 1) + c • x := by
    rw [mul_sub, mul_smul_comm, mul_one]
    abel
  rw [this]
  exact (hx.mul hr).add (hx.smul c)

theorem mul_expand (a b : Module.End ℚ V) (c d : ℚ) :
    (a + c • 1) * (b + d • 1) - (c * d) • 1 = a * b + d • a + c • b := by
  rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    smul_mul_assoc, one_mul, smul_smul]
  abel

/-- The ring `R = ℚ · 1 ⊕ J` of the example. -/
def BassR : Subring (Module.End ℚ V) where
  carrier := {f | ∃ c : ℚ, Lower (f - c • 1)}
  zero_mem' := ⟨0, by simpa using Lower.zero⟩
  one_mem' := ⟨1, by simpa using Lower.zero⟩
  add_mem' := fun {f g} ⟨c, hc⟩ ⟨d, hd⟩ => ⟨c + d, by
    have : f + g - (c + d) • 1 = (f - c • 1) + (g - d • 1) := by rw [add_smul]; abel
    rw [this]; exact hc.add hd⟩
  neg_mem' := fun {f} ⟨c, hc⟩ => ⟨-c, by
    have h : -f - (-c) • 1 = -(f - c • 1) := by module
    rw [h]; exact hc.neg⟩
  mul_mem' := fun {f g} ⟨c, hc⟩ ⟨d, hd⟩ => ⟨c * d, by
    have hfe : f = (f - c • 1) + c • 1 := by abel
    have hge : g = (g - d • 1) + d • 1 := by abel
    rw [show f * g - (c * d) • 1
        = ((f - c • 1) + c • 1) * ((g - d • 1) + d • 1) - (c * d) • 1 from by
      rw [← hfe, ← hge], mul_expand]
    exact ((hc.mul hd).add (hc.smul d)).add (hd.smul c)⟩

theorem mem_BassR_iff {f : Module.End ℚ V} : f ∈ BassR ↔ ∃ c : ℚ, Lower (f - c • 1) := Iff.rfl

theorem lower_mem_BassR {f : Module.End ℚ V} (hf : Lower f) : f ∈ BassR :=
  ⟨0, by simpa using hf⟩

/-- The ideal `J = J(R)` of the example. -/
def BassJ : Ideal ↥BassR where
  carrier := {x | Lower (x : Module.End ℚ V)}
  add_mem' := fun hx hy => Lower.add hx hy
  zero_mem' := Lower.zero
  smul_mem' := fun r x hx => by
    obtain ⟨c, hc⟩ := r.property
    exact lower_mul_left hc hx

theorem mem_BassJ_iff {x : ↥BassR} : x ∈ BassJ ↔ Lower (x : Module.End ℚ V) := Iff.rfl

instance : (BassJ).IsTwoSided :=
  ⟨fun {a} b ha => by
    obtain ⟨c, hc⟩ := b.property
    exact lower_mul_right hc ha⟩

/-! ### `J` is left T-nilpotent -/

theorem atLeast_prod (g : ℕ → Module.End ℚ V) (hg : ∀ i, Lower (g i)) (n : ℕ) (v : V) :
    AtLeast n ((List.ofFn fun i : Fin n => g i).prod v) := by
  induction n generalizing g with
  | zero => simpa using atLeast_zero v
  | succ n ih =>
    have hsplit : (List.ofFn fun i : Fin (n + 1) => g i)
        = g 0 :: List.ofFn (fun i : Fin n => g (i + 1)) := by
      rw [List.ofFn_succ]
      simp
    rw [hsplit, List.prod_cons, mul_apply_eq_comp]
    exact (hg 0).atLeast_apply (ih (fun i => g (i + 1)) (fun i => hg (i + 1)))

/-- Index-order products of lower-triangular maps eventually vanish. -/
theorem lower_prod_eq_zero (g : ℕ → Module.End ℚ V) (hg : ∀ i, Lower (g i)) :
    ∃ n : ℕ, (List.ofFn fun i : Fin (n + 1) => g i).prod = 0 := by
  obtain ⟨m, hm⟩ := (hg 0).bdd
  refine ⟨m + 1, LinearMap.ext fun v => ?_⟩
  have hsplit : (List.ofFn fun i : Fin (m + 1 + 1) => g i)
      = g 0 :: List.ofFn (fun i : Fin (m + 1) => g (i + 1)) := by
    rw [List.ofFn_succ]
    simp
  rw [hsplit, List.prod_cons, mul_apply_eq_comp]
  refine Lower.apply_eq_zero hm ?_
  exact atLeast_prod (fun i => g (i + 1)) (fun i => hg (i + 1)) (m + 1) v

theorem Lower.isNilpotent {a : Module.End ℚ V} (ha : Lower a) : IsNilpotent a := by
  obtain ⟨n, hn⟩ := lower_prod_eq_zero (fun _ => a) (fun _ => ha)
  refine ⟨n + 1, ?_⟩
  rw [← hn, List.ofFn_const, List.prod_replicate]


/-! ### `R` is local with maximal ideal `J` -/

/-- The scalar `c · 1` as an element of `R`. -/
noncomputable def scal (c : ℚ) : ↥BassR := ⟨c • 1, ⟨c, by simpa using Lower.zero⟩⟩

@[simp] theorem scal_coe (c : ℚ) : ((scal c : ↥BassR) : Module.End ℚ V) = c • 1 := rfl

theorem scal_mul (c d : ℚ) : scal c * scal d = scal (c * d) := by
  refine Subtype.ext ?_
  change (c • (1 : Module.End ℚ V)) * (d • 1) = (c * d) • 1
  rw [smul_mul_assoc, one_mul, smul_smul]

theorem scal_one : scal 1 = 1 := Subtype.ext (by simp)

theorem isUnit_scal {c : ℚ} (hc : c ≠ 0) : IsUnit (scal c) :=
  ⟨⟨scal c, scal c⁻¹, by rw [scal_mul, mul_inv_cancel₀ hc, scal_one],
    by rw [scal_mul, inv_mul_cancel₀ hc, scal_one]⟩, rfl⟩

theorem isNilpotent_of_mem_BassJ {z : ↥BassR} (hz : z ∈ BassJ) : IsNilpotent z := by
  obtain ⟨n, hn⟩ := (mem_BassJ_iff.mp hz).isNilpotent
  refine ⟨n, Subtype.ext ?_⟩
  rw [Subring.coe_pow, hn]
  rfl

theorem isUnit_of_notMem_BassJ {x : ↥BassR} (hx : x ∉ BassJ) : IsUnit x := by
  obtain ⟨c, hc⟩ := x.property
  have hc0 : c ≠ 0 := by
    intro h
    refine hx (mem_BassJ_iff.mpr ?_)
    rw [h] at hc
    simpa using hc
  set a : ↥BassR := ⟨(x : Module.End ℚ V) - c • 1, lower_mem_BassR hc⟩ with ha
  have haJ : a ∈ BassJ := hc
  have hx' : x = scal c * (1 + scal c⁻¹ * a) := by
    refine Subtype.ext ?_
    change (x : Module.End ℚ V)
        = (c • 1) * (1 + (c⁻¹ • (1 : Module.End ℚ V)) * ((x : Module.End ℚ V) - c • 1))
    rw [smul_mul_assoc, one_mul, smul_mul_assoc, one_mul, smul_add, smul_smul,
      mul_inv_cancel₀ hc0, one_smul]
    module
  rw [hx']
  refine (isUnit_scal hc0).mul ?_
  exact IsNilpotent.isUnit_one_add (isNilpotent_of_mem_BassJ (Ideal.mul_mem_left _ _ haJ))

theorem one_notMem_BassJ : (1 : ↥BassR) ∉ BassJ := by
  intro h
  have h1 : ((1 : ↥BassR) : Module.End ℚ V) (δ 0) = δ 0 := rfl
  have h2 := (mem_BassJ_iff.mp h).tri 0 0 (by rw [h1, δ_support]; exact Finset.mem_singleton_self 0)
  exact absurd h2 (lt_irrefl _)

theorem BassJ_ne_top : BassJ ≠ ⊤ := fun h => one_notMem_BassJ (h ▸ Submodule.mem_top)

theorem BassJ_isMaximal : BassJ.IsMaximal := by
  refine ⟨⟨BassJ_ne_top, fun I hI => ?_⟩⟩
  obtain ⟨x, hxI, hxJ⟩ : ∃ x ∈ I, x ∉ BassJ := by
    by_contra hcon
    push Not at hcon
    exact absurd (lt_of_lt_of_le hI (fun y hy => hcon y hy)) (lt_irrefl _)
  exact Ideal.eq_top_of_isUnit_mem I hxI (isUnit_of_notMem_BassJ hxJ)

/-- `J(R) = J`. -/
theorem jacobson_eq_BassJ : Ring.jacobson ↥BassR = BassJ := by
  have := BassJ_isMaximal
  refine le_antisymm (Ring.jacobson_le_of_isMaximal BassJ) ?_
  rw [Ring.jacobson_eq_sInf_isMaximal]
  refine le_sInf fun m hm => ?_
  have hmax : m.IsMaximal := hm
  have hmJ : m ≤ BassJ := by
    intro y hy
    by_contra hyJ
    exact absurd (Ideal.eq_top_of_isUnit_mem m hy (isUnit_of_notMem_BassJ hyJ)) hmax.ne_top
  rcases lt_or_eq_of_le hmJ with hlt | heq
  · exact absurd (hmax.out.2 BassJ hlt) BassJ_ne_top
  · exact heq.ge

/-! ### `R` is left perfect -/

theorem isLeftTNilpotent_jacobson (f : ℕ → ↥BassR)
    (hf : ∀ i, f i ∈ Ring.jacobson ↥BassR) :
    ∃ n : ℕ, (List.ofFn (fun i : Fin (n + 1) => f i)).prod = 0 := by
  have hlow : ∀ i, Lower (BassR.subtype (f i)) := by
    intro i
    exact mem_BassJ_iff.mp (jacobson_eq_BassJ ▸ hf i)
  obtain ⟨n, hn⟩ := lower_prod_eq_zero (fun i => BassR.subtype (f i)) hlow
  refine ⟨n, Subtype.ext ?_⟩
  have hcoe := map_list_prod (BassR.subtype) (List.ofFn (fun i : Fin (n + 1) => f i))
  rw [List.map_ofFn] at hcoe
  change (BassR.subtype) (List.ofFn (fun i : Fin (n + 1) => f i)).prod = _
  rw [hcoe]
  simp only [Function.comp_def]
  rw [hn]
  rfl

theorem isArtinianRing_quotient_jacobson :
    IsArtinianRing (↥BassR ⧸ Ring.jacobson ↥BassR) := by
  have key : ∀ I : Ideal (↥BassR ⧸ Ring.jacobson ↥BassR), I = ⊥ ∨ I = ⊤ := by
    intro I
    by_cases hI : I = ⊥
    · exact Or.inl hI
    · right
      obtain ⟨y, hyI, hy0⟩ : ∃ y ∈ I, y ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact hI (le_antisymm (fun y hy => by simp [hcon y hy]) bot_le)
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hxJ : x ∉ BassJ := by
        intro hx
        exact hy0 ((Ideal.Quotient.eq_zero_iff_mem).mpr (jacobson_eq_BassJ ▸ hx))
      exact Ideal.eq_top_of_isUnit_mem I hyI ((isUnit_of_notMem_BassJ hxJ).map _)
  have hcl : ComplementedLattice
      (Submodule (↥BassR ⧸ Ring.jacobson ↥BassR) (↥BassR ⧸ Ring.jacobson ↥BassR)) := by
    refine ⟨fun I => ?_⟩
    rcases key I with h | h
    · exact ⟨⊤, h ▸ isCompl_bot_top⟩
    · exact ⟨⊥, h ▸ isCompl_top_bot⟩
  have hss : IsSemisimpleRing (↥BassR ⧸ Ring.jacobson ↥BassR) := ⟨⟩
  infer_instance

/-! ### `R` has no ACC on principal right ideals -/

/-- `αₙ = e ω n`. -/
noncomputable def α (n : ℕ) : ↥BassR :=
  ⟨mUnit ⊤ (n : Ix), lower_mem_BassR (lower_mUnit (by exact_mod_cast WithTop.coe_lt_top n))⟩

/-- `τₙ = e (n+1) n`. -/
noncomputable def τ (n : ℕ) : ↥BassR :=
  ⟨mUnit ((n + 1 : ℕ) : Ix) (n : Ix),
    lower_mem_BassR (lower_mUnit (by exact_mod_cast Nat.lt_succ_self n))⟩

theorem α_mul_τ (n : ℕ) : α (n + 1) * τ n = α n :=
  Subtype.ext (mUnit_mul_mUnit ⊤ ((n + 1 : ℕ) : Ix) (n : Ix))

/-- Every element of `R` maps `δ (n+1)` into a vector whose `n`-th coordinate vanishes. -/
theorem coeff_apply_δ_succ (s : ↥BassR) (n : ℕ) :
    ((s : Module.End ℚ V) (δ ((n + 1 : ℕ) : Ix))) (n : Ix) = 0 := by
  obtain ⟨c, hc⟩ := s.property
  have hsplit : (s : Module.End ℚ V) = ((s : Module.End ℚ V) - c • 1) + c • 1 := by abel
  rw [hsplit]
  have h1 : (c • (1 : Module.End ℚ V)) (δ ((n + 1 : ℕ) : Ix)) = c • δ ((n + 1 : ℕ) : Ix) := rfl
  rw [LinearMap.add_apply, h1, add_apply, smul_apply, δ_apply,
    ite_eq_right (by exact_mod_cast Nat.succ_ne_self n)]
  have h2 : ((n : Ix)) ∉ (((s : Module.End ℚ V) - c • 1) (δ ((n + 1 : ℕ) : Ix))).support := by
    intro hmem
    have := hc.tri ((n + 1 : ℕ) : Ix) (n : Ix) hmem
    exact absurd this (by exact_mod_cast Nat.not_succ_lt_self)
  rw [Finsupp.notMem_support_iff.mp h2, smul_zero, add_zero]

theorem α_succ_notMem (n : ℕ) : ∀ s : ↥BassR, α n * s ≠ α (n + 1) := by
  intro s hs
  have := congrArg (fun z : ↥BassR => ((z : Module.End ℚ V)) (δ ((n + 1 : ℕ) : Ix))) hs
  have hlhs : ((α n * s : ↥BassR) : Module.End ℚ V) (δ ((n + 1 : ℕ) : Ix)) = 0 := by
    change (mUnit ⊤ (n : Ix) * (s : Module.End ℚ V)) (δ ((n + 1 : ℕ) : Ix)) = 0
    rw [mul_apply_eq_comp, mUnit_apply, coeff_apply_δ_succ s n, Finsupp.single_zero]
  have hrhs : ((α (n + 1) : ↥BassR) : Module.End ℚ V) (δ ((n + 1 : ℕ) : Ix)) = δ ⊤ := by
    change mUnit ⊤ ((n + 1 : ℕ) : Ix) (δ ((n + 1 : ℕ) : Ix)) = δ ⊤
    rw [mUnit_δ, ite_eq_left rfl]
  rw [hlhs, hrhs] at this
  exact δ_ne_zero ⊤ this.symm

/-! ### The strictly ascending chain of principal right ideals -/

open MulOpposite

/-- The principal right ideal `αₙ R`, read as a principal left ideal of `Rᵐᵒᵖ`. -/
noncomputable def chain (n : ℕ) : Ideal (↥BassR)ᵐᵒᵖ := Ideal.span {op (α n)}

theorem chain_isPrincipal (n : ℕ) : Submodule.IsPrincipal (chain n) := ⟨⟨op (α n), rfl⟩⟩

theorem chain_mono : Monotone chain := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [chain, chain, Ideal.span_le, Set.singleton_subset_iff]
  refine Submodule.mem_span_singleton.mpr ⟨op (τ n), ?_⟩
  rw [smul_eq_mul, ← op_mul, α_mul_τ]

theorem chain_lt (n : ℕ) : chain n < chain (n + 1) := by
  refine lt_of_le_of_ne (chain_mono (Nat.le_succ n)) ?_
  intro heq
  have hmem : op (α (n + 1)) ∈ chain n := by
    rw [heq, chain]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
  refine α_succ_notMem n (unop r) ?_
  have : op (α n * unop r) = op (α (n + 1)) := by
    rw [op_mul, op_unop]
    rw [smul_eq_mul] at hr
    exact hr
  exact op_injective this

/-- `R` fails ACC on principal right ideals. -/
theorem not_wellFoundedGT :
    ¬ WellFoundedGT {I : Ideal (↥BassR)ᵐᵒᵖ // Submodule.IsPrincipal I} := by
  intro h
  obtain ⟨N, hN⟩ := WellFoundedGT.monotone_chain_condition
    (⟨fun n => ⟨chain n, chain_isPrincipal n⟩, fun n m hnm => chain_mono hnm⟩ :
      ℕ →o {I : Ideal (↥BassR)ᵐᵒᵖ // Submodule.IsPrincipal I})
  exact absurd (congrArg Subtype.val (hN (N + 1) (Nat.le_succ N))) (chain_lt N).ne

/-! ### The counterexample -/

/-- `R` is **left perfect** (`P82.left`): `R ⧸ J(R) ≅ ℚ` is artinian and `J(R)` is left
T-nilpotent. -/
theorem P82_left : P82.left ↥BassR :=
  ⟨isArtinianRing_quotient_jacobson, isLeftTNilpotent_jacobson⟩

/-- `R` does **not** satisfy ACC on principal right ideals (`P88.right`). -/
theorem not_P88_right : ¬ P88.right ↥BassR := not_wellFoundedGT

/-- **"Left perfect ⟹ ACC on principal *right* ideals" is false**; `R` above satisfies the
hypothesis and fails the conclusion.  The true theorem, with the conclusion on the *same*
side as the hypothesis, is Jonah's: see `DartLean/Slop/ChainConditions/JonahACCP.lean`. -/
theorem not_forall_isLeftPerfect_imp_accPrincipalRight :
    ¬ ∀ (R : Type) [Ring R], P82.left R → P88.right R :=
  fun h => not_P88_right (h ↥BassR P82_left)

end BassOmega

end DartLean
