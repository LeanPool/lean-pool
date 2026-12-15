/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P7.Def
public import LeanPool.Dart.Proofs.RingProperties.P7.Meta
public import LeanPool.Dart.Proofs.RingProperties.P94.Def
public import LeanPool.Dart.Proofs.RingProperties.P170.Meta
public import LeanPool.Dart.Proofs.RingTheorems.T254
public import LeanPool.Dart.Proofs.RingTheorems.T520
public import LeanPool.Dart.Proofs.Injectivity.ChattersKhuri
public import LeanPool.Dart.Proofs.ChainConditions.GoldieDimension
public import LeanPool.Dart.Proofs.Annihilators.Rickart
public import LeanPool.Dart.Proofs.Completion.LinearCompact

/-! # `T100877` — Baer ∧ left linearly compact ⟹ left Ore

**Proof.**  This project's own argument (no literature source found; DaRT's publications and the
held texts on Baer rings and linear compactness were searched).  Let `R` be Baer and left
linearly compact.  Every corner `fRf` is again Baer (`MP7_P7`) and left linearly compact
(`MP7_P170`), hence of finite left uniform dimension (`T520`) and left nonsingular (Baer), so
over it a left-regular element is regular (Lam (11.14)(a), `Goldie.mem_nonZeroDivisors_of_…`).
Finite uniform dimension bounds the number of nonzero orthogonal idempotents (`ob_udim`); induct
on that bound.

* If `R` is prime, Goldie's theorem (Lam, *Lectures on Modules and Rings*, Thm 11.13) gives the
  left Ore condition (`exists_ore_of_prime`).
* Otherwise pick a nonzero idempotent `e` with `(1 - e) R e = 0` and `eR` minimal among such
  (orthogonal finiteness, Lam (6.59)).  Then `A = eRe` is prime (`exists_prime_corner`: a
  failure `x A y = 0` gives, via the two-sided ideal `l(R y) = R g`, the smaller left semicentral
  idempotent `1 - g`).  `R` is the triangular ring `[[A, M], [0, B]]`, `M = eR(1 - e)`,
  `B = (1 - e)R(1 - e)`, and `B` has fewer orthogonal idempotents, so it is left Ore by
  induction.  Baer makes `n ↦ n t` injective on `M` for every regular `t ∈ B`
  (`eq_zero_of_mul_corner`); then `e + b` has zero left annihilator, `M b` is essential in `M`,
  and Goldie in `A` yields regular `u ∈ A` with `u m ∈ M b` (`exists_regular_mul_mem`).  With
  these, the Ore condition is assembled entrywise (`glue`):
  `[[u t₁, 0], [0, t₃]] · x = [[u c₁, c₂], [0, c₃]] · s`.

Linear compactness is used only through finite left uniform dimension of every corner.  Finite
left uniform dimension of `R` alone is not enough: triangular rings `[[E, E], [0, k⟨x, y⟩]]`
(`E` a division ring containing the free algebra) have left uniform dimension `2`, but their
corner `k⟨x, y⟩` does not, and the Baer row with finite uniform dimension in place of linear
compactness has counterexamples.
-/

@[expose] public section

universe u

namespace DartLean



namespace T100877

section Generic

variable {R : Type u} [Ring R]

/-- **Baer, elementwise**: the left annihilator of any set is `R g` for an idempotent `g`, i.e.
its members are exactly the `y` with `y * g = y`. -/
theorem exists_idem_lann (h7 : P7 R) (X : Set R) :
    ∃ g : R, IsIdempotentElem g ∧ ∀ y : R, (∀ x ∈ X, y * x = 0) ↔ y * g = y := by
  obtain ⟨g, hg, hL⟩ := (P7.isCompl_iff_eq_span _).mp (h7 X)
  refine ⟨g, hg, fun y => ?_⟩
  have h : y ∈ leftAnnihilator X ↔ y ∈ Ideal.span {g} := by rw [hL]
  rw [mem_leftAnnihilator, Ideal.mem_span_singleton'] at h
  rw [h]
  constructor
  · rintro ⟨a, rfl⟩
    rw [mul_assoc, hg.eq]
  · intro hy
    exact ⟨y, hy⟩

/-- **Goldie's theorem for a prime, left nonsingular ring of finite left uniform dimension**: the
left Ore condition (the argument of `Goldie.exists_ore`, with nonsingularity given directly). -/
theorem exists_ore_of_prime (hprime : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0)
    (hns : IsLeftNonsingular R) (hdim : HasFiniteUniformDimension R R) (r : R)
    (s : nonZeroDivisors R) : ∃ (u : nonZeroDivisors R) (v : R), (u : R) * r = v * (s : R) := by
  have hs : IsEssential (LinearMap.range (LinearMap.mulRight R (s : R))) :=
    Goldie.isEssential_range_mulRight hdim s.property.2
  have hD : IsEssential (Submodule.comap (LinearMap.mulRight R r)
      (LinearMap.range (LinearMap.mulRight R (s : R)))) := essential_comap _ hs
  obtain ⟨u, huD, hureg⟩ :=
    Goldie.exists_mem_nonZeroDivisors_of_isEssential (Goldie.semiprime_of_prime hprime) hns hdim hD
  obtain ⟨v, hv⟩ := Submodule.mem_comap.mp huD
  exact ⟨⟨u, hureg⟩, v, hv.symm⟩

/-! ### Counting orthogonal idempotents -/

/-- `R` has no family of `n + 1` nonzero orthogonal idempotents. -/
def OB (R : Type u) [Ring R] (n : ℕ) : Prop :=
  ∀ ε : Fin (n + 1) → R, OrthogonalIdempotents ε → ∃ i, ε i = 0

/-- `k` nonzero orthogonal idempotents give an independent chain of `k` nonzero left ideals. -/
theorem hasIndepChain_of_orthogonalIdempotents : ∀ {k : ℕ} (ε : Fin k → R),
    OrthogonalIdempotents ε → (∀ i, ε i ≠ 0) → HasIndepChain k (Ideal.span {∑ i, ε i})
  | 0, _, _, _ => trivial
  | k + 1, ε, hε, h0 => by
    set e := ε 0
    set ε' : Fin k → R := fun i => ε i.succ
    have hε' : OrthogonalIdempotents ε' := hε.embedding (Fin.succEmb k)
    set g := ∑ i, ε' i with hg_def
    have hg : IsIdempotentElem g := hε'.isIdempotentElem_sum
    have heg : e * g = 0 := by
      rw [hg_def, Finset.mul_sum]
      exact Finset.sum_eq_zero fun i _ => hε.ortho (Fin.succ_ne_zero i).symm
    have hge : g * e = 0 := by
      rw [hg_def, Finset.sum_mul]
      exact Finset.sum_eq_zero fun i _ => hε.ortho (Fin.succ_ne_zero i)
    have hsum : ∑ i, ε i = e + g := Fin.sum_univ_succ ε
    rw [hsum]
    refine ⟨Ideal.span {e}, Ideal.span {g}, ?_, ?_, ?_, ?_,
      hasIndepChain_of_orthogonalIdempotents ε' hε' fun i => h0 i.succ⟩
    · intro h
      exact h0 0 (by
        have := Ideal.mem_span_singleton_self e
        rw [h, Submodule.mem_bot] at this
        exact this)
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_span_singleton']
      exact ⟨e, by rw [mul_add, (hε.idem 0).eq, heg, add_zero]⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_span_singleton']
      exact ⟨g, by rw [mul_add, hge, hg.eq, zero_add]⟩
    · rw [Submodule.disjoint_def]
      intro x hx hx'
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hx'
      have h1 : a * e * e = a * e := by rw [mul_assoc, (hε.idem 0).eq]
      calc a * e = a * e * e := h1.symm
        _ = b * g * e := by rw [hb]
        _ = 0 := by rw [mul_assoc, hge, mul_zero]

/-- Finite left uniform dimension bounds the number of nonzero orthogonal idempotents. -/
theorem ob_udim (hdim : HasFiniteUniformDimension R R) : OB R (udim R R).toNat := by
  intro ε hε
  by_contra h
  push Not at h
  have hc := hasIndepChain_of_orthogonalIdempotents ε hε h
  have := (hasIndepChain_le_udim (hc.mono le_top)).trans (udim_eq_toNat hdim).le
  norm_cast at this
  omega

theorem OB.orthogonallyFinite {n : ℕ} (h : OB R n) : OrthogonallyFinite R := by
  rintro ⟨g, hg, h0⟩
  obtain ⟨i, hi⟩ := h (fun i => g i) (hg.embedding ⟨fun i : Fin (n + 1) => (i : ℕ),
    fun a b hab => Fin.ext hab⟩)
  exact h0 _ hi

theorem OB.subsingleton (h : OB R 0) : Subsingleton R := by
  obtain ⟨i, hi⟩ := h (fun _ => 1) ⟨fun _ => IsIdempotentElem.one, fun i j hij =>
    (hij (Fin.ext (by omega))).elim⟩
  exact subsingleton_of_zero_eq_one hi.symm

/-- **Corners have fewer orthogonal idempotents**: if `1 - f ≠ 0`, a family of nonzero orthogonal
idempotents of `fRf` extends by `1 - f` to one of `R`. -/
theorem OB.corner {n : ℕ} (h : OB R (n + 1)) {f : R} (hf : IsIdempotentElem f) (he0 : 1 - f ≠ 0) :
    OB hf.Corner n := by
  intro ε hε
  by_contra hne
  push Not at hne
  have hval : ∀ i, f * (ε i).val = (ε i).val ∧ (ε i).val * f = (ε i).val := fun i =>
    (Subsemigroup.mem_corner_iff hf).mp (ε i).property
  have hidem : ∀ i, (ε i).val * (ε i).val = (ε i).val := fun i => congrArg Subtype.val (hε.idem
    i).eq
  have hortho : ∀ i j, i ≠ j → (ε i).val * (ε j).val = 0 := fun i j hij =>
    congrArg Subtype.val (hε.ortho hij)
  let δ : Fin (n + 2) → R := Fin.cons (1 - f) (fun i => (ε i).val)
  have hδ : OrthogonalIdempotents δ := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · exact hf.one_sub
      · exact hidem i
    · revert hij
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · intro hij; exact (hij rfl).elim
      · intro _
        change (1 - f) * (ε j).val = 0
        rw [sub_mul, one_mul, (hval j).1, sub_self]
      · intro _
        change (ε i).val * (1 - f) = 0
        rw [mul_sub, mul_one, (hval i).2, sub_self]
      · intro hij
        exact hortho i j fun h => hij (by rw [h])
  obtain ⟨k, hk⟩ := h δ hδ
  revert hk
  refine Fin.cases ?_ (fun i => ?_) k
  · exact he0
  · intro hk
    exact hne i (Subtype.ext hk)

/-! ### Left semicentral idempotents with a prime corner -/

/-- **Splitting a non-prime corner** (the Baer step).  If `e` is left semicentral
(`(1 - e) R e = 0`) and `x (eRe) y = 0` with `x ∈ Re`, `y ∈ eR` nonzero, then `l(R y) = R g` is a
two-sided ideal, `e' = 1 - g` is a nonzero left semicentral idempotent with `e e' = e'`, and
`e' e ≠ e`. -/
theorem exists_smaller (h7 : P7 R) {e : R} (hsc : ∀ r, (1 - e) * r * e = 0) {x y : R}
    (hx : x * e = x) (hy : e * y = y) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hxy : ∀ r, x * (e * r * e) * y = 0) :
    ∃ e' : R, IsIdempotentElem e' ∧ e' ≠ 0 ∧ (∀ r, (1 - e') * r * e' = 0) ∧ e * e' = e' ∧
      e' * e ≠ e := by
  obtain ⟨g, hg, hT⟩ := exists_idem_lann h7 (Set.range fun r => r * y)
  have memT : ∀ z, (∀ r, z * (r * y) = 0) → z * g = z := fun z hz =>
    (hT z).mp (by rintro _ ⟨r, rfl⟩; exact hz r)
  have memT' : ∀ z, z * g = z → ∀ r, z * (r * y) = 0 := fun z hz r =>
    (hT z).mpr hz _ ⟨r, rfl⟩
  have hxg : x * g = x := memT x fun r => by
    calc x * (r * y) = x * e * r * (e * y) := by rw [hx, hy, mul_assoc]
      _ = x * (e * r * e) * y := by simp only [mul_assoc]
      _ = 0 := hxy r
  have hfg : (1 - e) * g = 1 - e := memT _ fun r => by
    calc (1 - e) * (r * y) = (1 - e) * r * e * y := by rw [← hy]; simp only [mul_assoc, hy]
      _ = 0 := by rw [hsc, zero_mul]
  have hgsg : ∀ s, g * s * g = g * s := fun s => memT _ fun r => by
    rw [mul_assoc g s, ← mul_assoc s, memT' g hg.eq]
  refine ⟨1 - g, hg.one_sub, ?_, ?_, ?_, ?_⟩
  · intro h
    have hg1 : g = 1 := (sub_eq_zero.mp h).symm
    have := memT' g hg.eq 1
    rw [hg1, one_mul, one_mul] at this
    exact hy0 this
  · intro r
    rw [sub_sub_cancel, mul_sub, mul_one, hgsg, sub_self]
  · rw [sub_mul, one_mul] at hfg
    rw [mul_sub, mul_one, ← sub_eq_zero,
      show e - e * g - (1 - g) = (g - e * g) - (1 - e) by abel, hfg, sub_self]
  · intro h
    rw [sub_mul, one_mul, sub_eq_self] at h
    apply hx0
    rw [← hx, ← hxg, mul_assoc, h, mul_zero]

/-- **A left semicentral idempotent with a prime corner**, in a Baer, orthogonally finite ring
(nontrivial, which is all non-primeness is used for here): take `e` with `eR` minimal among
nonzero left semicentral idempotents (Lam (6.59)); `exists_smaller` shows `eRe` is prime. -/
theorem exists_prime_corner (h7 : P7 R) (horth : OrthogonallyFinite R)
    (hnp : ¬ ∀ a b : R, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0) :
    ∃ e : R, IsIdempotentElem e ∧ e ≠ 0 ∧ (∀ r, (1 - e) * r * e = 0) ∧
      ∀ x y : R, x * e = x → e * y = y → (∀ r, x * (e * r * e) * y = 0) → x = 0 ∨ y = 0 := by
  push Not at hnp
  obtain ⟨a, b, hab, ha0, hb0⟩ := hnp
  have hnt : Nontrivial R := ⟨⟨a, 0, ha0⟩⟩
  set 𝒮 : Set R := {c | ∃ e, c = 1 - e ∧ IsIdempotentElem e ∧ e ≠ 0 ∧ ∀ r, (1 - e) * r * e = 0}
  have hidem : ∀ c ∈ 𝒮, IsIdempotentElem c := by
    rintro _ ⟨e, rfl, he, -, -⟩
    exact he.one_sub
  have hne : 𝒮.Nonempty := ⟨1 - 1, 1, rfl, IsIdempotentElem.one, one_ne_zero, fun r => by simp⟩
  obtain ⟨_, ⟨e, rfl, he, he0, hsc⟩, hmin⟩ :=
    exists_minimal_of_orthogonallyFinite horth hidem hne
  have key : ∀ e', IsIdempotentElem e' → e' ≠ 0 → (∀ r, (1 - e') * r * e' = 0) →
      e * e' = e' → e' * e = e := by
    intro e' he' he'0 hsc' hee'
    have h := hmin (1 - e') ⟨e', rfl, he', he'0, hsc'⟩ (fun x hx => ?_) e
      (by rw [sub_mul, one_mul, he.eq, sub_self])
    · rw [sub_mul, one_mul, sub_eq_zero] at h
      exact h.symm
    · have hx' : x = e' * x := by
        rw [sub_mul, one_mul, sub_eq_zero] at hx
        exact hx
      rw [hx', ← mul_assoc, sub_mul, one_mul, hee', sub_self, zero_mul]
  refine ⟨e, he, he0, hsc, fun x y hx hy hxy => ?_⟩
  by_contra h
  push Not at h
  obtain ⟨e', he', he'0, hsc', hee', hne'⟩ := exists_smaller h7 hsc hx hy h.1 h.2 hxy
  exact hne' (key e' he' he'0 hsc' hee')

end Generic

/-! ### Gluing along a triangular Peirce decomposition

Throughout, `e` is a left semicentral idempotent (`(1 - e) R e = 0`), so `R` is the triangular
ring `[[A, M], [0, B]]` with `A = eRe`, `M = eR(1 - e)`, `B = (1 - e)R(1 - e)`. -/

section Glue

variable {R : Type u} [Ring R] {e : R} (he : IsIdempotentElem e)
include he

theorem mul_eq_zero_ef {p q : R} (hp : p * e = p) (hq : (1 - e) * q = q) : p * q = 0 :=
  calc p * q = (p * e) * ((1 - e) * q) := by rw [hp, hq]
    _ = p * (e * (1 - e)) * q := by simp only [mul_assoc]
    _ = 0 := by rw [IsIdempotentElem.mul_one_sub_self he, mul_zero, zero_mul]

theorem mul_eq_zero_fe {p q : R} (hp : p * (1 - e) = p) (hq : e * q = q) : p * q = 0 :=
  calc p * q = (p * (1 - e)) * (e * q) := by rw [hp, hq]
    _ = p * ((1 - e) * e) * q := by simp only [mul_assoc]
    _ = 0 := by rw [IsIdempotentElem.one_sub_mul_self he, mul_zero, zero_mul]

omit he in
theorem peirce (hsc : ∀ r, (1 - e) * r * e = 0) (x : R) :
    x = e * x * e + e * x * (1 - e) + (1 - e) * x * (1 - e) :=
  calc x = e * x * e + e * x * (1 - e) + (1 - e) * x * (1 - e) + (1 - e) * x * e := by
        noncomm_ring
    _ = _ := by rw [hsc, add_zero]

/-- The corner element `e r e`. -/
def cornerMk (r : R) : he.Corner := ⟨e * r * e, r, rfl⟩

omit he in
@[simp] theorem cornerMk_val (he : IsIdempotentElem e) (r : R) : (cornerMk he r).val = e * r * e :=
  rfl

/-- **(Inj)**: right multiplication by a left-regular element `t` of `B` is injective on
`R (1 - e)`.  With `l(t) = R g` (Baer), `(1 - e) g (1 - e)` kills `t` in `B`, so it is `0`; then
`n = n g (1 - e) = n ((1 - e) g (1 - e)) = 0`. -/
theorem eq_zero_of_mul_corner (h7 : P7 R) (t : he.one_sub.Corner)
    (ht : ∀ x : he.one_sub.Corner, x * t = 0 → x = 0) {n : R} (hn : n * (1 - e) = n)
    (hnt : n * t.val = 0) : n = 0 := by
  obtain ⟨g, hg, hT⟩ := exists_idem_lann h7 {t.val}
  have hT' : ∀ z, z * t.val = 0 ↔ z * g = z := fun z => by simpa using hT z
  have hgt : g * t.val = 0 := (hT' g).mpr hg.eq
  have h0 : cornerMk he.one_sub g = 0 := by
    apply ht
    apply Subtype.ext
    change (1 - e) * g * (1 - e) * t.val = 0
    rw [mul_assoc _ (1 - e), DartLean.Corner.mul_val he.one_sub t, mul_assoc, hgt, mul_zero]
  have h0' : (1 - e) * g * (1 - e) = 0 := congrArg Subtype.val h0
  have hng : n * g = n := (hT' n).mp hnt
  calc n = n * g * (1 - e) := by rw [hng, hn]
    _ = n * (1 - e) * g * (1 - e) := by rw [hn]
    _ = n * ((1 - e) * g * (1 - e)) := by simp only [mul_assoc]
    _ = 0 := by rw [h0', mul_zero]

/-- **(Ess)**: let `b ∈ B` be left regular in `B` with `n ↦ n b` injective on `M`.  Then
`e + b` has zero left annihilator, so `R (e + b)` is essential; hence for `m ∈ M` the left ideal
`{u ∈ A | u m ∈ M b}` of `A` is essential, and if essential left ideals of `A` contain regular
elements, some regular `u ∈ A` has `u m ∈ M b`. -/
theorem exists_regular_mul_mem (hdim : HasFiniteUniformDimension R R)
    (hsc : ∀ r, (1 - e) * r * e = 0) (b : he.one_sub.Corner)
    (hb : ∀ x : he.one_sub.Corner, x * b = 0 → x = 0)
    (hinj : ∀ n : R, n * (1 - e) = n → n * b.val = 0 → n = 0)
    (hA3 : ∀ L : Ideal he.Corner, IsEssential L → ∃ u ∈ L, u ∈ nonZeroDivisors he.Corner)
    {m : R} (hm' : m * (1 - e) = m) :
    ∃ u ∈ nonZeroDivisors he.Corner, ∃ n : R, e * n = n ∧ n * (1 - e) = n ∧ u.val * m = n * b.val
      := by
  have hb1 : (1 - e) * b.val = b.val := DartLean.Corner.mul_val he.one_sub b
  have hb2 : b.val * (1 - e) = b.val := DartLean.Corner.val_mul he.one_sub b
  have hbe : b.val * e = 0 := mul_eq_zero_fe he hb2 he.eq
  have hbf : e * b.val = 0 := mul_eq_zero_ef he he.eq hb1
  -- `e + b` has zero left annihilator.
  have hc : ∀ x : R, x * (e + b.val) = 0 → x = 0 := by
    intro x hx
    have hxe : x * e = 0 := by
      have := congrArg (· * e) hx
      simpa [add_mul, mul_assoc, he.eq, hbe] using this
    have hxb : x * b.val = 0 := by rwa [mul_add, hxe, zero_add] at hx
    have h1 : e * x * (1 - e) = 0 := hinj _ (by rw [mul_assoc, (IsIdempotentElem.one_sub he).eq])
      (by rw [mul_assoc, hb1, mul_assoc, hxb, mul_zero])
    have h2 : cornerMk he.one_sub x = 0 := by
      apply hb
      apply Subtype.ext
      change (1 - e) * x * (1 - e) * b.val = 0
      rw [mul_assoc _ (1 - e), hb1, mul_assoc, hxb, mul_zero]
    have h2' : (1 - e) * x * (1 - e) = 0 := congrArg Subtype.val h2
    calc x = x * e + e * x * (1 - e) + (1 - e) * x * (1 - e) := by noncomm_ring
      _ = 0 := by rw [hxe, h1, h2', add_zero, add_zero]
  have hE := Goldie.isEssential_range_mulRight hdim hc
  let L : Ideal he.Corner :=
    { carrier := {a | ∃ n : R, e * n = n ∧ n * (1 - e) = n ∧ a.val * m = n * b.val}
      add_mem' := by
        rintro a a' ⟨n, hn1, hn2, hn3⟩ ⟨n', hn1', hn2', hn3'⟩
        refine ⟨n + n', by rw [mul_add, hn1, hn1'], by rw [add_mul, hn2, hn2'], ?_⟩
        change (a.val + a'.val) * m = (n + n') * b.val
        rw [add_mul, add_mul, hn3, hn3']
      zero_mem' := ⟨0, by simp, by simp, by change (0 : R) * m = 0 * b.val; simp⟩
      smul_mem' := by
        rintro c a ⟨n, hn1, hn2, hn3⟩
        refine ⟨c.val * n, by rw [← mul_assoc, DartLean.Corner.mul_val he c], by rw [mul_assoc,
          hn2], ?_⟩
        change c.val * a.val * m = c.val * n * b.val
        rw [mul_assoc, hn3, mul_assoc] }
  have hL : IsEssential L := by
    intro K hK
    obtain ⟨k, hkK, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
    rw [Submodule.ne_bot_iff]
    by_cases hy : k.val * m = 0
    · exact ⟨k, ⟨⟨0, by simp, by simp, by rw [hy, zero_mul]⟩, hkK⟩, hk0⟩
    have hspan : Ideal.span {k.val * m} ≠ ⊥ := by
      rwa [Ne, Ideal.span_singleton_eq_bot]
    obtain ⟨z, ⟨⟨w, hw⟩, hzy⟩, hz0⟩ := (Submodule.ne_bot_iff _).mp (hE _ hspan)
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hzy
    change w * (e + b.val) = z at hw
    let a : he.Corner := cornerMk he r * k
    have hay : a.val * m = z := by
      change e * r * e * k.val * m = z
      rw [← hr, ← DartLean.Corner.mul_val he k]
      have := hsc r
      calc e * r * e * (e * k.val) * m = e * r * e * k.val * m := by
            rw [← mul_assoc, mul_assoc (e * r), he.eq]
        _ = (e * r * e + (1 - e) * r * e) * k.val * m := by rw [this, add_zero]
        _ = r * e * k.val * m := by noncomm_ring
        _ = r * (e * k.val * m) := by simp only [mul_assoc]
    have hez : e * z = z := by
      rw [← hay]
      change e * (e * r * e * k.val * m) = e * r * e * k.val * m
      simp only [← mul_assoc, he.eq]
    have hzf : z * (1 - e) = z := by rw [← hr, mul_assoc, mul_assoc, hm']
    have hzw : z = e * w * (1 - e) * b.val := by
      calc z = e * (z * (1 - e)) := by rw [hzf, hez]
        _ = e * (w * (e + b.val) * (1 - e)) := by rw [hw]
        _ = e * w * b.val := by
            rw [mul_assoc w, add_mul, IsIdempotentElem.mul_one_sub_self he, hb2, zero_add]
            simp only [mul_assoc]
        _ = e * w * (1 - e) * b.val := by rw [mul_assoc (e * w), hb1]
    refine ⟨a, ⟨⟨e * w * (1 - e), ?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · simp only [← mul_assoc, he.eq]
    · rw [mul_assoc, (IsIdempotentElem.one_sub he).eq]
    · rw [hay, hzw]
    · exact K.smul_mem _ hkK
    · intro ha0
      apply hz0
      rw [← hay, ha0]
      change (0 : R) * m = 0
      rw [zero_mul]
  obtain ⟨u, ⟨n, hn1, hn2, hn3⟩, hu⟩ := hA3 L hL
  exact ⟨u, hu, n, hn1, hn2, hn3⟩

/-- **The gluing step** (Steps 3–4 of the proof): if `A = eRe` and `B = (1 - e)R(1 - e)` are left
Ore, left-regular elements of `A` and `B` are regular, essential left ideals of `A` contain
regular elements, and left-regular elements of `R` are regular, then `R` is left Ore. -/
theorem glue (h7 : P7 R) (hdim : HasFiniteUniformDimension R R)
    (hsc : ∀ r, (1 - e) * r * e = 0)
    (hS2 : ∀ s : R, (∀ x, x * s = 0 → x = 0) → s ∈ nonZeroDivisors R)
    (hA1 : ∀ (p : he.Corner) (q : nonZeroDivisors he.Corner),
      ∃ (u : nonZeroDivisors he.Corner) (v : he.Corner), (u : he.Corner) * p = v * q)
    (hA2 : ∀ a : he.Corner, (∀ x, x * a = 0 → x = 0) → a ∈ nonZeroDivisors he.Corner)
    (hA3 : ∀ L : Ideal he.Corner, IsEssential L → ∃ u ∈ L, u ∈ nonZeroDivisors he.Corner)
    (hB1 : ∀ (p : he.one_sub.Corner) (q : nonZeroDivisors he.one_sub.Corner),
      ∃ (u : nonZeroDivisors he.one_sub.Corner) (v : he.one_sub.Corner),
        (u : he.one_sub.Corner) * p = v * q)
    (hB2 : ∀ a : he.one_sub.Corner, (∀ x, x * a = 0 → x = 0) →
      a ∈ nonZeroDivisors he.one_sub.Corner)
    (r : R) (s : nonZeroDivisors R) :
    ∃ (u : nonZeroDivisors R) (v : R), (u : R) * r = v * (s : R) := by
  have hff : (1 - e) * (1 - e) = 1 - e := he.one_sub.eq
  have hs := peirce hsc (s : R)
  set a := cornerMk he (s : R) with ha_def
  set b := cornerMk he.one_sub (s : R) with hb_def
  -- `b` is left regular in `B`.
  have hb : ∀ x : he.one_sub.Corner, x * b = 0 → x = 0 := by
    intro x hx
    have hxe : x.val * e = 0 := mul_eq_zero_fe he (DartLean.Corner.val_mul he.one_sub x) he.eq
    have hxb : x.val * ((1 - e) * (s : R) * (1 - e)) = 0 := congrArg Subtype.val hx
    apply Subtype.ext
    change x.val = 0
    apply s.property.2
    rw [hs]
    simp only [mul_add, ← mul_assoc] at hxb ⊢
    rw [hxe, hxb]
    simp
  have hinj : ∀ n : R, n * (1 - e) = n → n * b.val = 0 → n = 0 := fun n hn hnb =>
    eq_zero_of_mul_corner he h7 b hb hn hnb
  have hreg_b : b ∈ nonZeroDivisors he.one_sub.Corner := hB2 b hb
  -- `a` is left regular in `A`.
  have hreg_a : a ∈ nonZeroDivisors he.Corner := by
    refine hA2 a fun x hx => ?_
    have hx1 : x.val * e = x.val := DartLean.Corner.val_mul he x
    have hxa : x.val * (e * (s : R) * e) = 0 := congrArg Subtype.val hx
    obtain ⟨u, hu, n, -, hn2, hun⟩ := exists_regular_mul_mem he hdim hsc b hb hinj hA3
      (m := x.val * (e * (s : R) * (1 - e))) (by simp only [mul_assoc, hff])
    have hu1 : u.val * e = u.val := DartLean.Corner.val_mul he u
    have hne : n * e = 0 := mul_eq_zero_fe he hn2 he.eq
    have hux1 : u.val * x.val * (1 - e) = 0 := mul_eq_zero_ef he (by rw [mul_assoc, hx1]) hff
    have k1 : u.val * x.val * (s : R) = u.val * x.val * (e * (s : R) * (1 - e)) := by
      conv_lhs => rw [hs]
      have z1 : u.val * x.val * (e * (s : R) * e) = 0 := by rw [mul_assoc, hxa, mul_zero]
      have z2 : u.val * x.val * ((1 - e) * (s : R) * (1 - e)) = 0 := by
        rw [mul_assoc (1 - e), ← mul_assoc, hux1, zero_mul]
      rw [mul_add, mul_add, z1, z2, zero_add, add_zero]
    have k2 : n * (s : R) = n * ((1 - e) * (s : R) * (1 - e)) := by
      conv_lhs => rw [hs]
      have z1 : n * (e * (s : R) * e) = 0 := by simp only [← mul_assoc, hne, zero_mul]
      have z2 : n * (e * (s : R) * (1 - e)) = 0 := by simp only [← mul_assoc, hne, zero_mul]
      rw [mul_add, mul_add, z1, z2, zero_add, zero_add]
    have h0 : (u.val * x.val - n) * (s : R) = 0 := by
      change u.val * (x.val * (e * (s : R) * (1 - e))) = n * ((1 - e) * (s : R) * (1 - e)) at hun
      rw [sub_mul, k1, k2, mul_assoc u.val x.val, hun, sub_self]
    have h1 : u.val * x.val - n = 0 := s.property.2 _ h0
    have h2 : u.val * x.val = 0 := by
      have h3 := congrArg (· * e) h1
      simp only [sub_mul, zero_mul] at h3
      rwa [mul_assoc, hx1, hne, sub_zero] at h3
    exact hu.1 x (Subtype.ext h2)
  -- The Ore condition (Step 4).
  obtain ⟨⟨t₁, ht₁⟩, c₁, h₁⟩ := hA1 (cornerMk he r) ⟨a, hreg_a⟩
  obtain ⟨⟨t₃, ht₃⟩, c₃, h₃⟩ := hB1 (cornerMk he.one_sub r) ⟨b, hreg_b⟩
  have h₁r : t₁.val * (e * (r * e)) = c₁.val * (e * ((s : R) * e)) := by
    have : t₁.val * (e * r * e) = c₁.val * (e * (s : R) * e) := congrArg Subtype.val h₁
    simpa only [mul_assoc] using this
  have h₃r : t₃.val * ((1 - e) * (r * (1 - e))) = c₃.val * ((1 - e) * ((s : R) * (1 - e))) := by
    have : t₃.val * ((1 - e) * r * (1 - e)) = c₃.val * ((1 - e) * (s : R) * (1 - e)) :=
      congrArg Subtype.val h₃
    simpa only [mul_assoc] using this
  have hn₀f : (t₁.val * (e * r * (1 - e)) - c₁.val * (e * (s : R) * (1 - e))) * (1 - e) =
      t₁.val * (e * r * (1 - e)) - c₁.val * (e * (s : R) * (1 - e)) := by
    rw [sub_mul]
    simp only [mul_assoc, hff]
  obtain ⟨u, hu, c₂, -, hc₂2, huc⟩ := exists_regular_mul_mem he hdim hsc b hb hinj hA3 hn₀f
  have hucr : u.val * (t₁.val * (e * (r * (1 - e)))) =
      u.val * (c₁.val * (e * ((s : R) * (1 - e)))) + c₂ * ((1 - e) * ((s : R) * (1 - e))) := by
    change u.val * (t₁.val * (e * r * (1 - e)) - c₁.val * (e * (s : R) * (1 - e))) =
      c₂ * ((1 - e) * (s : R) * (1 - e)) at huc
    rw [mul_sub, sub_eq_iff_eq_add'] at huc
    simpa only [mul_assoc] using huc
  -- corner bookkeeping
  have hu_l : e * u.val = u.val := DartLean.Corner.mul_val he u
  have hu_l' : ∀ X, e * (u.val * X) = u.val * X := fun X => by rw [← mul_assoc, hu_l]
  have hfu : ∀ X, (1 - e) * (u.val * X) = 0 := fun X => by
    rw [← mul_assoc, mul_eq_zero_fe he hff hu_l, zero_mul]
  have ht₁_r : t₁.val * e = t₁.val := DartLean.Corner.val_mul he t₁
  have ht₁_f : t₁.val * (1 - e) = 0 := mul_eq_zero_ef he ht₁_r hff
  have zt₁ : ∀ X, t₁.val * ((1 - e) * X) = 0 := fun X => by rw [← mul_assoc, ht₁_f, zero_mul]
  have zc₁ : ∀ X, c₁.val * ((1 - e) * X) = 0 := fun X => by
    rw [← mul_assoc, mul_eq_zero_ef he (DartLean.Corner.val_mul he c₁) hff, zero_mul]
  have hT3_r : t₃.val * (1 - e) = t₃.val := DartLean.Corner.val_mul he.one_sub t₃
  have hT3_l : (1 - e) * t₃.val = t₃.val := DartLean.Corner.mul_val he.one_sub t₃
  have hT3e : t₃.val * e = 0 := mul_eq_zero_fe he hT3_r he.eq
  have zT3 : ∀ X, t₃.val * (e * X) = 0 := fun X => by rw [← mul_assoc, hT3e, zero_mul]
  have zc₂ : ∀ X, c₂ * (e * X) = 0 := fun X => by
    rw [← mul_assoc, mul_eq_zero_fe he hc₂2 he.eq, zero_mul]
  have zc₃ : ∀ X, c₃.val * (e * X) = 0 := fun X => by
    rw [← mul_assoc, mul_eq_zero_fe he (DartLean.Corner.val_mul he.one_sub c₃) he.eq, zero_mul]
  have hr' : r = e * (r * e) + e * (r * (1 - e)) + (1 - e) * (r * (1 - e)) := by
    simpa only [mul_assoc] using peirce hsc r
  have hs' : (s : R) = e * ((s : R) * e) + e * ((s : R) * (1 - e)) +
      (1 - e) * ((s : R) * (1 - e)) := by
    simpa only [mul_assoc] using hs
  -- `t = u t₁ + t₃` is regular.
  have hreg : u.val * t₁.val + t₃.val ∈ nonZeroDivisors R := hS2 _ fun x hx => by
    have hee : e * (x * (u.val * t₁.val)) = 0 := by
      have := congrArg (fun z => e * z * e) hx
      simp only [mul_add, add_mul, mul_zero, zero_mul, mul_assoc, ht₁_r, hT3e] at this
      simpa using this
    have hy₁ : e * x * e = 0 := by
      have h := (Submonoid.mul_mem _ hu ht₁).2 (cornerMk he x) (Subtype.ext ?_)
      · exact congrArg Subtype.val h
      · change e * x * e * (u.val * t₁.val) = 0
        rw [← hee]
        simp only [mul_assoc, hu_l']
    have hff' : (1 - e) * (x * t₃.val) = 0 := by
      have := congrArg (fun z => (1 - e) * z * (1 - e)) hx
      simp only [mul_add, add_mul, mul_zero, zero_mul, mul_assoc, ht₁_f, hT3_r] at this
      simpa using this
    have hy₃ : (1 - e) * x * (1 - e) = 0 := by
      have h := ht₃.2 (cornerMk he.one_sub x) (Subtype.ext ?_)
      · exact congrArg Subtype.val h
      · change (1 - e) * x * (1 - e) * t₃.val = 0
        rw [← hff']
        simp only [mul_assoc, hT3_l]
    have hx' : x = e * x * (1 - e) := by
      conv_lhs => rw [peirce hsc x]
      rw [hy₁, hy₃, zero_add, add_zero]
    have hm : e * x * (1 - e) * t₃.val = 0 := by
      have h := hx
      rw [hx'] at h
      simp only [mul_add, mul_assoc, hfu, mul_zero, zero_add] at h
      simpa only [mul_assoc] using h
    have h0 := eq_zero_of_mul_corner he h7 t₃ ht₃.2 (n := e * x * (1 - e))
      (by rw [mul_assoc, hff]) hm
    rw [hx', h0]
  refine ⟨⟨u.val * t₁.val + t₃.val, hreg⟩, u.val * c₁.val + c₂ + c₃.val, ?_⟩
  change (u.val * t₁.val + t₃.val) * r = (u.val * c₁.val + c₂ + c₃.val) * (s : R)
  rw [hr', hs']
  simp only [add_mul, mul_add, mul_assoc, zt₁, zc₁, zT3, zc₂, zc₃, mul_zero, add_zero,
    zero_add]
  rw [h₁r, h₃r, hucr]
  abel

end Glue

/-! ### The induction -/

/-- **Baer ∧ left linearly compact ⟹ left Ore**, by induction on a bound for the number of
nonzero orthogonal idempotents. -/
theorem exists_ore : ∀ (n : ℕ) (S : Type u) [Ring S], P7 S → IsLinearlyCompact S S → OB S n →
    ∀ (r : S) (s : nonZeroDivisors S), ∃ (u : nonZeroDivisors S) (v : S), (u : S) * r = v * s
  | 0, S, _, _, _, hob, r, s => by
    have := hob.subsingleton
    exact ⟨s, r, Subsingleton.elim _ _⟩
  | n + 1, S, _, h7, hlc, hob, r, s => by
    have hdim : HasFiniteUniformDimension S S := T520 hlc
    have hns : IsLeftNonsingular S := ChattersKhuri.isLeftNonsingular_of_P7 h7
    by_cases hprime : ∀ a b : S, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0
    · exact exists_ore_of_prime hprime hns hdim r s
    obtain ⟨e, he, he0, hsc, hpr⟩ := exists_prime_corner h7 hob.orthogonallyFinite hprime
    -- the prime corner `A = eSe`
    have h7A : P7 he.Corner := MP7_P7 he h7
    have hlcA : IsLinearlyCompact he.Corner he.Corner := MP7_P170 he hlc
    have hdimA : HasFiniteUniformDimension he.Corner he.Corner := T520 hlcA
    have hnsA : IsLeftNonsingular he.Corner := ChattersKhuri.isLeftNonsingular_of_P7 h7A
    have hprimeA : ∀ a b : he.Corner, (∀ r, a * r * b = 0) → a = 0 ∨ b = 0 := by
      intro a b hab
      have h := hpr a.val b.val (DartLean.Corner.val_mul he a) (DartLean.Corner.mul_val he b) fun
        r => by
        have : (a * cornerMk he r * b).val = 0 := congrArg Subtype.val (hab (cornerMk he r))
        exact this
      rcases h with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    -- the corner `B = (1 - e)S(1 - e)`, with fewer orthogonal idempotents
    have h7B : P7 he.one_sub.Corner := MP7_P7 he.one_sub h7
    have hlcB : IsLinearlyCompact he.one_sub.Corner he.one_sub.Corner := MP7_P170 he.one_sub hlc
    have hdimB : HasFiniteUniformDimension he.one_sub.Corner he.one_sub.Corner := T520 hlcB
    have hnsB : IsLeftNonsingular he.one_sub.Corner :=
      ChattersKhuri.isLeftNonsingular_of_P7 h7B
    have hobB : OB he.one_sub.Corner n := hob.corner he.one_sub (by rwa [sub_sub_cancel])
    exact glue he h7 hdim hsc
      (fun _ hs => Goldie.mem_nonZeroDivisors_of_leftAnnihilator_eq_bot hdim hns hs)
      (exists_ore_of_prime hprimeA hnsA hdimA)
      (fun _ ha => Goldie.mem_nonZeroDivisors_of_leftAnnihilator_eq_bot hdimA hnsA ha)
      (fun _ hL => Goldie.exists_mem_nonZeroDivisors_of_isEssential
        (Goldie.semiprime_of_prime hprimeA) hnsA hdimA hL)
      (exists_ore n _ h7B hlcB hobB)
      (fun _ ha => Goldie.mem_nonZeroDivisors_of_leftAnnihilator_eq_bot hdimB hnsB ha) r s

theorem P94_left_of_P7_of_P170_left {R : Type u} [Ring R] (h7 : P7 R) (hlc : P170.left R) :
    P94.left R := by
  have hdim : HasFiniteUniformDimension R R := T520 hlc
  exact ⟨T254Aux.oreSetOfExists (exists_ore _ R h7 hlc (ob_udim hdim))⟩

end T100877

variable {R : Type u} [Ring R]

/-- **T100877, mirrored** (side codes `0 ∧ 3 ⟹ 3`): *Baer ∧ right linearly compact ⟹ right Ore*. -/
theorem T100877_right : P7 R ∧ P170.right R → P94.right R :=
  fun ⟨h7, hlc⟩ => T100877.P94_left_of_P7_of_P170_left (R := Rᵐᵒᵖ) (P7.symmetric h7) hlc

/-- **T100877** (matching `T100877/LOG.yaml`, side codes `0 ∧ 2 ⟹ 2`). -/
@[dart_ring_theorem]
theorem T100877 : P7 R ∧ P170.left R → P94.left R :=
  fun ⟨h7, hlc⟩ => T100877.P94_left_of_P7_of_P170_left h7 hlc

end DartLean
