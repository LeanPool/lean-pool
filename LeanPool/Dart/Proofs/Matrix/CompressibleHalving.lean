/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Annihilators.Singular
public import LeanPool.Dart.Proofs.Regular.VonNeumannRegular

/-! # Extending a bimodule map along a halving: the maximal-quotient-free argument

This file removes the maximal left quotient ring `Q` from the proof of `LOG_000369`
(`DartLean/Slop/RingTheorems/T369.lean`).

## The problem

Let `R` be von Neumann regular and left CS, let `c` be a central idempotent, let `I ≤ R c` be a
two-sided ideal which is *faithful* under `c` (`I a = 0 → c a = 0`), and let `Φ : I → R` be an
`R`-`R`-**bimodule** map.  Berberian's proof of compressibility (3.26/3.27) needs `Φ` to be right
multiplication by a ring element.  Since `I` is an essential left ideal, `Φ` is always right
multiplication by an element of `Q = Q^ℓ_max(R)` — a *central* one, by bimodularity — and the
whole content is that this element already lies in `R`.  Castella
(*Anneaux réguliers de Baer compressibles*, Comm. Algebra 15 (1987), Prop. 1.1) states exactly
this equivalence: a ring is compressible iff every bimodule map out of an idempotent-generated
two-sided ideal extends to the ring, iff `e Z(Q) ∩ R = e Z(R)` for every idempotent `e`.

## The argument

The classical route realizes the element of `Z(Q)` inside `R` by building `Q`, proving Johnson's
theorem, and running Goodearl 13.13–13.17.  The argument below does it **inside `R`**.

Suppose `p` is a "partial isometry" exhibiting `e ≲ c - e` for an idempotent `e ≤ c`, i.e.
`e p = p`, `p e = 0` and `p q = e` for some `q`.  In `Q` the element `π = e + p h` (`h ∈ Z(Q)` the
element realizing `Φ`) is then an *idempotent* — that is the only place where `p ^ 2 = 0` and the
centrality of `h` are used.  Goodearl 13.13 says a regular left CS ring contains all idempotents
of `Q`, and its proof is: `Q π ∩ R` and `Q (1 - π) ∩ R` are closed left ideals of `R` whose sum
is essential, so they split `R`, and `π` is the first component of `1`.

Both left ideals can be written down **without `Q`**:

```
P k = {a | a c = a  ∧  ∀ y ∈ I, Φ y * a * p = y * a * k}
```

is `Q π ∩ R` for `k = c - e` and `Q (c - π) ∩ R` for `k = -e`.  The two are closed (left
nonsingularity: the "defect" is a left-linear map vanishing on an essential left ideal), hence
direct summands (CS); their sum contains `I` — this is the computation
`y = (y e + Φ y * p) + (y (c - e) - Φ y * p)` — hence together with `R (1 - c)` is essential; and
a finitely generated left ideal of a regular ring is a direct summand.  So `c = a + b` with
`a ∈ P (c - e)` and `b ∈ P (-e)`, and adding the two defining identities gives
`Φ y * p = y * (a - e)`, whence `Φ y * e = Φ y * p * q = y * ((a - e) * q)`.

## Contents

* `exists_forall_mul_eq_mul_of_subIso` — the lemma just described: `fun y => Φ y * e` is right
  multiplication, for every idempotent `e ≤ c` with `e ≲ c - e`.
* `exists_forall_mul_eq_mul_of_mul_self_eq_zero` — the same for every **square-zero** element
  `n` of `R c` (take `e = n * n'`), so that the set of `a` for which `fun y => Φ y * a` is right
  multiplication is a two-sided ideal containing every square-zero element of `R c`.
* `exists_forall_eq_mul_of_sum_sqZero` — therefore, if `c` lies in the two-sided ideal generated
  by the square-zero elements of `R c`, then `Φ` itself is right multiplication.

The last hypothesis is Goodearl 13.16 ("a regular right self-injective ring with no nonzero
abelian central idempotents is generated as a ring by its idempotents"), relativized to `c`, and
is the *only* residue of `LOG_000369` that is left.
-/

@[expose] public section

universe u

namespace DartLean



variable {R : Type u} [Ring R]

/-! ### Closedness of the graph ideals -/

/-- **A left-linear "defect" vanishing on an essentially large part of `I` vanishes.**

`d` is left-linear and additive on the two-sided ideal `I`, and `d (y * r) = 0` for all `y ∈ I`
and all `r` in an essential left ideal `E`.  Then `d` vanishes on `I`.

The proof is the standard nonsingularity argument: `K = {y ∈ I | d y = 0}` is a left ideal
containing `I E`, so `K ⊔ R (1 - c)` is essential (`I` is faithful under `c`), so for `w ∈ I` the
left ideal `{s | s w ∈ K ⊔ R (1 - c)}` is essential and annihilates `d w`. -/
theorem forall_eq_zero_of_isEssential_defect (hns : IsLeftNonsingular R)
    {c : R} (hc : IsIdempotentElem c) (hcc : c ∈ Set.center R)
    {I : Ideal R} (hIr : ∀ y ∈ I, ∀ r : R, y * r ∈ I) (hIc : ∀ y ∈ I, y * c = y)
    (hfaith : ∀ a : R, (∀ y ∈ I, y * a = 0) → c * a = 0)
    {d : R → R} (hdl : ∀ s : R, ∀ y ∈ I, d (s * y) = s * d y)
    (hdadd : ∀ y ∈ I, ∀ y' ∈ I, d (y + y') = d y + d y')
    {E : Ideal R} (hE : IsEssential E)
    (hzero : ∀ y ∈ I, ∀ r ∈ E, d (y * r) = 0) :
    ∀ y ∈ I, d y = 0 := by
  classical
  have hccomm : ∀ x : R, x * c = c * x := Semigroup.mem_center_iff.mp hcc
  have hd0 : d 0 = 0 := by
    have h := hdl 0 0 I.zero_mem
    simpa using h
  -- `K = {y ∈ I | d y = 0}`, a left ideal.
  let K : Ideal R :=
    { carrier := {y | y ∈ I ∧ d y = 0}
      zero_mem' := ⟨I.zero_mem, hd0⟩
      add_mem' := fun {a b} ha hb =>
        ⟨I.add_mem ha.1 hb.1, by rw [hdadd a ha.1 b hb.1, ha.2, hb.2, add_zero]⟩
      smul_mem' := fun s a ha => by
        refine ⟨I.smul_mem s ha.1, ?_⟩
        rw [smul_eq_mul, hdl s a ha.1, ha.2, mul_zero] }
  have hKmem : ∀ {y : R}, y ∈ K ↔ y ∈ I ∧ d y = 0 := Iff.rfl
  set J : Ideal R := K ⊔ Ideal.span {1 - c} with hJ
  -- `J ⊓ I ≤ K`
  have hJI : ∀ y ∈ I, y ∈ J → d y = 0 := by
    intro y hyI hyJ
    obtain ⟨k, hk, t, ht, hkt⟩ := Submodule.mem_sup.mp hyJ
    have htI : t ∈ I := by
      have hteq : t = y - k := by rw [← hkt]; abel
      rw [hteq]
      exact I.sub_mem hyI (hKmem.mp hk).1
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp ht
    have ht0 : t = 0 := by
      have h1 : t * c = t := hIc t htI
      rw [← hs] at h1
      have h2 : s * (1 - c) * c = 0 := by
        rw [mul_assoc, sub_mul, one_mul, hc.eq, sub_self, mul_zero]
      rw [h2] at h1
      rw [← hs, ← h1]
    have hyk : y = k := by rw [← hkt, ht0, add_zero]
    rw [hyk]
    exact (hKmem.mp hk).2
  -- `J` is essential.
  have hJess : IsEssential J := by
    intro N hN0 hcon
    obtain ⟨b, hbN, hb0⟩ := (Submodule.ne_bot_iff N).mp hN0
    by_cases hcb : c * b = 0
    · have hbmem : b ∈ J := by
        refine Submodule.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨b, ?_⟩)
        rw [mul_sub, mul_one, hccomm b, hcb, sub_zero]
      have hmem : b ∈ J ⊓ N := ⟨hbmem, hbN⟩
      rw [hcon, Submodule.mem_bot] at hmem
      exact hb0 hmem
    · obtain ⟨r, hr0, hrE⟩ :=
        exists_smul_mem_of_isEssentialIn (isEssentialIn_top_iff.mpr hE) Submodule.mem_top hb0
      rw [smul_eq_mul] at hr0 hrE
      by_cases hcrb : c * (r * b) = 0
      · have hmem : r * b ∈ J ⊓ N := by
          refine ⟨Submodule.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨r * b, ?_⟩), ?_⟩
          · rw [mul_sub, mul_one, hccomm (r * b), hcrb, sub_zero]
          · simpa [smul_eq_mul] using N.smul_mem r hbN
        rw [hcon, Submodule.mem_bot] at hmem
        exact hr0 hmem
      · have hex : ∃ y ∈ I, y * (r * b) ≠ 0 := by
          by_contra hno
          push Not at hno
          exact hcrb (hfaith _ hno)
        obtain ⟨y, hyI, hyne⟩ := hex
        have hmem : y * (r * b) ∈ J ⊓ N := by
          refine ⟨Submodule.mem_sup_left ⟨hIr y hyI (r * b), hzero y hyI (r * b) hrE⟩, ?_⟩
          have hin : (y * r) • b ∈ N := N.smul_mem _ hbN
          simpa [smul_eq_mul, mul_assoc] using hin
        rw [hcon, Submodule.mem_bot] at hmem
        exact hyne hmem
  -- conclude
  intro w hwI
  refine hns (d w) (IsEssential.mono ?_ (essential_comap (LinearMap.toSpanSingleton R R w) hJess))
  intro s hs
  rw [Submodule.mem_comap, LinearMap.toSpanSingleton_apply, smul_eq_mul] at hs
  have hswI : s * w ∈ I := I.smul_mem s hwI
  have hz := hJI _ hswI hs
  rw [hdl s w hwI] at hz
  simpa using hz

/-! ### The graph left ideals -/

/-- **The graph left ideal is a direct summand.**

For each `k : R` the set `{a | a c = a ∧ ∀ y ∈ I, Φ y * a * p = y * a * k}` is a left ideal
(right-linearity of `Φ` and two-sidedness of `I`); it is closed (left nonsingularity, via
`forall_eq_zero_of_isEssential_defect`), hence a direct summand `R g` by CS. -/
theorem exists_isIdempotentElem_graph (hcs : IsCSRing R) (hns : IsLeftNonsingular R)
    {c : R} (hc : IsIdempotentElem c) (hcc : c ∈ Set.center R)
    {I : Ideal R} (hIr : ∀ y ∈ I, ∀ r : R, y * r ∈ I) (hIc : ∀ y ∈ I, y * c = y)
    (hfaith : ∀ a : R, (∀ y ∈ I, y * a = 0) → c * a = 0)
    {Φ : R → R}
    (hadd : ∀ y ∈ I, ∀ y' ∈ I, Φ (y + y') = Φ y + Φ y')
    (hleft : ∀ s : R, ∀ y ∈ I, Φ (s * y) = s * Φ y)
    (hright : ∀ y ∈ I, ∀ r : R, Φ (y * r) = Φ y * r)
    (p k : R) :
    ∃ g : R, IsIdempotentElem g ∧ (g * c = g ∧ ∀ y ∈ I, Φ y * g * p = y * g * k) ∧
      ∀ a : R, a * c = a → (∀ y ∈ I, Φ y * a * p = y * a * k) → ∃ s : R, s * g = a := by
  classical
  let P : Ideal R :=
    { carrier := {a | a * c = a ∧ ∀ y ∈ I, Φ y * a * p = y * a * k}
      zero_mem' := ⟨by noncomm_ring, fun y _ => by noncomm_ring⟩
      add_mem' := fun {a b} ha hb => by
        refine ⟨by rw [add_mul, ha.1, hb.1], fun y hy => ?_⟩
        have h1 := ha.2 y hy
        have h2 := hb.2 y hy
        calc Φ y * (a + b) * p = Φ y * a * p + Φ y * b * p := by noncomm_ring
          _ = y * a * k + y * b * k := by rw [h1, h2]
          _ = y * (a + b) * k := by noncomm_ring
      smul_mem' := fun s a ha => by
        refine ⟨by rw [smul_eq_mul, mul_assoc, ha.1], fun y hy => ?_⟩
        have h1 := ha.2 (y * s) (hIr y hy s)
        rw [hright y hy s] at h1
        rw [smul_eq_mul]
        calc Φ y * (s * a) * p = Φ y * s * a * p := by noncomm_ring
          _ = y * s * a * k := h1
          _ = y * (s * a) * k := by noncomm_ring }
  have hPmem : ∀ {a : R}, a ∈ P ↔ (a * c = a ∧ ∀ y ∈ I, Φ y * a * p = y * a * k) := Iff.rfl
  obtain ⟨D, ⟨D', hcompl⟩, hess⟩ := hcs P
  obtain ⟨g, hg, hDg⟩ := exists_isIdempotentElem_span_eq_of_isCompl hcompl
  -- every element of `D` lies in `P`: the graph ideal is closed
  have hDP : ∀ a ∈ D, a ∈ P := by
    intro a haD
    have hEess : IsEssential (Submodule.comap (LinearMap.toSpanSingleton R R a) P) :=
      isEssential_comap_of_isEssentialIn (LinearMap.toSpanSingleton R R a) hess
        (fun x => D.smul_mem x haD)
    set E : Ideal R := Submodule.comap (LinearMap.toSpanSingleton R R a) P with hEdef
    have hEmem : ∀ {r : R}, r ∈ E → r * a ∈ P := by
      intro r hr
      exact hr
    refine hPmem.mpr ⟨?_, ?_⟩
    · -- `a * c = a`
      have hann : ∀ r ∈ E, r * (a * c - a) = 0 := by
        intro r hr
        have h2 : r * a * c = r * a := (hPmem.mp (hEmem hr)).1
        rw [mul_sub, ← mul_assoc, h2, sub_self]
      have hne : IsEssential (leftAnnihilator {a * c - a}) :=
        IsEssential.mono (fun r hr => by simpa using hann r hr) hEess
      exact sub_eq_zero.mp (hns _ hne)
    · -- the graph identity
      have hd := forall_eq_zero_of_isEssential_defect (d := fun y => Φ y * a * p - y * a * k)
        hns hc hcc hIr hIc hfaith ?_ ?_ hEess ?_
      · intro y hy
        have := hd y hy
        exact sub_eq_zero.mp this
      · intro s y hy
        rw [hleft s y hy]
        noncomm_ring
      · intro y hy y' hy'
        rw [hadd y hy y' hy']
        noncomm_ring
      · intro y hy r hr
        have h1 := (hPmem.mp (hEmem hr)).2 y hy
        rw [hright y hy r]
        rw [sub_eq_zero]
        calc Φ y * r * a * p = Φ y * (r * a) * p := by noncomm_ring
          _ = y * (r * a) * k := h1
          _ = y * r * a * k := by noncomm_ring
  have hPD : P = D := le_antisymm hess.le (fun a ha => hDP a ha)
  refine ⟨g, hg, ?_, ?_⟩
  · refine hDP g ?_
    rw [hDg]
    exact Ideal.mem_span_singleton_self g
  · intro a h1 h2
    have haP : a ∈ P := hPmem.mpr ⟨h1, h2⟩
    rw [hPD, hDg] at haP
    exact Ideal.mem_span_singleton'.mp haP

/-! ### The halving lemma -/

/-- **The halving extension lemma** (`LOG_000369`'s residue, minus Goodearl 13.16).

`R` regular, left CS, left nonsingular; `c` a central idempotent; `I ≤ R c` a two-sided ideal
faithful under `c`; `Φ` an `R`-`R`-bimodule map on `I`.  If the idempotent `e ≤ c` satisfies
`e ≲ c - e` — witnessed by `p` with `e p = p`, `p e = 0`, `p q = e` — then `fun y => Φ y * e` is
right multiplication by a ring element.

No maximal quotient ring, no injective hull, no self-injectivity. -/
theorem exists_forall_mul_eq_mul_of_subIso (hreg : IsVonNeumannRegular R) (hcs : IsCSRing R)
    (hns : IsLeftNonsingular R)
    {c : R} (hc : IsIdempotentElem c) (hcc : c ∈ Set.center R)
    {I : Ideal R} (hIr : ∀ y ∈ I, ∀ r : R, y * r ∈ I) (hIc : ∀ y ∈ I, y * c = y)
    (hfaith : ∀ a : R, (∀ y ∈ I, y * a = 0) → c * a = 0)
    {Φ : R → R}
    (hadd : ∀ y ∈ I, ∀ y' ∈ I, Φ (y + y') = Φ y + Φ y')
    (hleft : ∀ s : R, ∀ y ∈ I, Φ (s * y) = s * Φ y)
    (hright : ∀ y ∈ I, ∀ r : R, Φ (y * r) = Φ y * r)
    {e p q : R} (he : IsIdempotentElem e) (hec : e * c = e)
    (hep : e * p = p) (hpe : p * e = 0) (hpq : p * q = e) :
    ∃ z : R, ∀ y ∈ I, Φ y * e = y * z := by
  classical
  have hccomm : ∀ x : R, x * c = c * x := Semigroup.mem_center_iff.mp hcc
  have hce : c * e = e := by rw [← hccomm e]; exact hec
  have hcp : c * p = p := by rw [← hep, ← mul_assoc, hce]
  have hpc : p * c = p := by rw [hccomm p]; exact hcp
  have hpp : p * p = 0 := by
    calc p * p = p * (e * p) := by rw [hep]
      _ = p * e * p := by noncomm_ring
      _ = 0 := by rw [hpe, zero_mul]
  have hΦc : ∀ y ∈ I, Φ y * c = Φ y := by
    intro y hy
    rw [← hright y hy c, hIc y hy]
  have hΦmul : ∀ w ∈ I, ∀ y ∈ I, Φ w * y = w * Φ y := by
    intro w hw y hy
    rw [← hright w hw y, hleft w y hy]
  -- the two graph ideals
  obtain ⟨g, hg, hgP, hgen⟩ := exists_isIdempotentElem_graph hcs hns hc hcc hIr hIc hfaith
    hadd hleft hright p (c - e)
  obtain ⟨g', hg', hg'P, hgen'⟩ := exists_isIdempotentElem_graph hcs hns hc hcc hIr hIc hfaith
    hadd hleft hright p (-e)
  -- `I` lands in the sum of the two graph ideals
  have hsplit : ∀ y ∈ I, ∃ a b : R, y = a + b ∧
      (a * c = a ∧ ∀ w ∈ I, Φ w * a * p = w * a * (c - e)) ∧
      (b * c = b ∧ ∀ w ∈ I, Φ w * b * p = w * b * (-e)) := by
    intro y hy
    refine ⟨y * e + Φ y * p, y * (c - e) - Φ y * p, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · calc y = y * c := (hIc y hy).symm
        _ = y * e + Φ y * p + (y * (c - e) - Φ y * p) := by noncomm_ring
    · rw [add_mul, mul_assoc y e c, hec, mul_assoc (Φ y) p c, hpc]
    · intro w hw
      have hcomm : Φ w * y = w * Φ y := hΦmul w hw y hy
      have h1 : e * (c - e) = 0 := by rw [mul_sub, hec, he.eq, sub_self]
      have h2 : p * (c - e) = p := by rw [mul_sub, hpc, hpe, sub_zero]
      have hL : Φ w * (y * e + Φ y * p) * p = Φ w * y * p := by
        have hexp : Φ w * (y * e + Φ y * p) * p
            = Φ w * y * (e * p) + Φ w * Φ y * (p * p) := by noncomm_ring
        rw [hexp, hep, hpp, mul_zero, add_zero]
      have hR : w * (y * e + Φ y * p) * (c - e) = w * Φ y * p := by
        have hexp : w * (y * e + Φ y * p) * (c - e)
            = w * y * (e * (c - e)) + w * Φ y * (p * (c - e)) := by noncomm_ring
        rw [hexp, h1, h2, mul_zero, zero_add]
      rw [hL, hR, hcomm]
    · rw [sub_mul, mul_assoc y (c - e) c, mul_assoc (Φ y) p c, hpc, sub_mul, hc.eq, hec]
    · intro w hw
      have h1 : (c - e) * p = 0 := by rw [sub_mul, hcp, hep, sub_self]
      have h2 : (c - e) * e = 0 := by rw [sub_mul, hce, he.eq, sub_self]
      have h3 : (c - e) * (-e) = 0 := by rw [mul_neg, h2, neg_zero]
      have h4 : p * (-e) = 0 := by rw [mul_neg, hpe, neg_zero]
      have hL : Φ w * (y * (c - e) - Φ y * p) * p = 0 := by
        have hexp : Φ w * (y * (c - e) - Φ y * p) * p
            = Φ w * y * ((c - e) * p) - Φ w * Φ y * (p * p) := by noncomm_ring
        rw [hexp, h1, hpp, mul_zero, mul_zero, sub_zero]
      have hR : w * (y * (c - e) - Φ y * p) * (-e) = 0 := by
        have hexp : w * (y * (c - e) - Φ y * p) * (-e)
            = w * y * ((c - e) * (-e)) - w * Φ y * (p * (-e)) := by noncomm_ring
        rw [hexp, h3, h4, mul_zero, mul_zero, sub_zero]
      rw [hL, hR]
  -- the sum of the two summands and `R (1 - c)` is essential, hence everything
  set M : Ideal R := (Ideal.span {g} ⊔ Ideal.span {g'}) ⊔ Ideal.span {1 - c} with hM
  have hIM : ∀ y ∈ I, y ∈ M := by
    intro y hy
    obtain ⟨a, b, hyab, ha, hb⟩ := hsplit y hy
    obtain ⟨s, hs⟩ := hgen a ha.1 ha.2
    obtain ⟨t, ht⟩ := hgen' b hb.1 hb.2
    rw [hyab]
    refine Submodule.mem_sup_left (Submodule.add_mem _ ?_ ?_)
    · exact Submodule.mem_sup_left (Ideal.mem_span_singleton'.mpr ⟨s, hs⟩)
    · exact Submodule.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨t, ht⟩)
  have hMess : IsEssential M := by
    intro N hN0 hcon
    obtain ⟨b, hbN, hb0⟩ := (Submodule.ne_bot_iff N).mp hN0
    by_cases hcb : c * b = 0
    · have hmem : b ∈ M ⊓ N := by
        refine ⟨Submodule.mem_sup_right (Ideal.mem_span_singleton'.mpr ⟨b, ?_⟩), hbN⟩
        rw [mul_sub, mul_one, hccomm b, hcb, sub_zero]
      rw [hcon, Submodule.mem_bot] at hmem
      exact hb0 hmem
    · have hex : ∃ y ∈ I, y * b ≠ 0 := by
        by_contra hno
        push Not at hno
        exact hcb (hfaith _ hno)
      obtain ⟨y, hyI, hyne⟩ := hex
      have hmem : y * b ∈ M ⊓ N := by
        refine ⟨?_, by simpa [smul_eq_mul] using N.smul_mem y hbN⟩
        have : y * b ∈ I := hIr y hyI b
        exact hIM _ this
      rw [hcon, Submodule.mem_bot] at hmem
      exact hyne hmem
  have hMfg : M.FG := by
    rw [hM]
    exact ((Submodule.fg_span_singleton g).sup (Submodule.fg_span_singleton g')).sup
      (Submodule.fg_span_singleton (1 - c))
  obtain ⟨m, hm, hMm⟩ := exists_isIdempotentElem_span_eq_of_fg hreg M hMfg
  have hm1 : m = 1 := by
    by_contra hne
    have hne' : (1 : R) - m ≠ 0 := fun h => hne (sub_eq_zero.mp h).symm
    have hbot : (Ideal.span {m} : Ideal R) ⊓ Ideal.span {1 - m} = ⊥ :=
      (isCompl_span_singleton_idempotent hm).inf_eq_bot
    refine hMess (Ideal.span {1 - m}) ?_ ?_
    · rw [Submodule.ne_bot_iff]
      exact ⟨1 - m, Ideal.mem_span_singleton_self _, hne'⟩
    · rw [hMm]; exact hbot
  have h1M : (1 : R) ∈ M := by rw [hMm, ← hm1]; exact Ideal.mem_span_singleton_self m
  -- extract `c = a + b`
  obtain ⟨x, hx, t, ht, hxt⟩ := Submodule.mem_sup.mp h1M
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
  obtain ⟨sa, hsa⟩ := Ideal.mem_span_singleton'.mp ha
  obtain ⟨sb, hsb⟩ := Ideal.mem_span_singleton'.mp hb
  obtain ⟨st, hst⟩ := Ideal.mem_span_singleton'.mp ht
  have haP : a * c = a ∧ ∀ w ∈ I, Φ w * a * p = w * a * (c - e) := by
    refine ⟨by rw [← hsa, mul_assoc, hgP.1], fun w hw => ?_⟩
    have h2 := hgP.2 (w * sa) (hIr w hw sa)
    rw [hright w hw sa] at h2
    rw [← hsa]
    calc Φ w * (sa * g) * p = Φ w * sa * g * p := by noncomm_ring
      _ = w * sa * g * (c - e) := h2
      _ = w * (sa * g) * (c - e) := by noncomm_ring
  have hbP : b * c = b ∧ ∀ w ∈ I, Φ w * b * p = w * b * (-e) := by
    refine ⟨by rw [← hsb, mul_assoc, hg'P.1], fun w hw => ?_⟩
    rw [← hsb]
    have h2 := hg'P.2 (w * sb) (hIr w hw sb)
    rw [hright w hw sb] at h2
    calc Φ w * (sb * g') * p = Φ w * sb * g' * p := by noncomm_ring
      _ = w * sb * g' * (-e) := h2
      _ = w * (sb * g') * (-e) := by noncomm_ring
  have hcab : c = a + b := by
    have h1 : (1 : R) * c = (a + b + t) * c := by rw [hab, hxt]
    have h2 : t * c = 0 := by rw [← hst, mul_assoc, sub_mul, one_mul, hc.eq, sub_self, mul_zero]
    rw [one_mul, add_mul, add_mul, h2, add_zero, haP.1, hbP.1] at h1
    exact h1
  -- the final computation
  refine ⟨(a - e) * q, fun y hy => ?_⟩
  have key : Φ y * p = y * (a - e) := by
    have h1 := haP.2 y hy
    have h2 := hbP.2 y hy
    have h3 : Φ y * (a + b) * p = y * a * (c - e) + y * b * (-e) := by
      calc Φ y * (a + b) * p = Φ y * a * p + Φ y * b * p := by noncomm_ring
        _ = y * a * (c - e) + y * b * (-e) := by rw [h1, h2]
    rw [← hcab] at h3
    have h4 : Φ y * c * p = Φ y * p := by rw [hΦc y hy]
    rw [h4] at h3
    have h5 : y * a * (c - e) + y * b * (-e) = y * (a * c) - y * (a + b) * e := by noncomm_ring
    rw [h5, ← hcab, haP.1] at h3
    have h6 : y * c * e = y * e := by rw [hIc y hy]
    calc Φ y * p = y * a - y * c * e := by rw [h3]
      _ = y * a - y * e := by rw [h6]
      _ = y * (a - e) := by noncomm_ring
  calc Φ y * e = Φ y * (p * q) := by rw [hpq]
    _ = Φ y * p * q := by noncomm_ring
    _ = y * (a - e) * q := by rw [key]
    _ = y * ((a - e) * q) := by noncomm_ring

/-! ### Square-zero elements -/

/-- **Every square-zero element of `R c` is a "good" multiplier.**

If `n ∈ R c` has `n * n = 0`, then `fun y => Φ y * n` is right multiplication by a ring element:
regularity gives `n'` with `n n' n = n`, and `e = n n'` is an idempotent with `e n = n`,
`e ≲ c - e` (witnessed by `p = n`, `q = n'`), so `exists_forall_mul_eq_mul_of_subIso` applies. -/
theorem exists_forall_mul_eq_mul_of_mul_self_eq_zero (hreg : IsVonNeumannRegular R)
    (hcs : IsCSRing R) (hns : IsLeftNonsingular R)
    {c : R} (hc : IsIdempotentElem c) (hcc : c ∈ Set.center R)
    {I : Ideal R} (hIr : ∀ y ∈ I, ∀ r : R, y * r ∈ I) (hIc : ∀ y ∈ I, y * c = y)
    (hfaith : ∀ a : R, (∀ y ∈ I, y * a = 0) → c * a = 0)
    {Φ : R → R}
    (hadd : ∀ y ∈ I, ∀ y' ∈ I, Φ (y + y') = Φ y + Φ y')
    (hleft : ∀ s : R, ∀ y ∈ I, Φ (s * y) = s * Φ y)
    (hright : ∀ y ∈ I, ∀ r : R, Φ (y * r) = Φ y * r)
    {n : R} (hnc : n * c = n) (hn : n * n = 0) :
    ∃ z : R, ∀ y ∈ I, Φ y * n = y * z := by
  classical
  have hccomm : ∀ x : R, x * c = c * x := Semigroup.mem_center_iff.mp hcc
  obtain ⟨n₀, hn₀⟩ := hreg n
  -- normalise the quasi-inverse into the corner `c R c`
  set n' : R := c * n₀ * c with hn'
  have hnn' : n * n' * n = n := by
    have h1 : n * (c * n₀ * c) * n = n * n₀ * n := by
      calc n * (c * n₀ * c) * n = (n * c) * n₀ * (c * n) := by noncomm_ring
        _ = n * n₀ * (c * n) := by rw [hnc]
        _ = n * n₀ * (n * c) := by rw [hccomm n]
        _ = n * n₀ * n := by rw [hnc]
    rw [hn', h1, ← hn₀]
  set e : R := n * n' with he'
  have he : IsIdempotentElem e := by
    change n * n' * (n * n') = n * n'
    calc n * n' * (n * n') = (n * n' * n) * n' := by noncomm_ring
      _ = n * n' := by rw [hnn']
  have hn'c : n' * c = n' := by rw [hn', mul_assoc, hc.eq]
  have hec : e * c = e := by rw [he', mul_assoc, hn'c]
  have hep : e * n = n := by rw [he', hnn']
  have hne : n * e = 0 := by
    rw [he', ← mul_assoc, hn, zero_mul]
  obtain ⟨z, hz⟩ := exists_forall_mul_eq_mul_of_subIso hreg hcs hns hc hcc hIr hIc hfaith
    hadd hleft hright he hec hep hne (q := n') rfl
  refine ⟨z * n, fun y hy => ?_⟩
  have h1 := hz y hy
  calc Φ y * n = Φ y * (e * n) := by rw [hep]
    _ = Φ y * e * n := by noncomm_ring
    _ = y * z * n := by rw [h1]
    _ = y * (z * n) := by noncomm_ring

/-- The candidate multipliers form a two-sided ideal, so a sum `∑ aᵢ nᵢ bᵢ` of square-zero
elements is again one. -/
theorem exists_forall_mul_eq_mul_sum {Φ : R → R} {I : Ideal R}
    (hright : ∀ y ∈ I, ∀ r : R, Φ (y * r) = Φ y * r)
    (hIr : ∀ y ∈ I, ∀ r : R, y * r ∈ I)
    {m : ℕ} {t : Fin m → R} (ht : ∀ i, ∃ z : R, ∀ y ∈ I, Φ y * t i = y * z)
    (a b : Fin m → R) :
    ∃ z : R, ∀ y ∈ I, Φ y * (∑ i, a i * t i * b i) = y * z := by
  classical
  choose z hzt using ht
  refine ⟨∑ i, a i * z i * b i, fun y hy => ?_⟩
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : Φ (y * a i) * t i = y * a i * z i := hzt i (y * a i) (hIr y hy (a i))
  rw [hright y hy (a i)] at h1
  calc Φ y * (a i * t i * b i) = (Φ y * a i * t i) * b i := by noncomm_ring
    _ = (y * a i * z i) * b i := by rw [h1]
    _ = y * (a i * z i * b i) := by noncomm_ring

/-- **The extension theorem.**  If the central idempotent `c` lies in the two-sided ideal
generated by the square-zero elements of `R c`, then every `R`-`R`-bimodule map `Φ` out of a
two-sided ideal `I ≤ R c` faithful under `c` is right multiplication by a ring element.

The hypothesis on `c` is Goodearl 13.16 relativized: a regular, left CS ring with no nonzero
abelian central idempotent below `c` is generated, as a ring, by its idempotents — equivalently
here, by its square-zero elements. -/
theorem exists_forall_eq_mul_of_sum_sqZero (hreg : IsVonNeumannRegular R) (hcs : IsCSRing R)
    (hns : IsLeftNonsingular R)
    {c : R} (hc : IsIdempotentElem c) (hcc : c ∈ Set.center R)
    {I : Ideal R} (hIr : ∀ y ∈ I, ∀ r : R, y * r ∈ I) (hIc : ∀ y ∈ I, y * c = y)
    (hfaith : ∀ a : R, (∀ y ∈ I, y * a = 0) → c * a = 0)
    {Φ : R → R}
    (hadd : ∀ y ∈ I, ∀ y' ∈ I, Φ (y + y') = Φ y + Φ y')
    (hleft : ∀ s : R, ∀ y ∈ I, Φ (s * y) = s * Φ y)
    (hright : ∀ y ∈ I, ∀ r : R, Φ (y * r) = Φ y * r)
    {m : ℕ} {t a b : Fin m → R} (htc : ∀ i, t i * c = t i) (ht : ∀ i, t i * t i = 0)
    (hsum : ∑ i, a i * t i * b i = c) :
    ∃ z : R, ∀ y ∈ I, Φ y = y * z := by
  obtain ⟨z, hz⟩ := exists_forall_mul_eq_mul_sum hright hIr
    (fun i => exists_forall_mul_eq_mul_of_mul_self_eq_zero hreg hcs hns hc hcc hIr hIc hfaith
      hadd hleft hright (htc i) (ht i)) a b
  refine ⟨z, fun y hy => ?_⟩
  have h1 := hz y hy
  rw [hsum] at h1
  rw [← h1, ← hright y hy c, hIc y hy]

end DartLean
