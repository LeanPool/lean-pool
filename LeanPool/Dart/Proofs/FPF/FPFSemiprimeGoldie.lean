/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.FPF.FPFMaxQuotientAbelian
public import LeanPool.Dart.Proofs.FPF.SemiperfectSemiprimeFPF
public import LeanPool.Dart.Proofs.RingProperties.P86.Def
public import LeanPool.Dart.Proofs.RingProperties.P9.Def
public import LeanPool.Dart.Proofs.RingProperties.P38.Def
public import LeanPool.Dart.Proofs.RingProperties.P39.Def

/-! # Semiprime FPF rings with finitely many central idempotents are Goldie on both sides

C. Faith and S. Page, *FPF Ring Theory: Faithful Modules and Generators of Mod-R*, LMS Lecture
Note Series 88, Cambridge Univ. Press (1984): **Theorem 3.4(1)** (a semiprime right FPF ring with
no infinite set of orthogonal central idempotents is a finite product of prime right FPF rings),
**Theorem 3.16A** (the maximal quotient ring of a nonsingular right FPF ring is also the maximal
quotient ring on the other side) and **Corollary 3.16B** (Page: a prime right FPF ring is left
and right Goldie).  Everything is proved here **left-handed** (left FPF), without forming the
product decomposition of 3.4(1):

* `P85_left_of_denominators` — an abstract finite-uniform-dimension criterion: if `B ↪ Q`, `Q`
  is left Noetherian, and the elements of `Q` have "left denominators" in a filter of left ideals
  of `B` that annihilate no nonzero element of `Q`, then `B` has finite left uniform dimension
  (independent left ideals `Iₙ` of `B` give independent left ideals `Q Iₙ` of `Q`).
* `exists_mul_ofRing_eq` — **Faith–Page 3.16A, left-handed, semiprime version**: for a semiprime
  left FPF ring `B` and `0 ≠ y ∈ Q = Qˡ_max(B)` there is `x ∈ B` with `0 ≠ y x ∈ B`.  Proof: with
  `e = w y` idempotent, `y = y e`, the module `M = B e + B y ⊆ Q`, plus `B u` for the central
  idempotent `u` of `SPFPF.exists_central_idem` (which makes `M × B u` faithful), is a generator;
  a map `g` with `g(y) ≠ 0` gives `x = g(e)`, `y x = g(y)`.
* `isSemisimpleRing_of_fpf` — `Q` is semisimple Artinian: `Q` has a full abelian idempotent `G`
  (`FPFQuot.exists_full_abelianIdem_maxLeftQuotientRing`); an infinite orthogonal family of
  nonzero idempotents of `GQG` would give an infinite orthogonal family of nonzero central
  idempotents of `B` (via `SPFPF.exists_central_idem`); so `G` is a finite sum of atoms `g` of
  the Boolean algebra of idempotents of `GQG`, each `Q g` is a minimal left ideal, and
  `Q = ∑ Q g bᵢ`.
* `P86_left_and_right_of_fpf` — semiprime + left FPF + no infinite orthogonal family of nonzero
  central idempotents ⟹ **left and right Goldie**.  Left: dense left denominators in `Qˡ_max`.
  Right: `B` is right nonsingular (Faith–Page 3.6, `FPFQ.isLeftNonsingular_op`) and by 3.16A the
  right "denominator ideals" `{t | q t ∈ B}` are essential right ideals, so the same criterion
  applies to `Bᵐᵒᵖ ⊆ Qᵐᵒᵖ`.  ACC on annihilators follows from nonsingularity
  (`wellFoundedGT_leftAnnihilator_of_isLeftNonsingular`).
* `P9_of_fpf_of_P38` — a semiprime left FPF ring with no nontrivial central idempotents is
  prime (the 3.4(1) dichotomy, via `SPFPF.exists_central_idem`).
-/

@[expose] public section



namespace DartLean

universe u

namespace FPFGoldie

open MaxLeftQuotientRing MulOpposite

/-! ### An abstract finite uniform dimension criterion -/

section Denominators

variable {B : Type u} [Ring B] {Q : Type*} [Ring Q] (ι : B →+* Q)

/-- Elements of the `Q`-span of `ι '' X` are brought back into `ι '' X` by a common "denominator"
left ideal from the filter `𝒟`. -/
theorem exists_den_of_mem_span (𝒟 : Submodule B B → Prop) (htop : 𝒟 ⊤)
    (hinf : ∀ D E, 𝒟 D → 𝒟 E → 𝒟 (D ⊓ E))
    (hden : ∀ (q : Q) (D : Submodule B B), 𝒟 D →
      ∃ E, 𝒟 E ∧ ∀ e ∈ E, ∃ d ∈ D, ι e * q = ι d)
    (X : Submodule B B) {x : Q} (hx : x ∈ Submodule.span Q (ι '' X)) :
    ∃ D, 𝒟 D ∧ ∀ d ∈ D, ∃ y ∈ X, ι d * x = ι y := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact ⟨⊤, htop, fun d _ => ⟨d * i, X.smul_mem d hi, by rw [map_mul]⟩⟩
  | zero => exact ⟨⊤, htop, fun d _ => ⟨0, X.zero_mem, by simp⟩⟩
  | add x x' _ _ ih ih' =>
    obtain ⟨D, hD, h⟩ := ih
    obtain ⟨D', hD', h'⟩ := ih'
    refine ⟨D ⊓ D', hinf D D' hD hD', fun d hd => ?_⟩
    obtain ⟨y, hy, hyx⟩ := h d hd.1
    obtain ⟨y', hy', hyx'⟩ := h' d hd.2
    exact ⟨y + y', X.add_mem hy hy', by rw [mul_add, hyx, hyx', map_add]⟩
  | smul q x _ ih =>
    obtain ⟨D, hD, h⟩ := ih
    obtain ⟨E, hE, hqE⟩ := hden q D hD
    refine ⟨E, hE, fun e he => ?_⟩
    obtain ⟨d, hd, hed⟩ := hqE e he
    obtain ⟨y, hy, hyx⟩ := h d hd
    exact ⟨y, hy, by rw [smul_eq_mul, ← mul_assoc, hed, hyx]⟩

/-- **Abstract finite uniform dimension criterion.**  Let `ι : B → Q` be an injective ring map
into a left Noetherian ring, and `𝒟` a filter of left ideals of `B` such that every `q ∈ Q` has
left denominators in `𝒟` (relative to any member of `𝒟`) and no member of `𝒟` annihilates a
nonzero element of `Q` from the left.  Then `B` has finite left uniform dimension. -/
theorem P85_left_of_denominators (hι : Function.Injective ι) [IsNoetherianRing Q]
    (𝒟 : Submodule B B → Prop) (htop : 𝒟 ⊤) (hinf : ∀ D E, 𝒟 D → 𝒟 E → 𝒟 (D ⊓ E))
    (hden : ∀ (q : Q) (D : Submodule B B), 𝒟 D →
      ∃ E, 𝒟 E ∧ ∀ e ∈ E, ∃ d ∈ D, ι e * q = ι d)
    (hzero : ∀ (D : Submodule B B) (q : Q), 𝒟 D → (∀ d ∈ D, ι d * q = 0) → q = 0) :
    P85.left B := by
  rintro ⟨I, hI0, hIind⟩
  let J : ℕ → Submodule Q Q := fun n => Submodule.span Q (ι '' I n)
  have hJ0 : ∀ n, J n ≠ ⊥ := fun n => by
    obtain ⟨i, hi, hi0⟩ := (Submodule.ne_bot_iff _).1 (hI0 n)
    refine (Submodule.ne_bot_iff _).2 ⟨ι i, Submodule.subset_span ⟨i, hi, rfl⟩, fun h => hi0 ?_⟩
    exact hι (by rw [h, map_zero])
  have hJind : iSupIndep J := by
    rw [iSupIndep_def]
    intro n
    rw [Submodule.disjoint_def]
    intro x hx hx'
    set K : Submodule B B := ⨆ m, ⨆ (_ : m ≠ n), I m with hK
    have hle : (⨆ m, ⨆ (_ : m ≠ n), J m) ≤ Submodule.span Q (ι '' (K : Set B)) := by
      refine iSup₂_le fun m hm => Submodule.span_mono (Set.image_mono ?_)
      exact SetLike.coe_subset_coe.2 (le_iSup₂ (f := fun m (_ : m ≠ n) => I m) m hm)
    obtain ⟨D, hD, h⟩ := exists_den_of_mem_span ι 𝒟 htop hinf hden (I n) hx
    obtain ⟨D', hD', h'⟩ := exists_den_of_mem_span ι 𝒟 htop hinf hden K (hle hx')
    refine hzero (D ⊓ D') x (hinf D D' hD hD') fun d hd => ?_
    obtain ⟨y, hy, hyx⟩ := h d hd.1
    obtain ⟨y', hy', hyx'⟩ := h' d hd.2
    have hyy : y = y' := hι (hyx.symm.trans hyx')
    have hdisj := (iSupIndep_def.1 hIind) n
    rw [Submodule.disjoint_def] at hdisj
    rw [hyx, hdisj y hy (hyy ▸ hy'), map_zero]
  have hfin := Submodule.finite_ne_bot_of_iSupIndep hJind
  have : {n | J n ≠ ⊥} = Set.univ := Set.eq_univ_of_forall hJ0
  rw [this] at hfin
  exact Set.infinite_univ hfin

end Denominators

/-! ### Faith–Page 3.16A: right density of `B` in `Qˡ_max(B)` -/

section Density

variable {B : Type u} [Ring B]

/-- Every element of the span of `{e, y}` with `e = w y` is a left multiple of `y` in `Q`. -/
theorem exists_eq_mul_of_mem_span {w y m : MaxLeftQuotientRing B}
    (hm : m ∈ @Submodule.span B _ _ _ (ofRing : B →+* MaxLeftQuotientRing B).toModule
      {w * y, y}) : ∃ p, m = p * y := by
  let _ : Module B (MaxLeftQuotientRing B) := (ofRing : B →+* MaxLeftQuotientRing B).toModule
  induction hm using Submodule.span_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨w, rfl⟩
    · exact ⟨1, (one_mul _).symm⟩
  | zero => exact ⟨0, (zero_mul _).symm⟩
  | add x x' _ _ ih ih' =>
    obtain ⟨p, rfl⟩ := ih
    obtain ⟨p', rfl⟩ := ih'
    exact ⟨p + p', (add_mul _ _ _).symm⟩
  | smul b x _ ih =>
    obtain ⟨p, rfl⟩ := ih
    exact ⟨ofRing b * p, (mul_assoc _ _ _).symm⟩

/-- **Faith–Page, *FPF Ring Theory*, Theorem 3.16A (Page 1983)**, left-handed, for semiprime
rings: if `B` is semiprime and left FPF and `0 ≠ y ∈ Qˡ_max(B)`, there is `x ∈ B` with
`0 ≠ y x ∈ B`. -/
theorem exists_mul_ofRing_eq (hsp : P11 B) (hfpf : P79.{u}.left B) (hns : IsLeftNonsingular B)
    {y : MaxLeftQuotientRing B} (hy : y ≠ 0) :
    ∃ x z : B, z ≠ 0 ∧ y * ofRing x = ofRing z := by
  classical
  let _ : Module B (MaxLeftQuotientRing B) := (ofRing : B →+* MaxLeftQuotientRing B).toModule
  have hsmul : ∀ (b : B) (q : MaxLeftQuotientRing B), b • q = ofRing b * q := fun _ _ => rfl
  obtain ⟨w, hw⟩ := isVonNeumannRegular hns y
  set e := w * y with he_def
  have hye : y * e = y := by rw [he_def, ← mul_assoc, ← hw]
  set M : Submodule B (MaxLeftQuotientRing B) := Submodule.span B {e, y} with hM
  have heM : e ∈ M := Submodule.subset_span (Set.mem_insert _ _)
  have hyM : y ∈ M := Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  -- the two-sided ideal generated by the numerators of `y`
  let T : TwoSidedIdeal B := TwoSidedIdeal.span {b | ∃ d : B, ofRing d * y = ofRing b}
  obtain ⟨u, hu, hucent, hTu, hTz⟩ := SPFPF.exists_central_idem hsp hfpf T
  set U : Submodule B B := Submodule.span B {u} with hU
  have huU : u ∈ U := Submodule.mem_span_singleton_self u
  -- `M × B u` is faithful
  have hfaith : FaithfulSMul B (M × U) := by
    refine ⟨fun {r₁ r₂} h => sub_eq_zero.1 ?_⟩
    set r := r₁ - r₂
    have h0 : ∀ m : M × U, r • m = 0 := fun m => by
      have := h m; rw [← sub_eq_zero] at this; exact (sub_smul r₁ r₂ m).trans this
    have hry : ∀ d : B, ofRing (r * d) * y = 0 := fun d => by
      have := congrArg (fun m : M × U => (m.1 : MaxLeftQuotientRing B))
        (h0 (d • ⟨y, hyM⟩, 0))
      simpa [hsmul, mul_assoc] using this
    -- `r T = 0`
    have hrT : ∀ t ∈ T, r * t = 0 := by
      intro t ht
      suffices ∀ a, r * a * t = 0 by simpa using this 1
      induction ht using TwoSidedIdeal.span_induction with
      | mem x hx =>
        obtain ⟨d, hd⟩ := hx
        intro a
        apply ofRing_injective
        rw [map_mul, ← hd, ← mul_assoc, ← map_mul, mul_assoc r a d, hry, map_zero]
      | zero => intro a; rw [mul_zero]
      | add x x' _ _ ih ih' => intro a; rw [mul_add, ih, ih', add_zero]
      | neg x _ ih => intro a; rw [mul_neg, ih, neg_zero]
      | left_absorb c x _ ih => intro a; simpa [mul_assoc] using ih (a * c)
      | right_absorb c x _ ih => intro a; rw [← mul_assoc, ih, zero_mul]
    have hru : r * u = r := hTz r fun t ht => DartLean.SPFPF.mul_eq_zero_of_mul_eq_zero hsp hrT t ht
    have hru0 : r * u = 0 := by
      have := congrArg (fun m : M × U => (m.2 : B)) (h0 (0, ⟨u, huU⟩))
      simpa using this
    rw [← hru, hru0]
  have hfin : Module.Finite B (M × U) := by
    have : Module.Finite B M := Module.Finite.iff_fg.2 (Submodule.fg_span (Set.toFinite _))
    have : Module.Finite B U := Module.Finite.iff_fg.2 (Submodule.fg_span_singleton u)
    infer_instance
  obtain ⟨n, g, v, hsum⟩ := FaithPage.exists_trace_eq_one (hfpf (M × U) hfin hfaith)
  -- some map does not kill `y`
  have hex : ∃ h : M × U →ₗ[B] B, h (⟨y, hyM⟩, 0) ≠ 0 := by
    by_contra hall
    push Not at hall
    -- every map vanishes on `M × 0`
    have hM0 : ∀ (h : M × U →ₗ[B] B) (m : M), h (m, 0) = 0 := by
      intro h m
      obtain ⟨p, hp⟩ := exists_eq_mul_of_mem_span m.property
      obtain ⟨f, rfl⟩ := mk_surjective p
      refine hns _ (IsEssential.mono (fun s hs => ?_) f.dense.isEssential)
      rw [mem_leftAnnihilator_singleton]
      have hsm : s • ((m, 0) : M × U) = (f.toFun s) • ((⟨y, hyM⟩, 0) : M × U) := by
        refine Prod.ext (Subtype.ext ?_) (by simp)
        change ofRing s * (m : MaxLeftQuotientRing B) = ofRing (f.toFun s) * y
        rw [hp, ← mul_assoc, ofRing_mul_mk f hs]
      rw [← smul_eq_mul, ← h.map_smul, hsm, h.map_smul, hall h, smul_zero]
    -- so the trace of `M × B u` lies in `B u`
    have hval : ∀ (h : M × U →ₗ[B] B) (m : M × U), h m = h m * u := by
      intro h m
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 m.2.property
      have hm : m = (m.1, 0) + a • ((0 : M), ⟨u, huU⟩) :=
        Prod.ext (by simp) (Subtype.ext (by
          simp only [Prod.smul_mk, smul_zero, SetLike.mk_smul_mk, smul_eq_mul, Prod.mk_add_mk,
            add_zero, zero_add]
          rw [← ha, smul_eq_mul]))
      have hu' : h ((0 : M), ⟨u, huU⟩) = u * h ((0 : M), ⟨u, huU⟩) := by
        rw [← smul_eq_mul, ← h.map_smul]
        congr 1
        exact Prod.ext (by simp) (Subtype.ext (by simp [hu.eq]))
      rw [hm, map_add, hM0, zero_add, h.map_smul, smul_eq_mul, hu', mul_assoc a, mul_assoc u,
        hucent, ← mul_assoc u u, hu.eq]
    have h1u : (1 : B) = 1 * u := by
      rw [← hsum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => hval (g i) (v i)
    rw [one_mul] at h1u
    obtain ⟨d, b, hdb, hb⟩ := exists_ofRing_mul_eq_ne_zero hy
    have hbT : b ∈ T := TwoSidedIdeal.subset_span ⟨d, hdb⟩
    exact hb (by simpa [← h1u] using hTu b hbT)
  obtain ⟨h, hhy⟩ := hex
  refine ⟨h (⟨e, heM⟩, 0), h (⟨y, hyM⟩, 0), hhy, ?_⟩
  obtain ⟨f, hf⟩ := mk_surjective y
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_ofRing_mul_eq_zero f.dense fun d hd => ?_
  have hdy : ofRing d * y = ofRing (f.toFun d) := by rw [← hf]; exact ofRing_mul_mk f hd
  have hel : (f.toFun d) • ((⟨e, heM⟩, 0) : M × U) = d • ((⟨y, hyM⟩, 0) : M × U) := by
    refine Prod.ext (Subtype.ext ?_) (by simp)
    change ofRing (f.toFun d) * e = ofRing d * y
    rw [← hdy, mul_assoc, hye]
  have hx : f.toFun d * h (⟨e, heM⟩, 0) = d * h (⟨y, hyM⟩, 0) := by
    rw [← smul_eq_mul, ← h.map_smul, hel, h.map_smul, smul_eq_mul]
  rw [mul_sub, ← mul_assoc, hdy, ← map_mul, ← map_mul, hx, sub_self]

end Density

/-! ### Idempotents of the corner `GQG` of an abelian idempotent -/

section Abelian

variable {Q : Type u} [Ring Q] {G : Q}

/-- `h` is an idempotent of the corner ring `G Q G`. -/
def IsHIdem (G h : Q) : Prop := IsIdempotentElem h ∧ G * h = h ∧ h * G = h

/-- `a` is an atom of the Boolean algebra of idempotents of `G Q G`. -/
def IsHAtom (G a : Q) : Prop :=
  IsHIdem G a ∧ a ≠ 0 ∧ ∀ k, IsHIdem G k → k * a = k → k = 0 ∨ k = a

theorem IsHIdem.eq_mul_mul {h : Q} (hh : IsHIdem G h) : G * h * G = h := by
  rw [hh.2.1, hh.2.2]

/-- Idempotents of `GQG` commute when `G` is abelian. -/
theorem IsHIdem.comm (hG : IsAbelianIdem G) {h k : Q} (hh : IsHIdem G h) (hk : IsHIdem G k) :
    h * k = k * h := by
  have := hG h hh.1 hh.2.1 hh.2.2 k
  rwa [hk.eq_mul_mul] at this

/-- Orthogonal idempotents of `GQG` satisfy `h Q k = 0`. -/
theorem IsHIdem.mul_mul_eq_zero (hG : IsAbelianIdem G) {h k : Q} (hh : IsHIdem G h)
    (hk : IsHIdem G k) (hhk : h * k = 0) (q : Q) : h * q * k = 0 := by
  have h1 := hG h hh.1 hh.2.1 hh.2.2 q
  calc h * q * k = h * G * q * (G * k) := by rw [hh.2.2, hk.2.1]
    _ = h * (G * q * G) * k := by simp only [mul_assoc]
    _ = 0 := by rw [h1, mul_assoc, hhk, mul_zero]

theorem IsHIdem.mul (hG : IsAbelianIdem G) {h k : Q} (hh : IsHIdem G h) (hk : IsHIdem G k) :
    IsHIdem G (h * k) := by
  refine ⟨?_, by rw [← mul_assoc, hh.2.1], by rw [mul_assoc, hk.2.2]⟩
  change h * k * (h * k) = h * k
  rw [mul_assoc, ← mul_assoc k h, ← hh.comm hG hk, mul_assoc, hk.1.eq, ← mul_assoc, hh.1.eq]

theorem IsHIdem.sub (hG : IsAbelianIdem G) {h k : Q} (hh : IsHIdem G h) (hk : IsHIdem G k)
    (hkh : k * h = k) : IsHIdem G (h - k) := by
  have hhk : h * k = k := by rw [hh.comm hG hk, hkh]
  refine ⟨?_, by rw [mul_sub, hh.2.1, hk.2.1], by rw [sub_mul, hh.2.2, hk.2.2]⟩
  change (h - k) * (h - k) = h - k
  rw [sub_mul, mul_sub, mul_sub, hh.1.eq, hhk, hkh, hk.1.eq]
  abel

theorem IsHIdem.add {h k : Q} (hh : IsHIdem G h) (hk : IsHIdem G k) (hhk : h * k = 0)
    (hkh : k * h = 0) : IsHIdem G (h + k) := by
  refine ⟨?_, by rw [mul_add, hh.2.1, hk.2.1], by rw [add_mul, hh.2.2, hk.2.2]⟩
  change (h + k) * (h + k) = h + k
  rw [add_mul, mul_add, mul_add, hh.1.eq, hhk, hkh, hk.1.eq, add_zero, zero_add]

/-- Distinct atoms are orthogonal. -/
theorem IsHAtom.mul_eq_zero (hG : IsAbelianIdem G) {a b : Q} (ha : IsHAtom G a)
    (hb : IsHAtom G b) (hab : a ≠ b) : a * b = 0 := by
  have hk := ha.1.mul hG hb.1
  have h1 : a * b * a = a * b := by rw [mul_assoc, hb.1.comm hG ha.1, ← mul_assoc, ha.1.1.eq]
  have h2 : a * b * b = a * b := by rw [mul_assoc, hb.1.1.eq]
  rcases ha.2.2 _ hk h1 with h | h
  · exact h
  rcases hb.2.2 _ hk h2 with h' | h'
  · exact h'
  exact absurd (h.symm.trans h') hab

variable (hG : IsAbelianIdem G)
  (hno : ∀ h : ℕ → Q, (∀ n, IsHIdem G (h n)) → (∀ n, h n ≠ 0) →
    ¬ ∀ i j, i ≠ j → h i * h j = 0)
include hG hno

/-- Without infinite orthogonal families, every nonzero idempotent of `GQG` dominates an atom. -/
theorem exists_isHAtom_le {h₀ : Q} (hh₀ : IsHIdem G h₀) (h0 : h₀ ≠ 0) :
    ∃ a, IsHAtom G a ∧ a * h₀ = a := by
  classical
  by_contra hcon
  push Not at hcon
  let P : Q → Prop := fun h => IsHIdem G h ∧ h ≠ 0 ∧ ∀ a, IsHAtom G a → a * h ≠ a
  have step : ∀ h, P h → ∃ k, IsHIdem G k ∧ k ≠ 0 ∧ k * h = k ∧ P (h - k) := by
    intro h ⟨hh, hne, hat⟩
    have hnat : ¬ IsHAtom G h := fun hA => hat h hA hh.1.eq
    simp only [IsHAtom, hh, hne, ne_eq, not_false_eq_true, true_and, not_forall] at hnat
    obtain ⟨k, hk, hkh, hk0⟩ := hnat
    push Not at hk0
    refine ⟨k, hk, hk0.1, hkh, hh.sub hG hk hkh, sub_ne_zero.2 (Ne.symm hk0.2), ?_⟩
    intro a ha hak
    apply hat a ha
    have hhk : h * k = k := by rw [hh.comm hG hk, hkh]
    calc a * h = a * (h - k) * h := by rw [hak]
      _ = a * (h - k) := by rw [mul_assoc, sub_mul, hh.1.eq, hkh]
      _ = a := hak
  choose f hf using step
  let seq : ℕ → {h // P h} := fun n => Nat.rec ⟨h₀, hh₀, h0, hcon⟩
    (fun _ s => ⟨s.val - f s.val s.property, (hf s.val s.property).2.2.2⟩) n
  have hseq : ∀ n, (seq (n + 1)).val = (seq n).val - f _ (seq n).property := fun n => rfl
  let k : ℕ → Q := fun n => f _ (seq n).property
  have hk : ∀ n, IsHIdem G (k n) := fun n => (hf _ (seq n).property).1
  have hk0 : ∀ n, k n ≠ 0 := fun n => (hf _ (seq n).property).2.1
  have hks : ∀ n, k n * (seq n).val = k n := fun n => (hf _ (seq n).property).2.2.1
  have hsk : ∀ n, (seq (n + 1)).val * k n = 0 := fun n => by
    rw [hseq, sub_mul]
    change (seq n).val * k n - k n * k n = 0
    rw [(seq n).property.1.comm hG (hk n), hks, (hk n).1.eq, sub_self]
  have hss1 : ∀ n, (seq (n + 1)).val * (seq n).val = (seq (n + 1)).val := fun n => by
    rw [hseq, sub_mul, (seq n).property.1.1.eq, hks]
  have hss : ∀ m j, (seq (j + m)).val * (seq j).val = (seq (j + m)).val := by
    intro m j
    induction m with
    | zero => exact (seq j).property.1.1.eq
    | succ m ih =>
      rw [← add_assoc, ← hss1 (j + m), mul_assoc, ih]
  refine hno k hk hk0 fun i j hij => ?_
  have key : ∀ i j, i < j → k j * k i = 0 := by
    intro i j hij
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hij
    calc k (i + m + 1) * k i = k (i + m + 1) * (seq (i + 1 + m)).val * k i := by
          rw [show i + 1 + m = i + m + 1 by omega]
          exact congrArg (· * k i) (hks (i + m + 1)).symm
      _ = k (i + m + 1) * ((seq (i + 1 + m)).val * (seq (i + 1)).val) * k i := by
          rw [hss m (i + 1)]
      _ = 0 := by rw [mul_assoc, mul_assoc, hsk, mul_zero, mul_zero]
  rcases lt_or_gt_of_ne hij with h | h
  · rw [(hk i).comm hG (hk j)]; exact key i j h
  · exact key j i h

/-- The atoms of `GQG` form a finite set. -/
theorem finite_isHAtom : {a | IsHAtom G a}.Finite := by
  by_contra hinf
  let e := Set.Infinite.natEmbedding _ hinf
  refine hno (fun n => (e n : Q)) (fun n => (e n).property.1) (fun n => (e n).property.2.1) fun i
    j hij => ?_
  exact IsHAtom.mul_eq_zero hG (e i).property (e j).property fun h => hij (e.injective
    (Subtype.ext h))

/-- `G` is the (finite) sum of the atoms of `GQG`. -/
theorem eq_sum_isHAtom (hGi : IsIdempotentElem G) :
    G = ∑ a ∈ (finite_isHAtom hG hno).toFinset, a := by
  classical
  set F := (finite_isHAtom hG hno).toFinset
  have hF : ∀ a ∈ F, IsHAtom G a := fun a ha => (finite_isHAtom hG hno).mem_toFinset.1 ha
  -- the sum of a finite set of atoms is an idempotent of `GQG`
  have hsum : ∀ S ⊆ F, IsHIdem G (∑ a ∈ S, a) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp [IsHIdem, IsIdempotentElem]
    | insert b S hb ih =>
      intro hS
      rw [Finset.sum_insert hb]
      have hbF := hF b (hS (Finset.mem_insert_self b S))
      have hSF : S ⊆ F := fun x hx => hS (Finset.mem_insert_of_mem hx)
      have horth : ∀ x ∈ S, b * x = 0 ∧ x * b = 0 := fun x hx => by
        have hxb : x ≠ b := fun h => hb (h ▸ hx)
        exact ⟨IsHAtom.mul_eq_zero hG hbF (hF x (hSF hx)) (Ne.symm hxb),
          IsHAtom.mul_eq_zero hG (hF x (hSF hx)) hbF hxb⟩
      have h1 : b * ∑ x ∈ S, x = 0 := by
        rw [Finset.mul_sum]
        exact Finset.sum_eq_zero fun x hx => (horth x hx).1
      have h2 : (∑ x ∈ S, x) * b = 0 := by
        rw [Finset.sum_mul]
        exact Finset.sum_eq_zero fun x hx => (horth x hx).2
      exact hbF.1.add (ih hSF) h1 h2
  have hmul : ∀ a ∈ F, a * ∑ b ∈ F, b = a := by
    intro a ha
    have h1 : ∀ b ∈ F, b ≠ a → a * b = 0 := fun b hb hba =>
      IsHAtom.mul_eq_zero hG (hF a ha) (hF b hb) (Ne.symm hba)
    have h2 : a ∉ F → a * a = 0 := fun h => absurd ha h
    rw [Finset.mul_sum, Finset.sum_eq_single a h1 h2, (hF a ha).1.1.eq]
  have hGH : IsHIdem G G := ⟨hGi, hGi.eq, hGi.eq⟩
  have hr := hGH.sub hG (hsum F le_rfl) (hsum F le_rfl).2.2
  by_contra hne
  obtain ⟨a, ha, har⟩ := exists_isHAtom_le hG hno hr (sub_ne_zero.2 hne)
  have haF : a ∈ F := (finite_isHAtom hG hno).mem_toFinset.2 ha
  apply ha.2.1
  rw [← har, mul_sub, hmul a haF, ha.1.2.2, sub_self]

omit hG hno in
/-- In a regular ring, `Q g` is a minimal left ideal for every atom `g` of `GQG`. -/
theorem exists_mul_eq_of_isHAtom (hreg : IsVonNeumannRegular Q) {g x : Q} (hg : IsHAtom G g)
    (hxg : x * g = x) (hx : x ≠ 0) : ∃ y, y * x = g := by
  have hgG : g * G = g := hg.1.2.2
  have hGg : G * g = g := hg.1.2.1
  obtain ⟨r, hr⟩ : ∃ r, g * r * x ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨z, hz⟩ := hreg x
    apply hx
    calc x = x * z * x := hz
      _ = x * g * z * x := by rw [hxg]
      _ = x * (g * z * x) := by simp only [mul_assoc]
      _ = 0 := by rw [h z, mul_zero]
  obtain ⟨w, hw⟩ : ∃ w, w = g * r * x := ⟨_, rfl⟩
  rw [← hw] at hr
  have hwg : w * g = w := by rw [hw, mul_assoc, hxg]
  obtain ⟨z, hz⟩ := hreg w
  obtain ⟨h, hh⟩ : ∃ h, h = g * z * w := ⟨_, rfl⟩
  have hwG : w * G = w := by rw [← hwg, mul_assoc, hgG]
  have hH : IsHIdem G h := by
    refine ⟨?_, by rw [hh, ← mul_assoc, ← mul_assoc, hGg], by rw [hh, mul_assoc, hwG]⟩
    change h * h = h
    rw [hh]
    calc g * z * w * (g * z * w) = g * z * (w * g) * z * w := by simp only [mul_assoc]
      _ = g * z * (w * z * w) := by rw [hwg]; simp only [mul_assoc]
      _ = g * z * w := by rw [← hz]
  have hhg : h * g = h := by rw [hh, mul_assoc, hwg]
  have hh0 : h ≠ 0 := by
    intro h0
    apply hr
    calc w = w * z * w := hz
      _ = w * (g * z * w) := by rw [← mul_assoc, ← mul_assoc, hwg]
      _ = 0 := by rw [← hh, h0, mul_zero]
  rcases hg.2.2 h hH hhg with h0 | hhg'
  · exact absurd h0 hh0
  refine ⟨g * z * g * r, ?_⟩
  calc g * z * g * r * x = g * z * (g * r * x) := by simp only [mul_assoc]
    _ = g := by rw [← hw, ← hh, hhg']

/-- **Semisimplicity.**  A regular ring with a full abelian idempotent `G` whose corner `GQG`
has no infinite orthogonal family of nonzero idempotents is semisimple Artinian. -/
theorem isSemisimpleRing_of_isAbelianIdem (hreg : IsVonNeumannRegular Q)
    (hGi : IsIdempotentElem G) {n : ℕ} (a b : Fin n → Q) (hab : ∑ i, a i * G * b i = 1) :
    IsSemisimpleRing Q := by
  classical
  set F := (finite_isHAtom hG hno).toFinset
  have hF : ∀ g ∈ F, IsHAtom G g := fun g hg => (finite_isHAtom hG hno).mem_toFinset.1 hg
  have hsimple : ∀ g ∈ F, ∀ c : Q, g * c ≠ 0 →
      IsSimpleModule Q (Submodule.span Q {g * c}) := by
    intro g hgF c hc
    rw [isSimpleModule_iff_isAtom]
    refine ⟨by simpa [Submodule.span_singleton_eq_bot] using hc, fun N hN => ?_⟩
    by_contra hN0
    obtain ⟨x, hxN, hx0⟩ := (Submodule.ne_bot_iff N).1 hN0
    obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.1 (hN.le hxN)
    have hqg : q * g ≠ 0 := fun h => hx0 (by rw [smul_eq_mul, ← mul_assoc, h, zero_mul])
    obtain ⟨y, hy⟩ := exists_mul_eq_of_isHAtom hreg (hF g hgF)
      (by rw [mul_assoc, (hF g hgF).1.1.eq]) hqg
    have : g * c ∈ N := by
      have := N.smul_mem y hxN
      have hy' : y * q * g = g := by rw [mul_assoc, hy]
      rwa [smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_assoc, hy'] at this
    exact hN.ne (le_antisymm hN.le ((Submodule.span_singleton_le_iff_mem _ _).2 this))
  apply IsSemisimpleModule.of_sSup_simples_eq_top
  rw [eq_top_iff]
  intro q _
  have h1 : (1 : Q) ∈ sSup {m : Submodule Q Q | IsSimpleModule Q m} := by
    rw [← hab, eq_sum_isHAtom hG hno hGi]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun g hg => ?_
    by_cases hgc : g * b i = 0
    · rw [mul_assoc, hgc, mul_zero]; exact Submodule.zero_mem _
    · refine (le_sSup (show Submodule.span Q {g * b i} ∈
          {m : Submodule Q Q | IsSimpleModule Q m} from hsimple g hg (b i) hgc)) ?_
      rw [mul_assoc]
      exact Submodule.smul_mem _ (a i) (Submodule.mem_span_singleton_self _)
  simpa using Submodule.smul_mem _ q h1

end Abelian

/-! ### The main theorem -/

section Main

variable {B : Type u} [Ring B]

/-- `B` has no infinite family of pairwise orthogonal nonzero central idempotents. -/
def NoInfCentralOrth (B : Type u) [Ring B] : Prop :=
  ¬ ∃ e : ℕ → B, (∀ n, IsIdempotentElem (e n)) ∧ (∀ n x, e n * x = x * e n) ∧
    (∀ n, e n ≠ 0) ∧ ∀ i j, i ≠ j → e i * e j = 0

/-- Elements of the two-sided ideal generated by `a` satisfy every property of `a` that is
stable under the ring operations; here: `x c b = 0` for all `c` whenever `a c b = 0`. -/
theorem mul_mul_eq_zero_of_mem_span {a b x : B} (hab : ∀ c, a * c * b = 0)
    (hx : x ∈ TwoSidedIdeal.span {a}) (c : B) : x * c * b = 0 := by
  induction hx using TwoSidedIdeal.span_induction generalizing c with
  | mem y hy => rw [Set.mem_singleton_iff.1 hy]; exact hab c
  | zero => rw [zero_mul, zero_mul]
  | add y y' _ _ ih ih' => rw [add_mul, add_mul, ih, ih', add_zero]
  | neg y _ ih => rw [neg_mul, neg_mul, ih, neg_zero]
  | left_absorb d y _ ih => rw [mul_assoc, mul_assoc, ← mul_assoc y, ih, mul_zero]
  | right_absorb d y _ ih => rw [mul_assoc y, ih]

/-- **Faith–Page 3.4(1), the prime case.**  A semiprime left FPF ring whose only central
idempotents are `0` and `1` is prime. -/
theorem P9_of_fpf_of_P38 (hsp : P11 B) (hfpf : P79.{u}.left B) (h38 : P38 B) : P9 B := by
  intro a b hab
  obtain ⟨u, hu, hucent, hTu, hTz⟩ := SPFPF.exists_central_idem hsp hfpf (TwoSidedIdeal.span {a})
  have hbu : b * u = b := hTz b fun t ht => by
    simpa using mul_mul_eq_zero_of_mem_span hab ht 1
  rcases h38 u hu (fun x => (hucent x).symm) with rfl | rfl
  · exact Or.inr (by rw [← hbu, mul_zero])
  · exact Or.inl (by simpa using hTu a (TwoSidedIdeal.subset_span rfl))

theorem noInfCentralOrth_of_P38 (h38 : P38 B) : NoInfCentralOrth B := by
  rintro ⟨e, hid, hc, h0, horth⟩
  have h1 : ∀ n, e n = 1 := fun n =>
    (h38 (e n) (hid n) (hc n)).resolve_left (h0 n)
  have := horth 0 1 (by decide)
  rw [h1, h1, one_mul] at this
  exact h0 0 (by rw [h1 0, this])

theorem noInfCentralOrth_of_P39 (h39 : P39 B) : NoInfCentralOrth B := by
  rintro ⟨e, hid, -, h0, horth⟩
  exact h39 ⟨e, ⟨hid, fun i j hij => horth i j hij⟩, h0⟩

/-- An infinite orthogonal family of nonzero idempotents of `GQG` (`Q = Qˡ_max(B)`, `G` abelian)
yields an infinite orthogonal family of nonzero central idempotents of `B`. -/
theorem noOrth_of_fpf (hsp : P11 B) (hfpf : P79.{u}.left B) (hcf : NoInfCentralOrth B)
    {G : MaxLeftQuotientRing B} (hG : IsAbelianIdem G) (h : ℕ → MaxLeftQuotientRing B)
    (hH : ∀ n, IsHIdem G (h n)) (h0 : ∀ n, h n ≠ 0) : ¬ ∀ i j, i ≠ j → h i * h j = 0 := by
  intro horth
  have hex : ∀ n, ∃ t : B, t ≠ 0 ∧ ofRing t * h n = ofRing t := fun n => by
    obtain ⟨d, b, hdb, hb⟩ := exists_ofRing_mul_eq_ne_zero (h0 n)
    exact ⟨b, hb, by rw [← hdb, mul_assoc, (hH n).1.eq]⟩
  choose t ht0 ht using hex
  have htt : ∀ i j, i ≠ j → ∀ c, t i * c * t j = 0 := by
    intro i j hij c
    apply ofRing_injective
    rw [map_mul, map_mul, ← ht i, ← ht j, map_zero]
    calc ofRing (t i) * h i * ofRing c * (ofRing (t j) * h j)
        = ofRing (t i) * (h i * (ofRing c * ofRing (t j)) * h j) := by simp only [mul_assoc]
      _ = 0 := by rw [IsHIdem.mul_mul_eq_zero hG (hH i) (hH j) (horth i j hij), mul_zero]
  have hcen := fun n => SPFPF.exists_central_idem hsp hfpf (TwoSidedIdeal.span {t n})
  choose u hu hucent hTu hTz using hcen
  apply hcf
  refine ⟨fun n => 1 - u n, fun n => (hu n).one_sub, fun n x => ?_, fun n hn => ?_,
    fun i j hij => ?_⟩
  · rw [sub_mul, mul_sub, one_mul, mul_one, hucent]
  · have h1 : u n = 1 := (sub_eq_zero.1 hn).symm
    exact ht0 n (by simpa [h1] using hTu n (t n) (TwoSidedIdeal.subset_span rfl))
  · have h2 : t j * u i = t j := hTz i (t j) fun x hx => by
      simpa using mul_mul_eq_zero_of_mem_span (htt i j hij) hx 1
    have h3 : ∀ x ∈ TwoSidedIdeal.span {t j}, x * (1 - u i) = 0 := by
      intro x hx
      induction hx using TwoSidedIdeal.span_induction with
      | mem y hy => rw [Set.mem_singleton_iff.1 hy, mul_sub, mul_one, h2, sub_self]
      | zero => rw [zero_mul]
      | add y y' _ _ ih ih' => rw [add_mul, ih, ih', add_zero]
      | neg y _ ih => rw [neg_mul, ih, neg_zero]
      | left_absorb d y _ ih => rw [mul_assoc, ih, mul_zero]
      | right_absorb d y _ ih =>
        have hc : d * (1 - u i) = (1 - u i) * d := by
          rw [mul_sub, sub_mul, mul_one, one_mul, hucent]
        rw [mul_assoc, hc, ← mul_assoc, ih, zero_mul]
    have h4 : (1 - u i) * u j = 1 - u i := hTz j _ h3
    rw [mul_sub, mul_one, h4, sub_self]


/-- Elementwise criterion for an essential right ideal (left ideal of `Bᵐᵒᵖ`). -/
theorem isEssential_op_of_forall {E : Submodule Bᵐᵒᵖ Bᵐᵒᵖ}
    (h : ∀ w : B, w ≠ 0 → ∃ s, w * s ≠ 0 ∧ op (w * s) ∈ E) : IsEssential E := by
  intro K hK
  obtain ⟨x, hxK, hx0⟩ := (Submodule.ne_bot_iff K).1 hK
  obtain ⟨s, hs0, hsE⟩ := h (unop x) (fun h0 => hx0 (by simpa using congrArg op h0))
  refine (Submodule.ne_bot_iff _).2 ⟨op (unop x * s), ⟨hsE, ?_⟩, fun h0 => hs0 ?_⟩
  · have := K.smul_mem (op s) hxK
    simpa [smul_eq_mul] using this
  · simpa using congrArg unop h0

theorem exists_mul_mem_of_isEssential_op {D : Submodule Bᵐᵒᵖ Bᵐᵒᵖ} (hD : IsEssential D) {c : B}
    (hc : c ≠ 0) : ∃ s, c * s ≠ 0 ∧ op (c * s) ∈ D := by
  have hne : Submodule.span Bᵐᵒᵖ {op c} ≠ ⊥ := by
    rw [Ne, Submodule.span_singleton_eq_bot]
    exact fun h => hc (by simpa using congrArg unop h)
  obtain ⟨z, ⟨hzD, hzc⟩, hz0⟩ := (Submodule.ne_bot_iff _).1 (hD _ hne)
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hzc
  refine ⟨unop a, fun h => hz0 ?_, by simpa [smul_eq_mul] using hzD⟩
  rw [smul_eq_mul, ← op_unop a, ← op_mul, h, op_zero]

/-- **Faith–Page 3.4(1) + 3.16A + 3.16B, left-handed.**  A semiprime left FPF ring with no
infinite family of orthogonal nonzero central idempotents is left and right Goldie. -/
theorem P86_left_and_right_of_fpf (hsp : P11 B) (hfpf : P79.{u}.left B)
    (hcf : NoInfCentralOrth B) : P86.left B ∧ P86.right B := by
  have hns : IsLeftNonsingular B := P73_left_of_P79_left_of_P11 hfpf hsp
  have hnsr : IsLeftNonsingular Bᵐᵒᵖ := FPFQ.isLeftNonsingular_op hns hfpf
  obtain ⟨G, hGi, hG, n, a, b, hab⟩ := FPFQuot.exists_full_abelianIdem_maxLeftQuotientRing hns hfpf
  have : IsSemisimpleRing (MaxLeftQuotientRing B) :=
    isSemisimpleRing_of_isAbelianIdem hG (noOrth_of_fpf hsp hfpf hcf hG)
      (isVonNeumannRegular hns) hGi a b hab
  constructor
  · -- left: dense left denominators in `Qˡ_max`
    have h85 : P85.left B :=
      P85_left_of_denominators ofRing ofRing_injective IsDenseLeftIdeal .top
        (fun D E hD hE => hD.inf hE)
        (fun q D hD => by
          obtain ⟨f, rfl⟩ := mk_surjective q
          exact ⟨f.comapDom D, f.dense_comapDom hD,
            fun e he => ⟨f.toFun e, he.2, ofRing_mul_mk f he.1⟩⟩)
        (fun D q hD h => eq_zero_of_forall_ofRing_mul_eq_zero hD h)
    exact ⟨h85, wellFoundedGT_leftAnnihilator_of_isLeftNonsingular h85 hns⟩
  · -- right: essential right denominators, by Faith–Page 3.16A
    let ι' : Bᵐᵒᵖ →+* (MaxLeftQuotientRing B)ᵐᵒᵖ := (ofRing : B →+* MaxLeftQuotientRing B).op
    have hι' : ∀ d : Bᵐᵒᵖ, ι' d = op (ofRing (unop d)) := fun _ => rfl
    have hι'inj : Function.Injective ι' := fun x y hxy => by
      rw [hι', hι'] at hxy
      exact unop_injective (ofRing_injective (op_injective hxy))
    have h85 : P85.left Bᵐᵒᵖ := by
      refine P85_left_of_denominators ι' hι'inj IsEssential isEssential_top
        (fun D E hD hE => essential_inf hD hE) (fun q' D hD => ?_) (fun D q' hD h => ?_)
      · -- the right denominators of `q = unop q'` relative to `D`
        set q := unop q'
        let E : Submodule Bᵐᵒᵖ Bᵐᵒᵖ :=
          { carrier := {e | ∃ d ∈ D, q * ofRing (unop e) = ofRing (unop d)}
            zero_mem' := ⟨0, D.zero_mem, by simp⟩
            add_mem' := by
              rintro x y ⟨d, hd, hx⟩ ⟨d', hd', hy⟩
              exact ⟨d + d', D.add_mem hd hd', by simp [mul_add, hx, hy]⟩
            smul_mem' := by
              rintro c x ⟨d, hd, hx⟩
              refine ⟨c * d, D.smul_mem c hd, ?_⟩
              simp only [smul_eq_mul, unop_mul, map_mul, ← mul_assoc, hx] }
        refine ⟨E, isEssential_op_of_forall fun w hw => ?_, fun e ⟨d, hd, he⟩ =>
          ⟨d, hd, by rw [hι', hι', ← op_unop q', ← op_mul, he]⟩⟩
        -- first make `q w s₁ ∈ B`
        obtain ⟨s₁, c, hws₁, hc⟩ : ∃ s₁ c : B, w * s₁ ≠ 0 ∧ q * ofRing (w * s₁) = ofRing c := by
          by_cases hqw : q * ofRing w = 0
          · exact ⟨1, 0, by simpa using hw, by simp [hqw]⟩
          · obtain ⟨x, z, hz, hxz⟩ := exists_mul_ofRing_eq hsp hfpf hns hqw
            refine ⟨x, z, fun h0 => hz (ofRing_injective ?_), by rw [map_mul, ← mul_assoc, hxz]⟩
            rw [← hxz, mul_assoc, ← map_mul, h0, map_zero, mul_zero]
        by_cases hc0 : c = 0
        · exact ⟨s₁, hws₁, 0, D.zero_mem, by simpa [hc0] using hc⟩
        · obtain ⟨s₂, hs₂, hs₂D⟩ := exists_mul_mem_of_isEssential_op hD hc0
          refine ⟨s₁ * s₂, fun h0 => hs₂ (ofRing_injective ?_), op (c * s₂), hs₂D, ?_⟩
          · rw [map_mul, ← hc, mul_assoc, ← map_mul, mul_assoc, h0, map_zero, mul_zero]
          · simp only [unop_op]
            rw [← mul_assoc, map_mul, ← mul_assoc, hc, ← map_mul]
      · -- `D` essential cannot kill a nonzero `q` from the right
        set q := unop q'
        rw [← op_unop q']
        by_contra hq
        have hq0 : q ≠ 0 := fun h0 => hq (by rw [show unop q' = q from rfl, h0, op_zero])
        obtain ⟨a, b, hab, hb⟩ := exists_ofRing_mul_eq_ne_zero hq0
        have hess : IsEssential (leftAnnihilator ({op b} : Set Bᵐᵒᵖ)) := by
          refine IsEssential.mono (fun d hd => ?_) hD
          rw [mem_leftAnnihilator_singleton]
          have h1 := h d hd
          rw [hι', ← op_unop q', ← op_mul, op_eq_zero_iff] at h1
          apply unop_injective
          apply ofRing_injective
          rw [unop_mul, unop_op, unop_zero, map_mul, ← hab, mul_assoc, h1, mul_zero, map_zero]
        exact hb (by simpa using congrArg unop (hnsr (op b) hess))
    exact ⟨h85, wellFoundedGT_leftAnnihilator_of_isLeftNonsingular h85 hnsr⟩

end Main

end FPFGoldie

end DartLean
