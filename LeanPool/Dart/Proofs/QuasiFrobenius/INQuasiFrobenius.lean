/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P82.Def
public import LeanPool.Dart.Proofs.RingProperties.P83.Def
public import LeanPool.Dart.Proofs.Injectivity.AB5Star

/-!
# Ikeda–Nakayama rings and quasi-Frobenius rings

This module carries DART's `LOG_000198` and `LOG_000199` (Camillo–Nicholson–Yousif,
*Ikeda–Nakayama rings*, J. Algebra **226** (2000), Theorem 13 and Corollary 14 = DART's
`CITE_000036`/`CITE_000037`, reproduced with full proofs as Nicholson–Yousif, *Quasi-Frobenius
Rings*, Cambridge Tracts in Math. 158 (2003), §§4.4, 6.6–6.7).  Both rule files
reduce to the results below.

The shared result is

* `p19_of_p82_left_of_IN` — **N&Y Theorem 6.39, (5) ⟹ (1)**: *a left perfect, left and right IN
  ring is quasi-Frobenius.*  `T198` is this theorem read in `Rᵐᵒᵖ` (DART states perfectness on
  the right, and the rest is mirror-invariant); `T199` is this theorem after
  `p82_left_of_IN_of_p89_right_of_p83_right` supplies left perfectness.

and `T199`'s extra ingredient is

* `p82_left_of_IN_of_p89_right_of_p83_right` — **N&Y Corollary 6.40, first half** (= N&Y Theorem
  4.27 (4) ⟹ (1) + Utumi's Theorem 1.26 + the Mewborn–Winton Lemma 3.29): *a left and right IN
  ring with ACC on right annihilators in which monomorphisms `R_R → R_R` are epic is
  semiprimary, in particular left perfect.*  **Fully proved**, on top of
  `DartLean/Slop/CSContinuous/QuasiContinuousSemiperfect.lean` (N&Y Theorem 4.27).

The last gap,
`isArtinianRing_of_p82_left_of_IN` (*a left perfect two-sided IN ring is left artinian*), was
closed by `DartLean/Slop/QuasiFrobenius/NakayamaKasch.lean` (N&Y Lemma 4.11 (4), the Nakayama
    permutation) and
`DartLean/Slop/Injectivity/AB5Star.lean` (N&Y Lemma 6.28 + Corollary 6.27).  The supporting
    results are:

* `orthogonallyFinite_of_p89_right` — the ACC on right annihilators makes `R` I-finite (the
  finiteness hypothesis of N&Y Theorem 4.27 (4));
* `p83_right_of_isLeftPerfectRing` — a left perfect ring satisfies DART's `P83.right`
  ("monomorphisms `R_R → R_R` are epic"), by the DCC on principal right ideals;
* `exists_minimal_principal_right` — the DCC on principal right ideals produces *simple* right
  ideals inside every nonzero one;
* `isSemiperfectRing_of_op`, `DartLean.OrthogonallyFinite.op`, `isNilpotent_jacobson_of_op` — the
  left/right transports needed to run the left-handed theory in `Rᵐᵒᵖ`;
* `p81_left_of_isSemiperfectRing_of_essential` — **N&Y Lemma 1.48**;
* `p81_left_of_p82_left_of_IN` — the **left** Kasch half of N&Y Theorem 6.39, (5) ⟹ (4);
* `p81_right_of_p82_left_of_IN` — the **right** Kasch half of N&Y Theorem 6.39, (5) ⟹ (4), by
  the Nakayama permutation of `NakayamaKasch.p81_left_of_annSplit` read in `Rᵐᵒᵖ`;
* `p81_right_of_isArtinianRing_of_IN` — the **right** Kasch condition recovered from left
  artinianness by an elementary argument (Fitting + Theorem 4.27 + Lemma 1.48 in `Rᵐᵒᵖ`);
* `isArtinianRing_of_p82_left_of_IN` — N&Y Theorem 6.39, (5) ⟹ (4) ⟹ (1): the two Kasch
  conditions make `R` a **dual ring** (Lemma 6.37), Lemma 6.28 makes `R_R` an AB5\* module,
  Corollary 6.27 makes `R` **right** artinian, and `isArtinianRing_of_P91_left` transports that
  to left artinian along `P91.left`.
-/

@[expose] public section



universe u

namespace DartLean

namespace IkedaNakayama

variable {R : Type u} [Ring R]

/-! ### I-finiteness from the ACC on right annihilators -/

/-- **The ACC on right annihilators (`P89.right`) makes `R` orthogonally finite (I-finite).**

If `g : ℕ → R` is an orthogonal family of nonzero idempotents, the right annihilators
`r{gₙ, gₙ₊₁, …}` form a strictly ascending chain: `gₙ` annihilates `{gₙ₊₁, gₙ₊₂, …}` on the right
by orthogonality, but `gₙ · gₙ = gₙ ≠ 0`.

This is the finiteness hypothesis of N&Y Theorem 4.27 (4), and it is the one step of
Corollary 6.40 that needs no structure theory. -/
theorem orthogonallyFinite_of_p89_right (h : P89.right R) : OrthogonallyFinite R := by
  rintro ⟨g, hg, hne⟩
  -- The tail sets `{op (g m) | n ≤ m}` and the right annihilators they cut out, read in `Rᵐᵒᵖ`.
  set X : ℕ → Set Rᵐᵒᵖ := fun n => {x : Rᵐᵒᵖ | ∃ m, n ≤ m ∧ x = MulOpposite.op (g m)} with hX
  set f : ℕ → Set Rᵐᵒᵖ := fun n => {a : Rᵐᵒᵖ | ∀ x ∈ X n, a * x = 0} with hf
  have hmono : ∀ n, f n ⊆ f (n + 1) := by
    intro n a ha x hx
    obtain ⟨m, hm, rfl⟩ := hx
    exact ha _ ⟨m, Nat.le_of_succ_le hm, rfl⟩
  have hmem : ∀ n, MulOpposite.op (g n) ∈ f (n + 1) := by
    intro n x hx
    obtain ⟨m, hm, rfl⟩ := hx
    have hnm : m ≠ n := by omega
    have h0 := hg.ortho hnm
    rw [← MulOpposite.op_mul, h0, MulOpposite.op_zero]
  have hnotmem : ∀ n, MulOpposite.op (g n) ∉ f n := by
    intro n hcon
    have hx : MulOpposite.op (g n) ∈ X n := ⟨n, le_rfl, rfl⟩
    have := hcon _ hx
    rw [← MulOpposite.op_mul, (hg.idem n).eq] at this
    exact hne n (by simpa using this)
  obtain ⟨n, hn⟩ := h f (fun n => ⟨X n, rfl⟩) hmono
  exact hnotmem n (hn (hmem n))

/-! ### Left perfect rings: `P83.right`, minimal principal right ideals -/

/-- **A left perfect ring has no proper monomorphisms `R_R → R_R`** (DART's `P83.right`): if
`r(x) = 0` then, by the DCC on principal right ideals, `xⁿ = xⁿ⁺¹y`, so `xⁿ(1 - xy) = 0` and
`r(xⁿ) = 0` forces `xy = 1`; then `x(yx - 1) = 0` gives `yx = 1`. -/
theorem p83_right_of_isLeftPerfectRing (h : IsLeftPerfectRing R) : P83.right R := by
  intro X hX
  have hx : ∀ y : R, X.unop * y = 0 → y = 0 := by
    intro y hy
    have : MulOpposite.op y * X = 0 := by
      apply MulOpposite.unop_injective
      simpa [MulOpposite.unop_mul] using hy
    have := hX _ this
    simpa using congrArg MulOpposite.unop this
  set x : R := X.unop with hxdef
  obtain ⟨n, y, hn, hxy⟩ := h.exists_pow_eq_pow_succ_mul x
  have hpow : ∀ m : ℕ, ∀ z : R, x ^ m * z = 0 → z = 0 := by
    intro m
    induction m with
    | zero => intro z hz; simpa using hz
    | succ k ih =>
      intro z hz
      refine ih z (hx _ ?_)
      calc x * (x ^ k * z) = x ^ (k + 1) * z := by rw [pow_succ']; noncomm_ring
        _ = 0 := hz
  have hone : (1 : R) - x * y = 0 := by
    refine hpow n _ ?_
    rw [mul_sub, mul_one, ← mul_assoc]
    rw [← pow_succ]
    rw [← hxy]
    exact sub_self _
  have hxy1 : x * y = 1 := by
    rw [sub_eq_zero] at hone
    exact hone.symm
  have hyx1 : y * x = 1 := by
    have h0 : x * (y * x - 1) = 0 := by
      rw [mul_sub, mul_one, ← mul_assoc, hxy1, one_mul, sub_self]
    have := hx _ h0
    rw [sub_eq_zero] at this
    exact this
  have : IsUnit x := isUnit_iff_exists.mpr ⟨y, hxy1, hyx1⟩
  simpa [hxdef] using this.op

/-- **A ring with DCC on principal right ideals has minimal nonzero principal right ideals**:
inside any `a R` with `a ≠ 0` there is a `b ≠ 0` such that every nonzero `y ∈ b R` already
generates `b R`.  (`b R` is then a *simple* right ideal.)

Otherwise dependent choice produces a strictly descending chain of principal right ideals, which
the DCC forbids. -/
theorem exists_minimal_principal_right (h : IsDCCPrincipalRight R) {a : R} (ha : a ≠ 0) :
    ∃ b : R, b ≠ 0 ∧ (∃ t : R, b = a * t) ∧
      ∀ s : R, b * s ≠ 0 → ∃ u : R, b = b * s * u := by
  by_contra hcon
  push Not at hcon
  -- The nonzero elements of `a R`.
  set T : Type u := {x : R // x ≠ 0 ∧ ∃ t : R, x = a * t} with hT
  have ha' : (⟨a, ha, 1, (mul_one a).symm⟩ : T) = ⟨a, ha, 1, (mul_one a).symm⟩ := rfl
  have hstep : ∀ x : T, ∃ y : T, (∃ s : R, (y : R) = (x : R) * s) ∧ ∀ u : R, (x : R) ≠ (y : R) * u
    := by
    intro x
    obtain ⟨s, hs0, hs⟩ := hcon (x : R) x.property.1 ⟨x.property.2.choose, x.property.2.choose_spec⟩
    refine ⟨⟨(x : R) * s, hs0, ?_⟩, ⟨s, rfl⟩, hs⟩
    obtain ⟨t, ht⟩ := x.property.2
    exact ⟨t * s, by rw [ht, mul_assoc]⟩
  choose g hg1 hg2 using hstep
  set b : ℕ → R := fun n => ((g^[n] ⟨a, ha, 1, (mul_one a).symm⟩ : T) : R) with hb
  have hchain : ∀ n, ∃ r : R, b (n + 1) = b n * r := by
    intro n
    have : (g^[n + 1] (⟨a, ha, 1, (mul_one a).symm⟩ : T)) = g (g^[n] ⟨a, ha, 1, (mul_one a).symm⟩)
      := by
      rw [Function.iterate_succ_apply']
    rw [hb]
    simp only [this]
    exact hg1 _
  obtain ⟨n, hn⟩ := h b hchain
  obtain ⟨r, hr⟩ := hn (n + 1) (Nat.le_succ n)
  have hstrict := hg2 (g^[n] (⟨a, ha, 1, (mul_one a).symm⟩ : T)) r
  refine hstrict ?_
  have : (g^[n + 1] (⟨a, ha, 1, (mul_one a).symm⟩ : T)) = g (g^[n] ⟨a, ha, 1, (mul_one a).symm⟩) :=
    Function.iterate_succ_apply' _ _ _
  rw [hb] at hr
  simp only [this] at hr
  exact hr

/-! ### Transport of semiperfectness, and the essentiality of `r(J)` -/

/-- `IsSemiperfectRing` transports back along `Rᵐᵒᵖ` (both defining conditions are two-sided). -/
theorem isSemiperfectRing_of_op (h : IsSemiperfectRing Rᵐᵒᵖ) : IsSemiperfectRing R := by
  refine ⟨?_, ?_⟩
  · refine isSemisimpleRing_quotient_jacobson_iff_isArtinianRing.mpr ?_
    exact (SymmetricRingProperty.symmetric_iff' R P24).mpr
      (isSemisimpleRing_quotient_jacobson_iff_isArtinianRing.mp h.1)
  · intro x hx
    have hx' : MulOpposite.op x * MulOpposite.op x - MulOpposite.op x ∈ Ring.jacobson Rᵐᵒᵖ := by
      refine TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr ?_
      simpa [← MulOpposite.op_mul, ← MulOpposite.op_sub] using hx
    obtain ⟨E, hE, hEx⟩ := h.2 _ hx'
    refine ⟨E.unop, ?_, ?_⟩
    · have h2 := congrArg MulOpposite.unop hE.eq
      rw [MulOpposite.unop_mul] at h2
      exact h2
    · refine TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp ?_
      simpa using hEx

/-- **`J ⊆ Z_r` in elementwise form**: for `j ∈ J(R)` the right annihilator `r(j)` meets every
nonzero principal right ideal.  (The hypothesis is exactly the second component of
`QuasiContinuousSemiperfect.isSemiperfectRing_and_jacobson_le_singular` read in `Rᵐᵒᵖ`.) -/
theorem exists_mul_ne_zero_mul_eq_zero_of_singular
    (hJZ : ∀ A ∈ Ring.jacobson Rᵐᵒᵖ, IsEssential (leftAnnihilator {A}))
    {j : R} (hj : j ∈ Ring.jacobson R) {b : R} (hb0 : b ≠ 0) :
    ∃ s : R, b * s ≠ 0 ∧ j * (b * s) = 0 := by
  have hop : MulOpposite.op j ∈ Ring.jacobson Rᵐᵒᵖ :=
    TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hj
  have hK : (Ideal.span {MulOpposite.op b} : Ideal Rᵐᵒᵖ) ≠ ⊥ := by
    intro hbot
    refine hb0 ?_
    have : MulOpposite.op b ∈ (⊥ : Ideal Rᵐᵒᵖ) := hbot ▸ Ideal.mem_span_singleton_self _
    rw [Submodule.mem_bot] at this
    simpa using congrArg MulOpposite.unop this
  set N : Ideal Rᵐᵒᵖ := leftAnnihilator {MulOpposite.op j} ⊓ Ideal.span {MulOpposite.op b} with hN
  obtain ⟨X, hXmem, hX0⟩ := N.ne_bot_iff.mp (hJZ _ hop _ hK)
  obtain ⟨A, hA⟩ := Ideal.mem_span_singleton'.mp hXmem.2
  refine ⟨A.unop, ?_, ?_⟩
  · intro h0
    refine hX0 ?_
    rw [← hA]
    apply MulOpposite.unop_injective
    simpa [MulOpposite.unop_mul] using h0
  · have hann : X * MulOpposite.op j = 0 := mem_leftAnnihilator_singleton.mp hXmem.1
    have hXu : X.unop = b * A.unop := by
      rw [← hA]; simp [MulOpposite.unop_mul]
    have := congrArg MulOpposite.unop hann
    rw [MulOpposite.unop_mul] at this
    simpa [hXu] using this

/-- **N&Y Lemma 1.48** (left-handed): a semiperfect ring in which the right annihilator `r(J)` of
the radical is essential as a **right** ideal is **left Kasch**.

Given a maximal left ideal `m`, semiperfectness supplies an idempotent `e ≠ 0` with `1 - e ∈ m`
and `Re ⊓ m ⊆ J` (`IsSemiperfectRing.exists_idempotent_of_isMaximal`).  Essentiality gives a
nonzero `c ∈ eR` killed on the left by `J`.  Then `m c = 0`: every `x ∈ m` splits as
`x(1 - e) + xe`, the first factor kills `c` because `ec = c`, and `x e ∈ Re ⊓ m ⊆ J`. -/
theorem p81_left_of_isSemiperfectRing_of_essential (hsp : IsSemiperfectRing R)
    (hess : ∀ a : R, a ≠ 0 → ∃ c : R, c ≠ 0 ∧ (∃ t : R, c = a * t) ∧
      ∀ j ∈ Ring.jacobson R, j * c = 0) : P81.left R := by
  refine p81_left_of_forall_isMaximal_ann ?_
  intro m hm
  obtain ⟨e, he, he0, h1e, hJ⟩ := hsp.exists_idempotent_of_isMaximal hm
  obtain ⟨c, hc0, ⟨t, hct⟩, hJc⟩ := hess e he0
  have hec : e * c = c := by rw [hct, ← mul_assoc, he.eq]
  refine ⟨c, hc0, ?_⟩
  intro x hx
  have hx1e : x * (1 - e) ∈ m := by
    have := m.smul_mem x h1e
    simpa [smul_eq_mul] using this
  have hxe : x * e ∈ m := by
    have hsplit : x * e = x - x * (1 - e) := by noncomm_ring
    rw [hsplit]
    exact m.sub_mem hx hx1e
  have h1 : x * e * c = 0 := hJc _ (hJ x hxe)
  have h2 : x * (1 - e) * c = 0 := by
    rw [mul_assoc, sub_mul, one_mul, hec, sub_self, mul_zero]
  calc x * c = x * e * c + x * (1 - e) * c := by noncomm_ring
    _ = 0 := by rw [h1, h2, add_zero]

/-! ### N&Y Theorem 6.39, (5) ⟹ (4): the Kasch conditions -/

/-- **A left perfect, left and right IN ring is left Kasch** — the left half of the Kasch step in
Nicholson–Yousif, Theorem 6.39, (5) ⟹ (4).

The route replaces N&Y's Lemma 4.11 by **Lemma 1.48**
    (`p81_left_of_isSemiperfectRing_of_essential`):
the DCC on principal right ideals makes every nonzero `aR` contain a *simple* right ideal `bR`
(`exists_minimal_principal_right`); Theorem 4.27 gives `J ⊆ Z_r`, so for `j ∈ J` the essential
`r(j)` meets `bR` in some `bs ≠ 0` with `j(bs) = 0`, and minimality (`b ∈ bsR`) upgrades that to
`jb = 0`.  Hence `r(J)` is essential in `R_R`, which is exactly Lemma 1.48's hypothesis. -/
theorem p81_left_of_p82_left_of_IN (hp : P82.left R) (_hl : P106.left R)
    (hr : P106.right R) : P81.left R := by
  have hperf : IsLeftPerfectRing R := isLeftPerfectRing_iff_isArtinianRing.mpr hp
  have hdcc : IsDCCPrincipalRight R := hperf.isDCCPrincipalRight
  have hsplitop : IsAnnSplitRing Rᵐᵒᵖ := IkedaNakayama.isAnnSplitRing_of_p106_left (R := Rᵐᵒᵖ) hr
  have hfin : OrthogonallyFinite R := hdcc.orthogonallyFinite
  have hco : P83.right R := p83_right_of_isLeftPerfectRing hperf
  obtain ⟨hspop, -, hJZ⟩ :=
    QuasiContinuousSemiperfect.isSemiperfectRing_and_jacobson_le_singular hsplitop
      (DartLean.OrthogonallyFinite.op hfin) hco
  have hsp : IsSemiperfectRing R := isSemiperfectRing_of_op hspop
  refine p81_left_of_isSemiperfectRing_of_essential hsp ?_
  intro a ha
  obtain ⟨b, hb0, hbt, hmin⟩ := exists_minimal_principal_right hdcc ha
  refine ⟨b, hb0, hbt, ?_⟩
  intro j hj
  obtain ⟨s, hs0, hjs⟩ := exists_mul_ne_zero_mul_eq_zero_of_singular hJZ hj hb0
  obtain ⟨u, hu⟩ := hmin s hs0
  calc j * b = j * (b * s * u) := by rw [← hu]
    _ = j * (b * s) * u := by noncomm_ring
    _ = 0 := by rw [hjs, zero_mul]

/-- **A left perfect, left and right IN ring is right Kasch** — Nicholson–Yousif, Lemma 4.11 (4),
the **Nakayama permutation** half, read in `Rᵐᵒᵖ` (`NakayamaKasch.p81_left_of_annSplit`).

All four hypotheses of that lemma are available: `Rᵐᵒᵖ` is left quasi-continuous because `R` is
right IN (N&Y Theorem 6.31/6.32), I-finite because left perfect rings are, `P83.left Rᵐᵒᵖ` is
`P83.right R` (`p83_right_of_isLeftPerfectRing`), and every nonzero left ideal of `Rᵐᵒᵖ` contains
a simple one because `J(R)` is left T-nilpotent, i.e. `J(Rᵐᵒᵖ)` is right T-nilpotent
(N&Y Theorem B.32, (2) ⟹ (3)). -/
theorem p81_right_of_p82_left_of_IN (hp : P82.left R) (_hl : P106.left R)
    (hr : P106.right R) : P81.right R := by
  have hperf : IsLeftPerfectRing R := isLeftPerfectRing_iff_isArtinianRing.mpr hp
  have hfin : OrthogonallyFinite R := hperf.isDCCPrincipalRight.orthogonallyFinite
  have hsplitop : IsAnnSplitRing Rᵐᵒᵖ := IkedaNakayama.isAnnSplitRing_of_p106_left (R := Rᵐᵒᵖ) hr
  have hco : P83.right R := p83_right_of_isLeftPerfectRing hperf
  have h24 : IsArtinianRing (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) :=
    (SymmetricRingProperty.symmetric_iff' R P24).mp hp.1
  have hss : IsSemisimpleRing (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) :=
    isSemisimpleRing_quotient_jacobson_iff_isArtinianRing.mpr h24
  have hT : NakayamaKasch.IsRightTNilpotent (Ring.jacobson Rᵐᵒᵖ) :=
    NakayamaKasch.isRightTNilpotent_op_of_isLeftTNilpotent hp.2
  exact NakayamaKasch.p81_left_of_annSplit (S := Rᵐᵒᵖ) hsplitop (DartLean.OrthogonallyFinite.op
    hfin) hco
    (fun L hL => NakayamaKasch.exists_isSimpleModule_le_of_isRightTNilpotent hT hL)

/-- **A left Artinian, left and right IN ring is right Kasch.**

Once `R` is left Artinian everything is elementary: `ᵣR` is an Artinian module, so an injective
endomorphism `y ↦ y x` of it is surjective (Fitting), which is `P83.left R`; **Theorem 4.27**
applied to `R` itself then gives `J ⊆ Z_l`.  A nonzero left ideal `Ra` contains a *simple* left
ideal `N` (Artinian), and `N ⊆ l(j)` for every `j ∈ J` because `l(j)` is essential and `N` is
simple — so `l(J)` meets every nonzero principal left ideal.  That is Lemma 1.48's hypothesis
read in `Rᵐᵒᵖ`, and `P81.left Rᵐᵒᵖ = P81.right R`. -/
theorem p81_right_of_isArtinianRing_of_IN (hart : IsArtinianRing R) (hl : P106.left R)
    (hsp : IsSemiperfectRing R) (hfin : OrthogonallyFinite R) :
    P81.right R := by
  have hsplit : IsAnnSplitRing R := IkedaNakayama.isAnnSplitRing_of_p106_left hl
  -- `P83.left R`: injective endomorphisms of the Artinian module `ᵣR` are surjective.
  have hco : P83.left R := by
    intro x hx
    set f : R →ₗ[R] R :=
      { toFun := fun y => y * x
        map_add' := fun y z => add_mul y z x
        map_smul' := fun c y => by simp [smul_eq_mul, mul_assoc] } with hf
    have hinj : Function.Injective f := by
      intro y z hyz
      have : (y - z) * x = 0 := by
        have : y * x = z * x := hyz
        rw [sub_mul, this, sub_self]
      have := hx _ this
      rwa [sub_eq_zero] at this
    obtain ⟨y, hy⟩ := IsArtinian.surjective_of_injective_endomorphism f hinj 1
    have hyx : y * x = 1 := hy
    refine isUnit_iff_exists.mpr ⟨y, ?_, hyx⟩
    have : (x * y - 1) * x = 0 := by
      rw [sub_mul, one_mul, mul_assoc, hyx, mul_one, sub_self]
    have := hx _ this
    rwa [sub_eq_zero] at this
  obtain ⟨-, -, hJZ⟩ :=
    QuasiContinuousSemiperfect.isSemiperfectRing_and_jacobson_le_singular hsplit hfin hco
  refine p81_left_of_isSemiperfectRing_of_essential (R := Rᵐᵒᵖ) (isSemiperfectRing_op hsp) ?_
  intro A hA
  have hAu : A.unop ≠ 0 := fun h => hA (by simpa using congrArg MulOpposite.op h)
  -- A simple left ideal inside `R * A.unop`.
  have hne : ({N : Ideal R | N ≠ ⊥ ∧ N ≤ Ideal.span {A.unop}}).Nonempty :=
    ⟨Ideal.span {A.unop}, by
      refine ⟨fun hbot => hAu ?_, le_rfl⟩
      have : A.unop ∈ (⊥ : Ideal R) := hbot ▸ Ideal.mem_span_singleton_self _
      simpa using this⟩
  obtain ⟨N, ⟨hN0, hNle⟩, hNmin⟩ := IsArtinian.set_has_minimal _ hne
  have hNsimple : ∀ M : Ideal R, M ≤ N → M ≠ ⊥ → M = N := by
    intro M hMN hM0
    by_contra hne'
    exact hNmin M ⟨hM0, hMN.trans hNle⟩ (lt_of_le_of_ne hMN hne')
  obtain ⟨c, hcN, hc0⟩ := N.ne_bot_iff.mp hN0
  have hspanc : Ideal.span {c} = N :=
    hNsimple _ (by rw [Ideal.span_le, Set.singleton_subset_iff]; exact hcN)
      (fun hbot => hc0 (by
        have : c ∈ (⊥ : Ideal R) := hbot ▸ Ideal.mem_span_singleton_self c
        simpa using this))
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp (hNle hcN)
  refine ⟨MulOpposite.op c, ?_, ⟨MulOpposite.op t, ?_⟩, ?_⟩
  · exact fun h => hc0 (by simpa using congrArg MulOpposite.unop h)
  · apply MulOpposite.unop_injective
    simpa [MulOpposite.unop_mul] using ht.symm
  · intro Jop hJop
    have hj : Jop.unop ∈ Ring.jacobson R :=
      TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mp (by simpa using hJop)
    have hess : IsEssential (leftAnnihilator {Jop.unop}) := hJZ _ hj
    have hmeet : leftAnnihilator {Jop.unop} ⊓ N ≠ ⊥ := hess N hN0
    have hle : N ≤ leftAnnihilator {Jop.unop} := by
      have := hNsimple (leftAnnihilator {Jop.unop} ⊓ N) inf_le_right hmeet
      rw [← this]
      exact inf_le_left
    have : c * Jop.unop = 0 := mem_leftAnnihilator_singleton.mp (hle hcN)
    apply MulOpposite.unop_injective
    simpa [MulOpposite.unop_mul] using this

/-- **A left perfect, left and right Ikeda–Nakayama ring is left artinian** — Nicholson–Yousif,
Theorem 6.39, (5) ⟹ (4) ⟹ (1).

* (5) ⟹ (4) — `R` is a **dual ring**: `p81_left_of_p82_left_of_IN` and
  `p81_right_of_p82_left_of_IN` give the two Kasch conditions (the second one is N&Y **Lemma 4.11
  (4)**, the Nakayama-permutation count, proved in
    `DartLean/Slop/QuasiFrobenius/NakayamaKasch.lean`), and N&Y
  **Lemma 6.37** turns them into `P91.left` and `P91.right`.
* (4) ⟹ (1) — **Lemma 6.28** (`AB5Star.isAB5Star_of_dual`) makes the right ideals of the dual
  ring an AB5\* lattice, and **Corollary 6.27** (`isArtinianRing_op_of_dual`) turns that plus
  left perfectness into *right* artinian; Hopkins–Levitzki makes `Rᵐᵒᵖ` Noetherian and
  `isArtinianRing_of_P91_left` transports that to *left* artinian along `P91.left`.

Note that `p81_right_of_isArtinianRing_of_IN` also recovers the right
Kasch condition from left artinianness by an elementary argument, so `p19_of_p82_left_of_IN`
below is proved from it with no further gaps. -/
theorem isArtinianRing_of_p82_left_of_IN (hp : P82.left R) (hl : P106.left R)
    (hr : P106.right R) : IsArtinianRing R := by
  have hperf : IsLeftPerfectRing R := isLeftPerfectRing_iff_isArtinianRing.mpr hp
  have hfin : OrthogonallyFinite R := hperf.isDCCPrincipalRight.orthogonallyFinite
  have hsplitop : IsAnnSplitRing Rᵐᵒᵖ := IkedaNakayama.isAnnSplitRing_of_p106_left (R := Rᵐᵒᵖ) hr
  have hco : P83.right R := p83_right_of_isLeftPerfectRing hperf
  have h24 : IsArtinianRing (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) :=
    (SymmetricRingProperty.symmetric_iff' R P24).mp hp.1
  have hss : IsSemisimpleRing (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) :=
    isSemisimpleRing_quotient_jacobson_iff_isArtinianRing.mpr h24
  have hT : NakayamaKasch.IsRightTNilpotent (Ring.jacobson Rᵐᵒᵖ) :=
    NakayamaKasch.isRightTNilpotent_op_of_isLeftTNilpotent hp.2
  have hkl : P81.left R := p81_left_of_p82_left_of_IN hp hl hr
  have hkr : P81.right R := p81_right_of_p82_left_of_IN hp hl hr
  have hL : P91.left R := IkedaNakayama.p91_left_of_IN_of_kasch hl hr hkl
  have hR : P91.right R := IkedaNakayama.p91_right_of_IN_of_kasch hl hr hkr
  have hart_op : IsArtinianRing Rᵐᵒᵖ :=
    isArtinianRing_op_of_dual (isLeftDualRing_iff.mp hL) (isRightDualRing_of_P91 hR)
      hsplitop (DartLean.OrthogonallyFinite.op hfin) hco hT
  have : IsArtinianRing Rᵐᵒᵖ := hart_op
  have hnoeth : IsNoetherianRing Rᵐᵒᵖ :=
    IsSemiprimaryRing.isNoetherian_iff_isArtinian.mpr hart_op
  exact isArtinianRing_of_P91_left hnoeth hL

/-- **Nicholson–Yousif, Theorem 6.39, (5) ⟹ (1)** (= Camillo–Nicholson–Yousif, Theorem 13,
DART's `CITE_000036`): *a **left perfect**, left and right Ikeda–Nakayama ring is
quasi-Frobenius.*

This single statement is what both `LOG_000198` and `LOG_000199` reduce to.  `T198` is exactly
this theorem read in `Rᵐᵒᵖ` (DART states its perfectness hypothesis on the right, and both the
two-sided IN hypothesis and the quasi-Frobenius conclusion are mirror-invariant); `T199` is
this theorem after `p82_left_of_IN_of_p89_right_of_p83_right` supplies left perfectness.

Everything is proved here except `isArtinianRing_of_p82_left_of_IN`: left artinianness gives
right Kasch (`p81_right_of_isArtinianRing_of_IN`), left Kasch is
`p81_left_of_p82_left_of_IN`, N&Y **Lemma 6.37** (`IkedaNakayama.p91_left_of_IN_of_kasch` and its
mirror) turns the two Kasch conditions into the two dual conditions, Hopkins–Levitzki turns left
artinian into left Noetherian, and Lam (15.1) (`P19_of_isNoetherianRing_of_dual`) finishes. -/
theorem p19_of_p82_left_of_IN (hp : P82.left R) (hl : P106.left R) (hr : P106.right R) :
    P19 R := by
  have hart : IsArtinianRing R := isArtinianRing_of_p82_left_of_IN hp hl hr
  have hperf : IsLeftPerfectRing R := isLeftPerfectRing_iff_isArtinianRing.mpr hp
  have hfin : OrthogonallyFinite R := hperf.isDCCPrincipalRight.orthogonallyFinite
  have : IsArtinianRing R := hart
  have : IsSemiprimaryRing R := inferInstance
  have hsp : IsSemiperfectRing R := IsSemiprimaryRing.isSemiperfectRing
  have hkl : P81.left R := p81_left_of_p82_left_of_IN hp hl hr
  have hkr : P81.right R := p81_right_of_isArtinianRing_of_IN hart hl hsp hfin
  have hL : P91.left R := IkedaNakayama.p91_left_of_IN_of_kasch hl hr hkl
  have hR : P91.right R := IkedaNakayama.p91_right_of_IN_of_kasch hl hr hkr
  have hnoeth : IsNoetherianRing R := IsSemiprimaryRing.isNoetherian_iff_isArtinian.mpr hart
  exact P19_of_isNoetherianRing_of_dual hnoeth hL hR

/-- **The nilpotency of `J` transports from `Rᵐᵒᵖ` to `R`** (`op` reverses products, so it sends
`J(R)^m` into `J(Rᵐᵒᵖ)^m`). -/
theorem isNilpotent_jacobson_of_op (h : IsNilpotent (Ring.jacobson Rᵐᵒᵖ)) :
    IsNilpotent (Ring.jacobson R) := by
  obtain ⟨n, hn⟩ := h
  have hmul : ∀ m : ℕ, (Ring.jacobson Rᵐᵒᵖ) * (Ring.jacobson Rᵐᵒᵖ) ^ m ≤
      (Ring.jacobson Rᵐᵒᵖ) ^ (m + 1) := by
    intro m
    cases m with
    | zero =>
      rw [Submodule.pow_zero, Submodule.pow_succ, Submodule.pow_zero, Submodule.one_mul,
        Ideal.one_eq_top, Ideal.mul_top]
    | succ k => rw [Submodule.pow_succ' _ (Nat.succ_ne_zero k)]
  have key : ∀ m : ℕ, ∀ x : R, x ∈ (Ring.jacobson R) ^ m →
      MulOpposite.op x ∈ (Ring.jacobson Rᵐᵒᵖ) ^ m := by
    intro m
    induction m with
    | zero =>
      intro x _
      rw [Submodule.pow_zero, Ideal.one_eq_top]
      trivial
    | succ m ih =>
      intro x hx
      rw [Submodule.pow_succ] at hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro a ha b hb
        rw [MulOpposite.op_mul]
        exact hmul m (Ideal.mul_mem_mul
          (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr hb) (ih a ha))
      · intro y z hy hz
        rw [MulOpposite.op_add]
        exact Submodule.add_mem _ hy hz
  refine ⟨n, ?_⟩
  rw [Submodule.zero_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  have hmem := key n x hx
  rw [hn, Submodule.zero_eq_bot, Submodule.mem_bot] at hmem
  exact MulOpposite.op_injective (by simpa using hmem)

/-- **Nicholson–Yousif, Corollary 6.40, first half** (= Camillo–Nicholson–Yousif, Corollary 14,
DART's `CITE_000037`): *a left and right IN ring that is I-finite and in which monomorphisms
`R_R → R_R` are epic, and which has ACC on right annihilators, is semiprimary — in particular
**left perfect**.*

N&Y's proof: `R` is right quasi-continuous by Theorem 6.32, so `R` is a **semiperfect, right
continuous** ring by **Theorem 4.27, (4) ⟹ (1)**; Utumi's Theorem 1.26 gives `J = Z_r`; the
Mewborn–Winton Lemma 3.29 (ACC on right annihilators ⟹ `Z_r` nilpotent) makes `J` nilpotent;
so `R` is semiprimary, hence left (and right) perfect.

Formally the whole argument is run in `Rᵐᵒᵖ`, where the repo's left-handed statements apply
verbatim: `QuasiContinuousSemiperfect.isSemiperfectRing_and_jacobson_le_singular` is Theorem 4.27
(and already contains the `J ⊆ Z_l` half of Utumi's theorem, which is all that is needed), and
`Singular.isNilpotent_of_wellFoundedGT_leftAnnihilator` is Mewborn–Winton, fed with
`ACCAnnihilator.wellFoundedGT_leftAnnihilatorPoset` applied to `P89.left Rᵐᵒᵖ` — which is
`P89.right R` definitionally.  `P24`'s symmetry then moves `IsArtinianRing (Rᵐᵒᵖ ⧸ J)` back to
`R`, and `isNilpotent_jacobson_of_op` moves the nilpotency of `J`. -/
theorem isSemiprimary_of_IN_of_orthogonallyFinite_of_p83_right (_hl : P106.left R)
    (hr : P106.right R) (hfin : OrthogonallyFinite R) (hcoH : P83.right R)
    (hacc : P89.right R) : P82.left R := by
  -- N&Y Theorem 6.32 in `Rᵐᵒᵖ`: a right IN ring is right quasi-continuous.
  have hsplit : IsAnnSplitRing Rᵐᵒᵖ := IkedaNakayama.isAnnSplitRing_of_p106_left (R := Rᵐᵒᵖ) hr
  -- N&Y Theorem 4.27, (4) ⟹ (1).
  obtain ⟨hsp, -, hJZ⟩ := QuasiContinuousSemiperfect.isSemiperfectRing_and_jacobson_le_singular
    hsplit (DartLean.OrthogonallyFinite.op hfin) hcoH
  -- Mewborn–Winton: `J(Rᵐᵒᵖ) ⊆ Z(Rᵐᵒᵖ)` is nilpotent under the ACC on left annihilators.
  have hnilop : IsNilpotent (Ring.jacobson Rᵐᵒᵖ) :=
    isNilpotent_of_wellFoundedGT_leftAnnihilator
      (wellFoundedGT_leftAnnihilatorPoset (R := Rᵐᵒᵖ) hacc)
      (fun a ha r => Ideal.mul_mem_right r _ ha) hJZ
  refine isLeftPerfectRing_iff_isArtinianRing.mp ⟨?_, ?_⟩
  · -- `R ⧸ J(R)` is semisimple, by symmetry of `P24`.
    have hart : IsArtinianRing (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) :=
      (isSemiperfectRing_iff_isArtinianRing.mp hsp).1
    have h24 : P24 R := (SymmetricRingProperty.symmetric_iff' R P24).mpr hart
    exact isSemisimpleRing_quotient_jacobson_iff_isArtinianRing.mpr h24
  · exact isLeftTNilpotent_of_isNilpotent (isNilpotent_jacobson_of_op hnilop)

/-- **N&Y Corollary 6.40, first half**, with I-finiteness derived from the ACC on right
annihilators (`orthogonallyFinite_of_p89_right`). -/
theorem p82_left_of_IN_of_p89_right_of_p83_right (hl : P106.left R) (hr : P106.right R)
    (hacc : P89.right R) (hcoH : P83.right R) : P82.left R :=
  isSemiprimary_of_IN_of_orthogonallyFinite_of_p83_right hl hr
    (orthogonallyFinite_of_p89_right hacc) hcoH hacc

end IkedaNakayama

end DartLean
