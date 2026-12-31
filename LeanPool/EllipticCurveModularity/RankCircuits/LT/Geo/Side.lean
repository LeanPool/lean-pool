/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Geo.Sail
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Base.Fixed

/-! # Tokens and intermediate sides of a cyclic extension -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo

open XL.Auto

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

variable {K : Type} [Field K] [NumberField K]

/-- A quadratic datum over `F` whose polynomial `x^2 - b x - a` has no root in `E` after applying
`t.i`. -/
@[ext]
structure Token (t : Flight F E) where
  /-- The quadratic datum over `F` defining the token. -/
  p : Reed F
  irreducible : ∀ x, x^2 ≠ t.i p.a + t.i p.b * x

/-- An intermediate field `K` between `F` and `E`, with an endomorphism `σ` of period `n` fixing
exactly `F`, where `k * n = t.d`. -/
structure Side (t : Flight F E) (K : Type) [Field K] [NumberField K] where
  /-- The field embedding of `F` into `K`. -/
  i : F →+* K
  /-- The field embedding of `K` into `E`. -/
  j : K →+* E
  /-- The endomorphism of `K` whose fixed points are the image of `F`. -/
  σ : K →+* K
  /-- The degree `n` of `K` over `F`, which is the period of `σ`. -/
  n : ℕ
  /-- The complementary factor `k` with `k * n = t.d`. -/
  k : ℕ
  base : ∀ x, j (i x) = t.i x
  kn : k * n = t.d
  sail : Sail i σ n
  sailB : ∀ r, Sail (B.map r i) (B.map r σ) n

namespace Side

variable (t : Flight F E)

theorem free : ∃ u : E, ∀ j, 0 < j → j < t.d → IsUnit (u - t.job^[j] u) := by
  have : ∃ u, t.σ u ≠ u := by
    by_contra! h
    have e : t.σ = 1 := RingEquiv.ext h
    exact t.prime.ne_one (by rw [← t.order,e,orderOf_one])
  obtain ⟨u,h⟩ := this
  have pt : Function.IsPeriodicPt t.job t.d u := t.job_d u
  rcases (Nat.dvd_prime t.prime).mp pt.minimalPeriod_dvd with p|p
  · refine (h ?_).elim
    have e := Function.iterate_minimalPeriod (f := t.job) (x := u)
    simpa only [p, Function.iterate_one] using! e
  refine ⟨u,fun j pos lt => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun e => ?_)⟩
  have dj := (show Function.IsPeriodicPt t.job j u from e.symm).minimalPeriod_dvd
  exact lt.not_ge (Nat.le_of_dvd pos (p ▸ dj))

theorem prismB (K : Type) [Field K] [NumberField K] (r : Row) : Prism (B K r) :=
  ⟨Air r,XL.Seed.Emb K,inferInstance,inferInstance,inferInstance,B.eval r,fun x =>
      (B.unit_iff x).mpr⟩

/-- The side with `K = E`, automorphism `t.job` and `n = t.d`. -/
def up : Side t E where
  i := t.i
  j := RingHom.id _
  σ := t.job
  n := t.d
  k := 1
  base _ := rfl
  kn := one_mul _
  sail := ⟨t.i.injective,t.fixed,t.job_d,free t,t.prime.pos,.of_field _⟩
  sailB r := ⟨(B.map_isometry _ _).injective,t.fixedB,t.jobB_d,by
    obtain ⟨u,h⟩ := free t
    refine ⟨B.diag r u,fun j hj hd => ?_⟩
    rw [← t.deckB,B.map_diag,t.deck_iterate,← map_sub]
    exact (h j hj hd).map _,t.prime.pos,prismB _ _⟩

theorem sail_id {R : Type} [CommRing R] (r : Prism R) :
    Sail (RingHom.id R) (RingHom.id R) 1 :=
  ⟨Function.injective_id, by simp, fun _ => rfl, ⟨0, fun j hj h => by omega⟩, Nat.one_pos,r⟩

theorem block_id (r : Row) : B.map r (RingHom.id K) = RingHom.id _ := by
  ext x a; simp; congr 1

/-- The side with `K = F`, trivial automorphism and `n = 1`. -/
def down : Side t F where
  i := RingHom.id _
  j := t.i
  σ := RingHom.id _
  n := 1
  k := t.d
  base _ := rfl
  kn := mul_one _
  sail := sail_id (.of_field _)
  sailB r := by rw [block_id]; exact sail_id (prismB _ _)

end Side

variable {t : Flight F E}

/-- The local quadratic datum at row `r` obtained from that of the token `q`. -/
def Token.loc (q : Token t) (r : Row) : Reed (B F r) := q.p.map (B.diag r)

namespace Side

variable (s : Side t K)

theorem kpos : 0 < s.k := Nat.pos_of_ne_zero fun h => t.prime.ne_zero (by rw [← s.kn,h,zero_mul])

/-- The equation stating that the `σ`-`bfold` of `δ` equals the image of the companion matrix of
`q`. -/
def Solves (q : Token t) (δ : GL2 K) : Prop :=
  bfold (GL2.map s.σ) s.n δ = GL2.map s.i q.p.mat

/-- The condition that the `σ`-`bfold` of `δ` has the same trace and determinant as the companion
matrix of `q`. -/
def Tagged (q : Token t) (δ : GL2 K) : Prop :=
  traceDet (bfold (GL2.map s.σ) s.n δ) = traceDet (GL2.map s.i q.p.mat)

theorem tagged_fiber {q δ} (h : s.Solves q δ) (x) :
    s.Tagged q x ↔ ∃ g, whirl s.σ δ g = x := s.sail.fiber h x

theorem tagged_solves {q δ} (h : s.Tagged q δ) : ∃ y, s.Solves q y := by
  obtain ⟨_,hy⟩ := s.sail.center q.p h
  exact ⟨_,hy⟩

theorem tagged_whirl (q δ x) : s.Tagged q (whirl s.σ δ x) ↔ s.Tagged q δ := by
  simp only [Tagged, whirl, bfold_traceDet_action s.σ s.sail.period]

theorem tagged_unique {q q' δ} (h : s.Tagged q δ) (h' : s.Tagged q' δ) : q = q' := by
  have e := h.symm.trans h'
  simp only [traceDet_map, Reed.traceDet_mat, Prod.map_apply, Prod.mk.injEq] at e
  exact Token.ext (Reed.ext (neg_injective (s.i.injective e.2)) (s.i.injective e.1))

theorem solves_down (q : Token t) : (down t).Solves q q.p.mat := by
  simp only [Solves, down, bfold_one]
  rfl

/-- The local form at row `r` of `Solves`: the `bfold` of `δ` equals the image of `(q.loc r).mat`.
-/
def SolvesB (q : Token t) (r : Row) (δ : GL2 (B K r)) : Prop :=
  bfold (GL2.map (B.map r s.σ)) s.n δ = GL2.map (B.map r s.i) (q.loc r).mat

theorem solves_block {q δ} (h : s.Solves q δ) (r) :
    s.SolvesB q r (GL2.map (B.diag r) δ) := by
  unfold Solves at h
  unfold SolvesB
  rw [← glmap_bfold s.σ _ (fun x => (B.map_diag ..).symm),h,Token.loc,← Reed.map_mat]
  ext <;> simp

end Side

end OAI.NumberTheory.RankCircuits.LT.Geo
