/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section7.GeneralPackage
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra69sExistsSeq
public import LeanPool.AbstractElementaryCategoricity.Section6.Infra610sTaPlace

/-!
- result: Theorem 6.10 (stationary free extension), arbitrary working scheme, mixed levels
- step: a placement over `B` answering, on a move of every query it covers, as the majority of a
  long approximation sequence for `p`
- excerpt: aec.tex 2710 "There is a specified actual type p_B over B, called its free lift,
  extending p. At every desired query size whose approximation and testing costs are bounded at the
  originating level, it is computed by transporting sufficiently long approximations in A ... in a
  mixed-level use the costs must remain below the level of A." With Lemma 6.9 (aec.tex 2701 "At
  sufficiently closed levels there are approximation sequences for p = tp(v/A) at size τ, of every
  prescribed bounded infinite length κ").
- note: piece of `infra_610s_exist`; single-model source `infra_78_tied_at_mixed` (Lemma 6.9
  sequences and the Proposition 4.9 chart placement). Interpretation, not a repair.
- proof: eventual.pdf p. 45 "Use τ = c(σ) and κ = τ⁺. In a well-ordered chart of B prescribe the
  majority answers on every query of size at most τ ... Lemma 6.4 gives a placement realizing all
  of them" and "For a larger desired bounded query size τ′, repeat with a power closed bound at
  least c(σ, τ′)": the size is the power-closed bound `τ = 2^(lam + ℵ₀ + b + σ)` below `ν` (a
  strong limit at closed levels), with a Lemma 6.9 sequence at exactly that size
  (`infra_69s_exists_seq`), then `infra_610s_ta_place`.
-/

@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

/-- **Majority placement (any scheme, mixed levels).** At sufficiently closed levels `ν ≤ μ`, for
a bounded type `p` over a level-`ν` object `A` hosted at `ν`, an arrow `f : A → B` to level `μ`
and any `lam < ν`: an approximation sequence for `p` at a size `τ` with `lam ≤ τ < ν`, longer
than `τ + ℵ₀`, and a tuple `qB` over `B` hosted at `μ` whose answer on every query `Z` of size at
most `τ` from `B` is the majority value of the sequence on a move of `Z` into `A`. -/
theorem infra_610s_tied_at {K : AbstractElementaryClass.{u}} {S : SystemShape.{u}}
    (W : WorkingScheme K S) (hW : IsWorkingPackage W) [CategoricalUnbounded K]
    (T5 : Set Cardinal.{u}) (hT5 : EligibleSubclass W.eligible T5) :
    ∃ T, EligibleSubclass T5 T ∧
      ∀ ν μ, ν ∈ T → μ ∈ T → ∀ (hν : ν ∈ W.eligible) (hμ : μ ∈ W.eligible), ν ≤ μ →
      ∀ {A : W.Object ν hν} {B : W.Object μ hμ}
        (f : SystemArrow K S (W.asSystem hν A) (W.asSystem hμ B))
        (_hf : W.permitted (X := A) (Y := B) f) (p : TupleOver K S W hν A),
        p.ν = ν → #p.idx < ν → ∀ lam, lam < ν →
        ∃ (seq : ApproximationSequence p) (qB : TupleOver K S W hμ B) (eB : p.idx ≃ qB.idx),
          qB.ν = μ ∧ lam ≤ seq.τ ∧ seq.τ + ℵ₀ < #(seq.κIndex) ∧ seq.τ < ν ∧
          ∀ {ι : Type u} (Z : ι → Occurrence K S (W.asSystem hμ B)), #ι ≤ seq.τ →
            ∃ Z0 : ι → Occurrence K S (W.asSystem hν A),
              General.infra78IsMoveMixed f seq Z Z0 ∧
              IsMajorityValue seq Z0 qB.hν qB.host
                (General.infra612Anchored eB qB.incl qB.val Z) := by
  classical
  obtain ⟨tail⟩ := infra_72_testing_tail W hW T5 hT5
  obtain ⟨T1, h1, Hseq⟩ := infra_69s_exists_seq W hW T5 hT5
  refine ⟨tail.T ∩ T1, tail.subclass.inter h1, ?_⟩
  rintro ν μ ⟨hνT, hν1⟩ ⟨hμT, hμ1⟩ hν hμ hνμ A B f hf p hpν hidx lam hlam
  have hν0 : ℵ₀ < ν := (tail.mem hνT).2.1
  have hνC : ν ∈ tail.C.tail := (tail.mem hνT).1
  have hel : ν ∈ tail.C.P.eligible := (hνC.2.1 ℵ₀ le_rfl hν0).1.1
  have hsl := hel.1.working.strongLimit
  have := S.vertexFinite
  let σ : Cardinal.{u} := max (#p.idx) ℵ₀
  let b : Cardinal.{u} := General.labelSup tail.fs
  have hσν : σ < ν := max_lt hidx hν0
  have hbν : b < ν := tail.lab hνT
  let lam' : Cardinal.{u} := max lam ℵ₀ + b + σ
  have hlam'ν : lam' < ν :=
    add_lt_of_lt hν0.le (add_lt_of_lt hν0.le (max_lt hlam hν0) hbν) hσν
  have hσlam' : σ ≤ lam' := le_add_self
  have hlam'0 : ℵ₀ ≤ lam' := (le_max_right _ _).trans (le_self_add.trans le_self_add)
  let χ : Cardinal.{u} := (2 : Cardinal.{u}) ^ lam'
  have hχν : χ < ν := hsl.isStrongPrelimit hlam'ν
  have hlam'χ : lam' < χ := cantor lam'
  have hχ0 : ℵ₀ ≤ χ := hlam'0.trans hlam'χ.le
  obtain ⟨seq, -, hlong, hτν, hτ⟩ := Hseq ν hν1 hν p hpν hidx χ hχν
  have hτχ : seq.τ = χ := hτ.trans (max_eq_left hχ0)
  have hστ : σ < seq.τ := hτχ ▸ hσlam'.trans_lt hlam'χ
  have hpow : seq.τ ^ σ = seq.τ := by
    rw [hτχ, ← power_mul, mul_eq_left hlam'0 hσlam' (ne_of_gt (aleph0_pos.trans_le (le_max_right
      _ _)))]
  have hlab : ∀ v, #(tail.fs.Lab v) < seq.τ := fun v =>
    hτχ ▸ ((le_ciSup (f := fun v => #(tail.fs.Lab v)) (Set.finite_range _).bddAbove v).trans
      ((le_add_self : b ≤ max lam ℵ₀ + b).trans le_self_add)).trans_lt hlam'χ
  obtain ⟨qB, eB, hq, H⟩ := infra_610s_ta_place hW tail hμT hνμ f hf p hpν seq hlong hτν hστ hpow
    hlab
  refine ⟨seq, qB, eB, hq, ?_, hlong, hτν, H⟩
  rw [hτχ]
  exact ((le_max_left lam ℵ₀).trans (le_self_add.trans le_self_add)).trans hlam'χ.le

end
end AEC
