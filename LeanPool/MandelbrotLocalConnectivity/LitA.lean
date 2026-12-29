/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.Assembly
public import LeanPool.MandelbrotLocalConnectivity.PrimCopyA
public import LeanPool.MandelbrotLocalConnectivity.Primitive
public import LeanPool.MandelbrotLocalConnectivity.Reduction

/-!
# Literal forms of citations about renormalization

Some hypotheses of the top theorem contain a citation together with a short deduction. Here the
citation is stated, and the deduction is proved.
* `LevelCite` [Lyu99, §§5.1-5.2] gives the field `level_mem` of `LiteratureP`;
* `YocCite` [Hub93, Theorem III] and `LitRen` [Sch, math/9902156, Section 2] give the field
  `yoccoz`;
* `LitRen` and `StrUnique` [DH85, Theorem 1] give `PrimCopy.RenormAnyP`.
-/

@[expose] public section

open Set Filter Topology Metric Complex

noncomputable section
namespace MLC.Lit
open MLC.HC MLC.Prim MLC.Primitive MLC.PrimCopy

/-! ## The statements -/

/--
`f_c^p : U → V` is a quadratic-like map with critical point `0`: the first part of the definition
`Renorm`.
-/
def TopQL (c : ℂ) (p : ℕ) (U V : Set ℂ) : Prop :=
  IsOpen U ∧
    IsOpen V ∧
      IsSimplyConnected U ∧
        IsSimplyConnected V ∧
          IsCompact (closure U) ∧
            closure U ⊆ V ∧
              MapsTo (f c)^[p] U V ∧
                (∀ A ⊆ V, IsCompact A → IsCompact (U ∩ (f c)^[p] ⁻¹' A)) ∧
                  (0 : ℂ) ∈ U ∧
                    (∀ z ∈ U, deriv ((f c)^[p]) z = 0 → z = 0) ∧
                      ∀ v ∈ V, (U ∩ (f c)^[p] ⁻¹' { v }).encard ≤ 2

/--
`f_c` is renormalizable of period `p`, of **disjoint type** [Sch, math/9902156, Remark after
Definition 2.1, after McMullen]: "a renormalization of period `n` with little Julia set `K'` is of
… disjoint type if `K'` is disjoint from
`p(K'), p^2(K'), …, p^(n-1)(K')`". In [McM94, Section 7.3]: "disjoint type, if the small Julia
sets are disjoint".
-/
def DisjType (c : ℂ) (p : ℕ) : Prop :=
  1 < p ∧
    ∃ U V,
      TopQL c p U V ∧
        IsConnected (Kf (f c)^[p] U) ∧
          ∀ i k,
            i < k →
              k < p → Disjoint ((f c)^[i] '' Kf (f c)^[p] U) ((f c)^[k] '' Kf (f c)^[p] U)

/--
`f_c` is renormalizable of period `p`, of **`β`-type** [Sch, math/9902156, Remark after Definition
2.1, after McMullen]: "`β`-type if `K'` intersects any of `p(K'), p^2(K'), …, p^(n-1)(K')` only at
a point which corresponds to the landing point of a
fixed ray of the straightened polynomial"; [McM94, Section 7.3]: "`β`-type, if some pair meet at
their `β` fixed points". So some pair meets, and pairs meet only at the images of `β`. As in
`Renorm`, `β` is
given as a fixed point of `f_c^p` that does not disconnect `K'`. -/
def BetaType (c : ℂ) (p : ℕ) : Prop :=
  1 < p ∧
    ∃ U V β,
      TopQL c p U V ∧
        IsConnected (Kf (f c)^[p] U) ∧
          β ∈ Kf (f c)^[p] U ∧
            (f c)^[p] β = β ∧
              IsConnected (Kf (f c)^[p] U \ { β }) ∧
                (∀ i k,
                    i < k →
                      k < p →
                        ∀ z ∈ (f c)^[i] '' Kf (f c)^[p] U ∩ (f c)^[k] '' Kf (f c)^[p] U,
                          z = (f c)^[i] β ∧ z = (f c)^[k] β) ∧
                  ∃ i k,
                    i < k ∧
                      k < p ∧
                        ¬Disjoint ((f c)^[i] '' Kf (f c)^[p] U)
                            ((f c)^[k] '' Kf (f c)^[p] U)

/--
**PROVED where used** (`LitRen.litRen`) [Schleicher, *On fibers and renormalization of Julia sets
and Multibrot sets*, arXiv math/9902156, Section 2, before Definition 2.2]: "It turns out that the
sets of simply `n`-renormalizable unicritical polynomials are organized
in the form of little copies of Multibrot sets: disjoint types occur at primitive copies and
`β`-types occur at non-primitive or satellite copies of Multibrot sets".
Schleicher states this WITHOUT A FULL PROOF: Section 3 says that it is "well known but not so well
published that simply renormalizable parameters of any particular type in the Mandelbrot set are
organized in the form of little Mandelbrot sets", and refers to
[DH85], Douady, [McM94], Milnor, Riedl and Haïssinsky. See also [Lyubich, *Dynamics of quadratic
polynomials I*, math/9503215, §2.5].
The copies are those of `T`, which lists the small copies as words in the prime ones; a copy is
primitive if its main component is attached at its root to no other hyperbolic component (`¬
Prim.Attached`). The root of a satellite
copy is excluded: `f_c` is not renormalizable of this period there [Lyu99, §5.1]. Schleicher takes
the restriction near the critical value, here it is near the critical point, as in [McM94] and
[DH85]. Which parameter of the copy belongs to the straightening is not asserted.
-/
structure LitRen (T : TuningData) : Prop where
  disj :
    ∀ c p,
      DisjType c p →
        ∃ (u : List T.P) (y : M),
          u ≠ [] ∧ ¬Attached T u ∧ T.wordPeriod u = p ∧ ((T.comp u y : M) : ℂ) = c
  beta :
    ∀ c p,
      BetaType c p →
        ∃ (u : List T.P) (y : M),
          u ≠ [] ∧
            Attached T u ∧ (y : ℂ) ≠ 1 / 4 ∧ T.wordPeriod u = p ∧ ((T.comp u y : M) : ℂ) = c

/--
**PROVED** (`Str.strUnique`) [DH85, Chapter I, Theorem 1, with Corollary 3 of Proposition 6: "Let
`c₁` and `c₂` be two points of `M`. If the polynomials `z ↦ z² + c₁` and `z ↦ z² + c₂` are hybrid
equivalent, then `c₁ = c₂`"]: the straightening of a quadratic-like map
with connected filled Julia set is unique; so quoted also in [Sch, math/9902156, Section 2].
-/
def StrUnique : Prop :=
  ∀ (g : ℂ → ℂ) (U V : Set ℂ) (y y' : M), QL g U V → Cls y g U → Cls y' g U → y = y'

/-- **ACCEPTED** (Yoccoz) [Hub93, Theorem III]: "Let `c ∈ M` be a point such that `P_c` is not
infinitely renormalizable. Then `c` has a basis of closed connected neighborhoods in `M`." Hubbard
gives the proof for non-renormalizable `P_c` and only sketches the finitely
renormalizable case. For parameters with only repelling cycles see also [Avila, Kahn, Lyubich,
Shen, Ann. of Math. 170 (2009), 783-797, with 4.3]; for the closures of hyperbolic components
[Schleicher, math/9902155, Corollary 5.3, Proposition 3.5].
The notion of renormalization: Hubbard [Hub93, Part II] asks for a quadratic-like restriction of
`P^k`, `k > 1`, with connected filled Julia set `K'` [DH85], and that the fixed point `α` of `P`
is not in `K'` or is there the "external" fixed point; this excludes the
renormalizations whose sets cross at `α`. `renPeriods c` is the set of the periods of SIMPLE
renormalizations. A map with infinitely many renormalizations of any kind has infinitely many
simple ones [McM94, Theorem 8.4]. So if `renPeriods c` is finite, `P_c` is not infinitely
renormalizable in Hubbard's sense, and Theorem III applies. It has no exception: "If `P_c` has an
indifferent cycle with multiplier different from 1, the result was proved in Theorem I.C" (all
satellite roots are such parameters), and the case of multiplier `1` (`1/4`, the primitive roots)
is treated there too.
At a satellite root `f_c` is not renormalizable with the period of the copy, so this period is not
in `renPeriods c`; the set only becomes smaller, and the statement for it is still Theorem III. -/
def YocCite : Prop := ∀ c : M, (renPeriods c).Finite → LCAt c

/--
**PROVED where used** (`Bd.level₁`) [Lyu99, §§5.1-5.2]: at a point of a small copy other than its
root, `f_c` is simply renormalizable with the period of the copy.
-/
def LevelCite (T : TuningData) : Prop :=
  ∀ (w : List T.P) (y : M),
    w ≠ [] → (y : ℂ) ≠ 1 / 4 → T.wordPeriod w ∈ renPeriods (T.comp w y : M)

/-! ## Quadratic-like maps -/

/-- a simple renormalization is of disjoint type or of `β`-type -/
lemma types {c : ℂ} {p : ℕ} (h : Renorm c p) : DisjType c p ∨ BetaType c p :=
  by
  obtain ⟨h1, U, V, β, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, b1, b2, b3, b4, b5⟩ :=
    h
  have q : TopQL c p U V := ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩
  by_cases hd :
    ∀ i k,
      i < k → k < p → Disjoint ((f c)^[i] '' Kf (f c)^[p] U) ((f c)^[k] '' Kf (f c)^[p] U)
  · exact Or.inl ⟨h1, U, V, q, b1, hd⟩
  · push Not at hd
    obtain ⟨i, k, h2, h3, h4⟩ := hd
    exact Or.inr ⟨h1, U, V, β, q, b1, b2, b3, b4, b5, i, k, h2, h3, h4⟩

lemma simply_unif {ψ : ℂ → ℂ} {U : Set ℂ} {a : ℂ} (h : Unif ψ U a) : IsSimplyConnected U :=
  by
  obtain ⟨χ, hχ, hm, hl, hr⟩ := h.exists_inv
  have hmU : MapsTo ψ (ball 0 1) U := fun t ht => h.image ▸ mem_image_of_mem _ ht
  let e : ball (0 : ℂ) 1 ≃ₜ U :=
    { toFun := hmU.restrict, invFun := hm.restrict,
      left_inv := fun t => Subtype.ext (hl t t.property),
      right_inv := fun z => Subtype.ext (hr z z.property)
      continuous_toFun := h.diff.continuousOn.mapsToRestrict hmU,
      continuous_invFun := hχ.continuousOn.mapsToRestrict hm }
  have : ContractibleSpace (ball (0 : ℂ) 1) :=
    (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
  have : ContractibleSpace U := e.symm.contractibleSpace
  unfold IsSimplyConnected; infer_instance

lemma encard_le_two_aux (a b : ℂ) : ({a, b} : Set ℂ).encard ≤ 2 := by
  refine (encard_insert_le _ _).trans ?_
  rw [encard_singleton]; norm_num

/-- a quadratic-like map in the form `QL` (Riemann maps) is one in the form `TopQL` -/
lemma topQL {c : ℂ} {p : ℕ} {U V : Set ℂ} (h : QL (f c)^[p] U V) : TopQL c p U V :=
  by
  have hmt := h.mapsTo
  have hzero := h.zero_mem
  obtain ⟨⟨ψ, φ, h1, h2, h3⟩, h4, h5⟩ := h
  obtain ⟨χ, hχ, hm, hl, hr⟩ := h1.exists_inv
  obtain ⟨χ', hχ', hm', hl', hr'⟩ := h2.exists_inv
  have key : ∀ z ∈ U, χ z ^ 2 = χ' ((f c)^[p] z) := fun z hz =>
    by
    have := h3 _ (hm hz); rw [hr z hz] at this
    rw [this, hl' _ (sq_mem_ball (hm hz))]
  refine
    ⟨isOpen_unif h1, isOpen_unif h2, simply_unif h1, simply_unif h2, h4, h5, hmt,
      fun A hA hAc => ?_, hzero, fun z hz hd => ?_, fun v hv => ?_⟩
  · -- properness
    have hB : IsCompact (χ' '' A) := hAc.image_of_continuousOn (hχ'.continuousOn.mono hA)
    have hB1 : χ' '' A ⊆ ball 0 1 := by rintro _ ⟨a, ha, rfl⟩; exact hm' (hA ha)
    have hsqb : (fun t : ℂ => t ^ 2) ⁻¹' (χ' '' A) ⊆ ball 0 1 := fun t ht =>
      by
      have h6 := hB1 ht
      rw [mem_ball_zero_iff, norm_pow] at h6
      rw [mem_ball_zero_iff]; exact lt_of_pow_lt_pow_left₀ 2 zero_le_one (by rwa [one_pow])
    have hsq : IsCompact ((fun t : ℂ => t ^ 2) ⁻¹' (χ' '' A)) :=
      Metric.isCompact_of_isClosed_isBounded (hB.isClosed.preimage (by fun_prop))
        (isBounded_ball.subset hsqb)
    have e : U ∩ (f c)^[p] ⁻¹' A = ψ '' ((fun t : ℂ => t ^ 2) ⁻¹' (χ' '' A)) :=
      by
      ext z; constructor
      · rintro ⟨hz, hzA⟩
        exact ⟨χ z, ⟨_, hzA, (key z hz).symm⟩, hr z hz⟩
      · rintro ⟨t, ht, rfl⟩
        have ht1 := hsqb ht
        obtain ⟨a, ha, e⟩ := ht
        refine ⟨h1.image ▸ mem_image_of_mem _ ht1, ?_⟩
        change (f c)^[p] (ψ t) ∈ A
        rw [h3 t ht1, ← show χ' a = t ^ 2 from e, hr' a (hA ha)]; exact ha
    rw [e]; exact hsq.image_of_continuousOn (h1.diff.continuousOn.mono hsqb)
  · -- the critical point
    have ht := hm hz
    set t := χ z with htz
    have hzt : ψ t = z := hr z hz
    have d1 := (h1.diff.differentiableAt (isOpen_ball.mem_nhds ht)).hasDerivAt
    have d2 : HasDerivAt (fun s => (f c)^[p] (ψ s)) (deriv (f c)^[p] z * deriv ψ t) t :=
      by
      have : HasDerivAt (f c)^[p] (deriv (f c)^[p] z) (ψ t) := by rw [hzt]; exact
          ((Pseudo.f_iter_diff c p) z).hasDerivAt
      exact this.comp t d1
    have d3 : HasDerivAt (fun s => φ (s ^ 2)) (deriv φ (t ^ 2) * (2 * t)) t :=
      by
      have h6 : HasDerivAt (fun s : ℂ => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      exact
        HasDerivAt.comp (h := fun s : ℂ => s ^ 2) t
          (h2.diff.differentiableAt (isOpen_ball.mem_nhds (sq_mem_ball ht))).hasDerivAt h6
    have d4 :=
      (d2.congr_of_eventuallyEq (f₁ := fun s => φ (s ^ 2))
            (by
              filter_upwards [isOpen_ball.mem_nhds ht] with s hs using
                (h3 s hs).symm)).unique
        d3
    rw [hd, zero_mul] at d4
    have h7 := Koebe.deriv_ne_zero_of_injOn isOpen_ball h2.diff h2.inj (sq_mem_ball ht)
    have h8 : t = 0 :=
      (mul_eq_zero.1 ((mul_eq_zero.1 d4.symm).resolve_left h7)).resolve_left two_ne_zero
    rw [← hzt, h8, h1.zero]
  · -- the degree
    have hsub : U ∩ (f c)^[p] ⁻¹' { v } ⊆ ψ '' {t | t ^ 2 = χ' v} := fun z hz =>
      ⟨χ z, by rw [mem_ofPred_eq, key z hz.1, show (f c)^[p] z = v from hz.2], hr z hz.1⟩
    refine (encard_le_encard hsub).trans ((encard_image_le _ _).trans ?_)
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (χ' v) (n := 2) (by norm_num)
    refine (encard_le_encard (t := {s, -s}) fun t ht => ?_).trans (encard_le_two_aux _ _)
    rw [mem_ofPred_eq, ← hs] at ht
    exact sq_eq_sq_iff_eq_or_eq_neg.1 ht

/-- an admissible pair with connected filled Julia set is a renormalization of disjoint type
-/
lemma disjType_of_adm {p : ℕ} {c : ℂ} {E V : Set ℂ} (hp : 1 < p) (A : Adm p c E V)
    (hK : IsConnected (Kf (f c)^[p] E)) : DisjType c p :=
  by
  refine ⟨hp, E, V, topQL A.ql, hK, fun i k hik hk => ?_⟩
  have hE : Kf (f c)^[p] E ⊆ E := Kf_subset
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · refine ((A.disjV k (Finset.mem_Ico.2 ⟨by omega, hk⟩)).mono (image_mono hE) ?_).symm
    simpa using hE.trans A.ql.subset
  · exact
      (A.disj i (Finset.mem_Ico.2 ⟨h0, by omega⟩) k (Finset.mem_Ico.2 ⟨by omega, hk⟩)
            hik.ne).mono
        (image_mono hE) (image_mono hE)

/-- the class depends only on the filled Julia set -/
lemma cls_of_eq {g : ℂ → ℂ} {U U' : Set ℂ} {y : ℂ} (h : Cls y g U) (e : Kf g U = Kf g U') :
    Cls y g U' := by unfold Cls at h ⊢; rwa [← e]

/-- the class of `f_c^p` does not depend on the quadratic-like restriction -/
lemma cls_unique (M71 : McM71) (hU : StrUnique) {p : ℕ} (hp : 1 ≤ p) {c : ℂ}
    {E V E' V' : Set ℂ} {y y' : M} (h : QL (f c)^[p] E V) (h' : QL (f c)^[p] E' V')
    (hy : Cls y (f c)^[p] E) (hy' : Cls y' (f c)^[p] E') : y = y' :=
  hU _ E V y y' h hy (cls_of_eq hy' (M71 p c E V E' V' hp h h' hy.1 hy.2.1 hy'.1).symm)

/-! ## The deductions -/

variable {T : TuningData}

lemma lvl_eq (l : ℕ → T.P) (n : ℕ) : T.lvlPeriod l n = T.wordPeriod (T.pre l n) := by
  induction n with
  | zero => simp [TuningData.lvlPeriod, TuningData.wordPeriod, TuningData.pre]
  | succ n ih => rw [T.lvlPeriod_succ, ih, T.pre_add]; simp [TuningData.wordPeriod, TuningData.pre]

/--
**The field `level_mem`**: a point of the level `n + 1` is not the root of the copy of the level
`n`, since `1/4` lies in no small copy (`hq`).
-/
theorem level_mem (hq : ∀ i x, ((T.τ i x : M) : ℂ) ≠ 1 / 4) (h : LevelCite T) :
    ∀ c l, T.Itin c l → ∀ n, 1 ≤ n → T.lvlPeriod l n ∈ renPeriods c :=
  by
  intro c l hl n hn
  obtain ⟨y, hy⟩ := hl (n + 1)
  have h1 : T.pre (fun k => l (n + k)) 1 = [l n] := by simp [TuningData.pre]
  rw [T.pre_add, T.comp_append, h1] at hy
  have hne : T.pre l n ≠ [] := fun h0 => by
    have := T.pre_length l n
    rw [h0] at this
    simp at this
    omega
  have h2 := h (T.pre l n) (T.τ (l n) y) hne (hq _ _)
  rw [show T.comp (T.pre l n) (T.τ (l n) y) = c by simpa [TuningData.comp] using hy] at h2
  rw [lvl_eq]; exact h2

/--
every period of simple renormalization is the period of a small copy that contains the parameter
-/
lemma ren_copy (L : LitRen T) {c : ℂ} {p : ℕ} (h : Renorm c p) :
    ∃ (u : List T.P) (y : M), u ≠ [] ∧ T.wordPeriod u = p ∧ ((T.comp u y : M) : ℂ) = c :=
  by
  rcases types h with h | h
  · obtain ⟨u, y, h1, -, h2, h3⟩ := L.disj c p h; exact ⟨u, y, h1, h2, h3⟩
  · obtain ⟨u, y, h1, -, -, h2, h3⟩ := L.beta c p h; exact ⟨u, y, h1, h2, h3⟩

/-- **The field `yoccoz`** -/
theorem yoccoz (L : LitRen T) (h : YocCite) : ∀ c, ¬ T.InfRen c → LCAt c := fun c hc => by
  refine h c ((((not_infinite.1 hc).image T.wordPeriod)).subset fun p hp => ?_)
  obtain ⟨u, y, -, h1, h2⟩ := ren_copy L hp
  exact ⟨u, ⟨y, Subtype.ext h2⟩, h1⟩

/--
**`PrimCopy.RenormAnyP`** from the literal statements: the period and the primitivity are from
`LitRen`, the parameter from `McM71` and `StrUnique`.
-/
theorem renormAnyP {𝒦 : List T.P → M → Set ℂ} (L : LitRen T) (hU : StrUnique) (M71 : McM71)
    (hT : TuningClassP T 𝒦) : RenormAnyP T 𝒦 := fun p c E V y hp A hy =>
  by
  obtain ⟨u, y', h1, h2, h3, h4⟩ := L.disj c p (disjType_of_adm (by omega) A hy.2.1)
  obtain ⟨w, i, rfl⟩ : ∃ w i, u = w ++ [i] := ⟨_, _, (List.dropLast_append_getLast h1).symm⟩
  obtain ⟨E', V', k1, k2, -⟩ := hT w i h2 y'
  rw [show pt T w i y' = c from h4, show per T w i = p from h3] at k1 k2
  have e : y = y' := cls_unique M71 hU (by omega) A.ql k1 hy k2
  exact ⟨w, i, h3, by rw [e]; exact h4.symm, fun h => absurd h h2⟩

end MLC.Lit
