/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.PositivePowerAtomRegularity
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Data.List.Induction
public import Mathlib.Topology.Order.Basic
public import Mathlib.Tactic.Linarith
public import LeanPool.Hilbert16.Proof.PositiveWord
public import LeanPool.Hilbert16.Proof.PositiveWord.EvalAppend
public import LeanPool.Hilbert16.Proof.PositiveWord.ConsLegality
public import LeanPool.Hilbert16.Proof.PositiveWord.RestrictLegality
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.OrderClosed

/-!
# A common legal tube for finitely many parameter-dependent positive-power words

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §1.1, lines 53–78,
and §3.3, lines 350–355 and 378; `coord/PROOF_ROUTE.md`, Section 3, item 3.
DAG node: `C09_UniformLegalTube`.

The inventory consists of fixed finite lists of raw coefficient functions. Positivity of
their coefficients is required initially only at the reference parameter, then obtained on
an open parameter neighborhood. The supplied lists and every intermediate value are retained
when constructing actual `PositiveWord`s. The spatial compact set can be empty or a singleton.
Additional continuous strict inequalities can restrict the same common product neighborhood.
-/

@[expose] public section

namespace Hilbert16.UniformLegalTube

open Set

/-- The three real coefficient functions of a raw parameter-dependent power segment.

Source: the segments `a + c * x^ν` in §1.1, lines 53–58, and the local parameter choices
in §3.3, lines 350–355. Unlike `PowerSegment`, these data impose no global positivity:
the theorem below supplies the proofs needed to form actual segments near the reference point.
-/
structure Coefficients (E : Type*) where
  /-- Translation, allowed to have either sign. -/
  a : E → ℝ
  /-- Multiplicative coefficient, required to be positive only locally. -/
  c : E → ℝ
  /-- Real exponent, required to be positive only locally. -/
  nu : E → ℝ

/-- Evaluate raw coefficient triples in traversal order, with no positivity assumption.

Source: the word composite in §1.1, lines 53–58. `rawEval (w.take k) p x` is its kth
raw prefix. This total formula uses Mathlib's real power; continuity is asserted only where
all preceding bases are positive. The empty list returns `x`.
-/
noncomputable def rawEval {E : Type*} (w : List (Coefficients E)) (p : E) (x : ℝ) : ℝ :=
  w.foldl (fun y s ↦ s.a p + s.c p * Real.rpow y (s.nu p)) x

/-- Every listed atom has positive multiplier and exponent at the specified parameter.

Source: the coefficient inequalities in §1.1, lines 53–58. This predicate is independent
of the spatial input set, so it remains substantive when that set is empty.
-/
def PositiveAt {E : Type*} (w : List (Coefficients E)) (p : E) : Prop :=
  ∀ s ∈ w, 0 < s.c p ∧ 0 < s.nu p

/-- Form the actual positive-power word using the original coefficients and their proofs.

Source: §1.1, lines 53–58. `attach.map` preserves the chosen order and number of atoms.
All coefficient data are explicit; positivity proofs come from the input `h`, and no choice
of a different representation or globally positive extension is made.
-/
noncomputable def toWord {E : Type*} (w : List (Coefficients E)) (p : E)
    (h : PositiveAt w p) : PositiveWord :=
  w.attach.map fun s ↦
    { a := s.val.a p
      c := s.val.c p
      nu := s.val.nu p
      c_pos := (h s.val s.property).1
      nu_pos := (h s.val s.property).2 }

/-- The explicit common-tube conclusions for the fixed inventory and extra inequalities.

Source: §1.1, lines 53–78, and §3.3, lines 350–355 and 378. Coefficient positivity is
quantified over `U` alone. Prefix positivity, joint continuity, and auxiliary inequalities
hold on `U × V`. Every actual word has the original length and raw prefix evaluations.
For a decomposition `A ++ Z`, the suffix is legal on the moving image `A.eval '' V`.
Restriction gives the same assertion on `A.eval '' K` whenever `K ⊆ V`. This predicate
does not assert an inverse identity or that any of these maps preserves `V`.
-/
def TubeOn {E : Type*} [TopologicalSpace E]
    (inventory : List (List (Coefficients E))) (extra : List (E × ℝ → ℝ))
    (U : Set E) (V : Set ℝ) : Prop :=
  (∀ p ∈ U, ∀ w ∈ inventory, PositiveAt w p) ∧
  (∀ w ∈ inventory, ∀ k : ℕ, k ≤ w.length →
    (∀ p ∈ U, ∀ x ∈ V, 0 < rawEval (w.take k) p x) ∧
    ContinuousOn (fun z : E × ℝ ↦ rawEval (w.take k) z.1 z.2) (U ×ˢ V)) ∧
  (∀ f ∈ extra, ∀ p ∈ U, ∀ x ∈ V, 0 < f (p, x)) ∧
  (∀ w ∈ inventory, ∀ p ∈ U, ∀ h : PositiveAt w p,
    let W := toWord w p h
    W.length = w.length ∧
    (∀ k : ℕ, ∀ x : ℝ, W.prefixEval k x = rawEval (w.take k) p x) ∧
    W.LegalOn V ∧
    (∀ k : ℕ, k ≤ w.length → PositiveWord.LegalOn (W.take k) V) ∧
    (∀ A Z : PositiveWord, W = A ++ Z → A.LegalOn V ∧ Z.LegalOn (A.eval '' V)))

private theorem rawEval_regular_at (d : ℕ) :
    ∀ (w : List (Coefficients (Fin d → ℝ))) (z : (Fin d → ℝ) × ℝ),
      (∀ k, k ≤ w.length → 0 < rawEval (w.take k) z.1 z.2) →
      ((∀ s ∈ w, ContinuousAt s.a z.1 ∧ ContinuousAt s.c z.1 ∧ ContinuousAt s.nu z.1) →
        ContinuousAt (fun q ↦ rawEval w q.1 q.2) z) ∧
      ((∀ s ∈ w, AnalyticAt ℝ s.a z.1 ∧ AnalyticAt ℝ s.c z.1 ∧ AnalyticAt ℝ s.nu z.1) →
        AnalyticAt ℝ (fun q ↦ rawEval w q.1 q.2) z) := by
  classical
  intro w
  induction w using List.reverseRecOn with
  | nil => intro z hz; exact ⟨fun _ ↦ continuousAt_snd, fun _ ↦ analyticAt_snd⟩
  | append_singleton w s ih =>
    intro z hz
    have hw : ∀ k, k ≤ w.length → 0 < rawEval (w.take k) z.1 z.2 := by
      intro k hk
      simpa [List.take_append_of_le_length hk] using hz k (by simp; omega)
    have hp : 0 < rawEval w z.1 z.2 := by simpa using hw w.length le_rfl
    have hatom := positive_power_atom_regularity d s.a s.c s.nu
      (fun q ↦ rawEval w q.1 q.2) z hp
    constructor
    · intro hc
      have hs := hc s (by simp)
      have hwc := (ih z hw).1 (fun t ht ↦ hc t (by simp [ht]))
      simpa [rawEval, List.foldl_append] using hatom.1 hs.1 hs.2.1 hs.2.2 hwc
    · intro hc
      have hs := hc s (by simp)
      have hwa := (ih z hw).2 (fun t ht ↦ hc t (by simp [ht]))
      simpa [rawEval, List.foldl_append] using hatom.2 hs.1 hs.2.1 hs.2.2 hwa

/-- Finitely many locally positive power words admit one common open legal tube.

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §1.1, lines 53–78,
and §3.3, lines 350–355 and 378; the explicit neighborhood bridge requested in
`coord/PROOF_ROUTE.md`, Section 3, item 3. Node `C09_UniformLegalTube`.

The parameter space is `Fin d → ℝ`, including `d = 0`. All lists are fixed before choosing
the neighborhoods. Each auxiliary function may have its own open continuity neighborhood.
The analytic clause shrinks only the parameter neighborhood and requires no analyticity of
the auxiliary functions. The interval clause supplies a smaller positive open interval
when `K = [a,b]`, also when `a = b`; its inclusion in `V` preserves the analytic clause too.

Natural-language proof (the eight steps of the node):

1. Since the inventory and each list are finite, continuity of the coefficients at `p0`
   and `ContinuousAt.eventually_lt` give a common open neighborhood `Pplus ⊆ P` of `p0`
   where every multiplier and exponent is positive. This is done independently of `K`.
   In particular, when `K` is empty we may take `U = Pplus` and `V = ∅`; coefficient
   positivity still holds even though all assertions about spatial inputs are vacuous.
2. For each `x ∈ K`, induct over the prefixes at `(p0,x)`. The zeroth prefix is the spatial
   projection. Each next prefix is a translated variable power of the preceding one.
   The preceding value is positive by `hprefix`; the continuous clause of
   `C09_PositivePowerAtomRegularity` makes the next prefix continuous there. Its positivity
   comes from the separate reference inequality, not from a sign condition on translations.
3. Apply the strict-inequality neighborhood lemma to each prefix and each extra function.
   The extra function is continuous at `(p0,x)` because its supplied domain is open.
   Let `S` consist of `(p,y)` with `p ∈ Pplus`, `y > 0`, all required raw prefix values
   positive and all extra values positive. Finite intersection shows `S ∈ 𝓝 (p0,x)`
   for every `x ∈ K`. No global continuity through zero bases, or global openness of `S`,
   is needed.
4. Apply `C08_CompactProductNeighborhood`, namely `IsCompact.mem_prod_nhdsSet_of_forall`,
   with parameter filter `𝓝 p0`. It gives `S ∈ 𝓝 p0 ×ˢ 𝓝ˢ K`. Product-filter and open
   neighborhood bases yield open `U` containing `p0` and open `V` containing `K` with
   `U ×ˢ V ⊆ S`. Intersect `U` with `Pplus` and `V` with `(0,∞)`, so their individual
   inclusions also hold in the empty-compact case. These choices give all inequalities.
5. For `p ∈ U`, `toWord` packages the original triples with the coefficient positivity
   proofs. Induction on the list identifies every actual prefix evaluation with its raw
   fold and preserves length. The raw inequalities give `LegalOn`, and `List.take_take`
   gives legality of every prefix word. At any `(p,y) ∈ U ×ˢ V`, repeat the prefix
   continuity induction using openness of `P`, the coefficient continuity on `P`, and
   positivity of all previous bases. This yields joint continuity throughout the product.
6. Given the open analytic coefficient neighborhood `Q`, take `Ua = U ∩ Q`. All previous
   conclusions restrict to `Ua ×ˢ V`. At each point, induct over prefixes using the
   analytic clause of `C09_PositivePowerAtomRegularity`: near a positive base the power
   equals `exp (log H * nu)`, so analytic composition, multiplication and addition apply.
   The input projection is analytic. The extra functions only restrict the domain and
   need no analytic hypothesis.
7. If the actual word is `A ++ Z`, the first `A.length` prefixes give legality of `A`.
   The prefix of length `A.length + k` is `A ++ Z.take k`; `PositiveWord.eval_append`
   identifies its value with the kth prefix of `Z` at `A.eval x`. Thus all suffix prefixes
   are positive on `A.eval '' V`, including its input and final value. Equivalently one
   can induct with `PositiveWord.legalOn_cons`. `PositiveWord.LegalOn.mono` restricts this
   to `A.eval '' K`. Any inverse identities require separate algebraic proofs.
8. If `K = [a,b]` with `0 < a ≤ b`, openness of `V` at the two endpoints gives a small
   `δ > 0`, also smaller than `a/2`, such that `(a-δ,b+δ) ⊆ V`: points below `a` or above
   `b` lie in the respective endpoint neighborhoods, and points between them lie in `K`.
   Set `l = a-δ`, `r = b+δ` and restrict the tube conclusions to this interval. The argument
   works for `a = b`. Restricting the analytic product to the same interval also preserves
   every analytic prefix assertion.
-/
theorem uniform_legal_tube (d : ℕ)
    (inventory : List (List (Coefficients (Fin d → ℝ))))
    (extra : List (((Fin d → ℝ) × ℝ) → ℝ))
    (p0 : Fin d → ℝ) (K : Set ℝ) (P : Set (Fin d → ℝ))
    (hK : IsCompact K) (hKpos : K ⊆ Ioi 0) (hP : IsOpen P) (hp0 : p0 ∈ P)
    (hcoeff : ∀ w ∈ inventory, ∀ s ∈ w,
      ContinuousOn s.a P ∧ ContinuousOn s.c P ∧ ContinuousOn s.nu P)
    (hcoeffpos : ∀ w ∈ inventory, PositiveAt w p0)
    (hprefix : ∀ w ∈ inventory, ∀ k : ℕ, k ≤ w.length →
      ∀ x ∈ K, 0 < rawEval (w.take k) p0 x)
    (hextra : ∀ f ∈ extra,
      (∃ O : Set ((Fin d → ℝ) × ℝ), IsOpen O ∧ {p0} ×ˢ K ⊆ O ∧ ContinuousOn f O) ∧
      ∀ x ∈ K, 0 < f (p0, x)) :
    ∃ U : Set (Fin d → ℝ), ∃ V : Set ℝ,
      IsOpen U ∧ p0 ∈ U ∧ U ⊆ P ∧ IsOpen V ∧ K ⊆ V ∧ V ⊆ Ioi 0 ∧
      TubeOn inventory extra U V ∧
      (∀ Q : Set (Fin d → ℝ), IsOpen Q → p0 ∈ Q →
        (∀ w ∈ inventory, ∀ s ∈ w,
          AnalyticOnNhd ℝ s.a Q ∧ AnalyticOnNhd ℝ s.c Q ∧ AnalyticOnNhd ℝ s.nu Q) →
        ∃ Ua : Set (Fin d → ℝ), IsOpen Ua ∧ p0 ∈ Ua ∧ Ua ⊆ U ∩ Q ∧
          TubeOn inventory extra Ua V ∧
          ∀ w ∈ inventory, ∀ k : ℕ, k ≤ w.length →
            AnalyticOnNhd ℝ (fun z : (Fin d → ℝ) × ℝ ↦ rawEval (w.take k) z.1 z.2)
              (Ua ×ˢ V)) ∧
      (∀ a b : ℝ, 0 < a → a ≤ b → K = Icc a b →
        ∃ l r : ℝ, 0 < l ∧ l < a ∧ b < r ∧ Ioo l r ⊆ V ∧
          TubeOn inventory extra U (Ioo l r)) := by
  classical
  have reg := rawEval_regular_at d
  have pref_eq : ∀ (w : List (Coefficients (Fin d → ℝ))) p (h : PositiveAt w p) k x,
      (toWord w p h).prefixEval k x = rawEval (w.take k) p x := by
    intro w
    induction w with
    | nil => intro p h k x; simp [toWord, PositiveWord.prefixEval, PositiveWord.eval, rawEval]
    | cons s w ih =>
      intro p h k x
      have ht : PositiveAt w p := fun t hm ↦ h t (by simp [hm])
      let atom : PowerSegment := ⟨s.a p, s.c p, s.nu p,
        (h s (by simp)).1, (h s (by simp)).2⟩
      have he : toWord (s :: w) p h = atom :: toWord w p ht := by
        simp [toWord, atom, List.map_map, Function.comp_def]
      cases k with
      | zero => simp [PositiveWord.prefixEval, PositiveWord.eval, rawEval]
      | succ k =>
        rw [he]
        simpa [PositiveWord.prefixEval, PositiveWord.eval, rawEval, atom, PowerSegment.eval]
          using ih p ht k (atom.eval x)
  have build : ∀ (U : Set (Fin d → ℝ)) (V : Set ℝ),
      (∀ p ∈ U, ∀ w ∈ inventory, PositiveAt w p) →
      (∀ w ∈ inventory, ∀ k, k ≤ w.length →
        (∀ p ∈ U, ∀ x ∈ V, 0 < rawEval (w.take k) p x) ∧
        ContinuousOn (fun q : (Fin d → ℝ) × ℝ ↦ rawEval (w.take k) q.1 q.2) (U ×ˢ V)) →
      (∀ f ∈ extra, ∀ p ∈ U, ∀ x ∈ V, 0 < f (p,x)) → TubeOn inventory extra U V := by
    intro U V hc hp hf
    refine ⟨hc, hp, hf, ?_⟩
    intro w hw p hpu h
    have hlen : (toWord w p h).length = w.length := by simp [toWord]
    have hl : (toWord w p h).LegalOn V := by
      intro x hx k hk
      rw [pref_eq]
      exact (hp w hw k (by simpa [hlen] using hk)).1 p hpu x hx
    refine ⟨hlen, pref_eq w p h, hl, ?_, ?_⟩
    · intro k hk x hx j hj
      simp only [PositiveWord.prefixEval, List.take_take]
      exact hl x hx (min j k) (by omega)
    · intro A Z he
      have hA : A.LegalOn V := by
        intro x hx k hk
        have ht := hl x hx k (by rw [he]; simp; omega)
        simpa [he, PositiveWord.prefixEval, List.take_append_of_le_length hk] using ht
      refine ⟨hA, ?_⟩
      rintro y ⟨x, hx, rfl⟩ k hk
      have ht := hl x hx (A.length + k) (by rw [he]; simp; omega)
      simpa [he, PositiveWord.prefixEval, List.take_append,
        List.take_of_length_le (show A.length ≤ A.length + k by omega),
        PositiveWord.eval_append] using ht
  have mono : ∀ {U U' : Set (Fin d → ℝ)} {V V' : Set ℝ},
      TubeOn inventory extra U V → U' ⊆ U → V' ⊆ V → TubeOn inventory extra U' V' := by
    intro U U' V V' ht hU hV
    apply build U' V'
    · exact fun p hp w hw ↦ ht.1 p (hU hp) w hw
    · intro w hw k hk
      exact ⟨fun p hp x hx ↦ (ht.2.1 w hw k hk).1 p (hU hp) x (hV hx),
        (ht.2.1 w hw k hk).2.mono (Set.prod_mono hU hV)⟩
    · exact fun f hf p hp x hx ↦ ht.2.2.1 f hf p (hU hp) x (hV hx)
  have hcnear : ∀ᶠ p in nhds p0, ∀ w ∈ inventory, PositiveAt w p := by
    apply inventory.finite_toSet.eventually_all.mpr
    intro w hw
    apply w.finite_toSet.eventually_all.mpr
    intro s hs
    have hc := (hcoeff w hw s hs).2.1.continuousAt (hP.mem_nhds hp0)
    have hn := (hcoeff w hw s hs).2.2.continuousAt (hP.mem_nhds hp0)
    exact (continuousAt_const.eventually_lt hc (hcoeffpos w hw s hs).1).and
      (continuousAt_const.eventually_lt hn (hcoeffpos w hw s hs).2)
  obtain ⟨U0, hU0sub, hU0open, hpU0⟩ := mem_nhds_iff.mp (Filter.inter_mem (hP.mem_nhds hp0) hcnear)
  let S : Set ((Fin d → ℝ) × ℝ) := {z | 0 < z.2 ∧
    (∀ w ∈ inventory, ∀ k, k ≤ w.length → 0 < rawEval (w.take k) z.1 z.2) ∧
    ∀ f ∈ extra, 0 < f z}
  have hlocal : ∀ x ∈ K, S ∈ nhds (p0,x) := by
    intro x hx
    have hpref : ∀ᶠ z : (Fin d → ℝ) × ℝ in nhds (p0,x),
        ∀ w ∈ inventory, ∀ k, k ≤ w.length → 0 < rawEval (w.take k) z.1 z.2 := by
      apply inventory.finite_toSet.eventually_all.mpr
      intro w hw
      have hn : ∀ᶠ z : (Fin d → ℝ) × ℝ in nhds (p0,x),
          ∀ k ∈ Finset.range (w.length + 1), 0 < rawEval (w.take k) z.1 z.2 := by
        apply (Finset.range (w.length + 1)).eventually_all.mpr
        intro k hk
        have hkl : k ≤ w.length := by simpa using hk
        have hpos : ∀ j, j ≤ (w.take k).length →
            0 < rawEval ((w.take k).take j) p0 x := by
          intro j hj
          simpa [List.take_take] using hprefix w hw (min j k) (by omega) x hx
        have hc := (reg (w.take k) (p0,x) hpos).1 (by
          intro s hs
          have hc := hcoeff w hw s (List.mem_of_mem_take hs)
          exact ⟨hc.1.continuousAt (hP.mem_nhds hp0),
            hc.2.1.continuousAt (hP.mem_nhds hp0), hc.2.2.continuousAt (hP.mem_nhds hp0)⟩)
        exact continuousAt_const.eventually_lt hc (hprefix w hw k hkl x hx)
      simpa using hn
    have hex : ∀ᶠ z : (Fin d → ℝ) × ℝ in nhds (p0,x), ∀ f ∈ extra, 0 < f z := by
      apply extra.finite_toSet.eventually_all.mpr
      intro f hf
      obtain ⟨⟨O, hO, hOK, hfO⟩, hfp⟩ := hextra f hf
      have hc := hfO.continuousAt (hO.mem_nhds (hOK (show (p0,x) ∈ {p0} ×ˢ K from ⟨by simp, hx⟩)))
      exact continuousAt_const.eventually_lt hc (hfp x hx)
    exact (continuousAt_const.eventually_lt continuousAt_snd (hKpos hx)).and (hpref.and hex)
  have hS : S ∈ (nhds p0) ×ˢ (nhdsSet K) := hK.mem_prod_nhdsSet_of_forall (fun x hx ↦ by
    rw [← nhds_prod_eq]; exact hlocal x hx)
  obtain ⟨T, hT, L, hL, hTL⟩ := Filter.mem_prod_iff.mp hS
  obtain ⟨U1, hU1T, hU1open, hpU1⟩ := mem_nhds_iff.mp hT
  obtain ⟨V1, hV1open, hKV1, hV1L⟩ := mem_nhdsSet_iff_exists.mp hL
  let U := U1 ∩ U0
  let V := V1 ∩ Ioi (0 : ℝ)
  have hUopen : IsOpen U := hU1open.inter hU0open
  have hpU : p0 ∈ U := ⟨hpU1, hpU0⟩
  have hUP : U ⊆ P := fun p hp ↦ (hU0sub hp.2).1
  have hVopen : IsOpen V := hV1open.inter isOpen_Ioi
  have hKV : K ⊆ V := fun x hx ↦ ⟨hKV1 hx, hKpos hx⟩
  have hVS : ∀ p ∈ U, ∀ x ∈ V, (p,x) ∈ S := fun p hp x hx ↦
    hTL ⟨hU1T hp.1, hV1L hx.1⟩
  have hraw : ∀ w ∈ inventory, ∀ k, k ≤ w.length →
      ∀ p ∈ U, ∀ x ∈ V, 0 < rawEval (w.take k) p x :=
    fun w hw k hk p hp x hx ↦ (hVS p hp x hx).2.1 w hw k hk
  have htube : TubeOn inventory extra U V := by
    apply build U V
    · exact fun p hp w hw ↦ (hU0sub hp.2).2 w hw
    · intro w hw k hk
      refine ⟨hraw w hw k hk, ?_⟩
      intro z hz
      apply ContinuousAt.continuousWithinAt
      have hpos : ∀ j, j ≤ (w.take k).length →
          0 < rawEval ((w.take k).take j) z.1 z.2 := by
        intro j hj
        simpa [List.take_take] using hraw w hw (min j k) (by omega) z.1 hz.1 z.2 hz.2
      apply (reg (w.take k) z hpos).1
      intro s hs
      have hc := hcoeff w hw s (List.mem_of_mem_take hs)
      exact ⟨hc.1.continuousAt (hP.mem_nhds (hUP hz.1)),
        hc.2.1.continuousAt (hP.mem_nhds (hUP hz.1)),
        hc.2.2.continuousAt (hP.mem_nhds (hUP hz.1))⟩
    · exact fun f hf p hp x hx ↦ (hVS p hp x hx).2.2 f hf
  refine ⟨U, V, hUopen, hpU, hUP, hVopen, hKV, inter_subset_right, htube, ?_, ?_⟩
  · intro Q hQ hpQ ha
    refine ⟨U ∩ Q, hUopen.inter hQ, ⟨hpU, hpQ⟩, subset_rfl,
      mono htube inter_subset_left subset_rfl, ?_⟩
    intro w hw k hk z hz
    have hpos : ∀ j, j ≤ (w.take k).length →
        0 < rawEval ((w.take k).take j) z.1 z.2 := by
      intro j hj
      simpa [List.take_take] using hraw w hw (min j k) (by omega) z.1 hz.1.1 z.2 hz.2
    apply (reg (w.take k) z hpos).2
    intro s hs
    have hc := ha w hw s (List.mem_of_mem_take hs)
    exact ⟨hc.1 z.1 hz.1.2, hc.2.1 z.1 hz.1.2, hc.2.2 z.1 hz.1.2⟩
  · intro a b ha hab hKint
    have haV : a ∈ V := hKV (by rw [hKint]; exact ⟨le_rfl, hab⟩)
    have hbV : b ∈ V := hKV (by rw [hKint]; exact ⟨hab, le_rfl⟩)
    obtain ⟨la, ra, haI, hIa⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hVopen.mem_nhds haV)
    obtain ⟨lb, rb, hbI, hIb⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hVopen.mem_nhds hbV)
    let l := max la (a / 2)
    have hlpos : 0 < l := lt_of_lt_of_le (by linarith : 0 < a / 2) (le_max_right _ _)
    have hla : l < a := max_lt haI.1 (by linarith)
    have hiV : Ioo l rb ⊆ V := by
      intro x hx
      by_cases hxa : x < a
      · exact hIa ⟨lt_of_le_of_lt (le_max_left _ _) hx.1, hxa.trans haI.2⟩
      by_cases hbx : b < x
      · exact hIb ⟨hbI.1.trans hbx, hx.2⟩
      · exact hKV (by rw [hKint]; exact ⟨le_of_not_gt hxa, le_of_not_gt hbx⟩)
    exact ⟨l, rb, hlpos, hla, hbI.2, hiV, mono htube subset_rfl hiV⟩

end Hilbert16.UniformLegalTube
