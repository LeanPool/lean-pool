/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Paper.Template
public import LeanPool.Hilbert16.Proof.Certificate.TemplateProgram
public import LeanPool.Hilbert16.Proof.Certificate.IntervalExponentials
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import LeanPool.Hilbert16.Proof.Certificate.FactoredTemplateDerivative

/-!
# Soundness of the template interval evaluator

Source: `literature/source/verify_template.py`, `evaluate_f` and `evaluate_h`, lines 99–112;
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`, equation `eq:template`, lines 92–95,
and §4.1, lines 389–401. DAG node: `R02_TemplateEnclosure`.

The statement connects the existing fixed-scale integer program to the source template and
its ordinary real derivative. One computed interval encloses every value on the input box.
The parameters and finite index size are unrestricted; positivity and successful strict-sign
tests belong to the separate certificate-acceptance argument. The real expressions F and D
are local abbreviations, and no new template or interval representation is introduced.

This is the soundness bridge for the supplied independent 960-bit checker. It makes no
identification with the manuscript's unavailable 320-bit attachment. Stage 2 leaves the
single named theorem below to stage 3. Its analytic proof dependency
`R02_FactoredTemplateDerivative` has not yet been stated and therefore is not imported.
-/

@[expose] public section

namespace Hilbert16.Certificate.TemplateProgram

/-- All four evaluator outputs are ordered and enclose their corresponding real expressions.

Source: `verify_template.py`, lines 99–112, with primitive arithmetic at lines 17–89;
manuscript equation `eq:template` and §4.1. DAG node: `R02_TemplateEnclosure`.

Proof. Use the addition, negation, subtraction, multiplication and exponential contracts of
`Hilbert16.Certificate.IntervalProgram.correct`. For an ordered input Z, the interval
E = expInterval Z is ordered and encloses exp(z) for every z enclosed by Z. Likewise
P = expInterval (mul A Z) is ordered and encloses exp(a*z) throughout Z.

For each index i, t_i = mul (B i) E encloses b_i*exp(z). Negation and exponential soundness
give an ordered enclosure of exp(-b_i*exp(z)), and multiplication by C i gives the source
term q_i enclosing e_i(z) = alpha_i*exp(-b_i*exp(z)). In derivative mode, subtraction and
multiplication give an ordered enclosure q_i*(A-t_i) of e_i(z)*(a-b_i*exp(z)). All products
here are the actual rounded operations in their original association. No sign restrictions
are used. The two initial accumulators G and mul G A respectively enclose gamma and gamma*a.

Fix either mode and follow the increasing-index list J = List.ofFn (fun i : Fin N ↦ i).
Mapping i to (C i, B i) produces exactly the coefficient list in evalF. Unfolding foldl on
nil and cons identifies the mapped-list fold with the index-list fold. For each processed
prefix p, inductively maintain that its accumulator is ordered and encloses
r + (p.map tau).sum for every z in Z, where r is gamma or gamma*a and tau is the corresponding
real summand above. The empty-prefix case is the initial enclosure. Appending index i adds
the ordered interval for tau_i; add_sound and associativity of real addition establish the
next invariant. At the full prefix, List.sum_ofFn identifies this real list sum with the
finite sum over Fin N. This identification does not reorder any rounded integer operation.

The final multiplication mul total P encloses the completed real accumulator times exp(a*z).
Commuting only these real factors gives exactly F(z) and D(z) below, and both outputs are
ordered. This establishes the two evalF conclusions for every ordered input box.

The source reflection neg Z = (-Z.high, -Z.low) is ordered and encloses -z whenever Z
encloses z. Apply the evalF conclusions to both Z and neg Z with the same parameter boxes.
The value branch of evalH subtracts the two outputs, so sub_sound encloses F(z)-F(-z).
The derivative branch adds the two outputs, so add_sound encloses D(z)+D(-z). Both outputs
are ordered. The identity from R02_FactoredTemplateDerivative rewrites F(z)-F(-z) as the
source template at z. Its HasDerivAt statement gives the ordinary derivative of that same
template as D(z)+D(-z), via HasDerivAt.deriv. In particular the reflected derivative is
added: the two minus signs from differentiating -F(-z) cancel.

Every computed box depends only on the input boxes, and the prefix invariant quantifies
over every enclosed z. Thus the final enclosures apply simultaneously to the entire closed
input interval, including its endpoints. Repeated occurrences of z or exp(z) require no
independence assumption, since primitive soundness applies to any enclosed real operands.

Edge cases. At N = 0 the fold has no updates, so F(z) = exp(a*z)*gamma and
D(z) = exp(a*z)*(gamma*a). Zero gamma and coefficients give an identically zero template
and derivative, which need not pass any strict-sign test. Zero or negative parameters,
repeated coefficient pairs, boxes crossing zero and singleton input boxes are all allowed.
The conclusions assert enclosure even when rounding makes an output too wide to separate
zero; no certificate acceptance, nonvanishing, or root count is assumed or concluded.
-/
theorem template_enclosure (N : ℕ) (a γ : ℝ) (α b : Fin N → ℝ)
    (A G : ScaledInterval) (C B : Fin N → ScaledInterval)
    (hA : A.Ordered) (hG : G.Ordered)
    (hC : ∀ i, (C i).Ordered) (hB : ∀ i, (B i).Ordered)
    (ha : A.Encloses a) (hγ : G.Encloses γ)
    (hα : ∀ i, (C i).Encloses (α i)) (hb : ∀ i, (B i).Encloses (b i))
    (Z : ScaledInterval) (hZ : Z.Ordered) :
    let F := fun z : ℝ ↦
      Real.exp (a * z) * (γ + ∑ i : Fin N, α i * Real.exp (-b i * Real.exp z))
    let D := fun z : ℝ ↦
      Real.exp (a * z) *
        (γ * a + ∑ i : Fin N, (α i * Real.exp (-b i * Real.exp z)) *
          (a - b i * Real.exp z))
    (evalF N A G C B Z false).Ordered ∧
      (evalF N A G C B Z true).Ordered ∧
      (evalH N A G C B Z false).Ordered ∧
      (evalH N A G C B Z true).Ordered ∧
      ∀ z : ℝ, Z.Encloses z →
        (evalF N A G C B Z false).Encloses (F z) ∧
          (evalF N A G C B Z true).Encloses (D z) ∧
          (evalH N A G C B Z false).Encloses (Hilbert16.template N a γ α b z) ∧
          (evalH N A G C B Z true).Encloses (deriv (Hilbert16.template N a γ α b) z) := by
  dsimp only
  have c := IntervalProgram.correct
  have soundF (X : ScaledInterval) (hX : X.Ordered) (d : Bool) :
      (evalF N A G C B X d).Ordered ∧
        ∀ z : ℝ, X.Encloses z → (evalF N A G C B X d).Encloses
          (Real.exp (a * z) * ((if d then γ * a else γ) +
            ∑ i : Fin N, if d then
              (α i * Real.exp (-b i * Real.exp z)) * (a - b i * Real.exp z)
            else α i * Real.exp (-b i * Real.exp z))) := by
    let E := IntervalProgram.expInterval X
    let q := fun i : Fin N ↦
      let t := IntervalProgram.mul (B i) E
      let e := IntervalProgram.mul (C i) (IntervalProgram.expInterval (IntervalProgram.neg t))
      if d then IntervalProgram.mul e (IntervalProgram.sub A t) else e
    let τ := fun (i : Fin N) (z : ℝ) ↦
      if d then (α i * Real.exp (-b i * Real.exp z)) * (a - b i * Real.exp z)
      else α i * Real.exp (-b i * Real.exp z)
    let step := fun (T : ScaledInterval) (pair : ScaledInterval × ScaledInterval) ↦
      let t := IntervalProgram.mul pair.2 E
      let e := IntervalProgram.mul pair.1 (IntervalProgram.expInterval (IntervalProgram.neg t))
      IntervalProgram.add T (if d then IntervalProgram.mul e (IntervalProgram.sub A t) else e)
    obtain ⟨_, hE, hEz⟩ := c.expInterval_sound X hX
    have hq (i : Fin N) : (q i).Ordered ∧
        ∀ z : ℝ, X.Encloses z → (q i).Encloses (τ i z) := by
      obtain ⟨ht, htz⟩ := c.mul_sound (B i) E (hB i) hE
      obtain ⟨hn, hnz⟩ := c.neg_sound _ ht
      obtain ⟨_, hexp, hexpz⟩ := c.expInterval_sound _ hn
      obtain ⟨he, hez⟩ := c.mul_sound (C i) _ (hC i) hexp
      have hbase (z : ℝ) (hz : X.Encloses z) :
          (IntervalProgram.mul (C i)
            (IntervalProgram.expInterval
              (IntervalProgram.neg (IntervalProgram.mul (B i) E)))).Encloses
            (α i * Real.exp (-b i * Real.exp z)) := by
        apply hez _ _ (hα i)
        simpa only [neg_mul] using hexpz _ (hnz _ (htz _ _ (hb i) (hEz z hz)))
      cases d with
      | false => exact ⟨he, hbase⟩
      | true =>
          obtain ⟨hs, hsz⟩ := c.sub_sound A _ hA ht
          obtain ⟨hm, hmz⟩ := c.mul_sound _ _ he hs
          exact ⟨hm, fun z hz ↦ hmz _ _ (hbase z hz)
            (hsz _ _ ha (htz _ _ (hb i) (hEz z hz)))⟩
    have loop : ∀ (l : List (Fin N)) (I : ScaledInterval) (f : ℝ → ℝ),
        I.Ordered → (∀ z, X.Encloses z → I.Encloses (f z)) →
        ((l.map (fun i ↦ (C i, B i))).foldl step I).Ordered ∧
          ∀ z, X.Encloses z →
            ((l.map (fun i ↦ (C i, B i))).foldl step I).Encloses
              (f z + (l.map (fun i ↦ τ i z)).sum) := by
      intro l
      induction l with
      | nil =>
          intro I f hI hf
          exact ⟨hI, fun z hz ↦ by simpa using hf z hz⟩
      | cons i l ih =>
          intro I f hI hf
          obtain ⟨hs, hsz⟩ := c.add_sound I (q i) hI (hq i).1
          have h := ih (IntervalProgram.add I (q i)) (fun z ↦ f z + τ i z) hs
            (fun z hz ↦ hsz _ _ (hf z hz) ((hq i).2 z hz))
          simpa only [List.map_cons, List.foldl_cons, List.sum_cons, add_assoc] using h
    let I := if d then IntervalProgram.mul G A else G
    let r : ℝ := if d then γ * a else γ
    have hI : I.Ordered ∧ I.Encloses r := by
      cases d with
      | false => exact ⟨hG, hγ⟩
      | true =>
          obtain ⟨hm, hmz⟩ := c.mul_sound G A hG hA
          exact ⟨hm, hmz _ _ hγ ha⟩
    have htotal := loop (List.ofFn (fun i : Fin N ↦ i)) I (fun _ ↦ r)
      hI.1 (fun _ _ ↦ hI.2)
    simp only [List.map_ofFn, Function.comp_def, List.sum_ofFn] at htotal
    obtain ⟨hAz, hAzz⟩ := c.mul_sound A X hA hX
    obtain ⟨_, hp, hpz⟩ := c.expInterval_sound _ hAz
    obtain ⟨hout, houtz⟩ := c.mul_sound _ _ htotal.1 hp
    refine ⟨hout, fun z hz ↦ ?_⟩
    have h := houtz _ _ (htotal.2 z hz) (hpz _ (hAzz _ _ ha hz))
    rw [mul_comm (r + ∑ i : Fin N, τ i z) (Real.exp (a * z))] at h
    exact h
  have hF := soundF Z hZ false
  have hD := soundF Z hZ true
  obtain ⟨hneg, hnegz⟩ := c.neg_sound Z hZ
  have hFr := soundF (IntervalProgram.neg Z) hneg false
  have hDr := soundF (IntervalProgram.neg Z) hneg true
  obtain ⟨hH, hHz⟩ := c.sub_sound _ _ hF.1 hFr.1
  obtain ⟨hH', hH'z⟩ := c.add_sound _ _ hD.1 hDr.1
  refine ⟨hF.1, hD.1, hH, hH', fun z hz ↦ ?_⟩
  refine ⟨hF.2 z hz, hD.2 z hz, ?_, ?_⟩
  · rw [(factored_template_derivative N a γ α b).1 z]
    exact hHz _ _ (hF.2 z hz) (hFr.2 (-z) (hnegz z hz))
  · rw [(factored_template_derivative N a γ α b).2.2.2 z]
    exact hH'z _ _ (hD.2 z hz) (hDr.2 (-z) (hnegz z hz))

end Hilbert16.Certificate.TemplateProgram
